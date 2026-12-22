import K3.Distribution.ProductCutoff
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part019

/-! # The moving-residue estimate on the prescribed boxes

Lengths in the sieve are powers of N. The dispersion estimate
measures them on a nearby dyadic scale H. Only the dual inequality
needs the lower bound on the product of the three moduli. -/

noncomputable section
open Finset Filter
open Goldbach.Dyadic2k.HighModulus
open scoped Classical
namespace K3.Pair.Factors

variable {N H M U L Q A K : ℕ} {J R S W D : ℝ} {X Y Z : Bag}

/-- Comparison of the ambient integer N with a dyadic height intersecting I. -/
structure Close (N H : ℕ) : Prop where
  big : 1 < N
  large : 1 < H
  pos : 0 < logn H
  lo : 0.9999999 * logn H ≤ logn N
  hi : logn N ≤ 1.0000001 * logn H
  thin : Real.log 2 ≤ 0.00000001 * logn H
  size : H ≤ 4*N

theorem large_interval :
    ∀ᶠ N : ℕ in atTop, power N 0.99999995 ≤ lowPoint N := by
  filter_upwards [absorb_log 10 1 (by norm_num : (0:ℝ)<0.00000005),logn_pos,
    eventually_gt_atTop 0] with N ht hl hn
  rw [one_mul] at ht
  exact (le_div_iff₀ (pow_pos hl 10)).mpr
    ((mul_le_mul_of_nonneg_left ht (power_nonneg _ _)).trans_eq
      (by rw [power_mul hn, show (0.99999995:ℝ)+0.00000005 = 1 by norm_num, power_one]))

theorem close_on_interval : ∀ᶠ N : ℕ in atTop, ∀ H : ℕ,
    lowPoint N ≤ H → H ≤ 4*N → Close N H := by
  filter_upwards [large_interval,logn_top.eventually_ge_atTop 200000000,
    eventually_gt_atTop 1] with N h1 h2 hn H hh hH
  have hn' : 0 < N := by omega
  have h3 : 1 < (H:ℝ) :=
    (Real.one_lt_rpow (by exact_mod_cast hn : 1 < (N:ℝ)) (by norm_num)).trans_le (h1.trans hh)
  have h4 := Real.log_le_log (power_pos hn' 0.99999995) (h1.trans hh)
  rw [power,Real.log_rpow (by positivity)] at h4
  have h5 := Real.log_le_log (zero_lt_one.trans h3) (Nat.cast_le (α:=ℝ) |>.mpr hH)
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)] at h5
  have h6 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  refine ⟨hn,by exact_mod_cast h3,Real.log_pos h3,?_,?_,?_,hH⟩ <;>
    unfold logn at * <;> linarith only [h2,h4,h5,h6,Real.log_two_lt_d9]

theorem Close.lower (hc : Close N H) : power H 0.9999999 ≤ (N:ℝ) := by
  have hn := Nat.zero_lt_of_lt hc.big
  have hh := Nat.zero_lt_of_lt hc.large
  rw [←Real.log_le_log_iff (power_pos hh _) (by positivity),power,Real.log_rpow (by positivity)]
  exact hc.lo

theorem Close.upper (hc : Close N H) : (N:ℝ) ≤ power H 1.0000001 := by
  have hn := Nat.zero_lt_of_lt hc.big
  have hh := Nat.zero_lt_of_lt hc.large
  rw [←Real.log_le_log_iff (by positivity) (power_pos hh _),power,Real.log_rpow (by positivity)]
  exact hc.hi

theorem Close.lower_switch (hc : Close N H) : power H 0.499 < switchLevel N := by
  have hh := Nat.zero_lt_of_lt hc.large
  have hn := Nat.zero_lt_of_lt hc.big
  rw [switchLevel, ←Real.log_lt_log_iff (power_pos hh _) (power_pos hn 0.4995)]
  simp only [power,Real.log_rpow (by positivity : 0 < (N:ℝ)),Real.log_rpow (by positivity : 0 < (H:ℝ))]
  linarith only [hc.pos,hc.lo]

theorem Close.coefficient (hc : Close N H) (C : ℝ) (k : ℕ) (ht : 0 ≤ C)
    (h : C * (2:ℝ)^k * logn H^k ≤ power H D) :
    C * logn N^k ≤ power H D := by
  rw [mul_assoc,← mul_pow] at h
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Real.log_natCast_nonneg N) (by linarith only [hc.hi,hc.pos] : logn N ≤ 2*logn H) k) ht) h

theorem at_dyadic {p : ℕ → Prop} (h : ∀ᶠ k : ℕ in atTop, p k) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, Close N (2^k) → p k := by
  obtain ⟨k₀,hk⟩ := eventually_atTop.mp h
  filter_upwards [eventually_gt_atTop (⌊power (2^k₀) 1.0000001⌋₊)] with N hn k hc
  apply hk
  by_contra! h'
  have hv := hc.upper.trans (Real.rpow_le_rpow (by positivity)
    (Nat.cast_le (α:=ℝ) |>.mpr (Nat.pow_le_pow_right (by decide : 0<2) h'.le)) (by norm_num))
  exact hn.not_ge (Nat.le_floor hv)

theorem cutoff_small {w : ℝ} (hw : 0 < w) :
    ∀ᶠ H : ℕ in atTop, (ablRoughPrimeBound (H:ℝ):ℝ) < power H (w/2) := by
  have hlog := (tendsto_pow_atTop (n:=2) (by decide)).comp
    (Real.tendsto_log_atTop.comp logn_top)
  filter_upwards [hlog.eventually (eventually_gt_atTop (2/w)),logn_pos,
    eventually_gt_atTop 0] with H he hl hh
  change 2/w < Real.log (logn H)^2 at he
  have hp := (show (0:ℝ) < 2/w by positivity).trans he
  apply (Nat.floor_le (by unfold ablRoughCutoff; positivity)).trans_lt
  rw [ablRoughCutoff,power,Real.rpow_def_of_pos (by positivity),Real.exp_lt_exp,div_lt_iff₀ hp]
  have h := (div_lt_iff₀ hw).mp he
  unfold logn at *
  linarith only [mul_lt_mul_of_pos_left h hl]

theorem Piece.exponent (hx : Piece N L W D Q X) (hc : Close N H)
    (hd : 0 ≤ D) (hd' : D ≤ 1) (ne : X.Nonempty) (hq : 0 < Q) :
    r6Log H Q ≤ D + 0.0000001 := by
  obtain ⟨x,hx'⟩ := ne
  have hn := Nat.zero_lt_of_lt hc.big
  have h := Real.log_le_log (show 0 < (Q:ℝ) by positivity)
    ((Nat.cast_le.mpr (mem_Ico.mp (hx.2 hx')).1).trans (hx.1 _ hx').2.2.2)
  rw [power, Real.log_rpow (by positivity)] at h
  rw [r6Log,div_le_iff₀ hc.pos]
  linarith only [h, mul_le_mul_of_nonneg_left hc.hi hd,
    mul_le_mul_of_nonneg_right hd' hc.pos.le]

theorem Meets.product (hm : Meets N X Y Z) (hc : Close N H)
    (hx : X ⊆ Ico Q (2*Q)) (hy : Y ⊆ Ico A (2*A)) (hz : Z ⊆ Ico K (2*K))
    (hq : 0 < Q) (ha : 0 < A) (hk : 0 < K) :
    0.499499 ≤ r6Log H Q + r6Log H A + r6Log H K := by
  obtain ⟨x,i,y,j,z,k,e⟩ := hm
  have hn := Nat.zero_lt_of_lt hc.big
  have he := e.trans (Nat.cast_le.mpr (Nat.mul_le_mul
    (Nat.mul_le_mul (mem_Ico.mp (hx i)).2.le (mem_Ico.mp (hy j)).2.le)
    (mem_Ico.mp (hz k)).2.le))
  have h := Real.log_le_log (power_pos hn 0.4995) he
  rw [power,Real.log_rpow (by positivity)] at h
  simp only [Nat.cast_mul,Nat.cast_ofNat] at h
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at h
  rw [r6Log,r6Log,r6Log,← add_div,← add_div,le_div_iff₀ hc.pos]
  linarith only [h,hc.lo,hc.thin,hc.pos]

structure Lengths (H M U Q A K : ℕ) : Prop where
  n : 0 < U
  q : 0 < Q
  a : 0 < A
  k : 0 < K
  lower : H ≤ 10000000 * M * U
  upper : M * U ≤ H
  left : 0.024 ≤ r6Log H U
  right : r6Log H U ≤ 0.334
  gap : r6Log H Q + 0.000009 ≤ r6Log H U
  total : r6Log H U + r6Log H A + r6Log H K + r6ι ≤ 0.598
  diag : 2*(r6Log H U + r6Log H A + r6Log H K + r6ι)-1+0.00015+0.60*r6η ≤ r6Log H K
  dual : r6Log H K + (r6Log H U - r6Log H Q)/2 + 0.675*r6η ≤ 0.24694

theorem moving_sizes (hc : Close N H) (hM : H ≤ 10000000*M*U) (hU : M*U ≤ H) (hu : 0 < U)
    (hl : 0.024 ≤ r6Log H U) (hr : r6Log H U ≤ 0.334)
    (hs : Scale (r6Log H U) J R S) (hx : Piece N L 0 J Q X)
    (hy : Piece N L W R A Y) (hz : Piece N L W S K Z) (hm : Meets N X Y Z)
    (hq : 0 < Q) (ha : 0 < A) (hk : 0 < K) :
    Lengths H M U Q A K := by
  have h0 := hm.product hc hx.2 hy.2 hz.2 hq ha hk
  obtain ⟨x,i,y,j,z,k,_⟩ := hm
  have h1 := hx.exponent hc hs.left (by linarith only [hs.size,hs.middle,hs.right]) ⟨x,i⟩ hq
  have h2 := hy.exponent hc hs.middle (by linarith only [hs.size,hs.left,hs.right]) ⟨y,j⟩ ha
  have h3 := hz.exponent hc hs.right (by linarith only [hs.size,hs.left,hs.middle]) ⟨z,k⟩ hk
  refine ⟨hu,hq,ha,hk,hM,hU,hl,hr,?_,?_,?_,?_⟩
  · linarith only [h1,hs.first]
  · unfold r6ι
    linarith only [h2,h3,hs.total]
  · unfold r6ι r6η
    linarith only [h2,h3,hs.length]
  · unfold r6η
    linarith only [h0,h2,h3,hs.dual]

theorem rough_cutoff {w : ℝ} (hw : 0 < w) (hc : Close N H)
    (hs : (ablRoughPrimeBound (H:ℝ):ℝ) < (H:ℝ)^(w/2)) :
    (ablRoughPrimeBound (H:ℝ):ℝ) < power N w := by
  have n := Nat.zero_lt_of_lt hc.big
  have p := Nat.zero_lt_of_lt hc.large
  apply hs.trans_le
  rw [power,Real.rpow_def_of_pos (by positivity),Real.rpow_def_of_pos (by positivity),Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hc.lo hw.le,mul_pos hc.pos hw]

end K3.Pair.Factors
end
