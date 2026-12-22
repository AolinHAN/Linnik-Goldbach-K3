import K3.Correlations.Mixed
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Interval restrictions and the diagonal asymptotic -/

/-! The factor due to the cutoff of the two sequences. Both an
ordinary interval length and the prime length have to be controlled.
The logarithm of the logarithm enters only for the latter. -/
noncomputable section
open Finset Filter
open scoped Topology
namespace K3

structure NearFull (N L U : ℕ) : Prop where
  order : L ≤ U
  upper : U ≤ N
  /-- The first bound suffices for the binary shifts. The second admits
  every fixed implied constant in Lemma 3, once N is large enough. -/
  missed : L + (N-U) ≤ 4*2^length N ∨
    (L:ℝ) + (N-U:ℕ) ≤ 4*((N:ℝ)/logn N)

def drift (N : ℕ) := 20 * Real.log (logn N) / logn N

theorem drift_limit : Tendsto drift atTop (𝓝 0) := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp logn_top
  unfold drift
  simp_rw [mul_div_assoc]
  simpa only [Function.comp_def,id_eq,mul_zero] using h.const_mul 20

theorem loglog_top : Tendsto (fun N => Real.log (logn N)) atTop atTop :=
  Real.tendsto_log_atTop.comp logn_top

theorem drift_product : Tendsto (fun N => drift N * (24*Real.log (logn N))) atTop (𝓝 0) := by
  have he : ∀ N : ℕ, drift N * (24*Real.log (logn N)) = (480/200)*logCost N := by
    intro N; unfold drift logCost;ring
  simp_rw [he]
  simpa only [mul_zero] using logCost_limit.const_mul (480/200)

theorem drift_nonneg {N : ℕ} (hl : 1 ≤ logn N) : 0 ≤ drift N :=
  div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hl)) (zero_le_one.trans hl)

theorem lowPoint_le {N : ℕ} (hl : 1 ≤ logn N) : lowPoint N ≤ (N:ℝ)/logn N := by
  have hs : logn N ≤ logn N ^10 := le_self_pow₀ hl (by norm_num)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith : 0 < logn N) hs

theorem lowerEnd_bound (N : ℕ) : (lowerEnd N:ℝ) ≤ lowPoint N :=
  (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (low_nonneg _))

theorem length_defect :
    ∀ᶠ N : ℕ in atTop, ∀ L U : ℕ, NearFull N L U →
      (max L (lowerEnd N):ℕ) ≤ U ∧
      ((max L (lowerEnd N):ℕ):ℝ)+((N:ℝ)-U) ≤ drift N * N := by
  filter_upwards [logn_top.eventually (eventually_ge_atTop 10),
    loglog_top.eventually (eventually_ge_atTop 1), max_power, eventually_gt_atTop 0]
    with N hl hll hp hn
  intro L U h
  have h1 : logn N ≤ logn N^20 := le_self_pow₀ (by linarith) (by norm_num)
  have h2 := hp.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (show 0 < logn N by linarith only [hl]) h1)
  have he : (L:ℝ) + (N-U:ℕ) ≤ 4*((N:ℝ)/logn N) := by
    rcases h.missed with hN | hN
    · exact le_trans (by exact_mod_cast hN)
        (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 4))
    · exact hN
  rw [Nat.cast_sub h.upper] at he
  have h3 : ((max L (lowerEnd N):ℕ):ℝ) ≤ (L:ℝ)+(lowerEnd N:ℝ) := by
    exact_mod_cast (show max L (lowerEnd N) ≤ L+lowerEnd N by omega)
  have h4 := (lowerEnd_bound N).trans (lowPoint_le (show 1 ≤ logn N by linarith only [hl]))
  have h5 : ((max L (lowerEnd N):ℕ):ℝ)+((N:ℝ)-U) ≤ 5*((N:ℝ)/logn N) := by
    linarith only [he,h3,h4]
  have h6 : (0:ℝ) < logn N := by linarith only [hl]
  constructor
  · have hu : 5*((N:ℝ)/logn N) ≤ N := by
      rw [← mul_div_assoc,div_le_iff₀ h6,mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith only [hl]) (Nat.cast_nonneg _)
    exact Nat.cast_le.mp (by linarith only [hu,h5] : ((max L (lowerEnd N):ℕ):ℝ) ≤ U)
  · refine h5.trans ?_
    rw [drift,div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hll]) (div_nonneg (Nat.cast_nonneg _) h6.le)

theorem ratio_bounds {N n : ℕ} (hu : n ≤ N) (hl : lowerEnd N < n)
    (hs : Real.sqrt N ≤ lowPoint N) (hn : 1 ≤ logn N) :
    1 ≤ logRatio N n ∧ logRatio N n ≤ 1 + drift N := by
  have hp := zero_lt_one.trans_le hn
  have h := lower_log hu hl hs hp
  have hv : 0 < logn n := by linarith only [h.1,hp]
  have h1 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hl
  unfold logRatio
  refine ⟨(one_le_div hv).mpr (Real.log_le_log (by positivity) (by exact_mod_cast hu)),?_⟩
  rw [div_le_iff₀ hv]
  have he := mul_le_mul_of_nonneg_left h.1 (drift_nonneg hn)
  have hr : drift N*(logn N/2) = 10*Real.log (logn N) := by
    unfold drift;field_simp;ring
  linarith only [he,hr,h.2]

def NormalLength (N : ℕ) (x : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ 2*N ∧ |x - N| ≤ drift N * N

theorem lengths_normal :
    ∀ᶠ N : ℕ in atTop, ∀ L U : ℕ, NearFull N L U →
      NormalLength N ((U:ℝ)-L) ∧ NormalLength N (primeLength N L U) := by
  filter_upwards [length_defect,logn_top.eventually (eventually_ge_atTop 1),sqrt_cut,
    drift_limit.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))]
    with N hg hl hs hd
  intro L U h
  let A := max L (lowerEnd N)
  have hA : (L:ℝ) ≤ (A:ℝ) := Nat.cast_le.mpr (le_max_left _ _)
  have hLU : (L:ℝ) ≤ U := Nat.cast_le.mpr h.order
  have hU : (U:ℝ) ≤ N := Nat.cast_le.mpr h.upper
  obtain ⟨h1,he⟩ := hg L U h
  change (A:ℝ) + (N-U:ℝ) ≤ _ at he
  have hn := Nat.cast_nonneg (α:=ℝ) N
  have hp := mul_nonneg (drift_nonneg hl) hn
  have h2 := mul_le_mul_of_nonneg_right (show drift N ≤ 1 from le_of_lt hd) hn
  change A ≤ U at h1
  have hm : ((A:ℝ)) ≤ U := Nat.cast_le.mpr h1
  have hu (n) (h : n ∈ Ioc A U) := ratio_bounds
    ((mem_Ioc.mp h).2.trans (Nat.cast_le.mp hU))
    ((le_max_right L _).trans_lt (mem_Ioc.mp h).1) hs hl
  have ha : (∑ _n ∈ Ioc A U, (1:ℝ)) ≤ primeLength N L U :=
    sum_le_sum fun n h => (hu n h).1
  have hb : primeLength N L U ≤ ∑ _n ∈ Ioc A U, (1+drift N) :=
    sum_le_sum fun n h => (hu n h).2
  simp only [sum_const,Nat.card_Ioc,nsmul_eq_mul,Nat.cast_sub h1,mul_one] at ha hb
  have ht := mul_nonneg (drift_nonneg hl) (Nat.cast_nonneg (α:=ℝ) A)
  have hv := mul_le_mul_of_nonneg_left hU (drift_nonneg hl)
  have h0 := Nat.cast_nonneg (α:=ℝ) L
  simp only [NormalLength,abs_le]
  constructor
  · exact ⟨sub_nonneg.mpr hLU,by linarith,by constructor <;> linarith⟩
  · exact ⟨by linarith,by linarith,by constructor <;> linarith⟩

end K3
end

/-! Geometry and congruences of the actual shifted intervals. The
endpoints are open on the left and closed on the right. -/
noncomputable section
open Finset Filter
namespace K3

def loD (i j : ℕ) : ℕ := 2^j-2^i
def hiD (N i j : ℕ) : ℕ := N-(2^i-2^j)
def secondD (i j n : ℕ) : ℕ := n+2^i-2^j
def shiftS (N δ i j : ℕ) := N-δ-2^i-2^j

theorem aligned_reflect {L U h : ℕ} (hU : U ≤ h) : Aligned L U h (fun n => h-n) := by
  intro d _
  refine ⟨h,rfl,?_⟩
  intro n hn
  exact (Nat.modEq_iff_dvd' ((mem_Ioc.mp hn).2.trans hU)).symm

theorem aligned_sub {L U h : ℕ} (hl : h ≤ L) : Aligned L U h (fun n => n-h) := by
  intro d _
  refine ⟨h,rfl,?_⟩
  intro n hn
  have h1 := hl.trans (mem_Ioc.mp hn).1.le
  exact (Nat.modEq_iff_dvd' h1).symm.trans Nat.ModEq.comm

theorem aligned_add (L U h : ℕ) : Aligned L U h (fun n => n+h) := by
  intro d hd
  let r := d*h-h
  have hm : h ≤ d*h := Nat.le_mul_of_pos_left _ hd
  have he : r+h ≡ 0 [MOD d] := by
    unfold r
    rw [Nat.sub_add_cancel hm]
    exact (dvd_mul_right _ _).modEq_zero_nat
  have hr : r.gcd d = h.gcd d := by
    have hf (a : ℕ) (ha : a ∣ d) : a ∣ r ↔ a ∣ h := by
      have hv := ha.trans (Nat.modEq_zero_iff_dvd.mp he)
      exact ⟨fun g => (Nat.dvd_add_iff_right g).mpr hv,
        fun g => (Nat.dvd_add_iff_left g).mpr hv⟩
    exact Nat.dvd_antisymm
      (Nat.dvd_gcd ((hf _ (Nat.gcd_dvd_right r d)).mp (Nat.gcd_dvd_left _ _))
        (Nat.gcd_dvd_right _ _))
      (Nat.dvd_gcd ((hf _ (Nat.gcd_dvd_right h d)).mpr (Nat.gcd_dvd_left _ _))
        (Nat.gcd_dvd_right _ _))
  refine ⟨r,hr,fun n _ => ?_⟩
  rw [← Nat.modEq_zero_iff_dvd]
  exact ⟨fun ha => Nat.ModEq.add_right_cancel' h (ha.trans he.symm),
    fun ha => (ha.add_right h).trans he⟩

theorem difPower_abs (i j : ℕ) : difPower i j = (2^i - 2^j) + (2^j-2^i) := by
  rw [difPower,show (2:ℤ)^i = ((2^i:ℕ):ℤ) by simp,
      show (2:ℤ)^j = ((2^j:ℕ):ℤ) by simp]
  generalize 2^i = a
  generalize 2^j = b
  omega

theorem aligned_D (N i j : ℕ) : Aligned (loD i j) (hiD N i j) (difPower i j) (secondD i j) := by
  rw [difPower_abs]
  rcases le_total (2^i:ℕ) (2^j) with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,show secondD i j = fun n => n-(2^j-2^i) by
        funext n;unfold secondD;omega]
    exact aligned_sub le_rfl
  · rw [Nat.sub_eq_zero_of_le h,add_zero,show secondD i j = fun n => n+(2^i-2^j) by
        funext n;unfold secondD;omega]
    exact aligned_add _ _ _

theorem difference_positive {i j : ℕ} (h : i ≠ j) : 0 < difPower i j := by
  have he : (2:ℕ)^i ≠ 2^j := fun hr => h (Nat.pow_right_injective (by decide) hr)
  rw [difPower_abs];omega

theorem range_D {N i j : ℕ} (hn : 3*2^length N < N)
    (hi : i ∈ Icc 1 (length N)) (hj : j ∈ Icc 1 (length N)) :
    NearFull N (loD i j) (hiD N i j) := by
  have ha := Nat.pow_le_pow_right (by decide : 0<2) (mem_Icc.mp hi).2
  have hb := Nat.pow_le_pow_right (by decide : 0<2) (mem_Icc.mp hj).2
  have h₁ := Nat.sub_le (2^j) (2^i)
  have h₂ := Nat.sub_le (2^i) (2^j)
  have h₃ := Nat.sub_le N (2^i-2^j)
  refine ⟨?_,?_,Or.inl ?_⟩ <;> simp only [loD,hiD] <;> omega

theorem range_S {N δ i j : ℕ} (hn : 3*2^length N < N)
    (hd : shifts N δ) (hi : i ∈ Icc 1 (length N)) (hj : j ∈ Icc 1 (length N)) :
    NearFull N 0 (shiftS N δ i j-1) := by
  have h1 : δ ≤ 2^length N := by
    rcases hd with rfl|⟨k,hk,rfl⟩
    · exact Nat.zero_le _
    · exact Nat.pow_le_pow_right (by decide : 0<2) (mem_Icc.mp hk).2
  have ha := Nat.pow_le_pow_right (by decide : 0<2) (mem_Icc.mp hi).2
  have hb := Nat.pow_le_pow_right (by decide : 0<2) (mem_Icc.mp hj).2
  have ht : 0 < 2^length N := by positivity
  refine ⟨Nat.zero_le _,?_,Or.inl ?_⟩
  · exact (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans
      ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
  · simp only [shiftS]
    omega

theorem D_equiv {N i j n : ℕ} (hn : 3*2^length N < N)
    (hi : i ∈ Icc 1 (length N)) (hj : j ∈ Icc 1 (length N)) :
    n ∈ Ioc (loD i j) (hiD N i j) ↔
      1 ≤ n ∧ n ≤ N ∧ 2^j < n+2^i ∧ secondD i j n ≤ N := by
  have ha := Nat.pow_le_pow_right (by decide : 0<2) (mem_Icc.mp hi).2
  have hb := Nat.pow_le_pow_right (by decide : 0<2) (mem_Icc.mp hj).2
  rw [mem_Ioc]
  unfold loD hiD secondD
  omega

theorem lift_odd {q : ℕ} [NeZero q] (ho : Odd q) (i : ℕ) (x : ZMod q) :
    ∃ a : ℕ, Odd a ∧ (a:ZMod q) = x-2^i ∧
      ∀ n : ℕ, n ≡ a [MOD 2*q] ↔ Odd n ∧ (↑(n+2^i:ℕ):ZMod q)=x := by
  obtain ⟨a,ha,h1,h2⟩ := modEq_pair (Nat.coprime_two_left.mpr ho) 1 (x-2^i).val
  have h3 : (a:ZMod q) = x-2^i := ((ZMod.natCast_eq_natCast_iff _ _ _).mpr h2).trans
    (ZMod.natCast_zmod_val _)
  refine ⟨a,Nat.odd_iff.mpr h1,h3,fun n => ?_⟩
  rw [← ha]
  have h4 : n ≡ (x-2^i).val [MOD q] ↔ (↑(n+2^i:ℕ):ZMod q)=x := by
    rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,
      Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,eq_sub_iff_add_eq]
  exact and_congr Nat.odd_iff.symm h4

theorem lift_allowed {q : ℕ} [NeZero q] {i a : ℕ} {x : ZMod q}
    (ho : Odd a) (ha : (a:ZMod q)=x-2^i) : a.Coprime (2*q) ↔ allowed q x i := by
  rw [Nat.coprime_mul_iff_right, and_iff_right (Nat.coprime_two_right.mpr ho),
      allowed,← ha,ZMod.isUnit_iff_coprime]

end K3
end

/-! Reindexing the two shifted sums in a class modulo q by the
unshifted variable in its unique odd lift modulo 2q. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace K3

def AdmissibleSupport (N q : ℕ) (f : ℕ → ℝ) :=
  ∀ n : ℕ, f n ≠ 0 → 1 ≤ n ∧ n ≤ N ∧ n.Coprime (2*q)

theorem AdmissibleSupport.odd {N q : ℕ} {f : ℕ → ℝ}
    (hf : AdmissibleSupport N q f) {n : ℕ} (h : f n ≠ 0) : Odd n :=
  Nat.coprime_two_right.mp (Nat.coprime_mul_iff_right.mp (hf n h).2.2).1

theorem model_support (N q : ℕ) : AdmissibleSupport N q (model N q) := by
  intro n hn
  by_contra h
  exact hn (ite_eq_right h)

theorem prime_support (q : ℕ) [NeZero q] :
    ∀ᶠ N : ℕ in atTop, AdmissibleSupport N q (P N) := by
  have h := (power_top (by norm_num : (0:ℝ)<0.5)).eventually (eventually_gt_atTop (↑(2*q:ℕ):ℝ))
  filter_upwards [h,sqrt_cut] with N hp hs
  intro n hn
  have hu : admissible N n := by
    by_contra he
    exact hn (by simp [P,primeCount,he])
  have hlow : (↑(2*q:ℕ):ℝ) < n := by
    rw [Real.sqrt_eq_rpow,show (1:ℝ)/2=0.5 by norm_num] at hs
    exact (hp.trans_le hs).trans hu.2.2
  have ht : 2*q < n := by exact_mod_cast hlow
  exact ⟨hu.1.pos,hu.2.1,hu.1.coprime_iff_not_dvd.mpr
    (fun hd => ht.not_ge (Nat.le_of_dvd (Nat.mul_pos (by decide) (NeZero.pos q)) hd))⟩

def liftClass (q i a : ℕ) (x : ZMod q) : Prop :=
  ∀ n : ℕ, n ≡ a [MOD 2*q] ↔ Odd n ∧ (↑(n+2^i:ℕ):ZMod q)=x

def normalizedClass (N q L U a : ℕ) (f g : ℕ → ℝ) (p : ℕ → ℕ) :=
  (q:ℝ) * classSum L U (2*q) a (fun n => f n * g (p n)) / (2*N)

theorem reindex_shift {N q i a L U : ℕ} {x : ZMod q}
    (ha : liftClass q i a x) {f : ℕ → ℝ} (hf : AdmissibleSupport N q f)
    (s : Finset ℕ) (t : ℕ → ℝ) (g : ℕ → ℝ) (p : ℕ → ℕ)
    (ht : ∀ n ∈ Ioc L U, n+2^i ∈ s ∧ t (n+2^i) = g (p n))
    (hm : ∀ y ∈ s, tr f (2^i) y ≠ 0 → t y ≠ 0 →
      ∃ n ∈ Ioc L U, n+2^i=y) :
    classMean N q s (fun y => tr f (2^i) y * t y) x =
      normalizedClass N q L U a f g p := by
  rw [classMean,normalizedClass,classSum,sum_filter]
  let F := fun y : ℕ => if (y:ZMod q)=x then tr f (2^i) y * t y else 0
  let m := fun n : ℕ => n+2^i
  have hi : Function.Injective m := fun _ _ he => Nat.add_right_cancel he
  have hs : (Ioc L U).image m ⊆ s := by
    intro y hy
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
    exact (ht n hn).1
  have he : (∑ y ∈ (Ioc L U).image m, F y) = ∑ y ∈ s, F y := by
    refine sum_subset hs fun y hy h => ?_
    by_contra hv
    have hd : tr f (2^i) y * t y ≠ 0 := by
      intro hh;exact hv (by simp [F,hh])
    obtain ⟨n,hn,he⟩ := hm y hy (left_ne_zero_of_mul hd) (right_ne_zero_of_mul hd)
    exact h (mem_image.mpr ⟨n,hn,he⟩)
  rw [sum_image hi.injOn] at he
  refine congrArg (fun u : ℝ => q*u/(2*N)) (he.symm.trans (sum_congr rfl fun n hn => ?_))
  unfold F m
  rw [tr,ite_eq_left (Nat.le_add_left _ _),Nat.add_sub_cancel,(ht n hn).2]
  by_cases h0 : f n=0
  · simp [h0]
  · simp only [ha n, hf.odd h0, true_and]

theorem tr_support {N q : ℕ} {f : ℕ → ℝ} (hf : AdmissibleSupport N q f)
    {y d : ℕ} (h : tr f d y ≠ 0) :
    d < y ∧ y ≤ N+d := by
  have hu : d ≤ y := le_of_not_gt fun h' => h (ite_eq_right h'.not_ge)
  rw [tr,ite_eq_left hu] at h
  obtain ⟨h1,h2,_⟩ := hf _ h
  omega

theorem D_class {N q a i j : ℕ} {x : ZMod q} (hn : 3*2^length N < N)
    (hi : i ∈ Icc 1 (length N)) (hj : j ∈ Icc 1 (length N))
    (ha : liftClass q i a x) {f g : ℕ → ℝ} (hf : AdmissibleSupport N q f)
    (hg : AdmissibleSupport N q g) :
    classD N q f g i j x =
      normalizedClass N q (loD i j) (hiD N i j) a f g (secondD i j) := by
  refine reindex_shift ha hf _ _ _ _ ?_ ?_
  · intro n h
    have hu := (D_equiv hn hi hj).mp h
    have he := Nat.pow_le_pow_right (by decide : 0<2) (mem_Icc.mp hi).2
    exact ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.add_le_add hu.2.1 he)),
      ite_eq_left hu.2.2.1.le⟩
  · intro y _ h1 h2
    obtain ⟨h3,h4⟩ := tr_support hf h1
    obtain ⟨h5,h6⟩ := tr_support hg h2
    refine ⟨y-2^i,(D_equiv hn hi hj).mpr ?_,Nat.sub_add_cancel h3.le⟩
    rw [secondD,Nat.sub_add_cancel h3.le]
    omega

theorem S_class {N q a δ i j : ℕ} {x : ZMod q} (hn : δ+2^i+2^j < N)
    (ha : liftClass q i a x) {f g : ℕ → ℝ} (hf : AdmissibleSupport N q f)
    (hg : AdmissibleSupport N q g) :
    classS N q f g δ i j x =
      normalizedClass N q 0 (shiftS N δ i j - 1) a f g (fun n => shiftS N δ i j - n) := by
  have h0 := Int.natCast_nonneg (2^j)
  have h0' := Int.natCast_nonneg (2^i)
  refine reindex_shift ha hf _ _ _ _ ?_ ?_
  · intro n h
    rw [mem_Ioc,shiftS] at h
    refine ⟨mem_range.mpr ?_,?_⟩
    · omega
    · rw [tr,ite_eq_left (by omega : 2^j ≤ N-δ-(n+2^i)),shiftS]
      congr 1;omega
  · intro y _ h1 h2
    obtain ⟨h3,h4⟩ := tr_support hf h1
    obtain ⟨h5,h6⟩ := tr_support hg h2
    refine ⟨y-2^i,?_,Nat.sub_add_cancel h3.le⟩
    rw [mem_Ioc,shiftS]
    omega

end K3
end

/-! Uniform estimates for interval lengths multiplied by the
singular series. Relative errors are converted into absolute errors
only after their product with log log N is controlled. -/
noncomputable section
open Filter Finset
open scoped Topology
namespace K3

theorem length_log_bound :
    ∀ᶠ N : ℕ in atTop, logn (length N) ≤ 2 * Real.log (logn N) := by
  have hr : 1/Real.log 2 < 2 := by
    rw [div_lt_iff₀ (by linarith only [Real.log_two_gt_d9])]
    linarith only [Real.log_two_gt_d9]
  filter_upwards [length_pos,length_ratio.eventually (gt_mem_nhds hr),
    logn_top.eventually (eventually_ge_atTop 2)] with N hp hu hl
  have ht : (length N:ℝ) ≤ 2*logn N :=
    ((div_lt_iff₀ (by linarith : 0 < logn N)).mp hu).le
  have he : (length N:ℝ) ≤ (logn N)^2 := ht.trans (by nlinarith only [hl])
  have h := Real.log_le_log (by positivity) he
  rw [Real.log_pow,Nat.cast_ofNat] at h
  exact h

theorem series_loglog :
    ∀ᶠ N : ℕ in atTop, ∀ b h : ℕ, 2 ≤ b → 0 < h → h ≤ N →
      |series (2*primorialOdd b) h| ≤ 24 * Real.log (logn N) := by
  filter_upwards [length_log_bound,length_gt_logn,
    length_top.eventually (eventually_ge_atTop (↑(2^14:ℕ):ℝ))] with N hl hm ht
  intro b h hb hh hN
  have ha : 2^14 ≤ length N := by exact_mod_cast ht
  have hp : (1:ℝ) ≤ length N := by exact_mod_cast (show 1 ≤ length N by omega)
  have h1 : logn h ≤ (length N:ℝ)^2 := by
    have he : logn h ≤ logn N := Real.log_le_log (by positivity) (by exact_mod_cast hN)
    exact (he.trans hm.le).trans (by nlinarith only [hp])
  rw [abs_of_nonneg (series_nonnegative hb h),series_eq hb h hh.ne']
  have hv := bonus_bounds b h h
  apply (mul_le_of_le_one_left hv.1 (base_bounds hb).2).trans
  exact (hv.2.trans (Orders.product_bound _ _ ha hh.ne' h1)).trans
    (by unfold logn at *;linarith only [hl])

def scaleE (N : ℕ) := 2*power N (-0.05) + drift N * (24*Real.log (logn N))

theorem scaleE_limit : Tendsto scaleE atTop (𝓝 0) := by
  have h := (power_top (by norm_num : (0:ℝ)<0.05)).inv_tendsto_atTop
  have hi : Tendsto (fun N => power N (-0.05)) atTop (𝓝 0) := by
    simp only [power,Real.rpow_neg (Nat.cast_nonneg _)]
    exact h
  unfold scaleE
  simpa only [mul_zero,zero_add] using (hi.const_mul 2).add drift_product

theorem scale_error :
    ∀ᶠ N : ℕ in atTop, ∀ b h, 2 ≤ b → 0 < h → h ≤ N →
    ∀ y : ℝ, NormalLength N y →
      |y*shortSeries (level N) (2*primorialOdd b) h - N*series (2*primorialOdd b) h| ≤
        scaleE N * N := by
  filter_upwards [uniform_short,series_loglog,logn_top.eventually
    (eventually_ge_atTop 1)] with N hs hl hn
  intro b h hb hh hN y hy
  let Q := 2*primorialOdd b
  obtain ⟨hy0,hy1,hy2⟩ := hy
  have hu := mul_le_mul hy1 (hs b h hb hh hN) (abs_nonneg _) (by positivity)
  have hv := mul_le_mul hy2 (hl b h hb hh hN) (abs_nonneg _)
    (mul_nonneg (drift_nonneg hn) (Nat.cast_nonneg _))
  have he : y*shortSeries (level N) Q h - N*series Q h =
      y*(shortSeries (level N) Q h - series Q h) + (y-N)*series Q h := by ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hy0]
  exact (add_le_add hu hv).trans_eq (by unfold scaleE;ring)

theorem model_pair_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
    72*(level N:ℝ)^2*logn N^4 ≤ ε*N := by
  filter_upwards [absorb_log 4 (72/ε) (by norm_num : (0:ℝ)<0.002),
    eventually_gt_atTop 0] with N hl hn
  have ht := mul_le_mul_of_nonneg_left hl he.le
  rw [← mul_assoc,mul_div_cancel₀ _ he.ne'] at ht
  have hu := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (level_real N) 2) ht
    (by positivity) (sq_nonneg _)
  rw [power_pow hn] at hu
  have hv : power N (0.499*↑(2:ℕ)) * power N 0.002 = (N:ℝ) := by
    rw [power_mul hn,show (0.499:ℝ)*↑(2:ℕ)+0.002=1 by norm_num,power_one]
  linarith only [hu,congrArg (fun x => ε*x) hv]

theorem prime_model_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
    (level N:ℝ)*(48*logn N^2*power N 0.5001) ≤ ε*N := by
  filter_upwards [absorb_log 2 (48/ε) (by norm_num : (0:ℝ)<0.0009),
    eventually_gt_atTop 0] with N hl hn
  have ht := mul_le_mul_of_nonneg_left hl he.le
  rw [← mul_assoc,mul_div_cancel₀ _ he.ne'] at ht
  have hu := mul_le_mul (level_real N)
    (mul_le_mul_of_nonneg_right ht (power_nonneg N 0.5001))
    (mul_nonneg (by positivity) (power_nonneg _ _)) (power_nonneg _ _)
  apply hu.trans_eq
  rw [mul_assoc ε,mul_left_comm _ ε,power_mul hn,power_mul hn]
  norm_num [power]

end K3
end

/-! The common principal term at a nonzero shift. The estimate is
uniform over the first residue class, the direction of the second
variable, and the two endpoints of the interval. -/
noncomputable section
open Filter Finset
namespace K3

def CommonError (N Q : ℕ) (ε : ℝ) : Prop :=
  ∀ L U h a : ℕ, ∀ f : ℕ → ℕ, NearFull N L U → Aligned L U h f →
    0 < h → h ≤ N → a.Coprime Q →
    |(Q.totient:ℝ)*primeModel N L U Q a f - N*series Q h| ≤ ε*N ∧
    |(Q:ℝ)*modelPair (level N) Q L U a f - N*series Q h| ≤ ε*N

theorem divide_remainder {N : ℕ} {C x w s z ε : ℝ} (hC : 0 < C)
    (h : |x - w/C*s| ≤ (ε/2/C)*N) (hv : |w*s - z| ≤ ε/2*N) :
    |C*x - z| ≤ ε*N := by
  have he := mul_le_mul_of_nonneg_left h hC.le
  have hm : C* (ε/2/C*N) = ε/2*N := by field_simp
  rw [hm,← abs_of_pos hC,← abs_mul] at he
  have he' : C*(x-w/|C| * s) = C*x-w*s := by rw [abs_of_pos hC];field_simp
  rw [he'] at he
  have ht := (abs_add_le _ _).trans (add_le_add he hv)
  rw [sub_add_sub_cancel] at ht
  exact ht.trans_eq (by ring)

theorem common_error {b : ℕ} (hb : 2 ≤ b) (h : ProgressionError)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, CommonError N (2*primorialOdd b) ε := by
  let Q := 2*primorialOdd b
  have hp : 0 < Q := Nat.mul_pos (by decide) (primorialOdd_pos b)
  have ht : (0:ℝ) < (Q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp
  have hQ : (0:ℝ) < Q := by exact_mod_cast hp
  have hl := model_pair_small (show (0:ℝ)<ε/2/Q by positivity)
  have hu := prime_model_small (show (0:ℝ)<ε/2/Q.totient by positivity)
  filter_upwards [hl,hu,scale_error,scaleE_limit.eventually (gt_mem_nhds (half_pos he)),
    lengths_normal,level_product Q,prime_control h,logn_top.eventually (eventually_ge_atTop 1),
    sqrt_cut,eventually_gt_atTop 0] with N h1 h2 h3 h4 h5 h6 h7 h8 h9 hn
  intro L U r a f hr hf hr1 hrN ha
  have hcost := (mul_le_mul_of_nonneg_right (show scaleE N ≤ ε/2 from le_of_lt h4)
    (Nat.cast_nonneg (α:=ℝ) N))
  have hv := h3 b r hb hr1 hrN
  obtain ⟨hx,hy⟩ := h5 L U hr
  exact ⟨divide_remainder ht ((primeModel_error hf hn h8 h9 h7 hr.upper hp ha h6).trans h2)
    ((hv _ hy).trans hcost),divide_remainder hQ
    ((modelPair_error a hf hr.order hp (level_le N) h8).trans h1)
    ((hv _ hx).trans hcost)⟩

theorem fixed_ratio_twice {q : ℕ} (ho : Odd q) : kappa (2*q) = 2*kappa q := by
  rw [kappa_mul (Nat.coprime_two_left.mpr ho)]
  norm_num [kappa,Nat.totient_two]

theorem reduce_half {q N : ℕ} [NeZero q] (ho : Odd q) (hn : 0 < N)
    {x y z : ℝ} :
    (q:ℝ)*(kappa (2*q)*x)/(2*N) - kappa q*kappa q*z =
      (kappa q)^2 * (((2*q).totient:ℝ)*x - N*z)/N ∧
    (q:ℝ)*(kappa (2*q)^2*y)/(2*N) - kappa q*kappa q*z =
      (kappa q)^2 * (((↑(2*q:ℕ)):ℝ)*y - N*z)/N := by
  rw [fixed_ratio_twice ho,Nat.totient_mul (Nat.coprime_two_left.mpr ho),
    Nat.totient_two,one_mul,Nat.cast_mul,Nat.cast_ofNat]
  have hu := Nat.totient_pos.mpr (NeZero.pos q)
  unfold kappa
  constructor <;> field_simp

theorem reduce_error {q N : ℕ} [NeZero q] (hn : 0 < N) {x ε : ℝ}
    (h : |x| ≤ ε / kappa q ^2 * N) :
    |kappa q ^2 * x / (N:ℝ)| ≤ ε := by
  have hp := kappa_pos q
  have hN : (0:ℝ) < N := by positivity
  rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_pos hN, div_le_iff₀ hN]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (by field_simp)

end K3
end

/-! Relating the odd lift of the shifted class to the local factors
in the difference and reflection cases. -/
noncomputable section
open Finset
open scoped Classical
namespace K3

structure Profile (N q L U a j : ℕ) (x : ZMod q) (p : ℕ → ℕ) : Prop where
  upper : U ≤ N
  image : ∀ n ∈ Ioc L U, 1 ≤ p n ∧ p n ≤ N
  unitLaw : ∀ n ∈ Ioc L U, n ≡ a [MOD 2*q] → ((p n).Coprime (2*q) ↔ allowed q x j)

theorem power_even {i : ℕ} (hi : 1 ≤ i) : Even ((2:ℕ)^i) :=
  even_two.pow_of_ne_zero (by omega)

theorem lift_D {N q a i j : ℕ} [NeZero q] {x : ZMod q}
    (hn : 3*2^length N < N) (hi : i ∈ Icc 1 (length N)) (hj : j ∈ Icc 1 (length N))
    (ha : liftClass q i a x) :
    Profile N q (loD i j) (hiD N i j) a j x (secondD i j) := by
  refine ⟨(range_D hn hi hj).upper,?_,?_⟩
  · intro n h
    have hu := ((D_equiv hn hi hj).mp h).2.2
    exact ⟨Nat.sub_pos_of_lt hu.1,hu.2⟩
  · intro n h hna
    obtain ⟨ho,hx⟩ := (ha n).mp hna
    have hu := ((D_equiv hn hi hj).mp h).2.2.1
    have hp : Odd (secondD i j n) :=
      Nat.Odd.sub_even hu.le (ho.add_even (power_even (mem_Icc.mp hi).1))
        (power_even (mem_Icc.mp hj).1)
    apply lift_allowed hp
    rw [secondD,Nat.cast_sub hu.le,hx,Nat.cast_pow,Nat.cast_ofNat]

theorem shift_even {N δ : ℕ} (hd : shifts N δ) : Even δ := by
  rcases hd with rfl|⟨k,hk,rfl⟩
  · exact ⟨0,rfl⟩
  · exact power_even (mem_Icc.mp hk).1

theorem lift_S {N q a δ i j : ℕ} [NeZero q] {x : ZMod q}
    (hev : Even N) (hd : shifts N δ) (hn : δ+2^i+2^j < N)
    (hi : i ∈ Icc 1 (length N)) (hj : j ∈ Icc 1 (length N))
    (ha : liftClass q i a x) :
    Profile N q 0 (shiftS N δ i j - 1) a j ((N:ZMod q)-δ-x)
      (fun n => shiftS N δ i j - n) := by
  have h1 : shiftS N δ i j ≤ N :=
    (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
  have hp : 0 < shiftS N δ i j := by unfold shiftS;omega
  refine ⟨(Nat.sub_le _ _).trans h1,?_,?_⟩
  · intro n h
    have ht := (mem_Ioc.mp h).2
    exact ⟨Nat.sub_pos_of_lt (by omega),(Nat.sub_le _ _).trans h1⟩
  · intro n h hna
    obtain ⟨ho,hx⟩ := (ha n).mp hna
    have ht := (mem_Ioc.mp h).2
    have hm : n ≤ shiftS N δ i j := by omega
    have hS : Even (shiftS N δ i j) :=
      ((hev.tsub (shift_even hd)).tsub (power_even (mem_Icc.mp hi).1)).tsub
        (power_even (mem_Icc.mp hj).1)
    have h2 := Nat.Even.sub_odd hm hS ho
    apply lift_allowed h2
    have h₁ := Int.natCast_nonneg (2^i)
    have h₂ := Int.natCast_nonneg (2^j)
    rw [Nat.cast_sub hm,shiftS, Nat.cast_sub (by omega : 2^j ≤ N-δ-2^i),
      Nat.cast_sub (by omega : 2^i ≤ N-δ),Nat.cast_sub (by omega : δ ≤ N),← hx]
    push_cast
    ring

theorem class_unit {q a n : ℕ} (h : n ≡ a [MOD 2*q]) :
    n.Coprime (2*q) ↔ a.Coprime (2*q) := by
  rw [Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,h.gcd_eq]

theorem profile_zeros {N q L U a j : ℕ} {x : ZMod q} {p : ℕ → ℕ}
    (hp : Profile N q L U a j x p) (h : ¬ (a.Coprime (2*q) ∧ allowed q x j))
    {f g : ℕ → ℝ} (hf : AdmissibleSupport N q f) (hg : AdmissibleSupport N q g) :
    normalizedClass N q L U a f g p = 0 := by
  have he : classSum L U (2*q) a (fun n => f n*g (p n)) = 0 := by
    refine sum_eq_zero fun n hn => ?_
    obtain ⟨hn,hna⟩ := mem_filter.mp hn
    by_contra hne
    have h1 := (class_unit hna).mp (hf n (left_ne_zero_of_mul hne)).2.2
    have h2 := (hp.unitLaw n hn hna).mp (hg (p n) (right_ne_zero_of_mul hne)).2.2
    exact h ⟨h1,h2⟩
  rw [normalizedClass,he,mul_zero,zero_div]

theorem model_good {N q n : ℕ} (hn : 1 ≤ n ∧ n ≤ N) (hc : n.Coprime (2*q)) :
    model N q n = kappa (2*q)*unscaled (level N) (2*q) n := by
  rw [model_agrees _ (mem_Icc.mpr hn),modelWeight,ite_eq_left hc]
  rfl

theorem profile_prime {N q L U a j : ℕ} {x : ZMod q} {p : ℕ → ℕ}
    (hp : Profile N q L U a j x p) (hu : allowed q x j) :
    normalizedClass N q L U a (P N) (model N q) p =
      (q:ℝ)*(kappa (2*q) * primeModel N L U (2*q) a p)/(2*N) := by
  unfold normalizedClass primeModel classSum
  rw [mul_sum (a:=kappa (2*q))]
  refine congrArg (fun v : ℝ => q*v/(2*N)) (sum_congr rfl fun n hn => ?_)
  obtain ⟨hn,hna⟩ := mem_filter.mp hn
  dsimp only
  rw [model_good (hp.image n hn) ((hp.unitLaw n hn hna).mpr hu)]
  ring

theorem profile_model {N q L U a j : ℕ} {x : ZMod q} {p : ℕ → ℕ}
    (hp : Profile N q L U a j x p) (ha : a.Coprime (2*q)) (hu : allowed q x j) :
    normalizedClass N q L U a (model N q) (model N q) p =
      (q:ℝ)*(kappa (2*q)^2 * modelPair (level N) (2*q) L U a p)/(2*N) := by
  unfold normalizedClass modelPair classSum
  rw [mul_sum (a:=kappa (2*q)^2)]
  refine congrArg (fun v : ℝ => q*v/(2*N)) (sum_congr rfl fun n hn => ?_)
  obtain ⟨hn,hna⟩ := mem_filter.mp hn
  have hn' : 1 ≤ n ∧ n ≤ N :=
    ⟨lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2.trans hp.upper⟩
  dsimp only
  rw [model_good hn' ((class_unit hna).mpr ha),
    model_good (hp.image n hn) ((hp.unitLaw n hn hna).mpr hu)]
  ring

end K3
end

/-! §3. The mixed terms and the terms with two copies of the model.
There are no hypotheses on any correlations in this proof. -/
noncomputable section
open Finset Filter
namespace K3

theorem profile_approx {N q L U a i j h : ℕ} [NeZero q] {x y : ZMod q}
    {p : ℕ → ℕ} {ε : ℝ} (he : 0 < ε) (ho : Odd q) (hn : 0 < N)
    (hs : AdmissibleSupport N q (P N)) (hr : NearFull N L U)
    (hf : Aligned L U h p) (hh : 0 < h) (hN : h ≤ N) (hp : Profile N q L U a j y p)
    (hx : a.Coprime (2*q) ↔ allowed q x i) (hc : CommonError N (2*q) (ε/kappa q^2)) :
    |normalizedClass N q L U a (P N) (model N q) p -
      series (2*q) h * (rho q i x * rho q j y)| ≤ ε ∧
    |normalizedClass N q L U a (model N q) (model N q) p -
      series (2*q) h * (rho q i x * rho q j y)| ≤ ε := by
  by_cases hu : a.Coprime (2*q) ∧ allowed q y j
  · obtain ⟨ha,hb⟩ := hu
    have hx' : rho q i x = kappa q := ite_eq_left (hx.mp ha)
    have hy' : rho q j y = kappa q := ite_eq_left hb
    have h1 := hc L U h a p hr hf hh hN ha
    obtain ⟨e₁,e₂⟩ := reduce_half ho hn (x:=primeModel N L U (2*q) a p)
      (y:=modelPair (level N) (2*q) L U a p) (z:=series (2*q) h)
    rw [profile_prime hp hb,profile_model hp ha hb,hx',hy',mul_comm (series _ _),e₁,e₂]
    exact ⟨reduce_error hn h1.1,reduce_error hn h1.2⟩
  · have hz : rho q i x * rho q j y = 0 := by
      by_cases ha : a.Coprime (2*q)
      · simp [rho, show ¬ allowed q y j from fun h' => hu ⟨ha,h'⟩]
      · simp [rho,mt hx.mpr ha]
    rw [profile_zeros hp hu hs (model_support _ _),
      profile_zeros hp hu (model_support _ _) (model_support _ _),hz]
    simp [he.le]

theorem mixed_classes {b : ℕ} (hb : 2 ≤ b) (h : ProgressionError) :
    MixedClasses (primorialOdd b) := by
  intro ε he
  let q := primorialOdd b
  have ho : Odd q := primorialOdd_odd b
  have hk : 0 < kappa q := kappa_pos _
  have hc := common_error hb h (show 0 < ε/kappa q^2 by positivity)
  unfold EventuallyEven
  filter_upwards [three_small,prime_support q,hc,eventually_gt_atTop 0] with N hn hs hu hN hev
  intro i hi j hj
  have hm := model_support N q
  constructor
  · intro hij
    suffices ∀ x : ZMod q,
        |classD N q (P N) (model N q) i j x - kernelD q i j x| ≤ ε ∧
        |classD N q (model N q) (model N q) i j x - kernelD q i j x| ≤ ε from
      ⟨fun x => (this x).1,fun x => (this x).2⟩
    intro x
    obtain ⟨a,ha,hx,hl⟩ := lift_odd ho i x
    rw [D_class hn hi hj hl hs hm,D_class hn hi hj hl hm hm]
    exact profile_approx he ho hN hs (range_D hn hi hj) (aligned_D N i j)
      (difference_positive hij) (diff_power_le N hn hi hj) (lift_D hn hi hj hl)
      (lift_allowed ha hx) hu
  · intro δ hd
    suffices ∀ x : ZMod q,
        |classS N q (P N) (model N q) δ i j x - kernelS N q δ i j x| ≤ ε ∧
        |classS N q (model N q) (model N q) δ i j x - kernelS N q δ i j x| ≤ ε from
      ⟨fun x => (this x).1,fun x => (this x).2⟩
    intro x
    obtain ⟨a,ha,hx,hl⟩ := lift_odd ho i x
    have hl' : liftClass q i a x := hl
    have hr := shifts_range N δ i j hn hd hi hj
    have hp : 0 < shiftS N δ i j := by unfold shiftS;omega
    have hq : shiftS N δ i j ≤ N :=
      (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
    rw [S_class hr hl' hs hm,S_class hr hl' hm hm]
    exact profile_approx he ho hN hs (range_S hn hd hi hj)
      (aligned_reflect (Nat.sub_le _ 1)) hp hq (lift_S hev hd hr hi hj hl')
      (lift_allowed ha hx) hu

end K3
end

/-! The Selberg sum on the diagonal. Multiplication of the coefficients
by n allows us to remove the harmonic sequence by ordinary Möbius
inversion. We then divide by n again. -/
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace K3

def selbergNum (Q : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => (n:ℝ)*shortTerm Q 0 n,by simp⟩

def deltaNum (Q : ℕ) : ArithmeticFunction ℝ :=
  selbergNum Q * (μ : ArithmeticFunction ℝ)

def selbergCoeff (Q : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => deltaNum Q n / (n:ℝ),by simp⟩

theorem selbergNum_mul (Q : ℕ) : (selbergNum Q).IsMultiplicative := by
  refine ⟨by simp [selbergNum,short_one],?_⟩
  intro a b h
  simp only [selbergNum,coe_mk, Nat.cast_mul,← ramAF_apply,
    (ram_multiplicative Q 0).map_mul_of_coprime h]
  ring

theorem deltaNum_mul (Q : ℕ) : (deltaNum Q).IsMultiplicative :=
  (selbergNum_mul Q).mul isMultiplicative_moebius.intCast

theorem selbergCoeff_mul (Q : ℕ) : (selbergCoeff Q).IsMultiplicative := by
  refine ⟨by simp [selbergCoeff,(deltaNum_mul Q).map_one],?_⟩
  intro a b h
  simp only [selbergCoeff,coe_mk, (deltaNum_mul Q).map_mul_of_coprime h, Nat.cast_mul]
  rw [mul_div_mul_comm]

theorem selbergNum_sum (Q n : ℕ) :
    ∑ d ∈ n.divisors, deltaNum Q d = selbergNum Q n := by
  rw [← coe_mul_zeta_apply,deltaNum,mul_assoc,coe_moebius_mul_coe_zeta,mul_one]

theorem deltaNum_prime_pow (Q : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    deltaNum Q (p^(k+1)) = selbergNum Q (p^(k+1)) - selbergNum Q (p^k) := by
  rw [← selbergNum_sum,← selbergNum_sum,Nat.sum_divisors_prime_pow hp,
    Nat.sum_divisors_prime_pow hp,sum_range_succ,add_sub_cancel_left]

theorem selbergNum_large (Q : ℕ) {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 2 ≤ k) :
    selbergNum Q (p^k) = 0 := by
  have h0 : k ≠ 0 := by omega
  have h1 : k ≠ 1 := by omega
  simp [selbergNum,shortTerm,kernelMu,normalizedMu,mu,moebius_apply_prime_pow hp h0,h1]

theorem selbergNum_prime (Q : ℕ) {p : ℕ} (hp : p.Prime) :
    selbergNum Q p = if p ∣ Q then 0 else (p:ℝ)/(p-1:ℝ) := by
  have hn : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hu : (p:ℝ)-1 ≠ 0 := by linarith
  by_cases hd : p ∣ Q
  · simp [selbergNum,shortTerm,kernelMu,hp.coprime_iff_not_dvd,hd]
  · simp [selbergNum,shortTerm,kernelMu,hp.coprime_iff_not_dvd,hd,normalizedMu,mu,
      moebius_apply_prime hp,ram_zero hp.pos,Nat.totient_prime hp,Nat.cast_sub hp.one_le]
    field_simp

theorem selbergCoeff_large (Q : ℕ) {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 3 ≤ k) :
    selbergCoeff Q (p^k) = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [selbergCoeff,coe_mk,deltaNum_prime_pow Q hp,
      selbergNum_large Q hp (by omega : 2 ≤ k+1),
      selbergNum_large Q hp (by omega : 2 ≤ k),sub_self,zero_div]

theorem selbergCoeff_prime (Q : ℕ) {p : ℕ} (hp : p.Prime) :
    selbergCoeff Q p = if p ∣ Q then -(p:ℝ)⁻¹ else 1/((p:ℝ)*(p-1:ℝ)) := by
  have he := deltaNum_prime_pow Q hp 0
  rw [pow_zero,pow_one,(selbergNum_mul Q).map_one,selbergNum_prime Q hp] at he
  have hn : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have h1 : (p:ℝ)-1 ≠ 0 := by linarith
  have h0 : (p:ℝ) ≠ 0 := by linarith
  simp only [selbergCoeff,coe_mk,he]
  split <;> field_simp <;> ring

theorem selbergCoeff_sq (Q : ℕ) {p : ℕ} (hp : p.Prime) :
    selbergCoeff Q (p^2) = if p ∣ Q then 0 else -(1/((p:ℝ)*(p-1:ℝ))) := by
  have he := deltaNum_prime_pow Q hp 1
  rw [pow_one,selbergNum_large Q hp (by decide),selbergNum_prime Q hp] at he
  have hn : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have h1 : (p:ℝ)-1 ≠ 0 := by linarith
  have h0 : (p:ℝ) ≠ 0 := by linarith
  simp only [selbergCoeff,coe_mk,he,Nat.cast_pow]
  split <;> field_simp <;> ring

theorem selbergCoeff_local (Q : ℕ) {p : ℕ} (hp : p.Prime) :
    ∑' j : ℕ, selbergCoeff Q (p^j) = if p ∣ Q then 1-(p:ℝ)⁻¹ else 1 := by
  rw [tsum_eq_sum (s:=range 3)]
  · simp only [sum_range_succ,range_zero,sum_empty,zero_add,pow_zero,
      (selbergCoeff_mul Q).map_one,pow_one,selbergCoeff_prime Q hp,selbergCoeff_sq Q hp]
    split <;> ring
  · intro j hj
    exact selbergCoeff_large Q hp (le_of_not_gt (mt mem_range.mpr hj))

end K3
end

/-! Absolute convergence of the coefficients of the harmonic convolution.
Finite Euler products for smooth numbers suffice to dominate all prefixes. -/
noncomputable section
open Finset ArithmeticFunction Filter
open scoped Topology
namespace K3

theorem selberg_abs_local (Q : ℕ) {p : ℕ} (hp : p.Prime) :
    ∑' j : ℕ, |selbergCoeff Q (p^j)| =
      1 + if p ∣ Q then (p:ℝ)⁻¹ else 2/((p:ℝ)*(p-1:ℝ)) := by
  have hn : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have h₁ : 0 < (p:ℝ)-1 := by linarith
  rw [tsum_eq_sum (s:=range 3)]
  · simp only [sum_range_succ,range_zero,sum_empty,zero_add,pow_zero,
      (selbergCoeff_mul Q).map_one,abs_one,pow_one,selbergCoeff_prime Q hp,selbergCoeff_sq Q hp]
    split
    · rw [abs_neg,abs_of_nonneg (by positivity),abs_zero,add_zero]
    · rw [abs_neg,abs_of_nonneg (by positivity)]
      ring
  · intro j hj
    rw [selbergCoeff_large Q hp (le_of_not_gt (mt mem_range.mpr hj)),abs_zero]

def selbergMajorant (Q p : ℕ) : ℝ := ((Q:ℝ)+4)*((p:ℝ)^2)⁻¹

theorem selberg_majorize {Q : ℕ} (hQ : 0 < Q) {p : ℕ} (hp : p.Prime) :
    ∑' j : ℕ, |selbergCoeff Q (p^j)| ≤ 1 + selbergMajorant Q p := by
  rw [selberg_abs_local Q hp,selbergMajorant]
  have hn : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have h₁ : 0 < (p:ℝ)-1 := by linarith
  have h₂ : 0 < (p:ℝ) := by linarith
  apply add_le_add_right
  split
  · next hd =>
      have h : (p:ℝ) ≤ Q := by exact_mod_cast Nat.le_of_dvd hQ hd
      field_simp
      linarith
  · have h := mul_nonneg (Nat.cast_nonneg (α:=ℝ) Q) h₁.le
    field_simp
    linarith

theorem selberg_smooth {Q : ℕ} (hQ : 0 < Q) (M : ℕ) :
    Summable (fun n : M.smoothNumbers => |selbergCoeff Q n|) ∧
      (∑' n : M.smoothNumbers, |selbergCoeff Q n|) ≤
        Real.exp (∑' p, selbergMajorant Q p) := by
  have hmul : ∀ {a b : ℕ}, a.Coprime b →
      |selbergCoeff Q (a*b)| = |selbergCoeff Q a| * |selbergCoeff Q b| :=
    fun ha => by rw [(selbergCoeff_mul Q).map_mul_of_coprime ha,abs_mul]
  have hone : |selbergCoeff Q 1| = 1 := by rw [(selbergCoeff_mul Q).map_one,abs_one]
  have hp {p : ℕ} (h : p.Prime) :
      Summable fun j : ℕ => ‖|selbergCoeff Q (p^j)|‖ := by
    refine summable_of_ne_finset_zero (s:=range 3) fun j hj => ?_
    rw [selbergCoeff_large Q h (le_of_not_gt (mt mem_range.mpr hj)),abs_zero,norm_zero]
  have hs := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f:=fun n => |selbergCoeff Q n|) hone hmul hp M
  have huz : ∀ p, 0 ≤ selbergMajorant Q p := fun p => by unfold selbergMajorant;positivity
  have hu : Summable (selbergMajorant Q) :=
    (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left _
  refine ⟨hs.2.summable,?_⟩
  rw [hs.2.tsum_eq]
  exact (prod_le_prod₀ (s:=M.primesBelow) (f:=fun p => ∑' j : ℕ, |selbergCoeff Q (p^j)|)
    (g:=fun p => 1+selbergMajorant Q p) (fun _ _ => tsum_nonneg fun _ => abs_nonneg _)
    (fun _ h => selberg_majorize hQ (Nat.mem_primesBelow.mp h).2)).trans
    ((Real.prod_one_add_le_exp_sum _ huz).trans
      (Real.exp_le_exp.mpr (hu.sum_le_tsum _ (fun p _ => huz p))))

theorem selberg_summable {Q : ℕ} (hQ : 0 < Q) :
    Summable fun n => ‖selbergCoeff Q n‖ := by
  apply summable_of_sum_range_le (c:=Real.exp (∑' p, selbergMajorant Q p))
    (fun _ => norm_nonneg _)
  intro M
  let s := (range M).erase 0
  let f : s → M.smoothNumbers := fun n =>
    ⟨n,Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero (mem_erase.mp n.prop).1)
      (mem_range.mp (mem_erase.mp n.prop).2)⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun n : M.smoothNumbers => n.val) h)
  obtain ⟨hs,hu⟩ := selberg_smooth hQ M
  refine le_trans ?_ ((hs.sum_le_tsum (s.attach.image f)
    (fun _ _ => abs_nonneg _)).trans hu)
  rw [sum_image hf.injOn]
  have he : (∑ n ∈ s.attach, |selbergCoeff Q ↑(f n)|) =
      ∑ n ∈ s, |selbergCoeff Q n| := sum_attach s (fun n => |selbergCoeff Q n|)
  rw [he]
  simp only [Real.norm_eq_abs]
  exact le_of_eq (sum_subset (erase_subset _ _) (fun n h hn => by
    have hz : n = 0 := by by_contra h';exact hn (mem_erase.mpr ⟨h',h⟩)
    rw [hz,ArithmeticFunction.map_zero,abs_zero])).symm

end K3
end

/-! Evaluation of the Euler product at zero and the exact harmonic
convolution for a finite cutoff, with H₀ = 0. -/
noncomputable section
open Finset Filter
open scoped Topology
namespace K3

theorem selberg_product {Q M : ℕ} (hQ : 0 < Q) (hM : Q < M) :
    (∏ p ∈ M.primesBelow, ∑' j : ℕ, selbergCoeff Q (p^j)) =
      (Q.totient:ℝ)/Q := by
  have hs : Q.primeFactors ⊆ M.primesBelow := by
    intro p hp
    obtain ⟨ha,hb,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesBelow.mpr ⟨(Nat.le_of_dvd hQ hb).trans_lt hM,ha⟩
  have he : (Q.totient:ℝ) = (Q:ℝ) * ∏ p ∈ Q.primeFactors, (1-(p:ℝ)⁻¹) := by
    have h := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors Q)
    simpa only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_prod,Rat.cast_sub,
      Rat.cast_one,Rat.cast_inv] using h
  rw [he,mul_div_cancel_left₀ _ (by positivity : (Q:ℝ) ≠ 0)]
  have hz : ∀ p ∈ M.primesBelow, p ∉ Q.primeFactors →
      ∑' j : ℕ, selbergCoeff Q (p^j) = 1 := by
    intro p hp hn
    have h := (Nat.mem_primesBelow.mp hp).2
    rw [selbergCoeff_local Q h,ite_eq_right (fun hd => hn
      (Nat.mem_primeFactors.mpr ⟨h,hd,hQ.ne'⟩))]
  rw [← prod_subset hs hz]
  exact prod_congr rfl fun p hp => by
    rw [selbergCoeff_local Q (Nat.mem_primeFactors.mp hp).1,
      ite_eq_left (Nat.mem_primeFactors.mp hp).2.1]

theorem selberg_total {Q : ℕ} (hQ : 0 < Q) :
    ∑' d, selbergCoeff Q d = (Q.totient:ℝ)/Q := by
  have ht := (selbergCoeff_mul Q).eulerProduct (selberg_summable hQ)
  have he := tendsto_const_nhds (α:=ℕ) (x:=(Q.totient:ℝ)/Q) (f:=atTop)
  refine tendsto_nhds_unique ht (he.congr' ?_)
  filter_upwards [eventually_gt_atTop Q] with M hm
  exact (selberg_product hQ hm).symm

theorem diagonal_term (Q : ℕ) {n : ℕ} (hn : 0 < n) :
    shortTerm Q 0 n = ∑ d ∈ n.divisors, selbergCoeff Q d * ((↑(n/d:ℕ):ℝ))⁻¹ := by
  have he : shortTerm Q 0 n = selbergNum Q n / n := by
    simp only [selbergNum,ArithmeticFunction.coe_mk,mul_div_cancel_left₀ _ (by positivity :
      (n:ℝ) ≠ 0)]
  rw [he,← selbergNum_sum,sum_div]
  refine sum_congr rfl fun d hd => ?_
  have hm : (n:ℝ) = (d:ℝ) * (↑(n/d:ℕ):ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)).symm
  simp only [selbergCoeff,ArithmeticFunction.coe_mk,div_eq_mul_inv,hm,mul_inv,mul_assoc]

theorem selberg_harmonic (R Q : ℕ) :
    shortSeries R Q 0 = ∑ d ∈ Icc 1 R, selbergCoeff Q d * (harmonic (R/d):ℝ) := by
  have he := divisor_grid R (fun d k => selbergCoeff Q d * (k:ℝ)⁻¹)
  rw [shortSeries,sum_congr rfl (fun n hn => diagonal_term Q (mem_Icc.mp hn).1),he]
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,mul_sum]

theorem selberg_tsum (R Q : ℕ) :
    shortSeries R Q 0 = ∑' d, selbergCoeff Q d * (harmonic (R/d):ℝ) := by
  rw [selberg_harmonic,tsum_eq_sum (s:=Icc 1 R)]
  intro d hd
  by_cases h : d = 0
  · simp [h]
  · have ht : R < d := by rw [mem_Icc] at hd;omega
    simp [Nat.div_eq_of_lt ht]

end K3
end

/-! Passage from the finite Selberg sum to the diagonal coefficient.
The cutoff is exactly the integer part of N^(1/2-ξ), so the limiting
logarithm is on the N scale. -/
noncomputable section
open Finset Filter
open scoped Topology
namespace K3

def harmonicRatio (N d : ℕ) : ℝ := (harmonic (level N / d):ℝ) / logn N

theorem harmonicRatio_bounds {N : ℕ} (hn : 1 ≤ logn N) (d : ℕ) :
    0 ≤ harmonicRatio N d ∧ harmonicRatio N d ≤ 2 := by
  have h := zero_lt_one.trans_le hn
  unfold harmonicRatio
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
  exact ⟨div_nonneg (sum_nonneg fun _ _ => by positivity) h.le,
    (div_le_iff₀ h).mpr (harmonic_le_log ((Nat.div_le_self _ _).trans (level_le N)) hn)⟩

theorem harmonicRatio_limit {d : ℕ} (hd : 0 < d) :
    Tendsto (fun N => harmonicRatio N d) atTop (𝓝 (1/2-0.001)) := by
  let r : ℝ := 1/2-0.001
  have hc : Tendsto (fun N : ℕ => logn d / logn N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply] using logn_top.inv_tendsto_atTop.const_mul (logn d)
  have hu : Tendsto (fun N => (1:ℝ) / logn N) atTop (𝓝 0) := by
    simp only [one_div];exact logn_top.inv_tendsto_atTop
  have hl : Tendsto (fun N => r - logn d / logn N) atTop (𝓝 r) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=r)).sub hc
  have hh := hl.add hu
  rw [add_zero] at hh
  have hb : ∀ᶠ N : ℕ in atTop, r - logn d / logn N ≤ harmonicRatio N d ∧
      harmonicRatio N d ≤ r - logn d / logn N + 1/logn N := by
    filter_upwards [logn_pos,eventually_gt_atTop 0,
      const_power d (show 0 < r by norm_num [r])] with N hp hn h
    have hd' : 0 < (d:ℝ) := by positivity
    have h1 : 1 ≤ power N r / d := (one_le_div hd').mpr h
    have e : Real.log (power N r / d) = r * logn N - logn d := by
      rw [Real.log_div (power_pos hn r).ne' hd'.ne',power,Real.log_rpow (by positivity)]
    have h2 := log_le_harmonic_floor _ (zero_le_one.trans h1)
    have h3 := harmonic_floor_le_one_add_log _ h1
    rw [Nat.floor_div_natCast,e] at h2 h3
    have he : r - logn d/logn N = (r*logn N - logn d)/logn N := by
      rw [sub_div,mul_div_cancel_right₀ _ hp.ne']
    rw [he,← add_div]
    exact ⟨div_le_div_of_nonneg_right h2 hp.le,
      div_le_div_of_nonneg_right (h3.trans_eq (add_comm _ _)) hp.le⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

theorem selberg_limit {Q : ℕ} (hQ : 0 < Q) :
    Tendsto (fun N => shortSeries (level N) Q 0 / logn N) atTop
      (𝓝 ((Q.totient:ℝ) / Q * (1/2-0.001))) := by
  let f := fun N d => selbergCoeff Q d * harmonicRatio N d
  have hf (d : ℕ) : Tendsto (fun N => f N d) atTop
      (𝓝 (selbergCoeff Q d * (1/2-0.001))) := by
    by_cases hd : d = 0
    · subst d
      simp [f]
    · exact (harmonicRatio_limit (Nat.pos_of_ne_zero hd)).const_mul _
  have hb : ∀ᶠ N : ℕ in atTop, ∀ d, ‖f N d‖ ≤ ‖selbergCoeff Q d‖ * 2 := by
    filter_upwards [logn_top.eventually (eventually_ge_atTop 1)] with N hn
    intro d
    have ht := harmonicRatio_bounds hn d
    unfold f
    rw [norm_mul,Real.norm_eq_abs (harmonicRatio N d),
      abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left ht.2 (norm_nonneg _)
  have hs := tendsto_tsum_of_dominated_convergence
    (f:=f) (g:=fun d => selbergCoeff Q d * (1/2-0.001))
    ((selberg_summable hQ).mul_right 2) hf hb
  rw [tsum_mul_right,selberg_total hQ] at hs
  refine hs.congr fun N => ?_
  simp only [f,harmonicRatio,← mul_div_assoc,selberg_tsum,tsum_div_const]

end K3
end

/-! A uniform diagonal estimate for a single reduced residue class.
All three sums are taken on the whole interval (0,N]. -/
noncomputable section
open Filter Finset
open scoped Topology
namespace K3

def selbergRate (Q : ℕ) : ℝ := (Q.totient:ℝ) / Q * (1/2-0.001)

theorem normal_whole (N : ℕ) : NearFull N 0 N := by
  exact ⟨Nat.zero_le _,le_rfl,Or.inl (by simp)⟩

theorem align_id (N : ℕ) : Aligned 0 N 0 id := by
  intro d _
  exact ⟨0,rfl,fun n _ => Nat.modEq_zero_iff_dvd.symm⟩

theorem selberg_normal {Q : ℕ} (hQ : 0 < Q) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ y, NormalLength N y →
      |y*shortSeries (level N) Q 0 - N*(logn N * selbergRate Q)| ≤ ε*logn N*N := by
  have h1 := (Metric.tendsto_nhds.mp (selberg_limit hQ)) (ε/4) (by positivity)
  have h2 : Tendsto (fun N => drift N * |selbergRate Q|) atTop (𝓝 0) := by
    simpa only [zero_mul] using drift_limit.mul_const |selbergRate Q|
  filter_upwards [h1,h2.eventually (gt_mem_nhds (half_pos he)),logn_pos]
    with N hs hd hn
  intro y hy
  have hu : |shortSeries (level N) Q 0 - logn N * selbergRate Q| ≤ ε/4*logn N := by
    rw [Real.dist_eq] at hs
    change |shortSeries (level N) Q 0 / logn N - selbergRate Q| < ε/4 at hs
    have hm := mul_le_mul_of_nonneg_right hs.le hn.le
    rw [← abs_of_pos hn,← abs_mul] at hm
    simp only [abs_of_pos hn,sub_mul,div_mul_cancel₀ _ hn.ne',mul_comm (selbergRate Q)] at hm
    exact hm
  have hd' : drift N * |selbergRate Q| ≤ ε/2 := le_of_lt hd
  have ht := mul_le_mul_of_nonneg_right hd' (show 0 ≤ logn N*(N:ℝ) by positivity)
  have e : y*shortSeries (level N) Q 0 - N*(logn N * selbergRate Q) =
      y*(shortSeries (level N) Q 0 - logn N * selbergRate Q) +
       (y-N)*(logn N * selbergRate Q) := by ring
  rw [e]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hy.1,abs_mul,abs_mul (logn N),abs_of_pos hn]
  have hm := mul_le_mul hy.2.1 hu (abs_nonneg _) (by positivity)
  have hv := mul_le_mul_of_nonneg_right hy.2.2
    (show 0 ≤ logn N * |selbergRate Q| by positivity)
  linarith only [ht,hm,hv]

theorem prime_residue_whole {Q : ℕ} (hQ : 0 < Q) (h : ProgressionError)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a, a.Coprime Q →
      |(Q.totient:ℝ)*classSum 0 N Q a (P N) - N| ≤ ε*N := by
  have hp : 0 < (Q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hu : 0 < ε/2/(Q.totient:ℝ) := by positivity
  filter_upwards [prime_control h,lengths_normal,drift_limit.eventually
    (gt_mem_nhds (half_pos he)),eventually_ge_atTop Q,
    const_power (8/(ε/2/Q.totient)) (show (0:ℝ) < 0.4999 by norm_num)]
    with N hc hg hd hq hr
  intro a ha
  have hn := hQ.trans_le hq
  refine divide_remainder hp (w:=primeLength N 0 N) (s:=1) ?_ ?_
  · rw [mul_one]
    apply (hc Q hQ hq a ha 0 N le_rfl).trans
    rw [div_le_iff₀ hu] at hr
    have ht := mul_le_mul_of_nonneg_right hr (power_nonneg N 0.5001)
    rw [mul_right_comm,power_mul hn,show (0.4999:ℝ)+0.5001=1 by norm_num,
      power_one,mul_comm (N:ℝ)] at ht
    exact ht
  · rw [mul_one]
    exact (hg 0 N (normal_whole N)).2.2.2.trans
      (mul_le_mul_of_nonneg_right (le_of_lt hd) (Nat.cast_nonneg _))

def DiagonalError (N Q : ℕ) (ε : ℝ) : Prop :=
  ∀ a : ℕ, a.Coprime Q →
    |(Q.totient:ℝ)*primeModel N 0 N Q a id - N*(logn N * selbergRate Q)| ≤ ε*logn N*N ∧
    |(Q:ℝ)*modelPair (level N) Q 0 N a id - N*(logn N * selbergRate Q)| ≤ ε*logn N*N

theorem diagonal_error {Q : ℕ} (hQ : 0 < Q) (h : ProgressionError)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, DiagonalError N Q ε := by
  have hp : 0 < (Q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hq : 0 < (Q:ℝ) := by positivity
  have hu := prime_model_small (show (0:ℝ) < ε/2/Q.totient by positivity)
  have hv := model_pair_small (show (0:ℝ) < ε/2/Q by positivity)
  filter_upwards [hu,hv,selberg_normal hQ (half_pos he),lengths_normal,
    prime_control h,level_product Q,sqrt_cut,logn_top.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0] with N h1 h2 h3 h4 h5 h6 h7 h8 hn
  intro a ha
  have hr := le_mul_of_one_le_right he.le h8
  have hb {C : ℝ} (hc : 0 < C) : ε/2/C*N ≤ ε*logn N/2/C*N := by gcongr
  obtain ⟨hm,ht⟩ := h4 0 N (normal_whole N)
  have hmain := h3 _ ht
  have hmain' := h3 _ hm
  rw [div_mul_eq_mul_div] at hmain hmain'
  exact ⟨divide_remainder hp
    ((primeModel_error (align_id N) hn h8 h7 h5 le_rfl hQ ha h6).trans
      (h1.trans (hb hp))) hmain,
    divide_remainder hq
      ((modelPair_error a (align_id N) (Nat.zero_le N) hQ (level_le N) h8).trans
        (h2.trans (hb hq))) hmain'⟩

end K3
end

/-! §3. The three diagonal asymptotics with the normalization q/(2N)
and a shift by 2^i. The lift modulo 2q includes the parity constraint. -/
noncomputable section
open Filter Finset
open scoped Classical
namespace K3

theorem prime_square_exact (N q a : ℕ) :
    normalizedClass N q 0 N a (P N) (P N) id =
      (q:ℝ)*(logn N*classSum 0 N (2*q) a (P N))/(2*N) := by
  unfold normalizedClass classSum
  rw [mul_sum (a:=logn N)]
  refine congrArg (fun t : ℝ => q*t/(2*N)) (sum_congr rfl fun n _ => ?_)
  by_cases h : admissible N n <;> simp [P,primeCount,h]

theorem prime_square_normal {N q : ℕ} [NeZero q] (ho : Odd q) (hn : 0 < N)
    (hl : 0 < logn N) {x ε : ℝ}
    (h : |((2*q).totient:ℝ)*x - N| ≤ ε/(kappa q/2)*N) :
    |(q:ℝ)*(logn N*x)/(2*N) - 1/2*logn N*kappa q| ≤ ε*logn N := by
  have hp : 0 < (q.totient:ℝ) :=
    by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hk := kappa_pos q
  have hN : (0:ℝ) < N := by positivity
  have he : (q:ℝ)*(logn N*x)/(2*N) - 1/2*logn N*kappa q =
      kappa q/2*logn N * (((2*q).totient:ℝ)*x-N)/N := by
    rw [Nat.totient_mul (Nat.coprime_two_left.mpr ho),Nat.totient_two,one_mul]
    unfold kappa
    field_simp
  rw [he,abs_div,abs_mul,abs_of_pos (by positivity : 0 < kappa q/2*logn N),
    abs_of_pos hN,div_le_iff₀ hN]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by field_simp)

theorem rate_identity {q : ℕ} [NeZero q] (ho : Odd q) (l : ℝ) :
    (1/4-0.001/2)*l*kappa q = kappa q*kappa q*(l*selbergRate (2*q)) := by
  have hq := NeZero.pos q
  have hp := Nat.totient_pos.mpr hq
  rw [selbergRate,Nat.totient_mul (Nat.coprime_two_left.mpr ho),Nat.totient_two,one_mul,
    Nat.cast_mul,Nat.cast_ofNat]
  unfold kappa
  field_simp
  ring

theorem class_diagonal {N q i a : ℕ} {x : ZMod q} (hn : 3*2^length N < N)
    (hi : i ∈ Icc 1 (length N)) (ha : liftClass q i a x)
    {f g : ℕ → ℝ} (hf : AdmissibleSupport N q f) (hg : AdmissibleSupport N q g) :
    classD N q f g i i x = normalizedClass N q 0 N a f g id := by
  rw [D_class hn hi hi ha hf hg,loD,hiD,Nat.sub_self,Nat.sub_zero]
  have he : secondD i i = id := by funext n;simp [secondD]
  rw [he]

theorem diagonal_asymptotics (q : ℕ) [NeZero q] (ho : Odd q) (h : ProgressionError) :
    DiagonalClasses q := by
  intro ε he
  have hq : 0 < 2*q := Nat.mul_pos (by decide) (NeZero.pos _)
  have hk := kappa_pos q
  have h1 := diagonal_error hq h (show 0 < ε/kappa q^2 by positivity)
  have h2 := prime_residue_whole hq h (show 0 < ε/(kappa q/2) by positivity)
  unfold EventuallyEven
  filter_upwards [h1,h2,prime_support q,three_small,logn_pos,length_gt_logn,
    eventually_gt_atTop 0] with N hd hp hs hn hl hL hN _
  intro i hi
  have hm := model_support N q
  suffices ∀ x : ZMod q,
      |classD N q (P N) (P N) i i x - 1/2 * logn N * rho q i x| ≤ ε*length N ∧
      |classD N q (P N) (model N q) i i x - (1/4-0.001/2)*logn N*rho q i x| ≤ ε*length N ∧
      |classD N q (model N q) (model N q) i i x -
        (1/4-0.001/2)*logn N*rho q i x| ≤ ε*length N from
    ⟨fun x => (this x).1,fun x => (this x).2.1,fun x => (this x).2.2⟩
  intro x
  obtain ⟨a,ha,hx,hg⟩ := lift_odd ho i x
  have hu := lift_allowed ha hx
  rw [class_diagonal hn hi hg hs hs,class_diagonal hn hi hg hs hm,
    class_diagonal hn hi hg hm hm]
  have ht : Profile N q 0 N a i x id := by
    exact ⟨le_rfl,fun n h' => mem_Ioc.mp h',fun n _ h' => (class_unit h').trans hu⟩
  by_cases hc : a.Coprime (2*q)
  · have heq : rho q i x = kappa q := ite_eq_left (hu.mp hc)
    have hm' := hd a hc
    rw [div_mul_eq_mul_div] at hm'
    have hε : ε*logn N ≤ ε*length N := mul_le_mul_of_nonneg_left hL.le he.le
    obtain ⟨e₁,e₂⟩ := reduce_half ho hN (x:=primeModel N 0 N (2*q) a id)
      (y:=modelPair (level N) (2*q) 0 N a id) (z:=logn N * selbergRate (2*q))
    rw [heq,prime_square_exact,profile_prime ht (hu.mp hc),profile_model ht hc (hu.mp hc),
      rate_identity ho,e₁,e₂]
    exact ⟨(prime_square_normal ho hN hl (hp a hc)).trans hε,
      (reduce_error hN hm'.1).trans hε,(reduce_error hN hm'.2).trans hε⟩
  · have hbad : ¬(a.Coprime (2*q) ∧ allowed q x i) := fun h' => hc h'.1
    have hε : 0 ≤ ε*length N := by positivity
    rw [profile_zeros ht hbad hs hs,profile_zeros ht hbad hs hm,profile_zeros ht hbad hm hm]
    simp [rho,mt hu.mpr hc,hε]

end K3
end
