import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrPartDefs
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrCenterOne
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MoveMixed

/-!
Absolute bounds on the unit-class, mixed and bad zero terms.
The auxiliary modulus is one, while the outer modulus can be even.
The zero-term argument adapts RoughSemiprimeJointTenth.MovingResidue,
derived from logtrusoul's Dyadic2kLitHighModulusGhClosure, Part018,
in Goldbach-Proofs (Apache-2.0). The mixed estimate uses the lattice
count of PortWangSieveSbbSameBandPairLowerPremise.MoveMixed.
-/

open Goldbach.Dyadic2k.HighModulus Finset Filter
open JointTenth.Variance (Physical Scale Mixed jt_bad_scale)
open BB.Move (weight mass mass_nonneg)
open scoped Classical
noncomputable section
namespace MR

variable {H M N Q R b J : ℕ} {x : Shell} {S : Finset ℕ} {w : Rows}

private theorem oneClass {d n : ℕ} (hm : 0 < M) (hd : 0 < d) (hn : n.Coprime d) (J : ℕ) :
    ‖(∑ m ∈ r5MS M, if m*n % d = J % d then (weight M m:ℂ) else 0) -
      (M:ℂ)*(mass:ℂ)/d‖ ≤ 1 := by
  let : NeZero d := ⟨hd.ne'⟩
  let a := ((J:ZMod d) * (n:ZMod d)⁻¹).val
  have hu := (ZMod.isUnit_iff_coprime n d).mpr hn
  have ha : (a:ZMod d)*n = J := by
    rw [show (a:ZMod d) = _ from ZMod.natCast_zmod_val _, mul_assoc,
      ZMod.inv_mul_of_unit _ hu, mul_one]
  have he (m : ℕ) : m*n % d = J % d ↔ m % d = a % d := by
    rw [← ZMod.natCast_eq_natCast_iff', ← ZMod.natCast_eq_natCast_iff', Nat.cast_mul,
      ← ha, hu.mul_left_inj]
  have hz : ‖(((∑ m ∈ r5MS M, if m % d = a % d then weight M m else 0) -
      (M:ℝ)*mass/d : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact BB.Move.ap_count hm hd a
  simpa only [he,Complex.ofReal_sub,Complex.ofReal_sum,Complex.ofReal_div,
    Complex.ofReal_mul,Complex.ofReal_natCast,apply_ite Complex.ofReal,Complex.ofReal_zero] using hz

private theorem mixedSingle {r n : ℕ} (hm : 0 < M) (hb : 0 < b) (hr : 0 < r)
    (hn : n.Coprime (b*r)) (hc : J.Coprime b) :
    ‖BB.Move.mixedTerm J M b (n,r)‖ ≤ (r:ℝ)*(b.totient:ℝ)⁻¹ := by
  have he := oneClass hm (Nat.mul_pos hb hr) hn J
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have ht : (mass:ℂ)*M/(b:ℂ)*(b.totient:ℂ)⁻¹ =
      (r:ℂ)*(b.totient:ℂ)⁻¹*((M:ℂ)*(mass:ℂ)/(↑(b*r:ℕ):ℂ)) := by
    rw [Nat.cast_mul]
    field_simp
  rw [BB.Move.mixed_single hc,ht,← mul_sub,norm_mul,norm_mul,Complex.norm_natCast,
    norm_inv,Complex.norm_natCast,norm_sub_rev]
  exact mul_le_of_le_one_right (by positivity) he

private def SmallKernel (F : Term) : Prop :=
  ∀ {H N R M Q b J : ℕ}, 0 < M → 0 < Q → 0 < R → Q ≤ b → J.Coprime b →
  ∀ z ∈ r4ZeroCoords H N R b 1 1, ∀ y ∈ r4ZeroCoords H N R b 1 1,
    ‖F J M b z y‖ ≤ (b.divisors.card:ℝ)^2 * (2*(R:ℝ)/Q)

private theorem majorant (R : ℕ) (hQ : 0 < Q) (h : Q ≤ b) :
    (b.divisors.card:ℝ) * (2*R) * (b.totient:ℝ)⁻¹ ≤
      (b.divisors.card:ℝ)^2 * (2*(R:ℝ)/Q) := by
  have ht := (reciprocal_totient_le_divisor_card_div (hQ.trans_le h)).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hQ : (0:ℝ) < Q)
      (by exact_mod_cast h))
  exact (mul_le_mul_of_nonneg_left ht (by positivity :
    0 ≤ (b.divisors.card:ℝ) * (2*R))).trans_eq (by ring)

private theorem ppSmall : SmallKernel ppK := by
  intro H N R M Q b J hm hQ hR h _ _ _ _ _
  have hb := hQ.trans_le h
  have ht : (1:ℝ) ≤ b.totient := by exact_mod_cast Nat.totient_pos.mpr hb
  have hr : (1:ℝ) ≤ 2*R := by exact_mod_cast (show 1 ≤ 2*R by omega)
  refine (BB.Move.pp_err hm hb).trans (le_trans ?_ (majorant R hQ h))
  rw [div_eq_mul_inv]
  exact mul_le_mul (le_mul_of_one_le_right (by positivity) hr)
    (inv_anti₀ (by positivity) (le_self_pow₀ ht (by decide))) (by positivity) (by positivity)

private theorem mixSmall : SmallKernel mixK := by
  intro H N R M Q b J hm hQ _ h hc z hz _ _
  have hb := hQ.trans_le h
  have hd : (1:ℝ) ≤ b.divisors.card := by
    exact_mod_cast card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hb.ne'⟩
  obtain ⟨hz,_,_,hn⟩ := mem_filter.mp hz
  obtain ⟨hr,hr'⟩ := mem_Ioc.mp (r4_zero_r_sub H R (mem_product.mp hz).2)
  rw [mul_one] at hn
  refine (mixedSingle hm hb hr hn hc).trans (le_trans ?_ (majorant R hQ h))
  exact mul_le_mul_of_nonneg_right ((by exact_mod_cast hr' : (z.2:ℝ) ≤ 2*R).trans
    (le_mul_of_one_le_left (by positivity) hd)) (by positivity)

private theorem rowBound {α : ℕ → ℝ} (ha : ∀ n, |α n| ≤ Real.log H) (N : ℕ) :
    (∑ u ∈ range 1, r5RowMass N α 1 u ^ 2) ≤ ((N:ℝ)*Real.log H)^2 := by
  rw [sum_range_one]
  refine pow_le_pow_left₀ (r5_row_mass_nonneg _ _ _ _) ?_ 2
  simp only [r5RowMass,Nat.mod_one,ite_true]
  refine (sum_le_sum (s := Ioc N (2*N)) (fun n _ => ha n)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,show 2*N-N=N by omega]

private theorem smallBound (ε : ℝ) {F : Term} (hf : SmallKernel F) : PartBound ε F := by
  intro p
  let t := r4EnergyPow 1 + (2+2*r4ZeroLoss 1) + 2
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [(Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 2,
    hn.eventually (abl_eventually_logPower_mul_le_rpow (t+p) (C := 1)
      (η := 2*r6η) one_pos (mul_pos zero_lt_two r6_ηpos))]
    with k hl hpay H x hx M N B α hp Q R A K hs S w hw
  change 2 ≤ Real.log H at hl
  change 1 * (Real.log H)^(t+p) ≤ (H:ℝ)^(2*r6η) at hpay
  rw [one_mul] at hpay
  have hH : 0 < H := by have := hx.big; omega
  have hL : 0 < Real.log H := zero_lt_two.trans_le hl
  have hq := hs.scale.qpos
  have hR := hs.scale.rpos
  have hQ : 2*Q ≤ H := by have := (hs.scale.ranges hp.phys).2; omega
  have hsub : S ⊆ Ioc 0 (2*Q) := by
    intro b hb
    obtain ⟨h,h'⟩ := mem_Ico.mp (hw.band b hb)
    exact mem_Ioc.mpr ⟨hq.trans_le h,h'.le⟩
  have hτ := r4_L2 (j := 1) hq hQ hsub hl (fun b => (b.divisors.card:ℝ))
    (fun _ _ => by rw [pow_one]; exact le_mul_of_one_le_left (by positivity) (by linarith))
    (fun _ _ => by positivity)
  let L := Real.log H
  have hL' : 0 < L := hL
  have hb (b : ℕ) (h : b ∈ S) :
      |(r5Pairs H N R b 1 1 α (w b) (F x.J M b)).re| ≤
        (b.divisors.card:ℝ)^2 * (2*(R:ℝ)/Q) * L^(2+2*r4ZeroLoss 1) * ((N:ℝ)*L)^2 := by
    have hℓ : (∑ r ∈ r4Rs H R, ‖w b 1 r / (r:ℂ)‖)^2 ≤ L^(2+2*r4ZeroLoss 1) := by
      simpa using r5_lambda_l1_sq (hw.lambda h) hR hs.scale.cap (center_one hH) hl
    refine (Complex.abs_re_le_norm _).trans ((r5_pairs_le one_pos H N R b 1 α (w b)
      (F x.J M b) (by positivity) (hf hs.fit.mp hq hR (mem_Ico.mp (hw.band b h)).1
        (hw.unit b h))).trans ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hℓ (by positivity))
      (rowBound hp.bound N) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hb).trans ?_)
  rw [← sum_mul,← sum_mul,← sum_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hτ (by positivity)) (by positivity)) (by positivity)).trans ?_
  have hmix := hs.mixed
  unfold Mixed at hmix
  push_cast at hmix
  rw [mul_one] at hmix
  rw [r4V0,Nat.cast_one,mul_one,le_div_iff₀ (by positivity)]
  change ((Q:ℝ)*L^r4EnergyPow 1 * (2*R/Q) * L^(2+2*r4ZeroLoss 1) * (N*L)^2) *
    (Q*L^p) ≤ (M:ℝ)*N^2
  calc
    _ = (L^(t+p) * (2*Q*R)) * (N:ℝ)^2 := by
      unfold t
      rw [pow_add,pow_add,pow_add]
      field_simp
      ring
    _ ≤ (M:ℝ)*N^2 := by
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hmix) (sq_nonneg _)
      exact mul_le_mul hpay (by gcongr; norm_num) (by positivity) (by positivity)

theorem ppBound (ε : ℝ) : PartBound ε ppK := smallBound ε ppSmall

theorem mixedBound (ε : ℝ) : PartBound ε mixK := smallBound ε mixSmall

/- The two-coordinate count only needs a lower bound on the modulus.
This is the argument of JointTenth's R5BadScale.jt_z_fiber. -/
variable {a : ℕ} {B α : ℕ → ℝ}

private theorem badFiber {q d e D : ℕ} (h : R5BadScale H N Q D R a)
    (hp : Physical H 2 M N B α) (hle : r5Y H N Q D ≤ q*d*e)
    (x : ℕ × ℕ) (hx : x ∈ r5BadCoords H N R q d e α) :
    (((r5BadCoords H N R q d e α).filter (r5BadZRel (q*d) e x)).card:ℝ) ≤
      8*R*N/(r5Y H N Q D:ℝ)*((Real.log H)^a)⁻¹ := by
  let W := r5BadNear N (q*d) e x.1
  let U := W.filter fun n => ¬n.Coprime x.1
  let V := (r4Rs H R).filter fun r => ¬x.2.Coprime r
  have hsub : (r5BadCoords H N R q d e α).filter (r5BadZRel (q*d) e x) ⊆
      (U ×ˢ r4Rs H R) ∪ (W ×ˢ V) := by
    intro y hy
    obtain ⟨hy,hm,hb⟩ := mem_filter.mp hy
    obtain ⟨hn,hr⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hy).1).1
    have hw : y.1 ∈ W := mem_filter.mpr ⟨hn,hm⟩
    by_cases hnc : y.1.Coprime x.1
    · exact mem_union_right _ (mem_product.mpr ⟨hw,mem_filter.mpr ⟨hr,fun hy =>
        hb ⟨hnc.symm,hy⟩⟩⟩)
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨hw,hnc⟩,hr⟩)
  obtain ⟨hx,ha⟩ := mem_filter.mp hx
  obtain ⟨hx,he₁,_,hc⟩ := mem_filter.mp hx
  have hc' : x.1.Coprime (q*d*e) :=
    Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_mul_iff_right.mp hc).1,he₁⟩
  have hr : ((r4Rs H R).card:ℝ) ≤ 2*R := by
    have hh := card_le_card (r4_zero_r_sub H R)
    rw [Nat.card_Ioc,Nat.sub_zero] at hh
    exact_mod_cast hh
  have h₀ := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_product,card_product] at h₀
  refine (Nat.cast_le (α := ℝ) |>.mpr h₀).trans ?_
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  have hL := Real.log_natCast_nonneg H
  refine (add_le_add (mul_le_mul (h.jt_bad_n hp hle ha hc') hr (Nat.cast_nonneg _) (by positivity))
    (mul_le_mul (h.near hle x.1) (h.bad_r (mem_product.mp hx).2)
      (Nat.cast_nonneg _) (by positivity))).trans_eq ?_
  ring

private theorem badMass (h : R5BadScale H N Q 1 R a) (hp : Physical H 2 M N B α)
    (hy : r5Y H N Q 1 = Q) (hb : Q ≤ b) (J : ℕ) (ell : Right) :
    ‖r5Pairs H N R b 1 1 α ell (badZK J M b)‖ ≤
      (mass*M/Q) * ((8*R*N/(Q:ℝ)*((Real.log H)^a)⁻¹) *
        ∑ x ∈ r5BadCoords H N R b 1 1 α, ‖r4ZeroTerm ell (fun n => (α n:ℂ)) 1 x‖^2) := by
  let T := r5BadCoords H N R b 1 1 α
  let w := fun x => ‖r4ZeroTerm ell (fun n => (α n:ℂ)) 1 x‖
  let C := mass*M/(Q:ℝ)
  let K := 8*R*N/(Q:ℝ)*((Real.log H)^a)⁻¹
  have hI := mass_nonneg
  have hC : 0 ≤ C := by unfold C; positivity
  have hnorm : ‖(mass:ℂ)*M/(b:ℂ)‖ ≤ C := by
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hI,
      Complex.norm_natCast,Complex.norm_natCast]
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast h.hQ) (by exact_mod_cast hb)
  have hle : r5Y H N Q 1 ≤ b*1*1 := by rw [hy,mul_one,mul_one]; exact hb
  have hf := badFiber h hp hle
  rw [hy] at hf
  have hsym := r5_symmetric_mass T (r5BadZRel (b*1) 1) (r5_bad_z_symm _ _) w (fun _ => K) hf
  rw [← mul_sum] at hsym
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsym hC)
  rw [r5_bad_coords,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [sum_filter,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
  have heq : y.1 ≡ x.1 [MOD b] ↔ x.1 % b = y.1 % b := Nat.ModEq.comm
  by_cases hg : r5IsGood x y
  · simp [r5BadZRel,badZK,hg]
  by_cases hm : x.1 % b = y.1 % b
  case neg => simp [r5BadZRel,badZK,heq,hm,hg]
  simp only [r5BadZRel,badZK,heq,hm,hg,Nat.mod_one,mul_one,not_false_eq_true,and_true,
    ite_true,ite_false,norm_mul,norm_star]
  exact (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans_eq (mul_comm _ _)

private theorem badPoint (h : R5BadScale H N Q 1 R a) (hp : Physical H 2 M N B α)
    (hs : Scale H N Q 1 R) (hb : Q ≤ b) (J : ℕ) {ell : Right} (hℓ : R4Lambda 1 1 R H ell) :
    |(r5Pairs H N R b 1 1 α ell (badZK J M b)).re| ≤
      16*mass*((M:ℝ)*N^2/(Q*Q)) * (Real.log H)^r5BadZPow 1 * ((Real.log H)^a)⁻¹ := by
  have hy : r5Y H N Q 1 = Q := by simp [r5Y,r4ZeroE,hs.smallE]
  have hI := mass_nonneg
  have hL := Real.log_natCast_nonneg H
  have hR := h.hR
  have hH : 0 < H := by have := h.hH; omega
  have hE := h.jt_z_energy hp hℓ (center_one hH) b 1
  simp only [Nat.divisors_one,card_singleton,Nat.cast_one,one_pow,mul_one] at hE
  refine (Complex.abs_re_le_norm _).trans ((badMass h hp hy hb J ell).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (by positivity))
      (by positivity)).trans_eq ?_))
  rw [r5BadZPow,pow_add (Real.log H) 527]
  field_simp
  ring

theorem badZeroBound (ε : ℝ) : PartBound ε badZK := by
  intro p
  let t := r5BadZPow 1
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually (jt_bad_scale (t+(p+1))),
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht).eventually_ge_atTop
      (16*mass)] with k hu hl H x _ M N B α hp Q R A K hs S w hw
  have h := hu 2 M N Q 1 R B α hp.phys hs.scale
  have hQ := h.hQ
  have hL : 0 < Real.log H := zero_lt_two.trans_le h.hL
  have hI := mass_nonneg
  have hcard : (S.card:ℝ) ≤ Q := by
    have hsub : S ⊆ Ico Q (2*Q) := fun {_} hb => hw.band _ hb
    exact_mod_cast (card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun b hb =>
    badPoint h hp.phys hs.scale (mem_Ico.mp (hw.band b hb)).1 x.J (hw.lambda hb)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans
    (le_trans (le_of_eq ?_) (r5_pay (H := H) M N Q 1 p hl hL))
  rw [r4V0,Nat.cast_one,mul_one,pow_add (Real.log H) t (p+1)]
  unfold t
  field_simp
  ring

end MR
end
