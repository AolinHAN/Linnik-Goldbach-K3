import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MotionEstimates
import Conjectures.Goldbach.RoughSemiprimeJointTenth.SpectralMoment
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Movement

/-! Motion of the residue, common factors, and the dispersion estimate. -/

section
/-!
Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure and
PortWangSieveS4S5S6SingleMarkUpperPremises in goldbach-proofs,
commit f4c721348ad9eaa771f94ca31ca511989fca50c4, Apache-2.0.
The source arguments used here occur in Parts 011, 012 and 018, MotionEstimates and Movement.
The hypotheses give the needed size inequalities directly.
-/

open Finset Filter FIGold FIGold.Bad Goldbach.Dyadic2k.HighModulus
open scoped Classical
noncomputable section
namespace JointTenth.Variance

structure Physical (H P M N : ℕ) (B A : ℕ → ℝ) : Prop where
  short : 4 ≤ N
  order : N ≤ M
  lower : (H:ℝ) ≤ 4*(M:ℝ)*N*(Real.log H)^P
  upper : M*N ≤ H
  half : (N:ℝ) ≤ (H:ℝ)^(1/2:ℝ)
  left : ∀ m, B m ≠ 0 → m ∈ Ioc M (2*M)
  right : ∀ n, A n ≠ 0 → n ∈ Ioc N (2*N)
  inside : ∀ n m, A n ≠ 0 → B m ≠ 0 → m*n < H
  rough : ∀ n, A n ≠ 0 → ∀ p ∈ r3Primes H, ¬p ∣ n
  longWeight : ∀ m, |B m| ≤ (Real.log H*(m.divisors.card:ℝ))^7
  shortWeight : ∀ n, |A n| ≤ (Real.log H*(n.divisors.card:ℝ))^4

structure Scale (H N Q D R : ℕ) : Prop where
  qpos : 0 < Q
  dpos : 0 < D
  rpos : 0 < R
  one : D = 1
  cap : 2*R ≤ H
  qsmall : 2*Q ≤ N
  smallE : Real.log N / Real.log H < 4399/10000
  width : ((Q*D*r4ZeroE H N:ℕ):ℝ)*(H:ℝ)^(1/1000000:ℝ) ≤ N

def Mixed (H M Q D R : ℕ) :=
  (H:ℝ)^(2*r6η)*((8*Q*D*R:ℕ):ℝ) ≤ M

lemma Scale.ranges {P H M N Q D R : ℕ} {B A : ℕ → ℝ}
    (s : Scale H N Q D R) (hp : Physical H P M N B A) :
    2*r4ZeroE H N ≤ N ∧ 4*(Q*D) ≤ H := by
  have hn := hp.short
  have hM : 2 ≤ M := by have := hp.order; omega
  have hN := (Nat.mul_le_mul_right N hM).trans hp.upper
  have hQ := s.qsmall
  rw [s.one,r4ZeroE,ite_eq_left s.smallE,mul_one]
  omega

lemma jt_energy_ranges :
    ∀ᶠ H : ℕ in atTop, ∀ (P M N Q D R : ℕ) (B A : ℕ → ℝ),
      Physical H P M N B A → Scale H N Q D R →
      2*r4ZeroE H N ≤ N ∧ 4*(Q*D) ≤ H :=
  Eventually.of_forall fun _ _ _ _ _ _ _ _ _ hp hs => hs.ranges hp

def AdaptedBound (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℕ → ℂ) → ℝ) : Prop :=
  ∀ J P a : ℕ, ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
    ∀ L : ℕ, Even L → H ≤ 2*L → L ≤ H →
    ∀ (M N : ℕ) (B A : ℕ → ℝ), Physical H P M N B A → ShortUnits L A →
    ∀ Q D R : ℕ, Scale H N Q D R →
    Mixed H M Q D R →
    ∀ ell : ℕ → ℕ → ℂ, R4Lambda J D R H ell → RightUnits L ell →
    Rates.Contract H J M N Q R ell →
    f H L M N Q D R A ell ≤ r4V0 H M N Q D a

theorem good : AdaptedBound goodCost := by
  intro J P a
  filter_upwards [Rates.good_pay J a] with k hg H L _ hl hu M N B A hp hA Q D R hs _ ell hℓ ht h
  have hm : 0 < L := by have : 0 < H := pow_pos (by decide : 0 < (2:ℕ)) _; omega
  obtain rfl : D = 1 := hs.one
  exact hg L M N Q R A ell hl hu ht hℓ hp.shortWeight hA h
theorem jt_bad_scale (a : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (P M N Q D R : ℕ) (B A : ℕ → ℝ),
      Physical H P M N B A → Scale H N Q D R → R5BadScale H N Q D R a := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [eventually_ge_atTop 6,hlog.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp hlog).eventually_ge_atTop 1000,
    ht.eventually (abl_eventually_roughPrime_omega_budget 2 a)]
    with H hH hL hU hw P M N Q D R B A hp h
  change 2 ≤ Real.log H at hL
  change 1000 ≤ Real.log (Real.log H) at hU
  have h₀ : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hz : (ablRoughPrimeBound H:ℝ) ≤ (H:ℝ)^(1/1000000:ℝ) := by
    refine (Nat.floor_le (show 0 ≤ ablRoughCutoff H by unfold ablRoughCutoff; positivity)).trans ?_
    rw [ablRoughCutoff,Real.rpow_def_of_pos h₀,Real.exp_le_exp]
    have hh : 0 < Real.log (Real.log H) := by linarith
    rw [div_le_iff₀ (pow_pos hh 2),mul_assoc]
    refine le_mul_of_one_le_right (by linarith) ?_
    nlinarith
  have hn := hp.short
  have hu := h.width
  have hr := h.cap
  refine ⟨hH,hL,h.qpos,h.dpos,h.rpos,by omega,
    (Nat.mul_le_mul_right N (show 2 ≤ M by have := hp.order; omega)).trans hp.upper,
    hr,hw.1,?_,?_⟩
  · unfold r5Y
    exact_mod_cast (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)).trans hu
  · intro j hj hu
    exact hw.2 j hj (by exact_mod_cast hu.trans (show 6*H ≤ H^2 by nlinarith))

variable {H N Q D R a : ℕ}

end JointTenth.Variance

end
end

section
/-!
Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure and
PortWangSieveS4S5S6SingleMarkUpperPremises in goldbach-proofs,
commit f4c721348ad9eaa771f94ca31ca511989fca50c4, Apache-2.0.
The source arguments used here occur in Part 018.
The hypotheses give the needed size inequalities directly.
-/

open Finset Filter FIGold FIGold.Bad Goldbach.Dyadic2k.HighModulus
open scoped Classical
noncomputable section
namespace Goldbach.Dyadic2k.HighModulus

open JointTenth.Variance
variable {H N Q D R a : ℕ}
theorem jt_bad_nt {P M n : ℕ} {B A : ℕ → ℝ} (hp : Physical H P M N B A)
    (hn : A n ≠ 0) (p : ℕ) (hpr : p.Prime) (hd : p ∣ n) : ablRoughPrimeBound H < p :=
  lt_of_not_ge fun h => hp.rough n hn p (Nat.mem_primesLE.mpr ⟨h,hpr⟩) hd

variable {P M m n : ℕ} {B A : ℕ → ℝ}
theorem jt_bad_product (hp : Physical H P M N B A) (hm : m ∈ r5MS M)
    (hn : n ∈ r5BadNs N A) : m*n ∈ Ioc 0 (6*H) := by
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hm
  obtain ⟨h₃,h₄⟩ := mem_Ioc.mp (mem_filter.mp hn).1
  exact mem_Ioc.mpr ⟨Nat.mul_pos h₁ (by omega), (Nat.mul_le_mul h₂ h₄).trans
    ((le_of_eq (show 3*M*(2*N) = 6*(M*N) by ring)).trans (Nat.mul_le_mul_left _ hp.upper))⟩

variable {l e q d : ℕ}
theorem R5BadScale.jt_bad_n (h : R5BadScale H N Q D R a) (hp : Physical H P M N B A)
    (hle : r5Y H N Q D ≤ l*e) (ha : A n ≠ 0) (hc : n.Coprime (l*e)) :
    (((r5BadNear N l e n).filter (fun v => ¬v.Coprime n)).card:ℝ) ≤
      (2*N/(r5Y H N Q D:ℝ))*((Real.log H)^a)⁻¹ := by
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (hp.right n ha)
  have hn : 0 < n := by omega
  refine le_trans ?_ (h.bad_budget hn ((h₂.trans h.hNH).trans (by omega)) hle)
  exact_mod_cast abl_card_discard_not_coprime_short_le hn hc (jt_bad_nt hp ha)
    (r5BadNear N l e n) ((filter_subset _ _).trans (r5_bad_interval N))
    (fun _ hv => (mem_filter.mp hv).2)

theorem R5BadScale.jt_z_fiber (h : R5BadScale H N Q D R a) (hp : Physical H P M N B A)
    (hq : q ∈ r4Band Q) (hd : d ∈ r4Ds H D) (he : e ∈ r4Aux H N)
    (x : ℕ × ℕ) (hx : x ∈ r5BadCoords H N R q d e A) :
    (((r5BadCoords H N R q d e A).filter (r5BadZRel (q*d) e x)).card:ℝ) ≤
      8*R*N/(r5Y H N Q D:ℝ)*((Real.log H)^a)⁻¹ := by
  let W := r5BadNear N (q*d) e x.1
  let U := W.filter fun n => ¬n.Coprime x.1
  let V := (r4Rs H R).filter fun r => ¬x.2.Coprime r
  have hsub : (r5BadCoords H N R q d e A).filter (r5BadZRel (q*d) e x) ⊆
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
  have hle := r5_bad_base_aux hq hd he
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

variable {J : ℕ} {ell : ℕ → ℕ → ℂ}

theorem R5BadScale.jt_z_mass (h : R5BadScale H N Q D R a) (hp : Physical H P M N B A)
    (hq : q ∈ r4Band Q) (hd : d ∈ r4Ds H D) (he : e ∈ r4Aux H N) (hc : (q*d).Coprime e)
    (ell : ℕ → ℕ → ℂ) :
    ‖r5Pairs H N R q d e A ell (r5BadZ M (q*d))‖ ≤
      (r5Integral*M/((Q:ℝ)*D)) * ((8*R*N/(r5Y H N Q D:ℝ)*((Real.log H)^a)⁻¹) *
       ∑ x ∈ r5BadCoords H N R q d e A, ‖r4ZeroTerm ell (fun n => (A n:ℂ)) d x‖^2) := by
  let T := r5BadCoords H N R q d e A
  let w := fun x => ‖r4ZeroTerm ell (fun n => (A n:ℂ)) d x‖
  let C := r5Integral*M/((Q:ℝ)*D)
  let K := 8*R*N/(r5Y H N Q D:ℝ)*((Real.log H)^a)⁻¹
  have hI := r5_integral_nonneg
  have hC : 0 ≤ C := by unfold C; positivity
  have hnorm : ‖(r5Integral:ℂ)*M/((q*d:ℕ):ℂ)‖ ≤ C := by
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hI,
      Complex.norm_natCast,Complex.norm_natCast]
    have hh : 0 < (Q:ℝ)*D := by exact_mod_cast Nat.mul_pos h.hQ h.hD
    exact div_le_div_of_nonneg_left (by positivity) hh (by exact_mod_cast r5_bad_base hq hd)
  have hsym := r5_symmetric_mass T (r5BadZRel (q*d) e) (r5_bad_z_symm _ _) w (fun _ => K)
    (h.jt_z_fiber hp hq hd he)
  rw [← mul_sum] at hsym
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsym hC)
  rw [r5_bad_coords,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x hx => ?_)
  rw [sum_filter,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y hy => ?_)
  have heq : y.1 ≡ x.1 [MOD q*d*e] ↔ x.1 % (q*d)=y.1 % (q*d) ∧ x.1 % e=y.1 % e :=
    Nat.ModEq.comm.trans (Nat.modEq_and_modEq_iff_modEq_mul hc).symm
  have hw : 0 ≤ C * (w x * w y) := mul_nonneg hC (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  by_cases hg : r5IsGood x y
  · simp [r5BadZRel,r5BadZ,hg]
  by_cases h₁ : x.1 % e=y.1 % e
  case neg => simp [r5BadZRel,heq,h₁]
  by_cases h₂ : x.1 % (q*d)=y.1 % (q*d)
  case neg => simp [r5BadZRel,r5BadZ,heq,h₁,h₂,hg]
  simp only [r5BadZRel,r5BadZ,heq,h₁,h₂,hg,not_false_eq_true,and_true,
    ite_true,ite_false,norm_mul,norm_star]
  exact (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans_eq (mul_comm _ _)

theorem R5BadScale.jt_z_energy (h : R5BadScale H N Q D R a) (hp : Physical H P M N B A)
    (hℓ : R4Lambda J D R H ell) (hd : d ∈ r4Ds H D) (q e : ℕ) :
    (∑ x ∈ r5BadCoords H N R q d e A, ‖r4ZeroTerm ell (fun n => (A n:ℂ)) d x‖^2) ≤
      ((N:ℝ)*(Real.log H)^527) *
        ((2*(Real.log H)^(2*r4ZeroLoss J)/R)*(d.divisors.card:ℝ)^(2*J)) := by
  have hA : (∑ n ∈ Ioc N (2*N), |A n|^2) ≤ (N:ℝ)*(Real.log H)^527 :=
    r4_L2 (j := 4) h.hN h.hNH (Ioc_subset_Ioc_left (Nat.zero_le N)) h.hL
      (fun n => |A n|) (fun n _ => hp.shortWeight n) (fun _ _ => abs_nonneg _)
  have hsub : r5BadCoords H N R q d e A ⊆ (Ioc N (2*N)) ×ˢ r4Rs H R :=
    (filter_subset _ _).trans (filter_subset _ _)
  have hL := Real.log_natCast_nonneg H
  have h₁ : 1+Real.log H ≤ (Real.log H)^2 := by nlinarith [h.hL]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul hA ((r4_lambda_mass hℓ h.hR h.hRH hd).trans ?_)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  · simp only [sum_product,r4ZeroTerm,mul_div_assoc,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      mul_pow,sum_mul,mul_sum]
    exact le_of_eq sum_comm
  · rw [pow_mul (Real.log H)]
    gcongr

theorem R5BadScale.jt_z_point (h : R5BadScale H N Q D R a) (hp : Physical H P M N B A)
    (hℓ : R4Lambda J D R H ell) (hq : q ∈ r4Band Q) (hd : d ∈ r4Ds H D)
    (he : e ∈ r4Aux H N) (hc : (q*d).Coprime e) :
    ‖r5Pairs H N R q d e A ell (r5BadZ M (q*d))‖ ≤
      (16*r5Integral*M*N^2/((Q:ℝ)*D*r5Y H N Q D) *
        (Real.log H)^r5BadZPow J * ((Real.log H)^a)⁻¹) * (d.divisors.card:ℝ)^(2*J) := by
  have hI := r5_integral_nonneg
  have hL := Real.log_natCast_nonneg H
  have hR := h.hR
  refine (h.jt_z_mass hp hq hd he hc ell).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (h.jt_z_energy hp hℓ hd q e) (by positivity)) (by positivity)).trans_eq ?_)
  rw [r5BadZPow,pow_add (Real.log H) 527]
  rw [div_eq_mul_inv _ (R:ℝ)]
  field_simp
  ring

theorem R5BadScale.jt_z_sum (h : R5BadScale H N Q D R a) (hp : Physical H P M N B A)
    (hℓ : R4Lambda J D R H ell) :
    r5BadZCost H M N Q D R A ell ≤
      (32*r5Integral) * ((M:ℝ)*N^2/((Q:ℝ)*D)) *
      (Real.log H)^(r5BadZPow J+r4EnergyPow J) * ((Real.log H)^a)⁻¹ := by
  let C := 16*r5Integral*M*N^2/((Q:ℝ)*D*r5Y H N Q D) *
        (Real.log H)^r5BadZPow J * ((Real.log H)^a)⁻¹
  let E := r4ZeroE H N
  have h₀ := Real.log_natCast_nonneg H
  have hI := r5_integral_nonneg
  have hC : 0 ≤ C := by unfold C; positivity
  have he : 0 < E := r4_zero_e_pos (by have := h.hH; omega) N
  have hQ := h.hQ
  have hD := h.hD
  have hq : ((r4Band Q).card:ℝ) ≤ Q := by
    have hq' : (r4Band Q).card ≤ Q :=
      (card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega)
    exact_mod_cast hq'
  refine le_trans (b := ∑ _ ∈ r4Band Q, (2*(E:ℝ)*C) *
    ∑ d ∈ r4Ds H D, (d.divisors.card:ℝ)^(2*J)) ?_ ?_
  · unfold r5BadZCost r5Sum
    refine sum_le_sum fun q hq => ?_
    rw [mul_sum]
    refine sum_le_sum fun d hd => ?_
    refine (sum_le_sum fun e he =>
      h.jt_z_point hp hℓ hq hd (mem_filter.mp he).1 (mem_filter.mp he).2).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_assoc (2*(E:ℝ))]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (card_filter_le _ _).trans (r5_bad_aux_card H N))
      (mul_nonneg hC (by positivity))
  · rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul hq (mul_le_mul_of_nonneg_left (h.d_moment J) (by positivity))
      (mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity))
      (Nat.cast_nonneg _)).trans_eq ?_
    unfold C r5Y
    rw [Nat.cast_mul,Nat.cast_mul,show r4ZeroE H N = E from rfl,
      pow_add (Real.log H) (r5BadZPow J)]
    field_simp
    ring

theorem jt_z_bound (J P a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
      ∀ (M N : ℕ) (B A : ℕ → ℝ), Physical H P M N B A →
      ∀ Q D R : ℕ, Scale H N Q D R →
      ∀ ell : ℕ → ℕ → ℂ, R4Lambda J D R H ell →
      r5BadZCost H M N Q D R A ell ≤ r4V0 H M N Q D a := by
  let b := r5BadZPow J+r4EnergyPow J
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually (jt_bad_scale (b+(a+1))),
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht).eventually_ge_atTop
      (32*r5Integral)] with k hu hl H M N B A hp Q D R hs ell hℓ
  have h := hu P M N Q D R B A hp hs
  have hQ := h.hQ
  have hD := h.hD
  have hL : 0 < Real.log H := zero_lt_two.trans_le h.hL
  refine (h.jt_z_sum hp hℓ).trans (le_trans (le_of_eq ?_) (r5_pay (H := H) M N Q D a hl hL))
  unfold r4V0
  rw [pow_add (Real.log H) b (a+1)]
  unfold b
  field_simp; rfl

end Goldbach.Dyadic2k.HighModulus

end
end

section
/-!
Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure and
PortWangSieveS4S5S6SingleMarkUpperPremises in goldbach-proofs,
commit f4c721348ad9eaa771f94ca31ca511989fca50c4, Apache-2.0.
The source arguments used here occur in Parts 011, 012 and 018, MotionEstimates and Movement.
The hypotheses give the needed size inequalities directly.
-/

open Finset Filter FIGold FIGold.Bad Goldbach.Dyadic2k.HighModulus
open scoped Classical
noncomputable section
namespace JointTenth.Variance

variable {H L k D N R q d e m n v r s M P J : ℕ} {A B : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}

theorem jt_bad_shift_pos (hp : Physical (2^k) P M N B A)
    (hA : ShortUnits L A)
    (m : ℕ) (hn : n ∈ r5BadNs N A) : 0 < ablShiftedDivisorArgument L (m*n) := by
  have h₁ := (mem_Ioc.mp (mem_filter.mp hn).1).1
  have h₂ := hp.short
  have hne : m*n ≠ L := by
    intro he
    have hdn : n ∣ L := ⟨m, he.symm.trans (Nat.mul_comm _ _)⟩
    have hcop := hA n (mem_filter.mp hn).2
    have hnd : n ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hdn (dvd_refl n)
    have := Nat.eq_one_of_dvd_one hnd
    omega
  unfold ablShiftedDivisorArgument
  omega

theorem jt_bad_r_mass (hp : Physical (2^k) P M N B A)
    (hA : ShortUnits L A)
    (hℓ : R4Lambda J D R (2^k) ell) (hd : d ∈ r4Ds (2^k) D)
    (hn : n ∈ r5BadNDiv L N (q*d) m A) (e : ℕ) :
    (∑ r ∈ badRs (2^k) L N R q d e m A n, ‖(A n:ℂ)*ell d r‖) ≤ r5BadU L J m A n := by
  let t := ablShiftedDivisorArgument L (m*n)
  have ht : t ≠ 0 := (jt_bad_shift_pos hp hA m (mem_filter.mp hn).1).ne'
  have hd' : d ∣ t := (dvd_mul_left _ _).trans (mem_filter.mp hn).2
  have hh {u : ℕ} (hu : u ∣ t) : (u.divisors.card:ℝ)^J ≤ (t.divisors.card:ℝ)^J :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd ht hu)) _
  have hs : badRs (2^k) L N R q d e m A n ⊆ t.divisors := by
    intro r hr
    have hj := (bad_joint_mem (mem_filter.mp hr).2).2.2.2.2
    exact Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans (r5_shift_dvd hj),ht⟩
  refine le_trans (b := ∑ _ ∈ badRs (2^k) L N R q d e m A n, |A n| *
      ((t.divisors.card:ℝ)^J * (t.divisors.card:ℝ)^J)) ?_ ?_
  · refine sum_le_sum fun r hr => ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hℓ d hd r (mem_filter.mp hr).1).trans
      (mul_le_mul (hh hd') (hh (Nat.dvd_of_mem_divisors (hs hr))) (by positivity)
        (by positivity))) (abs_nonneg _)
  · rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (by positivity)).trans_eq ?_
    change _ = |A n| * (t.divisors.card:ℝ)^(2*J+1)
    rw [pow_succ _ (2*J),Nat.mul_comm 2 J,pow_mul]
    ring

variable {Q a l : ℕ}

theorem jt_bad_s_rel (hp : Physical (2^k) P M N B A)
    (hA : ShortUnits L A) (hqd : L.Coprime (q*d)) (hrL : L.Coprime r)
    (hc : (q*d).Coprime e)
    (hr : r ∈ badRs (2^k) L N R q d e m A n) (hs : s ∈ badRs (2^k) L N R q d e m A v)
    (he : n % e = v % e) (hb : ¬r5IsGood (n,r) (v,s)) :
    badSRel (2^k) L m (q*d) e n v := by
  obtain ⟨hn,hr',hnc,hre,h₁⟩ := bad_joint_mem (mem_filter.mp hr).2
  obtain ⟨hv,hs',hvc,_,h₃⟩ := bad_joint_mem (mem_filter.mp hs).2
  have hm : v ≡ n [MOD q*d*e] := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
    ⟨r5_bad_cancel hqd (h₁.of_dvd (dvd_mul_right _ _))
      (h₃.of_dvd (dvd_mul_right _ _)),he.symm⟩
  refine ⟨hnc,hvc,hm,?_⟩
  by_cases hh : v.Coprime n
  case neg => exact Or.inl hh
  have hbad : r.gcd s ≠ 1 := fun h => hb ⟨hh.symm,h⟩
  obtain ⟨p,hp₁,hpd⟩ := Nat.exists_prime_and_dvd hbad
  have hpr := hpd.trans (Nat.gcd_dvd_left r s)
  have hps := hpd.trans (Nat.gcd_dvd_right r s)
  have hpr' : q*d*p ∣ q*d*r := Nat.mul_dvd_mul_left _ hpr
  have hps' : q*d*p ∣ q*d*s := Nat.mul_dvd_mul_left _ hps
  have hcp : L.Coprime (q*d*p) := hqd.mul_right (Nat.Coprime.of_dvd_right hpr hrL)
  have hmp := r5_bad_cancel hcp (h₁.of_dvd hpr') (h₃.of_dvd hps')
  have ht := jt_bad_shift_pos hp hA m (mem_filter.mp hn).1
  have hu := jt_bad_shift_pos hp hA m (mem_filter.mp hv).1
  exact Or.inr ⟨p,Nat.mem_primeFactors.mpr
    ⟨hp₁,(dvd_mul_left _ _).trans (r5_shift_dvd (h₁.of_dvd hpr')),ht.ne'⟩,
    Nat.mem_primeFactors.mpr
    ⟨hp₁,(dvd_mul_left _ _).trans (r5_shift_dvd (h₃.of_dvd hps')),hu.ne'⟩,
    r5_large_prime hr' hp₁ hpr,
    abl_modEq_join_base_factors (Nat.Coprime.of_dvd_left hpr hre).symm hm hmp⟩

theorem jt_bad_s_fiber (h : R5BadScale (2^k) N Q D R a)
    (hp : Physical (2^k) P M N B A)
    (hA : ShortUnits L A) (hLH : L ≤ 2^k)
    (hle : r5Y (2^k) N Q D ≤ l*e) (hm : m ∈ r5MS M)
    (n : ℕ) (hn : n ∈ r5BadNDiv L N l m A) :
    (((r5BadNDiv L N l m A).filter (badSRel (2^k) L m l e n)).card:ℝ) ≤
      4*N/(r5Y (2^k) N Q D:ℝ)*((Real.log ((2^k:ℕ):ℝ))^a)⁻¹ := by
  let H := (2:ℕ)^k
  let z := ablRoughPrimeBound H
  let t := ablShiftedDivisorArgument L (m*n)
  let V := (r5BadNDiv L N l m A).filter (badSRel H L m l e n)
  let U := (r5BadNear N l e n).filter (fun v => ¬v.Coprime n)
  let T (p : ℕ) := (Ioc N (2*N)).filter fun v => z < p ∧ v ≡ n [MOD l*e*p]
  have hlog := Real.log_natCast_nonneg H
  by_cases hnc : n.Coprime (l*e)
  case neg =>
    have hz : V = ∅ := eq_empty_of_forall_notMem fun v hv => hnc (mem_filter.mp hv).2.1
    change (V.card:ℝ) ≤ 4*N/(r5Y H N Q D:ℝ)*((Real.log H)^a)⁻¹
    rw [hz,card_empty,Nat.cast_zero]
    positivity
  have hsub : V ⊆ U ∪ t.primeFactors.biUnion T := by
    intro v hv
    obtain ⟨hv,_,_,hnear,hb⟩ := mem_filter.mp hv
    have hi := (mem_filter.mp (mem_filter.mp hv).1).1
    rcases hb with hb|⟨p,ht,_,hz,heq⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hi,hnear⟩,hb⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨p,ht,mem_filter.mpr ⟨hi,hz,heq⟩⟩)
  have hT : (t.primeFactors.biUnion T).card ≤ t.primeFactors.card *
      (N / (l*e*(z+1)) + 1) := by
    refine card_biUnion_le.trans ?_
    refine le_trans (b := ∑ _ ∈ t.primeFactors, (N / (l*e*(z+1)) + 1)) ?_ (by simp)
    refine sum_le_sum fun p _ => ?_
    by_cases hz : z < p
    · have hf := abl_card_modEq_fiber_interval_le (c := l*e*p) (T p)
        ((filter_subset _ _).trans (r5_bad_interval N))
        (fun _ hu _ hv => Nat.ModEq.trans (mem_filter.mp hu).2.2
          (Nat.ModEq.symm (mem_filter.mp hv).2.2))
      have hp₀ := h.hY.trans_le hle
      exact hf.trans (Nat.succ_le_succ (Nat.div_le_div_left (Nat.mul_le_mul_left _ hz)
        (Nat.mul_pos hp₀ (Nat.succ_pos z))))
    · simp [T,hz]
  have ht₀ : 0 < t := jt_bad_shift_pos hp hA m (mem_filter.mp hn).1
  have ht₁ : t ≤ 6*H := by
    obtain ⟨_,hu⟩ := (mem_Ioc.mp (jt_bad_product hp hm (mem_filter.mp hn).1))
    have hH : 0 < (2:ℕ)^k := by positivity
    unfold t ablShiftedDivisorArgument H
    omega
  have hcard := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hT _))
  refine (Nat.cast_le (α := ℝ) |>.mpr hcard).trans ?_
  rw [Nat.cast_add]
  exact (add_le_add (h.jt_bad_n hp hle (mem_filter.mp (mem_filter.mp hn).1).2 hnc)
    (h.bad_budget ht₀ ht₁ hle)).trans_eq (by ring)

theorem jt_bad_piece_mass (hp : Physical (2^k) P M N B A)
    (hA : ShortUnits L A) (hell : RightUnits L ell) (hqd : L.Coprime (q*d))
    (hℓ : R4Lambda J D R (2^k) ell) (hd : d ∈ r4Ds (2^k) D)
    (hc : (q*d).Coprime e)
    (hn : n ∈ r5BadNDiv L N (q*d) m A) (hv : v ∈ r5BadNDiv L N (q*d) m A) :
    ‖∑ r ∈ badRs (2^k) L N R q d e m A n, ∑ s ∈ badRs (2^k) L N R q d e m A v,
      r5BadPiece e d A ell (n,r) (v,s)‖ ≤
    if badSRel (2^k) L m (q*d) e n v then
      r5BadU L J m A n * r5BadU L J m A v else 0 := by
  split
  · refine le_trans ?_ (mul_le_mul (jt_bad_r_mass hp hA hℓ hd hn e)
      (jt_bad_r_mass hp hA hℓ hd hv e) (sum_nonneg fun _ _ => norm_nonneg _)
      (by unfold r5BadU; positivity))
    rw [sum_mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun r _ =>
      (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_))
    unfold r5BadPiece
    split
    · simp only [norm_mul,norm_star,le_refl]
    · rw [norm_zero]
      positivity
  · rename_i hb
    rw [sum_eq_zero]
    · exact le_of_eq norm_zero
    intro r hr
    refine sum_eq_zero fun s hs => ?_
    by_cases hz : ell d r = 0
    · simp [r5BadPiece,hz]
    exact ite_eq_right (fun h => hb (jt_bad_s_rel hp hA hqd (hell d r hz) hc hr hs h.1 h.2))

theorem jt_bad_s_mass (h : R5BadScale (2^k) N Q D R a)
    (hp : Physical (2^k) P M N B A)
    (hA : ShortUnits L A) (hell : RightUnits L ell) (hLH : L ≤ 2^k)
    (hqd : L.Coprime (q*d))
    (hℓ : R4Lambda J D R (2^k) ell) (hq : q ∈ r4Band Q) (hd : d ∈ r4Ds (2^k) D)
    (he : e ∈ r4Aux (2^k) N) (hc : (q*d).Coprime e) (hm : m ∈ r5MS M) :
    ‖badSlice (2^k) L N R q d e m A ell‖ ≤
    (4*N/(r5Y (2^k) N Q D:ℝ)*((Real.log ((2^k:ℕ):ℝ))^a)⁻¹) *
      ∑ n ∈ r5BadNDiv L N (q*d) m A, r5BadU L J m A n ^ 2 := by
  have hsym := r5_symmetric_mass (r5BadNDiv L N (q*d) m A)
    (badSRel (2^k) L m (q*d) e) (bad_s_symm _ _ _ _ _) (r5BadU L J m A)
    (fun _ => 4*N/(r5Y (2^k) N Q D:ℝ)*((Real.log ((2^k:ℕ):ℝ))^a)⁻¹)
    (jt_bad_s_fiber h hp hA hLH (r5_bad_base_aux hq hd he) hm)
  rw [← mul_sum] at hsym
  rw [bad_slice_reindex]
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum fun n hn => ?_) hsym)
  rw [sum_filter]
  exact (norm_sum_le _ _).trans (sum_le_sum fun _ hv => jt_bad_piece_mass hp hA hell hqd hℓ hd hc hn hv)

theorem jt_bad_s_point (h : R5BadScale (2^k) N Q D R a)
    (hp : Physical (2^k) P M N B A)
    (hA : ShortUnits L A) (hell : RightUnits L ell) (hLH : L ≤ 2^k)
    (hqd : L.Coprime (q*d))
    (hℓ : R4Lambda J D R (2^k) ell) (hq : q ∈ r4Band Q) (hd : d ∈ r4Ds (2^k) D)
    (he : e ∈ r4Aux (2^k) N) (hc : (q*d).Coprime e) :
    ‖r5Pairs (2^k) N R q d e A ell (r5BadS L M (q*d))‖ ≤
    (4*N/(r5Y (2^k) N Q D:ℝ)*((Real.log ((2^k:ℕ):ℝ))^a)⁻¹) *
      ∑ m ∈ r5MS M, ∑ n ∈ r5BadNDiv L N (q*d) m A, r5BadU L J m A n ^ 2 := by
  rw [bad_s_expand,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (r5_weight_nonneg _ _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (r5DispersionTest_mem_unit _).2).trans
    (jt_bad_s_mass h hp hA hell hLH hqd hℓ hq hd he hc hm)

theorem jt_bad_qd_point (hp : Physical (2^k) P M N B A)
    (hA : ShortUnits L A)
    (Q D J m : ℕ) (hn : n ∈ r5BadNs N A) :
    (∑ q ∈ r4Band Q, ∑ d ∈ r4Ds (2^k) D,
      if q*d ∣ ablShiftedDivisorArgument L (m*n) then r5BadU L J m A n ^ 2 else 0) ≤
      (Real.log ((2^k:ℕ):ℝ))^8 * (((ablShiftedDivisorArgument L (m*n)).divisors.card:ℝ)^(4*J+4) *
        (n.divisors.card:ℝ)^8) := by
  have ht := jt_bad_shift_pos hp hA m hn
  rw [← sum_product',← sum_filter,sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (r5_bad_qd_card _ _ _ ht) (sq_nonneg _)).trans ?_
  unfold r5BadU
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (hp.shortWeight n) (by positivity)) 2) (sq_nonneg _)).trans_eq ?_
  ring

theorem jt_bad_qd_sum (hp : Physical (2^k) P M N B A)
    (hA : ShortUnits L A)
    (Q D J : ℕ) :
    (∑ q ∈ r4Band Q, ∑ d ∈ r4Ds (2^k) D, ∑ m ∈ r5MS M,
      ∑ n ∈ r5BadNDiv L N (q*d) m A, r5BadU L J m A n ^ 2) ≤
    (Real.log ((2^k:ℕ):ℝ))^8 *
      ∑ p ∈ r5MS M ×ˢ r5BadNs N A,
        ((ablShiftedDivisorArgument L (p.1*p.2)).divisors.card:ℝ)^(4*J+4) *
          (p.2.divisors.card:ℝ)^8 := by
  simp only [r5BadNDiv,sum_filter,sum_product,mul_sum]
  simp_rw [sum_comm (s := r4Ds (2^k) D) (t := r5MS M)]
  rw [sum_comm (s := r4Band Q) (t := r5MS M)]
  refine sum_le_sum fun m _ => ?_
  simp_rw [sum_comm (s := r4Ds (2^k) D) (t := r5BadNs N A)]
  rw [sum_comm (s := r4Band Q) (t := r5BadNs N A)]
  exact sum_le_sum fun n hn => jt_bad_qd_point hp hA Q D J m hn

theorem jt_bad_shift_moment (hp : Physical (2^k) P M N B A)
    (hA : ShortUnits L A) (hLH : L ≤ 2^k)
    (J : ℕ) (hl : 6 ≤ Real.log ((2^k:ℕ):ℝ)) :
    (∑ p ∈ r5MS M ×ˢ r5BadNs N A,
        ((ablShiftedDivisorArgument L (p.1*p.2)).divisors.card:ℝ)^(4*J+4) *
          (p.2.divisors.card:ℝ)^8) ≤
      12*((2^k:ℕ):ℝ)*(Real.log ((2^k:ℕ):ℝ))^r5BadSPow J := by
  let H := (2:ℕ)^k
  let K := r5BadSPow J
  let Λ := Real.log H
  have hH : 0 < H := by unfold H; positivity
  have hS : ∀ p ∈ r5MS M ×ˢ r5BadNs N A, p.1*p.2 ∈ (Ioc 0 (6*H)).erase L := by
    intro p hp'
    obtain ⟨hm,hn⟩ := mem_product.mp hp'
    have ht : 0 < ablShiftedDivisorArgument L (p.1*p.2) := jt_bad_shift_pos hp hA p.1 hn
    have hnz : p.1*p.2 ≠ L := by intro he; simp [ablShiftedDivisorArgument,he] at ht
    exact mem_erase.mpr ⟨hnz,jt_bad_product hp hm hn⟩
  have hs := abl_sq_sum_shifted_divisor_factorPairs_le (J := 4*J+4) (K := 8)
    (show L ≤ 6*H by unfold H; omega) (by positivity) _ hS
  have hL : 6 ≤ Λ := hl
  have hl₀ : 0 < Λ := by linarith
  have hl₂ : 1+Real.log ((6*H:ℕ):ℝ) ≤ Λ^2 := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)]
    change 1+(Real.log 6 + Λ) ≤ Λ^2
    nlinarith only [hL,Real.log_le_sub_one_of_pos (show (0:ℝ) < 6 by norm_num)]
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (pow_nonneg hl₀.le _))
  refine hs.trans ?_
  have hl₃ := Real.log_natCast_nonneg (6*H)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl₂ K)
    (by positivity)).trans ?_
  change 2*((6*H:ℕ):ℝ)^2 * (Λ^2)^K ≤ (12*(H:ℝ)*Λ^K)^2
  rw [Nat.cast_mul,Nat.cast_ofNat,← pow_mul Λ, Nat.mul_comm 2 K,pow_mul]
  nlinarith only [mul_nonneg (sq_nonneg (H:ℝ)) (sq_nonneg (Λ^K))]

private theorem jt_bad_pay {M N Q D E H L : ℝ} (_hM : 0 ≤ M) (hN : 0 ≤ N)
    (hQ : 0 < Q) (hD : 0 < D) (hE : 0 < E) (hL : 0 < L) (K P a : ℕ)
    (h : H ≤ 4*M*N*L^P) :
    (2*E*(4*N/(Q*D*E)*(L^a)⁻¹)) * (L^8*(12*H*L^K)) ≤
      384 * (M*N^2/(Q*D)) * L^(P+8+K) * (L^a)⁻¹ := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 12))
      (by positivity)) (by positivity)) (by positivity)).trans_eq ?_
  rw [pow_add L (P+8) K,pow_add L P 8]
  field_simp
  ring

theorem jt_bad_s_sum (h : R5BadScale (2^k) N Q D R a)
    (hp : Physical (2^k) P M N B A)
    (hA : ShortUnits L A) (hell : RightUnits L ell) (hLH : L ≤ 2^k)
    (hℓ : R4Lambda J D R (2^k) ell) (hl : 6 ≤ Real.log ((2^k:ℕ):ℝ)) :
    badSCost (2^k) L M N Q D R A ell ≤
    384 * ((M:ℝ)*N^2/((Q:ℝ)*D)) * (Real.log ((2^k:ℕ):ℝ))^(P+8+r5BadSPow J) *
      ((Real.log ((2^k:ℕ):ℝ))^a)⁻¹ := by
  let H := (2:ℕ)^k
  let Λ := Real.log H
  let E := r4ZeroE H N
  let C := 4*N/(r5Y H N Q D:ℝ)*(Λ^a)⁻¹
  let G (q d : ℕ) := ∑ m ∈ r5MS M, ∑ n ∈ r5BadNDiv L N (q*d) m A, r5BadU L J m A n ^ 2
  have hl₀ : 0 < Λ := by change 6 ≤ Λ at hl; linarith
  have he₀ : 0 < E := r4_zero_e_pos (by unfold H; positivity) N
  have hq₀ := h.hQ
  have hd₀ := h.hD
  have hC : 0 ≤ C := by unfold C; positivity
  refine le_trans (b := 2*(E:ℝ)*C*(∑ q ∈ r4Band Q, ∑ d ∈ r4Ds H D, G q d)) ?_ ?_
  · rw [badSCost,moveSum,mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (Nat.Coprime L) (r4Band Q))
      (fun q _ _ => mul_nonneg (by positivity) (sum_nonneg fun _ _ =>
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)))
    refine sum_le_sum fun q hq => ?_
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (Nat.Coprime L) (r4Ds H D))
      (fun d _ _ => mul_nonneg (by positivity)
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)))
    refine sum_le_sum fun d hd => ?_
    obtain ⟨hq,hqL⟩ := mem_filter.mp hq
    obtain ⟨hd,hdL⟩ := mem_filter.mp hd
    refine (sum_le_sum fun e he =>
      jt_bad_s_point h hp hA hell hLH (hqL.mul_right hdL) hℓ hq hd (mem_filter.mp he).1 (mem_filter.mp he).2).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_assoc (2*(E:ℝ))]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (card_filter_le _ _).trans (r5_bad_aux_card H N))
      (mul_nonneg hC (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  · have hsum := (jt_bad_qd_sum hp hA Q D J).trans
      (mul_le_mul_of_nonneg_left (jt_bad_shift_moment hp hA hLH J hl) (by positivity))
    refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*(E:ℝ)*C)).trans ?_
    unfold C r5Y
    rw [Nat.cast_mul,Nat.cast_mul]
    exact jt_bad_pay (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity) (by positivity)
      (by positivity) hl₀ (r5BadSPow J) P a hp.lower

theorem adjusted_bad_s : AdaptedBound badSCost := by
  intro J P a
  let b := P+8+r5BadSPow J
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually (jt_bad_scale (b+(a+1))),
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht).eventually_ge_atTop 384]
      with k hu hl H L _ _ hLH M N B A hp hA Q D R hs _ ell hℓ hell _
  have h := hu P M N Q D R B A hp hs
  have hQ := h.hQ
  have hD := h.hD
  have hL : 0 < Real.log H := zero_lt_two.trans_le h.hL
  have hL' : 384 ≤ Real.log H := hl
  refine (jt_bad_s_sum h hp hA hell hLH hℓ ((by norm_num : (6:ℝ) ≤ 384).trans hL')).trans
    (le_trans (le_of_eq ?_) (r5_pay (H := H) M N Q D a hL' hL))
  change 384*((M:ℝ)*N^2/((Q:ℝ)*D))*(Real.log H)^b*((Real.log H)^(b+(a+1)))⁻¹ =
    384*((M:ℝ)*N^2/((Q:ℝ)*D*(Real.log H)^(a+1)))
  rw [pow_add (Real.log H) b (a+1)]
  field_simp

theorem adjusted_bad : AdaptedBound badCost := by
  intro J P a
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [adjusted_bad_s J P (a+1),jt_z_bound J P (a+1),
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht).eventually_ge_atTop 2]
      with k hs hz hl H L hE hL hLH M N B A hp hA Q D R h hR ell he hell hshape
  have hl' : 2 ≤ Real.log H := hl
  refine (Bad.bad_cost_split _ _ _ _ _ _ _ _ _).trans
    ((add_le_add (hs L hE hL hLH M N B A hp hA Q D R h hR ell he hell hshape)
      (hz M N B A hp Q D R h ell he)).trans ?_)
  rw [← two_mul]
  exact r5_pay M N Q D a hl' (by linarith)

end JointTenth.Variance

end
end

section
/-!
Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure and
PortWangSieveS4S5S6SingleMarkUpperPremises in goldbach-proofs,
commit f4c721348ad9eaa771f94ca31ca511989fca50c4, Apache-2.0.
The source arguments used here occur in Parts 011, 012 and 018, MotionEstimates and Movement.
The hypotheses give the needed size inequalities directly.
-/

open Finset Filter FIGold FIGold.Bad Goldbach.Dyadic2k.HighModulus
open scoped Classical
noncomputable section
namespace JointTenth.Variance

theorem jt_outer_bound (J : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (P M N Q D R : ℕ) (B A : ℕ → ℝ) (γ : ℕ → ℕ → ℂ),
      Physical H P M N B A → Scale H N Q D R → R4Gamma J Q D H γ →
      r4OuterCost H M N Q D B γ ≤ (M:ℝ)*Q*D*(Real.log H)^r4CostPow J := by
  filter_upwards [r4_aux_cost,(Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 2] with H haux hl P M N Q D R B A γ hp hs hg
  have hl' : 2 ≤ Real.log H := hl
  have hl₀ : 0 < Real.log H := by linarith
  have hqH : 2*Q ≤ H :=
    hs.qsmall.trans ((Nat.le_mul_of_pos_left _ (show 0 < M by have := hp.short; have := hp.order; omega)).trans hp.upper)
  have hm := hp.short.trans hp.order
  have hM : 2*M ≤ H :=
    ((Nat.mul_le_mul_right M (show 2 ≤ N by have := hp.short; omega)).trans_eq
      (Nat.mul_comm _ _)).trans hp.upper
  have hms : r4MS M ⊆ Ioc 0 (2*M) :=
    (filter_subset _ _).trans (Ioc_subset_Ioc_left (Nat.zero_le _))
  have hm' := r4_L2 (j := 7) (by omega : 0 < M) hM hms hl' (fun m => |B m|)
    (fun m _ => hp.longWeight m) (fun _ _ => abs_nonneg _)
  rw [r4_outer_eq]
  apply (mul_le_mul (mul_le_mul (haux N) hm' (sum_nonneg fun _ _ => sq_nonneg _)
    (sq_nonneg _)) (r4_Gamma_energy hg hs.qpos hqH hl')
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq
  unfold r4CostPow
  rw [pow_add,pow_add]
  ring
theorem jt_control (J a : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (P M N Q D R : ℕ) (B A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ),
      Physical H P M N B A → Scale H N Q D R → R4Lambda J D R H ell →
      r5VarianceError H M N Q D R A ell ≤
      (∑ w ∈ r4Outer H M N Q D, ((w.2.2.2.divisors.card:ℝ)^J /
        ((w.2.2.1*w.2.2.2).totient:ℝ) * r5RowMass N A w.1.1 w.1.2)^2)
      * ((Real.log H)^a)⁻¹ := by
  filter_upwards [r5_loss_le J a] with H hh P M N Q D R B A ell hp hs he
  have hN := hp.short
  have hM : 2*M ≤ H :=
    ((Nat.mul_le_mul_right M (show 2 ≤ N by omega)).trans_eq (Nat.mul_comm _ _)).trans hp.upper
  have hR := hs.cap
  rw [r5VarianceError,sum_mul]
  refine sum_le_sum fun w hw => ?_
  obtain ⟨_,hmd⟩ := mem_product.mp hw
  obtain ⟨hm,hqd⟩ := mem_product.mp hmd
  obtain ⟨hq,hd⟩ := mem_product.mp hqd
  have hl := Nat.mul_pos (mem_filter.mp hq).2.1.pos (mem_filter.mp (mem_filter.mp hd).1).2.1.pos
  have h := hh _ _ _ _ _ _ he hd hs.rpos hR hl (mem_filter.mp hm).2.pos
    ((mem_Ioc.mp (mem_filter.mp hm).1).2.trans hM)
  refine (pow_le_pow_left₀ (norm_nonneg _) (r5_row_error H N R A ell w.1.1 w.1.2 w.2.1 _ _ hl) 2).trans ?_
  rw [div_pow,mul_pow]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (sq_nonneg _)) (sq_nonneg _)).trans_eq ?_
  ring
theorem jt_aux_row_energy {P H M N : ℕ} {A B : ℕ → ℝ} (hp : Physical H P M N B A)
    (hH : 0 < H) (hl : 2 ≤ Real.log H) (hEN : 2*r4ZeroE H N ≤ N) :
    (∑ e ∈ r4Aux H N, ∑ u ∈ range e, r5RowMass N A e u ^ 2) ≤
      (N:ℝ)^2*(Real.log H)^530 := by
  let E := r4ZeroE H N
  have he₀ : 0 < E := r4_zero_e_pos hH N
  have hN := hp.short
  have hNH := (Nat.mul_le_mul_right N (show 2 ≤ M by have := hp.order; omega)).trans hp.upper
  have hA : (∑ n ∈ Ioc N (2*N), |A n|^2) ≤ (N:ℝ)*(Real.log H)^527 :=
    r4_L2 (j := 4) (by omega : 0 < N) hNH (Ioc_subset_Ioc_left (Nat.zero_le N)) hl
      (fun n => |A n|) (fun n _ => hp.shortWeight n) (fun _ _ => abs_nonneg _)
  have hcard : (r4Aux H N).card ≤ 2*E := by
    have hsub : r4Aux H N ⊆ Ioc 0 (2*E) := fun e he =>
      mem_Ioc.mpr ⟨r4_aux_pos he,(r4_zero_aux_mem he).2⟩
    simpa only [Nat.card_Ioc,Nat.sub_zero] using card_le_card hsub
  have hu (e : ℕ) (he : e ∈ r4Aux H N) :
      (∑ u ∈ range e, r5RowMass N A e u ^ 2) ≤
        (3*(N:ℝ)/E) * ((N:ℝ)*(Real.log H)^527) := by
    obtain ⟨hle,hge⟩ := r4_zero_aux_mem he
    refine (r5_residue_energy A (r4_aux_pos he)).trans
      (mul_le_mul ?_ hA (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    rw [le_div_iff₀ (by positivity : 0 < (E:ℝ))]
    have hh : (2*N/e + 1)*E ≤ 3*N := calc
      _ ≤ (2*N/e + 1)*e := Nat.mul_le_mul_left _ hle
      _ ≤ _ := by rw [Nat.add_mul, one_mul]; have := Nat.div_mul_le_self (2*N) e; omega
    exact_mod_cast hh
  have hl₀ := Real.log_natCast_nonneg H
  refine (sum_le_sum hu).trans ?_
  rw [sum_const,nsmul_eq_mul]
  calc
    _ ≤ (2*(E:ℝ))*((3*(N:ℝ)/E) * ((N:ℝ)*(Real.log H)^527)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = (N:ℝ)^2 * ((Real.log H)^527 * 6) := by field_simp; ring
    _ ≤ _ := by
      rw [show 530 = 527+3 from rfl,pow_add]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((show (6:ℝ) ≤ 2^3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hl 3))
        (by positivity)) (sq_nonneg _)
theorem jt_outer_energy :
    ∀ᶠ H : ℕ in atTop, ∀ (J P M N Q D R : ℕ) (B A : ℕ → ℝ),
      Physical H P M N B A → Scale H N Q D R →
      (∑ w ∈ r4Outer H M N Q D,
        ((w.2.2.2.divisors.card:ℝ)^J / ((w.2.2.1*w.2.2.2).totient:ℝ) *
          r5RowMass N A w.1.1 w.1.2)^2) ≤
        (M:ℝ)*N^2/((Q:ℝ)*D)*(Real.log H)^r5EnergyPow J := by
  filter_upwards [jt_energy_ranges,eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2]
    with H hh hH hl J P M N Q D R B A hp hs
  have hl' : 2 ≤ Real.log H := hl
  have hl₀ := Real.log_natCast_nonneg H
  obtain ⟨he,hqd⟩ := hh P M N Q D R B A hp hs
  have hm : ((r4MS M).card:ℝ) ≤ (M:ℝ) := by
    have hc : (r4MS M).card ≤ M := (card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
    exact_mod_cast hc
  rw [r5_outer_factor H M N Q D (fun q d => (d.divisors.card:ℝ)^J / ((q*d).totient:ℝ))
    (r5RowMass N A)]
  refine (mul_le_mul (mul_le_mul hm (r5_mod_energy J hs.qpos hs.dpos hqd hl')
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
      (jt_aux_row_energy hp hH hl' he) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      (by positivity)).trans_eq ?_
  have hpow : r5EnergyPow J = (2+2*(2^(2*(J+1)+1)-1))+530 := by unfold r5EnergyPow; omega
  rw [hpow,pow_add (Real.log H) _ 530]
  ring

theorem jt_replacement (J a : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (P M N Q D R : ℕ) (B A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ),
      Physical H P M N B A → Scale H N Q D R → R4Lambda J D R H ell →
      r5VarianceError H M N Q D R A ell ≤ r4V0 H M N Q D a := by
  filter_upwards [jt_control J (a+r5EnergyPow J),jt_outer_energy] with
    H hh hu P M N Q D R B A ell hp hs he
  have hl := Real.log_natCast_nonneg H
  refine (hh _ _ _ _ _ _ _ _ _ hp hs he).trans ?_
  refine (mul_le_mul_of_nonneg_right (hu J _ _ _ _ _ _ _ _ hp hs) (by positivity)).trans ?_
  have h₀ : 1 < H := calc
    1 < M*N := by have := hp.short; have := hp.order; nlinarith
    _ ≤ H := hp.upper
  have hL := Real.log_pos (by exact_mod_cast h₀ : (1:ℝ) < H)
  have hq := hs.qpos
  have hd := hs.dpos
  rw [r4V0,pow_add]
  exact le_of_eq (by field_simp)

end JointTenth.Variance

end
end

section
/-!
Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure and
PortWangSieveS4S5S6SingleMarkUpperPremises in goldbach-proofs,
commit f4c721348ad9eaa771f94ca31ca511989fca50c4, Apache-2.0.
The source arguments used here occur in Parts 011, 012 and 018, MotionEstimates and Movement.
The hypotheses give the needed size inequalities directly.
-/

open Finset Filter FIGold FIGold.Bad Goldbach.Dyadic2k.HighModulus
open scoped Classical
noncomputable section
namespace JointTenth.Variance

private theorem pp_total {J H L P M N Q D R : ℕ} {B A : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}
    (hp : Physical H P M N B A) (hs : Scale H N Q D R)
    (hℓ : R4Lambda J D R H ell) (hH : 0 < H) (hl : 2 ≤ Real.log H)
    (hrH : 2*R ≤ H) (hEN : 2*r4ZeroE H N ≤ N) (hqd : 4*(Q*D) ≤ H) :
    ppCost H L M N Q D R A ell ≤ (N:ℝ)^2/((Q:ℝ)*D)*(Real.log H)^r5PPPow J := by
  let f (q d : ℕ) := ((q*d).divisors.card:ℝ)^(2*J+3) / ((Q:ℝ)*D)^2
  let g (e : ℕ) := ∑ u ∈ range e, r5RowMass N A e u ^ 2
  let c := (Real.log H)^(2+2*r4ZeroLoss J)
  have hM : 0 < M := by have := hp.short; have := hp.order; omega
  have hY := Nat.mul_pos hs.qpos hs.dpos
  have h₀ := Real.log_natCast_nonneg H
  have hc : 0 ≤ c := by unfold c; positivity
  have hf (q d : ℕ) : 0 ≤ f q d := by unfold f; positivity
  have hg (e : ℕ) : 0 ≤ g e := sum_nonneg (fun _ _ => sq_nonneg _)
  refine le_trans (b := (∑ q ∈ r4Band Q, ∑ d ∈ r4Ds H D, f q d) *
    (c * ∑ e ∈ r4Aux H N, g e)) ?_ ?_
  · rw [ppCost,moveSum,sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (Nat.Coprime L) (r4Band Q))
      (fun q _ _ => mul_nonneg (sum_nonneg fun d _ => hf q d)
        (mul_nonneg hc (sum_nonneg fun e _ => hg e))))
    refine sum_le_sum fun q hq => ?_
    rw [sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (Nat.Coprime L) (r4Ds H D))
      (fun d _ _ => mul_nonneg (hf q d) (mul_nonneg hc (sum_nonneg fun e _ => hg e))))
    refine sum_le_sum fun d hd => ?_
    rw [mul_sum (a := c),mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun e => f q d * (c * g e))
      (filter_subset (fun e => (q*d).Coprime e) (r4Aux H N))
      (fun e _ _ => mul_nonneg (hf q d) (mul_nonneg hc (hg e))))
    exact sum_le_sum fun e he => r5_pp_point hℓ hs.rpos hrH hl hM hY
      (mem_filter.mp hq).1 (mem_filter.mp hd).1 (mem_filter.mp he).1
  · refine (mul_le_mul (r5_pp_mod J hs.qpos hs.dpos hqd hl)
      (mul_le_mul_of_nonneg_left (jt_aux_row_energy hp hH hl hEN) hc)
      (mul_nonneg hc (sum_nonneg fun _ _ => hg _)) (by positivity)).trans_eq ?_
    unfold c r5PPPow
    rw [pow_add (Real.log H) ((1+r4EnergyPow (J+2))+(2+2*r4ZeroLoss J)) 530,
      pow_add (Real.log H) (1+r4EnergyPow (J+2)) (2+2*r4ZeroLoss J)]
    ring

theorem adjusted_pp : AdaptedBound ppCost := by
  intro J P a
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [ht.eventually jt_energy_ranges,
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 2,ht.eventually_gt_atTop 0,
    hn.eventually (abl_eventually_logPower_mul_le_rpow (r5PPPow J+a)
      (C := 1) (η := 1/1000000) (by norm_num) (by norm_num))] with k h₁ h₃ h₄ h₅
  intro H
  change 0 < H at h₄
  change 2 ≤ Real.log H at h₃
  change 1 * (Real.log H)^(r5PPPow J+a) ≤ (H:ℝ)^(1/1000000:ℝ) at h₅
  intro L _ _ _ M N B A hp _ Q D R hs _ ell hℓ _ _
  obtain ⟨hEN,hqd⟩ := h₁ P M N Q D R B A hp hs
  have hu := hs.width
  have hrH := hs.cap
  refine (pp_total (L := L) hp hs hℓ h₄ h₃ hrH hEN hqd).trans ?_
  have hy : 1 ≤ ((Q*D*r4ZeroE H N:ℕ):ℝ) :=
    by exact_mod_cast Nat.mul_pos (Nat.mul_pos hs.qpos hs.dpos) (r4_zero_e_pos h₄ N)
  have hq := hs.qpos
  have hd := hs.dpos
  have hL : 0 < Real.log H := by linarith
  rw [one_mul,pow_add (Real.log H)] at h₅
  have hm : (Real.log H)^r5PPPow J * (Real.log H)^a ≤ (M:ℝ) :=
    h₅.trans ((le_mul_of_one_le_left (by positivity) hy).trans
      (hu.trans (by exact_mod_cast hp.order)))
  change _ ≤ (M:ℝ)*N^2/((Q:ℝ)*D*(Real.log H)^a)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (b := ((Real.log H)^r5PPPow J * (Real.log H)^a) * N^2) ?_
    (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
  exact le_of_eq (by field_simp)

end JointTenth.Variance

end
end

section
/-!
Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure and
PortWangSieveS4S5S6SingleMarkUpperPremises in goldbach-proofs,
commit f4c721348ad9eaa771f94ca31ca511989fca50c4, Apache-2.0.
The source arguments used here occur in Parts 011, 012 and 018, MotionEstimates and Movement.
The hypotheses give the needed size inequalities directly.
-/

open Finset Filter FIGold FIGold.Bad Goldbach.Dyadic2k.HighModulus
open scoped Classical
noncomputable section
namespace JointTenth.Variance

open private WangS1.moveMixMask WangS1.moveMixFull WangS1.move_mix_sum
  from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Movement

/- The first nonzero frequency is already outside the short
Fourier window. It suffices to use the rapid tail here. -/
private theorem move_mix_mask_bound {H L P M N Q D R d e i : ℕ} {A B : ℕ → ℝ}
    {x y : ℕ × ℕ} [hh : R6Large H]
    (hp : Physical H P M N B A) (hs : Scale H N Q D R)
    (hmix : Mixed H M Q D R) (hi : R6Rapid H i (r6BoxU H) (1/(H:ℝ)^2))
    (hL : 0 < L) (hLn : L.Coprime x.1) (hLd : L.Coprime d)
    (hd : d ∈ r4Ds H D) (he : e ∈ r4Aux H N)
    (hx : x ∈ r4ZeroCoords H N R 1 d e) (hy : y ∈ r4ZeroCoords H N R 1 d e) :
    ‖∑ q ∈ Ico Q (2*Q), r5MaskMix L M x.1 d x.2 (L*e*y.1) q‖ ≤
      (M:ℝ)/((Q:ℝ)*(D:ℝ)^2*(H:ℝ)^(1/10000:ℝ)) := by
  have hn₀ := hp.short
  have hm₀ : 0 < M := by have := hp.order;omega
  have hH : 0 < (H:ℝ) := r6_pos
  have hnH := (Nat.le_mul_of_pos_left N hm₀).trans hp.upper
  have hqH := (Nat.le_mul_of_pos_left Q (show 0 < 2 by decide)).trans (hs.qsmall.trans hnH)
  obtain ⟨hn,hr⟩ := mem_product.mp (mem_filter.mp hx).1
  have hn' : 0 < x.1 := Nat.zero_lt_of_lt (mem_Ioc.mp hn).1
  have hd' := (mem_filter.mp (mem_filter.mp hd).1).2.1.pos
  have he' := r4_aux_pos he
  have hr' := r4_zero_r_range hr
  have hyv := (mem_product.mp (mem_filter.mp hy).1).1
  have hv₀ : 0 < y.1 := Nat.zero_lt_of_lt (mem_Ioc.mp hyv).1
  have ha₀ : 0 < L*e*y.1 := by positivity
  have hq := hs.qsmall.trans (mem_Ioc.mp hn).1.le
  have hmask : ∀ q : ℕ, q.Coprime (L*e*y.1) → L.Coprime (q*d) := by
    intro q hq
    have hqL := (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp hq).1).1
    exact Nat.coprime_mul_iff_right.mpr ⟨hqL.symm, hLd⟩
  let U := r6BoxU H
  have hu : 1 < U := Real.one_lt_rpow hh.large (by norm_num)
  have hu₀ : 0 < U := zero_lt_one.trans hu
  have hc : U^2 = (H:ℝ)^(2*r6η) := by
    rw [show U = r6BoxU H from rfl,r6_box_pow];norm_num [r6η]
  let X := 1/U^2
  have hw (q : ℕ) (hq : q ∈ Ico Q (2*Q)) : ((q*d*x.2:ℕ):ℝ)/M ≤ X := by
    have ht : q*d*x.2 ≤ 8*Q*D*R :=
      (Nat.mul_le_mul (Nat.mul_le_mul (mem_Ico.mp hq).2.le
        (mem_Ico.mp (mem_filter.mp (mem_filter.mp hd).1).1).2.le) hr'.2.2).trans_eq (by ring)
    unfold X
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm,hc]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) (by positivity)).trans hmix
  have h₀ : r5Frequencies (1/U) = ∅ := by
    have hf : ⌊1/U⌋ = (0:ℤ) := Int.floor_eq_zero_iff.mpr ⟨by positivity,(div_lt_one hu₀).mpr hu⟩
    rw [r5Frequencies,hf]; simp
  have hm := r5_mix_partial_bound (H := L) hm₀ hn' hs.qpos hr'.1 hd'
    hLn hmask ha₀ hq i hw hu₀ (show U*X ≤ 1/U by unfold X;exact le_of_eq (by field_simp))
  rw [h₀,sum_empty,mul_zero,add_zero,← mul_assoc] at hm
  have hQ : R6Up H Q 1 := ⟨by positivity,by rw [Real.rpow_one];exact_mod_cast hqH⟩
  have hR : R6Up H x.2 1 := ⟨by positivity,by rw [Real.rpow_one];exact_mod_cast hr'.2.2.trans hs.cap⟩
  have hx' : X ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ hu.le)
  have ht := hi ((Q:ℝ)*x.2) 1 X (by positivity) (by
    exact ((hQ.times hR).raise (b:=12) (by norm_num)).le.trans_eq (by norm_num))
    zero_le_one (one_le_pow₀ hh.large.le) (by unfold X;positivity) (hx'.trans (one_le_pow₀ hh.large.le))
  refine (hm.trans ht).trans ?_
  rw [hs.one,Nat.cast_one,one_pow,mul_one]
  have hq₀ := hs.qpos
  refine div_le_div₀ (by positivity) (by exact_mod_cast (show 1 ≤ M from hm₀)) (by positivity) ?_
  rw [sq]
  exact mul_le_mul (by exact_mod_cast hqH)
    ((r6_mono (H:=H) (show (1/10000:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _))
    (by positivity) (by positivity)

private def MoveMixInput : Prop :=
  ∀ P : ℕ, ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
    ∀ L : ℕ, 0 < L → L ≤ H →
    ∀ (M N : ℕ) (B A : ℕ → ℝ), Physical H P M N B A → ShortUnits L A →
    ∀ Q D R : ℕ, Scale H N Q D R → Mixed H M Q D R →
    ∀ d ∈ dBand H L D, ∀ e ∈ r4Aux H N, ∀ x ∈ r4ZeroCoords H N R 1 d e,
    ∀ y ∈ r4ZeroCoords H N R 1 d e,
      ‖WangS1.moveMixFull L M Q d e A x y‖ ≤ (M:ℝ)/((Q:ℝ)*(D:ℝ)^2*(H:ℝ)^(1/10000:ℝ))

private theorem move_mix_input : MoveMixInput := by
  intro P
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  obtain ⟨i,hi⟩ := r6_rapid 2 (show (0:ℝ) < 1/1000000 by norm_num)
  filter_upwards [ht.eventually hi, ht.eventually r6_large]
    with k hh hl H L hL hH M N B A hp hA Q D R hq hmix d hd e he x hx y hy
  have : R6Large H := hl
  by_cases ha : A x.1 = 0
  · simp only [WangS1.moveMixFull,WangS1.moveMixMask,ite_eq_left ha,sum_const_zero,norm_zero]
    positivity
  · simp only [WangS1.moveMixFull,WangS1.moveMixMask,ite_eq_right ha]
    exact move_mix_mask_bound hp hq hmix hh hL (hA _ ha)
      (mem_filter.mp hd).2 (mem_filter.mp hd).1 he hx hy

private theorem move_mix_total {H L P J M N Q D R : ℕ} {A B : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}
    (hev : Even L) (hp : Physical H P M N B A) (hℓ : R4Lambda J D R H ell)
    (h : R5BadScale H N Q D R 0) (hEN : 2*r4ZeroE H N ≤ N)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ d ∈ dBand H L D, ∀ e ∈ r4Aux H N,
      ∀ x ∈ r4ZeroCoords H N R 1 d e, ∀ y ∈ r4ZeroCoords H N R 1 d e,
      ‖WangS1.moveMixFull L M Q d e A x y‖ ≤ C) :
    mixedCost H L M N Q D R A ell ≤ C*D*N^2*(Real.log H)^r5MixPow J := by
  have hL := Real.log_natCast_nonneg H
  rcases (qBand L Q).eq_empty_or_nonempty with hq|hq
  · simp only [mixedCost,moveSum,hq,sum_empty]
    positivity
  rw [WangS1.move_mix_sum _ _ _ _ _ _ _ hev hq]
  let G (e : ℕ) := ∑ u ∈ range e, r5RowMass N A e u ^ 2
  let c := (Real.log H)^(2+2*r4ZeroLoss J)
  have hc : 0 ≤ c := by unfold c; positivity
  have hg (e : ℕ) : 0 ≤ G e := sum_nonneg fun _ _ => sq_nonneg _
  refine le_trans (b := C * (c * ∑ d ∈ r4Ds H D, (d.divisors.card:ℝ)^(2*J)) *
      (∑ e ∈ r4Aux H N, G e)) ?_ ?_
  · rw [mul_sum (a := c),mul_sum (a := C),sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (Nat.Coprime L) (r4Ds H D))
      (fun d _ _ => mul_nonneg (by positivity) (sum_nonneg fun e _ => hg e)))
    refine sum_le_sum fun d hd => ?_
    have hdr := (mem_filter.mp hd).1
    rw [mul_sum]
    refine sum_le_sum fun e he => ?_
    exact (Complex.re_le_norm _).trans
      ((r5_pairs_le (r4_aux_pos he) H N R 1 d A ell _ hC (hf d hd e he)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (r5_lambda_l1_sq hℓ h.hR h.hRH hdr h.hL) hC) (hg e)))
  · have hH : 0 < H := by have := h.hH; omega
    refine (mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h.d_moment J) hc) hC)
      (jt_aux_row_energy hp hH h.hL hEN) (sum_nonneg fun _ _ => hg _)
      (by positivity)).trans_eq ?_
    unfold c r5MixPow
    rw [pow_add (Real.log H) ((2+2*r4ZeroLoss J)+r4EnergyPow J) 530,
      pow_add (Real.log H) (2+2*r4ZeroLoss J) (r4EnergyPow J)]
    ring

theorem adjusted_mix : AdaptedBound mixedCost := by
  intro J P a
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [move_mix_input P,ht.eventually (jt_bad_scale 0),ht.eventually jt_energy_ranges,
    hn.eventually (abl_eventually_logPower_mul_le_rpow (r5MixPow J+a)
      (C := 1) (η := 1/10000) (by norm_num) (by norm_num))]
      with k hf hb hr hl H L hev hlo hhi M N B A hp hA Q D R hs hmix ell hℓ _ _
  have h₀ : R5BadScale H N Q D R 0 := hb P M N Q D R B A hp hs
  have hEN := (hr P M N Q D R B A hp hs).1
  have hQ := hs.qpos
  have hD := hs.dpos
  have hL : 0 < Real.log H := zero_lt_two.trans_le h₀.hL
  change 1 * (Real.log H)^(r5MixPow J+a) ≤ (H:ℝ)^(1/10000:ℝ) at hl
  rw [one_mul,pow_add] at hl
  have hL₀ : 0 < L := by have := h₀.hH; omega
  refine (move_mix_total hev hp hℓ h₀ hEN (by positivity)
    (hf L hL₀ hhi M N B A hp hA Q D R hs hmix)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (mul_le_mul_of_nonneg_left hl (by positivity))) (Nat.cast_nonneg _))
      (sq_nonneg _)) (by positivity)).trans_eq ?_
  unfold r4V0
  field_simp

end JointTenth.Variance

end
end

section
/-!
Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure and
PortWangSieveS4S5S6SingleMarkUpperPremises in goldbach-proofs,
commit f4c721348ad9eaa771f94ca31ca511989fca50c4, Apache-2.0.
The source arguments used here occur in Parts 011, 012 and 018, MotionEstimates and Movement.
The hypotheses give the needed size inequalities directly.
-/

open Finset Filter FIGold FIGold.Bad Goldbach.Dyadic2k.HighModulus
open scoped Classical
noncomputable section
namespace JointTenth.Variance

open private FIGold.move_form_rows FIGold.move_average_eq
  from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MotionEstimates
theorem adjusted_sum (hj : AdaptedBound goodCost) (hb : AdaptedBound badCost)
    (hm : AdaptedBound mixedCost) (hp : AdaptedBound ppCost) : AdaptedBound moveRemainder := by
  intro J P a
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [hj J P (a+1),hb J P (a+1),hm J P (a+1),hp J P (a+1),
    hlog.eventually_ge_atTop 5] with k h₁ h₂ h₃ h₄ hl
  dsimp only
  intro L hL hH hLH M N B A hw hA Q D R hs hr ell he hright hshape
  have hl' : 5 ≤ Real.log ((2^k:ℕ):ℝ) := hl
  have ht' := r5_pay M N Q D a hl' (by linarith)
  rw [move_expansion _ _ _ _ _ _ _ _ _ hright]
  linarith only [h₁ L hL hH hLH M N B A hw hA Q D R hs hr ell he hright hshape,
    h₂ L hL hH hLH M N B A hw hA Q D R hs hr ell he hright hshape,
    h₃ L hL hH hLH M N B A hw hA Q D R hs hr ell he hright hshape,
    h₄ L hL hH hLH M N B A hw hA Q D R hs hr ell he hright hshape, ht']

def Budget (J a H N : ℕ) (A : ℕ → ℝ) : Prop :=
  R4BDHAt H N 8 (2 * J + 2) (r4ZeroBudget J a) (1 / 1000000) (fun n => (A n : ℂ))

theorem variance (J P a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
      ∀ L : ℕ, Even L → H ≤ 2*L → L ≤ H →
      ∀ (M N : ℕ) (B A : ℕ → ℝ), Physical H P M N B A → ShortUnits L A →
      Budget J (a+1) H N A → ∀ Q D R : ℕ, Scale H N Q D R →
      Mixed H M Q D R → ∀ ell : ℕ → ℕ → ℂ, R4Lambda J D R H ell → RightUnits L ell →
      Rates.Contract H J M N Q R ell →
      moveVariance H L M N Q D R A ell ≤ r4V0 H M N Q D a := by
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  have h := adjusted_sum good adjusted_bad adjusted_mix adjusted_pp
  filter_upwards [h J P (a+1), ht.eventually (jt_replacement J (a+1)),
    hlog.eventually_ge_atTop (4+2*r5Integral)] with k hb he hl
  dsimp only
  intro L hL hlo hup M N B A hp ht' ha Q D R hs hr ell hℓ hu' hshape
  let H : ℕ := 2^k
  have hI := r5_integral_nonneg
  have hu := hb L hL hlo hup M N B A hp ht' Q D R hs hr ell hℓ hu' hshape
  unfold moveRemainder at hu
  have hm := move_smooth H L M N Q D R A ell
  have hv := he _ _ _ _ _ _ _ _ _ hp hs hℓ
  have hl' : 4+2*r5Integral ≤ Real.log H := hl
  have hl₀ : 2 ≤ Real.log H := by linarith
  have h₀ := (move_zero_main_le H L N Q D R ell (fun n => (A n : ℂ))).trans
    (r4_zero_sum_finite hl₀ hs.qpos hs.dpos hℓ hs.rpos hs.cap hs.width ha)
  have h₁ : r5Integral * M * moveZeroMain H L N Q D R ell (fun n => (A n:ℂ)) ≤
      r5Integral * r4V0 H M N Q D (a+1) := by
    exact (mul_le_mul_of_nonneg_left h₀ (show 0 ≤ r5Integral * M by positivity)).trans_eq
      (by unfold r4V0; ring)
  have ht'' := r5_pay M N Q D a hl' (by linarith)
  refine (move_split _ _ _ _ _ _ _ _ _).trans ?_
  unfold H at *
  linarith only [hu,hm,hv,h₁,ht'']

def work (J a : ℕ) := r4CostPow J+2*a+2

theorem distributed (J P a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
      ∀ L : ℕ, Even L → H ≤ 2*L → L ≤ H →
      ∀ (M N : ℕ) (B A : ℕ → ℝ), Physical H P M N B A → Inside L B A →
      ShortUnits L A → Budget J (work J a+1) H N A →
      ∀ Q D R : ℕ, Scale H N Q D R → Mixed H M Q D R →
      ∀ γ ell : ℕ → ℕ → ℂ, R4Gamma J Q D H γ → R4Lambda J D R H ell → RightUnits L ell →
      Rates.Contract H J M N Q R ell →
      ‖moveForm H L Q D R γ ell (r4Rect L M N B A)‖ ≤ (H:ℝ)/(Real.log H)^a := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [variance J P (work J a),ht.eventually (jt_outer_bound J),
    hlog.eventually_ge_atTop 2] with k hv hc hl
  intro H L hL hlo hup M N B A hp hi hu ha Q D R hs hr γ ell hg hℓ hut hshape
  have hl' : 2 ≤ Real.log H := hl
  have hl₀ : 0 < Real.log H := by linarith
  have hq := hs.qpos
  have hd := hs.dpos
  have ht : moveAverage H L M N Q D R B A γ ell =
      moveForm H L Q D R γ ell (r4Rect L M N B A) := by
    rw [FIGold.move_form_rows hi,FIGold.move_average_eq hi]
    simp [r4Aux,hs.smallE]
  rw [← ht]
  refine le_trans ?_ (half_le_self (by positivity : 0 ≤ (H:ℝ)/(Real.log H)^a))
  apply le_of_sq_le_sq _ (by positivity)
  refine (move_cauchy _ _ _ _ _ _ _ _ _ _ _).trans ?_
  refine (mul_le_mul (hc P M N Q D R B A γ hp hs hg)
    (hv L hL hlo hup M N B A hp hu ha Q D R hs hr ell hℓ hut hshape)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
  exact r4_absorb (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hp.upper) hl' _ _

end JointTenth.Variance

end
end
