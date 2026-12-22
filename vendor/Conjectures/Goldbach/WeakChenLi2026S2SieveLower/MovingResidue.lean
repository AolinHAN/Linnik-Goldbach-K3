import Conjectures.Goldbach.RoughSemiprimeJointTenth.MovingResidue
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SpectralMoment

/-!
Adapted from Conjectures.Goldbach.RoughSemiprimeJointTenth.MovingResidue,
goldbach-proofs 535756d182695a46dcc52db63def774131db933d, Apache-2.0.
Reuse the original physical conditions and all estimates independent of
the spectral step. The remaining statements use the new shape of the two cuts.
-/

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
namespace Wang2.Variance

export JointTenth.Variance (Physical Scale Mixed Budget work)
open JointTenth.Variance (jt_bad_scale jt_bad_s_sum jt_energy_ranges jt_replacement
  jt_outer_bound)
open private JointTenth.Variance.pp_total JointTenth.Variance.move_mix_input
  JointTenth.Variance.move_mix_total from Conjectures.Goldbach.RoughSemiprimeJointTenth.MovingResidue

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
  refine (JointTenth.Variance.pp_total (L := L) hp hs hℓ h₄ h₃ hrH hEN hqd).trans ?_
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

theorem adjusted_mix : AdaptedBound mixedCost := by
  intro J P a
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [JointTenth.Variance.move_mix_input P,ht.eventually (jt_bad_scale 0),ht.eventually jt_energy_ranges,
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
  refine (JointTenth.Variance.move_mix_total hev hp hℓ h₀ hEN (by positivity)
    (hf L hL₀ hhi M N B A hp hA Q D R hs hmix)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (mul_le_mul_of_nonneg_left hl (by positivity))) (Nat.cast_nonneg _))
      (sq_nonneg _)) (by positivity)).trans_eq ?_
  unfold r4V0
  field_simp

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

end Wang2.Variance

end
end
