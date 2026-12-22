import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Spectrum.Bands
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part054
import Mathlib
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Boxes.Statement

section

/-!
Adapted from Dyadic2kLitHighModulusGhClosure, logtrusoul,
commit ff8607e35d06ec684a7780f05b7d294d93a72f90. Specific changes
retain the divisibility by the level in the single-frequency estimate.
-/
section
open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

variable {r s : ℕ} [NeZero (r*s)] {ε : ℤ} {A : ℝ} {L : ℕ} {P : R7Resolution r s ε A L}
    {S T : Finset ℕ} {a b : ℕ → ℂ}
    {M D X C : ℝ} {h k j ℓ w n m : ℕ}
    {x : ℕ} {J : ℝ}

theorem SoloResolved.block (p : SoloResolved P) (he : |ε| = 1)
    (hx : 0 < x) (hT : ∀ n ∈ T, 0 < n) (q : SingleRating (r*s) x M)
    (hd : 0 ≤ D) (d : Dominates (r*s) (2^(2*h)) T b D) :
    let _ := P.mΩ
    let μ := P.μd h+P.μc h
    ∀ K : P.Ω → ℂ, AEStronglyMeasurable K μ → ∀ W : ℝ, 0 ≤ W →
      (∀ᵐ i ∂μ, ‖K i‖ ≤ W) →
      Integrable (paired P.B P.B' {x} T (fun _ => 1) b 0 0 0 K) μ ∧
      (∫ i, ‖paired P.B P.B' {x} T (fun _ => 1) b 0 0 0 K i‖ ∂μ) ≤
        W * (bandCost h * (Real.sqrt M * Real.sqrt D)) := by
  let _ := P.mΩ
  intro _ μ K hm W hW hK
  have hL : Paid μ (packet P.B {x} (fun _ => 1) 0) (bandCost h * M) :=
    p.1 h x hx M q
  have hR : Paid μ (packet P.B' T b 0) (bandCost h * D) :=
    p.2.apply he hd hT d
  have hm' : AEStronglyMeasurable (paired P.B P.B' {x} T (fun _ => 1) b 0 0 0 K) μ :=
    hm.mul (hL.1.aestronglyMeasurable.mul
      (continuous_star.comp_aestronglyMeasurable hR.1.aestronglyMeasurable))
  have hb : ∀ᵐ i ∂μ, ‖paired P.B P.B' {x} T (fun _ => 1) b 0 0 0 K i‖ ≤
      W * (Real.sqrt (‖packet P.B {x} (fun _ => 1) 0 i‖^2) *
        Real.sqrt (‖packet P.B' T b 0 i‖^2)) := by
    filter_upwards [hK] with i hi
    simp only [paired,Nat.add_zero,norm_mul,norm_star,Real.sqrt_sq (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right hi (by positivity)
  obtain ⟨hi,hq⟩ := integrated_majorant hL.int hR.int (fun _ => sq_nonneg _)
    (fun _ => sq_nonneg _) hL.2 hR.2 hW hm' hb
  refine ⟨hi,hq.trans_eq ?_⟩
  rw [Real.sqrt_mul (bandCost_pos h).le,Real.sqrt_mul (bandCost_pos h).le,
    mul_mul_mul_comm (Real.sqrt (bandCost h)),←sq,Real.sq_sqrt (bandCost_pos h).le]

set_option maxHeartbeats 450000 in
theorem unshifted_identity (C X M D : ℝ) (L n m h : ℕ) (ξ : ℂ) :
    weight C X L n m h ξ *
      (bandCost h * (Real.sqrt (allowance n m h ξ*M) * Real.sqrt (allowance n m h ξ*D))) =
    (kernelFee C X L n * (priceConstant * (Real.sqrt M * Real.sqrt D)) *
      r7FourierWeight ξ) * (1/2)^h := by
  have hh := zero_le_one.trans (allowance_ge n m h ξ)
  rw [Real.sqrt_mul hh,Real.sqrt_mul hh,mul_mul_mul_comm (Real.sqrt (allowance n m h ξ)),
    ←sq,Real.sq_sqrt hh]
  unfold weight allowance bandCost kernelFee r7FourierWeight
  rw [pow_add _ m 4,pow_add _ (4*n) 7,mul_comm 2 h,pow_mul (2:ℝ) h 2,div_pow (1:ℝ) 2 h,one_pow]
  field_simp

theorem single_identity (C X M D : ℝ) (L h : ℕ) (ξ : ℂ) :
    weight C X L 0 0 h ξ * (bandCost h * (Real.sqrt M * Real.sqrt D)) =
    (kernelFee C X L 0 * (priceConstant * (Real.sqrt M * Real.sqrt D)) *
      r7FourierWeight ξ) * (1/2)^h := by
  simpa [allowance] using unshifted_identity C X M D L 0 0 h ξ

def singleFee (C X : ℝ) (L : ℕ) (M D : ℝ) : ℝ :=
  kernelFee C X L 0 * (priceConstant * (Real.sqrt M * Real.sqrt D)) * 2

theorem SoloResolved.total (p : SoloResolved P) (ha : ∀ i, P.a i ≤ 1/4)
    (he : |ε| = 1) (ho : Odd (r*s))
    (hx : 0 < x) (hT : ∀ z ∈ T, 0 < z) (q : SingleRating (r*s) x M)
    (hJ : 0 < J) (ht : ∀ z ∈ T, J/2 ≤ (z:ℝ) ∧ (z:ℝ) ≤ 2*J)
    (c : Decay A L 0 0 C) (hX : 0 < X) (Y : ℝ) (ξ : ℂ) (b : ℕ → ℂ) :
    let _ := P.mΩ
    let μ := Measure.sum (fun h => P.μd h+P.μc h)
    let K := fun i => r7Transform X Y (P.K i) ξ
    Integrable (paired P.B P.B' {x} T (fun _ => 1) b 0 0 0 K) μ ∧
    (∫ i, ‖paired P.B P.B' {x} T (fun _ => 1) b 0 0 0 K i‖ ∂μ) ≤
      singleFee C X L M (ordinary (r*s) J T b) * r7FourierWeight ξ := by
  let _ := P.mΩ
  have hC := c.1
  have hm := (r7_trace_profile P (Nat.pos_of_mul_pos_right ho.pos) hX Y ξ).1
  have hb := fun h => p.block (h:=h) he hx hT q (ordinary_nn _ hJ T b)
    (ordinary_bound _ _ hJ ht b) _ (hm h) _
    (by unfold weight; positivity : 0 ≤ weight C X L 0 0 h ξ) (c.kernel ha hX Y ξ h)
  simp_rw [single_identity] at hb
  obtain ⟨hi,hq⟩ := integral_norm_dyadic hb
  exact ⟨hi,hq.trans_eq (by unfold singleFee;ring)⟩

theorem SoloResolved.entry (p : SoloResolved P) (ha : ∀ i, P.a i ≤ 1/4)
    (he : |ε| = 1) (ho : Odd (r*s))
    (c : Decay A L 0 0 C) (hX : 0 < X) (Y : ℝ) (ξ : ℂ)
    {y : ℕ} (hx : 0 < x) (hy : 0 < y) (q : SingleRating (r*s) x M) :
    let _ := P.mΩ
    let μ := Measure.sum (fun h => P.μd h+P.μc h)
    let K := fun i => r7Transform X Y (P.K i) ξ
    Integrable (atom P.B P.B' K x (2^0*y)) μ := by
  let _ := P.mΩ
  have hy' : 0 < (y:ℝ) := by positivity
  have ht : ∀ z ∈ ({y}:Finset ℕ), (y:ℝ)/2 ≤ (z:ℝ) ∧ (z:ℝ) ≤ 2*y := by
    intro z hz
    obtain rfl := mem_singleton.mp hz
    constructor <;> linarith
  have hi := (p.total ha he ho hx (by simpa using hy : ∀ z ∈ ({y}:Finset ℕ),0<z)
    q hy' ht c hX Y ξ (fun _ => 1)).1
  rwa [pair_atom] at hi

theorem SoloResolved.geom (p : SoloResolved P) (ha : ∀ i, P.a i ≤ 1/4)
    (he : |ε| = 1) (ho : Odd (r*s))
    (hx : 0 < x) (hT : ∀ z ∈ T, 0 < z) (q : SingleRating (r*s) x M)
    (hJ : 0 < J) (ht : ∀ z ∈ T, J/2 ≤ (z:ℝ) ∧ (z:ℝ) ≤ 2*J)
    (c : Decay A L 0 0 C) (hX : 0 < X) (Y : ℝ) (ξ : ℂ) (b : ℕ → ℂ) :
    ‖∑ y ∈ T, b y * geom r s ε (r7ProfileFourier X Y ξ) x y‖ ≤
      singleFee C X L M (ordinary (r*s) J T b) * r7FourierWeight ξ := by
  let _ := P.mΩ
  have h := (p.total ha he ho hx hT q hJ ht c hX Y ξ (fun n => star (b n))).2
  have hf := (r7_trace_profile P (Nat.pos_of_mul_pos_right ho.pos) hX Y ξ).2
  have hd : ordinary (r*s) J T (fun n => star (b n)) = ordinary (r*s) J T b := by
    simp only [ordinary,coeffSq,norm_star]
  rw [hd] at h
  refine le_trans ?_ ((norm_integral_le_integral_norm _).trans h)
  rw [integrate_paired (fun _ => 1) (fun n => star (b n)) 0
    (fun u hu v hv => by
      obtain rfl := mem_singleton.mp hu
      exact p.entry ha he ho c hX Y ξ hx (hT v hv) q)]
  simp only [Finset.sum_singleton,one_mul,star_star,pow_zero]
  exact le_of_eq (congrArg norm (sum_congr rfl fun v hv => by rw [hf x v hx (hT v hv)]))

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

end

section

/-!
All estimates in this file use real parameters. The small loss inside
the first square root is 0.00011, and the fourth power of the test
scale costs at most 0.0002. The two losses are paid uniformly in H.
-/

noncomputable section
namespace WeakChenS1.Spectral
open Filter MeasureTheory

variable {A G J H P D K C R Z d F : ℝ}

theorem log_scale (hH : 1 ≤ H) (hl : H^(-(10:ℝ)) ≤ D)
    (hu : D ≤ H^(1/20000:ℝ)) : 1 + |Real.log D| ≤ 1 + 10 * Real.log H := by
  have h : 0 < H := by linarith
  have hp : 0 < D := lt_of_lt_of_le (by positivity) hl
  have hlo := Real.log_le_log (by positivity) hl
  have hhi := Real.log_le_log hp hu
  rw [Real.log_rpow h] at hlo hhi
  exact add_le_add le_rfl (abs_le.mpr ⟨by linarith,by linarith [Real.log_nonneg hH]⟩)

theorem fourth_scale (hH : 1 ≤ H) (hd : 0 < D) (hu : D ≤ H^(1/20000:ℝ)) :
    (1 + D)^4 ≤ 16 * H^(20/100000:ℝ) := by
  have hp : 0 < H := by linarith
  have h₁ : 1 ≤ H^(1/20000:ℝ) := Real.one_le_rpow hH (by norm_num)
  calc
    _ ≤ (2 * H^(1/20000:ℝ))^4 := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = _ := by
      rw [mul_pow,← Real.rpow_mul_natCast hp.le]
      norm_num

theorem bessel_scale (hd : 0 < D) :
    (max 1 ((4*Real.pi/D)^2))^(1/4:ℝ) ≤ (1+4*Real.pi) * max 1 D⁻¹ := by
  have hx : 0 ≤ 4*Real.pi/D := by positivity
  refine (Real.rpow_le_rpow_of_exponent_le (le_max_left (1:ℝ) _)
    (by norm_num : (1/4:ℝ) ≤ 1/2)).trans ?_
  rw [← Real.sqrt_eq_rpow]
  have h₁ : 1 ≤ max 1 D⁻¹ := le_max_left _ _
  have h₂ : D⁻¹ ≤ max 1 D⁻¹ := le_max_right _ _
  have he : 0 ≤ 4*Real.pi := by positivity
  rcases le_total 1 ((4*Real.pi/D)^2) with h | h
  · rw [max_eq_right h,Real.sqrt_sq hx,div_eq_mul_inv]
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one) h₂ (by positivity) (by positivity)
  rw [max_eq_left h,Real.sqrt_one]
  exact one_le_mul_of_one_le_of_one_le (by linarith) h₁

theorem diag_scale (hH : 1 ≤ H) (hP : 0 < P) (ha : 0 ≤ A) (ha' : A ≤ H)
    (hp : P ≤ H^(49/100:ℝ)) (hg : G ≤ H^(1/100000:ℝ)) (hk : 0 ≤ K) :
    Real.sqrt (K * (1 + A^(1/2+1/10000+1/10000:ℝ) * Real.sqrt G/P)) ≤
      Real.sqrt (K * 2) * (H^(1/4:ℝ) * H^(11/100000:ℝ)) / Real.sqrt P := by
  have h : 0 < H := by linarith
  have h₁ : P ≤ H^(50022/100000:ℝ) := hp.trans
    (Real.rpow_le_rpow_of_exponent_le hH (by norm_num))
  have h₂ : A^(1/2+1/10000+1/10000:ℝ) * Real.sqrt G ≤ H^(50022/100000:ℝ) := by
    calc
      _ ≤ H^(1/2+1/10000+1/10000:ℝ) * Real.sqrt (H^(1/100000:ℝ)) :=
        mul_le_mul (Real.rpow_le_rpow ha ha' (by norm_num)) (Real.sqrt_le_sqrt hg)
          (Real.sqrt_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [Real.sqrt_eq_rpow,← Real.rpow_mul h.le,← Real.rpow_add h]
        exact Real.rpow_le_rpow_of_exponent_le hH (by norm_num)
  have he : 1 + A^(1/2+1/10000+1/10000:ℝ) * Real.sqrt G/P ≤
      2 * H^(50022/100000:ℝ) / P := by
    rw [le_div_iff₀ hP,add_mul,one_mul,div_mul_cancel₀ _ hP.ne']
    linarith
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left he hk)).trans_eq ?_
  rw [← mul_div_assoc,← mul_assoc,Real.sqrt_div (by positivity),
    Real.sqrt_mul (by positivity : 0 ≤ K*2),Real.sqrt_eq_rpow (H^(_ : ℝ)),
    ← Real.rpow_mul h.le,← Real.rpow_add h]
  norm_num

def ordinaryFactor (d : ℝ) := 18 * (2 + 16*Real.pi/(d*Real.exp (-8)))

theorem ordinaryFactor_pos (hd : 0 < d) : 0 < ordinaryFactor d := by
  unfold ordinaryFactor
  positivity

theorem right_scale (hP : 0 < P) (hd : 0 < d) (hj : 0 < J) (hz : 0 ≤ Z) :
    Real.sqrt ((2+4/(P*(d * Real.exp (-8) / (4*Real.pi*J)))) * (18*Z)) ≤
      Real.sqrt (ordinaryFactor d) * Real.sqrt (1+J/P) * Real.sqrt Z := by
  let T := 16*Real.pi/(d*Real.exp (-8))
  have ht : 0 < T := by unfold T; positivity
  have h : 4/(P*(d * Real.exp (-8) / (4*Real.pi*J))) = T * (J/P) := by
    unfold T
    field_simp
    ring
  rw [h,← Real.sqrt_mul (ordinaryFactor_pos hd).le,← Real.sqrt_mul (by
    have := ordinaryFactor_pos hd; positivity)]
  apply Real.sqrt_le_sqrt
  change (2+T*(J/P))*(18*Z) ≤ (18*(2+T))*(1+J/P)*Z
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hz
  linarith [div_pos hj hP]

def envelope (C K R d H : ℝ) :=
  (C * 16 * (1+4*Real.pi) * R * Real.sqrt (K*2) * Real.sqrt (ordinaryFactor d) * 2) *
    (1+10*Real.log H) * H^(31/100000:ℝ)

theorem envelope_nn (hc : 0 ≤ C) (_hk : 0 ≤ K) (hr : 0 ≤ R) (hH : 1 ≤ H) (d : ℝ) :
    0 ≤ envelope C K R d H := by
  have := Real.log_nonneg hH
  have : 0 < H := by linarith
  unfold envelope
  positivity

set_option maxHeartbeats 1500000 in
theorem envelope_bound (hc : 0 ≤ C) (hk : 0 ≤ K) (hr : 0 ≤ R)
    (hd : 0 < d) (hH : 1 ≤ H) (hP : 0 < P)
    (ha : 0 ≤ A) (ha' : A ≤ H) (hp : P ≤ H^(49/100:ℝ)) (hg : G ≤ H^(1/100000:ℝ))
    (hl : H^(-(10:ℝ)) ≤ D) (hu : D ≤ H^(1/20000:ℝ))
    (hj : 0 < J) (hz : 0 ≤ Z) (hf : 0 ≤ F) :
    C * (1 + |Real.log D|) * (1+D)^4 * (max 1 ((4*Real.pi/D)^2))^(1/4:ℝ) *
      (R * (Real.sqrt (K * (1 + A^(1/2+1/10000+1/10000:ℝ) * Real.sqrt G/P)) *
        Real.sqrt ((2+4/(P*(d * Real.exp (-8) / (4*Real.pi*J)))) * (18*Z)))) * 2 * F ≤
      envelope C K R d H * F * max 1 D⁻¹ * H^(1/4:ℝ) / Real.sqrt P *
        Real.sqrt (1 + J/P) * Real.sqrt Z := by
  have h : 0 < H := by linarith
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hl
  have hy := Real.log_nonneg hH
  have hq := ordinaryFactor_pos hd
  calc
    _ ≤ C * (1+10*Real.log H) * (16*H^(20/100000:ℝ)) * ((1+4*Real.pi) * max 1 D⁻¹) *
        (R * (Real.sqrt (K * 2) * (H^(1/4:ℝ) * H^(11/100000:ℝ)) / Real.sqrt P *
          (Real.sqrt (ordinaryFactor d) * Real.sqrt (1+J/P) * Real.sqrt Z))) * 2 * F := by
      have h₁ := log_scale hH hl hu
      have h₂ := fourth_scale hH hD hu
      have h₃ := bessel_scale hD
      have h₄ := diag_scale hH hP ha ha' hp hg hk
      have h₅ := right_scale hP hd hj hz
      gcongr ?_ * 2 * F
      exact mul_le_mul
        (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hc) h₂
          (by positivity) (by positivity)) h₃ (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul h₄ h₅ (by positivity) (by positivity)) hr)
        (by positivity) (by positivity)
    _ = _ := by
      unfold envelope
      rw [show (31/100000:ℝ) = 20/100000 + 11/100000 by norm_num,Real.rpow_add h]
      ring

theorem envelope_integral (C K R d : ℝ) (hc : 0 ≤ C) (hr : 0 ≤ R)
    (f : ℂ → ℝ) (hf : ∀ ξ, 0 ≤ f ξ) :
    ∀ᶠ H : ℕ in atTop,
      (∫ ξ, envelope C K R d H * f ξ) ≤ (H:ℝ)^(1/2000:ℝ) := by
  let U := C * 16 * (1+4*Real.pi) * R * Real.sqrt (K*2) * Real.sqrt (ordinaryFactor d) * 2
  let V := ∫ ξ, f ξ
  have hu : 0 ≤ U := by unfold U; positivity
  have hv : 0 ≤ V := integral_nonneg hf
  have hx := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hlog := (isLittleO_log_rpow_atTop (show (0:ℝ) < 10/100000 by norm_num)).bound
    (show (0:ℝ) < 1 by norm_num)
  have hp := (tendsto_rpow_atTop (show (0:ℝ) < 9/100000 by norm_num)).comp hx
  filter_upwards [hx.eventually_ge_atTop 1, hx.eventually hlog,
    hp.eventually_ge_atTop (11*U*V)] with H hH h₁ h₂
  have h : 0 < (H:ℝ) := by linarith
  change 11*U*V ≤ (H:ℝ)^(9/100000:ℝ) at h₂
  have h₃ := Real.one_le_rpow hH (show (0:ℝ) ≤ 10/100000 by norm_num)
  have h₄ : Real.log H ≤ (H:ℝ)^(10/100000:ℝ) := by
    simpa only [Real.norm_of_nonneg (Real.log_nonneg hH),
      Real.norm_of_nonneg (by positivity : 0 ≤ (H:ℝ)^(10/100000:ℝ)),one_mul] using h₁
  rw [integral_const_mul]
  change U * (1+10*Real.log H) * (H:ℝ)^(31/100000:ℝ) * V ≤ _
  calc
    _ ≤ U * (11*(H:ℝ)^(10/100000:ℝ)) * (H:ℝ)^(31/100000:ℝ) * V := by
      have he : 1+10*Real.log H ≤ 11*(H:ℝ)^(10/100000:ℝ) := by linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he hu) (by positivity)) hv
    _ = 11*U*V * (H:ℝ)^(10/100000:ℝ) * (H:ℝ)^(31/100000:ℝ) := by ring
    _ ≤ (H:ℝ)^(9/100000:ℝ) * (H:ℝ)^(10/100000:ℝ) * (H:ℝ)^(31/100000:ℝ) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂
        (by positivity)) (by positivity)
    _ = _ := by rw [← Real.rpow_add h,← Real.rpow_add h]; norm_num

end WeakChenS1.Spectral
end

end

section

/-!
A single first frequency against an arbitrary packet at the second cusp.
The logarithmic and scale factors are contained in a common integrable
majorant that does not depend on the coefficients of the packet.
-/

noncomputable section
namespace WeakChenS1.Geo
open MeasureTheory Filter Finset
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.R15Spec
open WeakChenS1.Spectral

theorem single_input : SingleInput := by
  obtain ⟨A,hA,hTrace⟩ := solo_resolution
  obtain ⟨C,hC⟩ := decay hA 1 0 0
  obtain ⟨K,hK,hRate⟩ := rating_uniform (B:=10000) (by norm_num)
  have hp := priceConstant_pos
  have hf (ξ : ℂ) : 0 ≤ r7FourierWeight ξ := by unfold r7FourierWeight; positivity
  have hi := envelope_integral C K priceConstant small hC.1 hp.le r7FourierWeight hf
  unfold SingleInput
  filter_upwards [hi,eventually_ge_atTop 1] with H hI hH
  have hH' : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  intro r s x hr hs hrs hx hxh hlevel hg ε he D Y J hD hD' _ _ S hS
  let : NeZero (r*s) := ⟨(hr.mul hs).pos.ne'⟩
  obtain ⟨P,hP,p⟩ := hTrace r s hr hs hrs ε he
  have hq := hRate (hr.mul hs).pos hx
  let E := envelope C K priceConstant small H
  have hE : 0 ≤ E := envelope_nn hC.1 hK hp.le hH' _
  refine ⟨fun ξ => E * r7FourierWeight ξ,fun ξ => mul_nonneg hE (hf ξ),
    r7_fourier_integrable.const_mul E, hI,?_⟩
  intro ξ b
  have hj : 0 < J := by linarith [hS.1]
  have hpos (n : ℕ) (hn : n ∈ S) : 0 < n :=
    (Nat.cast_pos (α:=ℝ)).mp (hj.trans (hS.2 _ hn).1)
  have ht (n : ℕ) (hn : n ∈ S) : J/2 ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*J :=
    ⟨by linarith [(hS.2 _ hn).1],(hS.2 _ hn).2⟩
  have h₀ : 0 < (H:ℝ) := by linarith
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hD
  refine (p.geom hP he (hr.mul hs) hx hpos hq hj ht hC hd Y ξ b).trans ?_
  have hL : 0 < ((r*s:ℕ):ℝ) := by exact_mod_cast (hr.mul hs).pos
  have hG : ((r*s).gcd x:ℝ) ≤ (H:ℝ)^(1/100000:ℝ) := by rwa [Nat.gcd_comm]
  have hub := envelope_bound hC.1 hK hp.le small_pos hH' hL (Nat.cast_nonneg x)
    (Nat.cast_le.mpr hxh) hlevel hG hD hD' hj (coeffSq_nonneg S b) (hf ξ)
  simpa only [singleFee,kernelFee,pow_one,ordinary,lowHeight,charge,
    Nat.cast_ofNat,Nat.cast_one,E] using hub

end WeakChenS1.Geo
end

end
