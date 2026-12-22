import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.Separate

/-!
Signed affine inversion and separation of two fixed Fourier weights.
Adapted from Goldbach-Proofs, PortWangSieveSbbSameBandPairLowerPremise,
SeparateIntegral.lean and Separate.lean, Apache-2.0.
-/

open MeasureTheory Goldbach.Dyadic2k.HighModulus BB.Separate
open scoped FourierTransform SchwartzMap

noncomputable section
namespace MR.Separate

private theorem phase_add (x y : ℝ) :
    crossCuspExp (x+y) = crossCuspExp x * crossCuspExp y := by
  unfold crossCuspExp
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem phase_norm (x : ℝ) : ‖crossCuspExp x‖ = 1 := by
  simp [crossCuspExp, Complex.norm_exp]

private theorem fourier_formula (f : ℝ → ℂ) (x : ℝ) :
    𝓕 f x = ∫ t : ℝ, f t * crossCuspExp (-x*t) := by
  simpa [show crossCuspExp 0 = 1 by simp [crossCuspExp]] using
    abl_moving_fourier_shift f (q := 1) zero_lt_one x 0

def weight (G : 𝓢(ℝ,ℂ)) (q τ v : ℝ) : ℂ :=
  ((|q|⁻¹ : ℝ) : ℂ) * 𝓕 (G : ℝ → ℂ) (v/q) * crossCuspExp (v*τ/q)

theorem weight_decay (G : 𝓢(ℝ,ℂ)) (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ q : ℝ, |q| ∈ Set.Icc (1/4:ℝ) 16 → ∀ τ v : ℝ,
      ‖weight G q τ v‖ ≤ C / (1 + |v|)^k := by
  obtain ⟨C,hC,h⟩ := BB.Separate.weight_bound G k
  refine ⟨C,hC,?_⟩
  intro q hq τ v
  rw [weight,norm_mul,phase_norm,mul_one]
  rcases le_total 0 q with hp | hp
  · simpa only [abs_of_nonneg hp] using h _ hq v
  · simpa only [abs_of_nonpos hp, neg_div_neg_eq, abs_neg] using h _ hq (-v)

private theorem invert (G : 𝓢(ℝ,ℂ)) {q : ℝ} (hq : q ≠ 0) (τ x : ℝ) :
    (∫ v : ℝ, weight G q τ v * crossCuspExp (v*x)) = G (q*x+τ) := by
  let f (y : ℝ) := 𝓕 (G : ℝ → ℂ) y * crossCuspExp ((q*x+τ)*y)
  have hf : (∫ y : ℝ, f y) = G (q*x+τ) := by
    have hi : Integrable (𝓕 (G : ℝ → ℂ)) := by
      rw [← SchwartzMap.fourier_coe]
      exact (𝓕 G).integrable
    have hi' := congrFun (G.continuous.fourierInv_fourier_eq G.integrable hi) (q*x+τ)
    rw [Real.fourierInv_eq_fourier_neg, fourier_formula, neg_neg] at hi'
    exact hi'
  calc
    _ = ∫ v : ℝ, ((|q|⁻¹ : ℝ) : ℂ) * f (v/q) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      dsimp only [weight, f]
      rw [mul_assoc _ (crossCuspExp _) _, ← phase_add,
        show v*τ/q+v*x=(q*x+τ)*(v/q) by field_simp; ring, mul_assoc]
    _ = G (q*x+τ) := by
      rw [integral_const_mul, Measure.integral_comp_div, hf,
        Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (abs_ne_zero.mpr hq),
        Complex.ofReal_one, one_mul]

private theorem weight_integrable (G : 𝓢(ℝ,ℂ)) {q : ℝ} (hq : q ≠ 0) (τ : ℝ) :
    Integrable (weight G q τ) := by
  have h : Integrable (𝓕 (G : ℝ → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 G).integrable
  apply ((h.comp_div hq).const_mul ((|q|⁻¹ : ℝ) : ℂ)).mono
  · apply Continuous.aestronglyMeasurable
    unfold weight
    simp only [← SchwartzMap.fourier_coe, crossCuspExp]
    fun_prop
  · filter_upwards with v
    simp only [weight, norm_mul, phase_norm, mul_one, le_refl]

private def kernel (G P : 𝓢(ℝ,ℂ)) (q r τ u T c d ξ : ℝ) (z : ℝ × ℝ) (t : ℝ) : ℂ :=
  (weight G q τ z.1 * weight P r u z.2) *
    (test ((T*z.1+c*z.2)*d) t * crossCuspExp (-ξ*t))

private theorem kernel_integrable (G P : 𝓢(ℝ,ℂ)) {q r : ℝ} (hq : q ≠ 0) (hr : r ≠ 0)
    (τ u T c d ξ : ℝ) :
    Integrable (Function.uncurry (kernel G P q r τ u T c d ξ)) (volume.prod volume) := by
  have hm : Integrable (fun z : ℝ × ℝ => weight G q τ z.1 * weight P r u z.2) :=
    (weight_integrable G hq τ).mul_prod (weight_integrable P hr u)
  apply (hm.mul_prod ψ.integrable).mono
  · apply Continuous.aestronglyMeasurable
    change Continuous (fun x : (ℝ × ℝ) × ℝ => kernel G P q r τ u T c d ξ x.1 x.2)
    simp only [kernel, test_apply, weight, ← SchwartzMap.fourier_coe, crossCuspExp]
    fun_prop
  · filter_upwards with p
    simp only [Function.uncurry, kernel, test_apply, norm_mul, phase_norm, mul_one, le_refl]

private theorem kernel_int (G P : 𝓢(ℝ,ℂ)) (q r τ u T c d ξ : ℝ) (z : ℝ × ℝ) :
    (∫ t : ℝ, kernel G P q r τ u T c d ξ z t) =
    (weight G q τ z.1 * weight P r u z.2) *
      𝓕 (test ((T*z.1+c*z.2)*d) : ℝ → ℂ) ξ := by
  rw [fourier_formula, ← integral_const_mul]
  rfl

theorem pair_integrable (G P : 𝓢(ℝ,ℂ)) {q r : ℝ} (hq : q ≠ 0) (hr : r ≠ 0)
    (τ u T c d ξ : ℝ) :
    Integrable (fun z : ℝ × ℝ => (weight G q τ z.1 * weight P r u z.2) *
      𝓕 (test ((T*z.1+c*z.2)*d) : ℝ → ℂ) ξ) := by
  have h := (kernel_integrable G P hq hr τ u T c d ξ).integral_prod_left
  simp only [Function.uncurry, kernel_int] at h
  exact h

theorem pair_integral (G P : 𝓢(ℝ,ℂ)) {q r : ℝ} (hq : q ≠ 0) (hr : r ≠ 0)
    (τ u T c d ξ : ℝ) :
    (∫ z : ℝ × ℝ, (weight G q τ z.1 * weight P r u z.2) *
      𝓕 (test ((T*z.1+c*z.2)*d) : ℝ → ℂ) ξ) =
    ∫ t : ℝ, G (q*(T*d*t)+τ) * P (r*(c*d*t)+u) * ψ t * crossCuspExp (-ξ*t) := by
  simp_rw [← kernel_int]
  rw [integral_integral_swap (kernel_integrable G P hq hr τ u T c d ξ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← invert G hq τ (T*d*t), ← invert P hr u (c*d*t),
    ← integral_prod_mul, ← integral_mul_const, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only [kernel, test_apply]
  rw [show (T*z.1+c*z.2)*d*t = z.1*(T*d*t) + z.2*(c*d*t) by ring, phase_add]
  ring

theorem signed_shift (f : ℝ → ℂ) {q : ℝ} (hq : q ≠ 0) (ω τ : ℝ) :
    ((|q|⁻¹ : ℝ) : ℂ) * 𝓕 f (ω/q) * crossCuspExp (ω*τ/q) =
      ∫ t : ℝ, f (q*t+τ) * crossCuspExp (-ω*t) := by
  let g (x : ℝ) := f x * crossCuspExp (-(ω/q)*x)
  have hi : ((|q|⁻¹ : ℝ) : ℂ) * (∫ x : ℝ, g x) = ∫ t : ℝ, g (q*t+τ) := by
    rw [Measure.integral_comp_mul_left (fun x => g (x+τ)) q, integral_add_right_eq_self,
      Complex.real_smul, abs_inv]
  rw [fourier_formula]
  change ((|q|⁻¹ : ℝ) : ℂ) * (∫ x : ℝ, g x) * _ = _
  rw [hi, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only [g]
  rw [mul_assoc, ← phase_add, show -(ω/q)*(q*t+τ)+ω*τ/q = -ω*t by field_simp; ring]

end MR.Separate
end
