import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part012

/- SeparateDefs -/
section

/-! Fixed negative window and its modulations for Poisson separation.
The use of two smooth transitions follows the public ScaledPoisson cutoffs
in Dyadic2kLitHighModulusGhClosure.Part012, Apache-2.0, revision
64cc7901a8629e7d3865e45143b165b6924d9e6c. -/

open Goldbach.Dyadic2k.HighModulus
open scoped ContDiff SchwartzMap
noncomputable section
namespace BB.Separate

private def cutoff (t : ℝ) : ℝ :=
  Real.smoothTransition (t + 10^9) * Real.smoothTransition (-10^6 * t - 1)

private theorem cutoff_support :
    Function.support cutoff ⊆ Set.Icc (-10^9 : ℝ) (-1/10^6) := by
  intro t ht
  constructor
  · by_contra! h
    exact ht (by rw [cutoff, Real.smoothTransition.zero_of_nonpos (by linarith : t + 10^9 ≤ 0),
      zero_mul])
  · by_contra! h
    exact ht (by rw [cutoff,
      Real.smoothTransition.zero_of_nonpos (by linarith : -10^6 * t - 1 ≤ 0), mul_zero])

private theorem cutoff_smooth : ContDiff ℝ ∞ cutoff :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

def ψ : 𝓢(ℝ,ℂ) :=
  (show HasCompactSupport (fun t => (cutoff t : ℂ)) from
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (fun _ ht => cutoff_support (fun h => ht (by simp [h])))).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp cutoff_smooth)

theorem ψ_eq_one {t : ℝ} (ht : t ∈ Set.Icc (-10^8 : ℝ) (-1/64000)) : ψ t = 1 := by
  change (cutoff t : ℂ) = _
  rw [cutoff, Real.smoothTransition.one_of_one_le (by linarith [ht.1]),
    Real.smoothTransition.one_of_one_le (by linarith [ht.2]), one_mul, Complex.ofReal_one]

theorem ψ_support : Function.support (ψ : ℝ → ℂ) ⊆ Set.Icc (-10^9 : ℝ) (-1/10^6) := by
  intro t ht
  apply cutoff_support
  intro h
  exact ht (by change (cutoff t : ℂ) = 0; simp [h])

private theorem mod_support (w : ℝ) :
    Function.support (fun t => ψ t * crossCuspExp (w*t)) ⊆ Set.Icc (-10^9 : ℝ) (-1/10^6) := by
  intro t ht
  apply ψ_support
  intro h
  exact ht (by simp [h])

def test (w : ℝ) : 𝓢(ℝ,ℂ) :=
  (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (mod_support w)).toSchwartzMap ((ψ.smooth ⊤).mul (by
      unfold crossCuspExp
      apply ContDiff.cexp
      exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id))))

theorem test_apply (w t : ℝ) : test w t = ψ t * crossCuspExp (w*t) := rfl

theorem test_support (w : ℝ) :
    Function.support (test w : ℝ → ℂ) ⊆ Set.Icc (-10^9 : ℝ) (-1/10^6) :=
  mod_support w

end BB.Separate
end

end

/- SeparateIntegral -/
section

/-! Separation of a rescaled affine window into modulated test functions. -/

open MeasureTheory Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap

noncomputable section
namespace BB.Separate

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

private def weight (G : 𝓢(ℝ,ℂ)) (l τ v : ℝ) : ℂ :=
  ((l⁻¹ : ℝ) : ℂ) * 𝓕 (G : ℝ → ℂ) (v/l) * crossCuspExp (v*τ/l)

private theorem invert (G : 𝓢(ℝ,ℂ)) {l : ℝ} (hl : 0 < l) (τ d t : ℝ) :
    (∫ v : ℝ, weight G l τ v * crossCuspExp (v*d*t)) = G (l*d*t+τ) := by
  let f (x : ℝ) := 𝓕 (G : ℝ → ℂ) x * crossCuspExp ((l*d*t+τ)*x)
  have hf : (∫ x : ℝ, f x) = G (l*d*t+τ) := by
    have hi : Integrable (𝓕 (G : ℝ → ℂ)) := by
      rw [← SchwartzMap.fourier_coe]
      exact (𝓕 G).integrable
    have hi' := congrFun (G.continuous.fourierInv_fourier_eq G.integrable hi) (l*d*t+τ)
    rw [Real.fourierInv_eq_fourier_neg, fourier_formula, neg_neg] at hi'
    exact hi'
  calc
    _ = ∫ v : ℝ, ((l⁻¹ : ℝ) : ℂ) * f (v/l) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      dsimp only [weight, f]
      rw [mul_assoc _ (crossCuspExp _) _, ← phase_add,
        show v*τ/l+v*d*t=(l*d*t+τ)*(v/l) by field_simp; ring, mul_assoc]
    _ = G (l*d*t+τ) := by
      rw [integral_const_mul, Measure.integral_comp_div, abs_of_pos hl, hf,
        Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hl.ne',
        Complex.ofReal_one, one_mul]

private def kernel (G : 𝓢(ℝ,ℂ)) (l τ d ξ v t : ℝ) : ℂ :=
  weight G l τ v * (test (v*d) t * crossCuspExp (-ξ*t))

private theorem kernel_integrable (G : 𝓢(ℝ,ℂ)) {l : ℝ} (hl : 0 < l) (τ d ξ : ℝ) :
    Integrable (Function.uncurry (kernel G l τ d ξ)) (volume.prod volume) := by
  have h : Integrable (𝓕 (G : ℝ → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 G).integrable
  apply (((h.comp_div hl.ne').const_mul ((l⁻¹ : ℝ) : ℂ)).mul_prod ψ.integrable).mono
  · apply Continuous.aestronglyMeasurable
    change Continuous (fun x : ℝ × ℝ => kernel G l τ d ξ x.1 x.2)
    simp only [kernel, test_apply, weight, ← SchwartzMap.fourier_coe,
      crossCuspExp]
    fun_prop
  · filter_upwards with p
    simp only [Function.uncurry, kernel, test_apply, weight, norm_mul, phase_norm, mul_one,
      le_refl]

private theorem kernel_int (G : 𝓢(ℝ,ℂ)) (l τ d ξ v : ℝ) :
    (∫ t : ℝ, kernel G l τ d ξ v t) =
    weight G l τ v * 𝓕 (test (v*d) : ℝ → ℂ) ξ := by
  rw [fourier_formula, ← integral_const_mul]
  rfl

theorem separate_integrable (G : 𝓢(ℝ,ℂ)) {l : ℝ} (hl : 0 < l) (τ d B : ℝ) (j : ℤ) :
    Integrable (fun v : ℝ => ((l⁻¹ : ℝ) : ℂ) * 𝓕 (G : ℝ → ℂ) (v/l) *
      crossCuspExp (v*τ/l) * 𝓕 (test (v*d) : ℝ → ℂ) ((j:ℝ)/B)) := by
  have h := (kernel_integrable G hl τ d ((j:ℝ)/B)).integral_prod_left
  simp only [Function.uncurry, kernel_int] at h
  exact h

theorem window_integral (G : 𝓢(ℝ,ℂ)) {l : ℝ} (hl : 0 < l) (τ d ξ : ℝ) :
    (∫ v : ℝ, ((l⁻¹ : ℝ) : ℂ) * 𝓕 (G : ℝ → ℂ) (v/l) *
        crossCuspExp (v*τ/l) * 𝓕 (test (v*d) : ℝ → ℂ) ξ) =
      ∫ t : ℝ, G (l*d*t+τ) * ψ t * crossCuspExp (-ξ*t) := by
  change (∫ v : ℝ, weight G l τ v * 𝓕 (test (v*d) : ℝ → ℂ) ξ) = _
  simp_rw [← kernel_int]
  rw [integral_integral_swap (kernel_integrable G hl τ d ξ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← invert G hl τ d t, ← integral_mul_const, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only [kernel, test_apply]
  ring

end BB.Separate
end

end

/- Separate -/
section

/-! Uniform decay and complete Fourier separation. -/

open MeasureTheory Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap

noncomputable section
namespace BB.Separate

private theorem rapid (G : 𝓢(ℝ,ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, (1 + |t|)^k * ‖𝓕 (G : ℝ → ℂ) t‖ ≤ C := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0))
    (k := k) (n := 0) le_rfl le_rfl (𝓕 G)
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, SchwartzMap.fourier_coe] at h
  exact ⟨_, lt_of_lt_of_le zero_lt_one (le_max_left 1 _),
    fun t => (h t).trans (le_max_right 1 _)⟩

theorem weight_bound (G : 𝓢(ℝ,ℂ)) (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ l ∈ Set.Icc (1/4:ℝ) 16, ∀ v : ℝ,
      ‖((l⁻¹ : ℝ) : ℂ) * 𝓕 (G : ℝ → ℂ) (v/l)‖ ≤ C / (1 + |v|)^k := by
  obtain ⟨c, hc, h⟩ := rapid G k
  refine ⟨4 * 16^k * c, by positivity, ?_⟩
  intro l hl v
  have hpos : 0 < l := by linarith [hl.1]
  have hrec : l⁻¹ ≤ 4 := by rw [inv_le_iff_one_le_mul₀ hpos]; linarith [hl.1]
  have ha : 1 + |v| ≤ 16 * (1 + |v/l|) := by
    have hs : |v| = l * |v/l| := by
      rw [abs_div, abs_of_pos hpos, mul_div_cancel₀ _ hpos.ne']
    linarith [mul_le_mul_of_nonneg_right hl.2 (abs_nonneg (v/l))]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
    le_div_iff₀ (by positivity : 0 < (1 + |v|)^k)]
  calc
    _ ≤ 4 * ‖𝓕 (G : ℝ → ℂ) (v/l)‖ * (16 * (1 + |v/l|)) ^ k := by gcongr
    _ = 4 * 16^k * ((1 + |v/l|)^k * ‖𝓕 (G : ℝ → ℂ) (v/l)‖) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h _) (by positivity)

private theorem window_one (G : 𝓢(ℝ,ℂ))
    (hs : Function.support (G : ℝ → ℂ) ⊆ Set.Icc (1/2:ℝ) (2001/1000))
    {l τ d : ℝ} (hl : 1/4 ≤ l) (hl' : l ≤ 16)
    (hτ : 2002/1000 ≤ τ) (hτ' : τ ≤ 10^7) (hd : 1 ≤ d) (hd' : d ≤ 2)
    (t : ℝ) : G (l*d*t+τ) * ψ t = G (l*d*t+τ) := by
  by_cases h : G (l*d*t+τ) = 0
  · rw [h, zero_mul]
  obtain ⟨h₁, h₂⟩ := hs (show l*d*t+τ ∈ Function.support (G : ℝ → ℂ) from h)
  have h₃ : 1/4 ≤ l*d := by nlinarith
  have h₄ : l*d ≤ 32 := by nlinarith
  have hp : 0 < l*d := by linarith
  have ht : t ∈ Set.Icc (-10^8 : ℝ) (-1/64000) := by
    constructor
    · apply le_of_mul_le_mul_left _ hp
      linarith
    · apply le_of_mul_le_mul_left _ hp
      linarith
  rw [ψ_eq_one ht, mul_one]

theorem separate (G : 𝓢(ℝ,ℂ))
    (hs : Function.support (G : ℝ → ℂ) ⊆ Set.Icc (1/2:ℝ) (2001/1000))
    {l τ d B : ℝ} (hl : 1/4 ≤ l) (hl' : l ≤ 16)
    (hτ : 2002/1000 ≤ τ) (hτ' : τ ≤ 10^7) (hd : 1 ≤ d) (hd' : d ≤ 2)
    (hB : 0 < B) (j : ℤ) :
    (((B*l*d : ℝ)⁻¹ : ℝ) : ℂ) * 𝓕 (G : ℝ → ℂ) ((j:ℝ)/(B*l*d)) *
      crossCuspExp ((j:ℝ)*τ/(B*l*d)) =
    ((B⁻¹ : ℝ) : ℂ) * ∫ v : ℝ, ((l⁻¹ : ℝ) : ℂ) * 𝓕 (G : ℝ → ℂ) (v/l) *
      crossCuspExp (v*τ/l) * 𝓕 (test (v*d) : ℝ → ℂ) ((j:ℝ)/B) := by
  have hl₀ : 0 < l := by linarith
  have hd₀ : 0 < d := by linarith
  rw [window_integral G hl₀]
  simp_rw [window_one G hs hl hl' hτ hτ' hd hd']
  rw [← abl_moving_fourier_shift (G : ℝ → ℂ) (mul_pos hl₀ hd₀)]
  rw [show (j:ℝ)/B*τ/(l*d) = (j:ℝ)*τ/(B*l*d) by field_simp,
    show (j:ℝ)/B/(l*d) = (j:ℝ)/(B*l*d) by field_simp,
    show (B*l*d)⁻¹ = B⁻¹ * (l*d)⁻¹ by rw [mul_assoc, mul_inv], Complex.ofReal_mul]
  ring

theorem test_fourier (w x : ℝ) :
    𝓕 (test w : ℝ → ℂ) x = 𝓕 (ψ : ℝ → ℂ) (x-w) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [smul_eq_mul, test_apply, crossCuspExp]
  rw [mul_comm (ψ t), ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem test_decay : ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, 1 ≤ w → w ≤ 2 → ∀ v x : ℝ,
    ‖𝓕 (test (v*w) : ℝ → ℂ) x‖ ≤ C*(1+|v|)^2/(1+|x|)^2 := by
  obtain ⟨c,hc,h⟩ := rapid ψ 2
  refine ⟨4*c, by positivity, ?_⟩
  intro w hw hw' v x
  have h₁ : 1 + |x| ≤ 2 * (1 + |v|) * (1 + |x-v*w|) := by
    have ha := abs_add_le (x-v*w) (v*w)
    rw [sub_add_cancel, abs_mul, abs_of_pos (by linarith : 0 < w)] at ha
    nlinarith [abs_nonneg v, abs_nonneg (x-v*w)]
  rw [test_fourier, le_div_iff₀ (by positivity : 0 < (1+|x|)^2)]
  calc
    _ ≤ ‖𝓕 (ψ : ℝ → ℂ) (x-v*w)‖ * (2 * (1 + |v|) * (1 + |x-v*w|))^2 := by gcongr
    _ = 4 * ((1 + |x-v*w|)^2 * ‖𝓕 (ψ : ℝ → ℂ) (x-v*w)‖) * (1 + |v|)^2 := by ring
    _ ≤ _ := by gcongr; exact h _

end BB.Separate
end

end
