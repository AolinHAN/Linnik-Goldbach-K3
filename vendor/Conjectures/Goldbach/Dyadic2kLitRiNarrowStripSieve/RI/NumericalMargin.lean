import Mathlib

open MeasureTheory

namespace Dyadic2k.RI
noncomputable section

def a : ℝ := 63 / 500
def b : ℝ := 1 / 3
def middle : ℝ := b - 1 / 500
def design : ℝ := 5599 / 10000
def low : ℝ := 499 / 1000
def width : ℝ := design / a - 4

def profileLogRatio : ℝ := (design - a) * (design - middle) / (a * middle)
def upperStripLogRatio : ℝ := b * (low - middle) / (middle * (low - b))

def profileIntegrand (t : ℝ) : ℝ :=
  Real.log (1 + t) / (2 + t) *
    (Real.log ((3 + width) / (3 + t)) - Real.log (1 + width - t))

def normalizedRichertProfile : ℝ :=
  Real.log profileLogRatio / design - Real.log upperStripLogRatio / low +
    (∫ t in (0 : ℝ)..width, profileIntegrand t) / design

def profileDensity (t : ℝ) : ℝ := Real.log (1 + t) / (2 + t)
def profilePrimitive (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, profileDensity u

private theorem profileDensity_continuousAt {t : ℝ} (ht : 0 ≤ t) : ContinuousAt profileDensity t := by
  unfold profileDensity
  apply ContinuousAt.div
  · exact (continuous_const.add continuous_id).continuousAt.log (show (1 : ℝ) + t ≠ 0 by linarith)
  · exact (continuous_const.add continuous_id).continuousAt
  · exact (show (2 : ℝ) + t ≠ 0 by linarith)

private theorem profileDensity_integrable {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable profileDensity volume 0 t :=
  ContinuousOn.intervalIntegrable_of_Icc ht (fun _ hh => (profileDensity_continuousAt hh.1).continuousWithinAt)

theorem profilePrimitive_hasDerivAt {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt profilePrimitive (profileDensity t) t := by
  have hmeas : Measurable profileDensity := by unfold profileDensity; fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (profileDensity_integrable ht)
    hmeas.stronglyMeasurable.stronglyMeasurableAtFilter (profileDensity_continuousAt ht)

theorem profilePrimitive_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ profilePrimitive t := by
  apply intervalIntegral.integral_nonneg ht
  intro u hu
  unfold profileDensity
  exact div_nonneg (Real.log_nonneg (by linarith [hu.1])) (by linarith [hu.1])

private theorem width_pos : 0 < width := by norm_num [width, design, a]
private theorem width_lt_half : width < 1 / 2 := by norm_num [width, design, a]

private def profilePotential (t : ℝ) : ℝ :=
  Real.log (3 + width) - Real.log (3 + t) - Real.log (1 + width - t)

theorem profileIntegral_eq_primitive :
    (∫ t in (0 : ℝ)..width, profileIntegrand t) =
      ∫ t in (0 : ℝ)..width, profilePrimitive t * (1 / (3 + t) - 1 / (1 + width - t)) := by
  have hu : ∀ t ∈ Set.uIcc 0 width,
      HasDerivAt profilePrimitive (profileDensity t) t := by
    intro t ht
    rw [Set.uIcc_of_le width_pos.le] at ht
    exact profilePrimitive_hasDerivAt ht.1
  have hv : ∀ t ∈ Set.uIcc 0 width,
      HasDerivAt profilePotential (1 / (1 + width - t) - 1 / (3 + t)) t := by
    intro t ht
    rw [Set.uIcc_of_le width_pos.le] at ht
    have h₁ : HasDerivAt (fun u : ℝ => Real.log (3 + u)) (1 / (3 + t)) t := by
      simpa using (((hasDerivAt_const t (3 : ℝ)).add (hasDerivAt_id t)).log
        (show (3 : ℝ) + t ≠ 0 by linarith only [ht.1]))
    have h₂ : HasDerivAt (fun u : ℝ => Real.log (1 + width - u))
        (-1 / (1 + width - t)) t := by
      simpa using (((hasDerivAt_const t (1 + width)).sub (hasDerivAt_id t)).log
        (show (1 : ℝ) + width - t ≠ 0 by linarith only [ht.2]))
    unfold profilePotential
    convert ((hasDerivAt_const t (Real.log (3 + width))).sub h₁).sub h₂ using 1
    ring
  have hvI : IntervalIntegrable (fun t : ℝ => 1 / (1 + width - t) - 1 / (3 + t))
      volume 0 width := by
    apply ContinuousOn.intervalIntegrable_of_Icc width_pos.le
    exact (continuousOn_const.div (continuous_const.sub continuous_id).continuousOn
      (fun t ht => (show 0 < 1 + width - t by linarith only [ht.2]).ne')).sub
      (continuousOn_const.div (continuous_const.add continuous_id).continuousOn
      (fun t ht => (show (0 : ℝ) < 3 + t by linarith only [ht.1]).ne'))
  have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hu hv (profileDensity_integrable width_pos.le) hvI
  have hpot : profilePotential width = 0 := by
    unfold profilePotential
    rw [show 1 + width - width = (1 : ℝ) by ring, Real.log_one]
    ring
  have hprim : profilePrimitive 0 = 0 := by simp [profilePrimitive]
  rw [hpot, hprim, mul_zero, zero_mul, sub_zero, zero_sub] at hp
  calc
    _ = ∫ t in (0 : ℝ)..width, profileDensity t * profilePotential t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le width_pos.le] at ht
      unfold profileIntegrand profileDensity profilePotential
      rw [Real.log_div (by linarith only [width_pos]) (by linarith only [ht.1])]
    _ = -(∫ t in (0 : ℝ)..width,
          profilePrimitive t * (1 / (1 + width - t) - 1 / (3 + t))) := by linarith
    _ = _ := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro t _
      ring

private theorem profileLog_lower : (8651 / 10000 : ℝ) ≤ Real.log profileLogRatio := by
  let x : ℝ := 2751 / 6751
  have hx₀ : 0 ≤ x := by norm_num [x]
  have hx₁ : x < 1 := by norm_num [x]
  have hx := Real.sum_range_le_log_div hx₀ hx₁ 4
  have hx' : (8651 / 10000 : ℝ) ≤ Real.log ((1 + x) / (1 - x)) := by
    norm_num [x, Finset.sum_range_succ] at hx ⊢
    linarith
  apply hx'.trans
  exact Real.log_le_log (by norm_num [x]) (by
    norm_num [x, profileLogRatio, design, a, middle, b])

private theorem profileIntegrand_lower {t : ℝ} (ht : t ∈ Set.Icc 0 width) :
    -(1 - 1 / (3 + width)) * (t / 2 - t ^ 2 / 5) * (width - t)
      ≤ profileIntegrand t := by
  have ht₀ : 0 ≤ t := ht.1
  have htw : t ≤ width := ht.2
  have ht₂ : (0 : ℝ) < 2 + t := by linarith
  have ht₃ : (0 : ℝ) < 3 + t := by linarith
  have hw₃ : (0 : ℝ) < 3 + width := by linarith [width_pos]
  have hp : (0 : ℝ) < 1 + width - t := by linarith
  have hlogUpper : Real.log (1 + width - t) ≤ width - t := by
    have h := Real.log_le_sub_one_of_pos hp
    linarith
  have hlogLower :
      (width - t) / (3 + width) ≤ Real.log ((3 + width) / (3 + t)) := by
    have h := Real.log_le_sub_one_of_pos (div_pos ht₃ hw₃)
    rw [Real.log_div ht₃.ne' hw₃.ne'] at h
    rw [Real.log_div hw₃.ne' ht₃.ne']
    have heq : (width - t) / (3 + width) = 1 - (3 + t) / (3 + width) := by
      field_simp
      ring
    linarith
  let loss : ℝ := (1 - 1 / (3 + width)) * (width - t)
  have hloss : 0 ≤ loss := by
    dsimp [loss]
    exact mul_nonneg (sub_nonneg.mpr ((div_le_one hw₃).mpr (by linarith [width_pos])))
      (sub_nonneg.mpr htw)
  have hdifference :
      -loss ≤ Real.log ((3 + width) / (3 + t)) - Real.log (1 + width - t) := by
    dsimp [loss]
    rw [sub_mul, one_mul, one_div_mul_eq_div]
    linarith
  have hfactor0 : 0 ≤ Real.log (1 + t) / (2 + t) :=
    div_nonneg (Real.log_nonneg (by linarith)) ht₂.le
  have hfactor :
      Real.log (1 + t) / (2 + t) ≤ t / 2 - t ^ 2 / 5 := by
    calc
      _ ≤ t / (2 + t) := by
        apply div_le_div_of_nonneg_right _ ht₂.le
        have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + t)
        linarith
      _ ≤ _ := by
        apply (div_le_iff₀ ht₂).mpr
        have hhalf : 0 ≤ (1 / 10 : ℝ) - t / 5 := by linarith [width_lt_half]
        nlinarith only [mul_nonneg (sq_nonneg t) hhalf]
  calc
    _ = -(t / 2 - t ^ 2 / 5) * loss := by dsimp [loss]; ring
    _ ≤ -(Real.log (1 + t) / (2 + t)) * loss := by gcongr
    _ = (Real.log (1 + t) / (2 + t)) * (-loss) := by ring
    _ ≤ profileIntegrand t := mul_le_mul_of_nonneg_left hdifference hfactor0

private theorem profileIntegrand_integrable : IntervalIntegrable profileIntegrand volume 0 width := by
  apply ContinuousOn.intervalIntegrable_of_Icc width_pos.le
  have h1 : ContinuousOn (fun t : ℝ => Real.log (1 + t)) (Set.Icc 0 width) :=
    (continuous_const.add continuous_id).continuousOn.log fun t ht => by
      exact (show (0 : ℝ) < 1 + t by linarith only [ht.1]).ne'
  have h2 : ContinuousOn (fun t : ℝ => 2 + t) (Set.Icc 0 width) :=
    (continuous_const.add continuous_id).continuousOn
  have h3 : ContinuousOn (fun t : ℝ => (3 + width) / (3 + t)) (Set.Icc 0 width) :=
    continuousOn_const.div (continuous_const.add continuous_id).continuousOn fun t ht => by
      exact (show (0 : ℝ) < 3 + t by linarith only [ht.1]).ne'
  have h4 : ContinuousOn (fun t : ℝ => Real.log ((3 + width) / (3 + t))) (Set.Icc 0 width) :=
    h3.log fun t ht => by
      exact (div_pos (by linarith only [width_pos]) (by linarith only [ht.1]) :
        0 < (3 + width) / (3 + t)).ne'
  have h5 : ContinuousOn (fun t : ℝ => Real.log (1 + width - t)) (Set.Icc 0 width) :=
    (continuous_const.sub continuous_id).continuousOn.log fun t ht => by
      exact (show (0 : ℝ) < 1 + width - t by linarith only [ht.2]).ne'
  exact (h1.div h2 (fun t ht => by dsimp; have := ht.1; positivity)).mul (h4.sub h5)

private theorem profileIntegral_lower :
    -(1 - 1 / (3 + width)) * (width ^ 3 / 12 - width ^ 4 / 60) ≤
      ∫ t in (0 : ℝ)..width, profileIntegrand t := by
  let C := 1 - 1 / (3 + width)
  have hpoly : (fun t : ℝ => -C * (t / 2 - t ^ 2 / 5) * (width - t)) =
      fun t : ℝ => (-C / 5) * t ^ 3 + (C / 2 + C * width / 5) * t ^ 2 +
        (-C * width / 2) * t ^ (1 : ℕ) := by
    funext t
    ring
  have hM : (∫ t in (0 : ℝ)..width, -C * (t / 2 - t ^ 2 / 5) * (width - t)) ≤
      ∫ t in (0 : ℝ)..width, profileIntegrand t := by
    have hpolyI : IntervalIntegrable
        (fun t : ℝ => -C * (t / 2 - t ^ 2 / 5) * (width - t)) volume 0 width :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    exact intervalIntegral.integral_mono_on width_pos.le hpolyI profileIntegrand_integrable
      (fun _ ht => profileIntegrand_lower ht)
  have heval :
      (∫ t in (0 : ℝ)..width, -C * (t / 2 - t ^ 2 / 5) * (width - t)) =
      -C * (width ^ 3 / 12 - width ^ 4 / 60) := by
    rw [hpoly]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    simp only [intervalIntegral.integral_const_mul, integral_pow]
    ring
  rwa [heval] at hM

theorem profile_gt_three_halves : (3 / 2 : ℝ) < normalizedRichertProfile := by
  have hf := profileIntegral_lower
  have hl := profileLog_lower
  have hu := Real.log_le_sub_one_of_pos (show 0 < upperStripLogRatio by
    norm_num [upperStripLogRatio, b, middle, low])
  unfold normalizedRichertProfile
  simp only [profileLogRatio, upperStripLogRatio, middle, design, low, width, a, b] at hf hl hu ⊢
  norm_num at hf hl hu ⊢
  linarith

theorem profile_margin (twinConstant : ℝ) (hC : (33 / 50 : ℝ) ≤ twinConstant) :
    (198 / 100 : ℝ) < 2 * twinConstant * normalizedRichertProfile := by
  have hp := profile_gt_three_halves
  calc
    _ = 2 * (33 / 50 : ℝ) * (3 / 2) := by norm_num
    _ < 2 * (33 / 50 : ℝ) * normalizedRichertProfile := by gcongr
    _ ≤ _ := by gcongr

end
end Dyadic2k.RI
