import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part002


/- Source module R5SpecWindow

-/
section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
noncomputable section

theorem maassBesselKDerivative_hasDerivAt (r : ℝ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (maassBesselKDerivative r j) (maassBesselKDerivative r (j + 1) x) x := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F (m : ℕ) (y t : ℝ) := (-Real.cosh t) ^ m * Real.exp (-y * Real.cosh t) * Real.cos (r * t)
  have hm (m : ℕ) (y : ℝ) : Measurable (F m y) := by dsimp only [F]; fun_prop
  have hnorm (m : ℕ) (y t : ℝ) :
      ‖F m y t‖ ≤ Real.cosh t ^ m * Real.exp (-y * Real.cosh t) := by
    simp only [F, norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg (Real.cosh_pos t).le,
      Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs (Real.cos _)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hd (y t : ℝ) : HasDerivAt (fun y => F j y t) (F (j + 1) y t) y := by
    have h := (((hasDerivAt_id y).mul_const (-Real.cosh t)).exp.const_mul ((-Real.cosh t) ^ j)).mul_const
      (Real.cos (r * t))
    convert h using 1 <;> simp [F, neg_mul, mul_neg, pow_succ, mul_assoc, mul_left_comm, mul_comm]
  have hleft : Integrable (F j x) μ :=
    (integrable_cosh_pow_exp_neg_mul_cosh j hx).integrableOn.mono'
      (hm j x).aestronglyMeasurable (Eventually.of_forall (fun t => hnorm j x t))
  let s := Ioi (x / 2)
  have hs : s ∈ 𝓝 x := Ioi_mem_nhds (by linarith)
  have hbound (t y : ℝ) (hy : y ∈ s) :
      ‖F (j + 1) y t‖ ≤ Real.cosh t ^ (j + 1) * Real.exp (-(x / 2) * Real.cosh t) := by
    refine (hnorm (j + 1) y t).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    have hy' : x / 2 < y := hy
    exact mul_le_mul_of_nonneg_right (neg_le_neg hy'.le) (Real.cosh_pos t).le
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) hs
    (Eventually.of_forall (fun y => (hm j y).aestronglyMeasurable)) hleft
    (hm (j + 1) x).aestronglyMeasurable (Eventually.of_forall hbound)
    (integrable_cosh_pow_exp_neg_mul_cosh (j + 1) (show 0 < x / 2 by positivity)).integrableOn
    (Eventually.of_forall (fun t y _ => hd y t))).2

theorem eisensteinBesselK_continuousAt_argument (t : ℝ) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (eisensteinBesselK ((t : ℂ) * I)) x := by
  have he : eisensteinBesselK ((t : ℂ) * I) =ᶠ[𝓝 x] fun y => (maassBesselKDerivative t 0 y : ℂ) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact eisensteinBesselK_imaginary t hy
  exact (Complex.continuous_ofReal.continuousAt.comp
    (maassBesselKDerivative_hasDerivAt t 0 hx).continuousAt).congr he.symm

def logHat (s : ℝ) : ℝ := max 0 (1 - s ^ 2 / 64)

theorem continuous_logHat : Continuous logHat :=
  continuous_const.max (continuous_const.sub ((continuous_id.pow 2).div_const 64))

private theorem logHat_nonneg (s : ℝ) : 0 ≤ logHat s := le_max_left _ _

private theorem logHat_le_one (s : ℝ) : logHat s ≤ 1 := by
  exact max_le (by norm_num) (by nlinarith [sq_nonneg s] : 1 - s ^ 2 / 64 ≤ (1 : ℝ))

private theorem logHat_eq (s : ℝ) (hs : s ∈ Icc (-8 : ℝ) 8) :
    logHat s = 1 - s ^ 2 / 64 := by
  unfold logHat
  have h : s ^ 2 ≤ (8 : ℝ) ^ 2 := by
    rw [← sq_abs s]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hs) _
  exact max_eq_right (by linarith)

private theorem logHat_zero_outside (s : ℝ) (hs : s ∉ Icc (-8 : ℝ) 8) : logHat s = 0 := by
  have hx : 8 ≤ |s| := (lt_of_not_ge (fun h => hs (abs_le.mp h))).le
  have h : (8 : ℝ) ^ 2 ≤ s ^ 2 := by
    rw [← sq_abs s]
    exact pow_le_pow_left₀ (by norm_num) hx _
  exact max_eq_left (by linarith)

private theorem integral_logHat : (∫ s in (-8 : ℝ)..8, logHat s) = 32 / 3 := by
  let Q (s : ℝ) := s - s ^ 3 / 192
  have hD (s : ℝ) : HasDerivAt Q (1 - s ^ 2 / 64) s := by
    convert (hasDerivAt_id s).sub (((hasDerivAt_id s).pow 3).div_const 192) using 1
    · rfl
    · norm_num
      ring
  have hCont : Continuous (fun s : ℝ => 1 - s ^ 2 / 64) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hD s) (hCont.intervalIntegrable (-8) 8)
  calc
    _ = ∫ s in (-8 : ℝ)..8, (1 - s ^ 2 / 64) :=
      intervalIntegral.integral_congr (fun s hs => logHat_eq s
        (by rwa [← uIcc_of_le (by norm_num : (-8 : ℝ) ≤ 8)]))
    _ = _ := by rw [h]; norm_num [Q]

def spectralPhase (t s : ℝ) : ℂ := Complex.exp ((t : ℂ) * I * (s : ℂ))

theorem norm_spectralPhase (t s : ℝ) : ‖spectralPhase t s‖ = 1 := by
  simp [spectralPhase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem spectralPhase_sub_one_le (t s : ℝ) : ‖spectralPhase t s - 1‖ ≤ |t| * |s| := by
  refine (norm_cexp_sub_one_of_re_nonpos (z := (t : ℂ) * I * (s : ℂ)) (by
    simp [Complex.mul_re, Complex.mul_im])).trans_eq ?_
  simp [Complex.norm_real, Real.norm_eq_abs]

theorem continuous_spectralPhase (t : ℝ) : Continuous (spectralPhase t) := by
  unfold spectralPhase
  fun_prop

def logHatFourier (ξ : ℝ) : ℂ :=
  ∫ s in (-8 : ℝ)..8, (logHat s : ℂ) * spectralPhase ξ s

private theorem norm_logHatFourier_near {ξ : ℝ} (hξ : |ξ| ≤ 1 / 64) :
    (28 / 3 : ℝ) ≤ ‖logHatFourier ξ‖ := by
  let F (s : ℝ) := (logHat s : ℂ) * (spectralPhase ξ s - 1)
  have hFC : Continuous F :=
    (Complex.continuous_ofReal.comp continuous_logHat).mul ((continuous_spectralPhase ξ).sub continuous_const)
  have hPoint (s : ℝ) (hs : s ∈ Icc (-8 : ℝ) 8) : ‖F s‖ ≤ logHat s / 8 := by
    have hp := spectralPhase_sub_one_le ξ s
    have hs' := abs_le.mpr hs
    have h := mul_le_mul hξ hs' (abs_nonneg s) (by norm_num)
    dsimp only [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (logHat_nonneg s)]
    exact (mul_le_mul_of_nonneg_left (hp.trans h) (logHat_nonneg s)).trans_eq (by ring)
  have hI : ‖∫ s in (-8 : ℝ)..8, F s‖ ≤ (4 / 3 : ℝ) := by
    calc
      _ ≤ ∫ s in (-8 : ℝ)..8, ‖F s‖ := intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ ≤ ∫ s in (-8 : ℝ)..8, logHat s / 8 := intervalIntegral.integral_mono_on (by norm_num)
        (hFC.norm.intervalIntegrable _ _) ((continuous_logHat.div_const 8).intervalIntegrable _ _) hPoint
      _ = _ := by rw [intervalIntegral.integral_div, integral_logHat]; norm_num
  have hFI : (∫ s in (-8 : ℝ)..8, F s) = logHatFourier ξ - (32 / 3 : ℂ) := by
    dsimp only [F, logHatFourier]
    simp only [mul_sub, mul_one]
    have h₁ : IntervalIntegrable (fun s : ℝ => (logHat s : ℂ) * spectralPhase ξ s) volume (-8) 8 :=
      ((Complex.continuous_ofReal.comp continuous_logHat).mul (continuous_spectralPhase ξ)).intervalIntegrable _ _
    have h₂ : IntervalIntegrable (fun s : ℝ => (logHat s : ℂ)) volume (-8) 8 :=
      (Complex.continuous_ofReal.comp continuous_logHat).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_ofReal, integral_logHat]
    push_cast
    rfl
  rw [hFI] at hI
  have hs := norm_sub_le (logHatFourier ξ) ((logHatFourier ξ) - (32 / 3 : ℂ))
  rw [sub_sub_cancel, show ‖(32 / 3 : ℂ)‖ = (32 / 3 : ℝ) by norm_num] at hs
  linarith

private theorem norm_logHatFourier_far {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖logHatFourier ξ‖ ≤ 4 / |ξ| := by
  let w : ℂ := (ξ : ℂ) * I
  let g (s : ℝ) : ℂ := 1 - (s : ℂ) ^ 2 / 64
  let D (s : ℝ) : ℂ := -(s : ℂ) / 32
  let F (s : ℝ) := g s * spectralPhase ξ s
  have hΦ (s : ℝ) : HasDerivAt (spectralPhase ξ) (spectralPhase ξ s * w) s := by
    have h := (((hasDerivAt_id (s : ℂ)).const_mul w).cexp).comp_ofReal
    change HasDerivAt (fun x : ℝ => Complex.exp (w * (x : ℂ))) (Complex.exp (w * (s : ℂ)) * w) s
    simpa only [one_mul, mul_one, id_eq] using h
  have hg (s : ℝ) : HasDerivAt g (D s) s := by
    have h := ((hasDerivAt_id (s : ℂ)).pow 2).div_const 64
    convert (h.const_sub 1).comp_ofReal using 1
    · rfl
    · dsimp only [D]
      norm_num
      ring
  have hD (s : ℝ) : HasDerivAt F (D s * spectralPhase ξ s + w * F s) s := by
    convert (hg s).mul (hΦ s) using 1
    dsimp only [F]
    ring
  have hC : Continuous (fun s => D s * spectralPhase ξ s) := by
    unfold D
    exact ((Complex.continuous_ofReal.neg).div_const _).mul (continuous_spectralPhase ξ)
  have hF : Continuous F := by
    unfold F g
    exact (continuous_const.sub ((Complex.continuous_ofReal.pow 2).div_const _)).mul (continuous_spectralPhase ξ)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hD s)
    ((hC.add (continuous_const.mul hF)).intervalIntegrable (-8) 8)
  have h₁ : IntervalIntegrable (fun s => D s * spectralPhase ξ s) volume (-8) 8 :=
    hC.intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun s => w * F s) volume (-8) 8 :=
    (continuous_const.mul hF).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul] at h
  have hEnds : F 8 - F (-8) = 0 := by norm_num [F, g]
  rw [hEnds] at h
  have hFInt : (∫ s in (-8 : ℝ)..8, F s) = logHatFourier ξ := by
    unfold logHatFourier
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (by norm_num : (-8 : ℝ) ≤ 8)] at hs
    simp only [F, g, logHat_eq s hs, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
  rw [hFInt] at h
  have he : w * logHatFourier ξ = -(∫ s in (-8 : ℝ)..8, D s * spectralPhase ξ s) := by
    linear_combination h
  have hnorm := congrArg norm he
  rw [norm_mul, norm_neg, show ‖w‖ = |ξ| by simp [w, Complex.norm_real, Real.norm_eq_abs]] at hnorm
  apply (le_div_iff₀ (abs_pos.mpr hξ)).mpr
  rw [mul_comm, hnorm]
  calc
    _ ≤ ∫ s in (-8 : ℝ)..8, ‖D s * spectralPhase ξ s‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ ∫ _s in (-8 : ℝ)..8, (1 / 4 : ℝ) := by
      apply intervalIntegral.integral_mono_on (by norm_num) (hC.norm.intervalIntegrable _ _) intervalIntegrable_const
      intro s hs
      have hs' : |s| ≤ 8 := abs_le.mpr hs
      dsimp only [D]
      rw [norm_mul, norm_spectralPhase, mul_one, norm_div, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_ofNat]
      linarith
    _ = _ := by norm_num

  
def ordinaryWindowProfile (T center x : ℝ) : ℂ :=
  if 0 < x then
    (logHat (Real.log (x / center)) : ℂ) * spectralPhase T (Real.log (x / center))
  else 0

theorem ordinaryWindowProfile_support (T : ℝ) {center : ℝ} (hc : 0 < center) :
    ∀ x ∉ Icc (center * Real.exp (-8)) (center * Real.exp 8), ordinaryWindowProfile T center x = 0 := by
  intro x hx
  by_cases h : 0 < x
  · rw [ordinaryWindowProfile, ite_eq_left h, logHat_zero_outside]
    · push_cast
      exact zero_mul _
    · intro hL
      apply hx
      have hEq : center * Real.exp (Real.log (x / center)) = x := by
        rw [Real.exp_log (div_pos h hc)]
        field_simp [hc.ne']
      rw [← hEq]
      exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hL.1) hc.le,
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hL.2) hc.le⟩
  · simp [ordinaryWindowProfile, h]

theorem continuous_ordinaryWindowProfile (T : ℝ) {center : ℝ} (hc : 0 < center) :
    Continuous (ordinaryWindowProfile T center) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : 0 < x
  · have hDiv : ContinuousAt (fun u : ℝ => u / center) x := (continuous_id.div_const center).continuousAt
    have hLog : ContinuousAt (fun u => Real.log (u / center)) x :=
      ContinuousAt.comp (f := fun u : ℝ => u / center) (x := x)
        (Real.continuousAt_log (div_pos h hc).ne') hDiv
    have hC : ContinuousAt
        (fun u => (logHat (Real.log (u / center)) : ℂ) * spectralPhase T (Real.log (u / center))) x :=
      (((Complex.continuous_ofReal.comp continuous_logHat).mul (continuous_spectralPhase T)).continuousAt).comp hLog
    apply hC.congr
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact (ite_eq_left (show 0 < y from hy)).symm
  · have h' : x < center * Real.exp (-8) := lt_of_le_of_lt (le_of_not_gt h) (by positivity)
    apply continuousAt_const.congr
    filter_upwards [Iio_mem_nhds h'] with y hy
    exact (ordinaryWindowProfile_support T hc y (fun hy' => (not_lt_of_ge hy'.1) hy)).symm

private theorem ordinaryWindowProfile_log_pullback (T : ℝ) {center : ℝ} (hc : 0 < center) (s : ℝ) :
    ordinaryWindowProfile T center (center * Real.exp s) = (logHat s : ℂ) * spectralPhase T s := by
  unfold ordinaryWindowProfile
  rw [ite_eq_left (by positivity), mul_comm center, mul_div_cancel_right₀ _ hc.ne', Real.log_exp]

private theorem integral_log_height_change {center : ℝ} (hc : 0 < center) (F : ℝ → ℂ) :
    (∫ x in Ioi (0 : ℝ), F x / (x : ℂ)) = ∫ s : ℝ, F (center * Real.exp s) := by
  let G (s : ℝ) := center * Real.exp s
  let f (x : ℝ) := F x / (x : ℂ)
  have hG (s : ℝ) : 0 < G s := by unfold G; positivity
  have hD (s : ℝ) : HasDerivAt G (G s) s := (Real.hasDerivAt_exp s).const_mul center
  have hMono : MonotoneOn G univ := fun _ _ _ _ huv =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr huv) hc.le
  have hImage : G '' univ = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨s, _, rfl⟩
      exact hG s
    · intro hx
      refine ⟨Real.log (x / center), mem_univ _, ?_⟩
      dsimp only [G]
      rw [Real.exp_log (div_pos (show 0 < x from hx) hc), mul_comm, div_mul_cancel₀ _ hc.ne']
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ
    (fun s _ => (hD s).hasDerivWithinAt) hMono f
  rw [hImage, setIntegral_univ] at h
  change (∫ x in Ioi (0 : ℝ), f x) = _
  rw [h]
  apply integral_congr_ae
  filter_upwards with s
  dsimp only [f]
  rw [Complex.real_smul, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hG s).ne')]

private theorem integral_eq_log_box {f : ℝ → ℂ} (hf : ∀ s ∉ Icc (-8 : ℝ) 8, f s = 0) :
    (∫ s : ℝ, f s) = ∫ s in (-8 : ℝ)..8, f s := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf, intervalIntegral.integral_of_le (by norm_num),
    integral_Icc_eq_integral_Ioc]

theorem ordinaryPoincareTransform_window_eq_log (T t : ℝ) {center : ℝ} (hc : 0 < center) :
    ordinaryPoincareTransform t (ordinaryWindowProfile T center) =
      ∫ s in (-8 : ℝ)..8, ((logHat s : ℂ) * spectralPhase T s) *
        eisensteinBesselK ((t : ℂ) * I) (center * Real.exp s) := by
  unfold ordinaryPoincareTransform
  rw [integral_log_height_change hc]
  simp_rw [ordinaryWindowProfile_log_pullback T hc]
  apply integral_eq_log_box
  intro s hs
  simp [logHat_zero_outside s hs]

private theorem spectralPhase_add (p q s : ℝ) :
    spectralPhase p s * spectralPhase q s = spectralPhase (p + q) s := by
  rw [spectralPhase, spectralPhase, spectralPhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private def gammaWindowCoefficient (t c : ℝ) : ℂ :=
  ((c / 2 : ℝ) : ℂ) ^ (-((t : ℂ) * I)) * Gamma ((t : ℂ) * I)

private theorem norm_gammaWindowCoefficient {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ‖gammaWindowCoefficient t c‖ = ‖Gamma ((t : ℂ) * I)‖ := by
  rw [gammaWindowCoefficient, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  simp [Complex.mul_re]

private theorem norm_Gamma_neg_im (t : ℝ) :
    ‖Gamma ((-t : ℝ) * I)‖ = ‖Gamma ((t : ℂ) * I)‖ := by
  have h : starRingEnd ℂ ((t : ℂ) * I) = ((-t : ℝ) * I : ℂ) := by simp
  rw [← h, Gamma_conj, Complex.norm_conj]

private theorem kBesselGammaPair_scaled_log_eq {c : ℝ} (hc : 0 < c) (t s : ℝ) :
    kBesselGammaPair t (c * Real.exp s / 2) =
      (gammaWindowCoefficient t c * spectralPhase (-t) s +
        gammaWindowCoefficient (-t) c * spectralPhase t s) / 2 := by
  have hPow (z : ℂ) :
      ((c * Real.exp s / 2 : ℝ) : ℂ) ^ z =
        ((c / 2 : ℝ) : ℂ) ^ z * Complex.exp (z * (s : ℂ)) := by
    rw [show c * Real.exp s / 2 = (c / 2) * Real.exp s by ring, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos s).ne'),
      ← Complex.ofReal_log (Real.exp_nonneg s), Real.log_exp, mul_comm (s : ℂ)]
  unfold kBesselGammaPair gammaWindowCoefficient spectralPhase
  rw [hPow, hPow]
  simp only [Complex.ofReal_neg, neg_mul, neg_neg]
  ring

private theorem ordinaryWindowProfile_main_branches {c : ℝ} (hc : 0 < c) (T t : ℝ) :
    (∫ s in (-8 : ℝ)..8, ((logHat s : ℂ) * spectralPhase T s) *
        kBesselGammaPair t (c * Real.exp s / 2)) =
      (gammaWindowCoefficient t c * logHatFourier (T - t) +
        gammaWindowCoefficient (-t) c * logHatFourier (T + t)) / 2 := by
  let g (ξ : ℝ) (s : ℝ) := (logHat s : ℂ) * spectralPhase ξ s
  have hC (ξ : ℝ) : Continuous (g ξ) :=
    (Complex.continuous_ofReal.comp continuous_logHat).mul (continuous_spectralPhase ξ)
  have hPoint (s : ℝ) :
      ((logHat s : ℂ) * spectralPhase T s) * kBesselGammaPair t (c * Real.exp s / 2) =
        (gammaWindowCoefficient t c * g (T - t) s + gammaWindowCoefficient (-t) c * g (T + t) s) / 2 := by
    have hPhNeg : spectralPhase T s * spectralPhase (-t) s = spectralPhase (T - t) s :=
      spectralPhase_add T (-t) s
    have hPhPos := spectralPhase_add T t s
    rw [kBesselGammaPair_scaled_log_eq hc]
    simp only [g, ← hPhNeg, ← hPhPos]
    ring
  have h₁ : IntervalIntegrable (fun s => gammaWindowCoefficient t c * g (T - t) s) volume (-8) 8 :=
    (continuous_const.mul (hC _)).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun s => gammaWindowCoefficient (-t) c * g (T + t) s) volume (-8) 8 :=
    (continuous_const.mul (hC _)).intervalIntegrable _ _
  simp_rw [hPoint]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add h₁ h₂,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rfl

set_option maxHeartbeats 650000 in
private theorem ordinaryWindowProfile_transform_error {c T t D : ℝ} (hc : 0 < c)
    (hErr : ∀ s ∈ Icc (-8 : ℝ) 8,
      ‖eisensteinBesselK ((t : ℂ) * I) (c * Real.exp s) - kBesselGammaPair t (c * Real.exp s / 2)‖ ≤ D) :
    ‖ordinaryPoincareTransform t (ordinaryWindowProfile T c) -
      (gammaWindowCoefficient t c * logHatFourier (T - t) +
        gammaWindowCoefficient (-t) c * logHatFourier (T + t)) / 2‖ ≤
      (32 / 3) * D := by
  let K (s : ℝ) := eisensteinBesselK ((t : ℂ) * I) (c * Real.exp s)
  let G (s : ℝ) := kBesselGammaPair t (c * Real.exp s / 2)
  let F (s : ℝ) := (logHat s : ℂ) * spectralPhase T s
  have hF : Continuous F :=
    (Complex.continuous_ofReal.comp continuous_logHat).mul (continuous_spectralPhase T)
  have hK : Continuous K := continuous_iff_continuousAt.mpr fun s => by
    have hA := eisensteinBesselK_continuousAt_argument t
      (show 0 < c * Real.exp s by positivity)
    exact ContinuousAt.comp (f := fun s : ℝ => c * Real.exp s) (x := s) hA (by fun_prop)
  have hG : Continuous G := by
    unfold G
    simp_rw [kBesselGammaPair_scaled_log_eq hc]
    exact (((continuous_const.mul (continuous_spectralPhase (-t))).add
      (continuous_const.mul (continuous_spectralPhase t))).div_const 2)
  have h₁ : IntervalIntegrable (fun s => F s * K s) volume (-8) 8 :=
    (hF.mul hK).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun s => F s * G s) volume (-8) 8 :=
    (hF.mul hG).intervalIntegrable _ _
  have hFn (s : ℝ) : ‖F s‖ = logHat s := by
    dsimp only [F]
    rw [norm_mul, norm_spectralPhase, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (logHat_nonneg s)]
  have hErrPoint (s : ℝ) (hs : s ∈ Icc (-8 : ℝ) 8) : ‖F s * K s - F s * G s‖ ≤ D * logHat s := by
    calc
      _ = ‖F s * (K s - G s)‖ := congrArg norm (mul_sub (F s) (K s) (G s)).symm
      _ = logHat s * ‖K s - G s‖ := by rw [norm_mul, hFn]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hErr s hs) (logHat_nonneg s)).trans_eq (mul_comm _ _)
  have hInt : (∫ s in (-8 : ℝ)..8, D * logHat s) = (32 / 3) * D := by
    rw [intervalIntegral.integral_const_mul, integral_logHat]
    ring
  have hActual : ordinaryPoincareTransform t (ordinaryWindowProfile T c) =
      ∫ s in (-8 : ℝ)..8, F s * K s := ordinaryPoincareTransform_window_eq_log T t hc
  have hLeading :
      (∫ s in (-8 : ℝ)..8, F s * G s) =
        (gammaWindowCoefficient t c * logHatFourier (T - t) +
          gammaWindowCoefficient (-t) c * logHatFourier (T + t)) / 2 :=
    ordinaryWindowProfile_main_branches hc T t
  rw [hActual, ← hLeading, ← intervalIntegral.integral_sub h₁ h₂]
  calc
    _ ≤ ∫ s in (-8 : ℝ)..8, ‖F s * K s - F s * G s‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ _ := by
      rw [← hInt]
      exact intervalIntegral.integral_mono_on (by norm_num) (h₁.sub h₂).norm
        ((continuous_const.mul continuous_logHat).intervalIntegrable _ _) hErrPoint

private theorem ordinaryWindowProfile_lower_of_KBessel_error {c T t : ℝ}
    (hc : 0 < c) (hT : 1 ≤ T) (ht : 1 ≤ t) (hTt : |T - t| ≤ 1 / 64)
    (hErr : ∀ s ∈ Icc (-8 : ℝ) 8,
      ‖eisensteinBesselK ((t : ℂ) * I) (c * Real.exp s) - kBesselGammaPair t (c * Real.exp s / 2)‖ ≤
        (Real.exp (-(Real.pi * t) / 2) / Real.sqrt t) / 16) :
    Real.exp (-(Real.pi * t) / 2) / Real.sqrt t ≤
      ‖ordinaryPoincareTransform t (ordinaryWindowProfile T c)‖ := by
  let E := Real.exp (-(Real.pi * t) / 2) / Real.sqrt t
  let G := ‖Gamma ((t : ℂ) * I)‖
  let A := gammaWindowCoefficient t c * logHatFourier (T - t)
  let B := gammaWindowCoefficient (-t) c * logHatFourier (T + t)
  let P := ordinaryPoincareTransform t (ordinaryWindowProfile T c)
  have hE₀ : 0 ≤ E := by unfold E; positivity
  have hGE : E ≤ G := kBesselGammaEnvelope_le_norm_Gamma (zero_lt_one.trans_le ht)
  have hA : (28 / 3 : ℝ) * G ≤ ‖A‖ := by
    rw [show ‖A‖ = G * ‖logHatFourier (T - t)‖ by dsimp only [A, G]; rw [norm_mul, norm_gammaWindowCoefficient hc]]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_logHatFourier_near hTt) (norm_nonneg _)
  have hB : ‖B‖ ≤ 2 * G := by
    dsimp only [B, G]
    rw [norm_mul, norm_gammaWindowCoefficient hc, norm_Gamma_neg_im, mul_comm (2 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have h₀ : 0 < T + t := by linarith
    refine (norm_logHatFourier_far h₀.ne').trans ?_
    rw [abs_of_pos h₀]
    exact (div_le_iff₀ h₀).mpr (by linarith)
  have hP : ‖P - (A + B) / 2‖ ≤ (2 / 3 : ℝ) * E := by
    exact (ordinaryWindowProfile_transform_error (T := T) hc hErr).trans_eq (by unfold E; ring)
  have hDecomp : A = 2 * (P - (P - (A + B) / 2)) - B := by ring
  have hTriangle : ‖A‖ ≤ 2 * (‖P‖ + ‖P - (A + B) / 2‖) + ‖B‖ := by
    calc
      _ = ‖2 * (P - (P - (A + B) / 2)) - B‖ := congrArg norm hDecomp
      _ ≤ ‖2 * (P - (P - (A + B) / 2))‖ + ‖B‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_mul, Complex.norm_ofNat]
        exact add_le_add (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)) le_rfl
  change E ≤ ‖P‖
  linarith

 
 
theorem exists_ordinaryWindowProfile_transform_lower :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (T t c : ℝ), 1 ≤ T → 1 ≤ t → |T - t| ≤ 1 / 64 →
      0 < c → c * Real.exp 8 ≤ 2 * δ →
        Real.exp (-(Real.pi * t) / 2) / Real.sqrt t ≤
          ‖ordinaryPoincareTransform t (ordinaryWindowProfile T c)‖ := by
  obtain ⟨C, hC, hE⟩ := exists_kBesselSmallGammaPair_relative_error
  let δ := min 1 (1 / (16 * C))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hCδ : C * δ ≤ 1 / 16 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans_eq ?_
    field_simp [hC.ne']
  refine ⟨δ, hδ, fun T t c hT ht hTt hc hcδ => ordinaryWindowProfile_lower_of_KBessel_error hc hT ht hTt ?_⟩
  intro s hs
  let a := c * Real.exp s / 2
  have ha : 0 < a := by unfold a; positivity
  have haδ : a ≤ δ := by
    have hh := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs.2) hc.le
    dsimp only [a]
    linarith
  have he : c * Real.exp s = 2 * a := by unfold a; ring
  nth_rw 1 [he]
  have hErr := hE t a (by simpa only [abs_of_nonneg (zero_lt_one.trans_le ht).le] using ht)
    ha (haδ.trans hδ₁)
  rw [abs_of_nonneg (zero_lt_one.trans_le ht).le] at hErr
  refine hErr.trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haδ hC.le |>.trans hCδ)
    (by positivity)).trans_eq (by ring)

theorem ordinaryPoincareTransform_abs (t : ℝ) (F : ℝ → ℂ) :
    ordinaryPoincareTransform |t| F = ordinaryPoincareTransform t F := by
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h]
  · simp only [abs_of_neg h, ordinaryPoincareTransform, Complex.ofReal_neg, neg_mul,
      eisensteinBesselK_neg_order]

theorem inv_cosh_le_twice_t_gamma_envelope_sq {t : ℝ} (ht : 0 < t) :
    (Real.cosh (Real.pi * t))⁻¹ ≤ 2 * t * (Real.exp (-(Real.pi * t) / 2) / Real.sqrt t) ^ 2 := by
  let p := Real.pi * t
  have hExp : Real.exp (-p / 2) ^ 2 = Real.exp (-p) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  change (Real.cosh p)⁻¹ ≤ _
  rw [div_pow, Real.sq_sqrt ht.le, hExp]
  have he : 2 * t * (Real.exp (-p) / t) = 2 * Real.exp (-p) := by field_simp [ht.ne']
  rw [he, Real.exp_neg]
  have hCosh : Real.exp p / 2 ≤ Real.cosh p := by
    rw [Real.cosh_eq]
    linarith [Real.exp_nonneg (-p)]
  have h := inv_anti₀ (show 0 < Real.exp p / 2 by positivity) hCosh
  simpa only [div_eq_mul_inv, mul_inv, inv_inv, mul_comm] using h

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
end

/- Source module R5SpecHigh

-/
section
open Finset MeasureTheory
open scoped UpperHalfPlane ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

open Window

def modulatedHat (T s : ℝ) : ℂ := (logHat s : ℂ) * spectralPhase T s

theorem modulatedHat_norm_le (T s : ℝ) : ‖modulatedHat T s‖ ≤ 1 := by
  have hp : 0 ≤ logHat s := le_max_left _ _
  rw [modulatedHat,norm_mul,norm_spectralPhase,mul_one,Complex.norm_real,Real.norm_of_nonneg hp]
  exact max_le zero_le_one (sub_le_self _ (by positivity))

theorem continuous_modulatedHat (T : ℝ) : Continuous (modulatedHat T) :=
  (Complex.continuous_ofReal.comp continuous_logHat).mul (continuous_spectralPhase T)

theorem continuous_ordinaryK_log (t : ℝ) {d : ℝ} (hd : 0 < d) :
    Continuous (fun s => ordinaryK t (d * Real.exp s)) := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  have hp : 0 < d * Real.exp s := by positivity
  unfold ordinaryK
  exact continuousAt_const.mul ((maassBesselKDerivative_hasDerivAt t 0 hp).continuousAt.comp
    (f := fun s : ℝ => d * Real.exp s) (by fun_prop))

theorem logTransform_eq {d : ℝ} (hd : 0 < d) (U t : ℝ) :
    logTransform d (modulatedHat U) (ordinaryK t) =
      (Real.sqrt (Real.cosh (Real.pi*t)) : ℂ) *
        ordinaryPoincareTransform t (ordinaryWindowProfile U d) := by
  rw [ordinaryPoincareTransform_window_eq_log U t hd,
    intervalIntegral.integral_of_le (by norm_num),← integral_const_mul]
  unfold logTransform logBox modulatedHat ordinaryK
  apply integral_congr_ae
  filter_upwards with s
  rw [eisensteinBesselK_imaginary t (by positivity), Complex.ofReal_mul]
  ring

theorem logTransform_price :
    ∃ d : ℝ, 0 < d ∧ ∀ (U t : ℝ), 1 ≤ U → 1 ≤ |t| → abs (U - |t|) ≤ 1/64 →
      1 ≤ 2 * |t| * ‖logTransform d (modulatedHat U) (ordinaryK t)‖^2 := by
  obtain ⟨δ,hδ,h⟩ := exists_ordinaryWindowProfile_transform_lower
  let d := δ / Real.exp 8
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d,hd,?_⟩
  intro U t hu ht hUt
  have hδ' : d * Real.exp 8 ≤ 2 * δ := by
    rw [show d * Real.exp 8 = δ by exact div_mul_cancel₀ _ (Real.exp_pos _).ne']
    linarith
  have hlow := h U |t| d hu ht hUt hd hδ'
  rw [ordinaryPoincareTransform_abs] at hlow
  have hi := inv_cosh_le_twice_t_gamma_envelope_sq (zero_lt_one.trans_le ht)
  have hcos : Real.cosh (Real.pi * |t|) = Real.cosh (Real.pi * t) := by
    rw [← abs_of_pos Real.pi_pos,← abs_mul,Real.cosh_abs,abs_of_pos Real.pi_pos]
  rw [hcos] at hi
  have hfinal := hi.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlow 2)
    (by positivity))
  have hp := Real.cosh_pos (Real.pi*t)
  rw [logTransform_eq hd, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg
    (Real.sqrt_nonneg _), Real.sq_sqrt hp.le]
  have hr := mul_le_mul_of_nonneg_left hfinal hp.le
  rw [mul_inv_cancel₀ hp.ne'] at hr
  exact hr.trans_eq (by ring)

variable {ι : Type*} [Fintype ι]

theorem finite_duality {B : ι → ℕ → ℂ} {S : Finset ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ b : ι → ℂ, (∑ n ∈ S, ‖∑ i, b i * B i n‖^2) ≤ C * ∑ i, ‖b i‖^2)
    (a : ℕ → ℂ) : amplitudeSq B S a ≤ C * coeffSq S a := by
  have hp : 0 ≤ amplitudeSq B S a := sum_nonneg fun _ _ => sq_nonneg _
  have hq := coeffSq_nonneg S a
  rcases hp.eq_or_lt with hz|hp'
  · rw [← hz]
    positivity
  have ht := cone_dual B S a (K := fun _ => 1) zero_le_one (fun _ => le_rfl)
  have hh := h (fun i => conj (amplitude B S a i))
  simp only [dualValue,Complex.ofReal_one,mul_one,one_mul] at ht
  simp only [Complex.norm_conj] at hh
  have hc := ht.trans (mul_le_mul_of_nonneg_left hh hq)
  apply le_of_mul_le_mul_right _ hp'
  unfold amplitudeSq at *
  convert hc using 1 <;> ring

theorem maass_window_quadratic :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N]
      {f : ι → ℍ → ℂ}, maassFamily N f → ∀ {B : ι → ℕ → ℂ}
      {ε : ℤ}, ε ≠ 0 → ∀ {t : ι → ℝ} {U T : ℝ}, 1 ≤ U → 1 ≤ T →
      (∀ i, 1 ≤ |t i| ∧ |t i| ≤ 4*T ∧ abs (U - |t i|) ≤ 1/64) →
      (∀ i, whittakerTable (f i) ε (B i) (ordinaryK (t i))) →
      ∀ {S : Finset ℕ} {J : ℝ}, freqBox S J → ∀ a,
        amplitudeSq B S a ≤ C * T * (1 + J/N) * coeffSq S a := by
  obtain ⟨d,hd,htest⟩ := logTransform_price
  let L := 16 * Real.pi / (d * Real.exp (-8))
  have hL : 0 < L := by unfold L; positivity
  refine ⟨128 * (2 + L),by positivity,?_⟩
  intro ι _ N _ f hf B ε hε t U T hU hT ht he S J hS a
  let K := fun i => ordinaryK (t i)
  let A := testedTable d (modulatedHat U) K B
  have hJ : 0 < J := by linarith [hS.1]
  have hN : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hq := coeffSq_nonneg S a
  have hbound : amplitudeSq A S a ≤ 16 * (2 + L * (J/N)) * coeffSq S a :=
    finite_duality (by positivity) (fun b => logBox_packet hf hε he hd
      (fun i => continuous_ordinaryK_log (t i) hd)
      (continuous_modulatedHat U) (modulatedHat_norm_le U) b hS) a
  have hT' : 0 < T := zero_lt_one.trans_le hT
  calc
    _ ≤ 8*T * amplitudeSq A S a := by
      unfold amplitudeSq
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      have heq : amplitude A S a i =
          logTransform d (modulatedHat U) (K i) * amplitude B S a i := by
        unfold amplitude A testedTable
        rw [mul_sum]
        exact sum_congr rfl (fun n _ => by ring)
      have hr := htest U (t i) hU (ht i).1 (ht i).2.2
      have hr' : 1 ≤ 8*T * ‖logTransform d (modulatedHat U) (K i)‖^2 :=
        hr.trans (mul_le_mul_of_nonneg_right (by linarith [(ht i).2.1]) (sq_nonneg _))
      rw [heq,norm_mul,mul_pow,← mul_assoc]
      exact le_mul_of_one_le_left (sq_nonneg _) hr'
    _ ≤ 8*T * (16 * (2 + L * (J/N)) * coeffSq S a) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ ≤ _ := by
      have hcomp : 2 + L * (J/N) ≤ (2+L) * (1+J/N) := by
        nlinarith [show 0 ≤ J/N by positivity]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcomp (by norm_num : (0:ℝ) ≤ 16)) hq)
        (by positivity : 0 ≤ 8*T)).trans_eq (by ring)

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R5SpecOrdinary

-/
section
open MeasureTheory Finset
open scoped UpperHalfPlane ENNReal
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

variable {ι : Type*} [Fintype ι]

theorem maassFamily.restrict {N : ℕ} {f : ι → ℍ → ℂ} (hf : maassFamily N f) (s : Finset ι) :
    maassFamily N (fun i : s => f i) := by
  classical
  refine ⟨fun i => hf.1 i,fun i => hf.2.1 i,?_⟩
  intro c
  let a := fun i : ι => if hi : i ∈ s then c ⟨i,hi⟩ else 0
  have hnorm : (∑ i, ‖a i‖^2) = ∑ i, ‖c i‖^2 := by
    rw [← sum_subset (subset_univ s) (f := fun i => ‖a i‖^2)
      (fun i _ hi => by simp [a,hi]),← sum_attach]
    change (∑ i : s, ‖a i‖^2) = _
    simp only [a,dite_eq_left (Subtype.property _)]
  have hpacket : maassPacket f a = maassPacket (fun i : s => f i) c := by
    funext z
    unfold maassPacket
    rw [← sum_subset (subset_univ s) (f := fun i => a i * f i z)
      (fun i _ hi => by simp [a,hi]),← sum_attach]
    change (∑ i : s, a i * f i z) = _
    simp only [a,dite_eq_left (Subtype.property _)]
  rw [← hpacket,← hnorm]
  exact hf.2.2 a

theorem maassBand_quadratic {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (e : ι → Ω) (B : Ω → ℕ → ℂ) (S : Finset ℕ) (a : ℕ → ℂ) :
    (∫ i, ‖packet B S a 0 i‖^2 ∂maassBand e) = amplitudeSq (fun i => B (e i)) S a := by
  rw [maassBand,integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp only [amplitudeSq,amplitude,integral_dirac,packet,pow_zero,one_mul]

theorem maass_compact_quadratic {N : ℕ} [NeZero N] {f : ι → ℍ → ℂ}
    (hf : maassFamily N f) {B : ι → ℕ → ℂ} {ε : ℤ} (hε : ε ≠ 0)
    {t : ι → ℝ} (ht : ∀ i, |t i| ≤ 1)
    (he : ∀ i, whittakerTable (f i) ε (B i) (ordinaryK (t i)))
    {S : Finset ℕ} {J : ℝ} (hS : freqBox S J) (a : ℕ → ℂ) :
    amplitudeSq B S a ≤ probeCost (compactStart 1) (compactMinimum 1) *
      (1 + J/N) * coeffSq S a := by
  let : MeasurableSpace ι := ⊤
  let : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have hs := (compact_spectralSieve (B := B) hf id hε zero_le_one ht he J _ S hS a).2
    (le_max_right _ _)
  rw [maassBand_quadratic,one_pow] at hs
  exact hs

set_option maxHeartbeats 800000 in
theorem ordinary_band_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N]
      {f : ι → ℍ → ℂ}, maassFamily N f → ∀ {B : ι → ℕ → ℂ}
      {ε : ℤ}, ε ≠ 0 → ∀ {t : ι → ℝ} {T : ℕ}, 1 ≤ T →
      (∀ i, |t i| ≤ 4*T) →
      (∀ i, whittakerTable (f i) ε (B i) (ordinaryK (t i))) →
      ∀ {S : Finset ℕ} {J : ℝ}, freqBox S J → ∀ a,
        amplitudeSq B S a ≤ C * (T:ℝ)^2 * (1 + J/N) * coeffSq S a := by
  obtain ⟨C,hC,hq⟩ := maass_window_quadratic
  let D := probeCost (compactStart 1) (compactMinimum 1)
  have hp : 0 < max C D := hC.trans_le (le_max_left _ _)
  refine ⟨257 * max C D,by positivity,?_⟩
  intro ι _ N _ f hf B ε hε t T hT ht he S J hS a
  classical
  let tag (i : ι) := ⌊64 * |t i|⌋₊
  have hm (i : ι) (_ : i ∈ univ) : tag i ∈ range (256*T+1) := by
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.floor_le_of_le
    push_cast
    linarith [ht i]
  have hJ : 0 < J := by linarith [hS.1]
  have hQ := coeffSq_nonneg S a
  have hTr : 1 ≤ (T:ℝ) := by exact_mod_cast hT
  unfold amplitudeSq
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ _ ∈ range (256*T+1), max C D * T * (1+J/N) * coeffSq S a := by
      apply sum_le_sum
      intro l _
      let s := univ.filter (fun i : ι => tag i = l)
      have htag (i : s) : tag i = l := (mem_filter.mp i.property).2
      have htl (i : s) : (l:ℝ) ≤ 64 * |t i| := by
        rw [← htag i]
        exact Nat.floor_le (by positivity)
      have htr (i : s) : 64 * |t i| < (l:ℝ)+1 := by
        rw [← htag i]
        exact Nat.lt_floor_add_one _
      change (∑ i ∈ s, ‖amplitude B S a i‖ ^ 2) ≤ _
      rw [← sum_attach]
      change amplitudeSq (fun i : s => B i) S a ≤ _
      by_cases hl : l < 64
      · have hl' : (l:ℝ) + 1 ≤ 64 := by exact_mod_cast show l+1 ≤ 64 by omega
        have hs := maass_compact_quadratic (hf.restrict s) (B := fun i => B i) hε
          (t := fun i => t i) (fun i => by linarith [htr i]) (fun i => he i) hS a
        refine hs.trans ?_
        have hd : D ≤ max C D * T := (le_max_right _ _).trans (le_mul_of_one_le_right hp.le hTr)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (by positivity)) hQ
      have hl' : (64:ℝ) ≤ l := by exact_mod_cast le_of_not_gt hl
      have hs := hq (hf.restrict s) (B := fun i => B i) hε (t := fun i => t i)
        (U := (l:ℝ)/64) (by linarith) hTr (fun i =>
          ⟨by linarith [htl i],ht i,abs_le.mpr ⟨by linarith [htr i],by linarith [htl i]⟩⟩)
        (fun i => he i) hS a
      exact hs.trans (by gcongr; exact le_max_left _ _)
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      push_cast
      refine le_trans (mul_le_mul_of_nonneg_right (by linarith : 256*(T:ℝ)+1 ≤ 257*T)
        (by positivity)) (le_of_eq ?_)
      ring

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R5SpecHecke

-/
section
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

  
def peterssonTwoRadius (k : ℕ) : ℝ := Real.sqrt ((2 : ℝ) ^ (k - 1))

  
def peterssonNormalizedCoefficient {N k : ℕ} (f : PeterssonCuspSpace N k) (m : ℕ) : ℂ :=
  (Real.sqrt (peterssonCoefficientWeight k m) : ℂ) * peterssonInfinityCoefficient f m

theorem peterssonTwoRadius_pos (k : ℕ) : 0 < peterssonTwoRadius k := by
  unfold peterssonTwoRadius
  positivity

private theorem peterssonCoefficientWeight_two_mul {k m : ℕ} (hk : 2 ≤ k) :
    (2 : ℝ) ^ (k - 1) * peterssonCoefficientWeight k (2 * m) =
      peterssonCoefficientWeight k m := by
  have hrewrite : (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  unfold peterssonCoefficientWeight
  rw [hrewrite, Real.rpow_natCast, Real.rpow_natCast, ← mul_assoc, ← mul_pow]
  congr 2
  push_cast
  by_cases hm : m = 0
  · simp [hm]
  · have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    field_simp [Real.pi_ne_zero, hm']

theorem peterssonCoefficientWeight_sqrt_dyadic {k : ℕ} (hk : 2 ≤ k) (m j : ℕ) :
    Real.sqrt (peterssonCoefficientWeight k (2 ^ j * m)) * peterssonTwoRadius k ^ j =
      Real.sqrt (peterssonCoefficientWeight k m) := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hstep (n : ℕ) : Real.sqrt (peterssonCoefficientWeight k (2 * n)) *
          peterssonTwoRadius k = Real.sqrt (peterssonCoefficientWeight k n) := by
        rw [mul_comm, peterssonTwoRadius, ← Real.sqrt_mul (by positivity :
          (0 : ℝ) ≤ 2 ^ (k - 1)), peterssonCoefficientWeight_two_mul hk]
      rw [pow_succ, show 2 ^ j * 2 * m = 2 * (2 ^ j * m) by ring]
      rw [pow_succ (peterssonTwoRadius k), mul_comm (peterssonTwoRadius k ^ j),
        ← mul_assoc, hstep, ih]

  
theorem peterssonNormalizedCoefficient_dyadic_of_coefficients {N k m : ℕ}
    (hk : 2 ≤ k) (f : PeterssonCuspSpace N k) (j : ℕ) (v : ℂ)
    (h : peterssonInfinityCoefficient f (2 ^ j * m) =
      v * (peterssonTwoRadius k : ℂ) ^ j * peterssonInfinityCoefficient f m) :
    peterssonNormalizedCoefficient f (2 ^ j * m) = v * peterssonNormalizedCoefficient f m := by
  unfold peterssonNormalizedCoefficient
  rw [h]
  have hscale := congrArg Complex.ofReal (peterssonCoefficientWeight_sqrt_dyadic hk m j)
  push_cast at hscale
  rw [show (Real.sqrt (peterssonCoefficientWeight k (2 ^ j * m)) : ℂ) *
      (v * (peterssonTwoRadius k : ℂ) ^ j * peterssonInfinityCoefficient f m) =
    v * ((Real.sqrt (peterssonCoefficientWeight k (2 ^ j * m)) : ℂ) *
      (peterssonTwoRadius k : ℂ) ^ j) * peterssonInfinityCoefficient f m by ring, hscale]
  ring

 
 
theorem peterssonNormalizedCoefficient_dyadic_of_unramified_eigenrelation {N k m : ℕ}
    (hk : 2 ≤ k) (hm : ¬ 2 ∣ m) (f : PeterssonCuspSpace N k) (α β : ℂ)
    (hab : α * β = 1)
    (hHecke : ∀ n : ℕ, peterssonInfinityCoefficient f (2 * n) +
        (if 2 ∣ n then (2 : ℂ) ^ (k - 1) * peterssonInfinityCoefficient f (n / 2) else 0) =
        ((α + β) * (peterssonTwoRadius k : ℂ)) * peterssonInfinityCoefficient f n)
    (j : ℕ) :
    peterssonNormalizedCoefficient f (2 ^ j * m) =
      satakeSum α β j * peterssonNormalizedCoefficient f m := by
  refine peterssonNormalizedCoefficient_dyadic_of_coefficients hk f j (satakeSum α β j) ?_
  let A (n : ℕ) := peterssonInfinityCoefficient f n
  let R : ℂ := peterssonTwoRadius k
  have hR : R ^ 2 = (2 : ℂ) ^ (k - 1) := by
    dsimp [R, peterssonTwoRadius]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_pow]
    simp
  let a (j : ℕ) := A (2 ^ j * m)
  let b (j : ℕ) := satakeSum α β j * R ^ j * A m
  change a j = b j
  have step (i : ℕ) : a (i + 2) = (α + β) * R * a (i + 1) - R ^ 2 * a i := by
    have htwo : 2 ^ (i + 1) * m = 2 * (2 ^ i * m) := by rw [pow_succ]; ring
    have hdvd : 2 ∣ 2 ^ (i + 1) * m := ⟨_, htwo⟩
    have hdiv : (2 ^ (i + 1) * m) / 2 = 2 ^ i * m := by rw [htwo]; omega
    have htwo' : 2 * (2 ^ (i + 1) * m) = 2 ^ (i + 2) * m := by rw [pow_succ]; ring
    have h := hHecke (2 ^ (i + 1) * m)
    change A _ + (if _ then _ * A _ else 0) = _ * R * A _ at h
    rw [ite_eq_left hdvd, hdiv, htwo', ← hR] at h
    exact eq_sub_of_add_eq h
  have pair (i : ℕ) : a i = b i ∧ a (i + 1) = b (i + 1) := by
    induction i with
    | zero =>
      constructor
      · simp [a, b]
      · have h := hHecke m
        simp only [ite_eq_right hm, add_zero] at h
        simpa [a, b, A, R, satakeSum_succ] using h
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      rw [step i, ih.1, ih.2]
      dsimp [b]
      rw [satakeSum_recurrence, hab, pow_succ R (i + 1), pow_succ R i]
      ring
  exact (pair j).1

def holEigen {N k : ℕ} (f : PeterssonCuspSpace N k) (t : ℝ) : Prop :=
  ∀ n : ℕ, peterssonInfinityCoefficient f (2 * n) +
    (if 2 ∣ n then (2 : ℂ) ^ (k - 1) * peterssonInfinityCoefficient f (n / 2) else 0) =
    ((t : ℂ) * (peterssonTwoRadius k : ℂ)) * peterssonInfinityCoefficient f n

theorem holCoeff_shift {N k m : ℕ} (hk : 2 ≤ k) (hm : Odd m)
    (f : PeterssonCuspSpace N k) (t : ℝ) (hf : holEigen f t) (j : ℕ) :
    holCoeff f (2 ^ j * m) = (heckePrimePower t j : ℂ) * holCoeff f m := by
  let R := 1+|t|
  have hR : 1 ≤ R := le_add_of_nonneg_right (abs_nonneg _)
  have ht : |t| ≤ R + R⁻¹ :=
    le_trans (by unfold R; linarith : |t| ≤ R) (le_add_of_nonneg_right (by positivity))
  obtain ⟨α,β,hab,hs,-,-⟩ := exists_satake_pair_of_eigenvalue_abs_le hR ht
  have hp : ¬ 2 ∣ m := by obtain ⟨r,hr⟩ := hm; omega
  have h := peterssonNormalizedCoefficient_dyadic_of_unramified_eigenrelation hk hp f α β hab
    (by rwa [hs]) j
  rw [satakeSum_eq_heckePrimePower hab hs] at h
  change _ * peterssonNormalizedCoefficient f _ =
    _ * (_ * peterssonNormalizedCoefficient f _)
  rw [h,mul_left_comm]

theorem holCoeff_onRay {Ω : Type*} {N : ℕ} {k : Ω → ℕ}
    (hk : ∀ i, 2 ≤ k i) (f : ∀ i, PeterssonCuspSpace N (k i))
    {t : Ω → ℝ} (hf : ∀ i, holEigen (f i) (t i)) :
    onRay (fun i => holCoeff (f i)) t :=
  fun i _ hn => holCoeff_shift (hk i) hn (f i) (t i) (hf i)

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R5SpecDiscrete

-/
section
open MeasureTheory Finset
open scoped UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

 
 
inductive discreteBand (N j : ℕ) (B : Ω → ℕ → ℂ) : Measure Ω → Prop
| mk {H : ℕ → Type} [∀ k, Fintype (H k)] {I E : Type} [Fintype I] [Fintype E]
    (hol : ∀ k, H k → Ω) (ord : I → Ω) (exc : E → Ω)
    (F : ∀ k, H k → PeterssonCuspSpace N k)
    (f : I → ℍ → ℂ) (g : E → ℍ → ℂ)
    (hF : ∀ k, 2 ≤ k → orthogonalFamily (F k))
    (hf : maassFamily N f) (hg : maassFamily N g)
    (t : I → ℝ) (σ : E → ℝ)
    (ht : ∀ i, |t i| ≤ 4 * (2:ℝ)^(2*j))
    (hs : ∀ i, 0 ≤ σ i ∧ σ i ≤ 1/3)
    (ε : ℤ) (hε : ε ≠ 0)
    (q : ∀ k, 2 ≤ k → ∀ i, B (hol k i) = holCoeff (F k i))
    (w : ∀ i, whittakerTable (f i) ε (B (ord i)) (ordinaryK (t i)))
    (v : ∀ i, whittakerTable (g i) ε (B (exc i)) (exceptionalK (σ i))) :
    discreteBand N j B (holBand hol j + maassBand ord + maassBand exc)

def ordinaryCore : ℝ := Classical.choose (ordinary_band_bound.{0})

theorem ordinaryCore_pos : 0 < ordinaryCore :=
  (Classical.choose_spec (ordinary_band_bound.{0})).1

def discreteCost (M : ℝ) :=
  (192 + 1536*Real.pi) * M + ordinaryCore * (1 + M) + probeCost (1/2) exceptionalMinimum

theorem discreteCost_pos {M : ℝ} (hM : 1 ≤ M) : 0 < discreteCost M := by
  have := ordinaryCore_pos
  have := exceptionalMinimum_pos
  have hp : 0 < M := zero_lt_one.trans_le hM
  unfold discreteCost probeCost
  positivity

variable [MeasurableSingletonClass Ω]

theorem maassBand_memLp {ι : Type*} [Fintype ι] (e : ι → Ω) (f : Ω → ℂ) :
    MemLp f 2 (maassBand e) := by
  unfold maassBand
  generalize (univ : Finset ι) = s
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (memLp_dirac (by simp)).add_measure ih

theorem ordinary_spectralSieve {ι : Type} [Fintype ι]
    {N : ℕ} [NeZero N] {f : ι → ℍ → ℂ} (hf : maassFamily N f)
    {B : Ω → ℕ → ℂ} (e : ι → Ω) {ε : ℤ} (hε : ε ≠ 0)
    {t : ι → ℝ} {j : ℕ} (ht : ∀ i, |t i| ≤ 4 * (2:ℝ)^(2*j))
    (he : ∀ i, whittakerTable (f i) ε (B (e i)) (ordinaryK (t i)))
    {M X : ℝ} (hM : 1 ≤ M) (hX : X ≤ M*N) :
    spectralSieve (maassBand e) B (2^j * (ordinaryCore * (1+M))) (2^(2*j)) N X := by
  intro J S hS a
  refine ⟨maassBand_memLp _ _, fun hJ => ?_⟩
  have hN : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hJ' : J/N ≤ M := (div_le_iff₀ hN).mpr
    (hJ.trans (max_le (le_mul_of_one_le_left hN.le hM) hX))
  have hT : 1 ≤ (2:ℕ)^(2*j) := one_le_pow₀ (by norm_num)
  have ht' : ∀ i, |t i| ≤ 4 * ((2^(2*j) : ℕ) : ℝ) := by simpa only [Nat.cast_pow,Nat.cast_ofNat] using ht
  have hq := (Classical.choose_spec (ordinary_band_bound.{0})).2 hf (B := fun i => B (e i)) hε hT ht' he hS a
  change amplitudeSq (fun i => B (e i)) S a ≤ ordinaryCore * _ * _ * _ at hq
  push_cast at hq
  rw [maassBand_quadratic]
  have hp := ordinaryCore_pos
  have hm : 0 < M := zero_lt_one.trans_le hM
  have hj : 0 ≤ J/N := div_nonneg (by linarith [hS.1]) hN.le
  have hs := coeffSq_nonneg S a
  refine hq.trans (mul_le_mul_of_nonneg_right ?_ hs)
  calc
    _ ≤ ordinaryCore * ((2:ℝ)^(2*j))^2 * (1 + M) := by gcongr
    _ = 1 * (ordinaryCore * (1 + M)) * ((2:ℝ)^(2*j))^2 := by ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity))
      (le_add_of_nonneg_right hj) (sq_nonneg _) (by positivity)

theorem discreteBand.sieve {N j : ℕ} [NeZero N] {B : Ω → ℕ → ℂ} {μ : Measure Ω}
    (h : discreteBand N j B μ) {M X : ℝ} (hM : 1 ≤ M) (hX : X ≤ M*N) :
    spectralSieve μ B (2^j * discreteCost M) (2^(2*j)) N X := by
  cases h with
  | mk hol ord exc F f g hF hf hg t σ ht hs ε hε q w v =>
    have hh := holBand_spectralSieve hol F hF q hM hX j
    have ho := ordinary_spectralSieve hf ord hε ht w hM hX
    have he := exceptional_spectralSieve hg exc hε hs v X
    have he' : spectralSieve (maassBand exc) B
        (2^j * probeCost (1/2) exceptionalMinimum) (2^(2*j)) N X := by
      intro J S hS a
      obtain ⟨hi,hq⟩ := he J S hS a
      refine ⟨hi, fun hJ => (hq hJ).trans ?_⟩
      have hh₀ : 0 ≤ probeCost (1/2) exceptionalMinimum := by unfold probeCost; positivity
      have hp : 0 ≤ J/N := div_nonneg (by linarith [hS.1]) (by positivity)
      have h₁ : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
      have h₂ : 1 ≤ (2:ℝ)^(2*j) := one_le_pow₀ (by norm_num)
      have h₃ := coeffSq_nonneg S a
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (le_mul_of_one_le_left hh₀ h₁) (add_le_add_left
          (pow_le_pow_left₀ zero_le_one h₂ 2) _) (by positivity) (by positivity)) h₃
    rw [discreteCost,mul_add,mul_add]
    exact (hh.add ho).add he'

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R3SpecSum

-/
section
open Finset MeasureTheory
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

theorem integral_norm_dyadic {μ : ℕ → Measure Ω} {g : Ω → ℂ} {Q : ℝ}
    (h : ∀ j : ℕ, Integrable g (μ j) ∧ (∫ i, ‖g i‖ ∂μ j) ≤ Q * (1 / 2)^j) :
    Integrable g (Measure.sum μ) ∧ (∫ i, ‖g i‖ ∂Measure.sum μ) ≤ Q * 2 := by
  have hh := hasSum_geometric_two.mul_left Q
  have hs : Summable (fun j => ∫ i, ‖g i‖ ∂μ j) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun j => (h j).2) hh.summable
  have hi := integrable_sum_measure (fun j => (h j).1) hs
  refine ⟨hi, ?_⟩
  rw [integral_sum_measure hi.norm]
  exact (hs.tsum_le_tsum (fun j => (h j).2) hh.summable).trans_eq hh.tsum_eq

theorem massBound_shift {D T X U P : ℝ} (hD : 0 ≤ D) (hT : 1 ≤ T)
    (hP : 0 < P) (hX : X ≤ U) (S : Finset ℕ) (a : ℕ → ℂ) (m : ℕ) :
    Real.sqrt (m * massBound D T P X S a) ≤
      T * Real.sqrt (m * massBound D 1 P U S a) := by
  have hco := coeffSq_nonneg S a
  have h₁ : 1 ≤ T^2 := one_le_pow₀ hT
  have h₂ : max P X / P ≤ T^2 * (max P U / P) :=
    (div_le_div_of_nonneg_right (max_le_max le_rfl hX) hP.le).trans
      (le_mul_of_one_le_left (by positivity) h₁)
  calc
    _ ≤ Real.sqrt ((T^2) * (m * massBound D 1 P U S a)) := by
      apply Real.sqrt_le_sqrt
      unfold massBound
      rw [show T^2 * (m * (D * ((1:ℝ)^2 + max P U / P) * coeffSq S a)) =
        m * (D * (T^2 + T^2 * (max P U/P)) * coeffSq S a) by ring]
      gcongr
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (zero_le_one.trans hT)]

 
 
theorem fourth_order_envelope {Z A : ℝ} (hA : 0 ≤ A) (j : ℕ) :
    A * (1 + |Real.log Z| + Real.log (2 * 2^j)) * min 1 (((1+Z)/2^j)^4) ≤
      (A * (1 + |Real.log Z| + Real.log 2) * (1+Z)^4) / (2^j)^3 := by
  have hc : (j:ℝ)+1 ≤ (2:ℝ)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      push_cast
      rw [pow_succ]
      linarith
  have hT : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog : 1 + |Real.log Z| + Real.log (2 * 2^j) ≤
      (1 + |Real.log Z| + Real.log 2) * 2^j := by
    rw [← pow_succ', Real.log_pow, Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_right hc hl,
      mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ 1 + |Real.log Z|)]
  calc
    _ ≤ A * ((1 + |Real.log Z| + Real.log 2) * 2^j) * (((1+Z)/2^j)^4) := by
      have hn : 0 ≤ min (1:ℝ) (((1+Z)/2^j)^4) := le_min zero_le_one (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hlog hA) (min_le_right _ _) hn (by positivity)
    _ = _ := by field_simp

private theorem scaledMass {T D P X : ℝ} (hT : 0 ≤ T) (m : ℕ) (S : Finset ℕ) (a : ℕ → ℂ) :
    Real.sqrt (m * massBound (T*D) 1 P X S a) =
      Real.sqrt T * Real.sqrt (m * massBound D 1 P X S a) := by
  rw [← Real.sqrt_mul hT]
  unfold massBound
  congr 1
  ring

 

 
theorem all_blocks {μ : ℕ → Measure Ω} {B B' : Ω → ℕ → ℂ} {t s : Ω → ℝ}
    {D X Y U V P F ρ C θ : ℝ}
    (hB : onRay B t) (hB' : onRay B' t)
    (hL : ∀ j, spectralSieve (μ j) B (2^j * D) (2^(2*j)) P U)
    (hR : ∀ j, spectralSieve (μ j) B' (2^j * D) (2^(2*j)) P V)
    (hD : 0 ≤ D) (hP : 0 < P) (hr : 0 < ρ) (hF : P^2 ≤ F) (hθ : 0 ≤ θ)
    (hX : X ≤ U) (hY : Y ≤ V)
    {m : ℕ} (hmX : max P X < 2^m * X) (hmY : max P Y < 2^m * Y)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ θ) (ht : ∀ i, |t i| ≤ (2:ℝ)^θ + ((2:ℝ)^θ)⁻¹)
    {S S' : Finset ℕ} (hS : freqBox S X) (ho : ∀ n ∈ S, Odd n)
    (hS' : freqBox S' Y) (ho' : ∀ n ∈ S', Odd n)
    (a b : ℕ → ℂ) (k u v : ℕ) (hf : 2^(u+(k+v)) * X * Y ≤ F)
    (K : Ω → ℂ) (hK : ∀ j, AEStronglyMeasurable K (μ j)) {W : ℝ} (hW : 0 ≤ W)
    (hb : ∀ j, ∀ᵐ i ∂μ j, ‖K i‖ ≤ W / (2^j)^6 * (max 1 (bessel F P C ρ))^(s i)) :
    Integrable (paired B B' S S' a b k u v K) (Measure.sum μ) ∧
    (∫ i, ‖paired B B' S S' a b k u v K i‖ ∂Measure.sum μ) ≤
      W * bilateralCost P F ρ C θ k u v *
      (Real.sqrt (m * massBound D 1 P U S a) * Real.sqrt (m * massBound D 1 P V S' b)) * 2 := by
  apply integral_norm_dyadic
  intro j
  have hT : 1 ≤ (2:ℝ)^(2*j) := one_le_pow₀ (by norm_num)
  have hDj : 0 ≤ (2:ℝ)^j * D := by positivity
  obtain ⟨hi,hj⟩ := block_bound hB hB' ((hL j).mono hX) ((hR j).mono hY) hDj hP hr hF hθ hmX hmY hs ht
    hS ho hS' ho' a b k u v hf K (hK j) (by positivity : 0 ≤ W / (2^j)^6) (hb j)
  have hc : 0 ≤ bilateralCost P F ρ C θ k u v := bilateralCost_nonneg hr _ _ _
  refine ⟨hi,hj.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (massBound_shift hDj hT hP hX S a m)
    (massBound_shift hDj hT hP hY S' b m) (by positivity) (by positivity))
    (by positivity : 0 ≤ W / (2^j)^6 * bilateralCost P F ρ C θ k u v)).trans_eq ?_
  rw [div_pow,one_pow,scaledMass (by positivity),scaledMass (by positivity),
    Nat.mul_comm 2 j,pow_mul]
  have hsq : Real.sqrt ((2:ℝ)^j) ^ 2 = 2^j := Real.sq_sqrt (by positivity)
  field_simp
  ring_nf
  rw [hsq]
  ring

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal
end

/- Source module R3SpecValuation

-/
section
open Finset MeasureTheory
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section

def twos (n : ℕ) : ℕ :=
  if h : n ≠ 0 then (Nat.exists_eq_two_pow_mul_odd h).choose else 0

def oddBase (n : ℕ) : ℕ := n / 2^(twos n)

theorem decompose {n : ℕ} (hn : n ≠ 0) :
    Odd (oddBase n) ∧ 2^(twos n) * oddBase n = n := by
  obtain ⟨b,hb,he⟩ := (Nat.exists_eq_two_pow_mul_odd hn).choose_spec
  have e : 2^(twos n)*b = n := by rwa [twos,dite_eq_left hn,eq_comm]
  have ee : oddBase n = b := by
    unfold oddBase
    exact (congrArg (fun x => x / 2^(twos n)) e.symm).trans (Nat.mul_div_cancel_left b (by positivity))
  rwa [ee,and_iff_right hb]

def classSet (S : Finset ℕ) (u : ℕ) : Finset ℕ :=
  (S.filter (fun n => twos n = u)).image oddBase

def classCoeff (a : ℕ → ℂ) (u : ℕ) (n : ℕ) : ℂ := a (2^u*n)

theorem freqBox.ne_zero {S : Finset ℕ} {U : ℝ} (h : freqBox S U) {n : ℕ} (hn : n ∈ S) :
    n ≠ 0 := by
  rintro rfl
  have hl := (h.2 0 hn).1
  norm_num at hl
  linarith [h.1]

theorem classSet_inj {S : Finset ℕ} {U : ℝ} (h : freqBox S U) (u : ℕ) :
    Set.InjOn oddBase (S.filter (fun n => twos n = u)) := by
  intro x hx y hy e
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  have ex := (decompose (h.ne_zero hx)).2
  have ey := (decompose (h.ne_zero hy)).2
  rw [hx',e] at ex
  rw [hy'] at ey
  exact ex.symm.trans ey

theorem classSet_mem {S : Finset ℕ} {U : ℝ} (h : freqBox S U) {u n : ℕ}
    (hn : n ∈ classSet S u) : Odd n ∧ 2^u*n ∈ S := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨ho,he⟩ := decompose (h.ne_zero hx)
  exact ⟨ho, by rwa [← hx',he]⟩

theorem classSet_box {S : Finset ℕ} {U : ℝ} (h : freqBox S U) {u : ℕ}
    (hu : u ∈ S.image twos) :
    freqBox (classSet S u) (U / (2:ℝ)^u) ∧ (2:ℝ)^u ≤ 2*U ∧ U/(2:ℝ)^u ≤ U := by
  have ht : 0 < (2:ℝ)^u := by positivity
  have hl : (2:ℝ)^u ≤ 2*U := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hu
    have hd : 2^(twos n) ∣ n := ⟨oddBase n,(decompose (h.ne_zero hn)).2.symm⟩
    exact le_trans (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (h.ne_zero hn)) hd :
      (2:ℝ)^(twos n) ≤ n) (h.2 n hn).2
  refine ⟨⟨(le_div_iff₀ ht).mpr (by linarith), ?_⟩,hl,
    div_le_self (by linarith [h.1]) (one_le_pow₀ (by norm_num))⟩
  intro n hn
  have hh := h.2 _ (classSet_mem h hn).2
  push_cast at hh
  rw [div_lt_iff₀ ht, ← mul_div_assoc,le_div_iff₀ ht,mul_comm (n:ℝ)]
  exact hh

theorem classSet_coeff {S : Finset ℕ} {U : ℝ} (h : freqBox S U)
    (a : ℕ → ℂ) (u : ℕ) : coeffSq (classSet S u) (classCoeff a u) ≤ coeffSq S a := by
  unfold coeffSq classSet
  rw [sum_image (classSet_inj h u)]
  refine le_trans (b := ∑ n ∈ S.filter (fun n => twos n = u), ‖a n‖^2)
    (le_of_eq (sum_congr rfl ?_)) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => sq_nonneg _))
  intro n hn
  obtain ⟨hn,he⟩ := mem_filter.mp hn
  rw [classCoeff,← he,(decompose (h.ne_zero hn)).2]

theorem twos_bound {S : Finset ℕ} {U : ℝ} (h : freqBox S U)
    {m : ℕ} (hm : 2*U < (2:ℝ)^m) {u : ℕ} (hu : u ∈ S.image twos) : u < m := by
  by_contra! e
  have he : (2:ℝ)^m ≤ 2^u := by gcongr; norm_num
  exact (not_lt_of_ge (he.trans (classSet_box h hu).2.1)) hm

theorem twos_card {S : Finset ℕ} {U : ℝ} (h : freqBox S U)
    {m : ℕ} (hm : 2*U < (2:ℝ)^m) : (S.image twos).card ≤ m := by
  rw [← card_range m]
  exact card_le_card (fun _ hn => mem_range.mpr (twos_bound h hm hn))

theorem shift_cap {X P : ℝ} {m : ℕ} (hX : 1/2 ≤ X) (hm : 1 < (2:ℝ)^m)
    (hp : 2*P < (2:ℝ)^m) : max P X < (2:ℝ)^m * X := by
  apply max_lt
  · nlinarith
  · exact lt_mul_of_one_lt_left (by linarith) hm

variable {Ω : Type*}

theorem packet_classes {S : Finset ℕ} {U : ℝ} (h : freqBox S U)
    (B : Ω → ℕ → ℂ) (a : ℕ → ℂ) (x : ℕ) (i : Ω) :
    packet B S a x i =
      ∑ u ∈ S.image twos, packet B (classSet S u) (classCoeff a u) (x+u) i := by
  unfold packet
  rw [← sum_fiberwise_of_maps_to (g := twos) (t := S.image twos)
    (fun n hn => mem_image_of_mem twos hn)]
  refine sum_congr rfl fun u _ => ?_
  rw [classSet,sum_image (classSet_inj h u)]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hn,he⟩ := mem_filter.mp hn
  rw [classCoeff,← he,pow_add,mul_assoc,(decompose (h.ne_zero hn)).2]

theorem paired_classes {S S' : Finset ℕ} {U V : ℝ} (h : freqBox S U) (h' : freqBox S' V)
    (B B' : Ω → ℕ → ℂ) (a b : ℕ → ℂ) (k : ℕ) (K : Ω → ℂ) (i : Ω) :
    paired B B' S S' a b k 0 0 K i =
      ∑ u ∈ S.image twos, ∑ v ∈ S'.image twos,
      paired B B' (classSet S u) (classSet S' v) (classCoeff a u) (classCoeff b v)
        k u v K i := by
  unfold paired
  rw [packet_classes h B a,packet_classes h' B' b,star_sum,sum_mul,mul_sum]
  simp only [Nat.zero_add,Nat.add_zero,mul_sum]

theorem cost_le {P F ρ C θ : ℝ} (hr : 0 < ρ) {k u v m : ℕ}
    (hu : u < m) (hv : v < m) :
    bilateralCost P F ρ C θ k u v ≤ bilateralCost P F ρ C θ k m m := by
  have h₁ : min u (k+v) ≤ min m (k+m) := by omega
  have h₂ : u+(k+v) ≤ m+(k+m) := by omega
  unfold bilateralCost
  gcongr

theorem classSet_mass {S : Finset ℕ} {U D P : ℝ} (h : freqBox S U) (hD : 0 ≤ D)
    (hP : 0 < P) (a : ℕ → ℂ) (u : ℕ) :
    massBound D 1 P U (classSet S u) (classCoeff a u) ≤ massBound D 1 P U S a :=
  mul_le_mul_of_nonneg_left (classSet_coeff h a u) (by positivity)

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal
end

/- Source module R3SpecFull

-/
section
open Finset MeasureTheory
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

theorem bounded_sum {μ : Measure Ω} {G : ℕ → Ω → ℂ} {Q : ℝ} {m : ℕ} {S : Finset ℕ}
    (hc : S.card ≤ m) (hQ : 0 ≤ Q)
    (hb : ∀ n ∈ S, Integrable (G n) μ ∧ (∫ i, ‖G n i‖ ∂μ) ≤ Q) :
    Integrable (fun i => ∑ n ∈ S, G n i) μ ∧ (∫ i, ‖∑ n ∈ S, G n i‖ ∂μ) ≤ m * Q := by
  have hi := integrable_finsetSum S (fun n hn => (hb n hn).1)
  have hj := fun n hn => (hb n hn).1.norm
  refine ⟨hi, (integral_mono hi.norm (integrable_finsetSum S hj)
    (fun i => norm_sum_le S (fun n => G n i))).trans ?_⟩
  rw [integral_finsetSum S hj]
  calc
    _ ≤ ∑ _ ∈ S, Q := sum_le_sum (fun n hn => (hb n hn).2)
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul];gcongr

def totalBound (W D P U V F ρ C θ : ℝ) (k m : ℕ)
    (S S' : Finset ℕ) (a b : ℕ → ℂ) : ℝ :=
  m * (m * (W * bilateralCost P F ρ C θ k m m *
    (Real.sqrt (m * massBound D 1 P U S a) * Real.sqrt (m * massBound D 1 P V S' b)) * 2))

set_option maxHeartbeats 600000 in
theorem all_frequencies {μ : ℕ → Measure Ω} {B B' : Ω → ℕ → ℂ} {t s : Ω → ℝ}
    {D U V P ρ C θ : ℝ}
    (hB : onRay B t) (hB' : onRay B' t)
    (hL : ∀ j, spectralSieve (μ j) B (2^j * D) (2^(2*j)) P U)
    (hR : ∀ j, spectralSieve (μ j) B' (2^j * D) (2^(2*j)) P V)
    (hD : 0 ≤ D) (hP : 0 < P) (hr : 0 < ρ) (hθ : 0 ≤ θ)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ θ) (ht : ∀ i, |t i| ≤ (2:ℝ)^θ + ((2:ℝ)^θ)⁻¹)
    {S S' : Finset ℕ} (hS : freqBox S U) (hS' : freqBox S' V) (a b : ℕ → ℂ)
    (k m : ℕ) (hF : P^2 ≤ 2^k*U*V)
    (hU : 2*U < (2:ℝ)^m) (hV : 2*V < (2:ℝ)^m) (hp : 2*P < (2:ℝ)^m)
    (K : Ω → ℂ) (hK : ∀ j, AEStronglyMeasurable K (μ j)) {W : ℝ} (hW : 0 ≤ W)
    (hb : ∀ j, ∀ᵐ i ∂μ j, ‖K i‖ ≤ W / (2^j)^6 * (max 1 (bessel (2^k*U*V) P C ρ))^(s i)) :
    Integrable (paired B B' S S' a b k 0 0 K) (Measure.sum μ) ∧
    (∫ i, ‖paired B B' S S' a b k 0 0 K i‖ ∂Measure.sum μ) ≤
      totalBound W D P U V (2^k*U*V) ρ C θ k m S S' a b := by
  let F := (2:ℝ)^k*U*V
  let f := fun (u v : ℕ) => paired B B' (classSet S u) (classSet S' v)
    (classCoeff a u) (classCoeff b v) k u v K
  have e : paired B B' S S' a b k 0 0 K =
      fun i => ∑ u ∈ S.image twos, ∑ v ∈ S'.image twos, f u v i :=
    funext (paired_classes hS hS' B B' a b k K)
  have h1 : 1 < (2:ℝ)^m := by linarith [hS.1]
  have hco : 0 ≤ bilateralCost P F ρ C θ k m m := bilateralCost_nonneg hr _ _ _
  rw [e]
  unfold totalBound
  apply bounded_sum (G := fun u i => ∑ v ∈ S'.image twos, f u v i)
    (twos_card hS hU) (by dsimp [F] at hco; positivity)
  intro u hu
  apply bounded_sum (G := f u) (twos_card hS' hV) (by dsimp [F] at hco; positivity)
  intro v hv
  obtain ⟨hX,_,huX⟩ := classSet_box hS hu
  obtain ⟨hY,_,hvY⟩ := classSet_box hS' hv
  have hf : (2:ℝ)^(u+(k+v)) * (U/2^u) * (V/2^v) ≤ F := by
    unfold F
    rw [pow_add,pow_add]
    exact le_of_eq (by field_simp)
  obtain ⟨hi,hj⟩ := all_blocks hB hB' hL hR hD hP hr hF hθ huX hvY
    (shift_cap hX.1 h1 hp) (shift_cap hY.1 h1 hp) hs ht hX
    (fun _ hn => (classSet_mem hS hn).1) hY (fun _ hn => (classSet_mem hS' hn).1)
    (classCoeff a u) (classCoeff b v) k u v hf K hK hW hb
  refine ⟨hi,hj.trans ?_⟩
  have hM := classSet_mass hS hD hP a u
  have hN := classSet_mass hS' hD hP b v
  have hC : bilateralCost P F ρ C θ k u v ≤ bilateralCost P F ρ C θ k m m :=
    cost_le hr (twos_bound hS hU hu) (twos_bound hS' hV hv)
  unfold F at hC hco
  gcongr

  
def eigenRays (B : Ω → ℕ → ℂ) (t : Ω → ℝ) : Prop :=
  ∀ i, ∃ (G : ℝ → ℝ → ℂ) (z : ℝ) (d : ℂ) (ε : ℤ),
    (∀ y, Continuous (G y)) ∧ (∀ y, Function.Periodic (G y) 1) ∧
    (∀ y > 0, ∀ x, weightZeroHeckeTwo G y x = (t i : ℂ) * G y x) ∧
    0 < z ∧ Odd ε ∧ ∀ n : ℕ, Odd n → ∀ x : ℕ, B i (2^x*n) = ray G z d ε (2^x*n)

omit [MeasurableSpace Ω] in
theorem eigenRays.onRay {B : Ω → ℕ → ℂ} {t : Ω → ℝ} (h : eigenRays B t) :
    onRay B t := by
  intro i n hn x
  obtain ⟨G,z,d,ε,hg,hp,he,hz,hε,hb⟩ := h i
  have h₀ := hb n hn 0
  rw [pow_zero, one_mul] at h₀
  rw [hb n hn,h₀,ray_shift G _ hg hp he hz d hε hn]

 
 
theorem full_spectral {μ : ℕ → Measure Ω} {B B' : Ω → ℕ → ℂ} {t s : Ω → ℝ}
    {D U V P ρ C θ : ℝ}
    (hB : eigenRays B t) (hB' : eigenRays B' t)
    (hL : ∀ j, spectralSieve (μ j) B (2^j * D) (2^(2*j)) P U)
    (hR : ∀ j, spectralSieve (μ j) B' (2^j * D) (2^(2*j)) P V)
    (hD : 0 ≤ D) (hP : 0 < P) (hr : 0 < ρ) (hθ : 0 ≤ θ)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ θ) (ht : ∀ i, |t i| ≤ (2:ℝ)^θ + ((2:ℝ)^θ)⁻¹)
    {S S' : Finset ℕ} (hS : freqBox S U) (hS' : freqBox S' V) (a b : ℕ → ℂ)
    (k : ℕ) (hF : P^2 ≤ 2^k/4)
    (hU : U < (2:ℝ)^k) (hV : V < (2:ℝ)^k)
    (K : Ω → ℂ) (hK : ∀ j, AEStronglyMeasurable K (μ j)) {W : ℝ} (hW : 0 ≤ W)
    (hb : ∀ j, ∀ᵐ i ∂μ j, ‖K i‖ ≤ W / (2^j)^6 * (max 1 (bessel (2^k*U*V) P C ρ))^(s i)) :
    Integrable (paired B B' S S' a b k 0 0 K) (Measure.sum μ) ∧
    ‖∫ i, paired B B' S S' a b k 0 0 K i ∂Measure.sum μ‖ ≤
      totalBound W D P U V (2^k*U*V) ρ C θ k (k+1) S S' a b := by
  have hp : 2*P < (2:ℝ)^(k+1) := by
    have h₁ : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    nlinarith [sq_nonneg (P-1/2)]
  obtain ⟨hi,hj⟩ := all_frequencies hB.onRay hB'.onRay hL hR hD hP hr hθ hs ht
    hS hS' a b k (k+1) (scale_threshold (by positivity) hS.1 hS'.1 hF)
    (by rw [pow_succ]; linarith) (by rw [pow_succ]; linarith) hp K hK hW hb
  exact ⟨hi,(norm_integral_le_integral_norm _).trans hj⟩

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal
end

/- Source module KloostermanScaling

-/
section
open Finset

namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def kloostermanSum (q : ℕ) [NeZero q] (m n : ZMod q) : ℂ :=
  ∑ u : (ZMod q)ˣ, ZMod.stdAddChar (m * (u : ZMod q) + n * (↑u⁻¹ : ZMod q))

theorem kloostermanSum_transfer_unit (q : ℕ) [NeZero q] (m n : ZMod q) (b : (ZMod q)ˣ) :
    kloostermanSum q m ((b : ZMod q) * n) = kloostermanSum q ((b : ZMod q) * m) n := by
  let term (u : (ZMod q)ˣ) := ZMod.stdAddChar (m * (u : ZMod q) + ((b : ZMod q) * n) * (↑u⁻¹ : ZMod q))
  calc
    _ = ∑ u : (ZMod q)ˣ, term (Equiv.mulLeft b u) := (Equiv.sum_comp (Equiv.mulLeft b) term).symm
    _ = _ := by
      unfold kloostermanSum
      apply sum_congr rfl
      intro u _
      change ZMod.stdAddChar (m * (↑(b * u) : ZMod q) + ((b : ZMod q) * n) * (↑(b * u)⁻¹ : ZMod q)) = _
      simp only [Units.val_mul, mul_inv_rev]
      have hb : (b : ZMod q) * (↑b⁻¹ : ZMod q) = 1 := b.val_inv
      congr 1
      calc
        _ = (↑b : ZMod q) * m * ↑u + n * ↑u⁻¹ * ((↑b : ZMod q) * ↑b⁻¹) := by ring
        _ = _ := by rw [hb, mul_one]

 
 
theorem kloostermanSum_transfer_two_pow {q k j : ℕ} [NeZero q] (hq : Odd q) (hj : j ≤ k)
    (m n : ZMod q) :
    kloostermanSum q m ((2 : ZMod q) ^ k * n) =
      kloostermanSum q ((2 : ZMod q) ^ j * m) ((2 : ZMod q) ^ (k - j) * n) := by
  have hcop : Nat.Coprime (2 ^ j) q := (Nat.coprime_two_left.mpr hq).pow_left j
  let b := ZMod.unitOfCoprime (2 ^ j) hcop
  have hb : (b : ZMod q) = (2 : ZMod q) ^ j := by simp [b, ZMod.coe_unitOfCoprime]
  calc
    _ = kloostermanSum q m ((2 : ZMod q) ^ j * ((2 : ZMod q) ^ (k - j) * n)) := by
      rw [← mul_assoc, ← pow_add, show j + (k - j) = k by omega]
    _ = _ := by
      simpa only [hb] using kloostermanSum_transfer_unit q m ((2 : ZMod q) ^ (k - j) * n) b

 
 
def kloostermanDualFiber (q B : ℕ) [NeZero q] (x y : ZMod q) : Finset (ZMod q)ˣ :=
  univ.filter (fun u => (B : ZMod q) * (u : ZMod q) = x ∧ (B : ZMod q) * (↑u⁻¹ : ZMod q) = y)

theorem kloostermanDualFiber_mul {q B : ℕ} [NeZero q] {x y : ZMod q} {u : (ZMod q)ˣ}
    (hu : u ∈ kloostermanDualFiber q B x y) : x * y = (B : ZMod q) ^ 2 := by
  obtain ⟨h₁, h₂⟩ := (mem_filter.mp hu).2
  rw [← h₁, ← h₂]
  calc
    _ = (B : ZMod q) ^ 2 * ((u : ZMod q) * (↑u⁻¹ : ZMod q)) := by ring
    _ = _ := by rw [show (u : ZMod q) * (↑u⁻¹ : ZMod q) = 1 from u.val_inv, mul_one]

theorem kloostermanDualFiber_card_le (q B : ℕ) [NeZero q] (x y : ZMod q) :
    (kloostermanDualFiber q B x y).card ≤ q.gcd B := by
  let d := q.gcd B
  have hq : 0 < q := NeZero.pos _
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hq
  have hdiv : d ∣ q := Nat.gcd_dvd_left _ _
  have hp : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq hdiv) hd
  change _ ≤ d
  rw [← Finset.card_range d]
  apply Finset.card_le_card_of_injOn (fun u : (ZMod q)ˣ => (u : ZMod q).val / (q / d))
  · intro u _
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [Nat.mul_comm, Nat.div_mul_cancel hdiv]
    exact (u : ZMod q).val_lt
  · intro u hu v hv hquot
    change (u : ZMod q).val / (q / d) = (v : ZMod q).val / (q / d) at hquot
    have h₁ := (mem_filter.mp hu).2.1.trans (mem_filter.mp hv).2.1.symm
    have hc : B * (u : ZMod q).val ≡ B * (v : ZMod q).val [MOD q] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using h₁
    have hr : (u : ZMod q).val % (q / d) = (v : ZMod q).val % (q / d) := hc.cancel_left_div_gcd hq
    have he : (u : ZMod q).val = (v : ZMod q).val := by
      rw [← Nat.mod_add_div (u : ZMod q).val (q / d), hr, hquot, Nat.mod_add_div]
    exact Units.ext (ZMod.val_injective q he)

theorem gcd_two_pow_mul_odd_le (c j o : ℕ) (hc : 0 < c) (ho : Odd o) :
    ((2 * c) * o).gcd (2 ^ j) ≤ 2 * c := by
  let d := ((2 * c) * o).gcd (2 ^ j)
  have hd : d ∣ 2 ^ j := Nat.gcd_dvd_right _ _
  have hcop : d.Coprime o := ((Nat.coprime_two_left.mpr ho).pow_left j).coprime_dvd_left hd
  have hdc : d ∣ 2 * c := hcop.dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _)
  exact Nat.le_of_dvd (by omega) hdc

 

 
theorem kloostermanDualFiber_shifted_dvd {q B : ℕ} [NeZero (2 * q)] (x y : ℤ)
    {u : (ZMod (2 * q))ˣ}
    (hu : u ∈ kloostermanDualFiber (2 * q) B ((x : ZMod (2 * q)) + q) ((y : ZMod (2 * q)) - q)) :
    (q : ℤ) ∣ x * y - (B : ℤ) ^ 2 := by
  let reduce := ZMod.castHom (show q ∣ 2 * q from ⟨2, by omega⟩) (ZMod q)
  have hcast := congrArg reduce (kloostermanDualFiber_mul hu)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  simpa only [map_mul, map_add, map_sub, map_intCast, map_natCast, map_pow,
    ZMod.natCast_self, add_zero, sub_zero, sub_eq_zero] using hcast

 
 
theorem sum_kloosterman_fourier (q B : ℕ) [NeZero q] (x y : ZMod q) :
    (∑ i : ZMod q, ∑ j : ZMod q,
      kloostermanSum q ((B : ZMod q) * i) ((B : ZMod q) * j) * ZMod.stdAddChar (-(i * x + j * y))) =
    (q : ℂ) ^ 2 * ((kloostermanDualFiber q B x y).card : ℂ) := by
  let F (u : (ZMod q)ˣ) (i : ZMod q) := ZMod.stdAddChar (i * ((B : ZMod q) * (u : ZMod q) - x))
  let G (u : (ZMod q)ˣ) (j : ZMod q) := ZMod.stdAddChar (j * ((B : ZMod q) * (↑u⁻¹ : ZMod q) - y))
  have hsplit (i j : ZMod q) :
      kloostermanSum q ((B : ZMod q) * i) ((B : ZMod q) * j) * ZMod.stdAddChar (-(i * x + j * y)) =
        ∑ u : (ZMod q)ˣ, F u i * G u j := by
    unfold kloostermanSum
    rw [sum_mul]
    apply sum_congr rfl
    intro u _
    simp only [F, G, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp only [hsplit]
  calc
    _ = ∑ i : ZMod q, ∑ u : (ZMod q)ˣ, ∑ j : ZMod q, F u i * G u j :=
      sum_congr rfl (fun _ _ => sum_comm)
    _ = ∑ u : (ZMod q)ˣ, ∑ i : ZMod q, ∑ j : ZMod q, F u i * G u j := sum_comm
    _ = ∑ u : (ZMod q)ˣ, (∑ i : ZMod q, F u i) * ∑ j : ZMod q, G u j := by
      apply sum_congr rfl
      intro u _
      rw [sum_mul]
      exact sum_congr rfl (fun i _ => (mul_sum _ _ _).symm)
    _ = _ := by
      classical
      have hsingle (u : (ZMod q)ˣ) : (∑ i : ZMod q, F u i) * (∑ j : ZMod q, G u j) =
          if (B : ZMod q) * (u : ZMod q) = x ∧ (B : ZMod q) * (↑u⁻¹ : ZMod q) = y
          then (q : ℂ) ^ 2 else 0 := by
        simp only [F, G, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card, sub_eq_zero]
        split <;> split <;> simp_all [pow_two]
      simp_rw [hsingle]
      rw [← sum_filter]
      simp [kloostermanDualFiber, nsmul_eq_mul, pow_two, mul_comm]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module CrossCuspArithmetic

-/
section
open Finset

namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

 
 
structure CrossCuspCell (r s c : ℕ) where
  top : ℤ
  upperRight : ℤ
  bottom : ℤ
  det : top * bottom - upperRight * (s * c : ℕ) = 1
  bottom_congr : bottom ≡ (c : ℤ) [ZMOD ↑r]

theorem CrossCuspCell.ext {r s c : ℕ} {x y : CrossCuspCell r s c}
    (h1 : x.top = y.top) (h2 : x.upperRight = y.upperRight) (h3 : x.bottom = y.bottom) : x = y := by
  cases x
  cases y
  cases h1
  cases h2
  cases h3
  rfl

theorem crossCuspCell_iff_level_matrix {r s c : ℕ} (A B D : ℤ) :
    (A * D - B * (s * c : ℕ) = 1 ∧ D ≡ (c : ℤ) [ZMOD ↑r]) ↔
      ∃ a k : ℤ, A = a + B * s ∧ (c : ℤ) = r * k + D ∧ a * D - B * ((r * s : ℕ) * k) = 1 := by
  simp only [Int.modEq_iff_dvd, Nat.cast_mul]
  constructor
  · rintro ⟨hdet, k, hk⟩
    refine ⟨A - B * s, k, by ring, by linarith, ?_⟩
    linear_combination hdet + (B * (s : ℤ)) * hk
  · rintro ⟨a, k, rfl, hk, hdet⟩
    refine ⟨?_, k, by linarith⟩
    linear_combination hdet - (B * (s : ℤ)) * hk

  
theorem CrossCuspCell.coprime_width {r s c : ℕ} (x : CrossCuspCell r s c) : r.Coprime c := by
  suffices h : IsCoprime (r : ℤ) (c : ℤ) by simpa using Int.isCoprime_iff_nat_coprime.mp h
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp x.bottom_congr
  refine ⟨-x.top * k, x.top - x.upperRight * s, ?_⟩
  have hdet := x.det
  push_cast at hdet ⊢
  linear_combination hdet + x.top * hk

private theorem exists_crossCuspLift {r s c : ℕ} (x : CrossCuspCell r s c) {p : ℤ}
    (hp : p * (s : ℤ) ≡ 1 [ZMOD ↑r]) : ∃ v : ℤ, x.bottom = r * v + p * (s * c : ℕ) := by
  have hc := hp.mul_right (c : ℤ)
  have h := x.bottom_congr.trans (by simpa only [one_mul, mul_assoc, Nat.cast_mul] using hc.symm)
  obtain ⟨v, hv⟩ := Int.modEq_iff_dvd.mp h
  simp only [Nat.cast_mul]
  exact ⟨-v, by linear_combination -hv⟩

private theorem crossCuspLift_mul {r s c : ℕ} [NeZero (s * c)] (x : CrossCuspCell r s c) {v p : ℤ}
    (h : x.bottom = r * v + p * (s * c : ℕ)) :
    ((r : ZMod (s * c)) * (x.top : ZMod (s * c))) * (v : ZMod (s * c)) = 1 := by
  have hcast := congrArg (Int.cast : ℤ → ZMod (s * c)) x.det
  rw [h] at hcast
  simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_natCast, ZMod.natCast_self,
    mul_zero, add_zero, sub_zero] at hcast
  linear_combination hcast

  
theorem CrossCuspCell.phase_split {r s c : ℕ} [NeZero (s * c)] (hr : 0 < r)
    (x : CrossCuspCell r s c) {p : ℤ} (hp : p * (s : ℤ) ≡ 1 [ZMOD ↑r]) (m n : ℤ) :
    ∃ v : ℤ,
      ((r : ZMod (s * c)) * (x.top : ZMod (s * c))) * (v : ZMod (s * c)) = 1 ∧
      (m : ℝ) * x.top / (s * c : ℕ) + (n : ℝ) * x.bottom / (r * (s * c : ℕ) : ℕ) =
        ((m : ℝ) * x.top + (n : ℝ) * v) / (s * c : ℕ) + (n : ℝ) * p / r := by
  obtain ⟨v, hv⟩ := exists_crossCuspLift x hp
  refine ⟨v, crossCuspLift_mul x hv, ?_⟩
  have hsc : ((s * c : ℕ) : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (s * c)
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [hv, Nat.cast_mul r (s * c)]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
  field_simp [hr', hsc]
  ring

 
 
theorem exists_crossCuspCell_of_unit {r s c : ℕ} [NeZero (s * c)]
    (hrc : r.Coprime (s * c)) {p : ℤ} (hp : p * (s : ℤ) ≡ 1 [ZMOD ↑r])
    (u : (ZMod (s * c))ˣ) : ∃ x : CrossCuspCell r s c,
      (r : ZMod (s * c)) * (x.top : ZMod (s * c)) = (u : ZMod (s * c)) := by
  let R := ZMod.unitOfCoprime r hrc
  let A : ℤ := ((↑(R⁻¹ * u) : ZMod (s * c)).val : ℕ)
  let v : ℤ := ((↑u⁻¹ : ZMod (s * c)).val : ℕ)
  let D : ℤ := r * v + p * (s * c : ℕ)
  have hAu : (r : ZMod (s * c)) * (A : ZMod (s * c)) = (u : ZMod (s * c)) := by
    dsimp only [A]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime r hrc]
    change (↑R : ZMod (s * c)) * ↑(R⁻¹ * u) = _
    rw [← Units.val_mul, ← mul_assoc, mul_inv_cancel, one_mul]
  have hAD : (A : ZMod (s * c)) * (D : ZMod (s * c)) = 1 := by
    simp only [D, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, add_zero,
      v, ZMod.natCast_zmod_val]
    rw [mul_left_comm, ← mul_assoc, hAu, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hdiv : ((s * c : ℕ) : ℤ) ∣ A * D - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_one, hAD, sub_self]
  obtain ⟨B, hB⟩ := hdiv
  have hD : D ≡ (c : ℤ) [ZMOD ↑r] := by
    have hzero : (r : ℤ) * v ≡ 0 [ZMOD ↑r] := Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    simpa only [D, Nat.cast_mul, mul_assoc, zero_add, one_mul] using hzero.add (hp.mul_right (c : ℤ))
  exact ⟨⟨A, B, D, by linear_combination hB, hD⟩, hAu⟩

 
 
theorem crossCuspCell_same_label_iff {r s c : ℕ} [NeZero (s * c)]
    (hrc : r.Coprime (s * c)) (x y : CrossCuspCell r s c) :
    (r : ZMod (s * c)) * (x.top : ZMod (s * c)) = (r : ZMod (s * c)) * (y.top : ZMod (s * c)) ↔
      (x.top ≡ y.top [ZMOD ↑(s * c)]) ∧ (x.bottom ≡ y.bottom [ZMOD ↑(r * (s * c))]) := by
  rw [← ZMod.intCast_eq_intCast_iff x.top y.top (s * c)]
  constructor
  · intro h
    let R := ZMod.unitOfCoprime r hrc
    rw [← ZMod.coe_unitOfCoprime r hrc] at h
    have htop : (x.top : ZMod (s * c)) = (y.top : ZMod (s * c)) := by
      have h' := congrArg ((↑R⁻¹ : ZMod (s * c)) * ·) h
      simpa only [R, ← mul_assoc, Units.inv_mul, Units.val_one, one_mul] using h'
    refine ⟨htop, ?_⟩
    have det_cast (z : CrossCuspCell r s c) :
        (z.top : ZMod (s * c)) * (z.bottom : ZMod (s * c)) = 1 := by
      simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one, ZMod.natCast_self,
        mul_zero, sub_zero] using congrArg (Int.cast : ℤ → ZMod (s * c)) z.det
    have hxb := det_cast x
    have hyb := det_cast y
    have hbot : (x.bottom : ZMod (s * c)) = (y.bottom : ZMod (s * c)) := by
      linear_combination (y.bottom : ZMod (s * c)) * hxb - (x.bottom : ZMod (s * c)) * hyb -
        (x.bottom : ZMod (s * c)) * (y.bottom : ZMod (s * c)) * htop
    have hrc' : (r : ℤ).natAbs.Coprime ((s * c : ℕ) : ℤ).natAbs := by
      simpa only [Int.natAbs_natCast] using hrc
    rw [Nat.cast_mul r (s * c), ← Int.modEq_and_modEq_iff_modEq_mul hrc']
    exact ⟨x.bottom_congr.trans y.bottom_congr.symm, (ZMod.intCast_eq_intCast_iff _ _ _).mp hbot⟩
  · exact fun h => congrArg ((r : ZMod (s * c)) * ·) h.1

 
 
def CrossCuspCell.translate {r s c : ℕ} (x : CrossCuspCell r s c) (l t : ℤ) : CrossCuspCell r s c where
  top := x.top + l * (s * c : ℕ)
  upperRight := x.upperRight + l * x.bottom + (r * t) * (x.top + l * (s * c : ℕ))
  bottom := x.bottom + (r * t) * (s * c : ℕ)
  det := by linear_combination x.det
  bottom_congr := by
    refine (Int.modEq_iff_dvd.mpr ⟨-t * (s * c : ℕ), ?_⟩ :
      x.bottom + (r * t) * (s * c : ℕ) ≡ x.bottom [ZMOD ↑r]).trans x.bottom_congr
    ring

theorem crossCuspCell_same_label_iff_exists_translate {r s c : ℕ} [NeZero (s * c)]
    (hrc : r.Coprime (s * c)) (x y : CrossCuspCell r s c) :
    (r : ZMod (s * c)) * (x.top : ZMod (s * c)) = (r : ZMod (s * c)) * (y.top : ZMod (s * c)) ↔
      ∃ l t : ℤ, x.translate l t = y := by
  rw [crossCuspCell_same_label_iff hrc]
  constructor
  · rintro ⟨htop, hbottom⟩
    obtain ⟨l, hl⟩ := htop.dvd
    obtain ⟨t, ht⟩ := hbottom.dvd
    let z := x.translate l t
    have hzt : z.top = y.top := by dsimp only [z, CrossCuspCell.translate]; linear_combination -hl
    have hzb : z.bottom = y.bottom := by
      dsimp only [z, CrossCuspCell.translate]
      rw [Nat.cast_mul r (s * c)] at ht
      linear_combination -ht
    have hzr : z.upperRight = y.upperRight := by
      have hz := z.det
      rw [hzt, hzb] at hz
      apply mul_right_cancel₀ (show ((s * c : ℕ) : ℤ) ≠ 0 by exact_mod_cast NeZero.ne (s * c))
      linear_combination y.det - hz
    exact ⟨l, t, CrossCuspCell.ext hzt hzr hzb⟩
  · rintro ⟨l, t, rfl⟩
    exact ⟨Int.modEq_iff_dvd.mpr ⟨l, by dsimp only [CrossCuspCell.translate]; ring⟩,
      Int.modEq_iff_dvd.mpr ⟨t, by dsimp only [CrossCuspCell.translate]; push_cast; ring⟩⟩

  
def crossCuspExp (t : ℝ) : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I * t)

private theorem crossCuspExp_add (a b : ℝ) : crossCuspExp (a + b) = crossCuspExp b * crossCuspExp a := by
  unfold crossCuspExp
  rw [← Complex.exp_add, Complex.ofReal_add]
  congr 1
  ring

private theorem stdAddChar_intCast_eq_crossCuspExp (d : ℕ) [NeZero d] (j : ℤ) :
    ZMod.stdAddChar (j : ZMod d) = crossCuspExp ((j : ℝ) / d) := by
  rw [ZMod.stdAddChar_coe, crossCuspExp, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast]
  congr 1
  ring

  
def CrossCuspCell.geometricPhase {r s c : ℕ} (x : CrossCuspCell r s c) (m n : ℤ) : ℂ :=
  crossCuspExp ((m : ℝ) * x.top / (s * c : ℕ) + (n : ℝ) * x.bottom / (r * (s * c : ℕ) : ℕ))

 

 
theorem sum_crossCuspCell_phase {r s c : ℕ} [NeZero (s * c)] (hr : 0 < r)
    (hrc : r.Coprime (s * c)) {p : ℤ} (hp : p * (s : ℤ) ≡ 1 [ZMOD ↑r]) (m n : ℤ)
    (cell : (ZMod (s * c))ˣ → CrossCuspCell r s c)
    (hcell : ∀ u, (r : ZMod (s * c)) * ((cell u).top : ZMod (s * c)) = (u : ZMod (s * c))) :
    (∑ u, (cell u).geometricPhase m n) = crossCuspExp ((n : ℝ) * p / r) *
        kloostermanSum (s * c) ((↑(ZMod.unitOfCoprime r hrc)⁻¹ : ZMod (s * c)) * m) n := by
  let R := ZMod.unitOfCoprime r hrc
  rw [kloostermanSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  obtain ⟨v, hv, hphase⟩ := (cell u).phase_split hr hp m n
  rw [hcell u] at hv
  have htop : ((cell u).top : ZMod (s * c)) = (↑R⁻¹ : ZMod (s * c)) * (u : ZMod (s * c)) := by
    have h := congrArg ((↑R⁻¹ : ZMod (s * c)) * ·) (hcell u)
    rw [← ZMod.coe_unitOfCoprime r hrc] at h
    simpa only [R, ← mul_assoc, Units.inv_mul, Units.val_one, one_mul] using h
  have hdu : (v : ZMod (s * c)) = (↑u⁻¹ : ZMod (s * c)) := by
    calc
      _ = ((↑u⁻¹ : ZMod (s * c)) * ↑u) * (v : ZMod (s * c)) := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      _ = _ := by rw [mul_assoc, hv, mul_one]
  have hZ : ((↑R⁻¹ : ZMod (s * c)) * (m : ZMod (s * c))) * (u : ZMod (s * c)) +
      (n : ZMod (s * c)) * (↑u⁻¹ : ZMod (s * c)) =
        ((m * (cell u).top + n * v : ℤ) : ZMod (s * c)) := by
    simp only [Int.cast_add, Int.cast_mul, htop, hdu]
    ring
  unfold CrossCuspCell.geometricPhase
  rw [hphase, crossCuspExp_add]
  have hchar := stdAddChar_intCast_eq_crossCuspExp (s * c) (m * (cell u).top + n * v)
  rw [← hZ] at hchar
  rw [hchar]
  push_cast
  rfl

theorem exists_crossCuspCell_system {r s c : ℕ} [NeZero (s * c)] (hrs : r.Coprime s) (hrc : r.Coprime c) :
    ∃ p : ℤ, p * (s : ℤ) ≡ 1 [ZMOD ↑r] ∧
      ∃ cell : (ZMod (s * c))ˣ → CrossCuspCell r s c,
        ∀ u, (r : ZMod (s * c)) * ((cell u).top : ZMod (s * c)) = (u : ZMod (s * c)) := by
  have h : IsCoprime (s : ℤ) (r : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hrs.symm)
  obtain ⟨p, w, hpw⟩ := h
  have hp : p * (s : ℤ) ≡ 1 [ZMOD ↑r] := Int.modEq_iff_dvd.mpr ⟨w, by linear_combination -hpw⟩
  choose cell hcell using fun u => exists_crossCuspCell_of_unit (hrs.mul_right hrc) hp u
  exact ⟨p, hp, cell, hcell⟩

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3SpecTrace

-/
section
open Finset MeasureTheory
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section

def geomTerm (r s c : ℕ) (ε : ℤ) (Φ : ℝ → ℂ) (m n : ℕ) : ℂ :=
  if h : r.Coprime (s*c) ∧ s*c ≠ 0 then
    letI : NeZero (s*c) := ⟨h.2⟩
    let q := (s*c:ℕ) * Real.sqrt r
    Φ (4*Real.pi*Real.sqrt ((m:ℝ)*n)/q) *
      kloostermanSum (s*c) m
        ((↑(ZMod.unitOfCoprime r h.1)⁻¹ : ZMod (s*c)) * ((ε:ZMod (s*c))*n)) / q
  else 0

def geom (r s : ℕ) (ε : ℤ) (Φ : ℝ → ℂ) (m n : ℕ) : ℂ :=
  ∑' c : ℕ, geomTerm r s c ε Φ m n

 
 
theorem matrix_phase_to_geom {r s c : ℕ} [NeZero (s * c)] (hr : 0 < r)
    (hrc : r.Coprime (s * c)) {p : ℤ} (hp : p * (s : ℤ) ≡ 1 [ZMOD ↑r]) (m n : ℤ)
    (cell : (ZMod (s * c))ˣ → CrossCuspCell r s c)
    (hcell : ∀ u, (r : ZMod (s * c)) * ((cell u).top : ZMod (s * c)) = (u : ZMod (s * c))) :
    crossCuspExp (-((n : ℝ) * p / r)) * (∑ u, (cell u).geometricPhase m n) =
      kloostermanSum (s * c) m ((↑(ZMod.unitOfCoprime r hrc)⁻¹ : ZMod (s * c)) * n) := by
  rw [sum_crossCuspCell_phase hr hrc hp m n cell hcell,← mul_assoc,
    kloostermanSum_transfer_unit]
  unfold crossCuspExp
  rw [← Complex.exp_add, Complex.ofReal_neg, mul_neg,neg_add_cancel,Complex.exp_zero,one_mul]

variable {Ω : Type*} [MeasurableSpace Ω]

def atom (B B' : Ω → ℕ → ℂ) (K : Ω → ℂ) (m n : ℕ) (i : Ω) : ℂ :=
  K i * (B i m * star (B' i n))

omit [MeasurableSpace Ω] in
theorem pair_atom (B B' : Ω → ℕ → ℂ) (K : Ω → ℂ) (m n k : ℕ) :
    paired B B' {m} {n} (fun _ => 1) (fun _ => 1) k 0 0 K = atom B B' K m (2^k*n) := by
  funext i
  simp [paired,packet,atom]

theorem integrate_paired {μ : Measure Ω} {B B' : Ω → ℕ → ℂ} {S S' : Finset ℕ}
    {K : Ω → ℂ} (a b : ℕ → ℂ) (k : ℕ)
    (hi : ∀ m ∈ S, ∀ n ∈ S', Integrable (atom B B' K m (2^k*n)) μ) :
    (∫ i, paired B B' S S' a b k 0 0 K i ∂μ) =
      ∑ m ∈ S, ∑ n ∈ S', a m * star (b n) * (∫ i, atom B B' K m (2^k*n) i ∂μ) := by
  let f := fun m n i => a m * star (b n) * atom B B' K m (2^k*n) i
  have he (i : Ω) : paired B B' S S' a b k 0 0 K i =
      ∑ m ∈ S, ∑ n ∈ S', f m n i := by
    simp only [paired,packet,Nat.add_zero,pow_zero,one_mul,star_sum,sum_mul,mul_sum,star_mul,f,atom]
    rw [sum_comm]
    exact sum_congr rfl fun m _ => sum_congr rfl fun n _ => by ring
  have hj : ∀ m ∈ S, ∀ n ∈ S', Integrable (f m n) μ :=
    fun m hm n hn => (hi m hm n hn).const_mul _
  simp_rw [he]
  rw [integral_finsetSum S (fun m hm => integrable_finsetSum S' (hj m hm))]
  apply sum_congr rfl
  intro m hm
  rw [integral_finsetSum S' (hj m hm)]
  exact sum_congr rfl fun n _ => integral_const_mul _ _

 
 
theorem separated_geometric {μ : ℕ → Measure Ω} {B B' : Ω → ℕ → ℂ} {t s : Ω → ℝ}
    {D U V C θ : ℝ} {r σ : ℕ} (ε : ℤ) (Φ : ℝ → ℂ)
    (hB : onRay B t) (hB' : onRay B' t)
    (hL : ∀ j, spectralSieve (μ j) B (2^j * D) (2^(2*j)) (r*σ:ℕ) U)
    (hR : ∀ j, spectralSieve (μ j) B' (2^j * D) (2^(2*j)) (r*σ:ℕ) V)
    (hD : 0 ≤ D) (hP : 0 < (r*σ:ℕ)) (hθ : 0 ≤ θ)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ θ) (ht : ∀ i, |t i| ≤ (2:ℝ)^θ + ((2:ℝ)^θ)⁻¹)
    {S S' : Finset ℕ} (hS : freqBox S U) (hS' : freqBox S' V) (a b : ℕ → ℂ)
    (k : ℕ) (hF : ((r*σ:ℕ):ℝ)^2 ≤ 2^k/4) (hU : U < (2:ℝ)^k) (hV : V < (2:ℝ)^k)
    (K : Ω → ℂ) (hK : ∀ j, AEStronglyMeasurable K (μ j)) {W : ℝ} (hW : 0 ≤ W)
    (hb : ∀ j, ∀ᵐ i ∂μ j, ‖K i‖ ≤ W / (2^j)^6 *
      (max 1 (bessel (2^k*U*V) (r*σ:ℕ) C r))^(s i))
    (htrace : ∀ m ∈ S, ∀ n ∈ S', geom r σ ε Φ m (2^k*n) =
       ∫ i, atom B B' K m (2^k*n) i ∂Measure.sum μ) :
    ‖∑ m ∈ S, ∑ n ∈ S', a m * star (b n) * geom r σ ε Φ m (2^k*n)‖ ≤
      totalBound W D (r*σ:ℕ) U V (2^k*U*V) r C θ k (k+1) S S' a b := by
  have hr : (0:ℝ) < r := by exact_mod_cast (Nat.pos_of_mul_pos_right hP)
  have hp : 2*((r*σ:ℕ):ℝ) < (2:ℝ)^(k+1) := by
    have h₁ : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    nlinarith [sq_nonneg (((r*σ:ℕ):ℝ)-1/2)]
  have h (I J : Finset ℕ) (hI : freqBox I U) (hJ : freqBox J V) (c d : ℕ → ℂ) :=
    all_frequencies hB hB' hL hR hD (by exact_mod_cast hP) hr hθ hs ht
      hI hJ c d k (k+1) (scale_threshold (by positivity) hI.1 hJ.1 hF)
      (by rw [pow_succ]; linarith) (by rw [pow_succ]; linarith) hp K hK hW hb
  have hi : ∀ m ∈ S, ∀ n ∈ S', Integrable (atom B B' K m (2^k*n)) (Measure.sum μ) := by
    intro m hm n hn
    rw [← pair_atom]
    exact (h {m} {n} ⟨hS.1,by simpa using hS.2 m hm⟩ ⟨hS'.1,by simpa using hS'.2 n hn⟩ _ _).1
  refine le_trans (b := ‖∫ i, paired B B' S S' a b k 0 0 K i ∂Measure.sum μ‖) ?_
    ((norm_integral_le_integral_norm _).trans (h S S' hS hS' a b).2)
  rw [integrate_paired a b k hi]
  exact le_of_eq (congrArg norm (sum_congr rfl fun m hm =>
    sum_congr rfl fun n hn => by rw [htrace m hm n hn]))

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal
end

/- Source module R3SpecCost

-/
section
open Finset MeasureTheory
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section

def coefficientFactor (D P U V F ρ C θ : ℝ) (k m : ℕ) (S S' : Finset ℕ)
    (a b : ℕ → ℂ) : ℝ :=
  8 * (m:ℝ)^3 * (m+1 : ℝ) * ((m:ℝ) + (k + (m:ℝ)) + 1) *
    (4 * max (F/P^2) (C^2/ρ))^θ * D *
    (Real.sqrt (1 + max P U / P) * Real.sqrt (1 + max P V / P)) *
    (Real.sqrt (coeffSq S a) * Real.sqrt (coeffSq S' b))

theorem coefficientFactor_nonneg {D P U V F ρ C θ : ℝ} (hD : 0 ≤ D) (hr : 0 < ρ)
    (k m : ℕ) (S S' : Finset ℕ) (a b : ℕ → ℂ) :
    0 ≤ coefficientFactor D P U V F ρ C θ k m S S' a b := by
  unfold coefficientFactor
  positivity

theorem totalBound_exact {D P : ℝ} (hD : 0 ≤ D) (hP : 0 < P)
    (W U V F ρ C θ : ℝ) (k m : ℕ) (S S' : Finset ℕ) (a b : ℕ → ℂ) :
    totalBound W D P U V F ρ C θ k m S S' a b =
      W * coefficientFactor D P U V F ρ C θ k m S S' a b := by
  have hs (T : Finset ℕ) (c : ℕ → ℂ) (X : ℝ) :
      Real.sqrt (m * massBound D 1 P X T c) =
      Real.sqrt m * (Real.sqrt D * Real.sqrt (1 + max P X / P) * Real.sqrt (coeffSq T c)) := by
    unfold massBound
    rw [one_pow,Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),
      Real.sqrt_mul hD]
  unfold totalBound coefficientFactor bilateralCost
  rw [hs,hs,min_eq_left (by omega : m ≤ k+m)]
  push_cast
  have hrm : Real.sqrt m ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg m)
  have hrd : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD
  ring_nf
  simp only [hrm,hrd]
  ring

theorem polynomial_factor (k : ℕ) :
    8 * ((k+1:ℕ):ℝ)^3 * (((k+1:ℕ):ℝ)+1) *
      (((k+1:ℕ):ℝ) + ((k:ℝ) + ((k+1:ℕ):ℝ)) + 1) ≤ 48 * ((k:ℝ)+1)^5 := by
  push_cast
  have h : 0 ≤ (k:ℝ) * ((k:ℝ)+1)^4 := by positivity
  linarith only [h]

theorem coeffSq_preserved {S : Finset ℕ} {a a' : ℕ → ℂ}
    (h : ∀ n ∈ S, ‖a' n‖ = ‖a n‖) : coeffSq S a' = coeffSq S a :=
  sum_congr rfl fun n hn => by rw [h n hn]

theorem coefficientFactor_preserved {S S' : Finset ℕ} {a a' b b' : ℕ → ℂ}
    (h : ∀ n ∈ S, ‖a' n‖ = ‖a n‖) (h' : ∀ n ∈ S', ‖b' n‖ = ‖b n‖)
    (D P U V F ρ C θ : ℝ) (k m : ℕ) :
    coefficientFactor D P U V F ρ C θ k m S S' a' b' =
      coefficientFactor D P U V F ρ C θ k m S S' a b := by
  unfold coefficientFactor
  rw [coeffSq_preserved h,coeffSq_preserved h']

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal
end

/- Source module R3SpecFourier

-/
section
open Finset MeasureTheory
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

set_option maxHeartbeats 700000 in
theorem fourier_geometric {ν : Measure Ξ} {μ : ℕ → Measure Ω}
    {B B' : Ω → ℕ → ℂ} {t s : Ω → ℝ}
    {D U V C θ : ℝ} {r σ : ℕ} (ε : ℤ) (Φ : Ξ → ℝ → ℂ)
    (hB : onRay B t) (hB' : onRay B' t)
    (hL : ∀ j, spectralSieve (μ j) B (2^j * D) (2^(2*j)) (r*σ:ℕ) U)
    (hR : ∀ j, spectralSieve (μ j) B' (2^j * D) (2^(2*j)) (r*σ:ℕ) V)
    (hD : 0 ≤ D) (hP : 0 < (r*σ:ℕ)) (hθ : 0 ≤ θ)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ θ) (ht : ∀ i, |t i| ≤ (2:ℝ)^θ + ((2:ℝ)^θ)⁻¹)
    {S S' : Finset ℕ} (hS : freqBox S U) (hS' : freqBox S' V) (a b : ℕ → ℂ)
    (k : ℕ) (hF : ((r*σ:ℕ):ℝ)^2 ≤ 2^k/4) (hU : U < (2:ℝ)^k) (hV : V < (2:ℝ)^k)
    (K : Ξ → Ω → ℂ) (hK : ∀ ξ j, AEStronglyMeasurable (K ξ) (μ j))
    {W : Ξ → ℝ} (hW : ∀ ξ, 0 ≤ W ξ) (hiW : Integrable W ν)
    (hb : ∀ ξ j, ∀ᵐ i ∂μ j, ‖K ξ i‖ ≤ W ξ / (2^j)^6 *
      (max 1 (bessel (2^k*U*V) (r*σ:ℕ) C r))^(s i))
    (htrace : ∀ ξ, ∀ m ∈ S, ∀ n ∈ S', geom r σ ε (Φ ξ) m (2^k*n) =
       ∫ i, atom B B' (K ξ) m (2^k*n) i ∂Measure.sum μ)
    (p q : Ξ → ℕ → ℂ) (hp : ∀ ξ, ∀ n ∈ S, ‖p ξ n‖ = 1) (hq : ∀ ξ, ∀ n ∈ S', ‖q ξ n‖ = 1)
    (L : ℕ → ℕ → ℂ)
    (hsep : ∀ m ∈ S, ∀ n ∈ S',
      Integrable (fun ξ => p ξ m * star (q ξ n) * geom r σ ε (Φ ξ) m (2^k*n)) ν ∧
      L m n = ∫ ξ, p ξ m * star (q ξ n) * geom r σ ε (Φ ξ) m (2^k*n) ∂ν) :
    ‖∑ m ∈ S, ∑ n ∈ S', a m * star (b n) * L m n‖ ≤
      (∫ ξ, W ξ ∂ν) * coefficientFactor D (r*σ:ℕ) U V (2^k*U*V) r C θ k (k+1) S S' a b := by
  let f := fun m n ξ => a m * star (b n) *
    (p ξ m * star (q ξ n) * geom r σ ε (Φ ξ) m (2^k*n))
  let A := coefficientFactor D (r*σ:ℕ) U V (2^k*U*V) r C θ k (k+1) S S' a b
  have hi (m : ℕ) (hm : m ∈ S) (n : ℕ) (hn : n ∈ S') : Integrable (f m n) ν :=
    (hsep m hm n hn).1.const_mul _
  have hj (m : ℕ) (hm : m ∈ S) := integrable_finsetSum S' (hi m hm)
  have he : (∑ m ∈ S, ∑ n ∈ S', a m * star (b n) * L m n) =
      ∫ ξ, ∑ m ∈ S, ∑ n ∈ S', f m n ξ ∂ν := by
    rw [integral_finsetSum S hj]
    apply sum_congr rfl
    intro m hm
    rw [integral_finsetSum S' (hi m hm)]
    apply sum_congr rfl
    intro n hn
    unfold f
    rw [integral_const_mul,(hsep m hm n hn).2]
  rw [he, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (integrable_finsetSum S hj).norm (hiW.mul_const A) ?_)
  intro ξ
  let a' := fun m => a m * p ξ m
  let b' := fun n => b n * q ξ n
  have he' : (∑ m ∈ S, ∑ n ∈ S', f m n ξ) =
      ∑ m ∈ S, ∑ n ∈ S', a' m * star (b' n) * geom r σ ε (Φ ξ) m (2^k*n) := by
    refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
    simp only [a',b',f,star_mul]
    ring
  have ha' : ∀ m ∈ S, ‖a' m‖ = ‖a m‖ :=
    fun m hm => by unfold a'; rw [norm_mul,hp ξ m hm,mul_one]
  have hb' : ∀ n ∈ S', ‖b' n‖ = ‖b n‖ :=
    fun n hn => by unfold b'; rw [norm_mul,hq ξ n hn,mul_one]
  have H := separated_geometric ε (Φ ξ) hB hB' hL hR hD hP hθ hs ht hS hS' a' b' k hF
    hU hV (K ξ) (hK ξ) (hW ξ) (hb ξ) (htrace ξ)
  rw [totalBound_exact hD (by exact_mod_cast hP),coefficientFactor_preserved ha' hb'] at H
  change ‖∑ m ∈ S, ∑ n ∈ S', f m n ξ‖ ≤ W ξ * A
  rwa [he']

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal
end

/- Source module R3SpecCompact

-/
section
open Finset MeasureTheory
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section

def argument (r s c m n : ℕ) : ℝ :=
  4*Real.pi*Real.sqrt ((m:ℝ)*n) / ((s*c:ℕ) * Real.sqrt r)

theorem geomTerm_split (r s c : ℕ) (ε : ℤ) (Φ : ℝ → ℂ) (m n : ℕ) :
    geomTerm r s c ε Φ m n =
      Φ (argument r s c m n) * geomTerm r s c ε (fun _ => 1) m n := by
  unfold geomTerm argument
  split
  · simp only [one_mul,mul_div_assoc]
  · rw [mul_zero]

theorem available_moduli {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    {δ : ℝ} (hδ : 0 < δ) (m n : ℕ) :
    ∃ N : ℕ, ∀ c ∉ range N, argument r s c m n < δ := by
  let A := 4*Real.pi*Real.sqrt ((m:ℝ)*n)
  have hA : 0 ≤ A := by unfold A; positivity
  have hd : 0 < (s:ℝ) * Real.sqrt r * δ := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (A / ((s:ℝ) * Real.sqrt r * δ))
  refine ⟨N,?_⟩
  intro c hc
  have hc' : (N:ℝ) ≤ c := by exact_mod_cast (not_lt.mp (mt mem_range.mpr hc))
  have h := hN.trans_le hc'
  have hp : (0:ℝ) < c := (div_nonneg hA hd.le).trans_lt h
  unfold argument
  rw [Nat.cast_mul]
  apply (div_lt_iff₀ (by positivity : 0 < (s:ℝ) * c * Real.sqrt r)).mpr
  exact ((div_lt_iff₀ hd).mp h).trans_eq (by ring)

theorem geom_compact {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    {δ : ℝ} (hδ : 0 < δ) (ε : ℤ) (m n : ℕ) :
    ∃ N : ℕ, ∀ Φ : ℝ → ℂ, (∀ x < δ, Φ x = 0) →
      Summable (fun c => geomTerm r s c ε Φ m n) ∧
      geom r s ε Φ m n = ∑ c ∈ range N, geomTerm r s c ε Φ m n := by
  obtain ⟨N,hN⟩ := available_moduli hr hs hδ m n
  refine ⟨N,?_⟩
  intro Φ hΦ
  have he (c : ℕ) (hc : c ∉ range N) : geomTerm r s c ε Φ m n = 0 := by
    rw [geomTerm_split,hΦ _ (hN c hc),zero_mul]
  exact ⟨summable_of_ne_finset_zero he, tsum_eq_sum he⟩

variable {Ξ : Type*} [MeasurableSpace Ξ]

  
theorem geometric_separation {ν : Measure Ξ} {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    {δ : ℝ} (hδ : 0 < δ) (ε : ℤ) (m n : ℕ)
    (Φ : Ξ → ℝ → ℂ) (hΦ : ∀ ξ, ∀ x < δ, Φ ξ x = 0)
    (p q : Ξ → ℂ) (w : ℕ → ℂ)
    (hi : ∀ c, Integrable (fun ξ => p ξ * star (q ξ) * Φ ξ (argument r s c m n)) ν)
    (hiw : ∀ c, w c = ∫ ξ, p ξ * star (q ξ) * Φ ξ (argument r s c m n) ∂ν) :
    Summable (fun c => w c * geomTerm r s c ε (fun _ => 1) m n) ∧
    Integrable (fun ξ => p ξ * star (q ξ) * geom r s ε (Φ ξ) m n) ν ∧
    (∑' c, w c * geomTerm r s c ε (fun _ => 1) m n) =
      ∫ ξ, p ξ * star (q ξ) * geom r s ε (Φ ξ) m n ∂ν := by
  obtain ⟨N,hN⟩ := available_moduli hr hs hδ m n
  let f := fun c ξ => p ξ * star (q ξ) * Φ ξ (argument r s c m n) *
    geomTerm r s c ε (fun _ => 1) m n
  have he (c : ℕ) (hc : c ∉ range N) :
      w c * geomTerm r s c ε (fun _ => 1) m n = 0 := by
    rw [hiw]
    simp only [hΦ _ _ (hN c hc),mul_zero,integral_zero,zero_mul]
  have hg (ξ : Ξ) : p ξ * star (q ξ) * geom r s ε (Φ ξ) m n =
      ∑ c ∈ range N, f c ξ := by
    have hh (c : ℕ) (hc : c ∉ range N) : geomTerm r s c ε (Φ ξ) m n = 0 := by
      rw [geomTerm_split,hΦ _ _ (hN c hc),zero_mul]
    rw [geom,tsum_eq_sum hh,mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [geomTerm_split,← mul_assoc]
  have hin : ∀ c ∈ range N, Integrable (f c) ν := fun c _ => (hi c).mul_const _
  simp_rw [hg]
  refine ⟨summable_of_ne_finset_zero he,integrable_finsetSum _ hin,?_⟩
  rw [tsum_eq_sum he,integral_finsetSum _ hin]
  exact sum_congr rfl fun c _ => by unfold f; rw [integral_mul_const,hiw]

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal
end

/- Source module R3SpecInversion

-/
section
open MeasureTheory
open scoped FourierTransform SchwartzMap RealInnerProductSpace
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def phase (ξ x : E) : ℂ :=
  Complex.exp (((2 * Real.pi * ⟪ξ,x⟫ : ℝ) : ℂ) * Complex.I)

theorem norm_phase (ξ x : E) : ‖phase ξ x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_sub (ξ x y : E) : phase ξ x * star (phase ξ y) = phase ξ (x-y) := by
  unfold phase
  rw [Complex.star_def,← Complex.exp_conj,← Complex.exp_add,inner_sub_right,
    map_mul,Complex.conj_I,Complex.conj_ofReal]
  congr 1
  push_cast
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem inversion (f : 𝓢(E,ℂ)) (x y : E) :
    Integrable (fun ξ => phase ξ x * star (phase ξ y) * 𝓕 f ξ) volume ∧
    f (x-y) = ∫ ξ, phase ξ x * star (phase ξ y) * 𝓕 f ξ := by
  simp_rw [phase_sub]
  constructor
  · have hc : Continuous (fun ξ => phase ξ (x-y)) := by unfold phase; fun_prop
    have hf : Integrable (fun ξ => 𝓕 f ξ) volume := (𝓕 f).integrable
    apply hf.mono (hc.mul (𝓕 f).continuous).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun ξ => by rw [Pi.mul_apply,norm_mul,norm_phase,one_mul]
  · have h := congrFun (f.continuous.fourierInv_fourier_eq f.integrable (𝓕 f).integrable) (x-y)
    rw [Real.fourierInv_eq'] at h
    exact h.symm

theorem schwartz_separation {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    {δ : ℝ} (hδ : 0 < δ) (ε : ℤ) (m n : ℕ) (x y : E)
    (f : ℝ → 𝓢(E,ℂ)) (hf : ∀ t < δ, f t = 0) :
    Summable (fun c => f (argument r s c m n) (x-y) * geomTerm r s c ε (fun _ => 1) m n) ∧
    Integrable (fun ξ => phase ξ x * star (phase ξ y) * geom r s ε (fun t => 𝓕 (f t) ξ) m n) volume ∧
    (∑' c, f (argument r s c m n) (x-y) * geomTerm r s c ε (fun _ => 1) m n) =
      ∫ ξ, phase ξ x * star (phase ξ y) * geom r s ε (fun t => 𝓕 (f t) ξ) m n := by
  refine geometric_separation hr hs hδ ε m n (fun ξ t => 𝓕 (f t) ξ) ?_
    (fun ξ => phase ξ x) (fun ξ => phase ξ y)
    (fun c => f (argument r s c m n) (x-y))
    (fun c => (inversion _ x y).1) (fun c => (inversion _ x y).2)
  intro ξ t ht
  simp [hf t ht]

variable {Ω : Type*} [MeasurableSpace Ω]

 
 
theorem schwartz_geometric {μ : ℕ → Measure Ω}
    {B B' : Ω → ℕ → ℂ} {t s : Ω → ℝ}
    {D U V C θ : ℝ} {r σ : ℕ} (ε : ℤ) (f : ℝ → 𝓢(E,ℂ))
    {δ : ℝ} (hδ : 0 < δ) (hf : ∀ x < δ, f x = 0)
    (hB : onRay B t) (hB' : onRay B' t)
    (hL : ∀ j, spectralSieve (μ j) B (2^j * D) (2^(2*j)) (r*σ:ℕ) U)
    (hR : ∀ j, spectralSieve (μ j) B' (2^j * D) (2^(2*j)) (r*σ:ℕ) V)
    (hD : 0 ≤ D) (hP : 0 < (r*σ:ℕ)) (hθ : 0 ≤ θ)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ θ) (ht : ∀ i, |t i| ≤ (2:ℝ)^θ + ((2:ℝ)^θ)⁻¹)
    {S S' : Finset ℕ} (hS : freqBox S U) (hS' : freqBox S' V) (a b : ℕ → ℂ)
    (k : ℕ) (hF : ((r*σ:ℕ):ℝ)^2 ≤ 2^k/4) (hU : U < (2:ℝ)^k) (hV : V < (2:ℝ)^k)
    (K : E → Ω → ℂ) (hK : ∀ ξ j, AEStronglyMeasurable (K ξ) (μ j))
    {W : E → ℝ} (hW : ∀ ξ, 0 ≤ W ξ) (hiW : Integrable W volume)
    (hb : ∀ ξ j, ∀ᵐ i ∂μ j, ‖K ξ i‖ ≤ W ξ / (2^j)^6 *
      (max 1 (bessel (2^k*U*V) (r*σ:ℕ) C r))^(s i))
    (htrace : ∀ ξ, ∀ m ∈ S, ∀ n ∈ S', geom r σ ε (fun t => 𝓕 (f t) ξ) m (2^k*n) =
       ∫ i, atom B B' (K ξ) m (2^k*n) i ∂Measure.sum μ)

    (x y : ℕ → E) :
    ‖∑ m ∈ S, ∑ n ∈ S', a m * star (b n) *
      (∑' c, f (argument r σ c m (2^k*n)) (x m - y n) *
        geomTerm r σ c ε (fun _ => 1) m (2^k*n))‖ ≤
      (∫ ξ, W ξ) * coefficientFactor D (r*σ:ℕ) U V (2^k*U*V) r C θ k (k+1) S S' a b := by
  have hr := Nat.pos_of_mul_pos_right hP
  have hσ := Nat.pos_of_mul_pos_left hP
  exact fourier_geometric ε (fun ξ t => 𝓕 (f t) ξ) hB hB' hL hR hD hP hθ hs ht hS hS' a b
    k hF hU hV K hK hW hiW hb htrace (fun ξ n => phase ξ (x n)) (fun ξ n => phase ξ (y n))
    (fun ξ _ _ => norm_phase ξ _) (fun ξ _ _ => norm_phase ξ _)
    (fun m n => ∑' c, f (argument r σ c m (2^k*n)) (x m - y n) *
      geomTerm r σ c ε (fun _ => 1) m (2^k*n))
    (fun m _ n _ => (schwartz_separation hr hσ hδ ε m (2^k*n) (x m) (y n) f hf).2)

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal
end

/- Source module R4SpecProfile

-/
section
open MeasureTheory
open scoped FourierTransform SchwartzMap ContDiff
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section

def cutoff : ContDiffBump (0 : ℂ) := ⟨2,3,by norm_num,by norm_num⟩

def rawProfile (A G : ℝ → ℂ) (L b : ℝ) (z : ℂ) : ℂ :=
  cutoff z • (A (Real.exp (z.re+z.im) / b) * G (L * Real.exp (z.re-z.im) * b))

theorem rawProfile_smooth {A G : ℝ → ℂ} (ha : ContDiff ℝ ∞ A)
    (hg : ContDiff ℝ ∞ G) (L b : ℝ) : ContDiff ℝ ∞ (rawProfile A G L b) := by
  have hr : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  exact cutoff.contDiff.smul ((ha.comp ((hr.add hi).exp.div_const b)).mul
      (hg.comp ((contDiff_const.mul (hr.sub hi).exp).mul contDiff_const)))

theorem rawProfile_compact (A G : ℝ → ℂ) (L b : ℝ) :
    HasCompactSupport (rawProfile A G L b) :=
  by
    rw [hasCompactSupport_iff_eventuallyEq]
    have hc := hasCompactSupport_iff_eventuallyEq.mp cutoff.hasCompactSupport
    filter_upwards [hc] with z hz
    change cutoff z = 0 at hz
    simp [rawProfile,hz]

def profile {A G : ℝ → ℂ} (ha : ContDiff ℝ ∞ A)
    (hg : ContDiff ℝ ∞ G) (L D t : ℝ) : 𝓢(ℂ,ℂ) :=
  (rawProfile_compact A G L (t/D)).toSchwartzMap (rawProfile_smooth ha hg L (t/D))

theorem profile_eq {A G : ℝ → ℂ} (ha : ContDiff ℝ ∞ A)
    (hg : ContDiff ℝ ∞ G) (L D t : ℝ) (z : ℂ) :
    profile ha hg L D t z = rawProfile A G L (t/D) z := rfl

private theorem profile_box {A G : ℝ → ℂ} {L b : ℝ} {z : ℂ}
    (h : rawProfile A G L b z ≠ 0) :
    A (Real.exp (z.re+z.im) / b) ≠ 0 ∧ -6 < z.re+z.im ∧ z.re+z.im < 6 := by
  have hn : ‖z‖ < 3 := by
    by_contra! hz
    have he : cutoff z = 0 := cutoff.zero_of_le_dist (by rw [dist_zero_right]; exact hz)
    exact h (by simp [rawProfile,he])
  have hr := abs_le.mp (Complex.abs_re_le_norm z)
  have hi := abs_le.mp (Complex.abs_im_le_norm z)
  refine ⟨?_, by linarith, by linarith⟩
  exact fun he => h (by simp [rawProfile,he])

theorem profile_support {A G : ℝ → ℂ} (ha : ContDiff ℝ ∞ A)
    (hg : ContDiff ℝ ∞ G) {a B D : ℝ} (ha₀ : 0 < a) (hB : 0 < B) (hd : 0 < D)
    (hs : ∀ x, A x ≠ 0 → a ≤ x ∧ x ≤ B)
    (L : ℝ) {t : ℝ} (h : profile ha hg L D t ≠ 0) :
    Real.exp (-6) / B * D < t ∧ t < Real.exp 6 / a * D := by
  have hp : ∃ z, profile ha hg L D t z ≠ 0 := by
    by_contra! h'
    exact h (by ext z; exact h' z)
  obtain ⟨z,hz⟩ := hp
  rw [profile_eq] at hz
  obtain ⟨hne,hl,hu⟩ := profile_box hz
  obtain ⟨h₀,h₁⟩ := hs _ hne
  have hb : 0 < t / D := by
    by_contra! hb'
    exact (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hb')) (ha₀.trans_le h₀)
  rw [div_le_iff₀ hb] at h₁
  rw [le_div_iff₀ hb] at h₀
  rw [← lt_div_iff₀ hd,div_lt_iff₀ hB,← div_lt_iff₀ hd,lt_div_iff₀ ha₀]
  constructor
  · exact ((Real.exp_lt_exp.mpr hl).trans_le h₁).trans_eq (mul_comm _ _)
  · rw [mul_comm]; exact h₀.trans_lt (Real.exp_lt_exp.mpr hu)

theorem profile_lower {A G : ℝ → ℂ} (ha : ContDiff ℝ ∞ A)
    (hg : ContDiff ℝ ∞ G) {a B D : ℝ} (ha₀ : 0 < a) (hB : 0 < B) (hd : 0 < D)
    (hs : ∀ x, A x ≠ 0 → a ≤ x ∧ x ≤ B)
    (L : ℝ) (t : ℝ) (ht : t < Real.exp (-6)/B*D) : profile ha hg L D t = 0 := by
  by_contra h
  exact (not_lt_of_ge ht.le) (profile_support ha hg ha₀ hB hd hs L h).1

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal
end

/- Source module R4SpecEvaluate

-/
section
open scoped FourierTransform SchwartzMap ContDiff
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section

def leftCoord (U : ℝ) (m : ℕ) : ℂ := ⟨Real.log (m/U)/2,0⟩
def rightCoord (V : ℝ) (n : ℕ) : ℂ := ⟨0,-(Real.log (n/V)/2)⟩

def xScale (r σ k : ℕ) (C U V : ℝ) : ℝ :=
  4 * Real.pi * Real.sqrt ((2:ℝ)^k * U * V) / ((σ:ℝ) * Real.sqrt r * C)

def dualScale (t : ℤ) (e σ : ℕ) (C N U : ℝ) : ℝ :=
  (t:ℝ) * U * N / ((e:ℝ) * σ * C)

theorem coord_re (U V : ℝ) (m n : ℕ) :
    (leftCoord U m - rightCoord V n).re = Real.log (m/U)/2 := by
  simp [leftCoord,rightCoord]

theorem coord_im (U V : ℝ) (m n : ℕ) :
    (leftCoord U m - rightCoord V n).im = Real.log (n/V)/2 := by
  simp [leftCoord,rightCoord]

theorem freqBox.pos {S : Finset ℕ} {U : ℝ} (h : freqBox S U) : 0 < U := by
  linarith [h.1]

private theorem log_fit {S : Finset ℕ} {U : ℝ} (h : freqBox S U) {m : ℕ} (hm : m ∈ S) :
    |Real.log (m/U)/2| ≤ 1 := by
  have h1 : 1 ≤ (m:ℝ)/U := (one_le_div h.pos).mpr (h.2 m hm).1.le
  have h2 := (div_le_iff₀ h.pos).mpr (h.2 m hm).2
  have h3 := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h1)
  exact abs_le.mpr ⟨by linarith [Real.log_nonneg h1],by linarith⟩

theorem cutoff_coord {S T : Finset ℕ} {U V : ℝ} (h : freqBox S U) (h' : freqBox T V)
    {m n : ℕ} (hm : m ∈ S) (hn : n ∈ T) :
    cutoff (leftCoord U m - rightCoord V n) = 1 := by
  apply cutoff.one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [coord_re,coord_im]
  change _ ≤ (2:ℝ)
  linarith [log_fit h hm,log_fit h' hn]

theorem xScale_pos {r σ : ℕ} (hr : 0 < r) (hs : 0 < σ) (k : ℕ)
    {C U V : ℝ} (hc : 0 < C) (hu : 0 < U) (hv : 0 < V) :
    0 < xScale r σ k C U V := by
  unfold xScale
  positivity

theorem coord_exp {U V : ℝ} {m n : ℕ} (hu : 0 < U) (hv : 0 < V) (hm : 0 < m) (hn : 0 < n)
    (k : ℕ) :
    Real.sqrt ((2:ℝ)^k * U * V) *
      Real.exp ((leftCoord U m - rightCoord V n).re + (leftCoord U m - rightCoord V n).im) =
    Real.sqrt ((m:ℝ)*(((2^k*n:ℕ)):ℝ)) := by
  rw [coord_re,coord_im,Real.exp_add,Real.exp_half,Real.exp_half,
    Real.exp_log (by positivity : 0 < (m:ℝ)/U),Real.exp_log (by positivity : 0 < (n:ℝ)/V),
    ← Real.sqrt_mul (by positivity),← Real.sqrt_mul (by positivity)]
  push_cast
  congr 1
  field_simp

theorem coord_scale {r σ : ℕ} (hr : 0 < r) (hs : 0 < σ) (k c : ℕ)
    {C U V : ℝ} {m n : ℕ} (hc : 0 < C) (hu : 0 < U) (hv : 0 < V)
    (hm : 0 < m) (hn : 0 < n) :
    Real.exp ((leftCoord U m - rightCoord V n).re + (leftCoord U m - rightCoord V n).im) /
      (argument r σ c m (2^k*n) / xScale r σ k C U V) = c / C := by
  by_cases hc₀ : c = 0
  · simp [hc₀,argument]
  have hcp := Nat.pos_of_ne_zero hc₀
  unfold argument xScale
  rw [← coord_exp hu hv hm hn]
  rw [Nat.cast_mul]
  field_simp

theorem dual_exact (t : ℤ) {e σ : ℕ} (he : 0 < e) (hs : 0 < σ) {C N U : ℝ}
    (hc : 0 < C) (hn : 0 < N) (hu : 0 < U) (z : ℂ) (b : ℝ) {m : ℕ} (hm : 0 < m)
    (hz : z.re = Real.log (m/U)/2) (c : ℕ)
    (hx : Real.exp (z.re+z.im) / b = c/C) :
    dualScale t e σ C N U * Real.exp (z.re-z.im) * b =
      ((t*m:ℤ):ℝ)/(((e*(σ*c):ℕ):ℝ)/N) := by
  have h : Real.exp (z.re-z.im) * b = (m/U) / ((c:ℝ)/C) := by
    rw [← hx,div_div_eq_mul_div]
    have hh : Real.exp (z.re-z.im) * Real.exp (z.re+z.im) = m/U := by
      rw [← Real.exp_add,show z.re-z.im+(z.re+z.im) = Real.log (m/U) by rw [hz];ring]
      exact Real.exp_log (by positivity)
    rw [← hh]
    field_simp
  rw [mul_assoc,h,dualScale]
  push_cast
  by_cases hcz : c = 0
  · simp [hcz]
  field_simp

 
 
theorem profile_evaluation {A G : ℝ → ℂ} (ha : ContDiff ℝ ∞ A) (hg : ContDiff ℝ ∞ G)
    {r σ e : ℕ} (hr : 0 < r) (hs : 0 < σ) (he : 0 < e)
    {C N U V : ℝ} (hc : 0 < C) (hN : 0 < N)
    {S T : Finset ℕ} (h : freqBox S U) (h' : freqBox T V)
    (t : ℤ) (k : ℕ) {m n : ℕ} (hm : m ∈ S) (hn : n ∈ T) (c : ℕ) :
    profile ha hg (dualScale t e σ C N U) (xScale r σ k C U V)
      (argument r σ c m (2^k*n)) (leftCoord U m - rightCoord V n) =
      A (c/C) * G (((t*m:ℤ):ℝ)/(((e*(σ*c):ℕ):ℝ)/N)) := by
  have hm' := Nat.pos_of_ne_zero (h.ne_zero hm)
  have hn' := Nat.pos_of_ne_zero (h'.ne_zero hn)
  have hx := coord_scale hr hs k c hc h.pos h'.pos hm' hn'
  rw [profile_eq,rawProfile,cutoff_coord h h' hm hn,one_smul,
    dual_exact t he hs hc hN h.pos _ _ hm' (coord_re U V m n) c hx,hx]

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal
end

