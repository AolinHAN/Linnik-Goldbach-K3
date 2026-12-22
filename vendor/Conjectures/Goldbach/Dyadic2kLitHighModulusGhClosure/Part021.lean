import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part020


/- Source module R7BesselKBound

-/
section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
noncomputable section
theorem integrable_exp_abs_neg : Integrable (fun t : ℝ => Real.exp (-|t|)) := by
  have hpos : IntegrableOn (fun t : ℝ => Real.exp (-|t|)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).congr_fun (fun t ht => by rw [abs_of_pos ht]) measurableSet_Ioi
  have hneg : IntegrableOn (fun t : ℝ => Real.exp (-|t|)) (Iic 0) :=
    (integrableOn_exp_Iic 0).congr_fun
      (fun t ht => by rw [abs_of_nonpos ht, neg_neg]) measurableSet_Iic
  have hu : Ioi (0 : ℝ) ∪ Iic 0 = univ := by
    ext t
    exact ⟨fun _ => trivial, fun _ => lt_or_ge 0 t⟩
  simpa only [hu, integrableOn_univ] using hpos.union hneg

private theorem integral_exp_abs_neg : (∫ t : ℝ, Real.exp (-|t|)) = 2 := by
  rw [← integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi integrable_exp_abs_neg, compl_Ioi]
  have hpos : (∫ t in Ioi (0 : ℝ), Real.exp (-|t|)) = 1 := by
    calc
      _ = ∫ t in Ioi (0 : ℝ), Real.exp (-t) := setIntegral_congr_fun measurableSet_Ioi
        (fun t ht => by rw [abs_of_pos ht])
      _ = 1 := integral_exp_neg_Ioi_zero
  have hneg : (∫ t in Iic (0 : ℝ), Real.exp (-|t|)) = 1 := by
    calc
      _ = ∫ t in Iic (0 : ℝ), Real.exp t := setIntegral_congr_fun measurableSet_Iic
        (fun t ht => by rw [abs_of_nonpos ht, neg_neg])
      _ = 1 := by rw [integral_exp_Iic, Real.exp_zero]
  rw [hpos, hneg]
  norm_num

private theorem integral_exp_abs_neg_scaled {T : ℝ} (hT : 0 < T) :
    (∫ t : ℝ, Real.exp (-(|t| / T))) = 2 * T := by
  calc
    _ = ∫ t : ℝ, Real.exp (-|t * T⁻¹|) := by
      congr 1
      funext t
      rw [abs_mul, abs_inv, abs_of_pos hT, div_eq_mul_inv]
    _ = T * ∫ t : ℝ, Real.exp (-|t|) := by
      simpa only [abs_of_pos hT, smul_eq_mul] using
        (Measure.integral_comp_inv_mul_right (fun t : ℝ => Real.exp (-|t|)) T)
    _ = _ := by rw [integral_exp_abs_neg, mul_comm]

  
def kuznetsovKLogHeight (x : ℝ) := max 0 (Real.log (2 / x))

theorem exp_abs_le_two_mul_cosh (u : ℝ) : Real.exp |u| ≤ 2 * Real.cosh u := by
  rw [← Real.cosh_abs u, Real.cosh_eq]
  linarith only [Real.exp_nonneg (-|u|)]

private theorem kuznetsovKLogHeight_tail_lower {x : ℝ} (hx : 0 < x) (u : ℝ) :
    Real.exp (|u| - kuznetsovKLogHeight x) ≤ x * Real.cosh u := by
  let h := kuznetsovKLogHeight x
  have hlog : Real.log (2 / x) ≤ h := le_max_right _ _
  have he : 2 / x ≤ Real.exp h := by
    rw [← Real.exp_log (show 0 < 2 / x by positivity)]
    exact Real.exp_le_exp.mpr hlog
  rw [Real.exp_sub]
  apply (div_le_iff₀ (Real.exp_pos h)).mpr
  calc
    _ ≤ 2 * Real.cosh u := exp_abs_le_two_mul_cosh u
    _ = x * Real.cosh u * (2 / x) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left he (mul_nonneg hx.le (Real.cosh_pos u).le)

private theorem norm_KBessel_integrand_le {x a : ℝ} (hx : 0 < x) {z : ℂ} (ha : 0 ≤ a)
    (haz : |z.re| ≤ a) (ha' : a ≤ 1 / 2) (u : ℝ) :
    let h := kuznetsovKLogHeight x
    ‖Complex.exp (z * (u : ℂ) - (x * Real.cosh u : ℝ))‖ ≤
      Real.exp (a * h + 1 / 2) * Real.exp (-(|u| / (2 * (1 + h)))) := by
  let h := kuznetsovKLogHeight x
  let v := |u|
  let T := 2 * (1 + h)
  have hh : 0 ≤ h := le_max_left _ _
  have hv : 0 ≤ v := abs_nonneg _
  have hT : 0 < T := by dsimp only [T]; positivity
  have hT₂ : 2 ≤ T := by dsimp only [T]; linarith
  have hRe : z.re * u ≤ a * v := by
    calc
      _ ≤ |z.re * u| := le_abs_self _
      _ = |z.re| * v := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right haz hv
  have hCos : 0 ≤ x * Real.cosh u := mul_nonneg hx.le (Real.cosh_pos _).le
  have hFrac : h / T ≤ 1 / 2 := by apply (div_le_iff₀ hT).mpr; dsimp only [T]; linarith
  change ‖Complex.exp (z * (u : ℂ) - (x * Real.cosh u : ℝ))‖ ≤
    Real.exp (a * h + 1 / 2) * Real.exp (-(v / T))
  rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  by_cases hvh : v ≤ h
  · have h1 := mul_le_mul_of_nonneg_left hvh ha
    have h2 := (div_le_div_of_nonneg_right hvh hT.le).trans hFrac
    linarith
  · have hvh' : 0 ≤ v - h := sub_nonneg.mpr (le_of_not_ge hvh)
    have hLower := (Real.add_one_le_exp (v - h)).trans (kuznetsovKLogHeight_tail_lower hx u)
    have hSlope := mul_le_mul_of_nonneg_right ha' hvh'
    have hDiv : (v - h) / T ≤ (v - h) / 2 := div_le_div_of_nonneg_left hvh' (by norm_num) hT₂
    have hDecomp : v / T = (v - h) / T + h / T := by ring
    rw [hDecomp]
    nlinarith only [hRe, hLower, hSlope, hDiv, hFrac]

private theorem norm_eisensteinBesselK_le_exp_majorant {z : ℂ} {x A T : ℝ} (hT : 0 < T)
    (hPoint : ∀ u : ℝ, ‖Complex.exp (z * (u : ℂ) - (x * Real.cosh u : ℝ))‖ ≤
      A * Real.exp (-(|u| / T))) : ‖eisensteinBesselK z x‖ ≤ T * A := by
  let f (u : ℝ) := Complex.exp (z * (u : ℂ) - (x * Real.cosh u : ℝ))
  let g (u : ℝ) := A * Real.exp (-(|u| / T))
  have hg : Integrable g := by
    have h := integrable_exp_abs_neg.comp_div hT.ne'
    simpa only [g, abs_div, abs_of_pos hT] using h.const_mul A
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have hfi := hg.mono' hf.aestronglyMeasurable (Eventually.of_forall hPoint)
  change ‖(1 / 2 : ℂ) * ∫ u, f u‖ ≤ T * A
  rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  calc
    _ ≤ (1 / 2 : ℝ) * ∫ u, ‖f u‖ := mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm f) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ∫ u, g u := mul_le_mul_of_nonneg_left (integral_mono hfi.norm hg hPoint) (by norm_num)
    _ = _ := by dsimp only [g]; rw [integral_const_mul, integral_exp_abs_neg_scaled hT]; ring

theorem norm_eisensteinBesselK_le_logHeight {z : ℂ} {a x : ℝ} (hx : 0 < x)
    (ha : 0 ≤ a) (haz : |z.re| ≤ a) (ha' : a ≤ 1 / 2) :
    ‖eisensteinBesselK z x‖ ≤
      2 * (1 + kuznetsovKLogHeight x) * Real.exp (a * kuznetsovKLogHeight x + 1 / 2) := by
  have hh : 0 ≤ kuznetsovKLogHeight x := le_max_left _ _
  exact norm_eisensteinBesselK_le_exp_majorant (by positivity) (norm_KBessel_integrand_le hx ha haz ha')

theorem norm_eisensteinBesselK_le_exp_of_two_le {z : ℂ} {x : ℝ} (hx : 2 ≤ x) (hz : |z.re| ≤ 1 / 2) :
    ‖eisensteinBesselK z x‖ ≤ 2 * Real.exp (1 / 2 + (2 - x)) := by
  apply norm_eisensteinBesselK_le_exp_majorant (by norm_num : (0 : ℝ) < 2)
  intro u
  have h0 : kuznetsovKLogHeight 2 = 0 := by norm_num [kuznetsovKLogHeight]
  have h : ‖Complex.exp (z * (u : ℂ) - (2 * Real.cosh u : ℝ))‖ ≤
      Real.exp (1 / 2) * Real.exp (-(|u| / 2)) := by
    simpa only [h0, mul_zero, zero_add, add_zero, mul_one] using
      norm_KBessel_integrand_le (z := z) (x := 2) (by norm_num) (by norm_num) hz le_rfl u
  have hCos : (2 - x) * Real.cosh u ≤ 2 - x := by nlinarith only [Real.one_le_cosh u, hx]
  calc
    ‖Complex.exp (z * (u : ℂ) - (x * Real.cosh u : ℝ))‖ =
      Real.exp ((2 - x) * Real.cosh u) * ‖Complex.exp (z * (u : ℂ) - (2 * Real.cosh u : ℝ))‖ := by
        rw [Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
        congr 1
        simp [Complex.mul_re]
        ring
    _ ≤ Real.exp (2 - x) * (Real.exp (1 / 2) * Real.exp (-(|u| / 2))) :=
      mul_le_mul (Real.exp_le_exp.mpr hCos) h (norm_nonneg _) (Real.exp_nonneg _)
    _ = _ := by rw [Real.exp_add]; ring

 
 
def kuznetsovExceptionalKMajorant (a x : ℝ) : ℝ :=
  2 * (1 + kuznetsovKLogHeight x) * Real.exp (a * kuznetsovKLogHeight x + 1 / 2) *
    Real.exp (-(max 0 (x - 2)))

theorem norm_eisensteinBesselK_le_exceptionalMajorant {z : ℂ} {a x : ℝ} (hx : 0 < x)
    (ha : 0 ≤ a) (haz : |z.re| ≤ a) (ha' : a ≤ 1 / 2) :
    ‖eisensteinBesselK z x‖ ≤ kuznetsovExceptionalKMajorant a x := by
  by_cases h : x ≤ 2
  · simpa only [kuznetsovExceptionalKMajorant, max_eq_left (sub_nonpos.mpr h), neg_zero, Real.exp_zero, mul_one]
      using norm_eisensteinBesselK_le_logHeight hx ha haz ha'
  · have hx₂ : 2 ≤ x := (lt_of_not_ge h).le
    have h0 : kuznetsovKLogHeight x = 0 := by
      exact max_eq_left (Real.log_nonpos (by positivity) ((div_le_one hx).mpr hx₂))
    rw [kuznetsovExceptionalKMajorant, h0, add_zero, mul_one, mul_zero, zero_add,
      max_eq_right (sub_nonneg.mpr hx₂), mul_assoc, ← Real.exp_add, neg_sub]
    exact norm_eisensteinBesselK_le_exp_of_two_le hx₂ (haz.trans ha')

theorem kuznetsovExceptionalKMajorant_anti {a X x : ℝ} (ha : 0 ≤ a) (hX : 0 < X) (hx : X ≤ x) :
    kuznetsovExceptionalKMajorant a x ≤ kuznetsovExceptionalKMajorant a X := by
  have hx₀ := hX.trans_le hx
  have hLog : kuznetsovKLogHeight x ≤ kuznetsovKLogHeight X :=
    max_le_max_left _ (Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) hX hx))
  have h₀ : 0 ≤ kuznetsovKLogHeight x := le_max_left _ _
  have h₁ : 0 ≤ kuznetsovKLogHeight X := le_max_left _ _
  have hExp := Real.exp_le_exp.mpr (add_le_add (mul_le_mul_of_nonneg_left hLog ha) (le_refl (1 / 2 : ℝ)))
  have hTail : Real.exp (-(max 0 (x - 2))) ≤ Real.exp (-(max 0 (X - 2))) :=
    Real.exp_le_exp.mpr (neg_le_neg (max_le_max_left 0 (sub_le_sub_right hx 2)))
  unfold kuznetsovExceptionalKMajorant
  gcongr

private theorem integrable_exp_neg_cosh {x : ℝ} (hx : 0 < x) :
    Integrable (fun u : ℝ => Real.exp (-x * Real.cosh u)) := by
  simpa only [pow_zero, one_mul] using integrable_cosh_pow_exp_neg_mul_cosh 0 hx

private theorem tendsto_exp_neg_cosh_atTop {x : ℝ} (hx : 0 < x) :
    Tendsto (fun u : ℝ => Real.exp (-x * Real.cosh u)) atTop (𝓝 0) := by
  have h : Tendsto Real.cosh atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [tendsto_atTop.1 Real.tendsto_exp_atTop (2 * b)] with t ht
    rw [Real.cosh_eq]
    linarith [Real.exp_nonneg (-t)]
  exact Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hx)).mpr h)

def imaginaryKBesselContour (t x : ℝ) (w : ℂ) : ℂ :=
  Complex.exp ((2 * I * (t : ℂ)) * w - (x : ℂ) * Complex.cosh w)

private theorem cosh_horizontal_re (u v : ℝ) :
    (Complex.cosh ((u : ℂ) + (v : ℂ) * I)).re = Real.cosh u * Real.cos v := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero]

private theorem norm_imaginaryKBesselContour (t x u v : ℝ) :
    ‖imaginaryKBesselContour t x ((u : ℂ) + (v : ℂ) * I)‖ =
      Real.exp (-2 * t * v - x * Real.cosh u * Real.cos v) := by
  unfold imaginaryKBesselContour
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im, cosh_horizontal_re]
  ring

private theorem eisensteinBesselK_zero_eq_integral (x : ℝ) :
    eisensteinBesselK 0 x = ((1 / 2 : ℝ) * ∫ u : ℝ, Real.exp (-x * Real.cosh u) : ℝ) := by
  let F (u : ℝ) := Real.exp (-x * Real.cosh u)
  unfold eisensteinBesselK
  simp only [zero_mul, zero_sub, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← neg_mul]
  change (1 / 2 : ℂ) * (∫ u : ℝ, (F u : ℂ)) = _
  have hReal : (∫ u : ℝ, (F u : ℂ)) = Complex.ofReal (∫ u : ℝ, F u) :=
    integral_ofReal (𝕜 := ℂ) (μ := volume) (f := F)
  rw [hReal, Complex.ofReal_mul]
  norm_num [F, neg_mul]

set_option maxHeartbeats 800000 in
  
theorem eisensteinBesselK_imaginary_order_contour_shift {t x θ : ℝ}
    (ht : 0 ≤ t) (hx : 0 < x) (hθ : 0 ≤ θ) (hθ' : θ < Real.pi / 2) :
    eisensteinBesselK (2 * I * (t : ℂ)) x = (1 / 2 : ℂ) *
      ∫ u : ℝ, imaginaryKBesselContour t x ((u : ℂ) + (θ : ℂ) * I) := by
  let F := imaginaryKBesselContour t x
  let X := x * Real.cos θ
  let G (u : ℝ) := Real.exp (-X * Real.cosh u)
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ'⟩
  have hX : 0 < X := mul_pos hx hcos
  have hF : Differentiable ℂ F := by unfold F imaginaryKBesselContour; fun_prop
  have hG := integrable_exp_neg_cosh hX
  have hMaj (u v : ℝ) (hv : v ∈ Icc 0 θ) : ‖F ((u : ℂ) + (v : ℂ) * I)‖ ≤ G u := by
    have hCos := Real.cos_le_cos_of_nonneg_of_le_pi hv.1 (by linarith [Real.pi_pos]) hv.2
    change ‖imaginaryKBesselContour t x ((u : ℂ) + (v : ℂ) * I)‖ ≤ _
    rw [norm_imaginaryKBesselContour]
    apply Real.exp_le_exp.mpr
    have hLe := mul_le_mul_of_nonneg_left hCos (mul_nonneg hx.le (Real.cosh_pos u).le)
    have hTv : 0 ≤ t * v := mul_nonneg ht hv.1
    dsimp only [X]
    nlinarith only [hLe, hTv]
  have hLine (v : ℝ) (hv : v ∈ Icc 0 θ) : Integrable (fun u : ℝ => F ((u : ℂ) + (v : ℂ) * I)) :=
    hG.mono' (hF.continuous.comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun u => hMaj u v hv)
  have hZero : Integrable (fun u : ℝ => F (u : ℂ)) := by simpa using hLine 0 ⟨le_rfl, hθ⟩
  have hTop : Tendsto G atTop (𝓝 0) := tendsto_exp_neg_cosh_atTop hX
  have hBot : Tendsto G atBot (𝓝 0) := by
    simpa only [Function.comp_def, G, Real.cosh_neg] using hTop.comp tendsto_neg_atBot_atTop
  have hEq := integral_horizontal_strip_eq F hθ hF.differentiableOn hZero (hLine θ ⟨hθ, le_rfl⟩) G hMaj hTop hBot
  have hBase (u : ℝ) : F (u : ℂ) = Complex.exp ((2 * I * (t : ℂ)) * (u : ℂ) - (x * Real.cosh u : ℝ)) := by
    unfold F imaginaryKBesselContour
    rw [← Complex.ofReal_cosh, ← Complex.ofReal_mul]
  unfold eisensteinBesselK
  simp_rw [← hBase, hEq]
  rfl

theorem norm_eisensteinBesselK_imaginary_order_le_shift {t x θ : ℝ}
    (ht : 0 ≤ t) (hx : 0 < x) (hθ : 0 ≤ θ) (hθ' : θ < Real.pi / 2) :
    ‖eisensteinBesselK (2 * I * (t : ℂ)) x‖ ≤
      Real.exp (-(2 * t * θ)) * ‖eisensteinBesselK 0 (x * Real.cos θ)‖ := by
  let X := x * Real.cos θ
  let f (u : ℝ) := imaginaryKBesselContour t x ((u : ℂ) + (θ : ℂ) * I)
  let G (u : ℝ) := Real.exp (-X * Real.cosh u)
  have hNorm (u : ℝ) : ‖f u‖ = Real.exp (-(2 * t * θ)) * G u := by
    dsimp only [f, G, X]
    rw [norm_imaginaryKBesselContour, ← Real.exp_add]
    congr 1
    ring
  rw [eisensteinBesselK_imaginary_order_contour_shift ht hx hθ hθ', norm_mul,
    show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  change (1 / 2 : ℝ) * ‖∫ u, f u‖ ≤ _
  calc
    _ ≤ (1 / 2 : ℝ) * ∫ u, ‖f u‖ := mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm f) (by norm_num)
    _ = _ := by
      simp_rw [hNorm, integral_const_mul, eisensteinBesselK_zero_eq_integral]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num)
        (integral_nonneg (fun _ => Real.exp_nonneg _)))]
      dsimp only [G, X]
      ring

theorem norm_regularKBessel_mul_cosh_le {t x : ℝ} (hx : 0 < x) :
    Real.cosh (Real.pi * t) * ‖eisensteinBesselK (2 * I * (t : ℂ)) x‖ ≤
      Real.exp 2 * kuznetsovExceptionalKMajorant 0 (x / (2 * (1 + |t|))) := by
  let T := |t|
  let d := 1 / (1 + T)
  let θ := Real.pi / 2 - Real.arctan d
  let X := x / (2 * (1 + T))
  have hT : 0 ≤ T := abs_nonneg _
  have hd : 0 < d := by dsimp only [d]; positivity
  have hd₁ : d ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hθ : 0 ≤ θ := sub_nonneg.mpr (Real.arctan_lt_pi_div_two d).le
  have hδ : 0 < Real.arctan d := by
    have h := Real.arctan_strictMono hd
    rwa [Real.arctan_zero] at h
  have hθ' : θ < Real.pi / 2 := by dsimp only [θ]; linarith
  have hSqrt : Real.sqrt (1 + d ^ 2) ≤ 2 := by
    have hSq : d ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hd.le hd₁ 2
    have hRoot := Real.sq_sqrt (show 0 ≤ 1 + d ^ 2 by positivity)
    nlinarith only [hSq, hRoot, Real.sqrt_nonneg (1 + d ^ 2)]
  have hCos : d / 2 ≤ Real.cos θ := by
    dsimp only [θ]
    rw [Real.cos_pi_div_two_sub, Real.sin_arctan]
    exact div_le_div_of_nonneg_left hd.le (by positivity) hSqrt
  have hX : 0 < X := by dsimp only [X]; positivity
  have hXC : X ≤ x * Real.cos θ := by
    calc
      X = x * (d / 2) := by
        dsimp only [X, d]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hCos hx.le
  have hWeight : Real.cosh (Real.pi * T) * Real.exp (-(2 * T * θ)) ≤ Real.exp 2 := by
    have h₀ : 0 ≤ Real.pi * T := mul_nonneg Real.pi_pos.le hT
    have hCosh : Real.cosh (Real.pi * T) ≤ Real.exp (Real.pi * T) := by
      rw [Real.cosh_eq]
      have h := Real.exp_le_exp.mpr (show -(Real.pi * T) ≤ Real.pi * T by linarith)
      linarith
    have hTd : T * d ≤ 1 := by
      dsimp only [d]
      rw [mul_one_div]
      exact (div_le_one (by positivity)).mpr (by linarith)
    have hArc := mul_le_mul_of_nonneg_left (Real.arctan_le_self hd.le) hT
    calc
      _ ≤ Real.exp (Real.pi * T) * Real.exp (-(2 * T * θ)) :=
        mul_le_mul_of_nonneg_right hCosh (Real.exp_nonneg _)
      _ ≤ _ := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        dsimp only [θ]
        nlinarith only [hArc, hTd]
  have hKernel : ‖eisensteinBesselK 0 (x * Real.cos θ)‖ ≤ kuznetsovExceptionalKMajorant 0 X :=
    (norm_eisensteinBesselK_le_exceptionalMajorant (hX.trans_le hXC) (by norm_num) (by simp) (by norm_num)).trans
      (kuznetsovExceptionalKMajorant_anti (by norm_num) hX hXC)
  have hKSym : eisensteinBesselK (2 * I * (t : ℂ)) x = eisensteinBesselK (2 * I * (T : ℂ)) x := by
    dsimp only [T]
    by_cases ht : 0 ≤ t
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg (lt_of_not_ge ht), Complex.ofReal_neg, mul_neg, eisensteinBesselK_neg_order]
  change _ ≤ Real.exp 2 * kuznetsovExceptionalKMajorant 0 X
  rw [hKSym, ← Real.cosh_abs (Real.pi * t), abs_mul, abs_of_nonneg Real.pi_pos.le]
  change Real.cosh (Real.pi * T) * ‖eisensteinBesselK (2 * I * (T : ℂ)) x‖ ≤ _
  calc
    _ ≤ Real.cosh (Real.pi * T) * (Real.exp (-(2 * T * θ)) * ‖eisensteinBesselK 0 (x * Real.cos θ)‖) :=
      mul_le_mul_of_nonneg_left (norm_eisensteinBesselK_imaginary_order_le_shift hT hx hθ hθ') (Real.cosh_pos _).le
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul hWeight hKernel (norm_nonneg _) (Real.exp_nonneg _)

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
end

/- Source module R7BesselDefs

-/
section
open Complex
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson.Window
noncomputable section

def r7BesselJ (t : ℂ) (x : ℝ) := kuznetsovPositiveJKernel t x

def r7BesselK (t : ℂ) (x : ℝ) :=
  8 * Complex.cosh ((Real.pi : ℂ) * t) * eisensteinBesselK (2 * I * t) x

def r7BesselHol (k : ℕ) (x : ℝ) :=
  4*(Real.pi:ℂ) * Complex.I^k * besselJ (↑(k-1 : ℕ):ℂ) x

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R7KernelBands

-/
section
open Complex
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section

inductive R7BesselBand (j : ℕ) : ℝ → (ℝ → ℂ) → Prop
| hol (k : ℕ) (hk : k ∈ weightSet j) : R7BesselBand j 0 (r7BesselHol k)
| ordinaryJ (t : ℝ) (hl : j = 0 ∨ (2:ℝ)^(2*j) ≤ 4*|t|) (hu : |t| ≤ 4*(2:ℝ)^(2*j)) :
    R7BesselBand j 0 (r7BesselJ (t:ℂ))
| ordinaryK (t : ℝ) (hl : j = 0 ∨ (2:ℝ)^(2*j) ≤ 4*|t|) (hu : |t| ≤ 4*(2:ℝ)^(2*j)) :
    R7BesselBand j 0 (r7BesselK (t:ℂ))
| exceptionalJ (σ : ℝ) (hl : 0 ≤ σ) (hu : σ ≤ 1/4) (hj : j = 0) :
    R7BesselBand j σ (r7BesselJ ((σ:ℂ)*I))
| exceptionalK (σ : ℝ) (hl : 0 ≤ σ) (hu : σ ≤ 1/4) (hj : j = 0) :
    R7BesselBand j σ (r7BesselK ((σ:ℂ)*I))
| zero (a : ℝ) : R7BesselBand j a (fun _ => 0)
| scale {a : ℝ} {K : ℝ → ℂ} (h : R7BesselBand j a K) (c : ℂ) (hc : ‖c‖ ≤ 1) :
    R7BesselBand j a (fun x => c*K x)

| conj {a : ℝ} {K : ℝ → ℂ} (h : R7BesselBand j a K) :
    R7BesselBand j a (fun x => star (K x))

variable {X B : ℝ} {j : ℕ} {K : ℝ → ℂ}

theorem r7_kernel_zero (j : ℕ) (X : ℝ) (hB : 0 ≤ B) :
    R7LogKernel j X B (fun _ => 0) := by
  right
  refine ⟨0,(2:ℂ)^(4*j),by simp,?_,contDiff_const,?_,fun u _ => ?_⟩
  · rw [norm_pow,Complex.norm_ofNat]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · funext u
    simp [r7Op]
  · rw [norm_zero]
    positivity

theorem R7LogKernel.scale (h : R7LogKernel j X B K) (c : ℂ) (hc : ‖c‖ ≤ 1) :
    R7LogKernel j X B (fun x => c*K x) := by
  have hn (u : ℝ) : ‖c*K u‖ ≤ ‖K u‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hc
  rcases h with ⟨hj,h⟩|⟨ε,Λ,he,hl,hk,hd,h⟩
  · exact .inl ⟨hj,fun u hu => (hn u).trans (h _ hu)⟩
  refine .inr ⟨ε,Λ,he,hl,contDiff_const.mul hk,?_,fun u hu => (hn u).trans (h _ hu)⟩
  have hd₀ : deriv (fun x => c*K x) = fun x => c*deriv K x := funext fun x =>
    ((hk.differentiable (by norm_num) x).hasDerivAt.const_mul c).deriv
  have hk' : ContDiff ℝ 1 (deriv K) := hk.deriv'
  have hd₁ : deriv (fun x => c*deriv K x) = fun x => c*deriv (deriv K) x := funext fun x =>
    ((hk'.differentiable one_ne_zero x).hasDerivAt.const_mul c).deriv
  funext u
  have hu := congrFun hd u
  simp only [r7Op,Pi.add_apply,Pi.mul_apply,hd₀,hd₁] at hu ⊢
  linear_combination c*hu

theorem R7LogKernel.conj (h : R7LogKernel j X B K) :
    R7LogKernel j X B (fun x => star (K x)) := by
  rcases h with ⟨hj,h⟩|⟨ε,Λ,he,hl,hk,hd,h⟩
  · exact .inl ⟨hj,fun u hu => by rw [norm_star]; exact h _ hu⟩
  refine .inr ⟨star ε,star Λ,by rwa [norm_star],by rwa [norm_star],?_,?_,
    fun u hu => by rw [norm_star]; exact h _ hu⟩
  · exact Complex.conjCLE.contDiff.comp hk
  · funext u
    have hu := congrArg (starRingEnd ℂ) (congrFun hd u)
    simp only [r7Op,r7Potential,Pi.add_apply,Pi.mul_apply,map_add,map_mul,map_pow,
      Complex.conj_ofReal] at hu
    simp only [r7Op,r7Potential,Pi.add_apply,Pi.mul_apply,deriv.star']
    exact hu

theorem r7_kernel_hol {k : ℕ} (hk : k ∈ weightSet j) (hB : 4*Real.pi ≤ B) (hx : 0 < X) :
    R7LogKernel j X B (fun u => r7BesselHol k (X*Real.exp u)) := by
  have hd : R7RadialODE 1 ((↑(k-1:ℕ):ℂ)^2) (r7BesselHol k) :=
    (r7_radial_J _).const_mul _
  apply hd.high hx (by simp)
  · have h₀ : (2:ℕ)^(2*j) ≤ k - 1 := by
      have := (Finset.mem_Ico.mp hk).1
      omega
    have h₁ : (2:ℝ)^(2*j) ≤ (↑(k-1:ℕ):ℝ) := by exact_mod_cast h₀
    rw [norm_pow,Complex.norm_natCast,show 4*j = 2*j*2 by omega,pow_mul]
    exact (pow_le_pow_left₀ (by positivity) h₁ 2).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  · intro u hu
    unfold r7BesselHol
    rw [norm_mul,norm_mul,norm_mul,norm_pow,Complex.norm_I,Complex.norm_ofNat,one_pow,
      mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    exact (mul_le_of_le_one_right (by positivity) (norm_besselJ_nat_real_le_one _ _)).trans
      (hB.trans (le_mul_of_one_le_right (by linarith [Real.pi_pos]) (by simp)))

theorem r7_kernel_ordinary {ε : ℂ} {t : ℝ} (he : ‖ε‖ ≤ 1)
    (hl : j = 0 ∨ (2:ℝ)^(2*j) ≤ 4*|t|) (hx : 0 < X) (hb : 0 ≤ B)
    (hd : t ≠ 0 → R7RadialODE ε (-((2*(t:ℂ))^2)) K)
    (hu : ∀ u ∈ Set.Icc (-8:ℝ) 8, ‖K (X*Real.exp u)‖ ≤ B*((j:ℝ)+1)) :
    R7LogKernel j X B (fun u => K (X*Real.exp u)) := by
  rcases hl with rfl|hl
  · refine .inl ⟨by decide, fun u h => (hu u h).trans ?_⟩
    rw [Nat.cast_zero,zero_add,mul_one]
    exact le_mul_of_one_le_right hb (one_le_pow₀ (by linarith))
  have ht : t ≠ 0 := by
    rintro rfl
    rw [abs_zero,mul_zero] at hl
    exact (not_lt.mpr hl) (by positivity)
  refine (hd ht).high hx he ?_ hu
  rw [norm_neg,norm_pow,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
    show 4*j = 2*j*2 by omega,pow_mul]
  exact (pow_le_pow_left₀ (by positivity) hl 2).trans (by nlinarith [sq_nonneg |t|])

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R7KernelWindow

-/
section
open MeasureTheory Set
open scoped Function
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section

def r7SpectralWindow (j : ℕ) :=
  {t : ℝ | (j=0 ∨ (2:ℝ)^(2*j) ≤ |t|) ∧ |t| < 4*(2:ℝ)^(2*j)}

theorem r7_window_measurable (j : ℕ) : MeasurableSet (r7SpectralWindow j) :=
  ((MeasurableSet.const _).union (measurableSet_le measurable_const (continuous_abs : Continuous (fun t : ℝ => |t|)).measurable)).inter
    (measurableSet_lt (continuous_abs : Continuous (fun t : ℝ => |t|)).measurable measurable_const)

theorem r7_window_covered (t : ℝ) : ∃ j, t ∈ r7SpectralWindow j := by
  by_cases h : |t| < 1
  · exact ⟨0,Or.inl rfl,by norm_num; linarith⟩
  obtain ⟨j,h₀,h₁⟩ := exists_nat_pow_near (not_lt.mp h) (show (1:ℝ) < 4 by norm_num)
  rw [pow_succ',show (4:ℝ) = 2^2 by norm_num,← pow_mul] at h₁
  rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul] at h₀
  exact ⟨j,Or.inr h₀,by simpa only [show (2:ℝ)^2=4 by norm_num] using h₁⟩

theorem r7_window_exclusive {j k : ℕ} (h : j < k) :
    Disjoint (r7SpectralWindow j) (r7SpectralWindow k) := by
  refine Set.disjoint_left.mpr ?_
  intro t ht hu
  have h₀ := hu.1.resolve_left (by omega)
  have h₁ := ht.2
  have h₂ : 4*(2:ℝ)^(2*j) ≤ (2:ℝ)^(2*k) := by
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact (not_lt.mpr (h₂.trans h₀)) h₁

theorem r7_window_disjoint : Pairwise (Disjoint on r7SpectralWindow) :=
  fun _ _ h => (lt_or_gt_of_ne h).elim r7_window_exclusive
    (fun h => (r7_window_exclusive h).symm)

theorem r7_window_band {t : ℝ} {j : ℕ} (h : t ∈ r7SpectralWindow j) :
    (j = 0 ∨ (2:ℝ)^(2*j) ≤ 4*|t|) ∧ |t| ≤ 4*(2:ℝ)^(2*j) :=
  ⟨h.1.imp_right (fun hh => hh.trans (le_mul_of_one_le_left (abs_nonneg _) (by norm_num))),h.2.le⟩

theorem r7_window_hol {k j : ℕ} (hk : 2 ≤ k) :
    k ∈ weightSet j ↔ (↑(k-1:ℕ):ℝ) ∈ r7SpectralWindow j := by
  simp only [weightSet,Finset.mem_Ico,r7SpectralWindow,Set.mem_ofPred_eq,
    abs_of_nonneg (Nat.cast_nonneg (k-1) : (0:ℝ) ≤ ↑(k-1:ℕ))]
  have h₀ : (2:ℝ)^(2*j) ≤ (↑(k-1:ℕ):ℝ) ↔ (2:ℕ)^(2*j) ≤ k-1 := by
    norm_cast
  have h₁ : (↑(k-1:ℕ):ℝ) < 4*(2:ℝ)^(2*j) ↔ k-1 < 4*(2:ℕ)^(2*j) := by
    norm_cast
  rw [h₀,h₁]
  by_cases hj : j = 0
  · subst j
    norm_num
    omega
  · omega

theorem r7_weight_unique {k : ℕ} (hk : 2 ≤ k) : ∃! j, k ∈ weightSet j := by
  obtain ⟨j,hj⟩ := r7_window_covered (↑(k-1:ℕ))
  refine ⟨j,(r7_window_hol hk).mpr hj,fun l hl => ?_⟩
  by_contra h
  exact Set.disjoint_left.mp (r7_window_disjoint h) ((r7_window_hol hk).mp hl) hj

variable {Ω : Type*} [MeasurableSpace Ω]

def r7WaveCut (ν : Measure Ω) (u : Ω → ℝ) (j : ℕ) :=
  ν.restrict (u ⁻¹' r7SpectralWindow j)

theorem r7_wave_cut_le (ν : Measure Ω) (u : Ω → ℝ) (j : ℕ) : r7WaveCut ν u j ≤ ν :=
  Measure.restrict_le_self

theorem r7_wave_cut_sum (ν : Measure Ω) {u : Ω → ℝ} (hu : Measurable u) :
    Measure.sum (r7WaveCut ν u) = ν := by
  have hc : (⋃ j, u ⁻¹' r7SpectralWindow j) = Set.univ := by
    ext i
    exact iff_of_true (mem_iUnion.mpr (r7_window_covered (u i))) (mem_univ _)
  have hd : Pairwise (Disjoint on fun j => u ⁻¹' r7SpectralWindow j) :=
    fun j k hjk => (r7_window_disjoint hjk).preimage u
  unfold r7WaveCut
  rw [← Measure.restrict_iUnion hd (fun j => hu (r7_window_measurable j)),hc,
    Measure.restrict_univ]

theorem r7_wave_cut_mem (ν : Measure Ω) {u : Ω → ℝ} (hu : Measurable u) (j : ℕ) :
    ∀ᵐ i ∂r7WaveCut ν u j, u i ∈ r7SpectralWindow j :=
  ae_restrict_mem (hu (r7_window_measurable j))

theorem r7_wave_cut_band (ν : Measure Ω) {u : Ω → ℝ} (hu : Measurable u) (j : ℕ) :
    ∀ᵐ i ∂r7WaveCut ν u j, (j = 0 ∨ (2:ℝ)^(2*j) ≤ 4*|u i|) ∧
      |u i| ≤ 4*(2:ℝ)^(2*j) :=
  (r7_wave_cut_mem ν hu j).mono (fun _ hi => r7_window_band hi)

theorem r7_wave_cut_upper (ν : Measure Ω) {u : Ω → ℝ} (hu : Measurable u) (j : ℕ) :
    ∀ᵐ i ∂r7WaveCut ν u j, |u i| ≤ 4*(2:ℝ)^(2*j) :=
  (r7_wave_cut_band ν hu j).mono (fun _ hi => hi.2)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8WavePartition

-/
section
open MeasureTheory Set
open scoped ENNReal
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω]

theorem r7_sum_partition (μ : ι → Measure Ω) (S : ℕ → Set ι) (T : Set ι)
    (h : ∀ i ∈ T, ∃! j, i ∈ S j) (hn : ∀ j, S j ⊆ T) :
    (Measure.sum fun j => Measure.sum fun i : S j => μ i) =
      (Measure.sum fun i : T => μ i) := by
  classical
  ext s hs
  simp only [Measure.sum_apply _ hs]
  have hts (U : Set ι) : (∑' i : U, μ i s) = ∑' i, U.indicator (fun a => μ a s) i :=
    tsum_subtype U (fun a => μ a s)
  simp_rw [hts]
  rw [tsum_comm]
  apply tsum_congr
  intro i
  by_cases hi : i ∈ T
  · obtain ⟨j,hj,hu⟩ := h i hi
    rw [tsum_eq_single j,Set.indicator_of_mem hj,Set.indicator_of_mem hi]
    intro k hk
    exact Set.indicator_of_notMem (fun hn => hk (hu _ hn)) _
  · rw [Set.indicator_of_notMem hi]
    have hz (j : ℕ) : (S j).indicator (fun a => μ a s) i = 0 :=
      Set.indicator_of_notMem (fun hh => hi (hn j hh)) _
    simp_rw [hz,tsum_zero]

def r7OrdShell (t : ι → ℝ) (j : ℕ) := {i : ι | t i ∈ r7SpectralWindow j}

theorem r7_ord_shell_unique (t : ι → ℝ) (i : ι) :
    ∃! j, i ∈ r7OrdShell t j := by
  obtain ⟨j,hj⟩ := r7_window_covered (t i)
  refine ⟨j,hj,fun k hk => ?_⟩
  by_contra hn
  exact Set.disjoint_left.mp (r7_window_disjoint hn) hk hj

theorem r7_ord_sum (t : ι → ℝ) [∀ j, Fintype (r7OrdShell t j)] (e : ι → Ω) :
    (Measure.sum fun j => maassBand (fun i : r7OrdShell t j => e i)) =
      (Measure.sum fun i => Measure.dirac (e i)) := by
  have h := r7_sum_partition (fun i => Measure.dirac (e i)) (r7OrdShell t) Set.univ
    (fun i _ => r7_ord_shell_unique t i) (fun _ => Set.subset_univ _)
  simp only [Measure.sum_fintype] at h
  refine h.trans ?_
  exact Measure.sum_comp_equiv (Equiv.Set.univ ι) (fun i => Measure.dirac (e i))

theorem r7_hol_sum {H : ℕ → Type*} [∀ k, Fintype (H k)] (e : ∀ k, H k → Ω) :
    (Measure.sum (holBand e)) =
      (Measure.sum fun k : {k : ℕ | 2 ≤ k} => maassBand (e k)) := by
  have h := r7_sum_partition (fun k => maassBand (e k))
    (fun j => (↑(weightSet j) : Set ℕ)) {k : ℕ | 2 ≤ k}
    (fun k hk => r7_weight_unique hk) (fun j k hk => by
      have h₀ := (Finset.mem_Ico.mp (show k ∈ weightSet j from hk)).1
      have h₁ : 1 ≤ (2:ℕ)^(2*j) := one_le_pow₀ (by decide)
      change 2 ≤ k
      omega)
  refine Eq.trans ?_ h
  apply Measure.sum_congr
  intro j
  exact (Measure.sum_coe_finset (weightSet j) (fun k => maassBand (e k))).symm

theorem r7_exc_sum (μ : Measure Ω) :
    (Measure.sum fun j : ℕ => if j = 0 then μ else 0) = μ := by
  ext s hs
  rw [Measure.sum_apply _ hs,tsum_eq_single 0]
  · simp
  · intro j hj
    simp [hj]

theorem r7_spectral_mass (μd : ℕ → Measure Ω) (ν : Measure Ω) {u : Ω → ℝ}
    (hu : Measurable u) :
    Measure.sum (fun j => μd j + r7WaveCut ν u j) = Measure.sum μd + ν := by
  rw [← Measure.sum_add_sum,r7_wave_cut_sum ν hu]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R7KernelMeas

-/
section
open Complex Filter MeasureTheory
open scoped Topology
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson.Window
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {t : Ω → ℂ} {x : Ω → ℝ}

theorem r7_measurable_hyper {z : Ω → ℂ} (ht : Measurable t) (hz : Measurable z) :
    Measurable (fun p => regularizedHGFun 0 {t p} (z p)) := by
  let f (n : ℕ) (p : Ω) := z p ^ n * regularizedHGFunCoeff 0 {t p} n
  have hs (p : Ω) : HasSum (fun n => f n p) (regularizedHGFun 0 {t p} (z p)) := by
    have h := (summable_pow_mul_regularizedHGFunCoeff_zero (b := {t p}) (z p)).hasSum
    unfold regularizedHGFun regularizedHGFunSeries
    rw [← FormalMultilinearSeries.ofScalarsSum, FormalMultilinearSeries.ofScalars_sum_eq]
    simpa only [f,smul_eq_mul,mul_comm] using h
  refine measurable_of_tendsto_metrizable' (f := fun s : Finset ℕ => fun p =>
    ∑ n ∈ s, f n p) atTop ?_ (tendsto_pi_nhds.mpr hs)
  intro s
  apply Finset.measurable_fun_sum
  intro n hn
  have he (p : Ω) : f n p = z p ^ n * (((n.factorial : ℂ)⁻¹) * (Gamma (t p + n))⁻¹) :=
    by simp [f,regularizedHGFunCoeff,mul_comm]
  change Measurable (fun p => f n p)
  simp_rw [he]
  have hγ : Measurable (fun p => (Gamma (t p + n))⁻¹) :=
    differentiable_one_div_Gamma.continuous.measurable.comp (ht.add measurable_const)
  exact (hz.pow_const n).mul (measurable_const.mul hγ)

theorem r7_measurable_besselJ (ht : Measurable t) (hx : Measurable x) :
    Measurable (fun p => besselJ (t p) (x p)) := by
  unfold besselJ
  apply Measurable.mul
  · fun_prop
  · exact r7_measurable_hyper (ht.add measurable_const) (by fun_prop)

theorem r7_besselJ_diff_order {x : ℝ} (hx : x ≠ 0) :
    DifferentiableAt ℂ (fun w => besselJ w x) 0 := by
  have h₀ : (x:ℂ)/2 ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hx) (by norm_num)
  have ha : 0 < |x| := abs_pos.mpr hx
  have h₁ : (↑|x|:ℂ)/2 ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') (by norm_num)
  have he : (fun w => besselJ w (x:ℂ)) = fun w =>
      ((x:ℂ)/2)^w / ((↑|x|:ℂ)/2)^w * besselJ w (↑|x|:ℂ) := by
    funext w
    have habs : ((↑|x|:ℂ)/2)^2 = ((x:ℂ)/2)^2 := by
      rw [div_pow,div_pow,← Complex.ofReal_pow,sq_abs,Complex.ofReal_pow]
    unfold besselJ
    rw [habs,← mul_assoc,div_mul_cancel₀ _ (Complex.cpow_ne_zero_iff.mpr (Or.inl h₁))]
  rw [he]
  have hd : DifferentiableAt ℂ (fun w : ℂ => ((x:ℂ)/2)^w) 0 :=
    differentiableAt_id.const_cpow (Or.inl h₀)
  have hd' : DifferentiableAt ℂ (fun w : ℂ => ((↑|x|:ℂ)/2)^w) 0 :=
    differentiableAt_id.const_cpow (Or.inl h₁)
  exact (hd.div hd' (by simp)).mul
    (analyticAt_besselJ_order ha (s := 0) (by norm_num)).differentiableAt

theorem r7_measurable_besselJ_deriv (hx : Measurable x) :
    Measurable (fun p => deriv (fun w : ℂ => besselJ w (x p)) 0) := by
  let c := deriv (fun w : ℂ => besselJ w 0) 0
  let d (z : ℂ) (p : Ω) := if x p = 0 then c else
    z⁻¹ • (besselJ (0+z) (x p) - besselJ 0 (x p))
  refine measurable_of_tendsto_metrizable' (f := d) (𝓝[≠] 0) ?_ (tendsto_pi_nhds.mpr ?_)
  · intro z
    exact Measurable.ite (measurableSet_eq_fun hx measurable_const) measurable_const
      ((measurable_const (a := z⁻¹)).smul ((r7_measurable_besselJ (measurable_const (a := 0+z)) hx).sub
        (r7_measurable_besselJ (measurable_const (a := (0:ℂ))) hx)))
  · intro p
    by_cases hp : x p = 0
    · simp [d,hp,c]
    · simpa only [d,ite_eq_right_iff,hp,↓reduceIte] using
        (r7_besselJ_diff_order hp).hasDerivAt.tendsto_slope_zero

theorem r7_measurable_J (ht : Measurable t) (hx : Measurable x) :
    Measurable (fun p => r7BesselJ (t p) (x p)) := by
  unfold r7BesselJ kuznetsovPositiveJKernel
  apply Measurable.ite (measurableSet_eq_fun ht measurable_const)
  · exact measurable_const.mul (r7_measurable_besselJ_deriv hx)
  · apply Measurable.mul
    · fun_prop
    · exact (r7_measurable_besselJ (by fun_prop) hx).sub (r7_measurable_besselJ (by fun_prop) hx)

theorem r7_measurable_K (ht : Measurable t) (hx : Measurable x) :
    Measurable (fun p => r7BesselK (t p) (x p)) := by
  unfold r7BesselK eisensteinBesselK
  apply Measurable.mul
  · fun_prop
  apply Measurable.mul measurable_const
  have h : Measurable (fun p : Ω × ℝ =>
      Complex.exp (2*I*t p.1*(p.2:ℂ) - (x p.1 * Real.cosh p.2 : ℝ))) := by fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem r7_measurable_hol (k : ℕ) (hx : Measurable x) :
    Measurable (fun p => r7BesselHol k (x p)) :=
  measurable_const.mul (r7_measurable_besselJ measurable_const hx)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R7Transform

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

def r7ProfileFourier (X Y : ℝ) (ξ : ℂ) (w : ℝ) : ℂ :=
  𝓕 (profile r6_CW_complex ((𝓕 r5DispersionSchwartzTest).smooth ⊤) Y X w) ξ

def r7Transform (X Y : ℝ) (kernel : ℝ → ℂ) (ξ : ℂ) : ℂ :=
  ∫ u : ℝ in Set.Icc (-8:ℝ) 8,
    r7ProfileFourier X Y ξ (X*Real.exp u) * kernel (X*Real.exp u)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6BoxProfile

-/
section
open Finset Filter
open scoped FourierTransform SchwartzMap ContDiff
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal
noncomputable section

def r6BoxProfile (Y : ℝ) (ξ : ℂ) (u : ℝ) :=
  𝓕 (profile r6_CW_complex ((𝓕 r5DispersionSchwartzTest).smooth ⊤) Y 1 (Real.exp u)) ξ

theorem r6_box_profile_eq (Y : ℝ) (ξ : ℂ) (u : ℝ) {X : ℝ} (hX : 0 < X) :
    𝓕 (profile r6_CW_complex ((𝓕 r5DispersionSchwartzTest).smooth ⊤)
      Y X (X * Real.exp u)) ξ = r6BoxProfile Y ξ u := by
  unfold r6BoxProfile
  have h : profile r6_CW_complex ((𝓕 r5DispersionSchwartzTest).smooth ⊤) Y X (X * Real.exp u) =
      profile r6_CW_complex ((𝓕 r5DispersionSchwartzTest).smooth ⊤) Y 1 (Real.exp u) := by
    apply SchwartzMap.ext
    intro z
    rw [profile_eq,profile_eq,mul_div_cancel_left₀ _ hX.ne',div_one]
  rw [h]

theorem r6_box_profile_support (Y : ℝ) (ξ : ℂ) :
    Function.support (r6BoxProfile Y ξ) ⊆ Set.Icc (-8) 8 := by
  intro u hu
  have hne : profile r6_CW_complex ((𝓕 r5DispersionSchwartzTest).smooth ⊤) Y 1
      (Real.exp u) ≠ 0 := by
    intro h
    apply hu
    simp [r6BoxProfile,h]
  obtain ⟨hl,hh⟩ := profile_support r6_CW_complex ((𝓕 r5DispersionSchwartzTest).smooth ⊤)
    zero_lt_one (by norm_num : (0:ℝ)<2) zero_lt_one
    (fun x hx => r5_CW_support (by exact_mod_cast hx)) Y hne
  simp only [div_one,mul_one] at hl hh
  have h₀ : Real.exp (-8) ≤ Real.exp (-6) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ Real.exp (-8) * Real.exp 2 := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        linarith [Real.add_one_le_exp 2]
      _ = _ := by rw [← Real.exp_add]; norm_num
  exact ⟨(Real.exp_le_exp).mp (h₀.trans hl.le),(Real.exp_lt_exp.mp hh).le.trans (by norm_num)⟩

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6BoxAtom

-/
section
open Filter MeasureTheory
open scoped FourierTransform SchwartzMap ContDiff
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal
noncomputable section

def r6BoxArg (u : ℝ) (z : ℂ) := Real.exp (z.re + z.im - u)
def r6BoxArg' (Y u : ℝ) (z : ℂ) := Y * Real.exp (z.re - z.im + u)

def r6BoxProd (g : ℂ → ℂ) (F G : 𝓢(ℝ,ℂ)) (Y u : ℝ) (z : ℂ) :=
  g z * (F (r6BoxArg u z) * G (r6BoxArg' Y u z))

inductive R6BoxAtom : (ℝ → ℝ → ℂ → ℂ) → Prop
  | prod {g : ℂ → ℂ} (hg : HasCompactSupport g) (hd : ContDiff ℝ ∞ g)
      (F G : 𝓢(ℝ,ℂ)) : R6BoxAtom (r6BoxProd g F G)
  | add {f g : ℝ → ℝ → ℂ → ℂ} (hf : R6BoxAtom f) (hg : R6BoxAtom g) :
      R6BoxAtom (fun Y u z => f Y u z + g Y u z)

variable {f : ℝ → ℝ → ℂ → ℂ}

theorem R6BoxAtom.smooth (h : R6BoxAtom f) (Y u : ℝ) :
    ContDiff ℝ ∞ (f Y u) := by
  induction h with
  | prod hg hd F G =>
    have hr : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
    have hi : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
    exact hd.mul (((F.smooth ⊤).comp ((hr.add hi).sub contDiff_const).exp).mul
      ((G.smooth ⊤).comp (contDiff_const.mul ((hr.sub hi).add contDiff_const).exp)))
  | add _ _ h₁ h₂ => exact h₁.add h₂

theorem R6BoxAtom.compact (h : R6BoxAtom f) (Y u : ℝ) :
    HasCompactSupport (f Y u) := by
  induction h with
  | prod hg hd F G =>
    exact hg.mul_right (f' := fun z => F (r6BoxArg u z) * G (r6BoxArg' Y u z))
  | add _ _ h₁ h₂ => exact h₁.add h₂

def R6BoxAtom.schwartz (h : R6BoxAtom f) (Y u : ℝ) : 𝓢(ℂ,ℂ) :=
  (h.compact Y u).toSchwartzMap (h.smooth Y u)

theorem R6BoxAtom.integrable (h : R6BoxAtom f) (Y u : ℝ) : Integrable (f Y u) :=
  (h.smooth Y u).continuous.integrable_of_hasCompactSupport (h.compact Y u)

theorem R6BoxAtom.majorant (h : R6BoxAtom f) :
    ∃ m : ℂ → ℝ, Integrable m ∧ ∀ (Y u : ℝ) (z : ℂ), ‖f Y u z‖ ≤ m z := by
  induction h with
  | @prod g hg hd F G =>
    refine ⟨fun z => ‖g z‖ * (SchwartzMap.seminorm ℝ 0 0 F * SchwartzMap.seminorm ℝ 0 0 G),
      (hd.continuous.integrable_of_hasCompactSupport hg).norm.mul_const _,?_⟩
    intro Y u z
    rw [r6BoxProd,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (F.norm_le_seminorm ℝ _)
      (G.norm_le_seminorm ℝ _) (norm_nonneg _) (apply_nonneg _ _)) (norm_nonneg _)
  | add _ _ h₁ h₂ =>
    obtain ⟨m,hm,hm'⟩ := h₁
    obtain ⟨n,hn,hn'⟩ := h₂
    exact ⟨fun z => m z + n z,hm.add hn,fun Y u z =>
      (norm_add_le _ _).trans (add_le_add (hm' Y u z) (hn' Y u z))⟩

def r6BoxCore (Y u : ℝ) : ℂ → ℂ :=
  profile r6_CW_complex ((𝓕 r5DispersionSchwartzTest).smooth ⊤) Y 1 (Real.exp u)

theorem r6_box_core : R6BoxAtom r6BoxCore := by
  have hA : HasCompactSupport (fun x => (r5CW x:ℂ)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 1) (b := 2)) ?_
    intro x hx
    exact r5_CW_support (by intro h; apply hx; simp [h])
  have hg : HasCompactSupport (fun z : ℂ => (cutoff z:ℂ)) := by
    refine HasCompactSupport.of_support_subset_isCompact cutoff.hasCompactSupport ?_
    intro z hz
    exact subset_tsupport _ (show cutoff z ≠ 0 by intro h; apply hz; simp [h])
  have hd : ContDiff ℝ ∞ (fun z : ℂ => (cutoff z:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp cutoff.contDiff
  have he : r6BoxCore = r6BoxProd (hA.toSchwartzMap r6_CW_complex) (𝓕 r5DispersionSchwartzTest)
      (g := fun z => (cutoff z:ℂ)) := by
    funext Y u z
    rw [r6BoxCore,profile_eq,rawProfile,r6BoxProd,r6BoxArg,r6BoxArg',div_one,Real.exp_sub (z.re+z.im) u,
      Real.exp_add (z.re-z.im),← mul_assoc Y,Complex.real_smul]
    rfl
  rw [he]
  exact .prod hg hd _ _

def r6BoxEuler (c : ℝ) (F : 𝓢(ℝ,ℂ)) : 𝓢(ℝ,ℂ) :=
  c • SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => x) (SchwartzMap.derivCLM ℝ ℂ F)

theorem r6_box_euler_at (F : 𝓢(ℝ,ℂ)) {g : ℝ → ℝ} {x c : ℝ}
    (h : HasDerivAt g (c*g x) x) :
    HasDerivAt (fun t => F (g t)) (r6BoxEuler c F (g x)) x := by
  have hj : Function.HasTemperateGrowth (fun x : ℝ => x) := by fun_prop
  rw [r6BoxEuler,smul_apply,SchwartzMap.smulLeftCLM_apply_apply hj,
    SchwartzMap.derivCLM_apply,← mul_smul]
  exact (F.hasDerivAt _).scomp x h

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6BoxDeriv

-/
section
open Filter MeasureTheory
open scoped FourierTransform SchwartzMap ContDiff
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal
noncomputable section

theorem R6BoxAtom.next {f : ℝ → ℝ → ℂ → ℂ} (h : R6BoxAtom f) :
    ∃ f' : ℝ → ℝ → ℂ → ℂ, R6BoxAtom f' ∧ ∀ Y u z,
      HasDerivAt (fun t => f Y t z) (f' Y u z) u := by
  induction h with
  | @prod g hg hd F G =>
    refine ⟨_,.add (.prod hg hd (r6BoxEuler (-1) F) G) (.prod hg hd F (r6BoxEuler 1 G)),?_⟩
    intro Y u z
    have h₁ : HasDerivAt (fun t => r6BoxArg t z) (-1*r6BoxArg u z) u := by
      convert ((hasDerivAt_id' u).const_sub (z.re+z.im)).exp using 1 <;> first | rfl | simp [r6BoxArg]
    have h₂ : HasDerivAt (fun t => r6BoxArg' Y t z) (1*r6BoxArg' Y u z) u := by
      convert (((hasDerivAt_id' u).const_add (z.re-z.im)).exp.const_mul Y) using 1 <;> first | rfl | simp [r6BoxArg']
    simp only [r6BoxProd,← mul_add]
    exact ((r6_box_euler_at F h₁).mul (r6_box_euler_at G h₂)).const_mul _
  | add _ _ h₁ h₂ =>
    obtain ⟨f₁,hf₁,h₁⟩ := h₁
    obtain ⟨f₂,hf₂,h₂⟩ := h₂
    exact ⟨_,.add hf₁ hf₂,fun Y u z => (h₁ Y u z).add (h₂ Y u z)⟩

theorem r6_box_euler_line (F : 𝓢(ℝ,ℂ)) {g : ℂ → ℝ} {z v : ℂ} {c : ℝ}
    (h : HasLineDerivAt ℝ g (c*g z) z v) :
    HasLineDerivAt ℝ (fun w => F (g w)) (r6BoxEuler c F (g z)) z v := by
  unfold HasLineDerivAt at *
  have h' : HasDerivAt (fun t : ℝ => g (z+t•v)) (c*g (z+(0:ℝ)•v)) 0 := by simpa using h
  simpa using r6_box_euler_at F h'

theorem r6_box_line_mul {f g : ℂ → ℂ} {a b z v : ℂ}
    (hf : HasLineDerivAt ℝ f a z v) (hg : HasLineDerivAt ℝ g b z v) :
    HasLineDerivAt ℝ (fun w => f w * g w) (a*g z+f z*b) z v := by
  unfold HasLineDerivAt at *
  simpa using! hf.mul hg

theorem r6_box_arg_line (Y u : ℝ) (z v : ℂ) :
    HasLineDerivAt ℝ (r6BoxArg u) ((v.re+v.im)*r6BoxArg u z) z v ∧
    HasLineDerivAt ℝ (r6BoxArg' Y u) ((v.re-v.im)*r6BoxArg' Y u z) z v := by
  have hr := Complex.reCLM.hasFDerivAt (x := z) |>.hasLineDerivAt v
  have hi := Complex.imCLM.hasFDerivAt (x := z) |>.hasLineDerivAt v
  change HasLineDerivAt ℝ Complex.re v.re z v at hr
  change HasLineDerivAt ℝ Complex.im v.im z v at hi
  unfold HasLineDerivAt at *
  constructor
  · convert (((hr.add hi).sub_const u).exp) using 1 <;> first | rfl | simp only [r6BoxArg,Pi.add_apply,zero_smul,add_zero] <;> ring
  · convert ((((hr.sub hi).add_const u).exp).const_mul Y) using 1 <;> first | rfl | simp only [r6BoxArg',Pi.sub_apply,zero_smul,add_zero] <;> ring

theorem R6BoxAtom.line {f : ℝ → ℝ → ℂ → ℂ} (h : R6BoxAtom f) (v : ℂ) :
    ∃ f' : ℝ → ℝ → ℂ → ℂ, R6BoxAtom f' ∧ ∀ Y u z,
      HasLineDerivAt ℝ (f Y u) (f' Y u z) z v := by
  induction h with
  | @prod g hg hd F G =>
    have hg' := hg.fderiv_apply ℝ v
    have hd' : ContDiff ℝ ∞ (fun z => fderiv ℝ g z v) :=
      (hd.fderiv_right (by simp)).clm_apply contDiff_const
    refine ⟨_,.add (.prod hg' hd' F G) (.add (.prod hg hd (r6BoxEuler (v.re+v.im) F) G)
      (.prod hg hd F (r6BoxEuler (v.re-v.im) G))),?_⟩
    intro Y u z
    obtain ⟨h₁,h₂⟩ := r6_box_arg_line Y u z v
    have h₃ := (hd.differentiable (by simp) z).hasFDerivAt.hasLineDerivAt v
    simp only [r6BoxProd,← mul_add]
    exact r6_box_line_mul h₃ (r6_box_line_mul (r6_box_euler_line F h₁) (r6_box_euler_line G h₂))
  | add _ _ h₁ h₂ =>
    obtain ⟨f₁,hf₁,h₁⟩ := h₁
    obtain ⟨f₂,hf₂,h₂⟩ := h₂
    exact ⟨_,.add hf₁ hf₂,fun Y u z => HasDerivAt.add (h₁ Y u z) (h₂ Y u z)⟩

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6BoxProfileSmooth

-/
section
open Filter MeasureTheory
open scoped FourierTransform SchwartzMap ContDiff
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal
noncomputable section

variable {f g : ℝ → ℝ → ℂ → ℂ}

theorem R6BoxAtom.fourier_deriv (h : R6BoxAtom f) (hg : R6BoxAtom g)
    (hd : ∀ Y u z, HasDerivAt (fun t => f Y t z) (g Y u z) u)
    (Y : ℝ) (ξ : ℂ) (u : ℝ) :
    HasDerivAt (fun t => 𝓕 (f Y t) ξ) (𝓕 (g Y u) ξ) u := by
  obtain ⟨m,hm,hm'⟩ := hg.majorant
  let I := fun (A : ℂ → ℂ) (z : ℂ) => Real.fourierChar (-inner ℝ z ξ) • A z
  have hi (t : ℝ) : Integrable (I (f Y t)) :=
    (Real.fourierIntegral_convergent_iff ξ).mpr (h.integrable _ _)
  have hj (t : ℝ) : Integrable (I (g Y t)) :=
    (Real.fourierIntegral_convergent_iff ξ).mpr (hg.integrable _ _)
  have hb (z : ℂ) (t : ℝ) (_ : t ∈ Set.univ) : ‖I (g Y t) z‖ ≤ m z := by
    simpa only [I,Circle.norm_smul] using hm' Y t z
  have hd' (z : ℂ) (t : ℝ) (_ : t ∈ Set.univ) :
      HasDerivAt (fun s => I (f Y s) z) (I (g Y t) z) t := by
    simp only [I,Circle.smul_def,smul_eq_mul]
    exact (hd Y t z).const_mul _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun t => I (f Y t)) (F' := fun t => I (g Y t)) (x₀ := u)
    Filter.univ_mem (Eventually.of_forall (fun t => (hi t).aestronglyMeasurable)) (hi u)
    (hj u).aestronglyMeasurable (Eventually.of_forall hb) hm (Eventually.of_forall hd')).2

theorem R6BoxAtom.iterate (h : R6BoxAtom f) (n : ℕ) :
    ∃ g : ℝ → ℝ → ℂ → ℂ, R6BoxAtom g ∧ ∀ (Y : ℝ) (ξ : ℂ),
      iteratedDeriv n (fun u => 𝓕 (f Y u) ξ) = (fun u => 𝓕 (g Y u) ξ) := by
  induction n with
  | zero => exact ⟨f,h,fun Y ξ => iteratedDeriv_zero⟩
  | succ n ih =>
    obtain ⟨p,hp,hp'⟩ := ih
    obtain ⟨q,hq,hq'⟩ := hp.next
    refine ⟨q,hq,?_⟩
    intro Y ξ
    rw [iteratedDeriv_succ,hp']
    exact funext fun u => (hp.fourier_deriv hq hq' Y ξ u).deriv

theorem r6_box_profile_smooth (Y : ℝ) (ξ : ℂ) : ContDiff ℝ ∞ (r6BoxProfile Y ξ) := by
  change ContDiff ℝ ∞ (fun t => 𝓕 (r6BoxCore Y t) ξ)
  apply contDiff_of_differentiable_iteratedDeriv
  intro n _
  obtain ⟨g,hg,hg'⟩ := r6_box_core.iterate n
  obtain ⟨p,hp,hp'⟩ := hg.next
  rw [hg']
  exact fun u => (hg.fourier_deriv hp hp' Y ξ u).differentiableAt

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R7Trace

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open scoped ContDiff

def r7SpectralIntegral (X : ℝ) (φ K : ℝ → ℂ) :=
  ∫ u : ℝ in Set.Icc (-8:ℝ) 8, φ u * K (X*Real.exp u)

 
 
structure R7Resolution (r s : ℕ) [NeZero (r*s)] (ε : ℤ) (A : ℝ) (L : ℕ) where
  Ω : Type
  mΩ : MeasurableSpace Ω
  mS : @MeasurableSingletonClass Ω mΩ
  μd : ℕ → @Measure Ω mΩ
  μc : ℕ → @Measure Ω mΩ
  ν : @Measure Ω mΩ
  B : Ω → ℕ → ℂ
  B' : Ω → ℕ → ℂ
  t : Ω → ℝ
  a : Ω → ℝ
  u : Ω → ℝ
  εL : ℤ
  εR : ℤ
  K : Ω → ℝ → ℂ
  modeL : ∀ i, R7Mode (r*s) (B i) (t i) (a i)
  modeR : ∀ i, R7Mode (r*s) (B' i) (t i) (a i)
  discL : let _ := mΩ; ∀ j, discreteBand (r*s) j B (μd j)
  discR : let _ := mΩ; ∀ j, discreteBand (r*s) j B' (μd j)
  cut : let _ := mΩ; ∀ j, μc j ≤ ν
  bands : let _ := mΩ; ∀ j, ∀ᵐ i ∂μc j, |u i| ≤ 4 * (2:ℝ)^(2*j)
  left : let _ := mΩ; R7Synthesis (r*s) εL ν u B
  right : let _ := mΩ; R7Synthesis (r*s) εR ν u B'
  kernel : let _ := mΩ; ∀ j, ∀ X : ℝ, 0 < X → ∀ᵐ i ∂(μd j + μc j),
    R7LogKernel j X (A*(1+|Real.log X|)^L * (max 1 ((4*Real.pi/X)^2))^(a i))
      (fun v => K i (X*Real.exp v))
  formula : let _ := mΩ
    ∀ X : ℝ, 0 < X → ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ →
    Function.support φ ⊆ Set.Icc (-8:ℝ) 8 →
    let G := fun i => r7SpectralIntegral X φ (K i)
    (∀ j, AEStronglyMeasurable G (μd j + μc j)) ∧
      ∀ m n : ℕ, 0 < m → 0 < n →
        geom r s ε (fun w => φ (Real.log (w/X))) m n =
          ∫ i, atom B B' G m n i ∂Measure.sum (fun j => μd j + μc j)

def R7Kuznetsov (A : ℝ) (L : ℕ) : Prop :=
  ∀ r s : ℕ, Odd r → Odd s → r.Coprime s →
    ∀ ε : ℤ, |ε| = 1 → ∀ [NeZero (r*s)], Nonempty (R7Resolution r s ε A L)

theorem r7_geom_pos {F G : ℝ → ℂ} {r : ℕ} (hr : 0 < r) (s : ℕ) (ε : ℤ) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (he : ∀ x, 0 < x → F x = G x) :
    geom r s ε F m n = geom r s ε G m n := by
  unfold geom
  apply tsum_congr
  intro c
  unfold geomTerm
  split
  · rename_i h
    have hp := Nat.pos_of_ne_zero h.2
    dsimp only
    rw [he _ (by positivity)]
  · rfl

theorem r7_trace_profile {r s : ℕ} [NeZero (r*s)] {ε : ℤ} {A : ℝ} {L : ℕ}
    (p : R7Resolution r s ε A L) (hr : 0 < r) {X : ℝ} (hx : 0 < X) (Y : ℝ) (ξ : ℂ) :
    let _ := p.mΩ
    let G := fun i => r7Transform X Y (p.K i) ξ
    (∀ j, AEStronglyMeasurable G (p.μd j + p.μc j)) ∧
      ∀ m n : ℕ, 0 < m → 0 < n →
        geom r s ε (r7ProfileFourier X Y ξ) m n =
          ∫ i, atom p.B p.B' G m n i ∂Measure.sum (fun j => p.μd j + p.μc j) := by
  let _ := p.mΩ
  let φ := fun u => r7ProfileFourier X Y ξ (X*Real.exp u)
  have hφ : φ = r6BoxProfile Y ξ := funext fun u => r6_box_profile_eq Y ξ u hx
  have h₁ : ContDiff ℝ ∞ φ := hφ.symm ▸ r6_box_profile_smooth Y ξ
  have h₂ : Function.support φ ⊆ Set.Icc (-8:ℝ) 8 := hφ.symm ▸ r6_box_profile_support Y ξ
  obtain ⟨hi,ht⟩ := p.formula X hx φ h₁ h₂
  refine ⟨hi,fun m n hm hn => (r7_geom_pos hr s ε hm hn ?_).trans (ht m n hm hn)⟩
  intro w hw
  dsimp only [φ]
  rw [Real.exp_log (by positivity),mul_div_cancel₀ _ hx.ne']

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R7KernelEnvelope

-/
section
open MeasureTheory
open scoped ContDiff
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r7FourierWeight (ξ : ℂ) := ((1+‖ξ‖)^4)⁻¹

theorem r7_fourier_integrable : Integrable r7FourierWeight volume := by
  have hw := integrable_one_add_norm (E := ℂ) (μ := volume) (r := 4)
    (by norm_num [Complex.finrank_real_complex])
  refine hw.congr (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [r7FourierWeight,Real.rpow_neg (show 0 ≤ 1+‖ξ‖ by positivity),Real.rpow_ofNat]

theorem r7_transform_full {X : ℝ} (hX : 0 < X) (Y : ℝ) (kernel : ℝ → ℂ) (ξ : ℂ) :
    r7Transform X Y kernel ξ =
    ∫ u : ℝ, r6BoxProfile Y ξ u * kernel (X*Real.exp u) := by
  unfold r7Transform r7ProfileFourier
  simp_rw [fun u => r6_box_profile_eq Y ξ u hX]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  have h : r6BoxProfile Y ξ u = 0 :=
    not_ne_iff.mp (fun he => hu (r6_box_profile_support Y ξ he))
  rw [h,zero_mul]

def r7KernelWeight (A : ℝ) (L : ℕ) (X Y : ℝ) (ξ : ℂ) :=
  r6BoxEnvelope A L X Y * r7FourierWeight ξ

theorem r7_kernel_weight {A : ℝ} (hA : 0 ≤ A) (L : ℕ) {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    (∀ ξ, 0 ≤ r7KernelWeight A L X Y ξ) ∧ Integrable (r7KernelWeight A L X Y) volume ∧
    (∫ ξ, r7KernelWeight A L X Y ξ) =
      r6BoxEnvelope (A * ∫ ξ, r7FourierWeight ξ) L X Y := by
  refine ⟨fun ξ => ?_,r7_fourier_integrable.const_mul _,?_⟩
  · unfold r7KernelWeight r6BoxEnvelope r7FourierWeight
    positivity
  · unfold r7KernelWeight r6BoxEnvelope
    rw [integral_const_mul]
    ring

theorem r7_kernel_bound {X A C : ℝ} {L j : ℕ} (Y s : ℝ) (hX : 0 < X)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (kernel : ℝ → ℂ)
    (hk : R7LogKernel j X (A*(1+|Real.log X|)^L * (max 1 ((4*Real.pi/X)^2))^s)
      (fun u => kernel (X*Real.exp u))) (ξ : ℂ)
    (hb : ∀ (u : ℝ), ∀ n : ℕ, n ≤ 4 → ‖iteratedDeriv n (r6BoxProfile Y ξ) u‖ ≤
      C / (1+‖ξ‖)^4) :
    ‖r7Transform X Y kernel ξ‖ ≤
      r7KernelWeight (r7KernelConstant*C*A) L X Y ξ / ((2:ℝ)^j)^6 *
        (max 1 ((4*Real.pi/X)^2))^s := by
  have h : 0 ≤ r7KernelConstant := (by norm_num : (0:ℝ) ≤ 1024).trans r7_kernel_constant
  have hY : 1 ≤ (1+|Y|)^10 := one_le_pow₀ (by simp)
  have hh := r7_kernel_decay hX.le (A := C/(1+‖ξ‖)^4) (by positivity) (by positivity)
    (r6_box_profile_smooth Y ξ) (r6_box_profile_support Y ξ) (fun u _ => hb u) hk
  rw [r7_transform_full hX]
  apply hh.trans
  unfold r7KernelWeight r6BoxEnvelope r7FourierWeight
  calc
    _ ≤ (r7KernelConstant * (C/(1+‖ξ‖)^4) *
         (A*(1+|Real.log X|)^L * (max 1 ((4*Real.pi/X)^2))^s) * (1+X)^4 /
         ((2:ℝ)^j)^6) * (1+|Y|)^10 := le_mul_of_one_le_right (by positivity) hY
    _ = _ := by ring

theorem r7_kernel_envelope_of_profile {C : ℝ} (hC : 1 ≤ C)
    (hb : ∀ (Y : ℝ) (ξ : ℂ) (u : ℝ), ∀ n : ℕ, n ≤ 4 →
      ‖iteratedDeriv n (r6BoxProfile Y ξ) u‖ ≤ C / (1+‖ξ‖)^4)
    (L : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ A' : ℝ, 0 ≤ A' ∧ ∀ X Y : ℝ, 0 < X → ∃ W : ℂ → ℝ,
    (∀ ξ,0 ≤ W ξ) ∧ Integrable W volume ∧ (∫ ξ,W ξ) ≤ r6BoxEnvelope A' L X Y ∧
    ∀ (j : ℕ) (s : ℝ) (kernel : ℝ → ℂ),
    R7LogKernel j X (A*(1+|Real.log X|)^L * (max 1 ((4*Real.pi/X)^2))^s)
      (fun u => kernel (X*Real.exp u)) →
    ∀ ξ, ‖r7Transform X Y kernel ξ‖ ≤ W ξ / ((2:ℝ)^j)^6 * (max 1 ((4*Real.pi/X)^2))^s := by
  have h : 0 ≤ r7KernelConstant := (by norm_num : (0:ℝ) ≤ 1024).trans r7_kernel_constant
  have h₀ : 0 ≤ r7KernelConstant*C*A := by positivity
  have h₁ : 0 ≤ ∫ ξ, r7FourierWeight ξ := integral_nonneg (fun ξ => by
    unfold r7FourierWeight
    positivity)
  refine ⟨r7KernelConstant*C*A*(∫ ξ, r7FourierWeight ξ),by positivity,fun X Y hx => ?_⟩
  obtain ⟨hw,hi,he⟩ := r7_kernel_weight h₀ L hx Y
  exact ⟨_,hw,hi,he.le,fun j s kernel hk ξ =>
    r7_kernel_bound Y s hx hA (zero_le_one.trans hC) kernel hk ξ (hb Y ξ)⟩

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6BoxLine

-/
section
open Filter MeasureTheory
open scoped FourierTransform SchwartzMap ContDiff
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal
noncomputable section
open LineDeriv

variable {f : ℝ → ℝ → ℂ → ℂ}

theorem R6BoxAtom.fourier_line (h : R6BoxAtom f) (v : ℂ) :
    ∃ g : ℝ → ℝ → ℂ → ℂ, R6BoxAtom g ∧ ∀ (Y u : ℝ) (ξ : ℂ),
      |inner ℝ ξ v| * ‖𝓕 (f Y u) ξ‖ ≤ ‖𝓕 (g Y u) ξ‖ := by
  obtain ⟨g,hg,hd⟩ := h.line v
  refine ⟨g,hg,?_⟩
  intro Y u ξ
  have heq : ∂_{v} (h.schwartz Y u) = hg.schwartz Y u := by
    apply SchwartzMap.ext
    intro z
    rw [SchwartzMap.lineDerivOp_apply]
    exact (hd Y u z).lineDeriv
  have ht : Function.HasTemperateGrowth (inner ℝ · v) :=
    ((innerSL ℝ).flip v).hasTemperateGrowth
  have hf := SchwartzMap.fourier_lineDerivOp_eq (h.schwartz Y u) v
  rw [heq] at hf
  change |inner ℝ ξ v| * ‖𝓕 (h.schwartz Y u) ξ‖ ≤ ‖𝓕 (hg.schwartz Y u) ξ‖
  rw [hf,smul_apply,SchwartzMap.smulLeftCLM_apply_apply ht,norm_smul,norm_smul,
    Real.norm_eq_abs,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_two]
  exact le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three])

theorem R6BoxAtom.fourier_bound (h : R6BoxAtom f) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (Y u : ℝ) (ξ : ℂ), ‖𝓕 (f Y u) ξ‖ ≤ A := by
  obtain ⟨m,hm,hm'⟩ := h.majorant
  refine ⟨max 1 (∫ z, m z),le_max_left _ _,?_⟩
  intro Y u ξ
  exact (Real.norm_fourier_le_integral_norm _ _).trans
    ((integral_mono (h.integrable _ _).norm hm (hm' Y u)).trans (le_max_right _ _))

theorem R6BoxAtom.fourier_moment (n : ℕ) (v : ℂ) (h : R6BoxAtom f) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (Y u : ℝ) (ξ : ℂ),
      |inner ℝ ξ v|^n * ‖𝓕 (f Y u) ξ‖ ≤ A := by
  induction n generalizing f with
  | zero => simpa only [pow_zero,one_mul] using h.fourier_bound
  | succ n ih =>
    obtain ⟨g,hg,hd⟩ := h.fourier_line v
    obtain ⟨A,hA,hg'⟩ := ih hg
    refine ⟨A,hA,?_⟩
    intro Y u ξ
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hd Y u ξ) (by positivity)).trans (hg' Y u ξ)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R6BoxProfileEnd

-/
section
open Filter MeasureTheory
open scoped FourierTransform SchwartzMap ContDiff
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal
noncomputable section

theorem R6BoxAtom.fourier_decay {f : ℝ → ℝ → ℂ → ℂ} (h : R6BoxAtom f) (n : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (Y u : ℝ) (ξ : ℂ),
      ‖𝓕 (f Y u) ξ‖ ≤ A/(1+‖ξ‖)^n := by
  obtain ⟨A,hA,h₀⟩ := h.fourier_bound
  obtain ⟨B,hB,h₁⟩ := h.fourier_moment n 1
  obtain ⟨C,hC,h₂⟩ := h.fourier_moment n Complex.I
  refine ⟨3^n*(A+B+C),one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (by linarith),?_⟩
  intro Y u ξ
  let M := max 1 (max |ξ.re| |ξ.im|)
  have hm : 1 ≤ M := le_max_left _ _
  have hξ : 1+‖ξ‖ ≤ 3*M := by
    have hr : |ξ.re| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hi : |ξ.im| ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    linarith [Complex.norm_le_abs_re_add_abs_im ξ]
  have hm' : M^n * ‖𝓕 (f Y u) ξ‖ ≤ A+B+C := by
    unfold M
    rcases max_choice 1 (max |ξ.re| |ξ.im|) with h'|h'
    · rw [h',one_pow,one_mul]
      exact (h₀ Y u ξ).trans (by linarith)
    rw [h']
    rcases max_choice |ξ.re| |ξ.im| with he|he
    · rw [he,show ξ.re = inner ℝ ξ 1 by simp]
      exact (h₁ Y u ξ).trans (by linarith)
    · rw [he,show ξ.im = inner ℝ ξ Complex.I by simp [Complex.mul_re]]
      exact (h₂ Y u ξ).trans (by linarith)
  rw [le_div_iff₀ (by positivity),mul_comm]
  calc
    _ ≤ (3*M)^n * ‖𝓕 (f Y u) ξ‖ := by gcongr
    _ ≤ _ := by rw [mul_pow,mul_assoc]; gcongr

theorem r6_box_profile_decay (n m : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (Y : ℝ) (ξ : ℂ) (u : ℝ),
      ‖iteratedDeriv n (r6BoxProfile Y ξ) u‖ ≤ A/(1+‖ξ‖)^m := by
  obtain ⟨g,hg,hg'⟩ := r6_box_core.iterate n
  obtain ⟨A,hA,hg''⟩ := hg.fourier_decay m
  refine ⟨A,hA,?_⟩
  intro Y ξ u
  change ‖iteratedDeriv n (fun t => 𝓕 (r6BoxCore Y t) ξ) u‖ ≤ _
  rw [hg']
  exact hg'' Y u ξ

theorem r6_box_profile_uniform (n m : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (Y : ℝ) (ξ : ℂ) (u : ℝ), ∀ j : ℕ, j ≤ n →
      ‖iteratedDeriv j (r6BoxProfile Y ξ) u‖ ≤ A/(1+‖ξ‖)^m := by
  induction n with
  | zero =>
    obtain ⟨A,hA,ha⟩ := r6_box_profile_decay 0 m
    exact ⟨A,hA,fun Y ξ u j hj => by rw [Nat.eq_zero_of_le_zero hj]; exact ha Y ξ u⟩
  | succ n ih =>
    obtain ⟨A,hA,ha⟩ := ih
    obtain ⟨B,hB,hb⟩ := r6_box_profile_decay (n+1) m
    refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
    intro Y ξ u j hj
    rcases Nat.eq_or_lt_of_le hj with he|he
    · rw [he]
      exact (hb Y ξ u).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
    · exact (ha Y ξ u j (Nat.le_of_lt_succ he)).trans
        (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))

theorem r6_box_profile_bound :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (Y : ℝ) (ξ : ℂ) (u : ℝ), |u| ≤ 8 → ∀ n : ℕ, n ≤ 4 →
      ‖iteratedDeriv n (r6BoxProfile Y ξ) u‖ ≤ A*(1+|Y|)^10/(1+‖ξ‖)^4 := by
  obtain ⟨A,hA,h⟩ := r6_box_profile_uniform 4 4
  refine ⟨A,hA,?_⟩
  intro Y ξ u _ n hn
  exact (h Y ξ u n hn).trans (div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (zero_le_one.trans hA) (one_le_pow₀ (by simp))) (by positivity))

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R7End

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

theorem r7_bessel_eq {ρ σ z C : ℕ} {U V : ℝ} (k : ℕ) (hr : 0 < ρ)
    (hs : 0 < σ) (hz : 0 < z) (hc : 0 < C) (hu : 0 < U) (hv : 0 < V) :
    bessel (2^k*U*V) (ρ*(z*σ):ℕ) ((C:ℝ)/z) ρ =
      ((4*Real.pi)/(xScale ρ σ k C U V))^2 := by
  have hx := xScale_pos hr hs k (by positivity : 0 < (C:ℝ)) hu hv
  have ht := xScale_bessel hr (Nat.mul_pos hz hs) k (by positivity : 0 < (C:ℝ)/z) hu hv
  rw [(scales_reindex ρ σ z k hz 1 C 1 U V).1] at ht
  rw [div_pow,eq_div_iff (by positivity),mul_comm]
  exact ht

set_option maxHeartbeats 1200000 in
theorem r7_all_boxes {A : ℝ} {L : ℕ} (hA : 0 ≤ A) (h : R7Local) (hk : R7Kuznetsov A L) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k : ℕ, R6BoxInput D L k := by
  obtain ⟨C₀,hC₀,hφ⟩ := r6_box_profile_uniform 4 4
  obtain ⟨D,hD,hb⟩ := r7_kernel_envelope_of_profile hC₀ hφ L hA
  refine ⟨D,hD,?_⟩
  intro k N C e ρ σ z hn hN hc hC he he' ho hρ hσ hr hr' hs hz hz' hodd hcop hlevel
    t τ ht hτ U V hU hV hu hur hvr hX S T hS hT
  let X := xScale ρ σ k C U V
  let Y := dualScale τ e σ C N U
  have hx : 0 < X := xScale_pos hρ.pos hσ.pos k (by positivity) hS.pos hT.pos
  have ha : |τ*t| = 1 := by rcases ht with rfl|rfl <;> rcases hτ with rfl|rfl <;> norm_num
  have : NeZero (ρ*(z*σ)) := ⟨hodd.pos.ne'⟩
  obtain ⟨p⟩ := hk ρ (z*σ) hρ (hodd.of_dvd_nat (dvd_mul_left _ _)) hcop _ ha
  let _ := p.mΩ
  let _ := p.mS
  obtain ⟨W,hw,hi,hw',hB⟩ := hb X Y hx
  have h₁ := fun i => (p.modeL i).out hodd h
  have h₂ := fun i => (p.modeR i).out hodd h
  have hεL := p.left.sign
  have hεR := p.right.sign
  refine ⟨p.Ω,p.mΩ,p.mS,p.μd,p.μc,p.ν,p.B,p.B',p.t,p.a,p.u,p.εL,p.εR,
    fun ξ i => r7Transform X Y (p.K i) ξ,W,fun i => (h₁ i).2.2,fun i => (h₂ i).2.2,
    p.discL,p.discR,p.cut,p.bands,by intro hz₁;simp [hz₁] at hεL,by intro hz₂;simp [hz₂] at hεR,⟨p.left.analysis⟩,⟨p.right.analysis⟩,
    fun i => (h₁ i).1,fun i => (h₁ i).2.1,fun ξ => (r7_trace_profile p hρ.pos hx Y ξ).1,
    hw,hi,?_,?_,hw'⟩
  · intro ξ j
    rw [r7_bessel_eq k hρ.pos hσ.pos hz' hc hS.pos hT.pos]
    filter_upwards [p.kernel j X hx] with i hi
    exact hB j (p.a i) (p.K i) hi ξ
  · intro ξ m hm n hnt
    exact (r7_trace_profile p hρ.pos hx Y ξ).2 m (2^k*n) (Nat.pos_of_ne_zero (hS.ne_zero hm))
      (Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero (hT.ne_zero hnt)))

theorem frozen_of_local_and_trace (h : R7Local)
    (hk : ∃ A : ℝ, 0 ≤ A ∧ ∃ L : ℕ, R7Kuznetsov A L) : Frozen := by
  obtain ⟨A,hA,L,hK⟩ := hk
  obtain ⟨D,hD,hd⟩ := r7_all_boxes hA h hK
  exact frozen_of_box hD (Eventually.of_forall hd)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R7BesselMeas

-/
section
open Filter MeasureTheory
open scoped FourierTransform SchwartzMap ContDiff
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {K : Ω → ℝ → ℂ} {φ : ℝ → ℂ}

theorem r7_spectral_integral_measurable (hK : Measurable (Function.uncurry K))
    (hφ : Measurable φ) (X : ℝ) :
    StronglyMeasurable (fun i => r7SpectralIntegral X φ (K i)) := by
  have hp : Measurable (fun p : Ω × ℝ => (p.1, X*Real.exp p.2)) := by fun_prop
  have hm : Measurable (fun p : Ω × ℝ => φ p.2 * K p.1 (X*Real.exp p.2)) :=
    (hφ.comp measurable_snd).mul (hK.comp hp)
  exact hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Icc (-8:ℝ) 8))

theorem r7_spectral_integral_ae (hK : Measurable (Function.uncurry K))
    (hφ : ContDiff ℝ ∞ φ) (X : ℝ) (μd μc : ℕ → Measure Ω) :
    ∀ j, AEStronglyMeasurable (fun i => r7SpectralIntegral X φ (K i)) (μd j + μc j) :=
  fun _ => (r7_spectral_integral_measurable hK hφ.continuous.measurable X).aestronglyMeasurable

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R7Reality

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open scoped ContDiff

theorem r7_kl_real (q : ℕ) [NeZero q] (m n : ZMod q) :
    conj (kloostermanSum q m n) = kloostermanSum q m n := by
  have h : conj (kloostermanSum q m n) = kloostermanSum q (-m) (-n) := by
    rw [kloostermanSum,map_sum,kloostermanSum]
    apply sum_congr rfl
    intro u _
    rw [← AddChar.map_neg_eq_conj,neg_add,neg_mul,neg_mul]
  have ht := kloostermanSum_transfer_unit q m (-n) (-1)
  rw [Units.val_neg,Units.val_one,neg_one_mul,neg_one_mul,neg_neg] at ht
  exact h.trans ht.symm

theorem r7_geom_real (r s : ℕ) (ε : ℤ) (φ : ℝ → ℂ) (m n : ℕ) :
    conj (geom r s ε φ m n) = geom r s ε (fun x => conj (φ x)) m n := by
  rw [geom,Complex.conj_tsum,geom]
  apply tsum_congr
  intro c
  unfold geomTerm
  split
  · simp only [map_div₀,map_mul,r7_kl_real,Complex.conj_ofReal]
  · exact map_zero _

theorem r7_transform_conj (X : ℝ) (φ K : ℝ → ℂ) :
    conj (r7SpectralIntegral X (fun v => conj (φ v)) K) =
    r7SpectralIntegral X φ (fun w => conj (K w)) := by
  rw [r7SpectralIntegral,← integral_conj,r7SpectralIntegral]
  simp only [map_mul,starRingEnd_self_apply]

 
 
theorem r7_trace_conj {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {r s : ℕ} {ε : ℤ} {B B' : Ω → ℕ → ℂ} {K : Ω → ℝ → ℂ}
    {X : ℝ} {φ : ℝ → ℂ} {m n : ℕ}
    (h : geom r s ε (fun w => conj (φ (Real.log (w/X)))) m n =
      ∫ i, r7SpectralIntegral X (fun v => conj (φ v)) (K i) *
        (conj (B i m)*B' i n) ∂ν) :
    geom r s ε (fun w => φ (Real.log (w/X))) m n =
      ∫ i, atom B B' (fun i => r7SpectralIntegral X φ (fun w => conj (K i w))) m n i ∂ν := by
  have h' := congrArg (fun x : ℂ => conj x) h
  rw [r7_geom_real,← integral_conj] at h'
  simp only [map_mul,starRingEnd_self_apply,r7_transform_conj] at h'
  exact h'

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R7Norm

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

 
 
def r7HolRho {N k : ℕ} (f : PeterssonCuspSpace N k) (m : ℕ) : ℂ :=
  peterssonInfinityCoefficient f m / (((4*Real.pi*m:ℝ)^((k:ℝ)/2):ℝ):ℂ)

theorem r7_hol_scale {k m : ℕ} (hk : 2 ≤ k) (hm : 0 < m) :
    Real.sqrt ((k:ℝ)-1) * Real.sqrt (peterssonCoefficientWeight k m) *
      (4*Real.pi*m:ℝ)^((k:ℝ)/2) =
    Real.sqrt (4*Real.pi*Real.Gamma k) * Real.sqrt m := by
  have h₁ : (2:ℝ) ≤ k := by exact_mod_cast hk
  have h₂ : 0 < (k:ℝ)-1 := by linarith
  have h₃ := Real.Gamma_pos_of_pos (by positivity : 0 < (k:ℝ))
  have he := Real.Gamma_add_one h₂.ne'
  rw [sub_add_cancel] at he
  have h₄ : 0 < 4*Real.pi*m := by positivity
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt h₂.le,Real.sq_sqrt (peterssonCoefficientWeight_nonneg hk hm),
    mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),peterssonCoefficientWeight,he,
    ← Real.rpow_mul_natCast h₄.le,one_div,Real.inv_rpow h₄.le]
  rw [show (k:ℝ)/2 * (↑(2:ℕ):ℝ) = k by push_cast;ring,
    Real.rpow_sub h₄,Real.rpow_one]
  have h₅ := Real.rpow_pos_of_pos h₄ (k:ℝ)
  field_simp

theorem r7_hol_norm {N k m : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (f : PeterssonCuspSpace N k) :
    holCoeff f m =
      (Real.sqrt (4*Real.pi*Real.Gamma k):ℂ) * (Real.sqrt m:ℂ) * r7HolRho f m := by
  unfold holCoeff r7HolRho
  rw [← Complex.ofReal_mul,← r7_hol_scale hk hm,Complex.ofReal_mul,Complex.ofReal_mul]
  have hp : (((4*Real.pi*m:ℝ)^((k:ℝ)/2):ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp

theorem r7_hol_pair {N k m n : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (hn : 0 < n)
    (f g : PeterssonCuspSpace N k) :
    conj (holCoeff f m) * holCoeff g n =
      (4*(Real.pi:ℂ)) * ((Real.Gamma k:ℂ) * (Real.sqrt ((m:ℝ)*n):ℂ) *
        (conj (r7HolRho f m)*r7HolRho g n)) := by
  rw [r7_hol_norm hk hm,r7_hol_norm hk hn,Real.sqrt_mul (by positivity : 0 ≤ (m:ℝ))]
  have h₀ := Real.Gamma_pos_of_pos (show (0:ℝ) < k by exact_mod_cast (by omega : 0 < k))
  have h : (Real.sqrt (4*Real.pi*Real.Gamma k):ℂ)^2 = 4*(Real.pi:ℂ)*(Real.Gamma k:ℂ) :=
    by exact_mod_cast Real.sq_sqrt (show 0 ≤ 4*Real.pi*Real.Gamma k by positivity)
  simp only [map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
  linear_combination (↑(Real.sqrt (m:ℝ)) * ↑(Real.sqrt (n:ℝ)) *
    conj (r7HolRho f m) * r7HolRho g n) * h

def r7WaveRho (h : ℝ) (B : ℕ → ℂ) (m : ℕ) : ℂ :=
  (Real.sqrt h : ℂ) * B m / (2 * (Real.sqrt m:ℂ))

theorem r7_wave_pair {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (B B' : ℕ → ℂ) {h : ℝ}
    (hp : 0 < h) : conj (B m) * B' n =
      4 * ((Real.sqrt ((m:ℝ)*n):ℂ) / (h:ℂ) * (conj (r7WaveRho h B m)*r7WaveRho h B' n)) := by
  rw [Real.sqrt_mul (by positivity : 0 ≤ (m:ℝ))]
  simp only [r7WaveRho,map_div₀,map_mul,map_ofNat,Complex.conj_ofReal,Complex.ofReal_mul]
  have h₁ : (Real.sqrt h:ℂ)^2 = (h:ℂ) := by exact_mod_cast Real.sq_sqrt hp.le
  have h₂ := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity : 0 < (m:ℝ))).ne'
  have h₃ := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity : 0 < (n:ℝ))).ne'
  have h₄ := Complex.ofReal_ne_zero.mpr hp.ne'
  field_simp
  <;> linear_combination -4*conj (B m) * B' n * h₁

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R7Classical

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open scoped ContDiff

 

 
inductive R7ModePair (N : ℕ) : (ℕ → ℂ) → (ℕ → ℂ) → ℝ → ℝ → Prop
| hol {k : ℕ} (hk : 2 ≤ k) (f g : PeterssonCuspSpace N k) (hf : f ≠ 0) (hg : g ≠ 0)
    (t : ℝ) (he : holEigen f t) (he' : holEigen g t) :
    R7ModePair N (holCoeff f) (holCoeff g) t 0
| maass (f g : ℍ → ℂ) (t u s : ℝ) (hf : R7Cusp N f t u s) (hg : R7Cusp N g t u s)
    (ε τ : ℤ) (hε : Odd ε) (hτ : Odd τ)
    (B B' : ℕ → ℂ) (hB : whittakerTable f ε B (r7K u s))
    (hB' : whittakerTable g τ B' (r7K u s)) : R7ModePair N B B' t s
| wave {q : ℕ} (χ : DirichletCharacter ℂ q) (u : ℝ) (f : ℍ → ℂ)
    (hf : characterBasisMember N χ u f) (A A' : ℤ → ℂ)
    (h₁ : exactChart N f A u) (h₂ : exactChart N f A' u)
    (ε τ : ℤ) (hε : |ε| = 1) (hτ : |τ| = 1) :
    R7ModePair N (fun n => conj (A (ε*n)) / (Real.sqrt (Real.cosh (Real.pi*u)):ℂ))
      (fun n => conj (A' (τ*n)) / (Real.sqrt (Real.cosh (Real.pi*u)):ℂ))
      (twistedEigen χ u) 0

| bounded (B B' : ℕ → ℂ) (t : ℝ) (ht : |t| ≤ 2)
    (h : Odd N → ∀ n, Odd n → ∀ j : ℕ, B (2^j*n) = (heckePrimePower t j : ℂ) * B n)
    (h' : Odd N → ∀ n, Odd n → ∀ j : ℕ, B' (2^j*n) = (heckePrimePower t j : ℂ) * B' n) :
    R7ModePair N B B' t 0

theorem R7ModePair.split {N : ℕ} (hn : Odd N) {B B' : ℕ → ℂ} {t s : ℝ}
    (p : R7ModePair N B B' t s) : R7Mode N B t s ∧ R7Mode N B' t s := by
  cases p with
  | hol hk f g hf hg t he he' =>
    exact ⟨.hol hk f hf t he,.hol hk g hg t he'⟩
  | maass f g t u s hf hg ε τ hε hτ B B' hB hB' =>
    exact ⟨.maass f t u s hf ε hε B hB,.maass g t u s hg τ hτ B' hB'⟩
  | bounded _ _ _ ht h h' => exact ⟨.eis _ _ ht (h hn),.eis _ _ ht (h' hn)⟩
  | wave χ u f hf A A' h₁ h₂ ε τ hε hτ =>
    have ha := twistedEigen_abs χ u (hf.odd hn)
    refine ⟨.eis _ _ ha ?_,.eis _ _ ha ?_⟩
    · intro n ho j
      rw [hf.chart hn h₁ hε ho,map_mul,Complex.conj_ofReal,mul_div_assoc]
    · intro n ho j
      rw [hf.chart hn h₂ hτ ho,map_mul,Complex.conj_ofReal,mul_div_assoc]

structure R7Classical (r s : ℕ) [NeZero (r*s)] (ε : ℤ) where
  Ω : Type
  mΩ : MeasurableSpace Ω
  mS : @MeasurableSingletonClass Ω mΩ
  μd : ℕ → @Measure Ω mΩ
  μc : ℕ → @Measure Ω mΩ
  ν : @Measure Ω mΩ
  B : Ω → ℕ → ℂ
  B' : Ω → ℕ → ℂ
  t : Ω → ℝ
  a : Ω → ℝ
  u : Ω → ℝ
  εL : ℤ
  εR : ℤ
  K : Ω → ℝ → ℂ
  modes : ∀ i, R7ModePair (r*s) (B i) (B' i) (t i) (a i)
  discL : let _ := mΩ; ∀ j, discreteBand (r*s) j B (μd j)
  discR : let _ := mΩ; ∀ j, discreteBand (r*s) j B' (μd j)
  cut : let _ := mΩ; ∀ j, μc j ≤ ν
  bands : let _ := mΩ; ∀ j, ∀ᵐ i ∂μc j, |u i| ≤ 4 * (2:ℝ)^(2*j)
  left : let _ := mΩ; R7Synthesis (r*s) εL ν u B
  right : let _ := mΩ; R7Synthesis (r*s) εR ν u B'
  meas : let _ := mΩ; Measurable (fun p : Ω × ℝ => K p.1 (Real.exp p.2))
  kernel : let _ := mΩ; ∀ j, ∀ᵐ i ∂(μd j + μc j), R7BesselBand j (a i) (K i)
  formula : let _ := mΩ
    ∀ X : ℝ, 0 < X → ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ →
    Function.support φ ⊆ Set.Icc (-8:ℝ) 8 →
    ∀ m n : ℕ, 0 < m → 0 < n →
      geom r s ε (fun w => φ (Real.log (w/X))) m n =
        ∫ i, r7SpectralIntegral X φ (K i) * (conj (B i m)*B' i n)
          ∂Measure.sum (fun j => μd j + μc j)

def R7ClassicalTrace : Prop :=
  ∀ r s : ℕ, Odd r → Odd s → r.Coprime s →
    ∀ ε : ℤ, |ε| = 1 → ∀ [NeZero (r*s)], Nonempty (R7Classical r s ε)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R7Apply

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open scoped ContDiff

def R7BesselEstimate (A : ℝ) : Prop :=
  ∀ (j : ℕ) (a : ℝ) (K : ℝ → ℂ), R7BesselBand j a K →
      ∀ X : ℝ, 0 < X →
        R7LogKernel j X (A*(1+|Real.log X|)^1 * (max 1 ((4*Real.pi/X)^2))^a)
          (fun u => K (X*Real.exp u))

theorem r7_transform_meas {Ω : Type} [MeasurableSpace Ω] {K : Ω → ℝ → ℂ} {φ : ℝ → ℂ}
    (hK : Measurable (fun p : Ω × ℝ => K p.1 (Real.exp p.2))) (hφ : ContDiff ℝ ∞ φ)
    {X : ℝ} (hx : 0 < X) (μ : Measure Ω) :
    AEStronglyMeasurable (fun i => r7SpectralIntegral X φ (fun w => conj (K i w))) μ := by
  have hp : Measurable (fun p : Ω × ℝ => (p.1,Real.log X+p.2)) := by fun_prop
  have hm : Measurable (fun p : Ω × ℝ => φ p.2 * conj (K p.1 (X*Real.exp p.2))) := by
    have hv := Complex.continuous_conj.measurable.comp (hK.comp hp)
    simp only [Function.comp_def,Real.exp_add,Real.exp_log hx] at hv
    exact (hφ.continuous.measurable.comp measurable_snd).mul hv
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict
    (Set.Icc (-8:ℝ) 8))).aestronglyMeasurable

def R7Classical.convert {r s : ℕ} [NeZero (r*s)] {ε : ℤ}
    (p : R7Classical r s ε) (hodd : Odd (r*s)) {A : ℝ} (hb : R7BesselEstimate A) :
    R7Resolution r s ε A 1 := by
  let _ := p.mΩ
  let _ := p.mS
  refine ⟨p.Ω,p.mΩ,p.mS,p.μd,p.μc,p.ν,p.B,p.B',p.t,p.a,p.u,p.εL,p.εR,
    fun i w => conj (p.K i w),fun i => ((p.modes i).split hodd).1,
    fun i => ((p.modes i).split hodd).2,p.discL,p.discR,p.cut,p.bands,p.left,p.right,?_,?_⟩
  · intro _ j X hx
    filter_upwards [p.kernel j] with i hi
    exact hb j _ _ hi.conj X hx
  · intro _ X hx φ hφ hs G
    refine ⟨fun j => r7_transform_meas p.meas hφ hx _,?_⟩
    intro m n hm hn
    have hc : ContDiff ℝ ∞ (fun v => conj (φ v)) :=
      Complex.conjCLE.toContinuousLinearMap.contDiff.comp hφ
    have hd : Function.support (fun v => conj (φ v)) ⊆ Set.Icc (-8:ℝ) 8 := by
      intro v hv
      apply hs
      exact fun he => hv (by simp [he])
    exact r7_trace_conj (p.formula X hx _ hc hd m n hm hn)

theorem r7_resolution {A : ℝ} (hb : R7BesselEstimate A) (h : R7ClassicalTrace) :
    R7Kuznetsov A 1 := by
  intro r s hr hs hc ε he inst
  obtain ⟨p⟩ := h r s hr hs hc ε he
  exact ⟨p.convert (hr.mul hs) hb⟩

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R7Factors

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

def r7HolKernel (k : ℕ) (x : ℝ) := ((4*(Real.pi:ℂ)^2)⁻¹)*r7BesselHol k x
def r7WaveKernel (K : ℝ → ℂ) (x : ℝ) := (4:ℂ)⁻¹*K x

theorem r7_hol_band {j k : ℕ} (hk : k ∈ weightSet j) :
    R7BesselBand j 0 (r7HolKernel k) := by
  refine (R7BesselBand.hol k hk).scale _ ?_
  rw [norm_inv,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_ofNat]
  exact inv_le_one_of_one_le₀ (by nlinarith [Real.pi_gt_three])

theorem r7_wave_band {j : ℕ} {a : ℝ} {K : ℝ → ℂ} (hk : R7BesselBand j a K) :
    R7BesselBand j a (r7WaveKernel K) := by
  refine hk.scale _ ?_
  rw [norm_inv,Complex.norm_ofNat]
  norm_num

theorem r7_transform_scale (X : ℝ) (φ K : ℝ → ℂ) (c : ℂ) :
    r7SpectralIntegral X φ (fun w => c*K w) = c*r7SpectralIntegral X φ K := by
  unfold r7SpectralIntegral
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall (fun _ => mul_left_comm _ _ _))

theorem r7_hol_factor {N k m n : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (hn : 0 < n)
    (f g : PeterssonCuspSpace N k) (X : ℝ) (φ : ℝ → ℂ) :
    r7SpectralIntegral X φ (r7HolKernel k) * (conj (holCoeff f m)*holCoeff g n) =
      r7SpectralIntegral X φ (fun x => 4*Complex.I^k*Complex.besselJ (↑(k-1:ℕ):ℂ) x) *
        ((Real.Gamma k:ℂ) * (Real.sqrt ((m:ℝ)*n):ℂ) *
          (conj (r7HolRho f m)*r7HolRho g n)) := by
  have he : r7HolKernel k = fun x : ℝ =>
      (4*(Real.pi:ℂ))⁻¹ * (4*Complex.I^k*Complex.besselJ (↑(k-1:ℕ):ℂ) x) := by
    funext x
    unfold r7HolKernel r7BesselHol
    have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  rw [he,r7_transform_scale,r7_hol_pair hk hm hn]
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

theorem r7_wave_factor {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (B B' : ℕ → ℂ) {h : ℝ}
    (hp : 0 < h) (X : ℝ) (φ K : ℝ → ℂ) :
    r7SpectralIntegral X φ (r7WaveKernel K) * (conj (B m)*B' n) =
      r7SpectralIntegral X φ K * ((Real.sqrt ((m:ℝ)*n):ℂ) / (h:ℂ) *
        (conj (r7WaveRho h B m)*r7WaveRho h B' n)) := by
  unfold r7WaveKernel
  rw [r7_transform_scale,r7_wave_pair hm hn B B' hp]
  ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8WaveData

-/
section
open MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section

structure R8Spectrum (Ω : Type) [MeasurableSpace Ω] where
  H : ℕ → Type
  fH : ∀ k, Fintype (H k)
  I : Type
  E : Type
  fE : Fintype E
  hol : ∀ k, H k → Ω
  ord : I → Ω
  exc : E → Ω
  u : Ω → ℝ
  a : Ω → ℝ
  w : Ω → ℕ
  ν : Measure Ω
  mu : Measurable u
  ma : Measurable a
  mw : Measurable w
  discrete : ∀ T : ℝ, Set.Finite {i : I | |u (ord i)| ≤ T}
  holData : ∀ k, 2 ≤ k → ∀ i, w (hol k i) = k ∧ a (hol k i) = 0
  ordData : ∀ i, w (ord i) = 0 ∧ a (ord i) = 0
  excData : ∀ i, w (exc i) = 0 ∧ u (exc i) = 0 ∧ 0 ≤ a (exc i)
  waveData : ∀ᵐ i ∂ν, w i = 0 ∧ a i = 0

namespace R8Spectrum

variable {Ω : Type} [MeasurableSpace Ω] (p : R8Spectrum Ω)

local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.H k₀) := p₀.fH k₀
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) : Fintype p₀.E := p₀.fE

def mass : Measure Ω :=
  (Measure.sum fun k : {k : ℕ | 2 ≤ k} => maassBand (p.hol k)) +
  (Measure.sum fun i => Measure.dirac (p.ord i)) + maassBand p.exc + p.ν

abbrev shell (j : ℕ) := r7OrdShell (p.u ∘ p.ord) j

theorem shell_finite (j : ℕ) : (p.shell j).Finite := by
  apply (p.discrete (4*(2:ℝ)^(2*j))).subset
  intro i hi
  exact hi.2.le

local instance shellFintype (j : ℕ) : Fintype (p.shell j) := (p.shell_finite j).fintype

def μd (j : ℕ) : Measure Ω := holBand p.hol j +
  maassBand (fun i : p.shell j => p.ord i) + (if j=0 then maassBand p.exc else 0)

def μc : ℕ → Measure Ω := r7WaveCut p.ν p.u

theorem total : Measure.sum (fun j => p.μd j + p.μc j) = p.mass := by
  unfold mass μc
  rw [r7_spectral_mass p.μd p.ν p.mu]
  unfold μd
  rw [← Measure.sum_add_sum,← Measure.sum_add_sum,r7_hol_sum,r7_exc_sum]
  exact congrArg (fun x : Measure Ω =>
    (Measure.sum fun k : {k : ℕ | 2 ≤ k} => maassBand (p.hol k)) + x + maassBand p.exc + p.ν)
    (r7_ord_sum (p.u ∘ p.ord) p.ord)

def order (i : Ω) := (p.u i:ℂ) + (p.a i:ℂ)*Complex.I

def K (ε : ℤ) (i : Ω) (x : ℝ) : ℂ :=
  if p.w i = 0 then
    r7WaveKernel (if ε = 1 then r7BesselJ (p.order i) else r7BesselK (p.order i)) x
  else if ε = 1 then r7HolKernel (p.w i) x else 0

structure Expansion (N : ℕ) (ε : ℤ) (B : Ω → ℕ → ℂ) where
  F : ∀ k, p.H k → PeterssonCuspSpace N k
  f : p.I → ℍ → ℂ
  g : p.E → ℍ → ℂ
  holOrtho : ∀ k, 2 ≤ k → orthogonalFamily (F k)
  ordOrtho : ∀ S : Set p.I, ∀ [Fintype S], maassFamily N (fun i : S => f i)
  excOrtho : maassFamily N g
  holTable : ∀ k, 2 ≤ k → ∀ i, B (p.hol k i) = holCoeff (F k i)
  ordTable : ∀ i, whittakerTable (f i) ε (B (p.ord i)) (ordinaryK (p.u (p.ord i)))
  excTable : ∀ i, whittakerTable (g i) ε (B (p.exc i)) (exceptionalK (p.a (p.exc i)))

end R8Spectrum
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8OrthoGram

-/
section
open MeasureTheory UpperHalfPlane Finset
open scoped UpperHalfPlane ComplexConjugate ENNReal
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section

structure R8Gram (N k : ℕ) {ι : Type*} (f : ι → ℍ → ℂ) : Prop where
  unit : ∀ i, (∫ z, petersson (k:ℤ) (f i) (f i) z ∂levelMeasure N) = 1
  orth : ∀ i j, i ≠ j → (∫ z, petersson (k:ℤ) (f i) (f j) z ∂levelMeasure N) = 0

variable {N k : ℕ} {ι κ : Type*} {f : ι → ℍ → ℂ}

theorem R8Gram.comp (h : R8Gram N k f) {e : κ → ι} (he : Function.Injective e) :
    R8Gram N k (fun i => f (e i)) :=
  ⟨fun i => h.unit (e i),fun i j hn => h.orth (e i) (e j) (he.ne hn)⟩

theorem R8Gram.integrable (h : R8Gram N k f) (hc : ∀ i, Continuous (f i)) (i j : ι) :
    Integrable (petersson (k:ℤ) (f i) (f j)) (levelMeasure N) := by
  have hd (l : ι) : Integrable (petersson (k:ℤ) (f l) (f l)) (levelMeasure N) := by
    by_contra hn
    exact one_ne_zero ((h.unit l).symm.trans (integral_undef hn))
  apply ((hd i).norm.add (hd j).norm).mono' (petersson_continuous _ (hc i) (hc j)).aestronglyMeasurable
  filter_upwards with z
  simp only [Pi.add_apply,petersson,norm_mul,Complex.norm_conj,← add_mul]
  exact mul_le_mul_of_nonneg_right
    (by nlinarith [sq_nonneg (‖f i z‖ - ‖f j z‖)]) (norm_nonneg _)

theorem r8_density_eq (k : ℕ) (F : ℍ → ℂ) (z : ℍ) :
    petersson (k:ℤ) F F z = (peterssonMassDensity k F z:ℂ) := by
  rw [petersson,peterssonMassDensity,mul_comm (conj _),Complex.mul_conj,← Complex.sq_norm,
    zpow_natCast,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow]

variable [Fintype ι]

theorem r8_packet_product (k : ℕ) (f : ι → ℍ → ℂ) (c : ι → ℂ) (z : ℍ) :
    (peterssonMassDensity k (maassPacket f c) z:ℂ) =
    ∑ i, ∑ j, conj (c i) * c j * petersson (k:ℤ) (f i) (f j) z := by
  rw [← r8_density_eq]
  simp only [petersson,maassPacket,map_sum,map_mul,sum_mul,mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem R8Gram.mass (h : R8Gram N k f) (hc : ∀ i, Continuous (f i)) (c : ι → ℂ) :
    (∫⁻ z, ENNReal.ofReal (peterssonMassDensity k (maassPacket f c) z) ∂levelMeasure N) =
      ENNReal.ofReal (∑ i, ‖c i‖^2) := by
  classical
  let G (i j : ι) (z : ℍ) := conj (c i) * c j * petersson (k:ℤ) (f i) (f j) z
  have hG (i j : ι) : Integrable (G i j) (levelMeasure N) :=
    (h.integrable hc i j).const_mul _
  have hF (i : ι) : Integrable (fun z => ∑ j, G i j z) (levelMeasure N) :=
    integrable_finsetSum _ (fun j _ => hG i j)
  have hsum : Integrable (fun z => ∑ i, ∑ j, G i j z) (levelMeasure N) :=
    integrable_finsetSum _ (fun i _ => hF i)
  have hR : Integrable (peterssonMassDensity k (maassPacket f c)) (levelMeasure N) := by
    have hr := Complex.reCLM.integrable_comp hsum
    simpa only [Function.comp_apply,Complex.reCLM_apply,G,← r8_packet_product,
      Complex.ofReal_re] using hr
  rw [← ofReal_integral_eq_lintegral_ofReal hR (Filter.Eventually.of_forall
    fun z => by unfold peterssonMassDensity; positivity)]
  apply congrArg ENNReal.ofReal
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_sum]
  simp_rw [r8_packet_product]
  change (∫ z, ∑ i, ∑ j, G i j z ∂levelMeasure N) = _
  rw [integral_finsetSum _ (fun i _ => hF i)]
  apply sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ (fun j _ => hG i j),sum_eq_single i]
  · unfold G
    rw [integral_const_mul,h.unit,mul_one,mul_comm,Complex.mul_conj,← Complex.sq_norm,
      Complex.ofReal_pow]
  · intro j _ hj
    unfold G
    rw [integral_const_mul,h.orth i j (Ne.symm hj),mul_zero]
  · exact fun hn => (hn hi).elim

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8OrthoData

-/
section
open MeasureTheory UpperHalfPlane Finset
open scoped UpperHalfPlane ComplexConjugate ENNReal
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section

variable {N k : ℕ} {ι : Type*} {f : ι → ℍ → ℂ}

structure R8MaassGram (N : ℕ) {ι : Type*} (f : ι → ℍ → ℂ) : Prop extends R8Gram N 0 f where
  cont : ∀ i, Continuous (f i)
  inv : ∀ i, ∀ g : Gamma0Perm N, ∀ z, f i (g • z) = f i z

theorem R8MaassGram.family [Fintype ι] (h : R8MaassGram N f) : maassFamily N f := by
  refine ⟨h.cont,h.inv,fun c => ?_⟩
  simpa only [levelMeasure,peterssonMassDensity,pow_zero,mul_one] using h.mass h.cont c

theorem R8MaassGram.subfamily (h : R8MaassGram N f) (S : Set ι) [Fintype S] :
    maassFamily N (fun i : S => f i) :=
  R8MaassGram.family ⟨h.toR8Gram.comp Subtype.val_injective,
    fun i => h.cont i,fun i => h.inv i⟩

theorem R8Gram.orthogonal [Fintype ι] {F : ι → PeterssonCuspSpace N k}
    (h : R8Gram N k (fun i => (F i : ℍ → ℂ))) : orthogonalFamily F := by
  intro c
  have hsum : (↑(∑ i, c i • F i : PeterssonCuspSpace N k) : ℍ → ℂ) =
      maassPacket (fun i => (F i : ℍ → ℂ)) c := by
    funext z
    let ev : PeterssonCuspSpace N k →+ ℂ := {
      toFun := fun f => f z
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    change ev (∑ i, c i • F i) = _
    rw [map_sum]
    rfl
  rw [hsum]
  exact h.mass (fun i => ModularFormClass.continuous (F i)) c

namespace R8Spectrum
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.H k₀) := p₀.fH k₀
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) : Fintype p₀.E := p₀.fE
variable {Ω : Type} [MeasurableSpace Ω] {p : R8Spectrum Ω} {ε : ℤ} {B : Ω → ℕ → ℂ}

structure GramExpansion (p : R8Spectrum Ω) (N : ℕ) (ε : ℤ) (B : Ω → ℕ → ℂ) where
  F : ∀ k, p.H k → PeterssonCuspSpace N k
  f : p.I → ℍ → ℂ
  g : p.E → ℍ → ℂ
  holGram : ∀ k, 2 ≤ k → R8Gram N k (fun i => (F k i : ℍ → ℂ))
  ordGram : R8MaassGram N f
  excGram : R8MaassGram N g
  holTable : ∀ k, 2 ≤ k → ∀ i, B (p.hol k i) = holCoeff (F k i)
  ordTable : ∀ i, whittakerTable (f i) ε (B (p.ord i)) (ordinaryK (p.u (p.ord i)))
  excTable : ∀ i, whittakerTable (g i) ε (B (p.exc i)) (exceptionalK (p.a (p.exc i)))

def GramExpansion.expansion (d : p.GramExpansion N ε B) : p.Expansion N ε B where
  F := d.F
  f := d.f
  g := d.g
  holOrtho := fun k hk => (d.holGram k hk).orthogonal
  ordOrtho := fun S _ => d.ordGram.subfamily S
  excOrtho := d.excGram.family
  holTable := d.holTable
  ordTable := d.ordTable
  excTable := d.excTable

end R8Spectrum
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8OrthoDiagonal

-/
section
open Module Module.End
open scoped InnerProductSpace
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {T W : E →ₗ[𝕜] E}

set_option maxHeartbeats 700000 in
theorem r8_joint_basis (ht : T.IsSymmetric) (hw : W.IsSymmetric) (hc : Commute T W) :
    ∃ b : OrthonormalBasis (Fin (finrank 𝕜 E)) 𝕜 E, ∀ i, ∃ t w : ℝ,
      T (b i) = (t:𝕜) • b i ∧ W (b i) = (w:𝕜) • b i := by
  classical
  let ι := Eigenvalues W × Eigenvalues T
  let U (i : ι) : Submodule 𝕜 E := eigenspace T i.2.val ⊓ eigenspace W i.1.val
  have ho : OrthogonalFamily 𝕜 (fun i => U i) (fun i => (U i).subtypeₗᵢ) :=
    OrthogonalFamily.of_pairwise fun i j hij v ⟨hv1,hv2⟩ => by
      intro w hmem
      obtain ⟨hw1,hw2⟩ := hmem
      obtain h₁|h₂ : i.1 ≠ j.1 ∨ i.2 ≠ j.2 :=
        by rwa [Ne.eq_def,Prod.ext_iff,not_and_or] at hij
      · exact hw.orthogonalFamily_eigenspaces'.pairwise h₁ hv2 w hw2
      · exact ht.orthogonalFamily_eigenspaces'.pairwise h₂ hv1 w hw1
  have hi : DirectSum.IsInternal U := by
    apply ho.isInternal_iff.mpr
    apply Submodule.orthogonal_eq_bot_iff.mpr
    refine top_unique ?_
    rw [← ht.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute hw hc]
    apply iSup_le
    intro a
    apply iSup_le
    intro b
    by_cases ha : HasEigenvalue T a
    · by_cases hb : HasEigenvalue W b
      · exact le_iSup U ((⟨b,hb⟩,⟨a,ha⟩) : ι)
      · rw [hasEigenvalue_iff.not_left.mp hb,inf_bot_eq]
        exact bot_le
    · rw [hasEigenvalue_iff.not_left.mp ha,bot_inf_eq]
      exact bot_le
  let b := hi.subordinateOrthonormalBasis rfl ho
  refine ⟨b,fun i => ?_⟩
  let q := hi.subordinateOrthonormalBasisIndex rfl i ho
  have hm : b i ∈ U q := hi.subordinateOrthonormalBasis_subordinate rfl i ho
  refine ⟨RCLike.re q.2.val,RCLike.re q.1.val,?_,?_⟩
  · exact (mem_eigenspace_iff.mp hm.1).trans
      (congrArg (fun z : 𝕜 => z • b i)
        (RCLike.conj_eq_iff_re.mp (ht.conj_eigenvalue_eq_self q.2.property)).symm)
  · exact (mem_eigenspace_iff.mp hm.2).trans
      (congrArg (fun z : 𝕜 => z • b i)
        (RCLike.conj_eq_iff_re.mp (hw.conj_eigenvalue_eq_self q.1.property)).symm)

theorem r8_joint_involution (ht : T.IsSymmetric) (hw : W.IsSymmetric)
    (hc : Commute T W) (hW : ∀ x, W (W x) = x) :
    ∃ b : OrthonormalBasis (Fin (finrank 𝕜 E)) 𝕜 E, ∀ i, ∃ t w : ℝ,
      |w| = 1 ∧ T (b i) = (t:𝕜) • b i ∧ W (b i) = (w:𝕜) • b i := by
  obtain ⟨b,hb⟩ := r8_joint_basis ht hw hc
  refine ⟨b,fun i => ?_⟩
  obtain ⟨t,w,h₁,h₂⟩ := hb i
  refine ⟨t,w,?_,h₁,h₂⟩
  have he := hW (b i)
  rw [h₂,map_smul,h₂] at he
  have hn := congrArg norm he
  rw [norm_smul,norm_smul,b.orthonormal.1 i,mul_one,RCLike.norm_ofReal] at hn
  nlinarith [abs_nonneg w]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8SpecUnfold

-/
section
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane ComplexConjugate InnerProductSpace
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

open Window

variable {N : ℕ} [NeZero N] {a b : ℝ} {V : ℝ → ℂ}

theorem cutSeed_unfold {m : ℤ} (ha : 0 < a) (hs : ∀ y ∉ Icc a b, V y = 0)
    {H : ℍ → ℂ} (hinv : atLevel N H)
    (hi : Integrable (fun z => cutSeed m V z * conj (H z)) volume) :
    (∫ z, cuspPoincareSeries N m V z * conj (H z) ∂levelMeasure N) =
      ∫ z, cutSeed m V z * conj (H z) := by
  let G := fun z => cutSeed m V z * conj (H z)
  have h (g : Gamma0Perm N) (z : ℍ) : H (g • z) = H z := by
    obtain ⟨γ,rfl⟩ := gamma0PermHom_surjective N g
    exact hinv γ.val γ.property z
  have hfin : (∑' g : Gamma0Perm N, ∫⁻ z, ‖G (g • z)‖ₑ ∂levelMeasure N) < ∞ := by
    rw [levelMeasure,← (gamma0_isFundamentalDomain N).lintegral_eq_tsum'' (fun z => ‖G z‖ₑ)]
    exact hi.hasFiniteIntegral
  have hm (g : Gamma0Perm N) : AEStronglyMeasurable (fun z => G (g • z)) (levelMeasure N) :=
    (hi.aestronglyMeasurable.comp_measurePreserving (measurePreserving_smul g volume)).restrict
  unfold levelMeasure at hm hfin ⊢
  rw [← cutSeed_series N m ha hs,(gamma0_isFundamentalDomain N).integral_eq_tsum'' G hi,
    ← integral_tsum hm hfin.ne]
  apply integral_congr_ae
  filter_upwards with z
  simp only [periodize,G,h,tsum_mul_right]

theorem cutSeed_l2_pair {m : ℤ} (ha : 0 < a) (hs : ∀ y ∉ Icc a b, V y = 0)
    {H : ℍ → ℂ} (hinv : atLevel N H)
    (hi : Integrable (fun z => cutSeed m V z * conj (H z)) volume)
    {U P : Lp ℂ 2 (levelMeasure N)} (hu : (U : ℍ → ℂ) =ᵐ[levelMeasure N] H)
    (hp : (P : ℍ → ℂ) =ᵐ[levelMeasure N] cuspPoincareSeries N m V) :
    ⟪U,P⟫_ℂ = ∫ z, cutSeed m V z * conj (H z) := by
  rw [L2.inner_def,← cutSeed_unfold ha hs hinv hi]
  apply integral_congr_ae
  filter_upwards [hu,hp] with z hz hz'
  rw [RCLike.inner_apply,hz,hz']

theorem cutSeed_int (m : ℤ) (hv : Continuous V)
    (ha : 0 < a) (hs : ∀ y ∉ Icc a b, V y = 0) {f : ℍ → ℂ} (hf : Continuous f) :
    Integrable (fun z => cutSeed m V z * conj (f z)) volume := by
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := cuspBandBox 1 a b) ?_
    (fun z hz => by simp [cutSeed_box m hs z hz])
  have he : (fun z => cutSeed m V z * conj (f z)) =
      cuspStrip.indicator (fun z => cuspPoincareSeed m V z * conj (f z)) := by
    funext z
    by_cases hz : z ∈ cuspStrip <;> simp [cutSeed,hz]
  rw [he]
  exact (((seed_cont m hv).mul (Complex.continuous_conj.comp hf)).continuousOn.integrableOn_compact
    (cuspBandBox_compact _ ha)).indicator cuspStrip_measurable

theorem cutSeed_coeff (m : ℤ) (hv : Continuous V)
    (ha : 0 < a) (hs : ∀ y ∉ Icc a b, V y = 0) {f : ℍ → ℂ} (hf : Continuous f) :
    (∫ z, cutSeed m V z * conj (f z)) =
      ∫ y in Ioi (0:ℝ), (y^2)⁻¹ • (V y * conj (horizontal f m y)) := by
  have he : (fun z => cutSeed m V z * conj (f z)) =
      cuspStrip.indicator (fun z => cuspPoincareSeed m V z * conj (f z)) := by
    funext z
    by_cases hz : z ∈ cuspStrip <;> simp [cutSeed,hz]
  have hi := cutSeed_int m hv ha hs hf
  rw [he,integrable_indicator_iff cuspStrip_measurable] at hi
  rw [he,integral_indicator cuspStrip_measurable,cuspStrip_setIntegral _ hi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have hy' : 0 < y := hy
  dsimp only
  rw [horizontal,← integral_conj,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [map_mul,cuspPoincareSeed,upperFromCoordinates,UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨x,y⟩) hy']
  have hp : conj (cuspPhase (-m) x) = cuspPhase m x := by
    rw [cuspPhase,cuspPhase,← Complex.exp_conj]
    congr 1
    simp only [map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I,map_neg,map_intCast,Int.cast_neg]
    ring
  rw [hp]
  change V y * fourier m (x : UnitAddCircle) * _ = _
  simp only [fourier_coe_apply,Complex.ofReal_one,div_one,cuspPhase]
  ring

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R8SpecSingle

-/
section
open Set MeasureTheory
open scoped UpperHalfPlane ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

open Window

theorem scale_continuous (M : ℝ) {F : ℝ → ℂ} (hf : Continuous F) :
    Continuous (scaledPoincareProfile M F) := by
  unfold scaledPoincareProfile
  fun_prop

theorem scale_support {M : ℝ} (hM : 0 < M)
    {F : ℝ → ℂ} {a b : ℝ} (hs : ∀ x ∉ Icc a b, F x = 0) :
    ∀ y ∉ Icc (a/M) (b/M), scaledPoincareProfile M F y = 0 := by
  intro y hy

  have hn : M*y ∉ Icc a b := by
    intro h
    rw [mul_comm] at h
    exact hy ⟨(div_le_iff₀ hM).mpr h.1,(le_div_iff₀ hM).mpr h.2⟩
  rw [scaledPoincareProfile,hs _ hn,mul_zero]

theorem cutSeed_single {f : ℍ → ℂ} {A : ℤ → ℂ} {t : ℝ}
    (hc : Continuous f) (he : rawExpansion f A t) {m : ℤ} (hm : m ≠ 0)
    {F : ℝ → ℂ} (hf : Continuous F) {a b : ℝ} (ha : 0 < a) (hs : ∀ x ∉ Icc a b, F x = 0) :
    let M := 2*Real.pi*|(m:ℝ)|
    (∫ z, cutSeed m (scaledPoincareProfile M F) z * conj (f z)) =
      conj (A m) * ordinaryPoincareTransform t F := by
  intro M
  have hM : 0 < M := by
    have hp : (m:ℝ) ≠ 0 := by exact_mod_cast hm
    unfold M
    positivity
  let K (x : ℝ) := (maassBesselKDerivative t 0 x : ℂ)
  rw [cutSeed_coeff m (scale_continuous M hf) (div_pos ha hM) (scale_support hM hs) hc]
  have htr : ordinaryPoincareTransform t F = ∫ u in Ioi (0:ℝ), F u * K u / (u:ℂ) := by
    rw [ordinaryPoincareTransform]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    dsimp only [K]
    rw [eisensteinBesselK_imaginary _ hu]
  rw [htr,← scaledPoincareProfile_pair_whittaker hM F K,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  rw [he _ hm y hy,map_mul,modeKernel,Complex.conj_ofReal,Complex.ofReal_mul,
    Complex.real_smul,Complex.real_smul]
  dsimp only [K,M]
  ring

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R8SpecPacket

-/
section
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane ComplexConjugate InnerProductSpace
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N : ℕ} [NeZero N]
    {ε : ℤ} {t : Ω → ℝ} {B : Ω → ℕ → ℂ}
    {a b : ℝ} {V : ℝ → ℂ} {S : Set Ω} {j : ℕ}

theorem R8Sampling.integrable_prod (p : R8Sampling N ε ν t B)
    (hS : S ⊆ p.block j) (hm : MeasurableSet S)
    (m : ℤ) (hv : Continuous V) (ha : 0 < a) (hs : ∀ y ∉ Icc a b, V y = 0) :
    Integrable (fun q : Ω × ℍ => cutSeed m V q.2 * conj (p.F q.1 q.2))
      ((ν.restrict S).prod volume) := by
  have hν : ν S ≠ ∞ := ne_top_of_le_ne_top (p.finite j) (measure_mono hS)
  let : IsFiniteMeasure (ν.restrict S) := isFiniteMeasure_restrict.mpr hν
  obtain ⟨C,hC⟩ := p.bounded j _ (cuspBandBox_compact 1 (b := b) ha)
  have hi : Integrable (cutSeed m V) volume := by
    simpa using cutSeed_int m hv ha hs (continuous_const (y := (1:ℂ)))
  have hj := (integrable_const (μ := ν.restrict S) C).mul_prod hi.norm
  have hc : Measurable (cutSeed m V) := (seed_cont m hv).measurable.indicator cuspStrip_measurable
  refine hj.mono' ((hc.comp measurable_snd).mul
    (Complex.continuous_conj.measurable.comp p.joint)).aestronglyMeasurable ?_
  have hmem : ∀ᵐ q ∂(ν.restrict S).prod (volume:Measure ℍ), q.1 ∈ S :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hm)
  filter_upwards [hmem] with q hq
  rw [norm_mul,Complex.norm_conj,mul_comm C]
  by_cases hz : q.2 ∈ cuspBandBox 1 a b
  · exact mul_le_mul_of_nonneg_left (hC _ (hS hq) _ hz) (norm_nonneg _)
  rw [cutSeed_box m hs _ hz,norm_zero,zero_mul,zero_mul]

theorem R8Sampling.local_inner (p : R8Sampling N ε ν t B)
    (hS : S ⊆ p.block j) (hm : MeasurableSet S) (hν : ν S ≠ ∞)
    {m : ℤ} (hv : Continuous V) (ha : 0 < a) (hs : ∀ y ∉ Icc a b, V y = 0)
    {P : Lp ℂ 2 (levelMeasure N)}
    (hp : (P : ℍ → ℂ) =ᵐ[levelMeasure N] cuspPoincareSeries N m V) :
    ⟪p.J (indicatorConstLp 2 hm hν (1:ℂ)),P⟫_ℂ =
      ∫ i in S, ∫ z, cutSeed m V z * conj (p.F i z) ∂volume ∂ν := by
  let : IsFiniteMeasure (ν.restrict S) := isFiniteMeasure_restrict.mpr hν
  have hi := p.integrable_prod hS hm m hv ha hs
  let H := fun z => ∫ i in S, p.F i z ∂ν
  have hH : atLevel N H := by
    intro γ hγ z
    exact integral_congr_ae (Filter.Eventually.of_forall (fun i => p.inv i γ hγ z))
  have he : (fun z => cutSeed m V z * conj (H z)) =
      (fun z => ∫ i in S, cutSeed m V z * conj (p.F i z) ∂ν) := by
    funext z
    rw [integral_const_mul,integral_conj]
  have hI : Integrable (fun z => cutSeed m V z * conj (H z)) volume := by
    rw [he]
    exact hi.integral_prod_right
  rw [cutSeed_l2_pair ha hs hH hI (p.packet j S hS hm hν) hp,he]
  exact (integral_integral_swap (f := fun i z => cutSeed m V z * conj (p.F i z)) hi).symm

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8SpecAssemble

-/
section
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane ComplexConjugate InnerProductSpace
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open BilateralLocal.Petersson.Window
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N : ℕ} [NeZero N]
    {ε : ℤ} {t : Ω → ℝ} {B : Ω → ℕ → ℂ}

theorem R8Sampling.adjoint (p : R8Sampling N ε ν t B)
    {m : ℤ} {V : ℝ → ℂ} (hv : Continuous V) {a b : ℝ}
    (ha : 0 < a) (hs : ∀ y ∉ Icc a b, V y = 0)
    {P : Lp ℂ 2 (levelMeasure N)}
    (hp : (P : ℍ → ℂ) =ᵐ[levelMeasure N] cuspPoincareSeries N m V) :
    (p.J.toContinuousLinearMap.adjoint P : Ω → ℂ) =ᵐ[ν]
      fun i => ∫ z, cutSeed m V z * conj (p.F i z) := by
  let G := fun i => ∫ z, cutSeed m V z * conj (p.F i z)
  let U := p.J.toContinuousLinearMap.adjoint P
  have hl (j : ℕ) : (U : Ω → ℂ) =ᵐ[ν.restrict (p.block j)] G := by
    have hU : Integrable (U : Ω → ℂ) (ν.restrict (p.block j)) :=
      integrableOn_Lp_of_measure_ne_top U (by norm_num) (p.finite j)
    have hG : Integrable G (ν.restrict (p.block j)) :=
      (p.integrable_prod (subset_refl _) (p.measurable j) m hv ha hs).integral_prod_left
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hU hG
    intro T hT _
    rw [Measure.restrict_restrict hT]
    have hS : T ∩ p.block j ⊆ p.block j := inter_subset_right
    have hm := hT.inter (p.measurable j)
    have hν : ν (T ∩ p.block j) ≠ ∞ := ne_top_of_le_ne_top (p.finite j) (measure_mono hS)
    rw [← L2.inner_indicatorConstLp_one hm hν U]
    exact (p.J.toContinuousLinearMap.adjoint_inner_right _ P).trans
      (p.local_inner hS hm hν hv ha hs hp)
  have hh : ∀ᵐ i ∂ν, ∀ j, i ∈ p.block j → U i = G i :=
    ae_all_iff.mpr fun j => (ae_restrict_iff' (p.measurable j)).mp (hl j)
  filter_upwards [p.cover,hh] with i hi he
  obtain ⟨j,hj⟩ := hi
  exact he j hj

def R8Sampling.synthesis (p : R8Sampling N ε ν t B) :
    R7Synthesis N ε ν t B where
  J := p.J
  A := p.A
  sign := p.sign
  meas := p.meas
  norm := p.norm
  mode := by
    intro m hm F hf a b ha hs
    let M := 2*Real.pi*|(m:ℝ)|
    have hM : 0 < M := by
      have hp : (m:ℝ) ≠ 0 := by exact_mod_cast hm
      unfold M
      positivity
    have hc := scale_continuous M hf
    have hV := scale_support hM hs
    have hP := cuspPoincare_memLp N m hc (div_pos ha hM) hV
    refine ⟨hP.toLp _,hP.coeFn_toLp,
      (p.adjoint hc (div_pos ha hM) hV hP.coeFn_toLp).trans ?_⟩
    exact Filter.Eventually.of_forall (fun i => cutSeed_single (p.cont i) (p.modes i) hm hf ha hs)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8SpecConj

-/
section
open MeasureTheory Set
open scoped ComplexConjugate ENNReal UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section

namespace R8Sampling

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem lp_star_add (f g : Lp ℂ 2 ν) :
    star (f+g) = star f + star g := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (f+g),Lp.coeFn_add f g,Lp.coeFn_add (star f) (star g),
    Lp.coeFn_star f,Lp.coeFn_star g] with i h h' h₁ h₂ h₃
  simp only [h,Pi.star_apply,h',h₁,Pi.add_apply,h₂,h₃,star_add]

theorem lp_star_smul (c : ℂ) (f : Lp ℂ 2 ν) :
    star (c • f) = (conj c) • star f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (c • f),Lp.coeFn_smul c f,Lp.coeFn_smul (conj c) (star f),
    Lp.coeFn_star f] with i h h' h₁ h₂
  simp only [h,Pi.star_apply,h',h₁,Pi.smul_apply,h₂,smul_eq_mul,star_mul',Complex.star_def]

theorem lp_star_norm (f : Lp ℂ 2 ν) : ‖star f‖ = ‖f‖ := by
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (Lp.coeFn_star f),eLpNorm_star]

theorem lp_star_one {S : Set Ω} (hm : MeasurableSet S) (hν : ν S ≠ ∞) :
    star (indicatorConstLp 2 hm hν (1:ℂ)) = indicatorConstLp 2 hm hν (1:ℂ) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (indicatorConstLp 2 hm hν (1:ℂ)),
    @indicatorConstLp_coeFn _ _ _ 2 ν _ S hm hν (1:ℂ)] with i hi hi'
  rw [hi,Pi.star_apply,hi']
  by_cases h : i ∈ S <;> simp [h]

def conjIsometry (J : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ) : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun f := star (J (star f))
  map_add' f g := by rw [lp_star_add,map_add,lp_star_add]
  map_smul' c f := by rw [lp_star_smul,map_smul,lp_star_smul,starRingEnd_self_apply]; rfl
  norm_map' f := (lp_star_norm (J (star f))).trans ((J.norm_map _).trans (lp_star_norm f))

theorem horizontal_flip (f : ℍ → ℂ) (m : ℤ) (y : ℝ) :
    horizontal (fun z => conj (f z)) m y = conj (horizontal f (-m) y) := by
  rw [horizontal,horizontal,neg_neg,← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp only [map_mul,cuspPhase,← Complex.exp_conj,map_ofNat,Complex.conj_ofReal,
    Complex.conj_I,map_intCast,Int.cast_neg]
  congr 2
  ring

theorem raw_flip {f : ℍ → ℂ} {A : ℤ → ℂ} {t : ℝ} (h : rawExpansion f A t) :
    rawExpansion (fun z => conj (f z)) (fun m => conj (A (-m))) t := by
  intro m hm y hy
  rw [horizontal_flip,h _ (neg_ne_zero.mpr hm) _ hy,map_mul,modeKernel,modeKernel,
    Complex.conj_ofReal,Int.cast_neg,abs_neg]

variable {N : ℕ} [NeZero N] {ε : ℤ} {t : Ω → ℝ} {B : Ω → ℕ → ℂ}

omit [MeasurableSpace Ω] in
theorem coeff_flip (A : Ω → ℤ → ℂ) (ε : ℤ) (t : Ω → ℝ) (i : Ω) (n : ℕ) :
    channelCoeff (fun j m => conj (A j (-m))) (-ε) t i n = conj (channelCoeff A ε t i n) := by
  rw [channelCoeff,channelCoeff,neg_mul,neg_neg,map_div₀,Complex.conj_ofReal]

def flip (p : R8Sampling N ε ν t B) :
    R8Sampling N (-ε) ν t (fun i n => conj (B i n)) where
  J := conjIsometry p.J
  A := fun i m => conj (p.A i (-m))
  sign := (abs_neg ε).trans p.sign
  meas := by
    intro n hn
    simp_rw [coeff_flip]
    exact Complex.continuous_conj.comp_aestronglyMeasurable (p.meas n hn)
  norm := by
    intro n hn
    filter_upwards [p.norm n hn] with i hi
    rw [coeff_flip,hi]
  F := fun i z => conj (p.F i z)
  joint := Complex.continuous_conj.measurable.comp p.joint
  cont := fun i => Complex.continuous_conj.comp (p.cont i)
  inv := fun i γ hγ z => congrArg _ (p.inv i γ hγ z)
  modes := fun i => raw_flip (p.modes i)
  block := p.block
  cover := p.cover
  measurable := p.measurable
  finite := p.finite
  bounded := by
    intro j K hK
    simpa only [Complex.norm_conj] using p.bounded j K hK
  packet := by
    intro j S hS hm hν
    change (star (p.J (star (indicatorConstLp 2 hm hν (1:ℂ)))) : Lp ℂ 2 (levelMeasure N)) =ᵐ[_] _
    rw [lp_star_one]
    filter_upwards [Lp.coeFn_star (p.J (indicatorConstLp 2 hm hν (1:ℂ))),
      p.packet j S hS hm hν] with z hz he
    rw [hz,Pi.star_apply,Complex.star_def,he,integral_conj]

end R8Sampling
end
end Goldbach.Dyadic2k.HighModulus
end

