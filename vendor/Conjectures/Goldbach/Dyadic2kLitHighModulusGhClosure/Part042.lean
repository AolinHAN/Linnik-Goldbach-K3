import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part041


/- Source module R14RowsL

-/
section
open Complex Filter MeasureTheory Set
open scoped Topology UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus.R14
open R10Petersson
noncomputable section

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
theorem Even.top {Φ : Weight N} (h : Even Φ) : (Φ 0).Even :=
  fun d => by simpa only [neg_zero] using h 0 d

theorem Even.avg {Φ : Weight N} (h : Even Φ) : (avg Φ).Even := by
  intro c
  unfold R14.avg
  apply congrArg (· / (N:ℂ))
  rw [← Equiv.sum_comp (Equiv.neg (ZMod N)) (Φ (-c))]
  exact Finset.sum_congr rfl fun d _ => h c d

theorem l_summable (A : ZMod N → ℂ) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun c : ℕ+ => A c.val / (c.val:ℂ)^s) := by
  have h := ZMod.LSeriesSummable_of_one_lt_re A hs
  exact (summable_pnat_iff_summable_nat.mpr h).congr fun n =>
    LSeries.term_of_ne_zero n.property.ne' _ _

theorem l_sum {A : ZMod N → ℂ} (ha : A.Even) {s : ℂ} (hs : 1 < s.re) :
    Gammaℝ s * (∑' c : ℕ+, A c.val / (c.val:ℂ)^s) = ZMod.completedLFunction A s := by
  have hs' := zero_lt_one.trans hs
  have h := ZMod.LFunction_eq_completed_div_gammaFactor_even ha s
    (Or.inl (by intro h; rw [h,Complex.zero_re] at hs; linarith))
  rw [mul_comm,← eq_div_iff (Gammaℝ_ne_zero_of_re_pos hs'),← h,ZMod.LFunction_eq_LSeries A hs,LSeries,
    ← tsum_pnat_eq_tsum_of_eq_zero (LSeries.term_zero _ _)]
  exact tsum_congr fun n => (LSeries.term_of_ne_zero n.property.ne' (fun x : ℕ => A x) s).symm

omit [NeZero N] in
theorem term_even {Φ : Weight N} (h : Even Φ) (z : ℍ) (s : ℂ) (c d : ℤ) :
    term Φ z s (-c,-d) = term Φ z s (c,d) := by
  simp only [term,Int.cast_neg,h c d,eisensteinLatticeTerm,latticeDenominator,neg_mul,← neg_add,
    Complex.normSq_neg]

omit [NeZero N] in
theorem row_even {Φ : Weight N} (h : Even Φ) (z : ℍ) (s : ℂ) :
    Function.Even (fun c : ℤ => ∑' d, term Φ z s (c,d)) := by
  intro c
  dsimp only
  rw [← (Equiv.neg ℤ).tsum_eq (fun d => term Φ z s (-c,d))]
  exact tsum_congr fun d => term_even h z s c d

omit [NeZero N] in
theorem term_at_zero (Φ : Weight N) (z : ℍ) (s : ℂ) (d : ℕ+) :
    term Φ z s (0,d.val) = (Φ 0 d.val / (d.val:ℂ)^(2*s)) * (z.im:ℂ)^s := by
  have h : Complex.normSq (latticeDenominator z (0,d.val)) = (d.val:ℝ)^2 := by
    simp [latticeDenominator,Complex.normSq_apply,sq]
  rw [term,eisensteinLatticeTerm,h,Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg
    z.im_pos.le (sq_nonneg _),Complex.ofReal_pow,Complex.ofReal_natCast,Int.cast_zero,Int.cast_natCast,
    show (d.val:ℂ)^(2*s) = ((d.val:ℂ)^2)^s by
      simpa only [Nat.cast_ofNat] using Complex.natCast_cpow_natCast_mul d.val 2 s]
  ring

theorem row_zero {Φ : Weight N} (h : Even Φ) (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    Gammaℝ (2*s) * ((1/2:ℂ)*(∑' d : ℤ, term Φ z s (0,d))) =
      inTerm Φ s * (z.im:ℂ)^s := by
  have hev : Function.Even (fun d : ℤ => term Φ z s (0,d)) := by
    intro d
    simpa only [neg_zero] using term_even h z s 0 d
  have hsum : Summable (fun d : ℤ => term Φ z s (0,d)) :=
    (summable_term Φ z hs).of_norm.comp_injective (Prod.mk_right_injective 0)
  have h0 : term Φ z s (0,0) = 0 := by
    have hs0 : s ≠ 0 := by intro h; rw [h,Complex.zero_re] at hs; linarith
    simp [term,eisensteinLatticeTerm,latticeDenominator,Complex.zero_cpow hs0]
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hev hsum]
  simp only [h0,zero_add,term_at_zero,tsum_mul_right]
  rw [inTerm,← l_sum h.top (by norm_num; linarith : 1 < (2*s).re)]
  ring

end
end Goldbach.Dyadic2k.HighModulus.R14
end

/- Source module R14RowsTransform

-/
section
open Complex Filter MeasureTheory Set
open scoped Topology UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus.R14
open R10Petersson BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section
def eisensteinLinePhase (ξ x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * I * (ξ : ℂ) * (x : ℂ))

def eisensteinLineFourier (s : ℂ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, ((1 + x ^ 2 : ℝ) : ℂ) ^ (-s) * eisensteinLinePhase ξ x

private theorem eisensteinLinePhase_norm (ξ x : ℝ) : ‖eisensteinLinePhase ξ x‖ = 1 := by
  simp [eisensteinLinePhase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem eisensteinLineGaussian (ξ : ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, Complex.exp (-(t : ℂ) * (x : ℂ) ^ 2) * eisensteinLinePhase ξ x) =
      (Real.sqrt (Real.pi / t) : ℂ) * Complex.exp ((-(Real.pi * ξ) ^ 2 / t : ℝ) : ℂ) := by
  let c : ℂ := 2 * Real.pi * I * ξ
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hquad := integral_cexp_quadratic (b := -(t : ℂ)) (by simpa using neg_neg_of_pos ht) c 0
  simp only [add_zero, neg_neg, zero_sub] at hquad
  have h (x : ℝ) : Complex.exp (-(t : ℂ) * (x : ℂ) ^ 2) * eisensteinLinePhase ξ x =
      Complex.exp (-(t : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ)) := by
    rw [eisensteinLinePhase, ← Complex.exp_add]
  simp_rw [h]
  rw [hquad]
  have hroot : ((Real.pi : ℂ) / (t : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi / t) : ℂ) := by
    rw [← Complex.ofReal_div, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    norm_num
  rw [hroot]
  congr 2
  simp only [c, mul_pow, Complex.I_sq]
  push_cast
  field_simp [ht']
  ring

private def eisensteinGaussianIntegrand (s : ℂ) (ξ t x : ℝ) : ℂ :=
  ((t : ℂ) ^ (s - 1) * Complex.exp (-(t : ℂ))) *
    (Complex.exp (-(t : ℂ) * (x : ℂ) ^ 2) * eisensteinLinePhase ξ x)

private theorem eisensteinGaussianIntegrand_norm (s : ℂ) (ξ : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ‖eisensteinGaussianIntegrand s ξ t x‖ =
      (t ^ (s.re - 1) * Real.exp (-t)) * Real.exp (-t * x ^ 2) := by
  rw [eisensteinGaussianIntegrand]
  simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re,
    Complex.norm_exp, Complex.ofReal_re, eisensteinLinePhase_norm, mul_one,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_neg]

private theorem eisensteinGaussianIntegrand_integrable (s : ℂ) (hs : 1 / 2 < s.re) (ξ : ℝ) :
    Integrable (fun z : ℝ × ℝ => eisensteinGaussianIntegrand s ξ z.1 z.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hm : Measurable (fun z : ℝ × ℝ => eisensteinGaussianIntegrand s ξ z.1 z.2) := by
    unfold eisensteinGaussianIntegrand eisensteinLinePhase
    fun_prop
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    apply ((integrable_exp_neg_mul_sq ht').const_mul (t ^ (s.re - 1) * Real.exp (-t))).mono'
    · exact (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · filter_upwards with x
      exact le_of_eq (eisensteinGaussianIntegrand_norm s ξ ht' x)
  · have hΓ : IntegrableOn (fun t : ℝ => t ^ (s.re - 3 / 2) * Real.exp (-t)) (Ioi 0) := by
      simpa only [Real.rpow_one, neg_one_mul] using
        (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (b := 1)
          (s := s.re - 3 / 2) (by linarith) (by norm_num) (by norm_num))
    refine (hΓ.const_mul (Real.sqrt Real.pi)).congr ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    simp_rw [eisensteinGaussianIntegrand_norm s ξ ht']
    rw [integral_const_mul, integral_gaussian, Real.sqrt_div Real.pi_pos.le, Real.sqrt_eq_rpow t]
    simp only [div_eq_mul_inv (Real.sqrt Real.pi), ← Real.rpow_neg ht'.le]
    symm
    calc
      _ = Real.sqrt Real.pi * (t ^ (s.re - 1) * t ^ (-(1 / 2 : ℝ))) * Real.exp (-t) := by ring
      _ = _ := by rw [← Real.rpow_add ht', show s.re - 1 + -(1 / 2 : ℝ) = s.re - 3 / 2 by ring]; ring

 

 
theorem eisensteinLineFourier_gamma_gaussian (s : ℂ) (hs : 1 / 2 < s.re) (ξ : ℝ) :
    eisensteinLineFourier s ξ = (Gamma s)⁻¹ *
      (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-(t : ℂ)) *
        ((Real.sqrt (Real.pi / t) : ℂ) * Complex.exp ((-(Real.pi * ξ) ^ 2 / t : ℝ) : ℂ))) := by
  have hs0 : 0 < s.re := by linarith
  have hΓ := Gamma_ne_zero_of_re_pos hs0
  have hFub := integral_integral_swap (f := eisensteinGaussianIntegrand s ξ)
    (eisensteinGaussianIntegrand_integrable s hs ξ)
  have hLaplace (x : ℝ) : (∫ t in Ioi (0 : ℝ), eisensteinGaussianIntegrand s ξ t x) =
      (((1 + x ^ 2 : ℝ) : ℂ) ^ (-s) * Gamma s) * eisensteinLinePhase ξ x := by
    let r : ℝ := 1 + x ^ 2
    have hr : 0 < r := by dsimp [r]; positivity
    have h (t : ℝ) : eisensteinGaussianIntegrand s ξ t x =
        ((t : ℂ) ^ (s - 1) * Complex.exp (-((r : ℂ) * (t : ℂ)))) * eisensteinLinePhase ξ x := by
      unfold eisensteinGaussianIntegrand
      rw [← mul_assoc, mul_assoc ((t : ℂ) ^ (s - 1)), ← Complex.exp_add]
      congr 2
      dsimp [r]
      push_cast
      ring
    simp_rw [h, integral_mul_const]
    rw [integral_cpow_mul_exp_neg_mul_Ioi hs0 hr, one_div,
      Complex.inv_cpow_ofReal_nonneg hr.le, ← Complex.cpow_neg]
  have hInner : (∫ t in Ioi (0 : ℝ), ∫ x, eisensteinGaussianIntegrand s ξ t x) =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-(t : ℂ)) *
        ((Real.sqrt (Real.pi / t) : ℂ) * Complex.exp ((-(Real.pi * ξ) ^ 2 / t : ℝ) : ℂ)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only [eisensteinGaussianIntegrand]
    rw [integral_const_mul, eisensteinLineGaussian ξ ht]
  rw [hInner] at hFub
  simp_rw [hLaplace, show ∀ a b : ℂ, a * Gamma s * b = Gamma s * (a * b) by intros; ring,
    integral_const_mul] at hFub
  change _ = Gamma s * eisensteinLineFourier s ξ at hFub
  rw [hFub, ← mul_assoc, inv_mul_cancel₀ hΓ, one_mul]

private theorem eisensteinSchlaefliIntegral_eq_besselK (z : ℂ) {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (z - 1) * Complex.exp (-(t + a ^ 2 / t : ℝ))) =
      (a : ℂ) ^ z * 2 * eisensteinBesselK z (2 * a) := by
  let g (u : ℝ) := a * Real.exp u
  let f (t : ℝ) := (t : ℂ) ^ (z - 1) * Complex.exp (-(t + a ^ 2 / t : ℝ))
  have hg (u : ℝ) : 0 < g u := mul_pos ha (Real.exp_pos u)
  have hd (u : ℝ) : HasDerivAt g (g u) u := (Real.hasDerivAt_exp u).const_mul a
  have hmono : MonotoneOn g univ := fun u _ v _ huv =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr huv) ha.le
  have himage : g '' univ = Ioi 0 := by
    ext t
    constructor
    · rintro ⟨u, _, rfl⟩
      exact hg u
    · intro ht
      have ht' : 0 < t := ht
      refine ⟨Real.log (t / a), mem_univ _, ?_⟩
      dsimp only [g]
      rw [Real.exp_log (div_pos ht' ha)]
      field_simp [ha.ne']
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ
    (fun u _ => (hd u).hasDerivWithinAt) hmono f
  rw [himage, setIntegral_univ] at h
  change (∫ t in Ioi (0 : ℝ), f t) = _
  rw [h, eisensteinBesselK]
  rw [show ∀ K : ℂ, (a : ℂ) ^ z * 2 * ((1 / 2 : ℂ) * K) = (a : ℂ) ^ z * K by
    intro K; ring, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  have hnz := Complex.ofReal_ne_zero.mpr (hg u).ne'
  have hp : ((g u : ℝ) : ℂ) * ((g u : ℝ) : ℂ) ^ (z - 1) = ((g u : ℝ) : ℂ) ^ z := by
    nth_rewrite 1 [← Complex.cpow_one ((g u : ℝ) : ℂ)]
    rw [← Complex.cpow_add _ _ hnz, show (1 : ℂ) + (z - 1) = z by ring]
  have hscale : ((g u : ℝ) : ℂ) ^ z = (a : ℂ) ^ z * Complex.exp (z * (u : ℂ)) := by
    dsimp only [g]
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha.le (Real.exp_pos u).le,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
      ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, mul_comm (u : ℂ) z]
  have harg : g u + a ^ 2 / g u = (2 * a) * Real.cosh u := by
    dsimp only [g]
    rw [Real.cosh_eq, Real.exp_neg]
    field_simp [ha.ne', (Real.exp_pos u).ne']
  dsimp only [f]
  rw [Complex.real_smul, ← mul_assoc, hp, hscale, harg, mul_assoc, ← Complex.exp_add]
  simp only [sub_eq_add_neg]

  
theorem eisensteinLineFourier_besselK (s : ℂ) (hs : 1 / 2 < s.re)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    eisensteinLineFourier s ξ =
      ((2 * (Real.sqrt Real.pi : ℂ)) / Gamma s) *
        ((Real.pi * |ξ| : ℝ) : ℂ) ^ (s - 1 / 2) *
          eisensteinBesselK (s - 1 / 2) (2 * (Real.pi * |ξ|)) := by
  let a : ℝ := Real.pi * |ξ|
  have ha : 0 < a := mul_pos Real.pi_pos (abs_pos.mpr hξ)
  have haSq : a ^ 2 = (Real.pi * ξ) ^ 2 := by simp [a, mul_pow, sq_abs]
  let f (t : ℝ) := (t : ℂ) ^ ((s - 1 / 2) - 1) * Complex.exp (-(t + a ^ 2 / t : ℝ))
  rw [eisensteinLineFourier_gamma_gaussian s hs ξ]
  have hInt : (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-(t : ℂ)) *
        ((Real.sqrt (Real.pi / t) : ℂ) * Complex.exp ((-(Real.pi * ξ) ^ 2 / t : ℝ) : ℂ))) =
      (Real.sqrt Real.pi : ℂ) * (∫ t in Ioi (0 : ℝ), f t) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : 0 < t := ht
    have hp : ((Real.sqrt t : ℝ) : ℂ)⁻¹ = (t : ℂ) ^ (-(1 / 2 : ℂ)) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ht'.le, Complex.cpow_neg]
      norm_num
    dsimp only [f]
    rw [Real.sqrt_div Real.pi_pos.le, Complex.ofReal_div,
      div_eq_mul_inv (Real.sqrt Real.pi : ℂ), hp, ← haSq]
    rw [show ∀ A B C D E : ℂ, A * B * ((C * D) * E) = C * ((A * D) * (B * E)) by
      intros; ring, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht'.ne'), ← Complex.exp_add]
    rw [show s - 1 + -(1 / 2 : ℂ) = s - 1 / 2 - 1 by ring]
    congr 2
    push_cast
    ring
  rw [hInt]
  have hK : (∫ t in Ioi (0 : ℝ), f t) = (a : ℂ) ^ (s - 1 / 2) * 2 * eisensteinBesselK (s - 1 / 2) (2 * a) :=
    eisensteinSchlaefliIntegral_eq_besselK _ ha
  rw [hK]
  change _ = (2 * (Real.sqrt Real.pi : ℂ)) / Gamma s * (a : ℂ) ^ (s - 1 / 2) * _
  rw [div_eq_mul_inv]
  ring

end
end Goldbach.Dyadic2k.HighModulus.R14
end

/- Source module R14RowsLine

-/
section
open Complex Filter MeasureTheory Set Asymptotics
open scoped Topology UpperHalfPlane FourierTransform
namespace Goldbach.Dyadic2k.HighModulus.R14
open R10Petersson BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

def profile (s : ℂ) (u x : ℝ) := ((1+(u⁻¹*x)^2:ℝ):ℂ)^(-s)

theorem profile_cont (s : ℂ) (u : ℝ) : Continuous (profile s u) := by
  have he (x : ℝ) : profile s u x = Complex.exp ((Real.log (1+(u⁻¹*x)^2) : ℂ)*(-s)) := by
    rw [profile,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)),
      ← Complex.ofReal_log (by positivity)]
  rw [funext he]
  exact Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
    (Continuous.log (by fun_prop) (fun _ => by positivity)) |>.mul continuous_const)

theorem profile_scale (s : ℂ) {u : ℝ} (hu : 0 < u) (m : ℤ) :
    𝓕 (profile s u) m = (u:ℂ) * eisensteinLineFourier s (-(m:ℝ)*u) := by
  let F (x : ℝ) := ((1+x^2:ℝ):ℂ)^(-s) * eisensteinLinePhase (-(m:ℝ)*u) x
  have he : 𝓕 (profile s u) m = ∫ x, F (u⁻¹*x) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with x
    unfold F profile eisensteinLinePhase
    rw [smul_eq_mul,mul_comm]
    congr 2
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hu.ne']
  rw [he,Measure.integral_comp_inv_mul_left F u,abs_of_pos hu,Complex.real_smul]
  rfl

theorem profile_decay {s : ℂ} (hs : 1 < s.re) {u : ℝ} (hu : 0 < u) :
    IsBigO (cocompact ℝ) (profile s u) (fun x : ℝ => |x| ^ (-(2*s.re))) := by
  have h : ∀ᶠ x : ℝ in cocompact ℝ, x ≠ 0 := by
    exact isCompact_singleton.compl_mem_cocompact
  refine IsBigO.of_bound (u^(2*s.re)) ?_
  filter_upwards [h] with x hx
  rw [profile,Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),Complex.neg_re,
    Real.norm_of_nonneg (by positivity : 0 ≤ |x| ^ (-(2*s.re)))]
  have hpos : 0 < (u⁻¹*x)^2 := by positivity
  refine (Real.rpow_le_rpow_of_nonpos hpos (le_add_of_nonneg_left zero_le_one)
    (by linarith : -s.re ≤ 0)).trans_eq ?_
  rw [← sq_abs,abs_mul,abs_of_pos (inv_pos.mpr hu),← Real.rpow_natCast_mul (by positivity)]
  push_cast
  rw [show 2*(-s.re) = -(2*s.re) by ring,Real.mul_rpow (by positivity) (by positivity),
    Real.inv_rpow hu.le,Real.rpow_neg hu.le,inv_inv]

theorem line_zero (s : ℂ) (hs : 1/2 < s.re) :
    eisensteinLineFourier s 0 = (Gamma s)⁻¹ * ((Real.sqrt Real.pi:ℂ)*Gamma (s-1/2)) := by
  rw [eisensteinLineFourier_gamma_gaussian s hs]
  have hsub : 0 < (s-1/2).re := by norm_num [Complex.div_re]; linarith
  rw [Gamma_eq_integral hsub,GammaIntegral,← integral_const_mul (Real.sqrt Real.pi:ℂ)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx' : 0 < x := hx
  have hpow : ((Real.sqrt x:ℝ):ℂ)⁻¹ = (x:ℂ)^(-(1/2:ℂ)) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow hx'.le,Complex.cpow_neg]
    norm_num
  dsimp only
  rw [Real.sqrt_div Real.pi_pos.le,Complex.ofReal_div,div_eq_mul_inv (Real.sqrt Real.pi:ℂ),hpow]
  have hw := Complex.cpow_add (s-1) (-(1/2:ℂ)) (Complex.ofReal_ne_zero.mpr hx'.ne')
  rw [show s-1 + -(1/2:ℂ) = s-1/2-1 by ring] at hw
  rw [hw]
  simp only [mul_zero,neg_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    zero_div,Complex.ofReal_zero,Complex.exp_zero,Complex.ofReal_exp,Complex.ofReal_neg]
  ring

end
end Goldbach.Dyadic2k.HighModulus.R14
end

/- Source module R14RowsBessel

-/
section
open Complex Filter MeasureTheory Set
open scoped Topology UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus.R14
open R10Petersson BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section
private theorem eisenstein_one_add_sq_div_two_le_cosh (u : ℝ) :
    1 + u ^ 2 / 2 ≤ Real.cosh u := by
  have h := Real.hasSum_cosh u
  rw [← h.tsum_eq]
  have h₁ := h.summable.sum_le_tsum (Finset.range 2) (fun j _ => div_nonneg (by
    rw [pow_mul]; positivity) (by positivity))
  simpa [Finset.sum_range_succ, add_comm] using h₁

private theorem eisenstein_abs_le_cosh (u : ℝ) : |u| ≤ Real.cosh u := by
  nlinarith only [eisenstein_one_add_sq_div_two_le_cosh u, sq_nonneg (|u| - 1), sq_abs u]

private theorem eisenstein_order_re_mul_le (z : ℂ) {M : ℝ} (hM : ‖z‖ ≤ M) (u : ℝ) :
    z.re * u ≤ M * |u| := by
  calc
    z.re * u = (z * (u : ℂ)).re := by simp [Complex.mul_re]
    _ ≤ ‖z * (u : ℂ)‖ := Complex.re_le_norm _
    _ = ‖z‖ * |u| := by simp [Real.norm_eq_abs]
    _ ≤ M * |u| := mul_le_mul_of_nonneg_right hM (abs_nonneg _)

private theorem eisenstein_order_mul_le_sq (M u : ℝ) {x : ℝ} (hx : 0 < x) :
    M * |u| - (x / 4) * u ^ 2 ≤ M ^ 2 / x := by
  apply (le_div_iff₀ hx).2
  nlinarith only [sq_nonneg (x * |u| / 2 - M),
    congrArg (fun a : ℝ => x ^ 2 * a) (sq_abs u)]

private def eisensteinBesselIntegrand (x : ℝ) (z : ℂ) (u : ℝ) : ℂ :=
  Complex.exp (z * (u : ℂ) - (x * Real.cosh u : ℝ))

private theorem eisensteinBesselIntegrand_norm (x : ℝ) (z : ℂ) (u : ℝ) :
    ‖eisensteinBesselIntegrand x z u‖ = Real.exp (z.re * u - x * Real.cosh u) := by
  rw [eisensteinBesselIntegrand, Complex.norm_exp]
  simp [Complex.mul_re, Complex.sub_re]

private theorem eisensteinBesselIntegrand_norm_le {x M : ℝ} (hx : 0 < x) {z : ℂ}
    (hM : ‖z‖ ≤ M) (u : ℝ) :
    ‖eisensteinBesselIntegrand x z u‖ ≤
      Real.exp (M ^ 2 / x) * Real.exp (-(x / 2) * Real.cosh u) := by
  rw [eisensteinBesselIntegrand_norm, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hC : (x / 2) * (u ^ 2 / 2) ≤ (x / 2) * Real.cosh u :=
    mul_le_mul_of_nonneg_left (by linarith [eisenstein_one_add_sq_div_two_le_cosh u])
      (by positivity)
  nlinarith only [eisenstein_order_re_mul_le z hM u, eisenstein_order_mul_le_sq M u hx, hC]

private theorem eisensteinBesselIntegrand_measurable (x : ℝ) (z : ℂ) :
    Measurable (eisensteinBesselIntegrand x z) := by
  unfold eisensteinBesselIntegrand
  fun_prop

private theorem eisensteinBesselIntegrand_integrable {x : ℝ} (hx : 0 < x) (z : ℂ) :
    Integrable (eisensteinBesselIntegrand x z) := by
  have h := (integrable_cosh_pow_exp_neg_mul_cosh 0 (half_pos hx)).const_mul
    (Real.exp (‖z‖ ^ 2 / x))
  apply h.mono' (eisensteinBesselIntegrand_measurable x z).aestronglyMeasurable
  filter_upwards with u
  simpa only [pow_zero, one_mul] using eisensteinBesselIntegrand_norm_le hx (le_refl ‖z‖) u

 
 
theorem eisensteinBesselK_hasDerivAt_order {x : ℝ} (hx : 0 < x) (z : ℂ) :
    HasDerivAt (fun v : ℂ => eisensteinBesselK v x)
      ((1 / 2 : ℂ) * ∫ u : ℝ, (u : ℂ) * Complex.exp (z * (u : ℂ) - (x * Real.cosh u : ℝ))) z := by
  let F := eisensteinBesselIntegrand x
  let F' (v : ℂ) (u : ℝ) := (u : ℂ) * F v u
  let M := ‖z‖ + 1
  let s := Metric.ball z 1
  have hs : s ∈ 𝓝 z := Metric.ball_mem_nhds z zero_lt_one
  have hnear {v : ℂ} (hv : v ∈ s) : ‖v‖ ≤ M := by
    have hv' : ‖v - z‖ < 1 := by
      simpa only [s, Metric.mem_ball, dist_eq_norm] using hv
    rw [show v = (v - z) + z by ring]
    exact (norm_add_le _ _).trans (by dsimp only [M]; linarith)
  have hMeas (v : ℂ) : Measurable (F' v) := by
    unfold F' F eisensteinBesselIntegrand
    fun_prop
  have hD (v : ℂ) (u : ℝ) : HasDerivAt (fun v => F v u) (F' v u) v := by
    have h := (Complex.hasDerivAt_exp _).comp v
      (((hasDerivAt_id v).mul_const (u : ℂ)).sub_const ((x * Real.cosh u : ℝ) : ℂ))
    simpa [F, F', eisensteinBesselIntegrand, Function.comp_def, mul_comm] using h
  let G (u : ℝ) := Real.exp (M ^ 2 / x) * (Real.cosh u * Real.exp (-(x / 2) * Real.cosh u))
  have hG : Integrable G := by
    simpa only [G, pow_one] using
      (integrable_cosh_pow_exp_neg_mul_cosh 1 (half_pos hx)).const_mul (Real.exp (M ^ 2 / x))
  have hbound (u : ℝ) (v : ℂ) (hv : v ∈ s) : ‖F' v u‖ ≤ G u := by
    simp only [F', F, G, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ |u| * (Real.exp (M ^ 2 / x) * Real.exp (-(x / 2) * Real.cosh u)) :=
        mul_le_mul_of_nonneg_left (eisensteinBesselIntegrand_norm_le hx (hnear hv) u) (abs_nonneg _)
      _ ≤ _ := by
        rw [mul_left_comm |u|]
        gcongr
        exact eisenstein_abs_le_cosh u
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure ℝ)) hs
    (Eventually.of_forall fun v => (eisensteinBesselIntegrand_measurable x v).aestronglyMeasurable)
    (eisensteinBesselIntegrand_integrable hx z) (hMeas z).aestronglyMeasurable
    (Eventually.of_forall hbound) hG (Eventually.of_forall fun u v _ => hD v u)).2
  exact h.const_mul _

  
theorem eisensteinBesselK_analyticAt_order {x : ℝ} (hx : 0 < x) (z : ℂ) :
    AnalyticAt ℂ (fun v => eisensteinBesselK v x) z :=
  (show Differentiable ℂ (fun v => eisensteinBesselK v x) from
    fun v => (eisensteinBesselK_hasDerivAt_order hx v).differentiableAt).analyticAt z

 
 
theorem eisensteinBesselK_continuousAt_argument (z : ℂ) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun a : ℝ => eisensteinBesselK z a) x := by
  have hb : x / 2 < x := by linarith
  have hNear : ∀ᶠ a : ℝ in 𝓝 x, x / 2 < a := Ioi_mem_nhds hb
  have hInt := (eisensteinBesselIntegrand_integrable (half_pos hx) z).norm
  have hBound : ∀ᶠ a : ℝ in 𝓝 x, ∀ᵐ u : ℝ ∂volume,
      ‖eisensteinBesselIntegrand a z u‖ ≤ ‖eisensteinBesselIntegrand (x / 2) z u‖ := by
    filter_upwards [hNear] with a ha
    filter_upwards with u
    simp only [eisensteinBesselIntegrand_norm]
    apply Real.exp_le_exp.mpr
    have hu : 0 ≤ Real.cosh u := by
      nlinarith only [eisenstein_one_add_sq_div_two_le_cosh u, sq_nonneg u]
    linarith [mul_le_mul_of_nonneg_right ha.le hu]
  have hCont : ∀ᵐ u : ℝ ∂volume, ContinuousAt (fun a => eisensteinBesselIntegrand a z u) x := by
    filter_upwards with u
    unfold eisensteinBesselIntegrand
    fun_prop
  have h := continuousAt_of_dominated
    (Eventually.of_forall fun a => (eisensteinBesselIntegrand_measurable a z).aestronglyMeasurable)
    hBound hInt hCont
  exact continuousAt_const.mul h

 
 
theorem norm_eisensteinBesselK_le_exp_of_le {z : ℂ} {M a x : ℝ} (hM : ‖z‖ ≤ M)
    (ha : 0 < a) (hx : a ≤ x) :
    ‖eisensteinBesselK z x‖ ≤ Real.sqrt (Real.pi / a) * Real.exp (M ^ 2 / a - x) := by
  let G (u : ℝ) := Real.exp (M ^ 2 / a - x) * Real.exp (-(a / 4) * u ^ 2)
  have hG : Integrable G :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < a / 4)).const_mul _
  have hF := eisensteinBesselIntegrand_integrable (show 0 < x by linarith) z
  have hle (u : ℝ) : ‖eisensteinBesselIntegrand x z u‖ ≤ G u := by
    dsimp only [G]
    rw [eisensteinBesselIntegrand_norm, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hquad : x + a * (u ^ 2 / 2) ≤ x * Real.cosh u := by
      calc
        _ ≤ x * (1 + u ^ 2 / 2) := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg u)]
        _ ≤ _ := mul_le_mul_of_nonneg_left (eisenstein_one_add_sq_div_two_le_cosh u) (by linarith)
    have hy := eisenstein_order_mul_le_sq M u ha
    nlinarith only [hquad, hy, eisenstein_order_re_mul_le z hM u]
  have hNorm : ‖∫ u, eisensteinBesselIntegrand x z u‖ ≤ ∫ u, G u :=
    (norm_integral_le_integral_norm _).trans (integral_mono hF.norm hG hle)
  calc
    _ = (1 / 2) * ‖∫ u, eisensteinBesselIntegrand x z u‖ := by
      unfold eisensteinBesselK eisensteinBesselIntegrand
      simp
    _ ≤ (1 / 2) * ∫ u, G u := mul_le_mul_of_nonneg_left hNorm (by norm_num)
    _ = _ := by
      dsimp only [G]
      rw [integral_const_mul, integral_gaussian,
        show Real.pi / (a / 4) = 4 * (Real.pi / a) by field_simp [ha.ne'],
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      rw [show Real.sqrt 4 = 2 from (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)]
      norm_num
      ring

  
theorem norm_eisensteinBesselK_le_exp {z : ℂ} {M x : ℝ} (hM : ‖z‖ ≤ M) (hx : 1 ≤ x) :
    ‖eisensteinBesselK z x‖ ≤ Real.sqrt Real.pi * Real.exp (M ^ 2 - x) := by
  simpa only [div_one] using norm_eisensteinBesselK_le_exp_of_le hM zero_lt_one hx

end
end Goldbach.Dyadic2k.HighModulus.R14
end

/- Source module R14RowsBound

-/
section
open Complex Filter MeasureTheory Set
open scoped Topology UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus.R14
open R10Petersson BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

variable {N : ℕ} [NeZero N]

def size (p : Index) : ℝ := (p.1.val:ℝ) * |(p.2.val:ℝ)|

theorem c_one (p : Index) : 1 ≤ (p.1.val:ℝ) := by exact_mod_cast p.1.property

theorem m_one (p : Index) : 1 ≤ |(p.2.val:ℝ)| := by
  have h := abs_pos.mpr p.2.property
  exact_mod_cast (by omega : (1:ℤ) ≤ |p.2.val|)

theorem size_one (p : Index) : 1 ≤ size p := one_le_mul_of_one_le_of_one_le (c_one p) (m_one p)

theorem size_pos (p : Index) : 0 < size p := zero_lt_one.trans_le (size_one p)

theorem freq_pos (N : ℕ) [NeZero N] (p : Index) : 0 < freq N p :=
  div_pos (size_pos p) (Nat.cast_pos.mpr (NeZero.pos N))

theorem coeff_bound {Φ : Weight N} {B : ℝ} (h : ∀ c d, ‖Φ c d‖ ≤ B) (c : ZMod N) (m : ℤ) :
    ‖coeff Φ c m‖ ≤ B := by
  rw [coeff,norm_div,Complex.norm_natCast,div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos N) : 0 < (N:ℝ))]
  calc
    _ ≤ ∑ d : ZMod N, B := norm_sum_le_of_le _ (fun d _ => by
      rw [norm_mul,show ‖ZMod.stdAddChar ((m:ZMod N)*d)‖ = 1 by simp [ZMod.stdAddChar_apply],mul_one]
      exact h c d)
    _ = _ := by simp [ZMod.card,mul_comm]

theorem ratio_bound {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) {s : ℂ}
    {k : ℕ} (hs : ‖s‖ ≤ (k:ℝ)) : ‖((x/y:ℝ):ℂ)^s‖ ≤ (x*y)^k := by
  have hx' := zero_lt_one.trans_le hx
  have hy' := zero_lt_one.trans_le hy
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hx' hy'),Real.div_rpow hx'.le hy'.le,
    div_eq_mul_inv,← Real.rpow_neg hy'.le,mul_pow,← Real.rpow_natCast,← Real.rpow_natCast]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hx ((Complex.re_le_norm s).trans hs))
    (Real.rpow_le_rpow_of_exponent_le hy ((neg_le_abs _).trans ((Complex.abs_re_le_norm s).trans hs)))
    (by positivity) (by positivity)

theorem factor_bound {Φ : Weight N} {B : ℝ} (h : ∀ c d, ‖Φ c d‖ ≤ B)
    {k : ℕ} {s : ℂ} (hs : ‖s-1/2‖ ≤ (k:ℝ)) (p : Index) :
    ‖factor Φ s p‖ ≤ 2 * B * ((N:ℝ)*size p)^k := by
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hB : 0 ≤ B := (norm_nonneg _).trans (h 0 0)
  rw [factor,norm_mul,norm_mul,Complex.norm_ofNat]
  have hpow := ratio_bound (m_one p) (one_le_mul_of_one_le_of_one_le hN (c_one p)) hs
  rw [show |(p.2.val:ℝ)| *((N:ℝ)*p.1.val) = N*size p by unfold size; ring] at hpow
  exact mul_le_mul (mul_le_mul_of_nonneg_left (coeff_bound h _ _) (by norm_num)) hpow
    (norm_nonneg _) (by positivity)

set_option maxHeartbeats 600000 in
theorem power_sum (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Summable (fun p : Index => size p ^ k * Real.exp (-a * size p)) := by
  let f (x : ℝ) := x^k * Real.exp (-(a/2) * x)
  have h := Real.summable_pow_mul_exp_neg_nat_mul k (half_pos ha)
  have hc : Summable (fun c : ℕ+ => f c.val) := h.comp_injective Subtype.val_injective
  have hm : Summable (fun m : ℤ => f |(m:ℝ)|) := by
    apply Summable.of_nat_of_neg_add_one
    · simpa [f] using h
    · convert h.comp_injective Nat.succ_injective using 1
      funext n
      simp only [f,Function.comp_apply,Int.cast_neg,Int.cast_natCast,abs_neg,Int.cast_add,Int.cast_one,Nat.cast_succ]
      rw [abs_of_nonneg (show 0 ≤ (n:ℝ)+1 by positivity)]
  have hm' : Summable (fun m : {m : ℤ // m ≠ 0} => f |(m.val:ℝ)|) :=
    hm.comp_injective Subtype.val_injective
  have hp := hc.mul_of_nonneg hm' (by intro c; unfold f; positivity) (by intro m; unfold f; positivity)
  refine hp.of_nonneg_of_le (fun p => by have := size_pos p; positivity) (fun p => ?_)
  have h₁ := c_one p
  have h₂ := m_one p
  have h₃ : (p.1.val:ℝ) + |(p.2.val:ℝ)| ≤ 2*size p := by
    unfold size
    nlinarith
  unfold f
  rw [mul_mul_mul_comm,← Real.exp_add,← mul_pow]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg (size_pos p).le _)
  nlinarith only [mul_le_mul_of_nonneg_left h₃ ha.le]

end
end Goldbach.Dyadic2k.HighModulus.R14
end

/- Source module R14RowsTail

-/
section
open Complex Filter MeasureTheory Set
open scoped Topology UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus.R14
open R10Petersson BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

variable {N : ℕ} [NeZero N]

theorem mode_bound (Φ : Weight N) (z : ℍ) (k : ℕ) :
    ∃ g : Index → ℝ, Summable g ∧ ∀ p s, ‖s-1/2‖ ≤ (k:ℝ) → ‖mode Φ z s p‖ ≤ g p := by
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  let a := 2*Real.pi*z.im/N
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨B,hB,h⟩ := weight_bound Φ
  let C := 2 * B * (N:ℝ)^k * Real.sqrt z.im * Real.sqrt (Real.pi/a) * Real.exp ((k:ℝ)^2 / a)
  refine ⟨_,(power_sum k ha).mul_left C,fun p s hs => ?_⟩
  have hx : 2*Real.pi*freq N p*z.im = a * size p := by unfold freq size a; ring
  have hx' : a ≤ a * size p := le_mul_of_one_le_right ha.le (size_one p)
  rw [mode,norm_mul,cuspPhase_norm,mul_one,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),hx]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (factor_bound h hs p) (Real.sqrt_nonneg _))
    (norm_eisensteinBesselK_le_exp_of_le hs ha hx') (norm_nonneg _) (by have := size_pos p; positivity)).trans_eq ?_
  rw [Real.exp_sub,neg_mul,Real.exp_neg,mul_pow]
  unfold C
  ring

theorem mode_sum (Φ : Weight N) (z : ℍ) (s : ℂ) : Summable (fun p => ‖mode Φ z s p‖) := by
  obtain ⟨k,hk⟩ := exists_nat_gt ‖s-1/2‖
  obtain ⟨_,hg,h⟩ := mode_bound Φ z k
  exact hg.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => h p s hk.le)

theorem mode_diff (Φ : Weight N) (z : ℍ) (p : Index) :
    Differentiable ℂ (mode Φ z · p) := by
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hc := zero_lt_one.trans_le (c_one p)
  have hm := zero_lt_one.trans_le (m_one p)
  have hx := freq_pos N p
  have hh : ((|(p.2.val:ℝ)| / ((N:ℝ)*p.1.val) : ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hK : Differentiable ℂ (fun s : ℂ => eisensteinBesselK s (2*Real.pi*freq N p*z.im)) :=
    fun v => (eisensteinBesselK_analyticAt_order (by positivity) v).differentiableAt
  have hK' := hK.comp (differentiable_id.sub_const (1/2:ℂ))
  have hF : Differentiable ℂ (fun s : ℂ => factor Φ s p) := by
    unfold factor
    simp_rw [Complex.cpow_def_of_ne_zero hh]
    fun_prop
  exact (((hF.mul_const _).mul hK').mul_const _)

theorem tail_analytic (Φ : Weight N) (z : ℍ) (s : ℂ) : AnalyticAt ℂ (tail Φ z) s := by
  obtain ⟨k,hk⟩ := exists_nat_gt ‖s-1/2‖
  obtain ⟨g,hg,h⟩ := mode_bound Φ z k
  let U := Metric.ball (1/2:ℂ) (k:ℝ)
  have hu : IsOpen U := Metric.isOpen_ball
  have hs : s ∈ U := by simpa only [U,Metric.mem_ball,dist_eq_norm] using hk
  have hle (p : Index) (w : ℂ) (hw : w ∈ U) : ‖mode Φ z w p‖ ≤ g p :=
    h p w (by simpa only [U,Metric.mem_ball,dist_eq_norm] using (Metric.mem_ball.mp hw).le)
  exact (Complex.differentiableOn_tsum_of_summable_norm hg
    (fun p => (mode_diff Φ z p).differentiableOn) hu hle).analyticAt (hu.mem_nhds hs)

end
end Goldbach.Dyadic2k.HighModulus.R14
end

/- Source module R14RowsScale

-/
section
open Complex Filter MeasureTheory Set
open scoped Topology UpperHalfPlane FourierTransform
namespace Goldbach.Dyadic2k.HighModulus.R14
open R10Petersson BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

theorem sqrt_cpow {x : ℝ} (hx : 0 ≤ x) : (Real.sqrt x:ℂ) = (x:ℂ)^(1/2:ℂ) := by
  rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow hx]
  norm_num

theorem gammaR_mul (s : ℂ) : Gammaℝ (2*s) = (Real.pi:ℂ)^(-s) * Gamma s := by
  rw [Gammaℝ_def,show 2*s/2 = s by ring,show -(2*s)/2 = -s by ring]

theorem gammaLine_zero {s : ℂ} (hs : 1/2 < s.re) :
    Gammaℝ (2*s) * eisensteinLineFourier s 0 = Gammaℝ (2*s-1) := by
  have hg := Gamma_ne_zero_of_re_pos (by linarith : 0 < s.re)
  rw [line_zero s hs,gammaR_mul,show 2*s-1=2*(s-1/2) by ring,gammaR_mul,
    sqrt_cpow Real.pi_pos.le,show -(s-1/2)= -s+1/2 by ring,
    Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
  field_simp

theorem gammaLine_nonzero {s : ℂ} (hs : 1/2 < s.re) {x : ℝ} (hx : x ≠ 0) :
    Gammaℝ (2*s) * eisensteinLineFourier s x =
      2*((|x|:ℝ):ℂ)^(s-1/2)*eisensteinBesselK (s-1/2) (2*(Real.pi*|x|)) := by
  have hg := Gamma_ne_zero_of_re_pos (by linarith : 0 < s.re)
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hp : (Real.pi:ℂ)^(-s) * (Real.pi:ℂ)^(1/2:ℂ) * (Real.pi:ℂ)^(s-1/2) = 1 := by
    rw [← Complex.cpow_add _ _ hπ,← Complex.cpow_add _ _ hπ,show -s+1/2+(s-1/2) = 0 by ring,
      Complex.cpow_zero]
  rw [eisensteinLineFourier_besselK s hs hx,gammaR_mul,sqrt_cpow Real.pi_pos.le,
    Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le (abs_nonneg _)]
  calc
    _ = ((Real.pi:ℂ)^(-s) * (Real.pi:ℂ)^(1/2:ℂ) * (Real.pi:ℂ)^(s-1/2)) *
        (2*((|x|:ℝ):ℂ)^(s-1/2)*eisensteinBesselK (s-1/2) (2*(Real.pi*|x|))) := by field_simp
    _ = _ := by rw [hp,one_mul]

variable (N : ℕ) [NeZero N]

def width (z : ℍ) (c : ℕ+) := (c.val:ℝ)*z.im/N
def height (z : ℍ) (c : ℕ+) := (c.val:ℝ)^2*z.im
def scale (z : ℍ) (s : ℂ) (c : ℕ+) := Gammaℝ (2*s) * (N:ℂ) * (height z c:ℂ)^(-s)

theorem width_pos (z : ℍ) (c : ℕ+) : 0 < width N z c :=
  div_pos (mul_pos (Nat.cast_pos.mpr c.property) z.im_pos) (Nat.cast_pos.mpr (NeZero.pos N))

theorem height_pos (z : ℍ) (c : ℕ+) : 0 < height z c := by
  have : 0 < (c.val:ℝ) := Nat.cast_pos.mpr c.property
  unfold height
  positivity

theorem scale_ne_zero (z : ℍ) {s : ℂ} (hs : 1/2 < s.re) (c : ℕ+) : scale N z s c ≠ 0 := by
  have hN : (N:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have hG := Gammaℝ_ne_zero_of_re_pos (by norm_num;linarith : 0 < (2*s).re)
  rw [scale,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (height_pos z c).ne')]
  exact mul_ne_zero (mul_ne_zero hG hN) (Complex.exp_ne_zero _)

theorem scale_base (z : ℍ) (s : ℂ) (c : ℕ+) (m : ℤ) :
    scale N z s c * 𝓕 (profile s (width N z c)) m =
      ((c.val:ℂ)*z.im*(height z c:ℂ)^(-s)) *
      (Gammaℝ (2*s) * eisensteinLineFourier s (-(m:ℝ) * width N z c)) := by
  have hN : (N:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  rw [scale,profile_scale s (width_pos N z c),width,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_natCast,Complex.ofReal_natCast]
  field_simp

theorem scale_zero (z : ℍ) {s : ℂ} (hs : 1/2 < s.re) (c : ℕ+) :
    scale N z s c * 𝓕 (profile s (width N z c)) (0:ℤ) =
      (Gammaℝ (2*s-1)*(z.im:ℂ)^(1-s)) / (c.val:ℂ)^(2*s-1) := by
  have hc : (c.val:ℂ) ≠ 0 := by exact_mod_cast c.property.ne'
  have hy := Complex.ofReal_ne_zero.mpr z.im_pos.ne'
  rw [scale_base,Int.cast_zero,neg_zero,zero_mul,gammaLine_zero hs,height,Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (sq_nonneg _) z.im_pos.le,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.cpow_neg,Complex.cpow_neg,Complex.cpow_sub _ _ hy,Complex.cpow_sub _ _ hc,
    Complex.cpow_one,Complex.cpow_one,
    show (c.val:ℂ)^(2*s) = ((c.val:ℂ)^2)^s by
      simpa only [Nat.cast_ofNat] using Complex.natCast_cpow_natCast_mul c.val 2 s]
  rw [div_div_eq_mul_div]
  ring

end
end Goldbach.Dyadic2k.HighModulus.R14
end

/- Source module R14RowsNonzero

-/
section
open Complex Filter MeasureTheory Set
open scoped Topology UpperHalfPlane FourierTransform
namespace Goldbach.Dyadic2k.HighModulus.R14
open R10Petersson BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

variable (N : ℕ) [NeZero N]

theorem height_cpow (z : ℍ) (s : ℂ) (c : ℕ+) :
    (c.val:ℂ)*z.im*(height z c:ℂ)^(-s) =
      (Real.sqrt z.im:ℂ) * (height z c:ℂ)^(-(s-1/2)) := by
  have hc : 0 < (c.val:ℝ) := Nat.cast_pos.mpr c.property
  have he : (height z c:ℂ)^(1/2:ℂ) = (c.val:ℂ) * (Real.sqrt z.im:ℂ) := by
    rw [← sqrt_cpow (height_pos z c).le,height,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hc.le,
      Complex.ofReal_mul,Complex.ofReal_natCast]
  rw [show -(s-1/2)= -s+1/2 by ring,
    Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (height_pos z c).ne'),he]
  have hh : (Real.sqrt z.im:ℂ)^2 = z.im := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt z.im_pos.le]
  linear_combination -(c.val:ℂ)*(height z c:ℂ)^(-s) * hh

theorem scale_nonzero (z : ℍ) {s : ℂ} (hs : 1/2 < s.re) (p : Index) :
    scale N z s p.1 * 𝓕 (profile s (width N z p.1)) p.2.val =
      2 * ((|(p.2.val:ℝ)| / ((N:ℝ)*p.1.val):ℝ):ℂ)^(s-1/2) * (Real.sqrt z.im:ℂ) *
        eisensteinBesselK (s-1/2) (2*Real.pi*freq N p*z.im) := by
  have hc := zero_lt_one.trans_le (c_one p)
  have hm : (p.2.val:ℝ) ≠ 0 := Int.cast_ne_zero.mpr p.2.property
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hu := width_pos N z p.1
  have hh : |(p.2.val:ℝ)| / ((N:ℝ)*p.1.val) =
      (|(p.2.val:ℝ)| * width N z p.1) / height z p.1 := by
    unfold width height
    field_simp [z.im_pos.ne']
  rw [scale_base,gammaLine_nonzero hs (mul_ne_zero (neg_ne_zero.mpr hm) hu.ne'),
    height_cpow,abs_mul,abs_neg,abs_of_pos hu,hh,Complex.ofReal_div,
    Complex.div_cpow_ofReal_nonneg (by positivity) (height_pos z p.1).le,
    Complex.cpow_neg (height z p.1:ℂ),
    show 2*(Real.pi*(|(p.2.val:ℝ)| * width N z p.1))=2*Real.pi*freq N p*z.im by unfold width freq; ring]
  ring

variable {N : ℕ} [NeZero N]

theorem mode_profile (Φ : Weight N) (z : ℍ) {s : ℂ} (hs : 1/2 < s.re) (p : Index) :
    mode Φ z s p =
      coeff Φ p.1.val p.2.val * (scale N z s p.1 * 𝓕 (profile s (width N z p.1)) p.2.val) *
        cuspPhase (p.1.val * p.2.val) (z.re / N) := by
  rw [mode,factor,scale_nonzero N z hs p]
  ring

theorem profile_summable (N : ℕ) [NeZero N] (z : ℍ) {s : ℂ} (hs : 1/2 < s.re) (c : ℕ+) :
    Summable (fun m : ℤ => 𝓕 (profile s (width N z c)) m) := by
  let Φ : Weight N := fun _ d => if d = 0 then N else 0
  have he (m : ℤ) : coeff Φ c.val m = 1 := by
    have hN : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
    simp [coeff,Φ,ite_mul,hN]
  apply (Set.Finite.summable_compl_iff (finite_singleton (0:ℤ))).mp
  change Summable (fun m : {m : ℤ // m ≠ 0} => 𝓕 (profile s (width N z c)) m.val)
  have h : Summable (fun m : {m : ℤ // m ≠ 0} => ‖mode Φ z s (c,m)‖) :=
    (mode_sum Φ z s).comp_injective (Prod.mk_right_injective c)
  apply Summable.of_norm
  exact (h.mul_left ‖scale N z s c‖⁻¹).congr fun m => by
    rw [mode_profile Φ z hs]
    dsimp only
    rw [he,one_mul,norm_mul,cuspPhase_norm,mul_one,norm_mul,
      ← mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (scale_ne_zero N z hs c)),one_mul]

end
end Goldbach.Dyadic2k.HighModulus.R14
end

/- Source module R14RowsResidue

-/
section
open Complex Filter MeasureTheory Set
open scoped Topology UpperHalfPlane FourierTransform
namespace Goldbach.Dyadic2k.HighModulus.R14
open R10Petersson BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

variable {N : ℕ} [NeZero N]

def rep (p : ZMod N × ℤ) : ℤ := (p.1.val:ℤ) + N * p.2

theorem rep_cast (p : ZMod N × ℤ) : (rep p : ZMod N) = p.1 := by simp [rep]

def rowEquiv (N : ℕ) [NeZero N] : ZMod N × ℤ ≃ ℤ := Equiv.ofBijective rep (by
  constructor
  · rintro ⟨u,k⟩ ⟨v,l⟩ he
    have hu : u = v := by simpa only [rep_cast] using congrArg (Int.cast : ℤ → ZMod N) he
    subst v
    have hn : (N:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
    exact Prod.ext rfl (mul_left_cancel₀ hn (add_left_cancel he))
  · intro d
    let v := (d:ZMod N)
    obtain ⟨k,hk⟩ : (N:ℤ) ∣ d-(v.val:ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [v]
    exact ⟨(v,k),by unfold rep; dsimp; omega⟩)

def offset (z : ℍ) (c : ℕ+) (v : ZMod N) : ℝ := ((c.val:ℝ)*z.re+v.val)/N

theorem row_phase (z : ℍ) (c : ℕ+) (v : ZMod N) (m : ℤ) :
    fourier m (offset z c v : UnitAddCircle) =
      ZMod.stdAddChar ((m:ZMod N)*v) * cuspPhase (c.val*m) (z.re/N) := by
  rw [fourier_eq_cuspPhase,← cuspPhase_rep_eq_stdAddChar,cuspPhase,cuspPhase,cuspPhase,
    ← Complex.exp_add,offset]
  congr 1
  push_cast
  ring

theorem row_value (z : ℍ) (s : ℂ) (c : ℕ+) (v : ZMod N) (k : ℤ) :
    eisensteinLatticeTerm z s (c.val,rep (v,k)) =
      (height z c:ℂ)^(-s) * profile s (width N z c) (offset z c v+k) := by
  have hc : 0 < (c.val:ℝ) := Nat.cast_pos.mpr c.property
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hy := z.im_pos
  have he : z.im / Complex.normSq (R10Petersson.latticeDenominator z (c.val,rep (v,k))) =
      (height z c)⁻¹ * (1+((width N z c)⁻¹*(offset z c v+k))^2)⁻¹ := by
    simp only [R10Petersson.latticeDenominator,Complex.normSq_apply,Complex.add_re,Complex.mul_re,
      Complex.intCast_re,Complex.intCast_im,Complex.natCast_re,Complex.natCast_im,mul_zero,Complex.add_im,Complex.mul_im,zero_mul, add_zero,sub_zero,rep,Int.cast_add,Int.cast_natCast,Int.cast_mul,height,width,offset]
    change z.im / (((c.val:ℝ)*z.re + ((v.val:ℝ)+N*k)) * ((c.val:ℝ)*z.re + ((v.val:ℝ)+N*k)) + ((c.val:ℝ)*z.im)*((c.val:ℝ)*z.im)) = _
    field_simp
    ring
  rw [eisensteinLatticeTerm,he,Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg
    (inv_nonneg.mpr (height_pos z c).le) (by positivity),Complex.ofReal_inv,Complex.ofReal_inv,
    Complex.inv_cpow_ofReal_nonneg (height_pos z c).le,Complex.inv_cpow_ofReal_nonneg (by positivity),
    ← Complex.cpow_neg,← Complex.cpow_neg]
  rfl

def piece (Φ : Weight N) (z : ℍ) (s : ℂ) (c : ℕ+) (v : ZMod N) (m : ℤ) :=
  (Φ c.val v * ZMod.stdAddChar ((m:ZMod N)*v)) / N *
    (scale N z s c * 𝓕 (profile s (width N z c)) m) * cuspPhase (c.val*m) (z.re/N)

theorem row_poisson (Φ : Weight N) (z : ℍ) {s : ℂ} (hs : 1 < s.re) (c : ℕ+) (v : ZMod N) :
    Gammaℝ (2*s) * (∑' k, term Φ z s (c.val,rep (v,k))) =
      ∑' m : ℤ, piece Φ z s c v m := by
  have hN : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    (profile_cont s (width N z c)) (by linarith : 1 < 2*s.re)
    (profile_decay hs (width_pos N z c)) (profile_summable N z (by linarith : 1/2 < s.re) c)
      (offset z c v)
  simp only [term,Int.cast_natCast,rep_cast,row_value,tsum_mul_left]
  rw [h,← tsum_mul_left,← tsum_mul_left,← tsum_mul_left]
  apply tsum_congr
  intro m
  rw [row_phase,piece,scale]
  field_simp

end
end Goldbach.Dyadic2k.HighModulus.R14
end

/- Source module R14RowsPoisson

-/
section
open Complex Filter MeasureTheory Set
open scoped Topology UpperHalfPlane FourierTransform
namespace Goldbach.Dyadic2k.HighModulus.R14
open R10Petersson BilateralLocal.Petersson
noncomputable section
variable {N : ℕ} [NeZero N]

theorem piece_sum (Φ : Weight N) (z : ℍ) {s : ℂ} (hs : 1 < s.re) (c : ℕ+) (v : ZMod N) :
    Summable (piece Φ z s c v) := by
  apply Summable.of_norm
  have h := (((profile_summable N z (by linarith : 1/2 < s.re) c).mul_left (scale N z s c)).mul_left
    (Φ c.val v / (N:ℂ))).norm
  refine h.congr fun m => ?_
  simp [piece,cuspPhase_norm,ZMod.stdAddChar_apply]

def row (Φ : Weight N) (z : ℍ) (s : ℂ) (c : ℕ+) (m : ℤ) :=
  coeff Φ c.val m * (scale N z s c * 𝓕 (profile s (width N z c)) m) *
    cuspPhase (c.val*m) (z.re/N)

theorem row_eq (Φ : Weight N) (z : ℍ) (s : ℂ) (c : ℕ+) (m : ℤ) :
    row Φ z s c m = ∑ v : ZMod N, piece Φ z s c v m := by
  rw [row,coeff,Finset.sum_div,Finset.sum_mul,Finset.sum_mul]
  rfl

theorem row_complete (Φ : Weight N) (z : ℍ) {s : ℂ} (hs : 1 < s.re) (c : ℕ+) :
    Gammaℝ (2*s) * (∑' d, term Φ z s (c.val,d)) = ∑' m, row Φ z s c m := by
  let f (d : ℤ) := term Φ z s (c.val,d)
  have hf : Summable f := (summable_term Φ z hs).of_norm.comp_injective (Prod.mk_right_injective (c.val:ℤ))
  have hr : Summable (fun p : ZMod N × ℤ => f (rep p)) := (rowEquiv N).summable_iff.mpr hf
  change Gammaℝ (2*s) * (∑' d, f d) = _
  rw [← (rowEquiv N).tsum_eq f]
  change Gammaℝ (2*s) * (∑' p : ZMod N × ℤ, f (rep p)) = _
  rw [hr.tsum_prod,tsum_fintype,Finset.mul_sum]
  simp_rw [row_eq]
  rw [Summable.tsum_finsetSum (fun v _ => piece_sum Φ z hs c v)]
  exact Finset.sum_congr rfl (fun v _ => row_poisson Φ z hs c v)

def constMode (Φ : Weight N) (z : ℍ) (s : ℂ) (c : ℕ+) :=
  (avg Φ c.val / (c.val:ℂ)^(2*s-1)) * (Gammaℝ (2*s-1)*(z.im:ℂ)^(1-s))

theorem row_split (Φ : Weight N) (z : ℍ) {s : ℂ} (hs : 1 < s.re) (c : ℕ+) :
    Gammaℝ (2*s) * (∑' d, term Φ z s (c.val,d)) =
      constMode Φ z s c + ∑' m : {m : ℤ // m ≠ 0}, mode Φ z s (c,m) := by
  have hr : Summable (row Φ z s c) := by
    simp_rw [show row Φ z s c = fun m => ∑ v : ZMod N, piece Φ z s c v m from funext (row_eq Φ z s c)]
    exact summable_sum (fun v _ => piece_sum Φ z hs c v)
  have hr₀ : row Φ z s c 0 = constMode Φ z s c := by
    rw [row,scale_zero N z (by linarith : 1/2 < s.re) c,constMode]
    simp [coeff,avg,cuspPhase]
    ring
  rw [row_complete Φ z hs c,← hr.sum_add_tsum_subtype_compl {(0:ℤ)},Finset.sum_singleton,hr₀]
  congr 1
  simp_rw [mode_profile Φ z (by linarith : 1/2 < s.re)]
  let e : {m : ℤ // m ≠ 0} ≃ {m : ℤ // m ∉ ({0}:Finset ℤ)} :=
    Equiv.subtypeEquivRight (fun m => by simp)
  rw [← e.tsum_eq (fun x => row Φ z s c x.val)]
  rfl

end
end Goldbach.Dyadic2k.HighModulus.R14
end

/- Source module R14RowsCompleted

-/
section
open Complex Filter MeasureTheory Set
open scoped Topology UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus.R14
noncomputable section
variable {N : ℕ} [NeZero N]

theorem const_sum {Φ : Weight N} (h : Even Φ) (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    Summable (constMode Φ z s) ∧
      ∑' c : ℕ+, constMode Φ z s c = outTerm Φ s * (z.im:ℂ)^(1-s) := by
  have hs' : 1 < (2*s-1).re := by norm_num; linarith
  refine ⟨(l_summable (avg Φ) hs').mul_right _,?_⟩
  unfold constMode outTerm
  rw [tsum_mul_right,← l_sum h.avg hs']
  ring

theorem rows_positive {Φ : Weight N} (h : Even Φ) (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    Gammaℝ (2*s)*(∑' c : ℕ+, ∑' d, term Φ z s (c.val,d)) =
      outTerm Φ s * (z.im:ℂ)^(1-s) + tail Φ z s := by
  have hm : Summable (mode Φ z s) := (mode_sum Φ z s).of_norm
  obtain ⟨hC,hT⟩ := const_sum h z hs
  rw [← tsum_mul_left,← hT,tail,hm.tsum_prod,← hC.tsum_add hm.prod]
  exact tsum_congr fun c => row_split Φ z hs c

theorem completed_eq {Φ : Weight N} (h : Even Φ) (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    completed Φ z s = Gammaℝ (2*s) * full Φ z s := by
  have ht : Summable (term Φ z s) := (summable_term Φ z hs).of_norm
  rw [completed,add_assoc,← rows_positive h z hs,← row_zero h z hs,full,ht.tsum_prod,
    tsum_int_eq_zero_add_two_mul_tsum_pnat (row_even h z s) ht.prod]
  ring

end
end Goldbach.Dyadic2k.HighModulus.R14
end

/- Source module R14RowsAnalytic

-/
section
open Complex Filter MeasureTheory Set
open scoped Topology UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus.R14
noncomputable section

variable {N : ℕ} [NeZero N]

theorem L_analytic (A : ZMod N → ℂ) {s : ℂ} (hs : s.im ≠ 0) :
    AnalyticAt ℂ (ZMod.completedLFunction A) s := by
  let U := {u : ℂ | u.im ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun Complex.continuous_im continuous_const
  have h : DifferentiableOn ℂ (ZMod.completedLFunction A) U := by
    intro u hu
    exact (ZMod.differentiableAt_completedLFunction A u
      (Or.inl (fun he => hu (by rw [he,Complex.zero_im])))
      (Or.inl (fun he => hu (by rw [he,Complex.one_im])))).differentiableWithinAt
  exact h.analyticAt (hU.mem_nhds hs)

theorem in_analytic (Φ : Weight N) (s : ℂ) (hs : s.im ≠ 0) :
    AnalyticAt ℂ (inTerm Φ) s := by
  have h₁ : (2*s).im ≠ 0 := by simp [Complex.mul_im,hs]
  have ht : AnalyticAt ℂ (fun w : ℂ => 2*w) s := analyticAt_const.mul analyticAt_id
  unfold inTerm
  exact (L_analytic (Φ 0) h₁).comp ht

theorem out_analytic (Φ : Weight N) (s : ℂ) (hs : s.im ≠ 0) :
    AnalyticAt ℂ (outTerm Φ) s := by
  have h₂ : (2*s-1).im ≠ 0 := by simp [Complex.mul_im,hs]
  have ht : AnalyticAt ℂ (fun w : ℂ => 2*w) s := analyticAt_const.mul analyticAt_id
  have hu : AnalyticAt ℂ (fun w : ℂ => 2*w-1) s := ht.sub analyticAt_const
  change AnalyticAt ℂ (ZMod.completedLFunction (avg Φ) ∘ (fun w : ℂ => 2*w-1)) s
  exact AnalyticAt.comp_of_eq (L_analytic (avg Φ) h₂) hu rfl

theorem cpow_analytic (z : ℍ) (s : ℂ) : AnalyticAt ℂ (fun w : ℂ => (z.im:ℂ)^w) s := by
  simp_rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr z.im_pos.ne')]
  exact (analyticAt_const.mul analyticAt_id).cexp

theorem completed_analytic (Φ : Weight N) (z : ℍ) (s : ℂ) (hs : s.im ≠ 0) :
    AnalyticAt ℂ (completed Φ z) s := by
  have hv : AnalyticAt ℂ (fun w : ℂ => 1-w) s := analyticAt_const.sub analyticAt_id
  unfold completed
  exact (((in_analytic Φ s hs).mul (cpow_analytic z s)).add
    ((out_analytic Φ s hs).mul ((cpow_analytic z (1-s)).comp hv))).add (tail_analytic Φ z s)

end
end Goldbach.Dyadic2k.HighModulus.R14
end

/- Source module R14Automorph

-/
section
open Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate MatrixGroups Topology
namespace Goldbach.Dyadic2k.HighModulus
open R10Petersson
noncomputable section
namespace R14

open BilateralLocal.Petersson
variable {N : ℕ} [NeZero N] {Φ : Weight N} {s a : ℂ}

theorem completed_diff (Φ : Weight N) (z : ℍ) : DifferentiableOn ℂ (completed Φ z) Two.upper :=
  fun s hs => (completed_analytic Φ z s (ne_of_gt hs)).differentiableAt.differentiableWithinAt

theorem completed_act (h : Even Φ) (g : SL(2, ℤ)) (z : ℍ) (hs : 0 < s.im) :
    completed Φ (g • z) s = completed (translate Φ g) z s := by
  have he := Two.transfer (completed_diff Φ (g • z)) (completed_diff (translate Φ g) z)
    (X:=fun _ => 1) (differentiableOn_const _) (fun t ht => by
      rw [one_mul,completed_eq h _ ht,completed_eq (h.translate g) _ ht,full_act]) hs
  exact he.trans (one_mul _)

theorem Two.Axis.completed_hecke (ha : Two.Axis Φ a) (h : Even Φ) (z : ℍ) (hs : 0 < s.im) :
    dyadicHeckeOnHalfPlane (fun w => completed Φ w s) z =
      (Two.localRoot a s + (Two.localRoot a s)⁻¹) * completed Φ z s := by
  refine Two.transfer (Two.hecke_diff _ (completed_diff Φ) z) (completed_diff Φ z)
    (Two.root_diff ha.ne).differentiableOn ?_ hs
  intro v hv
  simp_rw [completed_eq h _ hv]
  rw [Two.hecke_scale,ha.hecke hv,mul_left_comm]

def Invariant (Φ : Weight N) : Prop :=
  ∀ g ∈ CongruenceSubgroup.Gamma0 N, translate Φ g = Φ

theorem Invariant.level (hi : Invariant Φ) (h : Even Φ) (hs : 0 < s.im) (b : ℂ) :
    atLevel N (fun z => b * completed Φ z s) := by
  intro γ hγ z
  dsimp only
  rw [completed_act h γ z hs,hi γ hγ]

theorem channel_of_rows (hi : Invariant Φ) (h : Even Φ) (ha : Two.Axis Φ a)
    (hs : 0 < s.im) (hr : s.re = 1/2) (b : ℂ)
    (hc : Continuous (fun z => b * completed Φ z s)) :
    R8Spectrum.R8Induced N s.im (fun z => b * completed Φ z s) := by
  obtain ⟨l,hl,he⟩ := Two.eigen_real ha.unit hr
  refine .inr ⟨l,hl,hc,hi.level h hs b,fun z => ?_⟩
  rw [Two.hecke_scale,ha.completed_hecke h z hs,he,mul_left_comm]
end R14
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R13MassCuspWidthGeometry

-/
section
open Matrix SpecialLinearGroup GeneralLinearGroup OnePoint Set
open scoped MatrixGroups UpperHalfPlane Pointwise

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

  
def gamma0CuspWidth (N : ℕ) (g : SL(2, ℤ)) : ℕ :=
  N / N.gcd ((g 1 0).natAbs ^ 2)

theorem gamma0CuspWidth_pos {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ)) :
    0 < gamma0CuspWidth N g := by
  unfold gamma0CuspWidth
  exact Nat.div_pos (Nat.le_of_dvd hN (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hN)

theorem gamma0CuspWidth_dvd (N : ℕ) (g : SL(2, ℤ)) :
    gamma0CuspWidth N g ∣ N :=
  ⟨N.gcd ((g 1 0).natAbs ^ 2), (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm⟩

private theorem modular_bottom_left_inv (g : SL(2, ℤ)) :
    (g⁻¹ : SL(2, ℤ)) 1 0 = -g 1 0 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  rfl

private theorem modular_bottom_left_mul_of_zero {g h : SL(2, ℤ)}
    (hg : g 1 0 = 0) (hh : h 1 0 = 0) : (g * h : SL(2, ℤ)) 1 0 = 0 := by
  change (g.val * h.val) 1 0 = _
  simp [Matrix.mul_apply, Fin.sum_univ_two, hg, hh]

 
 
theorem modular_conjugate_translation_bottom_left (g : SL(2, ℤ)) (k : ℤ) :
    (g * ModularGroup.T ^ k * g⁻¹ : SL(2, ℤ)) 1 0 = -(g 1 0) ^ 2 * k := by
  change (g.val * (ModularGroup.T ^ k : SL(2, ℤ)).val * (g⁻¹ : SL(2, ℤ)).val) 1 0 = _
  rw [ModularGroup.coe_T_zpow, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem cuspWidth_dvd_gcd_cancel {N d : ℕ} (hN : 0 < N) (k : ℕ) :
    N ∣ d * k ↔ N / N.gcd d ∣ k := by
  let r := N.gcd d
  let a := N / r
  let b := d / r
  have hr : 0 < r := Nat.gcd_pos_of_pos_left d hN
  have ha : a * r = N := Nat.div_mul_cancel (Nat.gcd_dvd_left N d)
  have hb : b * r = d := Nat.div_mul_cancel (Nat.gcd_dvd_right N d)
  have hab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hr
  have hbk : b * k * r = d * k := by rw [mul_right_comm, hb]
  have h : N ∣ d * k ↔ a ∣ b * k := by
    simpa only [ha, hbk] using (Nat.mul_dvd_mul_iff_right (a := a) (b := b * k) hr)
  exact h.trans ⟨hab.dvd_of_dvd_mul_left, fun hk => dvd_mul_of_dvd_right hk b⟩

 
 
theorem gamma0_conjugate_translation_mem_iff {N : ℕ} (hN : 0 < N)
    (g : SL(2, ℤ)) (k : ℤ) :
    g * ModularGroup.T ^ k * g⁻¹ ∈ CongruenceSubgroup.Gamma0 N ↔
      (gamma0CuspWidth N g : ℤ) ∣ k := by
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd,
    modular_conjugate_translation_bottom_left, neg_mul, dvd_neg]
  have hleft : ((N : ℤ) ∣ (g 1 0) ^ 2 * k) ↔ N ∣ (g 1 0).natAbs ^ 2 * k.natAbs := by
    rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast, Int.natAbs_mul, Int.natAbs_pow]
  have hright : ((gamma0CuspWidth N g : ℤ) ∣ k) ↔ gamma0CuspWidth N g ∣ k.natAbs := by
    rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  rw [hleft, hright]
  exact cuspWidth_dvd_gcd_cancel hN _

theorem gamma0CuspWidth_isLeast {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ)) :
    IsLeast {k : ℕ | 0 < k ∧
      g * ModularGroup.T ^ (k : ℤ) * g⁻¹ ∈ CongruenceSubgroup.Gamma0 N} (gamma0CuspWidth N g) := by
  refine ⟨⟨gamma0CuspWidth_pos hN g, (gamma0_conjugate_translation_mem_iff hN g _).mpr (dvd_refl _)⟩, ?_⟩
  intro k hk
  exact Nat.le_of_dvd hk.1 (Int.natCast_dvd_natCast.mp
    ((gamma0_conjugate_translation_mem_iff hN g _).mp hk.2))

 
 
theorem gamma0_pullback_invariant_cuspWidth {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ)) {E : Type*}
    {f : ℍ → E} (hf : ∀ (h : Gamma0Perm N) (z : ℍ), f (h • z) = f z) (z : ℍ) :
    f (g • (ModularGroup.T ^ (gamma0CuspWidth N g : ℤ) • z)) = f (g • z) := by
  let t := ModularGroup.T ^ (gamma0CuspWidth N g : ℤ)
  have ht : g * t * g⁻¹ ∈ CongruenceSubgroup.Gamma0 N :=
    (gamma0_conjugate_translation_mem_iff hN g _).mpr (dvd_refl _)
  let h : Gamma0Perm N := ⟨modularPerm (g * t * g⁻¹), g * t * g⁻¹, ht, rfl⟩
  have hact : h • (g • z) = g • (t • z) := by
    change modularPerm (g * t * g⁻¹) • (g • z) = _
    rw [modularPerm_smul, mul_smul, inv_smul_smul, mul_smul]
  exact hact ▸ hf h (g • z)

  
def cuspHoroball (Y : ℝ) : Set ℍ := {z | Y < z.im}

private theorem modular_im_le_of_bottom_zero {g : SL(2, ℤ)} (hc : g 1 0 = 0) (z : ℍ) :
    (g • z).im ≤ z.im := by
  have hd : g 1 1 ≠ 0 := by
    intro h
    have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = (1 : ℤ) :=
      (Matrix.det_fin_two g.val).symm.trans g.property
    simp [hc, h] at hdet
  have hD : (1 : ℝ) ≤ (g 1 1 : ℝ) ^ 2 := by
    exact_mod_cast (one_le_sq_iff_one_le_abs _).mpr (Int.one_le_abs hd)
  rw [ModularGroup.im_smul_eq_div_normSq, modular_denominator]
  have hnorm : Complex.normSq ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) = (g 1 1 : ℝ) ^ 2 := by
    simp [hc, Complex.normSq_apply, pow_two]
  rw [hnorm]
  exact div_le_self z.im_pos.le hD

theorem modular_im_eq_of_bottom_zero {g : SL(2, ℤ)} (hc : g 1 0 = 0) (z : ℍ) :
    (g • z).im = z.im := by
  have hi : (g⁻¹ : SL(2, ℤ)) 1 0 = 0 := by rw [modular_bottom_left_inv, hc, neg_zero]
  exact le_antisymm (modular_im_le_of_bottom_zero hc z)
    (by simpa only [inv_smul_smul] using modular_im_le_of_bottom_zero hi (g • z))

theorem modular_im_le_one_div_of_bottom_ne_zero {g : SL(2, ℤ)} (hc : g 1 0 ≠ 0) (z : ℍ) :
    (g • z).im ≤ 1 / z.im := by
  rw [ModularGroup.im_smul_eq_div_normSq, modular_denominator]
  have hC : (1 : ℝ) ≤ (g 1 0 : ℝ) ^ 2 := by
    exact_mod_cast (one_le_sq_iff_one_le_abs _).mpr (Int.one_le_abs hc)
  have hnorm : Complex.normSq ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) =
      ((g 1 0 : ℝ) * z.re + (g 1 1 : ℝ)) ^ 2 + (g 1 0 : ℝ) ^ 2 * z.im ^ 2 := by
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  have hD : z.im ^ 2 ≤ Complex.normSq ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) := by
    rw [hnorm]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hC) (sq_nonneg z.im),
      sq_nonneg ((g 1 0 : ℝ) * z.re + (g 1 1 : ℝ))]
  calc
    _ ≤ z.im / z.im ^ 2 := div_le_div_of_nonneg_left z.im_pos.le (sq_pos_of_pos z.im_pos) hD
    _ = _ := by field_simp

theorem modular_smul_cuspHoroball_eq {g : SL(2, ℤ)} (hc : g 1 0 = 0) (Y : ℝ) :
    g • cuspHoroball Y = cuspHoroball Y := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa only [cuspHoroball, mem_ofPred_eq, modular_im_eq_of_bottom_zero hc] using hw
  · intro hz
    have hi : (g⁻¹ : SL(2, ℤ)) 1 0 = 0 := by rw [modular_bottom_left_inv, hc, neg_zero]
    exact ⟨g⁻¹ • z, by
      simpa only [cuspHoroball, mem_ofPred_eq, modular_im_eq_of_bottom_zero hi] using hz,
      smul_inv_smul g z⟩

 

 
theorem modular_cuspHoroball_disjoint {g : SL(2, ℤ)} (hc : g 1 0 ≠ 0)
    {Y : ℝ} (hY : 1 ≤ Y) : Disjoint (g • cuspHoroball Y) (cuspHoroball Y) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨w, hw, rfl⟩ hw'
  change Y < w.im at hw
  change Y < (g • w).im at hw'
  have hdiv : 1 / w.im ≤ 1 := (div_le_one w.im_pos).mpr (hY.trans hw.le)
  exact (not_lt_of_ge ((modular_im_le_one_div_of_bottom_ne_zero hc w).trans (hdiv.trans hY))) hw'

  
abbrev Gamma0CuspOrbits (N : ℕ) :=
  CuspOrbits (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ))

  
def gamma0CuspAt (N : ℕ) [NeZero N] (g : SL(2, ℤ)) : Gamma0CuspOrbits N :=
  ⟦⟨mapGL ℝ g • (OnePoint.infty : OnePoint ℝ),
    (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
      (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ))).mpr
      (isCusp_SL2Z_iff'.mpr ⟨g, rfl⟩)⟩⟧

theorem gamma0CuspAt_surjective (N : ℕ) [NeZero N] : Function.Surjective (gamma0CuspAt N) := by
  refine Quotient.ind ?_
  intro c
  have hc := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
    (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ))).mp c.property
  obtain ⟨g, hg⟩ := isCusp_SL2Z_iff'.mp hc
  exact ⟨g, congrArg (Quotient.mk _) (Subtype.ext hg.symm)⟩

  
def gamma0CuspRepresentative (N : ℕ) [NeZero N] (c : Gamma0CuspOrbits N) : SL(2, ℤ) :=
  (gamma0CuspAt_surjective N c).choose

theorem gamma0CuspAt_representative (N : ℕ) [NeZero N] (c : Gamma0CuspOrbits N) :
    gamma0CuspAt N (gamma0CuspRepresentative N c) = c :=
  (gamma0CuspAt_surjective N c).choose_spec

private theorem mapGL_smul_infty_iff {g : SL(2, ℤ)} :
    mapGL ℝ g • (OnePoint.infty : OnePoint ℝ) = OnePoint.infty ↔ g 1 0 = 0 := by
  rw [smul_infty_eq_self_iff]
  change ((g 1 0 : ℤ) : ℝ) = 0 ↔ _
  exact Int.cast_eq_zero

 

 
theorem gamma0CuspAt_eq_iff (N : ℕ) [NeZero N] (a b : SL(2, ℤ)) :
    gamma0CuspAt N a = gamma0CuspAt N b ↔
      ∃ g : CongruenceSubgroup.Gamma0 N, (b⁻¹ * g.val * a : SL(2, ℤ)) 1 0 = 0 := by
  constructor
  · intro h
    have hrel := Quotient.exact h.symm
    obtain ⟨g, hg⟩ := hrel
    obtain ⟨c, hc, hcg⟩ := g.property
    have heq : mapGL ℝ c • (mapGL ℝ a • (OnePoint.infty : OnePoint ℝ)) =
        mapGL ℝ b • (OnePoint.infty : OnePoint ℝ) := by
      rw [hcg]
      exact congrArg Subtype.val hg
    refine ⟨⟨c, hc⟩, mapGL_smul_infty_iff.mp ?_⟩
    change mapGL ℝ (b⁻¹ * c * a) • (OnePoint.infty : OnePoint ℝ) = OnePoint.infty
    rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, heq, inv_smul_smul]
  · rintro ⟨g, hg⟩
    have hfix := mapGL_smul_infty_iff.mpr hg
    rw [map_mul, map_mul, map_inv, mul_smul, mul_smul] at hfix
    have heq : mapGL ℝ g.val • (mapGL ℝ a • (OnePoint.infty : OnePoint ℝ)) =
        mapGL ℝ b • (OnePoint.infty : OnePoint ℝ) := by
      simpa only [smul_inv_smul] using
        congrArg (fun x : OnePoint ℝ => mapGL ℝ b • x) hfix
    apply Eq.symm
    exact Quotient.sound ⟨⟨mapGL ℝ g.val, g.val, g.property, rfl⟩, Subtype.ext heq⟩

  
def cuspHoroballAt (g : SL(2, ℤ)) (Y : ℝ) : Set ℍ := g • cuspHoroball Y

theorem gamma0_cuspHoroballAt_disjoint (N : ℕ) [NeZero N] {a b : SL(2, ℤ)}
    (h : gamma0CuspAt N a ≠ gamma0CuspAt N b) (g : CongruenceSubgroup.Gamma0 N)
    {Y : ℝ} (hY : 1 ≤ Y) :
    Disjoint (g.val • cuspHoroballAt a Y) (cuspHoroballAt b Y) := by
  refine Set.disjoint_left.mpr ?_
  rintro z ⟨_, ⟨p, hp, rfl⟩, hz⟩ ⟨q, hq, hz'⟩
  change g.val • (a • p) = z at hz
  change b • q = z at hz'
  let m := b⁻¹ * g.val * a
  have hm : m • p = q := by
    dsimp only [m]
    rw [mul_smul, mul_smul, hz, ← hz', inv_smul_smul]
  have hne : m 1 0 ≠ 0 := fun he => h ((gamma0CuspAt_eq_iff N a b).mpr ⟨g, he⟩)
  exact (Set.disjoint_left.mp (modular_cuspHoroball_disjoint hne hY)) ⟨p, hp, hm⟩ hq

theorem gamma0_cuspHoroballAt_eq_of_same_cusp (N : ℕ) [NeZero N] {a b : SL(2, ℤ)}
    (h : gamma0CuspAt N a = gamma0CuspAt N b) (Y : ℝ) :
    ∃ g : CongruenceSubgroup.Gamma0 N, g.val • cuspHoroballAt a Y = cuspHoroballAt b Y := by
  obtain ⟨g, hg⟩ := (gamma0CuspAt_eq_iff N a b).mp h
  let m := b⁻¹ * g.val * a
  have hm : b * m = g.val * a := by dsimp only [m]; group
  refine ⟨g, ?_⟩
  unfold cuspHoroballAt
  rw [← mul_smul, ← hm, mul_smul, modular_smul_cuspHoroball_eq hg]

theorem modularPerm_mem_gamma0Perm_iff (N : ℕ) (g : SL(2, ℤ)) :
    modularPerm g ∈ Gamma0Perm N ↔ g ∈ CongruenceSubgroup.Gamma0 N := by
  constructor
  · rintro ⟨h, hh, he⟩
    change h ∈ CongruenceSubgroup.Gamma0 N at hh
    rcases (modularPerm_eq_iff h g).mp he with rfl | h
    · exact hh
    rw [CongruenceSubgroup.Gamma0_mem] at hh ⊢
    rw [h] at hh
    change ((-(g 1 0) : ℤ) : ZMod N) = 0 at hh
    simpa only [Int.cast_neg, neg_eq_zero] using hh
  · intro hg
    exact ⟨g, hg, rfl⟩

 
 
theorem gamma0Cusp_stabilizer_acts_as_translation {N : ℕ} (hN : 0 < N)
    (a : SL(2, ℤ)) (g : CongruenceSubgroup.Gamma0 N)
    (hc : (a⁻¹ * g.val * a : SL(2, ℤ)) 1 0 = 0) :
    ∃ k : ℤ, (gamma0CuspWidth N a : ℤ) ∣ k ∧
      ∀ z : ℍ, (a⁻¹ * g.val * a : SL(2, ℤ)) • z = ModularGroup.T ^ k • z := by
  let q := a⁻¹ * g.val * a
  obtain ⟨k, hk⟩ := ModularGroup.exists_eq_T_zpow_of_c_eq_zero hc
  have hp : modularPermHom q = modularPermHom (ModularGroup.T ^ k) := by
    apply Subtype.ext
    apply Equiv.ext
    intro z
    exact hk z
  have hΓ : modularPerm (a * ModularGroup.T ^ k * a⁻¹) = modularPerm g.val := by
    change modularPermHom (a * ModularGroup.T ^ k * a⁻¹) = modularPermHom g.val
    rw [map_mul, map_mul, ← hp, ← map_mul, ← map_mul]
    congr 1
    dsimp only [q]
    group
  have hmem : modularPerm (a * ModularGroup.T ^ k * a⁻¹) ∈ Gamma0Perm N := by
    rw [hΓ]
    exact (modularPerm_mem_gamma0Perm_iff N g.val).mpr g.property
  exact ⟨k, (gamma0_conjugate_translation_mem_iff hN a k).mp
    ((modularPerm_mem_gamma0Perm_iff N _).mp hmem), hk⟩

 
 
def cuspWidthStrip (N : ℕ) (a : SL(2, ℤ)) (Y : ℝ) : Set ℍ :=
  cuspHoroball Y ∩ UpperHalfPlane.re ⁻¹' Ico 0 (gamma0CuspWidth N a : ℝ)

private theorem modular_T_zpow_im (k : ℤ) (z : ℍ) : (ModularGroup.T ^ k • z).im = z.im :=
  ModularGroup.im_T_zpow_smul z k

private theorem cuspWidth_translation_unique {W : ℕ} (hW : 0 < W) {x : ℝ} {k l : ℤ}
    (hk : (W : ℤ) ∣ k) (hl : (W : ℤ) ∣ l)
    (hxk : x + k ∈ Ico (0 : ℝ) (W : ℝ)) (hxl : x + l ∈ Ico (0 : ℝ) (W : ℝ)) : k = l := by
  obtain ⟨j, hj⟩ := dvd_sub hk hl
  have hWℝ : (0 : ℝ) < W := by exact_mod_cast hW
  by_contra hne
  have hj₀ : j ≠ 0 := by
    intro h0
    apply hne
    rw [h0, mul_zero] at hj
    exact sub_eq_zero.mp hj
  have hlower : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj₀
  have habs : |((k - l : ℤ) : ℝ)| < (W : ℝ) := by
    apply abs_lt.mpr
    push_cast
    exact ⟨by linarith [hxk.1, hxl.2], by linarith [hxk.2, hxl.1]⟩
  rw [hj, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos hWℝ] at habs
  exact (not_lt_of_ge (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hlower hWℝ.le)) habs

 
 
theorem cuspWidthStrip_exists_unique_translation {N : ℕ} (hN : 0 < N) (a : SL(2, ℤ))
    {Y : ℝ} {z : ℍ} (hz : z ∈ cuspHoroball Y) :
    ∃! k : ℤ, (gamma0CuspWidth N a : ℤ) ∣ k ∧ ModularGroup.T ^ k • z ∈ cuspWidthStrip N a Y := by
  let W := gamma0CuspWidth N a
  let j := ⌊z.re / (W : ℝ)⌋
  let k : ℤ := -(W : ℤ) * j
  have hW : 0 < W := gamma0CuspWidth_pos hN a
  have hWℝ : (0 : ℝ) < W := by exact_mod_cast hW
  have hfloor : (j : ℝ) * W ≤ z.re := (le_div_iff₀ hWℝ).mp (Int.floor_le _)
  have hsucc : z.re < ((j : ℝ) + 1) * W := (div_lt_iff₀ hWℝ).mp (Int.lt_floor_add_one _)
  have hk : (W : ℤ) ∣ k := ⟨-j, by dsimp only [k]; ring⟩
  have hxk : z.re + k ∈ Ico (0 : ℝ) (W : ℝ) := by
    dsimp only [k]
    push_cast
    exact ⟨by linarith, by linarith⟩
  refine ⟨k, ⟨hk, ?_⟩, ?_⟩
  · constructor
    · simpa only [cuspHoroball, mem_ofPred_eq, modular_T_zpow_im] using hz
    · change (ModularGroup.T ^ k • z).re ∈ Ico (0 : ℝ) (W : ℝ)
      rwa [ModularGroup.re_T_zpow_smul]
  · rintro l ⟨hl, hxl⟩
    have hx : z.re + l ∈ Ico (0 : ℝ) (W : ℝ) := by
      have h := hxl.2
      change (ModularGroup.T ^ l • z).re ∈ Ico (0 : ℝ) (W : ℝ) at h
      rwa [ModularGroup.re_T_zpow_smul] at h
    exact cuspWidth_translation_unique hW hl hk hx hxk

 
 
theorem gamma0_cuspWidthStrip_injective {N : ℕ} (hN : 0 < N) (a : SL(2, ℤ))
    (g : CongruenceSubgroup.Gamma0 N) {Y : ℝ} (hY : 1 ≤ Y)
    {z w : ℍ} (hz : z ∈ cuspWidthStrip N a Y) (hw : w ∈ cuspWidthStrip N a Y)
    (he : g.val • (a • z) = a • w) : z = w := by
  let m := a⁻¹ * g.val * a
  have hm : m • z = w := by
    dsimp only [m]
    rw [mul_smul, mul_smul, he, inv_smul_smul]
  have hbottom : m 1 0 = 0 := by
    by_contra hc
    exact (Set.disjoint_left.mp (modular_cuspHoroball_disjoint hc hY)) ⟨z, hz.1, hm⟩ hw.1
  obtain ⟨k, hk, haction⟩ := gamma0Cusp_stabilizer_acts_as_translation hN a g hbottom
  have hzw : ModularGroup.T ^ k • z = w := (haction z).symm.trans hm
  have hxk : z.re + k ∈ Ico (0 : ℝ) (gamma0CuspWidth N a : ℝ) := by
    rw [← ModularGroup.re_T_zpow_smul, hzw]
    exact hw.2
  have hx₀ : z.re + ((0 : ℤ) : ℝ) ∈ Ico (0 : ℝ) (gamma0CuspWidth N a : ℝ) := by
    simp only [Int.cast_zero, add_zero]
    exact hz.2
  have hk₀ := cuspWidth_translation_unique (gamma0CuspWidth_pos hN a) hk (dvd_zero _) hxk hx₀
  simpa only [hk₀, zpow_zero, one_smul] using hzw

 

 
theorem gamma0_fundamentalDomain_core_or_cuspWidthStrip (N : ℕ) [NeZero N]
    (Y : ℝ) {z : ℍ} (hz : z ∈ gamma0FundamentalDomain N) :
    z ∈ gamma0TruncatedCore N Y ∨ ∃ c : Gamma0CuspOrbits N, ∃ g : CongruenceSubgroup.Gamma0 N,
      g.val • z ∈ gamma0CuspRepresentative N c • cuspWidthStrip N (gamma0CuspRepresentative N c) Y := by
  rcases gamma0FundamentalDomain_subset_core_union_cusps N Y hz with h | h
  · exact Or.inl h
  obtain ⟨i, p, hp, hzp⟩ := mem_iUnion.mp h
  obtain ⟨a, ha⟩ := modularPerm_surjective (rightCosetRep (Gamma0Perm N) i)
  have hza : a • p = z := by
    rw [← modularPerm_smul, ha]
    exact hzp
  let c := gamma0CuspAt N a
  let b := gamma0CuspRepresentative N c
  have hc : gamma0CuspAt N a = gamma0CuspAt N b :=
    (gamma0CuspAt_representative N c).symm
  obtain ⟨g, hg⟩ := gamma0_cuspHoroballAt_eq_of_same_cusp N hc Y
  have hzB : g.val • z ∈ cuspHoroballAt b Y := by
    rw [← hg]
    exact ⟨z, ⟨p, hp.2, hza⟩, rfl⟩
  obtain ⟨q, hq, hqz⟩ := hzB
  change b • q = g.val • z at hqz
  obtain ⟨k, ⟨hk, hks⟩, _⟩ := cuspWidthStrip_exists_unique_translation (NeZero.pos N) b hq
  let t := ModularGroup.T ^ k
  let δ : CongruenceSubgroup.Gamma0 N :=
    ⟨b * t * b⁻¹, (gamma0_conjugate_translation_mem_iff (NeZero.pos N) b k).mpr hk⟩
  refine Or.inr ⟨c, δ * g, t • q, hks, ?_⟩
  change b • (t • q) = (δ * g).val • z
  rw [Subgroup.coe_mul, mul_smul, ← hqz]
  dsimp only [δ]
  rw [mul_smul, inv_smul_smul, mul_smul]

private theorem sq_le_sq_add_integer_of_abs_le {x : ℝ} (hx : |x| ≤ 1 / 2) (k : ℤ) :
    x ^ 2 ≤ (x + k) ^ 2 := by
  by_cases hk : k = 0
  · simp [hk]
  have hk₀ : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have ht := abs_add_le (x + (k : ℝ)) (-x)
  rw [show x + (k : ℝ) + -x = (k : ℝ) by ring, abs_neg] at ht
  have habs : |x| ≤ |x + (k : ℝ)| := by linarith
  have h := pow_le_pow_left₀ (abs_nonneg x) habs 2
  simpa only [sq_abs] using h

 
 
theorem modular_im_smul_le_of_mem_fd {z : ℍ} (hz : z ∈ ModularGroup.fd) (g : SL(2, ℤ)) :
    (g • z).im ≤ z.im := by
  by_cases hc : g 1 0 = 0
  · exact (modular_im_eq_of_bottom_zero hc z).le
  rw [ModularGroup.im_smul_eq_div_normSq, modular_denominator]
  refine div_le_self z.im_pos.le ?_
  have hnorm : Complex.normSq ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) =
      ((g 1 0 : ℝ) * z.re + (g 1 1 : ℝ)) ^ 2 + (g 1 0 : ℝ) ^ 2 * z.im ^ 2 := by
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  have hzNorm : (1 : ℝ) ≤ z.re ^ 2 + z.im ^ 2 := by
    change (1 : ℝ) ≤ (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2
    simpa only [Complex.normSq_apply, pow_two] using hz.1
  rw [hnorm]
  by_cases hsmall : |g 1 0| ≤ 1
  · by_cases hpos : g 1 0 = 1
    · rw [hpos]
      push_cast
      have hsq := sq_le_sq_add_integer_of_abs_le hz.2 (g 1 1)
      nlinarith only [hzNorm, hsq]
    · have hneg : g 1 0 = -1 := by
        rcases Int.abs_le_one_iff.mp hsmall with h | h | h <;> omega
      rw [hneg]
      push_cast
      have hsq := sq_le_sq_add_integer_of_abs_le hz.2 (-(g 1 1))
      push_cast at hsq
      nlinarith only [hzNorm, hsq]
  · have hInt : (2 : ℤ) ≤ |g 1 0| := by omega
    have hReal : (2 : ℝ) ≤ |(g 1 0 : ℝ)| := by exact_mod_cast hInt
    have hcSq : (4 : ℝ) ≤ (g 1 0 : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hReal 2
      norm_num [sq_abs] at h
      exact h
    nlinarith only [ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz,
      mul_nonneg (sub_nonneg.mpr hcSq) (sq_nonneg z.im),
      sq_nonneg ((g 1 0 : ℝ) * z.re + (g 1 1 : ℝ))]

 
 
theorem gamma0_truncatedCore_disjoint_cuspHoroballAt (N : ℕ) (g : SL(2, ℤ)) (Y : ℝ) :
    Disjoint (gamma0TruncatedCore N Y) (cuspHoroballAt g Y) := by
  refine Set.disjoint_left.mpr fun z hz hz' => ?_
  obtain ⟨i, p, hp, hzp⟩ := mem_iUnion.mp hz
  obtain ⟨a, ha⟩ := modularPerm_surjective (rightCosetRep (Gamma0Perm N) i)
  have hza : a • p = z := by
    rw [← modularPerm_smul, ha]
    exact hzp
  obtain ⟨q, hq, hqz⟩ := hz'
  change g • q = z at hqz
  have hAct : (g⁻¹ * a) • p = q := by rw [mul_smul, hza, ← hqz, inv_smul_smul]
  have hle : q.im ≤ Y := by
    rw [← hAct]
    exact (modular_im_smul_le_of_mem_fd hp.1 _).trans hp.2
  exact (not_lt_of_ge hle) hq

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R14Borel

-/
section
open Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate MatrixGroups Topology
namespace Goldbach.Dyadic2k.HighModulus
open R10Petersson
noncomputable section
namespace R14
namespace Cusps
open R13Mass Matrix
variable {N : ℕ} 

abbrev Pair (N : ℕ) := ZMod N × ZMod N

def act (g : SL(2, ℤ)) (p : Pair N) : Pair N :=
  (p.1*g 0 0 + p.2*g 1 0,p.1*g 0 1 + p.2*g 1 1)

def bottom (N : ℕ) (g : SL(2, ℤ)) : Pair N := (g 1 0,g 1 1)

theorem entryMul (g h : SL(2, ℤ)) (i j : Fin 2) :
    (g*h : SL(2,ℤ)) i j = g i 0 * h 0 j + g i 1 * h 1 j :=
  by
    change (g.val * h.val) i j = _
    rw [Matrix.mul_apply,Fin.sum_univ_two]

theorem bottom_mul (N : ℕ) (g h : SL(2, ℤ)) :
    bottom N (g*h) = act h (bottom N g) := by
  simp [bottom,act,entryMul]

theorem act_prod (g h : SL(2, ℤ)) (p : Pair N) :
    act h (act g p) = act (g*h) p := by
  apply Prod.ext <;> simp only [act,entryMul,Int.cast_add,Int.cast_mul] <;> ring

@[simp] theorem act_id (p : Pair N) : act 1 p = p := by
  ext <;> simp [act]

theorem lift_borel (u : (ZMod N)ˣ) (x : ZMod N) :
    ∃ g : CongruenceSubgroup.Gamma0 N, ∀ p : Pair N, act g.val p =
      (p.1*u,p.1*x+p.2*↑u⁻¹) := by
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective (u : ZMod N)
  obtain ⟨d,hd⟩ := ZMod.intCast_surjective (↑u⁻¹ : ZMod N)
  have hz : (N:ℤ) ∣ a*d-1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [ha,hd]
  obtain ⟨b,hb⟩ := hz
  let g : SL(2, ℤ) := ⟨!![a,b;(N:ℤ),d],by simp [det_fin_two];linear_combination hb⟩
  obtain ⟨k,hk⟩ := ZMod.intCast_surjective ((↑u⁻¹ : ZMod N)*(x-(b:ZMod N)))
  have hk' : (a:ZMod N)*k + b = x := by rw [ha,hk,← mul_assoc,Units.mul_inv,one_mul,sub_add_cancel]
  have hg : g * ModularGroup.T^k ∈ CongruenceSubgroup.Gamma0 N := by
    rw [CongruenceSubgroup.Gamma0_mem]
    rw [entryMul]
    simp [g,ModularGroup.coe_T_zpow]
  refine ⟨⟨_,hg⟩, fun p => ?_⟩
  rw [ha] at hk'
  change act (g * ModularGroup.T^k) p = _
  rw [← act_prod]
  simp [act,g,ModularGroup.coe_T_zpow,ha,hd]
  linear_combination p.1 * hk'

theorem get_borel (g : CongruenceSubgroup.Gamma0 N) :
    ∃ (u : (ZMod N)ˣ) (x : ZMod N), ∀ p : Pair N, act g.val p =
      (p.1*u,p.1*x+p.2*↑u⁻¹) := by
  have hN := (CongruenceSubgroup.Gamma0_mem.mp g.property)
  have hdet : (g.val 0 0:ZMod N) * g.val 1 1 = 1 := by
    have hh : (g.val.val.det : ZMod N) = 1 := by rw [g.val.property,Int.cast_one]
    rw [Matrix.det_fin_two] at hh
    simpa only [Int.cast_sub,Int.cast_mul,hN,mul_zero,sub_zero] using hh
  let u : (ZMod N)ˣ := ⟨_,_,hdet,(mul_comm _ _).trans hdet⟩
  exact ⟨u,g.val 0 1,fun p => by simp [act,u,hN]⟩

def Related (p q : Pair N) := ∃ g : CongruenceSubgroup.Gamma0 N, act g.val p = q

theorem related_iff (p q : Pair N) :
    Related p q ↔ ∃ (u : (ZMod N)ˣ) (x : ZMod N), (p.1*u,p.1*x+p.2*↑u⁻¹) = q := by
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨u,x,h⟩ := get_borel g
    exact ⟨u,x,(h p).symm⟩
  rintro ⟨u,x,rfl⟩
  obtain ⟨g,h⟩ := lift_borel u x
  exact ⟨g,h p⟩
end Cusps
end R14
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R14Orbits

-/
section
open Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate MatrixGroups Topology
namespace Goldbach.Dyadic2k.HighModulus
open R10Petersson
noncomputable section
namespace R14
namespace Cusps
open R13Mass Matrix
variable {N : ℕ} 

theorem Related.trans {p q r : Pair N} (h : Related p q) (h' : Related q r) : Related p r := by
  obtain ⟨g,rfl⟩ := h
  obtain ⟨k,rfl⟩ := h'
  exact ⟨g*k,(act_prod _ _ _).symm⟩

theorem Related.symm {p q : Pair N} (h : Related p q) : Related q p := by
  obtain ⟨g,rfl⟩ := h
  exact ⟨g⁻¹,by change act g.val⁻¹ _ = _;rw [act_prod,mul_inv_cancel,act_id]⟩

theorem Related.refl (p : Pair N) : Related p p := ⟨1,act_id _⟩

theorem Related.neg (p : Pair N) : Related p (-p) := by
  rw [related_iff]
  exact ⟨-1,0,by simp; rfl⟩

theorem triangular {w : SL(2, ℤ)} (h : bottom N w = (0,1)) :
    ∃ k : ℤ, ∀ p : Pair N, act (ModularGroup.T^k) p = act w p := by
  have h0 : (w 1 0:ZMod N) = 0 := congrArg Prod.fst h
  have h1 : (w 1 1:ZMod N) = 1 := congrArg Prod.snd h
  have h2 : (w 0 0:ZMod N) = 1 := by
    have hd : (w.val.det : ZMod N) = 1 := by rw [w.property,Int.cast_one]
    rw [Matrix.det_fin_two] at hd
    simpa only [Int.cast_sub,Int.cast_mul,h0,h1,mul_zero,mul_one,sub_zero] using hd
  exact ⟨w 0 1,fun p => by simp [act,ModularGroup.coe_T_zpow,h0,h1,h2]⟩

variable [NeZero N]

theorem cusp_of_related {a b : SL(2, ℤ)}
    (h : Related (bottom N b⁻¹) (bottom N a⁻¹)) :
    gamma0CuspAt N a = gamma0CuspAt N b := by
  obtain ⟨g,hg⟩ := h
  have hw : bottom N (b⁻¹*g.val*a) = (0,1) := by
    rw [bottom_mul,bottom_mul,hg,← bottom_mul,inv_mul_cancel]
    simp [bottom]
  obtain ⟨k,hk⟩ := triangular hw
  let T := ModularGroup.T ^ k
  have hz : bottom N (b*T*a⁻¹) = bottom N g.val := by
    unfold T
    rw [bottom_mul,bottom_mul,hk,← bottom_mul,← bottom_mul]
    congr 1
    group
  have hh : b*T*a⁻¹ ∈ CongruenceSubgroup.Gamma0 N :=
    CongruenceSubgroup.Gamma0_mem.mpr
      ((congrArg Prod.fst hz).trans (CongruenceSubgroup.Gamma0_mem.mp g.property))
  refine (gamma0CuspAt_eq_iff N a b).mpr ⟨⟨_,hh⟩,?_⟩
  change (b⁻¹*(b*T*a⁻¹)*a : SL(2,ℤ)) 1 0 = 0
  rw [show b⁻¹*(b*T*a⁻¹)*a = T by group]
  simp [T,ModularGroup.coe_T_zpow]

theorem related_of_cusp {a b : SL(2, ℤ)} (h : gamma0CuspAt N a = gamma0CuspAt N b) :
    Related (bottom N b⁻¹) (bottom N a⁻¹) := by
  obtain ⟨g,hg⟩ := (gamma0CuspAt_eq_iff N a b).mp h
  let w := b⁻¹*g.val*a
  have hc : w 1 0 = 0 := hg
  have hd : w 0 0 * w 1 1 = 1 := by
    have hh := w.property
    rw [Matrix.det_fin_two,hc,mul_zero,sub_zero] at hh
    exact hh
  have hu : IsUnit (w 1 1) := ⟨⟨w 1 1,w 0 0,(mul_comm _ _).trans hd,hd⟩,rfl⟩
  have hr : Related (bottom N b⁻¹) (bottom N (w*a⁻¹)) := by
    refine ⟨g,?_⟩
    rw [← bottom_mul,show w*a⁻¹=b⁻¹*g.val by unfold w;group]
  apply hr.trans
  rcases Int.isUnit_iff.mp hu with he|he
  · rw [bottom_mul]
    have hx : act a⁻¹ (bottom N w) = bottom N a⁻¹ := by simp [bottom,act,hc,he]
    rw [hx]
    exact Related.refl _
  · rw [bottom_mul]
    have hx : act a⁻¹ (bottom N w) = -bottom N a⁻¹ := by simp [bottom,act,hc,he]
    rw [hx]
    exact (Related.neg _).symm
end Cusps
end R14
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R14ScaleCusp

-/
section
open Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate MatrixGroups Topology
namespace Goldbach.Dyadic2k.HighModulus
open R10Petersson
noncomputable section
namespace R14
namespace Cusps
open R13Mass Matrix
variable {N : ℕ} 

def scale (u : (ZMod N)ˣ) (p : Pair N) : Pair N := (p.1,p.2*u)

@[simp] theorem scale_one (p : Pair N) : scale 1 p = p := by simp [scale]

theorem scale_mul (u v : (ZMod N)ˣ) (p : Pair N) : scale (u*v) p = scale u (scale v p) := by
  simp only [scale,Units.val_mul]; congr 1; ring

theorem Related.scale_of {p q : Pair N} (h : Related p q) (v : (ZMod N)ˣ) :
    Related (scale v p) (scale v q) := by
  obtain ⟨u,x,rfl⟩ := (related_iff p q).mp h
  rw [related_iff]
  refine ⟨u,x*v,?_⟩
  simp only [scale]; congr 1;ring

variable [NeZero N]

theorem unit_lift (u : (ZMod N)ˣ) (x : ℤ) (hx : x ≠ 0) :
    ∃ k : ℤ, (k:ZMod N) = u ∧ IsCoprime x k := by
  have hn : NeZero (N*x.natAbs) := ⟨Nat.mul_ne_zero (NeZero.ne _) (Int.natAbs_ne_zero.mpr hx)⟩
  obtain ⟨v,hv⟩ := ZMod.unitsMap_surjective (dvd_mul_right N x.natAbs) u
  refine ⟨v.val.val,?_,?_⟩
  · rw [← hv,ZMod.unitsMap_val,Int.cast_natCast]
    exact (ZMod.cast_eq_val _).symm
  · rw [Int.isCoprime_iff_gcd_eq_one]
    change x.natAbs.Coprime ((v.val.val : ℤ).natAbs)
    rw [Int.natAbs_natCast]
    exact ((ZMod.val_coe_unit_coprime v).of_dvd_right (dvd_mul_left _ _)).symm

theorem lift_scaled (u : (ZMod N)ˣ) (x y : ℤ) (h : IsCoprime x y) :
    ∃ g : SL(2,ℤ), bottom N g = scale u (x,y) := by
  obtain ⟨a,ha,hn,hm⟩ : ∃ a : ℤ, (a:ZMod N) = x ∧ a ≠ 0 ∧ IsCoprime a y := by
    by_cases hx : x=0
    · subst x
      exact ⟨N,by simp,by exact_mod_cast NeZero.ne N,by obtain ⟨i,j,hij⟩ := h;exact ⟨0,j,by simpa using hij⟩⟩
    exact ⟨x,rfl,hx,h⟩
  obtain ⟨k,hk,hc⟩ := unit_lift u a hn
  have H : ![a,y*k] ∈ {cd : Fin 2 → ℤ | IsCoprime (cd 0) (cd 1)} := hm.mul_right hc
  obtain ⟨g,_,he⟩ := ModularGroup.bottom_row_surj H
  have hg0 : g 1 0 = a := congrFun he 0
  have hg1 : g 1 1 = y*k := congrFun he 1
  exact ⟨g,by simp [bottom,scale,hg0,hg1,ha,hk]⟩

abbrev Label (N : ℕ) := Gamma0CuspOrbits N

def rep (c : Label N) := gamma0CuspRepresentative N c
def row (c : Label N) := bottom N (rep c)⁻¹

theorem represented (a : SL(2,ℤ)) :
    Related (row (gamma0CuspAt N a)) (bottom N a⁻¹) :=
  related_of_cusp (gamma0CuspAt_representative N _).symm

theorem separated {c d : Label N} (h : Related (row c) (row d)) : c = d := by
  have he := cusp_of_related (a:=rep d) (b:=rep c) h
  simpa only [rep,gamma0CuspAt_representative] using he.symm

theorem scale_exists (u : (ZMod N)ˣ) (c : Label N) : ∃ d, Related (row d) (scale u (row c)) := by
  obtain ⟨g,hg⟩ := lift_scaled u _ _ (ModularGroup.bottom_row_coprime (rep c)⁻¹)
  refine ⟨gamma0CuspAt N g⁻¹,?_⟩
  have hh := represented (N:=N) g⁻¹
  rw [inv_inv,hg] at hh
  exact hh
end Cusps
end R14
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R14CuspAction

-/
section
open Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate MatrixGroups Topology
namespace Goldbach.Dyadic2k.HighModulus
open R10Petersson
noncomputable section
namespace R14
namespace Cusps
open R13Mass Matrix
variable {N : ℕ} 

variable [NeZero N]
open scoped Classical

def move (u : (ZMod N)ˣ) (c : Label N) : Label N := (scale_exists u c).choose

theorem move_rep (u : (ZMod N)ˣ) (c : Label N) :
    Related (row (move u c)) (scale u (row c)) := (scale_exists u c).choose_spec

@[simp] theorem move_one (c : Label N) : move 1 c = c :=
  separated (by simpa using move_rep 1 c)

theorem move_mul (u v : (ZMod N)ˣ) (c : Label N) : move (u*v) c = move u (move v c) := by
  apply separated
  have h := move_rep (u*v) c
  rw [scale_mul] at h
  exact h.trans ((move_rep u _).trans ((move_rep v c).scale_of u)).symm

def perm (u : (ZMod N)ˣ) : Label N ≃ Label N where
  toFun := move u
  invFun := move u⁻¹
  left_inv i := by rw [← move_mul,inv_mul_cancel,move_one]
  right_inv i := by rw [← move_mul,mul_inv_cancel,move_one]

def image (p : Pair N) := ∃ c : Label N, Related (row c) p

def extend (f : Label N → ℂ) (p : Pair N) : ℂ :=
  if h : image p then f h.choose else 0

theorem eval {c : Label N} {p : Pair N} (f : Label N → ℂ) (h : Related (row c) p) :
    extend f p = f c := by
  have hh : image p := ⟨c,h⟩
  rw [extend,dif_pos hh,separated (hh.choose_spec.trans h.symm)]

theorem extend_eq {p q : Pair N} (f : Label N → ℂ) (h : Related p q) :
    extend f p = extend f q := by
  by_cases hp : image p
  · obtain ⟨c,hc⟩ := hp
    rw [eval f hc,eval f (hc.trans h)]
  have hq : ¬ image q := fun ⟨c,hc⟩ => hp ⟨c,hc.trans h.symm⟩
  rw [extend,extend,dif_neg hp,dif_neg hq]

def weight (f : Label N → ℂ) : Weight N := fun x y => extend f (x,y)

theorem weight_cusp (f : Label N → ℂ) (g : SL(2,ℤ)) :
    translate (weight f) g 0 1 = f (gamma0CuspAt N g) := by
  simp only [translate,zero_mul,zero_add,one_mul]
  exact eval f (represented g)

theorem weight_even (f : Label N → ℂ) : Even (weight f) :=
  fun x y => extend_eq f (Related.neg (x,y)).symm

theorem weight_inv (f : Label N → ℂ) : Invariant (weight f) := by
  intro g hg
  funext x y
  exact extend_eq f (p:=(x,y)) (q:=act g⁻¹ (x,y))
    (show Related (x,y) (act g⁻¹ (x,y)) from ⟨⟨g⁻¹,(CongruenceSubgroup.Gamma0 N).inv_mem hg⟩,rfl⟩) |>.symm

theorem extend_scale (f : Label N → ℂ) (p : Pair N) (u : (ZMod N)ˣ) :
    extend f (scale u p) = extend (f ∘ move u) p := by
  by_cases hp : image p
  · obtain ⟨c,hc⟩ := hp
    rw [eval _ hc,eval _ ((move_rep u c).trans (hc.scale_of u))];rfl
  have hq : ¬ image (scale u p) := by
    rintro ⟨c,hc⟩
    apply hp
    refine ⟨_,(move_rep u⁻¹ c).trans ?_⟩
    simpa only [← scale_mul,inv_mul_cancel,scale_one] using hc.scale_of u⁻¹
  rw [extend,dif_neg hq,extend,dif_neg hp]
end Cusps
end R14
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R14RegMode

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14
open Set Complex Filter MeasureTheory R10Petersson R13Mass
open BilateralLocal.Petersson (upperFromCoordinates)
open scoped Topology UpperHalfPlane
noncomputable section

theorem maassBesselKDerivative_exp_bound (j : ℕ) {a : ℝ} (ha : 0 < a) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ r x : ℝ, a ≤ x → ‖maassBesselKDerivative r j x‖ ≤ C * Real.exp (-x) := by
  let G (u : ℝ) := Real.cosh u ^ j * Real.exp (-a * Real.cosh u)
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have hG : Integrable G μ := by
    change IntegrableOn G (Ioi 0)
    exact (integrable_cosh_pow_exp_neg_mul_cosh j ha).integrableOn
  refine ⟨Real.exp a * (∫ u, G u ∂μ), mul_nonneg (Real.exp_nonneg _) (integral_nonneg fun _ => by
    dsimp only [G]; positivity), ?_⟩
  intro r x hx
  let H (u : ℝ) := (-Real.cosh u) ^ j * Real.exp (-x * Real.cosh u) * Real.cos (r * u)
  have hHG (u : ℝ) : ‖H u‖ ≤ Real.exp (a - x) * G u := by
    rw [show Real.exp (a - x) * G u = Real.cosh u ^ j * Real.exp (a - x - a * Real.cosh u) by
      simp only [G, sub_eq_add_neg, Real.exp_add]; ring]
    simp only [H, norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg (Real.cosh_pos u).le,
      Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs (Real.cos _)]
    refine (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans ?_
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
    nlinarith only [mul_nonneg (sub_nonneg.mpr (Real.one_le_cosh u)) (sub_nonneg.mpr hx)]
  have hH := (hG.const_mul (Real.exp (a - x))).mono'
    (show Continuous H by dsimp only [H]; fun_prop).aestronglyMeasurable (Eventually.of_forall hHG)
  calc
    _ = ‖∫ u, H u ∂μ‖ := rfl
    _ ≤ ∫ u, ‖H u‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ u, Real.exp (a - x) * G u ∂μ := integral_mono hH.norm (hG.const_mul _) hHG
    _ = _ := by simp only [integral_const_mul, sub_eq_add_neg, Real.exp_add]; ring

private abbrev coordinateSnd := ContinuousLinearMap.snd ℝ ℝ ℝ

private abbrev coordinateFst := ContinuousLinearMap.fst ℝ ℝ ℝ

  
def eisensteinCoordinateDifferential (u v : ℂ) : (ℝ × ℝ) →L[ℝ] ℂ :=
  coordinateFst.smulRight u + coordinateSnd.smulRight v

@[simp] theorem eisensteinCoordinateDifferential_apply (u v : ℂ) (p : ℝ × ℝ) :
    eisensteinCoordinateDifferential u v p = p.1 • u + p.2 • v := rfl

theorem norm_eisensteinCoordinateDifferential_le (u v : ℂ) :
    ‖eisensteinCoordinateDifferential u v‖ ≤ ‖u‖ + ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun p => ?_)
  rw [eisensteinCoordinateDifferential_apply]
  calc
    _ ≤ ‖p.1 • u‖ + ‖p.2 • v‖ := norm_add_le _ _
    _ ≤ (‖u‖ + ‖v‖) * ‖p‖ := by
      rw [norm_smul, norm_smul, add_mul, mul_comm ‖u‖, mul_comm ‖v‖]
      exact add_le_add (mul_le_mul_of_nonneg_right (norm_fst_le p) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (norm_snd_le p) (norm_nonneg _))

theorem continuous_eisensteinCoordinateDifferential :
    Continuous (fun p : ℂ × ℂ => eisensteinCoordinateDifferential p.1 p.2) :=
  (((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ) coordinateFst).continuous.comp
    continuous_fst).add (((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ) coordinateSnd).continuous.comp
    continuous_snd)

theorem cuspPhase_hasDerivAt (m : ℤ) (x : ℝ) :
    HasDerivAt (BilateralLocal.Petersson.cuspPhase m) ((2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * BilateralLocal.Petersson.cuspPhase m x) x := by
  let K : ℂ := 2 * (Real.pi : ℂ) * Complex.I * m
  have hcast : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt (x := x)
  have h := (hcast.const_mul K).cexp
  change HasDerivAt (fun t : ℝ => Complex.exp (K * (t : ℂ))) (K * Complex.exp (K * (x : ℂ))) x
  rw [mul_comm K]
  simpa only [mul_one] using h

private theorem mode_separable_hasFDerivAt {f g : ℝ → ℂ} {u v : ℂ} {p : ℝ × ℝ}
    (hf : HasDerivAt f u p.1) (hg : HasDerivAt g v p.2) :
    HasFDerivAt (fun q : ℝ × ℝ => f q.1 * g q.2)
      (eisensteinCoordinateDifferential (u * g p.2) (f p.1 * v)) p := by
  have h₁ := hf.hasFDerivAt.comp p coordinateFst.hasFDerivAt
  have h₂ := hg.hasFDerivAt.comp p coordinateSnd.hasFDerivAt
  have he : eisensteinCoordinateDifferential (u * g p.2) (f p.1 * v) =
      f p.1 • (ContinuousLinearMap.toSpanSingleton ℝ v ∘SL coordinateSnd) +
        g p.2 • (ContinuousLinearMap.toSpanSingleton ℝ u ∘SL coordinateFst) := by
    apply ContinuousLinearMap.ext
    intro q
    change ((q.1 : ℂ) * (u * g p.2) + (q.2 : ℂ) * (f p.1 * v)) =
      f p.1 * ((q.2 : ℂ) * v) + g p.2 * ((q.1 : ℂ) * u)
    ring
  rw [he]
  exact h₁.mul h₂

 
 
def eisensteinUnitaryWhittakerMode (r : ℝ) (m : ℤ) (p : ℝ × ℝ) : ℂ :=
  BilateralLocal.Petersson.cuspPhase m p.1 * (maassWhittaker r (2 * Real.pi * (m.natAbs : ℝ)) p.2 : ℂ)

def eisensteinWhittakerModeX (r : ℝ) (m : ℤ) (p : ℝ × ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * eisensteinUnitaryWhittakerMode r m p

def eisensteinWhittakerModeY (r : ℝ) (m : ℤ) (p : ℝ × ℝ) : ℂ :=
  BilateralLocal.Petersson.cuspPhase m p.1 * (maassWhittakerDeriv r (2 * Real.pi * (m.natAbs : ℝ)) p.2 : ℂ)

def eisensteinWhittakerModeYY (r : ℝ) (m : ℤ) (p : ℝ × ℝ) : ℂ :=
  ((((2 * Real.pi * (m.natAbs : ℝ)) ^ 2 - (1 / 4 + r ^ 2) / p.2 ^ 2 : ℝ) : ℂ)) *
    eisensteinUnitaryWhittakerMode r m p

private theorem mode_frequency_pos {m : ℤ} (hm : m ≠ 0) :
    0 < 2 * Real.pi * (m.natAbs : ℝ) := by
  have hn : 0 < (m.natAbs : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by simpa using hm)
  positivity

theorem eisensteinUnitaryWhittakerMode_hasFDerivAt (r : ℝ) {m : ℤ} (hm : m ≠ 0)
    {p : ℝ × ℝ} (hp : 0 < p.2) :
    HasFDerivAt (eisensteinUnitaryWhittakerMode r m)
      (eisensteinCoordinateDifferential (eisensteinWhittakerModeX r m p) (eisensteinWhittakerModeY r m p)) p := by
  let c := 2 * Real.pi * (m.natAbs : ℝ)
  have hW : HasDerivAt (fun y => (maassWhittaker r c y : ℂ)) (maassWhittakerDeriv r c p.2 : ℂ) p.2 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.2 (maassWhittaker_hasDerivAt r (mode_frequency_pos hm) hp)
  unfold eisensteinWhittakerModeX eisensteinWhittakerModeY eisensteinUnitaryWhittakerMode
  rw [← mul_assoc]
  exact mode_separable_hasFDerivAt (cuspPhase_hasDerivAt m p.1) hW

theorem eisensteinWhittakerModeX_hasFDerivAt (r : ℝ) {m : ℤ} (hm : m ≠ 0)
    {p : ℝ × ℝ} (hp : 0 < p.2) :
    HasFDerivAt (eisensteinWhittakerModeX r m)
      (eisensteinCoordinateDifferential
        ((2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * eisensteinWhittakerModeX r m p)
        ((2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * eisensteinWhittakerModeY r m p)) p := by
  let K : ℂ := 2 * (Real.pi : ℂ) * Complex.I * m
  have he : eisensteinCoordinateDifferential (K * eisensteinWhittakerModeX r m p)
      (K * eisensteinWhittakerModeY r m p) =
      K • eisensteinCoordinateDifferential (eisensteinWhittakerModeX r m p) (eisensteinWhittakerModeY r m p) := by
    apply ContinuousLinearMap.ext
    intro q
    simp only [eisensteinCoordinateDifferential_apply, Complex.real_smul, smul_apply, smul_eq_mul]
    ring
  change HasFDerivAt (fun q => K * eisensteinUnitaryWhittakerMode r m q)
    (eisensteinCoordinateDifferential (K * eisensteinWhittakerModeX r m p)
      (K * eisensteinWhittakerModeY r m p)) p
  rw [he]
  exact (eisensteinUnitaryWhittakerMode_hasFDerivAt r hm hp).const_mul K

theorem eisensteinWhittakerModeY_hasFDerivAt (r : ℝ) {m : ℤ} (hm : m ≠ 0)
    {p : ℝ × ℝ} (hp : 0 < p.2) :
    HasFDerivAt (eisensteinWhittakerModeY r m)
      (eisensteinCoordinateDifferential
        ((2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * eisensteinWhittakerModeY r m p)
        (eisensteinWhittakerModeYY r m p)) p := by
  let c := 2 * Real.pi * (m.natAbs : ℝ)
  let A := c ^ 2 - (1 / 4 + r ^ 2) / p.2 ^ 2
  have hW : HasDerivAt (fun y => (maassWhittakerDeriv r c y : ℂ))
      (↑(A * maassWhittaker r c p.2) : ℂ) p.2 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.2
      (maassWhittakerDeriv_hasDerivAt r (mode_frequency_pos hm) hp)
  rw [Complex.ofReal_mul] at hW
  have hmY : eisensteinWhittakerModeYY r m p =
      BilateralLocal.Petersson.cuspPhase m p.1 * ((A : ℂ) * (maassWhittaker r c p.2 : ℂ)) := by
    unfold eisensteinWhittakerModeYY eisensteinUnitaryWhittakerMode
    change (A : ℂ) * (BilateralLocal.Petersson.cuspPhase m p.1 * (maassWhittaker r c p.2 : ℂ)) = _
    ring
  rw [hmY]
  unfold eisensteinWhittakerModeY
  rw [← mul_assoc]
  exact mode_separable_hasFDerivAt (cuspPhase_hasDerivAt m p.1) hW

private theorem eisensteinWhittaker_frequency_sq (m : ℤ) :
    (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) ^ 2 =
      -((2 * Real.pi * (m.natAbs : ℝ)) ^ 2 : ℝ) := by
  have habs : (m.natAbs : ℂ) ^ 2 = (m : ℂ) ^ 2 := by
    have h : (m.natAbs : ℤ) = m ∨ (m.natAbs : ℤ) = -m := by omega
    have hcast : (m.natAbs : ℂ) = (m : ℂ) ∨ (m.natAbs : ℂ) = -(m : ℂ) := by
      rcases h with hm | hm
      · left
        simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℂ)) hm
      · right
        simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun z : ℤ => (z : ℂ)) hm
    rcases hcast with hm | hm
    · rw [hm]
    · rw [hm, neg_sq]
  push_cast
  simp only [mul_pow, Complex.I_sq, habs]
  ring

theorem eisensteinWhittaker_partial_eigen (r : ℝ) (m : ℤ) {p : ℝ × ℝ} (hp : 0 < p.2) :
    -(p.2 : ℂ) ^ 2 *
      ((2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * eisensteinWhittakerModeX r m p +
        eisensteinWhittakerModeYY r m p) =
      ((1 / 4 + r ^ 2 : ℝ) : ℂ) * eisensteinUnitaryWhittakerMode r m p := by
  simp [eisensteinWhittakerModeX, eisensteinWhittakerModeYY, ← mul_assoc, ← pow_two,
    eisensteinWhittaker_frequency_sq]
  have hp₀ : (p.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  field_simp [hp₀]
  ring

 
 
theorem eisensteinUnitaryWhittakerMode_eigen (r : ℝ) {m : ℤ} (hm : m ≠ 0)
    {p : ℝ × ℝ} (hp : 0 < p.2) :
    let F := eisensteinUnitaryWhittakerMode r m;
    -(p.2 : ℂ) ^ 2 *
      (fderiv ℝ (fun q => fderiv ℝ F q (1, 0)) p (1, 0) +
        fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) p (0, 1)) =
      ((1 / 4 + r ^ 2 : ℝ) : ℂ) * F p := by
  dsimp only
  have hN : {q : ℝ × ℝ | 0 < q.2} ∈ 𝓝 p :=
    (isOpen_lt continuous_const continuous_snd).mem_nhds hp
  have hX : (fun q => fderiv ℝ (eisensteinUnitaryWhittakerMode r m) q (1, 0)) =ᶠ[𝓝 p]
      eisensteinWhittakerModeX r m := by
    filter_upwards [hN] with q hq
    rw [(eisensteinUnitaryWhittakerMode_hasFDerivAt r hm hq).fderiv]
    simp
  have hY : (fun q => fderiv ℝ (eisensteinUnitaryWhittakerMode r m) q (0, 1)) =ᶠ[𝓝 p]
      eisensteinWhittakerModeY r m := by
    filter_upwards [hN] with q hq
    rw [(eisensteinUnitaryWhittakerMode_hasFDerivAt r hm hq).fderiv]
    simp
  rw [hX.fderiv_eq, hY.fderiv_eq, (eisensteinWhittakerModeX_hasFDerivAt r hm hp).fderiv,
    (eisensteinWhittakerModeY_hasFDerivAt r hm hp).fderiv]
  simpa only [eisensteinCoordinateDifferential_apply, one_smul, zero_smul, add_zero, zero_add] using
    eisensteinWhittaker_partial_eigen r m hp

private theorem eisenstein_sqrt_le_exp_half (y : ℝ) : Real.sqrt y ≤ Real.exp (y / 2) := by
  calc
    _ ≤ Real.sqrt (Real.exp y) := Real.sqrt_le_sqrt (by linarith [Real.add_one_le_exp y])
    _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring

 
 
theorem maassWhittaker_heightStrip_bound (r : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c y : ℝ, 1 ≤ c → a ≤ y →
      ‖maassWhittaker r c y‖ ≤ B * Real.exp (-(c * a / 2)) ∧
        ‖maassWhittakerDeriv r c y‖ ≤ B * (1 + c) * Real.exp (-(c * a / 2)) := by
  obtain ⟨B₀, hB₀, h₀⟩ := maassBesselKDerivative_exp_bound 0 ha
  obtain ⟨B₁, hB₁, h₁⟩ := maassBesselKDerivative_exp_bound 1 ha
  let H := (2 * Real.sqrt a)⁻¹
  let B := B₀ + H * B₀ + B₁
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  refine ⟨B, by dsimp only [B]; positivity, fun c y hc hy => ?_⟩
  have hy₀ := ha.trans_le hy
  have hcy : a ≤ c * y := hy.trans (le_mul_of_one_le_left hy₀.le hc)
  let E := Real.exp (-(c * a / 2))
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hsmall : Real.exp (-(c * y)) ≤ E := by
    dsimp only [E]
    apply Real.exp_le_exp.mpr
    nlinarith only [hcy, mul_le_mul_of_nonneg_left hy (show 0 ≤ c by linarith), mul_nonneg ha.le (show 0 ≤ c by linarith)]
  have hs : Real.sqrt y * Real.exp (-(c * y)) ≤ E := by
    refine (mul_le_mul_of_nonneg_right (eisenstein_sqrt_le_exp_half y) (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc) hy₀.le,
      mul_le_mul_of_nonneg_left hy (show 0 ≤ c by linarith)]
  have hi : (2 * Real.sqrt y)⁻¹ ≤ H := (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hy) (by norm_num))
  have hW : ‖maassWhittaker r c y‖ ≤ B₀ * E := by
    rw [maassWhittaker, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ Real.sqrt y * (B₀ * Real.exp (-(c * y))) :=
        mul_le_mul_of_nonneg_left (h₀ r _ hcy) (Real.sqrt_nonneg _)
      _ = B₀ * (Real.sqrt y * Real.exp (-(c * y))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs hB₀
  have h₀B : B₀ ≤ B := by dsimp only [B]; linarith [mul_nonneg hH hB₀]
  refine ⟨hW.trans (mul_le_mul_of_nonneg_right h₀B hE), ?_⟩
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (show 0 ≤ (2 * Real.sqrt y)⁻¹ by positivity),
    Real.norm_of_nonneg (show 0 ≤ c by linarith)]
  calc
    _ ≤ H * (B₀ * E) + Real.sqrt y * (c * (B₁ * Real.exp (-(c * y)))) := by
      gcongr
      · exact (h₀ r _ hcy).trans (mul_le_mul_of_nonneg_left hsmall hB₀)
      · exact h₁ r _ hcy
    _ = (H * B₀) * E + c * B₁ * (Real.sqrt y * Real.exp (-(c * y))) := by ring
    _ ≤ (H * B₀) * E + c * B₁ * E := by gcongr
    _ ≤ B * (1 + c) * E := by
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ hE
      dsimp only [B]
      nlinarith only [hB₀, hB₁, mul_nonneg hH hB₀, mul_nonneg (show 0 ≤ c by linarith) hB₀,
        mul_nonneg (show 0 ≤ c by linarith) (mul_nonneg hH hB₀)]

end
end Goldbach.Dyadic2k.HighModulus.R14
end

