import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part034


/- Source module R13MassCuspMaassRepresentation

-/
section
open Complex Filter MeasureTheory Set
open scoped Topology UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

set_option maxHeartbeats 1000000 in
private theorem cuspPositiveLaplacianAt_linear {N : ℕ} {eigenvalue : ℂ} {u v : cuspMassSubmodule N}
    (f : CuspMaassRepresentative N eigenvalue u) (g : CuspMaassRepresentative N eigenvalue v)
    (c d : ℂ) (z : ℍ) :
    cuspPositiveLaplacianAt (c • f.value + d • g.value) z =
      c * cuspPositiveLaplacianAt f.value z + d * cuspPositiveLaplacianAt g.value z := by
  let F := f.value ∘ UpperHalfPlane.ofComplex
  let G := g.value ∘ UpperHalfPlane.ofComplex
  let H := (c • f.value + d • g.value) ∘ UpperHalfPlane.ofComplex
  have hNear : {x : ℂ | 0 < x.im} ∈ 𝓝 (z : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos
  have hFirst (a : ℂ) : (fun x => fderiv ℝ H x a) =ᶠ[𝓝 (z : ℂ)]
      (fun x => c • fderiv ℝ F x a + d • fderiv ℝ G x a) := by
    filter_upwards [hNear] with x hx
    let p : ℍ := ⟨x, hx⟩
    have hF : DifferentiableAt ℝ F x := f.smooth.differentiable p
    have hG : DifferentiableAt ℝ G x := g.smooth.differentiable p
    have hFH := (hF.hasFDerivAt.const_smul c).add (hG.hasFDerivAt.const_smul d)
    have hd : fderiv ℝ H x = c • fderiv ℝ F x + d • fderiv ℝ G x := hFH.fderiv
    rw [hd]
    rfl
  have hSecond (a : ℂ) : fderiv ℝ (fun x => fderiv ℝ H x a) z a =
      c • fderiv ℝ (fun x => fderiv ℝ F x a) z a + d • fderiv ℝ (fun x => fderiv ℝ G x a) z a := by
    rw [(hFirst a).fderiv_eq]
    have hF := (f.differentiable_partial z a).hasFDerivAt
    have hG := (g.differentiable_partial z a).hasFDerivAt
    have hSum : HasFDerivAt (fun x => c • fderiv ℝ F x a + d • fderiv ℝ G x a)
        (c • fderiv ℝ (fun x => fderiv ℝ F x a) z + d • fderiv ℝ (fun x => fderiv ℝ G x a) z) z :=
      (hF.const_smul c).add (hG.const_smul d)
    exact congrArg (fun A : ℂ →L[ℝ] ℂ => A a) hSum.fderiv
  change -(z.im ^ 2) • (fderiv ℝ (fun x => fderiv ℝ H x 1) z 1 + fderiv ℝ (fun x => fderiv ℝ H x I) z I) =
    c * (-(z.im ^ 2) • (fderiv ℝ (fun x => fderiv ℝ F x 1) z 1 + fderiv ℝ (fun x => fderiv ℝ F x I) z I)) +
    d * (-(z.im ^ 2) • (fderiv ℝ (fun x => fderiv ℝ G x 1) z 1 + fderiv ℝ (fun x => fderiv ℝ G x I) z I))
  rw [hSecond 1, hSecond I]
  simp only [Complex.real_smul, smul_eq_mul]
  ring

def CuspMaassRepresentative.linearCombination {N : ℕ} {eigenvalue : ℂ} {u v : cuspMassSubmodule N}
    (f : CuspMaassRepresentative N eigenvalue u) (g : CuspMaassRepresentative N eigenvalue v)
    (c d : ℂ) : CuspMaassRepresentative N eigenvalue (c • u + d • v) where
  value := c • f.value + d • g.value
  smooth := (f.smooth.smul c).add (g.smooth.smul d)
  contDiff_chart := (f.contDiff_chart.const_smul c).add (g.contDiff_chart.const_smul d)
  laplacian z := by
    rw [cuspPositiveLaplacianAt_linear f g c d z, f.laplacian z, g.laplacian z]
    change c * (eigenvalue * f.value z) + d * (eigenvalue * g.value z) = eigenvalue * (c * f.value z + d * g.value z)
    ring
  ae_eq_domain := by
    change (fun z : ℍ => (c • (u : cuspDomainLp N) + d • (v : cuspDomainLp N)) z) =ᵐ[cuspDomainMeasure N] _
    exact (Lp.coeFn_add _ _).trans (((Lp.coeFn_smul c (u : cuspDomainLp N)).trans (f.ae_eq_domain.const_smul c)).add
      ((Lp.coeFn_smul d (v : cuspDomainLp N)).trans (g.ae_eq_domain.const_smul d)))

def CuspMaassRepresentative.zero (N : ℕ) (eigenvalue : ℂ) : CuspMaassRepresentative N eigenvalue 0 where
  value := 0
  smooth := smoothCuspidal_zero N
  contDiff_chart := contDiffOn_const
  laplacian z := by simp [cuspPositiveLaplacianAt, Function.comp_def]
  ae_eq_domain := Lp.coeFn_zero _ _ _

theorem cuspResolventMaass_representative (N : ℕ) [NeZero N] {w : ℂ} (hw : w ≠ 0)
    (u : cuspResolventEigenspace N w) : Nonempty (CuspMaassRepresentative N (w⁻¹ - 1) (u : cuspMassSubmodule N)) := by
  let E := cuspResolventEigenspace N w
  let S : Submodule ℂ E :=
    { carrier := {v : E | Nonempty (CuspMaassRepresentative N (w⁻¹ - 1) (v : cuspMassSubmodule N))}
      zero_mem' := ⟨CuspMaassRepresentative.zero N (w⁻¹ - 1)⟩
      , add_mem' := by
          rintro v₁ v₂ ⟨f₁⟩ ⟨f₂⟩
          refine ⟨?_⟩
          change CuspMaassRepresentative N (w⁻¹ - 1) ((v₁ : cuspMassSubmodule N) + (v₂ : cuspMassSubmodule N))
          simpa only [one_smul] using f₁.linearCombination f₂ 1 1
      smul_mem' := by
        rintro c v ⟨f⟩
        refine ⟨?_⟩
        change CuspMaassRepresentative N (w⁻¹ - 1) (c • (v : cuspMassSubmodule N))
        simpa only [zero_smul, add_zero] using f.linearCombination f c 0 }
  obtain ⟨ι, b, hb⟩ := exists_cuspResolventMaass_basis N hw
  have hSpan : Submodule.span ℂ (range b) ≤ S := Submodule.span_le.mpr (range_subset_iff.mpr hb)
  rw [b.span_eq] at hSpan
  exact hSpan (Submodule.mem_top (x := u))

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspMaassBandEnergy

-/
section
open Complex Filter MeasureTheory Set
open scoped ENNReal Interval UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

private theorem SmoothCuspidal.cuspBand_dirichlet_finite {N : ℕ} {f : ℍ → ℂ} (hf : SmoothCuspidal N f) :
    (∫⁻ z in cuspBand 0 1 1, ENNReal.ofReal (hyperbolicDirichletDensity f z)) < ∞ := by
  let E (z : ℍ) := ENNReal.ofReal (hyperbolicDirichletDensity f z)
  have hW (w : ℂ) : Continuous (weightedCuspPartial f w) :=
    UpperHalfPlane.continuous_im.smul (hf.continuousFderiv.clm_apply continuous_const)
  have hE₀ (z : ℍ) : E z = ENNReal.ofReal (‖weightedCuspPartial f 1 z‖ ^ 2) +
      ENNReal.ofReal (‖weightedCuspPartial f I z‖ ^ 2) := by
    unfold E
    rw [hyperbolicDirichletDensity_eq_weightedCuspPartials, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  have hE₁ : Measurable (fun z => ENNReal.ofReal (‖weightedCuspPartial f 1 z‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((hW 1).norm.pow 2).measurable
  have hFin : (∫⁻ z in gamma0FundamentalDomain N, E z) < ∞ := by
    simp_rw [hE₀]
    rw [lintegral_add_left hE₁]
    exact ENNReal.add_lt_top.mpr ⟨lintegral_norm_sq_lt_top hf.memLpHorizontal, lintegral_norm_sq_lt_top hf.memLpVertical⟩
  have hInv (g : Gamma0Perm N) (z : ℍ) : E (g • z) = E z :=
    congrArg ENNReal.ofReal (hyperbolicDirichletDensity_gamma0_invariant N f hf.invariant hf.differentiable g z)
  exact (gamma0_unitCuspBand_lintegral_le N le_rfl E hInv).trans_lt (ENNReal.mul_lt_top (by norm_num) hFin)

set_option maxHeartbeats 1100000 in
theorem SmoothCuspidal.integrableOn_cusp_partial_energy {N : ℕ} {f : ℍ → ℂ} (hf : SmoothCuspidal N f)
    {v : ℂ} (hv : v = 1 ∨ v = I) :
    IntegrableOn (fun y : ℝ => ∫ x in (0 : ℝ)..1,
      ‖fderiv ℝ (f ∘ UpperHalfPlane.ofComplex) (upperFromCoordinates (x, y) : ℂ) v‖ ^ 2) (Ioi 1) := by
  let D (z : ℍ) := fderiv ℝ (f ∘ UpperHalfPlane.ofComplex) (z : ℂ) v
  let E (z : ℍ) := ENNReal.ofReal (hyperbolicDirichletDensity f z)
  let G (y x : ℝ) := ‖D (upperFromCoordinates (x, y))‖ ^ 2
  have hC : Continuous (fun z : ℍ => fderiv ℝ (f ∘ UpperHalfPlane.ofComplex) (z : ℂ)) := hf.continuousFderiv
  have hD : Continuous D := hC.clm_apply continuous_const
  have hE : Measurable E := ENNReal.measurable_ofReal.comp
    ((UpperHalfPlane.continuous_im.pow 2).mul
      (((hC.clm_apply continuous_const).norm.pow 2).add ((hC.clm_apply continuous_const).norm.pow 2))).measurable
  have hPoint (z : ℍ) : ENNReal.ofReal (z.im ^ 2 * ‖D z‖ ^ 2) ≤ E z := by
    apply ENNReal.ofReal_le_ofReal
    rcases hv with rfl | rfl
    · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
    · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
  have hG : StronglyMeasurable (Function.uncurry G) := by
    have hp : Measurable (fun p : ℝ × ℝ => upperFromCoordinates (p.2, p.1)) :=
      measurable_upperFromCoordinates.comp (measurable_snd.prodMk measurable_fst)
    exact ((hD.norm.pow 2).measurable.comp hp).stronglyMeasurable
  have hMean : StronglyMeasurable (fun y : ℝ => ∫ x in (0 : ℝ)..1, G y x) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact hG.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 1))
  have hNonneg (y : ℝ) : 0 ≤ ∫ x in (0 : ℝ)..1, G y x :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
  refine ⟨hMean.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hNonneg)).mpr ?_⟩
  apply lt_of_le_of_lt _ hf.cuspBand_dirichlet_finite
  rw [cuspBand_lintegral_coordinates 0 1 (by norm_num : (0 : ℝ) ≤ 1) E hE]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (1 : ℝ)))] with y hy
  have hy₀ : 0 < y := zero_lt_one.trans hy
  have hInt : IntervalIntegrable (G y) volume 0 1 := ((hD.comp (continuous_horocycle hy₀)).norm.pow 2).intervalIntegrable _ _
  change ENNReal.ofReal (∫ x in (0 : ℝ)..1, G y x) ≤ _
  rw [intervalIntegral.integral_of_le zero_le_one, ofReal_integral_eq_lintegral_ofReal hInt.1
    (Eventually.of_forall fun _ => sq_nonneg _), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  let z := upperFromCoordinates (x, y)
  have hz : z.im = y := by
    change (upperFromCoordinates (x, y)).im = y
    rw [upperFromCoordinates, UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨x, y⟩) hy₀]
    rfl
  have h := mul_le_mul_of_nonneg_left (hPoint z) (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (y ^ 2)⁻¹)
  rw [hz, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _)), ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hy₀.ne'), one_mul] at h
  exact h

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassBesselKIntegral

-/
section
open Filter MeasureTheory Set
open scoped Topology

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

private theorem one_add_sq_div_two_le_cosh (t : ℝ) : 1 + t ^ 2 / 2 ≤ Real.cosh t := by
  have hs := Real.hasSum_cosh t
  rw [← hs.tsum_eq]
  have h := hs.summable.sum_le_tsum (Finset.range 2) (fun j _ => div_nonneg (by
    rw [pow_mul]; positivity) (by positivity))
  simpa [Finset.sum_range_succ, add_comm] using h

private theorem cosh_pow_mul_exp_neg_le_gaussian (j : ℕ) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    Real.cosh t ^ j * Real.exp (-x * Real.cosh t) ≤
      ((j.factorial : ℝ) / (x / 2) ^ j) * Real.exp (-(x / 4) * t ^ 2) := by
  let b : ℝ := x / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hb' : 0 < b ^ j := pow_pos hb _
  have hC : 0 ≤ Real.cosh t := (Real.cosh_pos t).le
  have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < j.factorial)).mp
    (Real.pow_div_factorial_le_exp (b * Real.cosh t) (mul_nonneg hb.le hC) j)
  rw [mul_pow] at h1
  have hpow : Real.cosh t ^ j ≤ ((j.factorial : ℝ) / b ^ j) * Real.exp (b * Real.cosh t) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hb']
    simpa only [mul_comm] using h1
  have hshift : b * Real.cosh t + -x * Real.cosh t = -b * Real.cosh t := by dsimp [b]; ring
  calc
    _ ≤ (((j.factorial : ℝ) / b ^ j) * Real.exp (b * Real.cosh t)) * Real.exp (-x * Real.cosh t) :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
    _ = ((j.factorial : ℝ) / b ^ j) * Real.exp (-b * Real.cosh t) := by rw [mul_assoc, ← Real.exp_add, hshift]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have ht : t ^ 2 / 2 ≤ Real.cosh t := by linarith [one_add_sq_div_two_le_cosh t]
      have h := mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr hb.le)
      convert h using 1
      dsimp [b]
      ring

theorem integrable_cosh_pow_exp_neg_mul_cosh (j : ℕ) {x : ℝ} (hx : 0 < x) :
    Integrable (fun t : ℝ => Real.cosh t ^ j * Real.exp (-x * Real.cosh t)) := by
  have hgauss := (integrable_exp_neg_mul_sq (show 0 < x / 4 by positivity)).const_mul
    ((j.factorial : ℝ) / (x / 2) ^ j)
  have hmeas : Measurable (fun t : ℝ => Real.cosh t ^ j * Real.exp (-x * Real.cosh t)) := by fun_prop
  apply hgauss.mono' hmeas.aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_of_nonneg (by positivity)]
  exact cosh_pow_mul_exp_neg_le_gaussian j hx t

 
 
def maassBesselKDerivative (r : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), (-Real.cosh t) ^ j * Real.exp (-x * Real.cosh t) * Real.cos (r * t)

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

private theorem tendsto_cosh_pow_exp_neg_mul_cosh (j : ℕ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ => Real.cosh t ^ j * Real.exp (-x * Real.cosh t)) atTop (𝓝 0) := by
  have hpos : 0 < x / 4 := by positivity
  have hsq : Tendsto (fun t : ℝ => t ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hm := (tendsto_const_mul_atTop_of_pos hpos).mpr hsq
  have he : Tendsto (fun t : ℝ => Real.exp (-(x / 4) * t ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hm)
  exact squeeze_zero (fun _ => by positivity) (cosh_pow_mul_exp_neg_le_gaussian j hx)
    (by simpa only [mul_zero] using he.const_mul ((j.factorial : ℝ) / (x / 2) ^ j))

 
 
theorem maassBesselK_equation (r : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ 2 * maassBesselKDerivative r 2 x + x * maassBesselKDerivative r 1 x +
      (r ^ 2 - x ^ 2) * maassBesselKDerivative r 0 x = 0 := by
  let E (t : ℝ) := Real.exp (-x * Real.cosh t)
  let F (j : ℕ) (t : ℝ) := (-Real.cosh t) ^ j * E t * Real.cos (r * t)
  let G (t : ℝ) := E t * (-x * Real.sinh t * Real.cos (r * t) + r * Real.sin (r * t))
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hF (j : ℕ) : Integrable (F j) μ := by
    apply (integrable_cosh_pow_exp_neg_mul_cosh j hx).integrableOn.mono'
      (show Measurable (F j) from by dsimp only [F, E]; fun_prop).aestronglyMeasurable
    filter_upwards with t
    simp only [F, E, norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg (Real.cosh_pos t).le,
      Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs (Real.cos _)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hG (t : ℝ) : HasDerivAt G (x ^ 2 * F 2 t + x * F 1 t + (r ^ 2 - x ^ 2) * F 0 t) t := by
    have hE := ((Real.hasDerivAt_cosh t).const_mul (-x)).exp
    have harg := (hasDerivAt_id t).const_mul r
    have hs := (Real.hasDerivAt_sinh t).const_mul (-x)
    have hpoly := (hs.mul harg.cos).add (harg.sin.const_mul r)
    convert hE.mul hpoly using 1
    · funext u
      simp [G, E, Pi.mul_apply]
    · simp [E, F, pow_two, neg_mul, mul_neg]
      linear_combination
        (x ^ 2 * Real.exp (-(x * Real.cosh t)) * Real.cos (r * t)) * (Real.cosh_sq_sub_sinh_sq t)
  have hGnorm (t : ℝ) : ‖G t‖ ≤
      x * (Real.cosh t ^ 1 * E t) + |r| * (Real.cosh t ^ 0 * E t) := by
    have hsinh : |Real.sinh t| ≤ Real.cosh t := by
      have hs := Real.cosh_sq_sub_sinh_sq t
      rw [← sq_abs (Real.sinh t)] at hs
      by_contra! hh
      exact (not_lt_of_ge (show |Real.sinh t| ^ 2 ≤ Real.cosh t ^ 2 by linarith))
        (pow_lt_pow_left₀ hh (Real.cosh_pos t).le (by norm_num))
    dsimp only [G]
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_nonneg _)).trans ?_
    simp only [norm_mul, Real.norm_eq_abs, abs_neg, abs_of_pos hx, pow_one, pow_zero, one_mul]
    have hcos : x * |Real.sinh t| * |Real.cos (r * t)| ≤ x * Real.cosh t :=
      (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans (mul_le_mul_of_nonneg_left hsinh hx.le)
    have hsin : |r| * |Real.sin (r * t)| ≤ |r| := mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    dsimp only [E]
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hcos hsin) (Real.exp_nonneg (-x * Real.cosh t))]
  have hzero : Tendsto G atTop (𝓝 0) := by
    apply squeeze_zero_norm hGnorm
    simpa only [E, mul_zero, add_zero] using
      ((tendsto_cosh_pow_exp_neg_mul_cosh 1 hx).const_mul x).add
        ((tendsto_cosh_pow_exp_neg_mul_cosh 0 hx).const_mul |r|)
  have hInt : IntegrableOn (fun t => x ^ 2 * F 2 t + x * F 1 t + (r ^ 2 - x ^ 2) * F 0 t) (Ioi 0) :=
    (((hF 2).const_mul _).add ((hF 1).const_mul _)).add ((hF 0).const_mul _)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hG t) hInt hzero
  have hA : Integrable (fun t => x ^ 2 * F 2 t) μ := (hF 2).const_mul _
  have hB : Integrable (fun t => x * F 1 t) μ := (hF 1).const_mul _
  have hC : Integrable (fun t => (r ^ 2 - x ^ 2) * F 0 t) μ := (hF 0).const_mul _
  rw [show G 0 = 0 by simp [G], sub_zero] at h
  have hAB : (∫ t, x ^ 2 * F 2 t + x * F 1 t ∂μ) =
      (∫ t, x ^ 2 * F 2 t ∂μ) + (∫ t, x * F 1 t ∂μ) := integral_add hA hB
  have hABC : (∫ t, x ^ 2 * F 2 t + x * F 1 t + (r ^ 2 - x ^ 2) * F 0 t ∂μ) =
      (∫ t, x ^ 2 * F 2 t + x * F 1 t ∂μ) + (∫ t, (r ^ 2 - x ^ 2) * F 0 t ∂μ) := by
    simpa only [Pi.add_apply] using integral_add (hA.add hB) hC
  change (∫ t, x ^ 2 * F 2 t + x * F 1 t + (r ^ 2 - x ^ 2) * F 0 t ∂μ) = 0 at h
  rw [hABC, hAB] at h
  simpa only [integral_const_mul, F, E, μ, maassBesselKDerivative] using h

private theorem tendsto_inv_sqrt_atTop_ne_zero :
    Tendsto (fun x : ℝ => (Real.sqrt x)⁻¹) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_sqrt_atTop.inv_tendsto_atTop, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact inv_ne_zero (Real.sqrt_pos.mpr hx).ne'

private theorem tendsto_scaled_cosh_sub_one (t : ℝ) :
    Tendsto (fun x : ℝ => x * (Real.cosh (t / Real.sqrt x) - 1)) atTop (𝓝 (t ^ 2 / 2)) := by
  have hlin : HasDerivAt (fun u : ℝ => t / 2 * u) (t / 2) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (t / 2)
  have hd : HasDerivAt (fun u : ℝ => Real.sinh (t / 2 * u)) (t / 2) 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sinh (t / 2 * 0)).comp 0 hlin
  have hquot : Tendsto (fun x : ℝ => Real.sqrt x * Real.sinh (t / 2 * (Real.sqrt x)⁻¹))
      atTop (𝓝 (t / 2)) := by
    simpa [Function.comp_def] using hd.tendsto_slope_zero.comp tendsto_inv_sqrt_atTop_ne_zero
  have hpow : Tendsto (fun x : ℝ => 2 * (Real.sqrt x * Real.sinh (t / 2 * (Real.sqrt x)⁻¹)) ^ 2)
      atTop (𝓝 (t ^ 2 / 2)) := by
    convert (hquot.pow 2).const_mul 2 using 2
    ring
  apply hpow.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  let u := t / 2 * (Real.sqrt x)⁻¹
  have hu : 2 * u = t / Real.sqrt x := by dsimp only [u]; rw [div_eq_mul_inv]; ring
  rw [← hu, Real.cosh_two_mul, mul_pow, Real.sq_sqrt hx.le]
  linear_combination -x * (Real.cosh_sq_sub_sinh_sq u)

  
theorem tendsto_normalized_maassBesselK (r : ℝ) :
    Tendsto (fun x : ℝ => Real.sqrt x * Real.exp x * maassBesselKDerivative r 0 x)
      atTop (𝓝 (Real.sqrt (Real.pi / (1 / 2)) / 2)) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F (x t : ℝ) := Real.exp (-(x * (Real.cosh (t / Real.sqrt x) - 1))) *
    Real.cos (r * (t / Real.sqrt x))
  let G (t : ℝ) := Real.exp (-(1 / 2) * t ^ 2)
  have hlim : Tendsto (fun x => ∫ t, F x t ∂μ) atTop (𝓝 (∫ t, G t ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence G ?_ ?_
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn ?_
    · exact Eventually.of_forall fun x => (show Continuous (F x) by dsimp only [F]; fun_prop).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      filter_upwards with t
      have h := one_add_sq_div_two_le_cosh (t / Real.sqrt x)
      have h' := mul_le_mul_of_nonneg_left (show (t / Real.sqrt x) ^ 2 / 2 ≤
        Real.cosh (t / Real.sqrt x) - 1 by linarith only [h]) hx.le
      rw [div_pow, Real.sq_sqrt hx.le,
        show x * (t ^ 2 / x / 2) = t ^ 2 / 2 by field_simp] at h'
      dsimp only [F, G]
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]
      apply (mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)).trans
      exact Real.exp_le_exp.mpr (by linarith only [h'])
    · filter_upwards with t
      have hu := tendsto_inv_sqrt_atTop_ne_zero.mono_right nhdsWithin_le_nhds
      have harg : Tendsto (fun x : ℝ => r * (t / Real.sqrt x)) atTop (𝓝 0) := by
        simpa only [div_eq_mul_inv, mul_zero] using (hu.const_mul t).const_mul r
      have h := (Real.continuous_exp.continuousAt.tendsto.comp
        (tendsto_scaled_cosh_sub_one t).neg).mul (Real.continuous_cos.continuousAt.tendsto.comp harg)
      simpa [F, G, Function.comp_def, neg_div, mul_comm, div_eq_mul_inv] using h
  rw [show (∫ t, G t ∂μ) = Real.sqrt (Real.pi / (1 / 2)) / 2 from integral_gaussian_Ioi _] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  let g (t : ℝ) := Real.exp (-x * Real.cosh t) * Real.cos (r * t)
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hF : F x = fun t => Real.exp x * g ((Real.sqrt x)⁻¹ * t) := by
    funext t
    dsimp only [F, g]
    rw [← mul_assoc, ← Real.exp_add]
    rw [show (Real.sqrt x)⁻¹ * t = t / Real.sqrt x by rw [div_eq_mul_inv, mul_comm]]
    rw [show x + -x * Real.cosh (t / Real.sqrt x) = -(x * (Real.cosh (t / Real.sqrt x) - 1)) by ring]
  rw [hF, integral_const_mul]
  change Real.exp x * (∫ t in Ioi (0 : ℝ), g ((Real.sqrt x)⁻¹ * t)) = _
  rw [integral_comp_mul_left_Ioi g 0 (inv_pos.mpr hs), inv_inv, mul_zero, smul_eq_mul]
  simp only [maassBesselKDerivative, pow_zero, one_mul, g]
  ring

theorem eventually_pos_maassBesselK (r : ℝ) : ∀ᶠ x in atTop, 0 < maassBesselKDerivative r 0 x := by
  have hC : 0 < Real.sqrt (Real.pi / (1 / 2)) / 2 := by positivity
  have h := (tendsto_normalized_maassBesselK r).eventually (Ioi_mem_nhds hC)
  filter_upwards [h] with x hx
  exact pos_of_mul_pos_right hx (by positivity)

private theorem norm_maassBesselKDerivative_le (r : ℝ) (j : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ‖maassBesselKDerivative r j x‖ ≤ Real.exp 1 *
      (∫ t in Ioi (0 : ℝ), Real.cosh t ^ j * Real.exp (-Real.cosh t)) * Real.exp (-x) := by
  let G (t : ℝ) := Real.cosh t ^ j * Real.exp (-Real.cosh t)
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hG : Integrable G μ := by
    change IntegrableOn G (Ioi (0 : ℝ))
    simpa only [G, neg_mul, one_mul] using
      (integrable_cosh_pow_exp_neg_mul_cosh j (show (0 : ℝ) < 1 by norm_num)).integrableOn
  have h (t : ℝ) : Real.cosh t ^ j * Real.exp (-x * Real.cosh t) ≤ Real.exp (1 - x) * G t := by
    rw [show Real.exp (1 - x) * G t = Real.cosh t ^ j *
      Real.exp (1 - x - Real.cosh t) by simp only [G, sub_eq_add_neg, Real.exp_add]; ring]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
    have ht : 0 ≤ Real.cosh t - 1 := by linarith [one_add_sq_div_two_le_cosh t, sq_nonneg t]
    nlinarith only [mul_nonneg ht (sub_nonneg.mpr hx)]
  let F (t : ℝ) := (-Real.cosh t) ^ j * Real.exp (-x * Real.cosh t) * Real.cos (r * t)
  have hFG (t : ℝ) : ‖F t‖ ≤ Real.exp (1 - x) * G t := by
    simp only [F, norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg (Real.cosh_pos t).le,
      Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs (Real.cos _)]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans (h t)
  have hInt := (hG.const_mul (Real.exp (1 - x))).mono'
    (show Continuous F by dsimp only [F]; fun_prop).aestronglyMeasurable (Eventually.of_forall hFG)
  calc
    ‖maassBesselKDerivative r j x‖ = ‖∫ t, F t ∂μ‖ := rfl
    _ ≤ ∫ t, ‖F t‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, Real.exp (1 - x) * G t ∂μ := integral_mono hInt.norm (hG.const_mul _) hFG
    _ = _ := by simp only [integral_const_mul, sub_eq_add_neg, Real.exp_add, G, μ]; ring

theorem tendsto_rpow_mul_maassBesselKDerivative (r s : ℝ) (j : ℕ) :
    Tendsto (fun x : ℝ => x ^ s * maassBesselKDerivative r j x) atTop (𝓝 0) := by
  let C := Real.exp 1 * (∫ t in Ioi (0 : ℝ), Real.cosh t ^ j * Real.exp (-Real.cosh t))
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s 1 (by norm_num)).const_mul C
  apply squeeze_zero_norm' (a := fun x : ℝ => C * (x ^ s * Real.exp (-x)))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) s)]
    apply (mul_le_mul_of_nonneg_left (norm_maassBesselKDerivative_le r j hx)
      (Real.rpow_nonneg (by linarith : 0 ≤ x) s)).trans_eq
    dsimp only [C]
    ring
  · simpa only [neg_mul, one_mul, mul_zero] using h

def maassWhittaker (r c y : ℝ) : ℝ :=
  Real.sqrt y * maassBesselKDerivative r 0 (c * y)

def maassWhittakerDeriv (r c y : ℝ) : ℝ :=
  (2 * Real.sqrt y)⁻¹ * maassBesselKDerivative r 0 (c * y) +
    Real.sqrt y * (c * maassBesselKDerivative r 1 (c * y))

theorem maassWhittaker_hasDerivAt (r : ℝ) {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    HasDerivAt (maassWhittaker r c) (maassWhittakerDeriv r c y) y := by
  have hlin : HasDerivAt (fun y => c * y) c y := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id y).const_mul c
  have hK := (maassBesselKDerivative_hasDerivAt r 0 (mul_pos hc hy)).comp y hlin
  have h := (Real.hasDerivAt_sqrt hy.ne').mul hK
  convert h using 1 <;> first | rfl | simp [maassWhittakerDeriv, one_div, mul_comm c]

theorem maassWhittakerDeriv_hasDerivAt (r : ℝ) {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    HasDerivAt (maassWhittakerDeriv r c)
      ((c ^ 2 - (1 / 4 + r ^ 2) / y ^ 2) * maassWhittaker r c y) y := by
  have hlin : HasDerivAt (fun y => c * y) c y := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id y).const_mul c
  have hK₀ := (maassBesselKDerivative_hasDerivAt r 0 (mul_pos hc hy)).comp y hlin
  have hK₁ := (maassBesselKDerivative_hasDerivAt r 1 (mul_pos hc hy)).comp y hlin
  have hS := Real.hasDerivAt_sqrt hy.ne'
  have hsn : Real.sqrt y ≠ 0 := (Real.sqrt_pos.2 hy).ne'
  have hInv := (hS.const_mul (2 : ℝ)).inv (mul_ne_zero (by norm_num) hsn)
  have hDer := (hInv.mul hK₀).add (hS.mul (hK₁.const_mul c))
  convert hDer using 1
  · rfl
  symm
  let K₀ := maassBesselKDerivative r 0 (c * y)
  let K₁ := maassBesselKDerivative r 1 (c * y)
  let K₂ := maassBesselKDerivative r 2 (c * y)
  have hKode : c ^ 2 * K₂ = (c ^ 2 - r ^ 2 / y ^ 2) * K₀ - c / y * K₁ := by
    apply (mul_left_cancel₀ (pow_ne_zero 2 hy.ne'))
    field_simp [hy.ne']
    linear_combination maassBesselK_equation r (mul_pos hc hy)
  change -(2 * (1 / (2 * Real.sqrt y))) / (2 * Real.sqrt y) ^ 2 * K₀ +
      (2 * Real.sqrt y)⁻¹ * (K₁ * c) +
      ((1 / (2 * Real.sqrt y)) * (c * K₁) + Real.sqrt y * (c * (K₂ * c))) =
    (c ^ 2 - (1 / 4 + r ^ 2) / y ^ 2) * (Real.sqrt y * K₀)
  rw [show c * (K₂ * c) = c ^ 2 * K₂ by ring, hKode]
  rw [← Real.sq_sqrt hy.le]
  simp only [Real.sqrt_sq (Real.sqrt_nonneg y)]
  field_simp [hsn]
  ring

theorem maassWhittaker_ode (r : ℝ) {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    deriv (deriv (maassWhittaker r c)) y =
      (c ^ 2 - (1 / 4 + r ^ 2) / y ^ 2) * maassWhittaker r c y := by
  have hEq : deriv (maassWhittaker r c) =ᶠ[𝓝 y] maassWhittakerDeriv r c := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    exact (maassWhittaker_hasDerivAt r hc ht).deriv
  exact hEq.deriv_eq.trans (maassWhittakerDeriv_hasDerivAt r hc hy).deriv

theorem tendsto_maassWhittaker (r : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (maassWhittaker r c) atTop (𝓝 0) := by
  have hC : Tendsto (fun x : ℝ => c * x) atTop atTop := (tendsto_const_mul_atTop_of_pos hc).mpr tendsto_id
  have h := ((tendsto_rpow_mul_maassBesselKDerivative r (1 / 2) 0).comp hC).const_mul (Real.sqrt c)⁻¹
  apply (show Tendsto _ atTop (𝓝 (0 : ℝ)) from by simpa only [mul_zero] using h).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y _
  simp only [Function.comp_def, maassWhittaker, ← Real.sqrt_eq_rpow, Real.sqrt_mul hc.le, ← mul_assoc,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hc).ne', one_mul]

theorem tendsto_maassWhittakerDeriv (r : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (maassWhittakerDeriv r c) atTop (𝓝 0) := by
  have hC : Tendsto (fun x : ℝ => c * x) atTop atTop := (tendsto_const_mul_atTop_of_pos hc).mpr tendsto_id
  have h₀ := ((tendsto_rpow_mul_maassBesselKDerivative r 0 0).comp hC)
  have hsinv := Real.tendsto_sqrt_atTop.inv_tendsto_atTop
  have h₁ := ((tendsto_rpow_mul_maassBesselKDerivative r (1 / 2) 1).comp hC).const_mul (c * (Real.sqrt c)⁻¹)
  have h := ((hsinv.const_mul (2 : ℝ)⁻¹).mul h₀).add h₁
  apply (show Tendsto _ atTop (𝓝 (0 : ℝ)) from by norm_num at h ⊢; exact h).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  simp only [maassWhittakerDeriv, ← Real.sqrt_eq_rpow, Real.sqrt_mul hc.le]
  have hsn : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  rw [show c * (Real.sqrt c)⁻¹ * (Real.sqrt c * Real.sqrt y * maassBesselKDerivative r 1 (c * y)) =
    c * (Real.sqrt y * maassBesselKDerivative r 1 (c * y)) by
      rw [← mul_assoc (c * (Real.sqrt c)⁻¹), mul_assoc c, ← mul_assoc (Real.sqrt c)⁻¹,
        inv_mul_cancel₀ hsn, one_mul, mul_assoc]]
  field_simp [(Real.sqrt_pos.mpr hy).ne']

theorem eventually_pos_maassWhittaker (r : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ y in atTop, 0 < maassWhittaker r c y := by
  have hC : Tendsto (fun x : ℝ => c * x) atTop atTop := (tendsto_const_mul_atTop_of_pos hc).mpr tendsto_id
  filter_upwards [eventually_gt_atTop (0 : ℝ), hC.eventually (eventually_pos_maassBesselK r)] with y hy h
  exact mul_pos (Real.sqrt_pos.mpr hy) h

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassMaassMode

-/
section
open Filter Set
open scoped Topology

namespace Goldbach.Dyadic2k.HighModulus.R13Mass

private theorem second_order_eq_of_initial {f f' g g' q : ℝ → ℂ}
    (hq : ContinuousOn q (Ioi 0))
    (hf : ∀ y > 0, HasDerivAt f (f' y) y) (hg : ∀ y > 0, HasDerivAt g (g' y) y)
    (hf' : ∀ y > 0, HasDerivAt f' (q y * f y) y) (hg' : ∀ y > 0, HasDerivAt g' (q y * g y) y)
    {y₀ : ℝ} (hy₀ : 0 < y₀) (hval : f y₀ = g y₀) (hderiv : f' y₀ = g' y₀) :
    EqOn f g (Ioi 0) := by
  intro y hy
  have hy_pos : 0 < y := hy
  let a := min y₀ y / 2
  let b := max y₀ y + 1
  have ha : 0 < a := by dsimp only [a]; exact div_pos (lt_min hy₀ hy) (by norm_num)
  have hsub : Icc a b ⊆ Ioi 0 := fun _ h => ha.trans_le h.1
  have hy₀' : y₀ ∈ Ioo a b := by
    dsimp only [a, b, mem_Ioo]
    exact ⟨by linarith [min_le_left y₀ y], by linarith [le_max_left y₀ y]⟩
  have hy' : y ∈ Ioo a b := by
    dsimp only [a, b, mem_Ioo]
    exact ⟨by linarith [min_le_right y₀ y, hy_pos], by linarith [le_max_right y₀ y]⟩
  have hC : ContinuousOn (fun t => ‖q t‖) (Icc a b) := (hq.mono hsub).norm
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hC).bddAbove
  let K : NNReal := ⟨max 1 M, (by positivity : 0 ≤ max 1 M)⟩
  let V (t : ℝ) (z : ℂ × ℂ) : ℂ × ℂ := (z.2, q t * z.1)
  have hLip (t : ℝ) (ht : t ∈ Ioo a b) : LipschitzOnWith K (V t) univ := by
    have hqt : ‖q t‖ ≤ M := hM (mem_image_of_mem (fun t => ‖q t‖) (Ioo_subset_Icc_self ht))
    apply LipschitzWith.lipschitzOnWith
    rw [lipschitzWith_iff_norm_sub_le]
    intro u v
    obtain ⟨u₁, u₂⟩ := u
    obtain ⟨v₁, v₂⟩ := v
    change max ‖u₂ - v₂‖ ‖q t * u₁ - q t * v₁‖ ≤ max 1 M * max ‖u₁ - v₁‖ ‖u₂ - v₂‖
    rw [← mul_sub, norm_mul]
    apply max_le
    · exact (le_max_right _ _).trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
    · exact mul_le_mul (hqt.trans (le_max_right _ _)) (le_max_left _ _) (norm_nonneg _) (by positivity)
  have hderF (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun t => (f t, f' t)) (V t (f t, f' t)) t ∧ (f t, f' t) ∈ univ :=
    ⟨(hf t (hsub (Ioo_subset_Icc_self ht))).prodMk (hf' t (hsub (Ioo_subset_Icc_self ht))), mem_univ _⟩
  have hderG (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun t => (g t, g' t)) (V t (g t, g' t)) t ∧ (g t, g' t) ∈ univ :=
    ⟨(hg t (hsub (Ioo_subset_Icc_self ht))).prodMk (hg' t (hsub (Ioo_subset_Icc_self ht))), mem_univ _⟩
  have heq := ODE_solution_unique_of_mem_Ioo hLip hy₀' hderF hderG (Prod.ext hval hderiv)
  exact congrArg Prod.fst (heq hy')

 
 
theorem exists_eq_smul_maassWhittaker_of_decay {f f' : ℝ → ℂ} (r : ℝ) {c : ℝ} (hc : 0 < c)
    (hf : ∀ y > 0, HasDerivAt f (f' y) y)
    (hf' : ∀ (y : ℝ), 0 < y → HasDerivAt f' (((c : ℂ) ^ 2 - (1 / 4 + (r : ℂ) ^ 2) / (y : ℂ) ^ 2) * f y) y)
    (hzero : Tendsto f atTop (𝓝 0)) (hzero' : Tendsto f' atTop (𝓝 0)) :
    ∃ ρ : ℂ, ∀ y > 0, f y = ρ * (maassWhittaker r c y : ℂ) := by
  let g (y : ℝ) : ℂ := maassWhittaker r c y
  let g' (y : ℝ) : ℂ := maassWhittakerDeriv r c y
  let q (y : ℝ) : ℂ := (c : ℂ) ^ 2 - (1 / 4 + (r : ℂ) ^ 2) / (y : ℂ) ^ 2
  have hq : ContinuousOn q (Ioi 0) := by
    apply continuousOn_const.sub (continuousOn_const.div (Complex.continuous_ofReal.continuousOn.pow 2) _)
    intro y hy
    exact pow_ne_zero 2 (by exact_mod_cast (show 0 < y from hy).ne')
  have hg (y : ℝ) (hy : 0 < y) : HasDerivAt g (g' y) y :=
    (maassWhittaker_hasDerivAt r hc hy).ofReal_comp
  have hg' (y : ℝ) (hy : 0 < y) : HasDerivAt g' (q y * g y) y := by
    simpa only [q, g, g', Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow,
      Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
        (maassWhittakerDeriv_hasDerivAt r hc hy).ofReal_comp
  have hlim : Tendsto g atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero, Function.comp_def, g] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_maassWhittaker r hc)
  have hlim' : Tendsto g' atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero, Function.comp_def, g'] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_maassWhittakerDeriv r hc)
  obtain ⟨y₀, hy₀, hpos⟩ := ((eventually_gt_atTop (0 : ℝ)).and (eventually_pos_maassWhittaker r hc)).exists
  have hn : g y₀ ≠ 0 := by dsimp only [g]; exact_mod_cast hpos.ne'
  let ρ := f y₀ / g y₀
  have hval : f y₀ = ρ * g y₀ := (div_mul_cancel₀ _ hn).symm
  have hdval : f' y₀ = ρ * g' y₀ := by
    apply (mul_right_cancel₀ hn)
    rw [mul_right_comm ρ, ← hval]
    exact (eq_of_sub_eq_zero (wronskian_eq_zero_of_decay hf hg hf' hg' hzero hzero' hlim hlim' hy₀)).symm
  have hscaled (y : ℝ) (hy : 0 < y) : HasDerivAt (fun t => ρ * g' t) (q y * (ρ * g y)) y := by
    convert (hg' y hy).const_mul ρ using 1
    ring
  exact ⟨ρ, fun y hy => second_order_eq_of_initial hq hf (fun y hy => (hg y hy).const_mul ρ)
    hf' hscaled hy₀ hval hdval hy⟩

 
 
theorem exists_orbitFourier_eq_maassWhittaker (F Fy Fyy Fx Fxx : ℝ → ℝ → ℂ)
    (r : ℝ) {n : ℤ} (hn : n ≠ 0)
    (hF : ∀ y, Continuous (F y)) (hFy : Continuous (Function.uncurry Fy))
    (hFyy : Continuous (Function.uncurry Fyy))
    (hDy : ∀ y x, HasDerivAt (fun y => F y x) (Fy y x) y)
    (hDyy : ∀ y x, HasDerivAt (fun y => Fy y x) (Fyy y x) y)
    (hDx : ∀ y > 0, ∀ x, HasDerivAt (F y) (Fx y x) x)
    (hDxx : ∀ y > 0, ∀ x, HasDerivAt (Fx y) (Fxx y x) x)
    (hCxx : ∀ y > 0, Continuous (Fxx y)) (hper : ∀ y > 0, F y 1 = F y 0)
    (hper' : ∀ y > 0, Fx y 1 = Fx y 0)
    (hPDE : ∀ (y : ℝ), 0 < y → ∀ x, (y : ℂ) ^ 2 * (Fxx y x + Fyy y x) + (1 / 4 + (r : ℂ) ^ 2) * F y x = 0)
    (hzero : Tendsto (fun y => orbitFourier (F y) n) atTop (𝓝 0))
    (hzero' : Tendsto (fun y => orbitFourier (Fy y) n) atTop (𝓝 0)) :
    ∃ ρ : ℂ, ∀ y > 0, orbitFourier (F y) n =
      ρ * (maassWhittaker r (2 * Real.pi * |(n : ℝ)|) y : ℂ) := by
  let c := 2 * Real.pi * |(n : ℝ)|
  have hc : 0 < c := mul_pos (by positivity) (abs_pos.mpr (by exact_mod_cast hn))
  have hcsq : (c : ℂ) ^ 2 = (2 * ↑Real.pi * (n : ℂ)) ^ 2 := by
    have h : c ^ 2 = (2 * Real.pi * (n : ℝ)) ^ 2 := by simp only [c, mul_pow, sq_abs]
    exact_mod_cast h
  have hfirst (y : ℝ) : HasDerivAt (fun t => orbitFourier (F t) n) (orbitFourier (Fy y) n) y :=
    orbitFourier_parameter_hasDerivAt F Fy n y hF hFy hDy
  have hsecond (y : ℝ) (hy : 0 < y) : HasDerivAt (fun t => orbitFourier (Fy t) n)
      (((c : ℂ) ^ 2 - (1 / 4 + (r : ℂ) ^ 2) / (y : ℂ) ^ 2) * orbitFourier (F y) n) y := by
    have hFy_cont (t : ℝ) : Continuous (Fy t) := hFy.comp (continuous_const.prodMk continuous_id)
    convert orbitFourier_parameter_hasDerivAt Fy Fyy n y hFy_cont hFyy hDyy using 1
    have hfirst_eq : deriv (fun t => orbitFourier (F t) n) = fun t => orbitFourier (Fy t) n :=
      funext fun t => (hfirst t).deriv
    have h := orbitFourier_maass_ode F Fy Fyy hy (1 / 4 + (r : ℂ) ^ 2) n hF hFy hFyy hDy hDyy
      (hDx y hy) (hDxx y hy) (hCxx y hy) (hper y hy) (hper' y hy) (hPDE y hy)
    rw [hfirst_eq, (orbitFourier_parameter_hasDerivAt Fy Fyy n y hFy_cont hFyy hDyy).deriv, ← hcsq] at h
    exact h.symm
  exact exists_eq_smul_maassWhittaker_of_decay r hc (fun y _ => hfirst y) hsecond hzero hzero'

end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassMaassModeEnergy

-/
section
open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace

namespace Goldbach.Dyadic2k.HighModulus.R13Mass

theorem tendsto_zero_of_integrableOn_norm_sq_deriv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a : ℝ} {f g : ℝ → E}
    (hD : ∀ y ∈ Ioi a, HasDerivAt f (g y) y)
    (hf : IntegrableOn (fun y => ‖f y‖ ^ 2) (Ioi a))
    (hg : IntegrableOn (fun y => ‖g y‖ ^ 2) (Ioi a))
    (hfc : ContinuousOn f (Ioi a)) (hgc : ContinuousOn g (Ioi a)) :
    Tendsto f atTop (𝓝 0) := by
  let G (y : ℝ) := 2 * ⟪f y, g y⟫
  have hG : ContinuousOn G (Ioi a) := continuousOn_const.mul (hfc.inner hgc)
  have hInt : IntegrableOn G (Ioi a) := by
    refine (hf.add hg).mono' (hG.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards with y
    change ‖G y‖ ≤ ‖f y‖ ^ 2 + ‖g y‖ ^ 2
    dsimp only [G]
    rw [norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    exact (mul_le_mul_of_nonneg_left (norm_inner_le_norm (f y) (g y)) (by norm_num)).trans
      (by nlinarith only [sq_nonneg (‖f y‖ - ‖g y‖)])
  have hSq := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (fun y hy => (hD y hy).norm_sq) hInt hf
  have hNorm : Tendsto (fun y => ‖f y‖) atTop (𝓝 0) := by
    have hS := Real.continuous_sqrt.continuousAt.tendsto.comp hSq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hS
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hNorm

theorem exists_eq_smul_maassWhittaker_of_finite_mode_energy {f f' : ℝ → ℂ} (r : ℝ) {c : ℝ} (hc : 0 < c)
    (hf : ∀ y > 0, HasDerivAt f (f' y) y)
    (hf' : ∀ (y : ℝ), 0 < y → HasDerivAt f' (((c : ℂ) ^ 2 - (1 / 4 + (r : ℂ) ^ 2) / (y : ℂ) ^ 2) * f y) y)
    (hF : IntegrableOn (fun y => ‖f y‖ ^ 2) (Ioi 1))
    (hF' : IntegrableOn (fun y => ‖f' y‖ ^ 2) (Ioi 1)) :
    ∃ ρ : ℂ, ∀ y > 0, f y = ρ * (maassWhittaker r c y : ℂ) := by
  let lam : ℂ := 1 / 4 + (r : ℂ) ^ 2
  let q (y : ℝ) := (c : ℂ) ^ 2 - lam / (y : ℂ) ^ 2
  let f'' (y : ℝ) := q y * f y
  have hfC : ContinuousOn f (Ioi 1) := fun y hy => (hf y (zero_lt_one.trans hy)).continuousAt.continuousWithinAt
  have hf'C : ContinuousOn f' (Ioi 1) := fun y hy => (hf' y (zero_lt_one.trans hy)).continuousAt.continuousWithinAt
  have hqC : ContinuousOn q (Ioi 1) := by
    apply continuousOn_const.sub (continuousOn_const.div (Complex.continuous_ofReal.continuousOn.pow 2) _)
    intro y hy
    exact pow_ne_zero 2 (by exact_mod_cast (show 0 < y from zero_lt_one.trans hy).ne')
  have hf''C : ContinuousOn f'' (Ioi 1) := hqC.mul hfC
  let B := ‖(c : ℂ) ^ 2‖ + ‖lam‖
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hQ (y : ℝ) (hy : y ∈ Ioi 1) : ‖q y‖ ≤ B := by
    refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ y from (zero_lt_one.trans hy).le)]
    exact div_le_self (norm_nonneg _) (one_le_pow₀ (show 1 ≤ y from hy.le))
  have hF'' : IntegrableOn (fun y => ‖f'' y‖ ^ 2) (Ioi 1) := by
    refine (hF.const_mul (B ^ 2)).mono' ((hf''C.norm.pow 2).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hy
    dsimp only [f'']
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hQ y hy) 2) (sq_nonneg _)
  exact exists_eq_smul_maassWhittaker_of_decay r hc hf hf'
    (tendsto_zero_of_integrableOn_norm_sq_deriv (fun y hy => hf y (zero_lt_one.trans hy)) hF hF' hfC hf'C)
    (tendsto_zero_of_integrableOn_norm_sq_deriv (fun y hy => hf' y (zero_lt_one.trans hy)) hF' hF'' hf'C hf''C)

private theorem orbitFourier_norm_sq_le {f : ℝ → ℂ} (hf : Continuous f) (n : ℤ) :
    ‖orbitFourier f n‖ ^ 2 ≤ ∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2 := by
  let F (x : ℝ) := f x * star (fourier n (x : UnitAddCircle))
  have hn (x : ℝ) : ‖F x‖ = ‖f x‖ := by
    change ‖f x * star (fourier n (x : UnitAddCircle))‖ = _
    rw [norm_mul, norm_star, show ‖fourier n (x : UnitAddCircle)‖ = 1 from (AddCircle.toCircle _).norm_coe, mul_one]
  rw [orbitFourier_eq_integral_mul_star_fourier]
  refine (pow_le_pow_left₀ (norm_nonneg _) (intervalIntegral.norm_integral_le_integral_norm zero_le_one) 2).trans ?_
  change (∫ x in (0 : ℝ)..1, ‖F x‖) ^ 2 ≤ _
  simpa only [hn] using integral_unitInterval_norm_sq_le hf

theorem orbitFourier_norm_sq_le_integral {f : ℝ → ℂ} (hf : Continuous f) (n : ℤ) :
    ‖orbitFourier f n‖ ^ 2 ≤ ∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2 := orbitFourier_norm_sq_le hf n

 
 
theorem exists_orbitFourier_eq_maassWhittaker_of_finite_energy (F Fy Fyy Fx Fxx : ℝ → ℝ → ℂ)
    (r : ℝ) {n : ℤ} (hn : n ≠ 0)
    (hF : ∀ y, Continuous (F y)) (hFy : Continuous (Function.uncurry Fy))
    (hFyy : Continuous (Function.uncurry Fyy))
    (hDy : ∀ y x, HasDerivAt (fun y => F y x) (Fy y x) y)
    (hDyy : ∀ y x, HasDerivAt (fun y => Fy y x) (Fyy y x) y)
    (hDx : ∀ y > 0, ∀ x, HasDerivAt (F y) (Fx y x) x)
    (hDxx : ∀ y > 0, ∀ x, HasDerivAt (Fx y) (Fxx y x) x)
    (hCxx : ∀ y > 0, Continuous (Fxx y)) (hper : ∀ y > 0, F y 1 = F y 0)
    (hper' : ∀ y > 0, Fx y 1 = Fx y 0)
    (hPDE : ∀ (y : ℝ), 0 < y → ∀ x, (y : ℂ) ^ 2 * (Fxx y x + Fyy y x) + (1 / 4 + (r : ℂ) ^ 2) * F y x = 0)
    (hEx : IntegrableOn (fun y => ∫ x in (0 : ℝ)..1, ‖Fx y x‖ ^ 2) (Ioi 1))
    (hEy : IntegrableOn (fun y => ∫ x in (0 : ℝ)..1, ‖Fy y x‖ ^ 2) (Ioi 1)) :
    ∃ ρ : ℂ, ∀ y > 0, orbitFourier (F y) n =
      ρ * (maassWhittaker r (2 * Real.pi * |(n : ℝ)|) y : ℂ) := by
  let c := 2 * Real.pi * |(n : ℝ)|
  have hc : 0 < c := mul_pos (by positivity) (abs_pos.mpr (by exact_mod_cast hn))
  have hcsq : (c : ℂ) ^ 2 = (2 * ↑Real.pi * (n : ℂ)) ^ 2 := by
    exact_mod_cast (show c ^ 2 = (2 * Real.pi * (n : ℝ)) ^ 2 by simp only [c, mul_pow, sq_abs])
  let f (y : ℝ) := orbitFourier (F y) n
  let g (y : ℝ) := orbitFourier (Fy y) n
  have hFyC (y : ℝ) : Continuous (Fy y) := hFy.comp (continuous_const.prodMk continuous_id)
  have hfirst (y : ℝ) : HasDerivAt f (g y) y := orbitFourier_parameter_hasDerivAt F Fy n y hF hFy hDy
  have h' (y : ℝ) : HasDerivAt g (orbitFourier (Fyy y) n) y :=
    orbitFourier_parameter_hasDerivAt Fy Fyy n y hFyC hFyy hDyy
  have hsecond (y : ℝ) (hy : 0 < y) :
      HasDerivAt g (((c : ℂ) ^ 2 - (1 / 4 + (r : ℂ) ^ 2) / (y : ℂ) ^ 2) * f y) y := by
    rw [hcsq, ← orbitFourier_laplacian hy _ n (hDx y hy) (hDxx y hy) (hCxx y hy)
      (hper y hy) (hper' y hy) (hPDE y hy)]
    exact h' y
  have hfC : Continuous f := continuous_iff_continuousAt.mpr fun y => (hfirst y).continuousAt
  have hgC : Continuous g := continuous_iff_continuousAt.mpr fun y => (h' y).continuousAt
  let A : ℂ := (n : ℂ) * (2 * ↑Real.pi * Complex.I)
  have hA : A ≠ 0 := mul_ne_zero (by exact_mod_cast hn)
    (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  have hfInt : IntegrableOn (fun y => ‖f y‖ ^ 2) (Ioi 1) := by
    refine (hEx.const_mul (‖A‖ ^ 2)⁻¹).mono' (hfC.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hy
    have hy₀ : 0 < y := zero_lt_one.trans hy
    have hCx : Continuous (Fx y) := continuous_iff_continuousAt.mpr fun x => (hDxx y hy₀ x).continuousAt
    have hFourier : orbitFourier (Fx y) n = A * f y :=
      orbitFourier_horizontal_deriv (hDx y hy₀) hCx (hper y hy₀) n
    have hb := orbitFourier_norm_sq_le hCx n
    rw [hFourier, norm_mul, mul_pow] at hb
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (le_inv_mul_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hA))).mpr (by simpa only [mul_comm] using hb)
  have hgInt : IntegrableOn (fun y => ‖g y‖ ^ 2) (Ioi 1) := by
    refine hEy.mono' (hgC.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards with y
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using orbitFourier_norm_sq_le (hFyC y) n
  exact exists_eq_smul_maassWhittaker_of_finite_mode_energy r hc (fun y _ => hfirst y) hsecond hfInt hgInt

end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassExceptionalMaassMode

-/
section
open Filter MeasureTheory Set
open scoped Topology

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

private def realOrderBesselKernel (σ : ℝ) (j : ℕ) (x t : ℝ) : ℝ :=
  (-Real.cosh t) ^ j * Real.exp (-x * Real.cosh t) * Real.cosh (σ * t)

 
 
def realOrderBesselKDerivative (σ : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), realOrderBesselKernel σ j x t

private theorem cosh_mul_le_cosh {σ : ℝ} (hσ : |σ| ≤ 1) (t : ℝ) :
    Real.cosh (σ * t) ≤ Real.cosh t := by
  apply Real.cosh_le_cosh.mpr
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hσ

private theorem abs_sinh_le_cosh (t : ℝ) : |Real.sinh t| ≤ Real.cosh t := by
  have hs := Real.cosh_sq_sub_sinh_sq t
  rw [← sq_abs (Real.sinh t)] at hs
  by_contra! h
  exact (not_lt_of_ge (show |Real.sinh t| ^ 2 ≤ Real.cosh t ^ 2 by linarith))
    (pow_lt_pow_left₀ h (Real.cosh_pos t).le (by norm_num))

private theorem norm_realOrderBesselKernel_le {σ : ℝ} (hσ : |σ| ≤ 1) (j : ℕ) (x t : ℝ) :
    ‖realOrderBesselKernel σ j x t‖ ≤ Real.cosh t ^ (j + 1) * Real.exp (-x * Real.cosh t) := by
  simp only [realOrderBesselKernel, norm_mul, norm_pow, norm_neg,
    Real.norm_of_nonneg (Real.cosh_pos _).le, Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc
    _ ≤ Real.cosh t ^ j * Real.exp (-x * Real.cosh t) * Real.cosh t :=
      mul_le_mul_of_nonneg_left (cosh_mul_le_cosh hσ t) (by positivity)
    _ = _ := by rw [pow_succ]; ring

private theorem integrable_realOrderBesselKernel {σ : ℝ} (hσ : |σ| ≤ 1)
    (j : ℕ) {x : ℝ} (hx : 0 < x) :
    Integrable (realOrderBesselKernel σ j x) := by
  have hm : Continuous (realOrderBesselKernel σ j x) := by
    unfold realOrderBesselKernel
    fun_prop
  exact (integrable_cosh_pow_exp_neg_mul_cosh (j + 1) hx).mono' hm.aestronglyMeasurable
    (Eventually.of_forall (norm_realOrderBesselKernel_le hσ j x))

  
theorem realOrderBesselK_lower_rpow {σ A x : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hA : 1 ≤ A) (hx : 0 < x) (hxA : x ≤ A) :
    (Real.exp (-(A * Real.exp 1)) / 2) * x ^ (-σ) ≤ realOrderBesselKDerivative σ 0 x := by
  let H := max 0 (Real.log x⁻¹)
  let S := Ioc H (H + 1)
  let f := realOrderBesselKernel σ 0 x
  let L := (Real.exp (-(A * Real.exp 1)) / 2) * x ^ (-σ)
  have hH : 0 ≤ H := le_max_left _ _
  have hS : S ⊆ Ioi (0 : ℝ) := fun _ ht => hH.trans_lt ht.1
  have hBound : x * Real.exp H ≤ A := by
    dsimp only [H]
    rcases le_total 0 (Real.log x⁻¹) with h | h
    · rw [max_eq_right h, Real.exp_log (inv_pos.mpr hx), mul_inv_cancel₀ hx.ne']
      exact hA
    · rw [max_eq_left h, Real.exp_zero, mul_one]
      exact hxA
  have hPoint (t : ℝ) (ht : t ∈ S) : L ≤ f t := by
    have ht₀ : 0 < t := hS ht
    have hC : Real.cosh t ≤ Real.exp t := by
      rw [Real.cosh_eq]
      linarith [Real.exp_le_exp.mpr (neg_le_self ht₀.le)]
    have hXC : x * Real.cosh t ≤ A * Real.exp 1 := by
      calc
        _ ≤ x * Real.exp (H + 1) := mul_le_mul_of_nonneg_left (hC.trans (Real.exp_le_exp.mpr ht.2)) hx.le
        _ = (x * Real.exp H) * Real.exp 1 := by rw [Real.exp_add, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right hBound (Real.exp_pos _).le
    have hPow : x ^ (-σ) ≤ Real.exp (σ * t) := by
      have htH : -Real.log x ≤ t := by
        rw [← Real.log_inv]
        exact (le_max_right 0 (Real.log x⁻¹)).trans ht.1.le
      rw [Real.rpow_def_of_pos hx]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left htH hσ₀
      linarith only [h]
    have hCos : x ^ (-σ) / 2 ≤ Real.cosh (σ * t) := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-(σ * t))]
    simp only [L, f, realOrderBesselKernel, pow_zero, one_mul]
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hCos (by positivity) (Real.exp_pos _).le
  have hσ : |σ| ≤ 1 := by rwa [abs_of_nonneg hσ₀]
  have hf := integrable_realOrderBesselKernel hσ 0 hx
  have hL : (∫ t in S, L) = L := by
    rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc]
    simp
  change L ≤ realOrderBesselKDerivative σ 0 x
  rw [← hL, realOrderBesselKDerivative]
  exact (integral_mono_ae (integrable_const L) hf.integrableOn
    ((ae_restrict_mem measurableSet_Ioc).mono hPoint)).trans (setIntegral_mono_set hf.integrableOn
      (Eventually.of_forall fun t => by simp only [realOrderBesselKernel, pow_zero, one_mul]; positivity)
      (Eventually.of_forall fun _ ht => hS ht))

theorem realOrderBesselKDerivative_hasDerivAt {σ : ℝ} (hσ : |σ| ≤ 1) (j : ℕ) {x : ℝ}
    (hx : 0 < x) :
    HasDerivAt (realOrderBesselKDerivative σ j) (realOrderBesselKDerivative σ (j + 1) x) x := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F := realOrderBesselKernel σ
  let S := Ioi (x / 2)
  have hm (m : ℕ) (y : ℝ) : Measurable (F m y) := by
    change Measurable (fun t => (-Real.cosh t) ^ m * Real.exp (-y * Real.cosh t) * Real.cosh (σ * t))
    fun_prop
  have hd (y t : ℝ) : HasDerivAt (fun y => F j y t) (F (j + 1) y t) y := by
    have h := (((hasDerivAt_id y).mul_const (-Real.cosh t)).exp.const_mul ((-Real.cosh t) ^ j)).mul_const
      (Real.cosh (σ * t))
    convert h using 1 <;> simp [F, realOrderBesselKernel, neg_mul, mul_neg, pow_succ, mul_assoc,
      mul_left_comm, mul_comm]
  have hb (t y : ℝ) (hy : y ∈ S) :
      ‖F (j + 1) y t‖ ≤ Real.cosh t ^ (j + 2) * Real.exp (-(x / 2) * Real.cosh t) := by
    apply (norm_realOrderBesselKernel_le hσ (j + 1) y t).trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    exact mul_le_mul_of_nonneg_right (neg_le_neg (show x / 2 ≤ y from hy.le)) (Real.cosh_pos t).le
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (show S ∈ 𝓝 x from Ioi_mem_nhds (by linarith))
    (Eventually.of_forall (fun y => (hm j y).aestronglyMeasurable))
    (integrable_realOrderBesselKernel hσ j hx).integrableOn
    (hm (j + 1) x).aestronglyMeasurable (Eventually.of_forall hb)
    (integrable_cosh_pow_exp_neg_mul_cosh (j + 2) (show 0 < x / 2 by positivity)).integrableOn
    (Eventually.of_forall (fun t y _ => hd y t))).2

theorem realOrderBesselK_pos {σ : ℝ} (hσ : |σ| ≤ 1) {x : ℝ} (hx : 0 < x) :
    0 < realOrderBesselKDerivative σ 0 x := by
  have hpos (t : ℝ) : 0 < realOrderBesselKernel σ 0 x t := by
    simp only [realOrderBesselKernel, pow_zero, one_mul]
    positivity
  refine (integral_pos_iff_support_of_nonneg (fun t => (hpos t).le)
    (integrable_realOrderBesselKernel hσ 0 hx).integrableOn).2 ?_
  have hs : Function.support (realOrderBesselKernel σ 0 x) = univ := by
    ext t
    simp [(hpos t).ne']
  rw [hs]
  simp

private theorem tendsto_cosh_atTop : Tendsto Real.cosh atTop atTop := by
  refine tendsto_atTop.2 (fun b => ?_)
  filter_upwards [tendsto_atTop.1 Real.tendsto_exp_atTop (2 * b)] with t ht
  rw [Real.cosh_eq]
  linarith [Real.exp_nonneg (-t)]

  
theorem realOrderBesselK_equation {σ : ℝ} (hσ : |σ| ≤ 1) {x : ℝ} (hx : 0 < x) :
    x ^ 2 * realOrderBesselKDerivative σ 2 x + x * realOrderBesselKDerivative σ 1 x -
      (σ ^ 2 + x ^ 2) * realOrderBesselKDerivative σ 0 x = 0 := by
  let E (t : ℝ) := Real.exp (-x * Real.cosh t)
  let F (j : ℕ) (t : ℝ) := realOrderBesselKernel σ j x t
  let G (t : ℝ) := E t * (-x * Real.sinh t * Real.cosh (σ * t) - σ * Real.sinh (σ * t))
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hF (j : ℕ) : Integrable (F j) μ := (integrable_realOrderBesselKernel hσ j hx).integrableOn
  have hG (t : ℝ) : HasDerivAt G (x ^ 2 * F 2 t + x * F 1 t - (σ ^ 2 + x ^ 2) * F 0 t) t := by
    have hE := ((Real.hasDerivAt_cosh t).const_mul (-x)).exp
    have harg := (hasDerivAt_id t).const_mul σ
    have hs := (Real.hasDerivAt_sinh t).const_mul (-x)
    have hpoly := (hs.mul harg.cosh).sub (harg.sinh.const_mul σ)
    convert hE.mul hpoly using 1
    · funext u
      simp [G, E, Pi.mul_apply]
    · simp [F, realOrderBesselKernel, pow_two, neg_mul, mul_neg]
      linear_combination
        (x ^ 2 * Real.exp (-(x * Real.cosh t)) * Real.cosh (σ * t)) * (Real.cosh_sq_sub_sinh_sq t)
  have hGnorm (t : ℝ) : ‖G t‖ ≤ (x + |σ|) * (Real.cosh t ^ 2 * E t) := by
    have hc := cosh_mul_le_cosh hσ t
    have hs := abs_sinh_le_cosh t
    have hsσ := (abs_sinh_le_cosh (σ * t)).trans hc
    have hcsq : Real.cosh t ≤ Real.cosh t ^ 2 := le_self_pow₀ (Real.one_le_cosh t) (by norm_num)
    dsimp only [G]
    rw [norm_mul, show ‖E t‖ = E t from Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_nonneg _)).trans ?_
    simp only [norm_mul, Real.norm_eq_abs, abs_neg, abs_of_pos hx, abs_of_nonneg (Real.cosh_pos _).le]
    have hterm : x * |Real.sinh t| * Real.cosh (σ * t) ≤ x * Real.cosh t ^ 2 := by
      rw [pow_two, ← mul_assoc]
      gcongr
    have hterm' : |σ| * |Real.sinh (σ * t)| ≤ |σ| * Real.cosh t ^ 2 :=
      mul_le_mul_of_nonneg_left (hsσ.trans hcsq) (abs_nonneg _)
    exact (mul_le_mul_of_nonneg_left (add_le_add hterm hterm') (Real.exp_nonneg _)).trans_eq (by ring)
  have hzero : Tendsto G atTop (𝓝 0) := by
    apply squeeze_zero_norm hGnorm
    have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 x hx).comp tendsto_cosh_atTop).const_mul
      (x + |σ|)
    simpa only [Function.comp_def, Real.rpow_two, E, mul_zero] using ht
  have hA : Integrable (fun t => x ^ 2 * F 2 t) μ := (hF 2).const_mul _
  have hB : Integrable (fun t => x * F 1 t) μ := (hF 1).const_mul _
  have hC : Integrable (fun t => (σ ^ 2 + x ^ 2) * F 0 t) μ := (hF 0).const_mul _
  have hInt : IntegrableOn (fun t => x ^ 2 * F 2 t + x * F 1 t - (σ ^ 2 + x ^ 2) * F 0 t) (Ioi 0) :=
    (hA.add hB).sub hC
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hG t) hInt hzero
  rw [show G 0 = 0 by simp [G], sub_zero] at h
  have hsplit : (∫ t, x ^ 2 * F 2 t + x * F 1 t - (σ ^ 2 + x ^ 2) * F 0 t ∂μ) =
      (∫ t, x ^ 2 * F 2 t + x * F 1 t ∂μ) - (∫ t, (σ ^ 2 + x ^ 2) * F 0 t ∂μ) := by
    simpa only [Pi.add_apply] using integral_sub (hA.add hB) hC
  change (∫ t, x ^ 2 * F 2 t + x * F 1 t - (σ ^ 2 + x ^ 2) * F 0 t ∂μ) = 0 at h
  rw [hsplit, integral_add hA hB] at h
  simpa only [integral_const_mul, F, μ, realOrderBesselKDerivative] using h

 
 
theorem norm_realOrderBesselKDerivative_le_exp {σ : ℝ} (hσ : |σ| ≤ 1) (j : ℕ) {x : ℝ}
    (hx : 1 ≤ x) :
    ‖realOrderBesselKDerivative σ j x‖ ≤
      Real.exp 1 * (∫ t in Ioi (0 : ℝ), Real.cosh t ^ (j + 1) * Real.exp (-Real.cosh t)) *
        Real.exp (-x) := by
  let G (t : ℝ) := Real.cosh t ^ (j + 1) * Real.exp (-Real.cosh t)
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hG : Integrable G μ := by
    change IntegrableOn G (Ioi (0 : ℝ))
    simpa only [G, neg_mul, one_mul] using
      (integrable_cosh_pow_exp_neg_mul_cosh (j + 1) (show (0 : ℝ) < 1 by norm_num)).integrableOn
  have h (t : ℝ) : ‖realOrderBesselKernel σ j x t‖ ≤ Real.exp (1 - x) * G t := by
    refine (norm_realOrderBesselKernel_le hσ j x t).trans ?_
    rw [show Real.exp (1 - x) * G t = Real.cosh t ^ (j + 1) *
      Real.exp (1 - x - Real.cosh t) by simp only [G, sub_eq_add_neg, Real.exp_add]; ring]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
    nlinarith only [mul_nonneg (sub_nonneg.mpr (Real.one_le_cosh t)) (sub_nonneg.mpr hx)]
  have hInt : Integrable (realOrderBesselKernel σ j x) μ :=
    (integrable_realOrderBesselKernel hσ j (zero_lt_one.trans_le hx)).integrableOn
  calc
    ‖realOrderBesselKDerivative σ j x‖ = ‖∫ t, realOrderBesselKernel σ j x t ∂μ‖ := rfl
    _ ≤ ∫ t, ‖realOrderBesselKernel σ j x t‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, Real.exp (1 - x) * G t ∂μ := integral_mono hInt.norm (hG.const_mul _) h
    _ = _ := by simp only [integral_const_mul, sub_eq_add_neg, Real.exp_add, G, μ]; ring

theorem tendsto_rpow_mul_realOrderBesselKDerivative {σ : ℝ} (hσ : |σ| ≤ 1) (s : ℝ) (j : ℕ) :
    Tendsto (fun x : ℝ => x ^ s * realOrderBesselKDerivative σ j x) atTop (𝓝 0) := by
  let C := Real.exp 1 * (∫ t in Ioi (0 : ℝ), Real.cosh t ^ (j + 1) * Real.exp (-Real.cosh t))
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s 1 (by norm_num)).const_mul C
  apply squeeze_zero_norm' (a := fun x : ℝ => C * (x ^ s * Real.exp (-x)))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hp := Real.rpow_nonneg (show 0 ≤ x by linarith) s
    rw [norm_mul, Real.norm_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_left (norm_realOrderBesselKDerivative_le_exp hσ j hx) hp).trans_eq (by
      dsimp only [C]
      ring)
  · simpa only [neg_mul, one_mul, mul_zero] using h

def exceptionalMaassWhittaker (σ c y : ℝ) : ℝ :=
  Real.sqrt y * realOrderBesselKDerivative σ 0 (c * y)

def exceptionalMaassWhittakerDeriv (σ c y : ℝ) : ℝ :=
  (2 * Real.sqrt y)⁻¹ * realOrderBesselKDerivative σ 0 (c * y) +
    Real.sqrt y * (c * realOrderBesselKDerivative σ 1 (c * y))

theorem exceptionalMaassWhittaker_zero_order (c y : ℝ) :
    exceptionalMaassWhittaker 0 c y = maassWhittaker 0 c y := by
  simp [exceptionalMaassWhittaker, maassWhittaker, realOrderBesselKDerivative,
    maassBesselKDerivative, realOrderBesselKernel]

theorem exceptionalMaassWhittaker_hasDerivAt {σ : ℝ} (hσ : |σ| ≤ 1) {c y : ℝ}
    (hc : 0 < c) (hy : 0 < y) :
    HasDerivAt (exceptionalMaassWhittaker σ c) (exceptionalMaassWhittakerDeriv σ c y) y := by
  have hlin : HasDerivAt (fun y => c * y) c y := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id y).const_mul c
  have hK := (realOrderBesselKDerivative_hasDerivAt hσ 0 (mul_pos hc hy)).comp y hlin
  have h := (Real.hasDerivAt_sqrt hy.ne').mul hK
  convert h using 1 <;> first | rfl | simp [exceptionalMaassWhittakerDeriv, one_div, mul_comm c]

theorem exceptionalMaassWhittakerDeriv_hasDerivAt {σ : ℝ} (hσ : |σ| ≤ 1) {c y : ℝ}
    (hc : 0 < c) (hy : 0 < y) :
    HasDerivAt (exceptionalMaassWhittakerDeriv σ c)
      ((c ^ 2 - (1 / 4 - σ ^ 2) / y ^ 2) * exceptionalMaassWhittaker σ c y) y := by
  have hlin : HasDerivAt (fun y => c * y) c y := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id y).const_mul c
  have hK₀ := (realOrderBesselKDerivative_hasDerivAt hσ 0 (mul_pos hc hy)).comp y hlin
  have hK₁ := (realOrderBesselKDerivative_hasDerivAt hσ 1 (mul_pos hc hy)).comp y hlin
  have hS := Real.hasDerivAt_sqrt hy.ne'
  have hsn : Real.sqrt y ≠ 0 := (Real.sqrt_pos.2 hy).ne'
  have hInv := (hS.const_mul (2 : ℝ)).inv (mul_ne_zero (by norm_num) hsn)
  have hDer := (hInv.mul hK₀).add (hS.mul (hK₁.const_mul c))
  convert hDer using 1
  · rfl
  symm
  let K₀ := realOrderBesselKDerivative σ 0 (c * y)
  let K₁ := realOrderBesselKDerivative σ 1 (c * y)
  let K₂ := realOrderBesselKDerivative σ 2 (c * y)
  have hKode : c ^ 2 * K₂ = (c ^ 2 + σ ^ 2 / y ^ 2) * K₀ - c / y * K₁ := by
    apply (mul_left_cancel₀ (pow_ne_zero 2 hy.ne'))
    field_simp [hy.ne']
    linear_combination realOrderBesselK_equation hσ (mul_pos hc hy)
  change -(2 * (1 / (2 * Real.sqrt y))) / (2 * Real.sqrt y) ^ 2 * K₀ +
      (2 * Real.sqrt y)⁻¹ * (K₁ * c) +
      ((1 / (2 * Real.sqrt y)) * (c * K₁) + Real.sqrt y * (c * (K₂ * c))) =
    (c ^ 2 - (1 / 4 - σ ^ 2) / y ^ 2) * (Real.sqrt y * K₀)
  rw [show c * (K₂ * c) = c ^ 2 * K₂ by ring, hKode]
  rw [← Real.sq_sqrt hy.le]
  simp only [Real.sqrt_sq (Real.sqrt_nonneg y)]
  field_simp [hsn]
  ring

theorem exceptionalMaassWhittaker_ode {σ : ℝ} (hσ : |σ| ≤ 1) {c y : ℝ}
    (hc : 0 < c) (hy : 0 < y) :
    deriv (deriv (exceptionalMaassWhittaker σ c)) y =
      (c ^ 2 - (1 / 4 - σ ^ 2) / y ^ 2) * exceptionalMaassWhittaker σ c y := by
  have hEq : deriv (exceptionalMaassWhittaker σ c) =ᶠ[𝓝 y] exceptionalMaassWhittakerDeriv σ c := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    exact (exceptionalMaassWhittaker_hasDerivAt hσ hc ht).deriv
  exact hEq.deriv_eq.trans (exceptionalMaassWhittakerDeriv_hasDerivAt hσ hc hy).deriv

theorem exceptionalMaassWhittaker_pos {σ : ℝ} (hσ : |σ| ≤ 1) {c y : ℝ}
    (hc : 0 < c) (hy : 0 < y) : 0 < exceptionalMaassWhittaker σ c y :=
  mul_pos (Real.sqrt_pos.mpr hy) (realOrderBesselK_pos hσ (mul_pos hc hy))

theorem tendsto_exceptionalMaassWhittaker {σ : ℝ} (hσ : |σ| ≤ 1) {c : ℝ} (hc : 0 < c) :
    Tendsto (exceptionalMaassWhittaker σ c) atTop (𝓝 0) := by
  have hC : Tendsto (fun x : ℝ => c * x) atTop atTop := (tendsto_const_mul_atTop_of_pos hc).mpr tendsto_id
  have h := ((tendsto_rpow_mul_realOrderBesselKDerivative hσ (1 / 2) 0).comp hC).const_mul (Real.sqrt c)⁻¹
  apply (show Tendsto _ atTop (𝓝 (0 : ℝ)) from by simpa only [mul_zero] using h).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y _
  simp only [Function.comp_def, exceptionalMaassWhittaker, ← Real.sqrt_eq_rpow, Real.sqrt_mul hc.le,
    ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hc).ne', one_mul]

theorem tendsto_exceptionalMaassWhittakerDeriv {σ : ℝ} (hσ : |σ| ≤ 1) {c : ℝ} (hc : 0 < c) :
    Tendsto (exceptionalMaassWhittakerDeriv σ c) atTop (𝓝 0) := by
  have hC : Tendsto (fun x : ℝ => c * x) atTop atTop := (tendsto_const_mul_atTop_of_pos hc).mpr tendsto_id
  have h₀ := (tendsto_rpow_mul_realOrderBesselKDerivative hσ 0 0).comp hC
  have hsinv := Real.tendsto_sqrt_atTop.inv_tendsto_atTop
  have h₁ := ((tendsto_rpow_mul_realOrderBesselKDerivative hσ (1 / 2) 1).comp hC).const_mul
    (c * (Real.sqrt c)⁻¹)
  have h := ((hsinv.const_mul (2 : ℝ)⁻¹).mul h₀).add h₁
  apply (show Tendsto _ atTop (𝓝 (0 : ℝ)) from by norm_num at h ⊢; exact h).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  simp only [exceptionalMaassWhittakerDeriv, ← Real.sqrt_eq_rpow, Real.sqrt_mul hc.le]
  have hsn : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  rw [show c * (Real.sqrt c)⁻¹ * (Real.sqrt c * Real.sqrt y * realOrderBesselKDerivative σ 1 (c * y)) =
    c * (Real.sqrt y * realOrderBesselKDerivative σ 1 (c * y)) by
      rw [← mul_assoc (c * (Real.sqrt c)⁻¹), mul_assoc c, ← mul_assoc (Real.sqrt c)⁻¹,
        inv_mul_cancel₀ hsn, one_mul, mul_assoc]]
  field_simp [(Real.sqrt_pos.mpr hy).ne']

 
 
theorem exists_eq_mul_exceptionalMaassWhittaker_of_decay {f f' : ℝ → ℂ} {σ c : ℝ}
    (hσ : |σ| ≤ 1) (hc : 0 < c)
    (hf : ∀ y > 0, HasDerivAt f (f' y) y)
    (hf' : ∀ (y : ℝ), 0 < y →
      HasDerivAt f' (((c : ℂ) ^ 2 - (1 / 4 - (σ : ℂ) ^ 2) / (y : ℂ) ^ 2) * f y) y)
    (hzero : Tendsto f atTop (𝓝 0)) (hzero' : Tendsto f' atTop (𝓝 0)) :
    ∃ ρ : ℂ, ∀ y > 0, f y = ρ * (exceptionalMaassWhittaker σ c y : ℂ) := by
  let g (y : ℝ) : ℂ := exceptionalMaassWhittaker σ c y
  let g' (y : ℝ) : ℂ := exceptionalMaassWhittakerDeriv σ c y
  let q (y : ℝ) : ℂ := (c : ℂ) ^ 2 - (1 / 4 - (σ : ℂ) ^ 2) / (y : ℂ) ^ 2
  have hg (y : ℝ) (hy : 0 < y) : HasDerivAt g (g' y) y :=
    (exceptionalMaassWhittaker_hasDerivAt hσ hc hy).ofReal_comp
  have hg' (y : ℝ) (hy : 0 < y) : HasDerivAt g' (q y * g y) y := by
    simpa only [q, g, g', Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
        (exceptionalMaassWhittakerDeriv_hasDerivAt hσ hc hy).ofReal_comp
  have hlim : Tendsto g atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero, Function.comp_def, g] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_exceptionalMaassWhittaker hσ hc)
  have hlim' : Tendsto g' atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero, Function.comp_def, g'] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_exceptionalMaassWhittakerDeriv hσ hc)
  have hne (y : ℝ) (hy : 0 < y) : g y ≠ 0 := by
    dsimp only [g]
    exact_mod_cast (exceptionalMaassWhittaker_pos hσ hc hy).ne'
  have hD (y : ℝ) (hy : 0 < y) : HasDerivAt (fun y => f y / g y) 0 y := by
    have hw := wronskian_eq_zero_of_decay hf hg hf' hg' hzero hzero' hlim hlim' hy
    have he : f' y * g y - f y * g' y = 0 :=
      sub_eq_zero.mpr ((sub_eq_zero.mp hw).symm)
    change HasDerivAt (f / g) 0 y
    simpa only [he, zero_div] using (hf y hy).div (hg y hy) (hne y hy)
  refine ⟨f 1 / g 1, fun y hy => ?_⟩
  have hconst : f y / g y = f 1 / g 1 :=
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
      (fun y hy => (hD y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hD y hy).deriv) hy (mem_Ioi.mpr (zero_lt_one : (0 : ℝ) < 1))
  exact (div_eq_iff (hne y hy)).mp hconst

  
theorem exists_eq_mul_exceptionalMaassWhittaker_of_finite_mode_energy {f f' : ℝ → ℂ} {σ c : ℝ}
    (hσ : |σ| ≤ 1) (hc : 0 < c)
    (hf : ∀ y > 0, HasDerivAt f (f' y) y)
    (hf' : ∀ (y : ℝ), 0 < y →
      HasDerivAt f' (((c : ℂ) ^ 2 - (1 / 4 - (σ : ℂ) ^ 2) / (y : ℂ) ^ 2) * f y) y)
    (hF : IntegrableOn (fun y => ‖f y‖ ^ 2) (Ioi 1))
    (hF' : IntegrableOn (fun y => ‖f' y‖ ^ 2) (Ioi 1)) :
    ∃ ρ : ℂ, ∀ y > 0, f y = ρ * (exceptionalMaassWhittaker σ c y : ℂ) := by
  let lam : ℂ := 1 / 4 - (σ : ℂ) ^ 2
  let q (y : ℝ) : ℂ := (c : ℂ) ^ 2 - lam / (y : ℂ) ^ 2
  let f'' (y : ℝ) := q y * f y
  have hfC : ContinuousOn f (Ioi 1) := fun y hy => (hf y (zero_lt_one.trans hy)).continuousAt.continuousWithinAt
  have hf'C : ContinuousOn f' (Ioi 1) := fun y hy =>
    (hf' y (zero_lt_one.trans hy)).continuousAt.continuousWithinAt
  have hqC : ContinuousOn q (Ioi 1) := by
    apply continuousOn_const.sub (continuousOn_const.div (Complex.continuous_ofReal.continuousOn.pow 2) _)
    intro y hy
    exact pow_ne_zero 2 (by exact_mod_cast (show 0 < y from zero_lt_one.trans hy).ne')
  have hf''C : ContinuousOn f'' (Ioi 1) := hqC.mul hfC
  let B := ‖(c : ℂ) ^ 2‖ + ‖lam‖
  have hQ (y : ℝ) (hy : y ∈ Ioi 1) : ‖q y‖ ≤ B := by
    refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ y from (zero_lt_one.trans hy).le)]
    exact div_le_self (norm_nonneg _) (one_le_pow₀ (show 1 ≤ y from hy.le))
  have hF'' : IntegrableOn (fun y => ‖f'' y‖ ^ 2) (Ioi 1) := by
    refine (hF.const_mul (B ^ 2)).mono' ((hf''C.norm.pow 2).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hy
    dsimp only [f'']
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hQ y hy) 2) (sq_nonneg _)
  exact exists_eq_mul_exceptionalMaassWhittaker_of_decay hσ hc hf hf'
    (tendsto_zero_of_integrableOn_norm_sq_deriv (fun y hy => hf y (zero_lt_one.trans hy)) hF hF' hfC hf'C)
    (tendsto_zero_of_integrableOn_norm_sq_deriv (fun y hy => hf' y (zero_lt_one.trans hy)) hF' hF'' hf'C hf''C)

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspMaassFourier

-/
section
open Complex Filter MeasureTheory Set
open scoped InnerProductSpace Interval Topology UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

private theorem cuspCoordinate_hasDerivAt_re (x y : ℝ) : HasDerivAt (fun t => (⟨t, y⟩ : ℂ)) 1 x := by
  have hd : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt (x := x)
  convert hd.add_const ((y : ℂ) * I) using 1
  funext t
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

private theorem cuspCoordinate_hasDerivAt_im (x y : ℝ) : HasDerivAt (fun t => (⟨x, t⟩ : ℂ)) I y := by
  have hd : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt (x := y)
  convert ((hd.mul_const I).const_add (x : ℂ)) using 1
  · funext t
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  · simp

theorem gamma0_unit_periodic (N : ℕ) {F : ℍ → ℂ}
    (hF : ∀ (g : Gamma0Perm N) z, F (g • z) = F z) {y : ℝ} (hy : 0 < y) :
    Function.Periodic (fun x : ℝ => F (upperFromCoordinates (x, y))) 1 := by
  intro x
  have hT : gamma0Translation N • upperFromCoordinates (x, y) = upperFromCoordinates (x + 1, y) := by
    change modularPerm ModularGroup.T • upperFromCoordinates (x, y) = _
    rw [modularPerm_smul, ← zpow_one ModularGroup.T]
    have hxy (u : ℝ) : upperFromCoordinates (u, y) = ⟨⟨u, y⟩, hy⟩ :=
      UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨u, y⟩) hy
    rw [hxy, hxy]
    apply UpperHalfPlane.ext_re_im
    · rw [ModularGroup.re_T_zpow_smul]
      simp
    · rw [ModularGroup.im_T_zpow_smul]
      rfl
  exact (congrArg F hT).symm.trans (hF (gamma0Translation N) _)

set_option maxHeartbeats 1400000 in
  
theorem CuspMaassRepresentative.orbitFourier_eigenODE {N : ℕ} {eigenvalue : ℂ} {u : cuspMassSubmodule N}
    (f : CuspMaassRepresentative N eigenvalue u) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    let A (t : ℝ) := orbitFourier (fun x : ℝ => f.value (upperFromCoordinates (x, t))) n
    HasDerivAt (deriv A) ((((2 * ↑Real.pi * (n : ℂ)) ^ 2) - eigenvalue / (y : ℂ) ^ 2) * A y) y := by
  let G := f.value ∘ UpperHalfPlane.ofComplex
  let X (v z : ℂ) := fderiv ℝ G z v
  let X₂ (v z : ℂ) := fderiv ℝ (X v) z v
  let U : Set ℂ := {z | 0 < z.im}
  let S : Set (ℝ × ℝ) := {p | 0 < p.1}
  let Z (t x : ℝ) : ℂ := ⟨x, t⟩
  let F (t x : ℝ) := G (Z t x)
  let Fx (t x : ℝ) := X 1 (Z t x)
  let Fy (t x : ℝ) := X I (Z t x)
  let Fxx (t x : ℝ) := X₂ 1 (Z t x)
  let Fyy (t x : ℝ) := X₂ I (Z t x)
  let A (t : ℝ) := orbitFourier (F t) n
  have hOpen : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hZ : Continuous (Function.uncurry Z) :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_snd.prodMk continuous_fst)
  have hZmap : MapsTo (Function.uncurry Z) S U := fun _ hp => hp
  have hG : ContDiffOn ℝ 2 G U := f.contDiff_chart
  have hX (v : ℂ) : ContDiffOn ℝ 1 (X v) U :=
    (hG.fderiv_of_isOpen hOpen (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).clm_apply contDiffOn_const
  have hX₂ (v : ℂ) : ContinuousOn (X₂ v) U :=
    ((hX v).fderiv_of_isOpen hOpen (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)).continuousOn.clm_apply continuousOn_const
  have hFy : ContinuousOn (Function.uncurry Fy) S := (hX I).continuousOn.comp hZ.continuousOn hZmap
  have hFyy : ContinuousOn (Function.uncurry Fyy) S := (hX₂ I).comp hZ.continuousOn hZmap
  have hCx (t : ℝ) (ht : 0 < t) : Continuous (F t) := f.smooth.continuous.comp (continuous_horocycle ht)
  have hSlice {J : ℝ → ℝ → ℂ} (hJ : ContinuousOn (Function.uncurry J) S) (t : ℝ) (ht : 0 < t) : Continuous (J t) := by
    have hPair : Continuous (fun x : ℝ => (t, x)) := continuous_const.prodMk continuous_id
    have hMap : MapsTo (fun x : ℝ => (t, x)) univ S := fun _ _ => ht
    have h := hJ.comp hPair.continuousOn hMap
    change ContinuousOn (J t) univ at h
    exact continuousOn_univ.mp h
  have hFxx : ContinuousOn (Function.uncurry Fxx) S := (hX₂ 1).comp hZ.continuousOn hZmap
  have hCxx := hSlice hFxx
  have hCy := hSlice hFy
  have hDy (t : ℝ) (ht : 0 < t) (x : ℝ) : HasDerivAt (F · x) (Fy t x) t :=
    (f.smooth.differentiable (⟨Z t x, ht⟩ : ℍ)).hasFDerivAt.comp_hasDerivAt t (cuspCoordinate_hasDerivAt_im x t)
  have hDyy (t : ℝ) (ht : 0 < t) (x : ℝ) : HasDerivAt (Fy · x) (Fyy t x) t :=
    (f.differentiable_partial (⟨Z t x, ht⟩ : ℍ) I).hasFDerivAt.comp_hasDerivAt t (cuspCoordinate_hasDerivAt_im x t)
  have hDx (t : ℝ) (ht : 0 < t) (x : ℝ) : HasDerivAt (F t) (Fx t x) x :=
    (f.smooth.differentiable (⟨Z t x, ht⟩ : ℍ)).hasFDerivAt.comp_hasDerivAt x (cuspCoordinate_hasDerivAt_re x t)
  have hDxx (t : ℝ) (ht : 0 < t) (x : ℝ) : HasDerivAt (Fx t) (Fxx t x) x := by
    have h : DifferentiableAt ℝ (X 1) (Z t x) := f.differentiable_partial (⟨Z t x, ht⟩ : ℍ) 1
    exact h.hasFDerivAt.comp_hasDerivAt x (cuspCoordinate_hasDerivAt_re x t)
  have hPDE (x : ℝ) : (y : ℂ) ^ 2 * (Fxx y x + Fyy y x) + eigenvalue * F y x = 0 := by
    let z : ℍ := ⟨Z y x, hy⟩
    have hh := f.laplacian z
    have hVal : f.value z = F y x := by
      change f.value z = f.value (UpperHalfPlane.ofComplex (z : ℂ))
      rw [UpperHalfPlane.ofComplex_apply]
    rw [hVal] at hh
    unfold cuspPositiveLaplacianAt at hh
    change (-(y ^ 2) : ℝ) • (Fxx y x + Fyy y x) = eigenvalue • F y x at hh
    simp only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_pow, neg_mul, smul_eq_mul] at hh
    linear_combination -hh
  have hPer : Function.Periodic (F y) 1 := gamma0_unit_periodic N f.smooth.invariant hy
  have hPer' : Fx y 1 = Fx y 0 := by
    have hShift : HasDerivAt (fun t : ℝ => t + 1) 1 0 := (hasDerivAt_id (0 : ℝ)).add_const 1
    have h := (hDx y hy ((0 : ℝ) + 1)).scomp (0 : ℝ) hShift
    have he : (F y ∘ fun t => t + 1) = F y := funext hPer
    rw [he] at h
    simpa only [zero_add, one_smul] using h.deriv.symm.trans (hDx y hy 0).deriv
  have hD₁ : deriv A =ᶠ[𝓝 y] (fun t => orbitFourier (Fy t) n) := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    exact (orbitFourier_parameter_hasDerivAt_of_pos F Fy n ht hCx hFy hDy).deriv
  have hD₂ := orbitFourier_parameter_hasDerivAt_of_pos Fy Fyy n hy hCy hFyy hDyy
  rw [orbitFourier_laplacian hy eigenvalue n (hDx y hy) (hDxx y hy) (hCxx y hy)
    (by simpa only [zero_add] using hPer 0) hPer' hPDE] at hD₂
  exact hD₂.congr_of_eventuallyEq hD₁

private def cuspMaassCoordPartial {N : ℕ} {eigenvalue : ℂ} {u : cuspMassSubmodule N}
    (f : CuspMaassRepresentative N eigenvalue u) (v : ℂ) (y x : ℝ) : ℂ :=
  fderiv ℝ (f.value ∘ UpperHalfPlane.ofComplex) (upperFromCoordinates (x, y) : ℂ) v

private theorem cuspMaassCoordPartial_hasDerivAt_im {N : ℕ} {eigenvalue : ℂ} {u : cuspMassSubmodule N}
    (f : CuspMaassRepresentative N eigenvalue u) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasDerivAt (fun t => f.value (upperFromCoordinates (x, t))) (cuspMaassCoordPartial f I y x) y := by
  have hxy : upperFromCoordinates (x, y) = ⟨⟨x, y⟩, hy⟩ :=
    UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨x, y⟩) hy
  rw [cuspMaassCoordPartial, hxy]
  exact (f.smooth.differentiable (⟨⟨x, y⟩, hy⟩ : ℍ)).hasFDerivAt.comp_hasDerivAt y (cuspCoordinate_hasDerivAt_im x y)

private theorem cuspMaassCoordPartial_continuousOn {N : ℕ} {eigenvalue : ℂ} {u : cuspMassSubmodule N}
    (f : CuspMaassRepresentative N eigenvalue u) (v : ℂ) :
    ContinuousOn (Function.uncurry (cuspMaassCoordPartial f v)) {p : ℝ × ℝ | 0 < p.1} := by
  let Z (p : ℝ × ℝ) : ℂ := ⟨p.2, p.1⟩
  have hZ : Continuous Z := Complex.equivRealProdCLM.symm.continuous.comp (continuous_snd.prodMk continuous_fst)
  have hMap : MapsTo Z {p : ℝ × ℝ | 0 < p.1} UpperHalfPlane.ofComplex.source :=
    fun p hp => ⟨⟨Z p, hp⟩, mem_univ _, rfl⟩
  have hW : ContinuousOn (UpperHalfPlane.ofComplex ∘ Z) {p : ℝ × ℝ | 0 < p.1} :=
    UpperHalfPlane.ofComplex.continuousOn.comp hZ.continuousOn hMap
  exact (f.smooth.continuousFderiv.clm_apply continuous_const).comp_continuousOn hW

private theorem CuspMaassRepresentative.orbitFourier_hasDerivAt {N : ℕ} {eigenvalue : ℂ} {u : cuspMassSubmodule N}
    (f : CuspMaassRepresentative N eigenvalue u) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t => orbitFourier (fun x => f.value (upperFromCoordinates (x, t))) n)
      (orbitFourier (cuspMaassCoordPartial f I y) n) y :=
  orbitFourier_parameter_hasDerivAt_of_pos _ _ n hy
    (fun _ ht => f.smooth.continuous.comp (continuous_horocycle ht))
    (cuspMaassCoordPartial_continuousOn f I) (fun _ ht x => cuspMaassCoordPartial_hasDerivAt_im f ht x)

set_option maxHeartbeats 1100000 in
private theorem CuspMaassRepresentative.orbitFourier_finite_energy {N : ℕ} {eigenvalue : ℂ} {u : cuspMassSubmodule N}
    (f : CuspMaassRepresentative N eigenvalue u) {n : ℤ} (hn : n ≠ 0) :
    let A (t : ℝ) := orbitFourier (fun x => f.value (upperFromCoordinates (x, t))) n
    IntegrableOn (fun t => ‖A t‖ ^ 2) (Ioi 1) ∧ IntegrableOn (fun t => ‖deriv A t‖ ^ 2) (Ioi 1) := by
  let F (y x : ℝ) := f.value (upperFromCoordinates (x, y))
  let A (y : ℝ) := orbitFourier (F y) n
  let C : ℂ := (n : ℂ) * (2 * ↑Real.pi * I)
  have hC : 0 < ‖C‖ ^ 2 := by
    have hC₀ : C ≠ 0 := mul_ne_zero (by exact_mod_cast hn)
      (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
    exact pow_pos (norm_pos_iff.mpr hC₀) _
  have hCx (v : ℂ) (y : ℝ) (hy : 0 < y) : Continuous (cuspMaassCoordPartial f v y) := by
    have hPair : Continuous (fun x : ℝ => (y, x)) := continuous_const.prodMk continuous_id
    have hMap : MapsTo (fun x : ℝ => (y, x)) univ {p : ℝ × ℝ | 0 < p.1} := fun _ _ => hy
    have h := (cuspMaassCoordPartial_continuousOn f v).comp hPair.continuousOn hMap
    change ContinuousOn (cuspMaassCoordPartial f v y) univ at h
    exact continuousOn_univ.mp h
  have hD (y : ℝ) (hy : 0 < y) (x : ℝ) : HasDerivAt (F y) (cuspMaassCoordPartial f 1 y x) x := by
    have hxy : upperFromCoordinates (x, y) = ⟨⟨x, y⟩, hy⟩ :=
      UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨x, y⟩) hy
    rw [cuspMaassCoordPartial, hxy]
    exact (f.smooth.differentiable (⟨⟨x, y⟩, hy⟩ : ℍ)).hasFDerivAt.comp_hasDerivAt x (cuspCoordinate_hasDerivAt_re x y)
  have hE (v : ℂ) (hv : v = 1 ∨ v = I) : IntegrableOn (fun y : ℝ => ∫ x in (0 : ℝ)..1,
      ‖cuspMaassCoordPartial f v y x‖ ^ 2) (Ioi 1) := f.smooth.integrableOn_cusp_partial_energy hv
  have hFirst : ContinuousOn A (Ioi 1) := fun y hy =>
    (f.orbitFourier_hasDerivAt n (zero_lt_one.trans hy)).continuousAt.continuousWithinAt
  have hSecond : ContinuousOn (deriv A) (Ioi 1) := fun y hy =>
    (f.orbitFourier_eigenODE n (zero_lt_one.trans hy)).continuousAt.continuousWithinAt
  constructor
  · refine ((hE 1 (Or.inl rfl)).const_mul (‖C‖ ^ 2)⁻¹).mono'
      ((hFirst.norm.pow 2).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi : MeasurableSet (Ioi (1 : ℝ)))] with y hy
    have hy₀ : 0 < y := zero_lt_one.trans hy
    have hP : F y 1 = F y 0 := by simpa only [zero_add] using gamma0_unit_periodic N f.smooth.invariant hy₀ 0
    have hHx : orbitFourier (cuspMaassCoordPartial f 1 y) n = C * A y :=
      orbitFourier_horizontal_deriv (hD y hy₀) (hCx 1 y hy₀) hP n
    have hb := orbitFourier_norm_sq_le_integral (hCx 1 y hy₀) n
    rw [hHx, norm_mul, mul_pow] at hb
    change |‖A y‖ ^ 2| ≤ (‖C‖ ^ 2)⁻¹ * ∫ x in (0 : ℝ)..1, ‖cuspMaassCoordPartial f 1 y x‖ ^ 2
    rw [abs_of_nonneg (sq_nonneg _), mul_comm, ← div_eq_mul_inv]
    exact (le_div_iff₀ hC).mpr (by simpa only [mul_comm] using hb)
  · refine (hE I (Or.inr rfl)).mono' ((hSecond.norm.pow 2).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi : MeasurableSet (Ioi (1 : ℝ)))] with y hy
    have hy₀ : 0 < y := zero_lt_one.trans hy
    change |‖deriv A y‖ ^ 2| ≤ ∫ x in (0 : ℝ)..1, ‖cuspMaassCoordPartial f I y x‖ ^ 2
    rw [abs_of_nonneg (sq_nonneg _), (f.orbitFourier_hasDerivAt n hy₀).deriv]
    exact orbitFourier_norm_sq_le_integral (hCx I y hy₀) n

private theorem maassMode_scale_sq (n : ℤ) :
    ((2 * Real.pi * |(n : ℝ)| : ℝ) : ℂ) ^ 2 = (2 * ↑Real.pi * (n : ℂ)) ^ 2 := by
  exact_mod_cast (show (2 * Real.pi * |(n : ℝ)|) ^ 2 = (2 * Real.pi * (n : ℝ)) ^ 2 by simp only [mul_pow, sq_abs])

theorem CuspMaassRepresentative.orbitFourier_regular {N : ℕ} {eigenvalue : ℂ} {u : cuspMassSubmodule N}
    (f : CuspMaassRepresentative N eigenvalue u) {n : ℤ} (hn : n ≠ 0) {t : ℝ}
    (ht : eigenvalue = 1 / 4 + (t : ℂ) ^ 2) :
    ∃ ρ : ℂ, ∀ y > 0, orbitFourier (fun x => f.value (upperFromCoordinates (x, y))) n =
      ρ * (maassWhittaker t (2 * Real.pi * |(n : ℝ)|) y : ℂ) := by
  let A (y : ℝ) := orbitFourier (fun x => f.value (upperFromCoordinates (x, y))) n
  have hc : 0 < 2 * Real.pi * |(n : ℝ)| := mul_pos (by positivity) (abs_pos.mpr (by exact_mod_cast hn))
  have hF (y : ℝ) (hy : 0 < y) : HasDerivAt A (deriv A y) y :=
    (f.orbitFourier_hasDerivAt n hy).differentiableAt.hasDerivAt
  have hD (y : ℝ) (hy : 0 < y) := f.orbitFourier_eigenODE n hy
  obtain ⟨hE, hE'⟩ := f.orbitFourier_finite_energy hn
  apply exists_eq_smul_maassWhittaker_of_finite_mode_energy t hc hF _ hE hE'
  intro y hy
  rw [maassMode_scale_sq, ← ht]
  exact hD y hy

theorem CuspMaassRepresentative.orbitFourier_exceptional {N : ℕ} {eigenvalue : ℂ} {u : cuspMassSubmodule N}
    (f : CuspMaassRepresentative N eigenvalue u) {n : ℤ} (hn : n ≠ 0) {σ : ℝ} (hσ : |σ| ≤ 1)
    (hs : eigenvalue = 1 / 4 - (σ : ℂ) ^ 2) :
    ∃ ρ : ℂ, ∀ y > 0, orbitFourier (fun x => f.value (upperFromCoordinates (x, y))) n =
      ρ * (exceptionalMaassWhittaker σ (2 * Real.pi * |(n : ℝ)|) y : ℂ) := by
  let A (y : ℝ) := orbitFourier (fun x => f.value (upperFromCoordinates (x, y))) n
  have hc : 0 < 2 * Real.pi * |(n : ℝ)| := mul_pos (by positivity) (abs_pos.mpr (by exact_mod_cast hn))
  have hF (y : ℝ) (hy : 0 < y) : HasDerivAt A (deriv A y) y :=
    (f.orbitFourier_hasDerivAt n hy).differentiableAt.hasDerivAt
  have hD (y : ℝ) (hy : 0 < y) := f.orbitFourier_eigenODE n hy
  obtain ⟨hE, hE'⟩ := f.orbitFourier_finite_energy hn
  apply exists_eq_mul_exceptionalMaassWhittaker_of_finite_mode_energy hσ hc hF _ hE hE'
  intro y hy
  rw [maassMode_scale_sq, ← hs]
  exact hD y hy

theorem cuspResolvent_eigenvalue_parameters (N : ℕ) {w : ℂ} (hw : w ≠ 0) {u : cuspMassSubmodule N}
    (hu₀ : u ≠ 0) (hu : cuspEnergyResolvent (cuspEnergyEmbedding N) u = w • u) :
    (∃ t : ℝ, w⁻¹ - 1 = 1 / 4 + (t : ℂ) ^ 2) ∨
      (∃ σ : ℝ, 0 ≤ σ ∧ σ ≤ 1 / 2 ∧ w⁻¹ - 1 = 1 / 4 - (σ : ℂ) ^ 2) := by
  obtain ⟨hIm, hRe⟩ := cuspEnergyEmbedding_resolvent_eigenvalue_mem_Ioc N hw hu₀ hu
  let L := w.re⁻¹ - 1
  have hL : 0 ≤ L := by
    apply sub_nonneg.mpr
    rw [← one_div]
    exact (le_div_iff₀ (show 0 < w.re from hRe.1)).mpr (by simpa only [one_mul] using hRe.2)
  have hW : (w.re : ℂ) = w := Complex.ext (by simp) (by simp [hIm])
  have hCast : w⁻¹ - 1 = (L : ℂ) := by
    dsimp only [L]
    rw [Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_one, hW]
  rw [hCast]
  by_cases h : 1 / 4 ≤ L
  · let t := Real.sqrt (L - 1 / 4)
    have ht : t ^ 2 = L - 1 / 4 := Real.sq_sqrt (sub_nonneg.mpr h)
    refine Or.inl ⟨t, ?_⟩
    have he := congrArg Complex.ofReal (show L = 1 / 4 + t ^ 2 by linarith)
    push_cast at he
    exact he
  · let σ := Real.sqrt (1 / 4 - L)
    have hσ : σ ^ 2 = 1 / 4 - L := Real.sq_sqrt (by linarith)
    have hσ₀ : 0 ≤ σ := Real.sqrt_nonneg _
    have hσ₁ : σ ≤ 1 / 2 := (sq_le_sq₀ hσ₀ (by norm_num)).mp (by nlinarith)
    refine Or.inr ⟨σ, hσ₀, hσ₁, ?_⟩
    have he := congrArg Complex.ofReal (show L = 1 / 4 - σ ^ 2 by linarith)
    push_cast at he
    exact he
end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassEisensteinFibers

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

abbrev EisensteinDenominator (N : ℕ) := {q : ℕ // 0 < q ∧ N ∣ q}

abbrev EisensteinPrimitiveRow (N : ℕ) := {p : ℤ × ℤ // 0 < p.1 ∧ (N : ℤ) ∣ p.1 ∧ IsCoprime p.1 p.2}

instance {N : ℕ} (q : EisensteinDenominator N) : NeZero q.val := ⟨q.property.1.ne'⟩

theorem isCoprime_int_iff_isUnit_zmod (q : ℕ) [NeZero q] (d : ℤ) :
    IsCoprime (q : ℤ) d ↔ IsUnit (d : ZMod q) := by
  constructor
  · rintro ⟨u, v, h⟩
    have hprod : (v : ZMod q) * (d : ZMod q) = 1 := by
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one,
        ZMod.natCast_self, mul_zero, zero_add] using congrArg (Int.cast : ℤ → ZMod q) h
    exact ⟨⟨d, v, by simpa only [mul_comm] using hprod, hprod⟩, rfl⟩
  · rintro ⟨u, hu⟩
    let v : ℤ := (↑u⁻¹ : ZMod q).val
    have hv : (d : ZMod q) * (v : ZMod q) = 1 := by
      rw [← hu, show (v : ZMod q) = (↑u⁻¹ : ZMod q) by
        dsimp only [v]; rw [Int.cast_natCast, ZMod.natCast_zmod_val], ← Units.val_mul,
        mul_inv_cancel, Units.val_one]
    have hdv : (q : ℤ) ∣ d * v - 1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_one, hv, sub_self]
    obtain ⟨k, hk⟩ := hdv
    exact ⟨-k, v, by linear_combination hk⟩

def eisensteinUnitRepresentative (q : ℕ) [NeZero q] (u : (ZMod q)ˣ) (k : ℤ) : ℤ :=
  ((u : ZMod q).val : ℤ) + (q : ℤ) * k

theorem cast_eisensteinUnitRepresentative (q : ℕ) [NeZero q] (u : (ZMod q)ˣ) (k : ℤ) :
    (eisensteinUnitRepresentative q u k : ZMod q) = (u : ZMod q) := by
  simp only [eisensteinUnitRepresentative, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero]

theorem exists_eisensteinUnitRepresentative (q : ℕ) [NeZero q] (u : (ZMod q)ˣ) {d : ℤ}
    (hd : (d : ZMod q) = (u : ZMod q)) : ∃ k : ℤ, eisensteinUnitRepresentative q u k = d := by
  have h : (q : ℤ) ∣ d - ((u : ZMod q).val : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [Int.cast_sub, hd, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by simp only [eisensteinUnitRepresentative]; linarith only [hk]⟩

def eisensteinRowOfFiber (N : ℕ) (a : Σ q : EisensteinDenominator N, (ZMod q.val)ˣ × ℤ) :
    EisensteinPrimitiveRow N := by
  let q := a.1
  let d := eisensteinUnitRepresentative q.val a.2.1 a.2.2
  have hp : (0 : ℤ) < q.val := by exact_mod_cast q.property.1
  have hdiv : (N : ℤ) ∣ (q.val : ℤ) := by exact_mod_cast q.property.2
  have hcop : IsCoprime (q.val : ℤ) d := by
    apply (isCoprime_int_iff_isUnit_zmod _ _).mpr
    rw [show (d : ZMod q.val) = (a.2.1 : ZMod q.val) by exact cast_eisensteinUnitRepresentative _ _ _]
    exact a.2.1.isUnit
  exact ⟨(q.val, d), hp, hdiv, hcop⟩

theorem eisensteinRowOfFiber_bijective (N : ℕ) : Function.Bijective (eisensteinRowOfFiber N) := by
  constructor
  · rintro ⟨q, u, k⟩ ⟨q', u', k'⟩ h
    have hFirst := congrArg (fun a : EisensteinPrimitiveRow N => a.val.1) h
    change (q.val : ℤ) = (q'.val : ℤ) at hFirst
    have hq : q = q' := Subtype.ext (by exact_mod_cast hFirst)
    subst q'
    have hd := congrArg (fun a : EisensteinPrimitiveRow N => a.val.2) h
    change eisensteinUnitRepresentative q.val u k = eisensteinUnitRepresentative q.val u' k' at hd
    have hu : u = u' := by
      apply Units.ext
      simpa only [cast_eisensteinUnitRepresentative] using congrArg (Int.cast : ℤ → ZMod q.val) hd
    subst u'
    have hk : k = k' := by
      apply mul_left_cancel₀ (show (q.val : ℤ) ≠ 0 by exact_mod_cast q.property.1.ne')
      exact add_left_cancel hd
    subst k'
    rfl
  · rintro ⟨⟨c, d⟩, hc, hN, hcd⟩
    have hq : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hc.le
    change (N : ℤ) ∣ c at hN
    rw [← hq] at hN
    let q : EisensteinDenominator N := ⟨c.toNat, by omega, by exact_mod_cast hN⟩
    let hNe : NeZero q.val := ⟨q.property.1.ne'⟩
    have hU : IsUnit (d : ZMod q.val) := (isCoprime_int_iff_isUnit_zmod _ _).mp (by simpa only [q, hq] using hcd)
    obtain ⟨u, hu⟩ := hU
    obtain ⟨k, hk⟩ := exists_eisensteinUnitRepresentative q.val u hu.symm
    exact ⟨⟨q, u, k⟩, Subtype.ext (Prod.ext hq hk)⟩

def eisensteinRowEquiv (N : ℕ) : (Σ q : EisensteinDenominator N, (ZMod q.val)ˣ × ℤ) ≃ EisensteinPrimitiveRow N :=
  Equiv.ofBijective (eisensteinRowOfFiber N) (eisensteinRowOfFiber_bijective N)

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspBottomRow

-/
section
open Matrix
open scoped Pointwise MatrixGroups UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

def gamma0PermHom (N : ℕ) : CongruenceSubgroup.Gamma0 N →* Gamma0Perm N where
  toFun g := ⟨modularPermHom g.val, g.val, g.property, rfl⟩
  map_one' := Subtype.ext (map_one modularPermHom)
  map_mul' a b := Subtype.ext (map_mul modularPermHom a.val b.val)

theorem gamma0PermHom_surjective (N : ℕ) : Function.Surjective (gamma0PermHom N) := by
  intro g
  obtain ⟨a, ha, h⟩ := g.property
  exact ⟨⟨a, ha⟩, Subtype.ext h⟩

theorem gamma0Infinity_mem_iff_lower_left_zero (N : ℕ) (g : CongruenceSubgroup.Gamma0 N) :
    gamma0PermHom N g ∈ gamma0Infinity N ↔ g.val 1 0 = 0 := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp h
    have hh := congrArg (fun k : Gamma0Perm N => k.val) hj.symm
    change modularPerm g.val = (modularPerm ModularGroup.T) ^ j at hh
    rw [modularPerm_zpow, modularPerm_eq_iff] at hh
    rcases hh with hg | hg
    · rw [hg, ModularGroup.coe_T_zpow]
      rfl
    · rw [hg]
      change -((ModularGroup.T ^ j : SL(2, ℤ)) 1 0) = 0
      rw [ModularGroup.coe_T_zpow]
      simp
  · intro hc
    obtain ⟨j, hj⟩ := ModularGroup.exists_eq_T_zpow_of_c_eq_zero hc
    apply Subgroup.mem_zpowers_iff.mpr
    refine ⟨j, Subtype.ext ?_⟩
    change (modularPerm ModularGroup.T) ^ j = modularPerm g.val
    rw [modularPerm_zpow]
    apply Subtype.ext
    apply Equiv.ext
    intro z
    exact (hj z).symm

 
 
theorem gamma0_rightCoset_eq_of_same_bottom_row (N : ℕ) (a b : CongruenceSubgroup.Gamma0 N)
    (h0 : a.val 1 0 = b.val 1 0) (h1 : a.val 1 1 = b.val 1 1) :
    Quotient.mk (QuotientGroup.rightRel (gamma0Infinity N)) (gamma0PermHom N a) =
    Quotient.mk (QuotientGroup.rightRel (gamma0Infinity N)) (gamma0PermHom N b) := by
  let g := b * a⁻¹
  have hg : g.val * a.val = b.val := by change (b.val * a.val⁻¹) * a.val = b.val; group
  have haDet : a.val 0 0 * a.val 1 1 - a.val 0 1 * a.val 1 0 = 1 :=
    (Matrix.det_fin_two a.val.val).symm.trans a.val.property
  have hh0 := congrArg (fun A : SL(2, ℤ) => A 1 0) hg
  have hh1 := congrArg (fun A : SL(2, ℤ) => A 1 1) hg
  change (g.val.val * a.val.val) 1 0 = b.val 1 0 at hh0
  change (g.val.val * a.val.val) 1 1 = b.val 1 1 at hh1
  rw [Matrix.mul_apply, Fin.sum_univ_two, ← h0] at hh0
  rw [Matrix.mul_apply, Fin.sum_univ_two, ← h1] at hh1
  have hC : g.val 1 0 = 0 := by
    linear_combination a.val 1 1 * hh0 - a.val 1 0 * hh1 - g.val 1 0 * haDet
  apply Quotient.sound
  change (QuotientGroup.rightRel (gamma0Infinity N)) (gamma0PermHom N a) (gamma0PermHom N b)
  rw [QuotientGroup.rightRel_apply, ← map_inv, ← map_mul, gamma0Infinity_mem_iff_lower_left_zero]
  exact hC

private theorem bottom_row_T_mul (j : ℤ) (g : SL(2, ℤ)) (i : Fin 2) :
    (ModularGroup.T ^ j * g : SL(2, ℤ)) 1 i = g 1 i := by
  change ((ModularGroup.T ^ j : SL(2, ℤ)).val * g.val) 1 i = _
  rw [ModularGroup.coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]
  simp

theorem gamma0_bottom_row_of_rightCoset_eq (N : ℕ) (a b : CongruenceSubgroup.Gamma0 N)
    (h : Quotient.mk (QuotientGroup.rightRel (gamma0Infinity N)) (gamma0PermHom N a) =
      Quotient.mk (QuotientGroup.rightRel (gamma0Infinity N)) (gamma0PermHom N b)) :
    (∀ i, b.val 1 i = a.val 1 i) ∨ (∀ i, b.val 1 i = -a.val 1 i) := by
  have hrel := QuotientGroup.rightRel_apply.mp (Quotient.exact h)
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hrel
  have hp := congrArg (fun t : Gamma0Perm N => (t * gamma0PermHom N a).val) hj.symm
  simp only [mul_assoc, inv_mul_cancel, mul_one, Subgroup.coe_mul, Subgroup.coe_zpow] at hp
  change modularPerm b.val = (modularPerm ModularGroup.T) ^ j * modularPerm a.val at hp
  rw [modularPerm_zpow] at hp
  have h : modularPerm b.val = modularPerm (ModularGroup.T ^ j * a.val) :=
    hp.trans (map_mul modularPermHom _ _).symm
  rcases (modularPerm_eq_iff ..).mp h with ht | ht
  · exact Or.inl fun i => by rw [ht, bottom_row_T_mul]
  · refine Or.inr fun i => ?_
    rw [ht]
    change -((ModularGroup.T ^ j * a.val : SL(2, ℤ)) 1 i) = _
    rw [bottom_row_T_mul]

theorem gamma0_exists_primitive_bottom_row (N : ℕ) (p : EisensteinPrimitiveRow N) :
    ∃ g : CongruenceSubgroup.Gamma0 N, g.val 1 0 = p.val.1 ∧ g.val 1 1 = p.val.2 := by
  have h : ![p.val.1, p.val.2] ∈ {cd : Fin 2 → ℤ | IsCoprime (cd 0) (cd 1)} := p.property.2.2
  obtain ⟨g, _, hg⟩ := ModularGroup.bottom_row_surj h
  have h0 : g 1 0 = p.val.1 := congrFun hg 0
  have h1 : g 1 1 = p.val.2 := congrFun hg 1
  refine ⟨⟨g, CongruenceSubgroup.Gamma0_mem.mpr ?_⟩, h0, h1⟩
  rw [h0]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr p.property.2.1

def normalizedCuspRepresentative (N : ℕ) : Option (EisensteinPrimitiveRow N) → CongruenceSubgroup.Gamma0 N
  | none => 1
  | some p => (gamma0_exists_primitive_bottom_row N p).choose

theorem normalizedCuspRepresentative_bottom (N : ℕ) (p : EisensteinPrimitiveRow N) :
    (normalizedCuspRepresentative N (some p)).val 1 0 = p.val.1 ∧
      (normalizedCuspRepresentative N (some p)).val 1 1 = p.val.2 :=
  (gamma0_exists_primitive_bottom_row N p).choose_spec

def normalizedCuspClass (N : ℕ) (r : Option (EisensteinPrimitiveRow N)) :
    Quotient (QuotientGroup.rightRel (gamma0Infinity N)) :=
  Quotient.mk _ (gamma0PermHom N (normalizedCuspRepresentative N r))

theorem normalizedCuspClass_bijective (N : ℕ) : Function.Bijective (normalizedCuspClass N) := by
  constructor
  · intro a b hab
    have hrows := gamma0_bottom_row_of_rightCoset_eq N _ _ hab
    have hNone : (normalizedCuspRepresentative N none).val 1 0 = 0 := rfl
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b =>
        have hb := (normalizedCuspRepresentative_bottom N b).1
        rcases hrows with he | he <;> have h := he 0 <;>
          rw [hNone, hb] at h <;> exfalso <;> linarith [b.property.1]
    | some a =>
      cases b with
      | none =>
        have ha := (normalizedCuspRepresentative_bottom N a).1
        rcases hrows with he | he <;> have h := he 0 <;>
          rw [hNone, ha] at h <;> exfalso <;> linarith [a.property.1]
      | some b =>
        obtain ⟨ha0, ha1⟩ := normalizedCuspRepresentative_bottom N a
        obtain ⟨hb0, hb1⟩ := normalizedCuspRepresentative_bottom N b
        rcases hrows with he | he
        · congr 1
          exact Subtype.ext (Prod.ext (ha0.symm.trans ((he 0).symm.trans hb0))
            (ha1.symm.trans ((he 1).symm.trans hb1)))
        · have hc := he 0
          rw [ha0, hb0] at hc
          exact False.elim (by linarith [a.property.1, b.property.1])
  · intro r
    obtain ⟨g, hg⟩ := gamma0PermHom_surjective N r.out
    have hrc : Quotient.mk (QuotientGroup.rightRel (gamma0Infinity N)) (gamma0PermHom N g) = r :=
      (congrArg (Quotient.mk _) hg).trans (Quotient.out_eq r)
    rcases lt_trichotomy 0 (g.val 1 0) with hc | hc | hc
    · let p : EisensteinPrimitiveRow N := ⟨(g.val 1 0, g.val 1 1), hc,
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp g.property),
        ModularGroup.bottom_row_coprime g.val⟩
      obtain ⟨h0, h1⟩ := normalizedCuspRepresentative_bottom N p
      exact ⟨some p, (gamma0_rightCoset_eq_of_same_bottom_row N _ g h0 h1).trans hrc⟩
    · have h := (gamma0Infinity_mem_iff_lower_left_zero N g).mpr hc.symm
      have hh : Quotient.mk (QuotientGroup.rightRel (gamma0Infinity N)) (gamma0PermHom N 1) =
          Quotient.mk (QuotientGroup.rightRel (gamma0Infinity N)) (gamma0PermHom N g) := by
        apply Quotient.sound
        change (QuotientGroup.rightRel (gamma0Infinity N)) (gamma0PermHom N 1) (gamma0PermHom N g)
        simpa [QuotientGroup.rightRel_apply] using h
      exact ⟨none, hh.trans hrc⟩
    · have hNeg : -g.val ∈ CongruenceSubgroup.Gamma0 N := by
        apply CongruenceSubgroup.Gamma0_mem.mpr
        simpa only [SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg, neg_eq_zero] using
          CongruenceSubgroup.Gamma0_mem.mp g.property
      let g' : CongruenceSubgroup.Gamma0 N := ⟨-g.val, hNeg⟩
      have hc' : 0 < g'.val 1 0 := by change 0 < -(g.val 1 0); linarith
      let p : EisensteinPrimitiveRow N := ⟨(g'.val 1 0, g'.val 1 1), hc',
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp g'.property),
        ModularGroup.bottom_row_coprime g'.val⟩
      have hg'eq : gamma0PermHom N g' = gamma0PermHom N g := by
        apply Subtype.ext
        exact (modularPerm_eq_iff _ _).mpr (Or.inr rfl)
      obtain ⟨h0, h1⟩ := normalizedCuspRepresentative_bottom N p
      have hp := gamma0_rightCoset_eq_of_same_bottom_row N _ g' h0 h1
      rw [hg'eq] at hp
      exact ⟨some p, hp.trans hrc⟩

def normalizedCuspClassEquiv (N : ℕ) : Option (EisensteinPrimitiveRow N) ≃
    Quotient (QuotientGroup.rightRel (gamma0Infinity N)) :=
  Equiv.ofBijective (normalizedCuspClass N) (normalizedCuspClass_bijective N)

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R15SpecCuspPoincareRows

-/
section
open Complex Filter Set
open scoped MatrixGroups UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

open R10Petersson (latticeDenominator eisensteinLatticeTerm summable_norm_eisensteinLatticeTerm eisensteinLatticeBoundConstant eisensteinLatticeBoundConstant_pos eisensteinLatticeBoundConstant_antitone latticeDenominator_abs_mul_bound eisensteinLatticeMajorant summable_eisensteinLatticeMajorant norm_eisensteinLatticeTerm_le)
theorem summable_eisensteinInfinity (N : ℕ) (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    Summable fun p : {p : ℤ × ℤ // 0 < p.1 ∧ (N : ℤ) ∣ p.1 ∧ IsCoprime p.1 p.2} =>
      ‖eisensteinLatticeTerm z s p.val‖ :=
  (summable_norm_eisensteinLatticeTerm z hs).comp_injective Subtype.val_injective

private theorem seed_eq_normalizedRepresentative (N : ℕ) (m : ℤ) (V : ℝ → ℂ)
    (r : Option (EisensteinPrimitiveRow N)) (z : ℍ) :
    cuspPoincareSeed m V (rightCosetRep (gamma0Infinity N) (normalizedCuspClass N r) • z) =
      cuspPoincareSeed m V ((normalizedCuspRepresentative N r).val • z) := by
  let L := gamma0Infinity N
  let q := normalizedCuspClass N r
  let a := rightCosetRep L q
  let b := gamma0PermHom N (normalizedCuspRepresentative N r)
  have hab : Quotient.mk (QuotientGroup.rightRel L) a = Quotient.mk (QuotientGroup.rightRel L) b :=
    Quotient.out_eq q
  let h : L := ⟨b * a⁻¹, QuotientGroup.rightRel_apply.mp (Quotient.exact hab)⟩
  have hh : (h : Gamma0Perm N) * a = b := by
    change (b * a⁻¹) * a = b
    group
  change cuspPoincareSeed m V (a • z) = cuspPoincareSeed m V (b • z)
  rw [← hh, mul_smul]
  exact (cuspPoincareSeed_invariant N m V h (a • z)).symm

theorem cuspPoincareSeries_eq_normalizedRepresentative_tsum (N : ℕ) (m : ℤ) (V : ℝ → ℂ) (z : ℍ) :
    cuspPoincareSeries N m V z = ∑' r : Option (EisensteinPrimitiveRow N),
      cuspPoincareSeed m V ((normalizedCuspRepresentative N r).val • z) := by
  let G (q : Quotient (QuotientGroup.rightRel (gamma0Infinity N))) :=
    cuspPoincareSeed m V (rightCosetRep (gamma0Infinity N) q • z)
  let e := normalizedCuspClassEquiv N
  calc
    _ = ∑' r, G (e r) := (e.tsum_eq G).symm
    _ = _ := tsum_congr fun r => seed_eq_normalizedRepresentative N m V r z

private def optionUnitSum (A : Type*) : PUnit.{1} ⊕ A ≃ Option A where
  toFun := Sum.elim (fun _ => none) some
  invFun
    | none => Sum.inl PUnit.unit
    | some p => Sum.inr p
  left_inv x := by cases x with | inl i => cases i; rfl | inr _ => rfl
  right_inv x := by cases x <;> rfl

theorem tsum_option_split {A : Type*} (f : Option A → ℂ) (hSum : Summable (fun p => f (some p))) :
    (∑' p, f p) = f none + ∑' p, f (some p) := by
  let G (_ : PUnit.{1}) := f none
  let H (p : A) := f (some p)
  have hG : Summable G := (hasSum_fintype G).summable
  calc
    _ = ∑' v : PUnit.{1} ⊕ A, f (optionUnitSum A v) := ((optionUnitSum A).tsum_eq f).symm
    _ = ∑' v : PUnit.{1} ⊕ A, Sum.elim G H v := tsum_congr fun v => by cases v <;> rfl
    _ = (∑' v, G v) + ∑' p, H p := Summable.tsum_sum hG hSum
    _ = _ := by rw [tsum_fintype (f := G)]; simp [G, H]

theorem cuspPoincareSeries_eq_primitiveRows_of_summable (N : ℕ) (m : ℤ) (V : ℝ → ℂ) (z : ℍ)
    (hSum : Summable (fun p : EisensteinPrimitiveRow N =>
      cuspPoincareSeed m V ((normalizedCuspRepresentative N (some p)).val • z))) :
    cuspPoincareSeries N m V z = cuspPoincareSeed m V z +
      ∑' p : EisensteinPrimitiveRow N, cuspPoincareSeed m V ((normalizedCuspRepresentative N (some p)).val • z) := by
  let G (p : Option (EisensteinPrimitiveRow N)) := cuspPoincareSeed m V ((normalizedCuspRepresentative N p).val • z)
  have hNone : G none = cuspPoincareSeed m V z := by
    change cuspPoincareSeed m V (((1 : CongruenceSubgroup.Gamma0 N) : SL(2, ℤ)) • z) = cuspPoincareSeed m V z
    rw [OneMemClass.coe_one, one_smul]
  rw [cuspPoincareSeries_eq_normalizedRepresentative_tsum]
  change (∑' p, G p) = cuspPoincareSeed m V z + (∑' p, G (some p))
  rw [tsum_option_split G hSum, hNone]

theorem normalizedCuspRepresentative_height (N : ℕ) (p : EisensteinPrimitiveRow N) (z : ℍ) :
    ((normalizedCuspRepresentative N (some p)).val • z).im = z.im / Complex.normSq (latticeDenominator z p.val) := by
  have hg := normalizedCuspRepresentative_bottom N p
  rw [ModularGroup.im_smul_eq_div_normSq, modular_denominator]
  simp only [hg.1, hg.2, latticeDenominator]

theorem norm_cuspPoincareSeed_normalized_le (N : ℕ) (m : ℤ) (V : ℝ → ℂ) (z : ℍ)
    {C : ℝ} (hV : ∀ y > 0, ‖V y‖ ≤ C * y ^ 2) (p : EisensteinPrimitiveRow N) :
    ‖cuspPoincareSeed m V ((normalizedCuspRepresentative N (some p)).val • z)‖ ≤
      C * ‖eisensteinLatticeTerm z 2 p.val‖ := by
  let g := (normalizedCuspRepresentative N (some p)).val
  have hHeight : (g • z).im = z.im / Complex.normSq (latticeDenominator z p.val) :=
    normalizedCuspRepresentative_height N p z
  change ‖V (g • z).im * fourier m ((g • z).re : UnitAddCircle)‖ ≤ C * ‖eisensteinLatticeTerm z 2 p.val‖
  rw [norm_mul, show ‖fourier m ((g • z).re : UnitAddCircle)‖ = 1 from (AddCircle.toCircle _).norm_coe,
    mul_one, eisensteinLatticeTerm, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
    ← hHeight, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (g • z).im_pos.le]
  exact hV _ (g • z).im_pos

theorem summable_norm_cuspPoincareSeed_primitiveRows (N : ℕ) (m : ℤ) (V : ℝ → ℂ) (z : ℍ)
    {C : ℝ} (hV : ∀ y > 0, ‖V y‖ ≤ C * y ^ 2) :
    Summable (fun p : EisensteinPrimitiveRow N =>
      ‖cuspPoincareSeed m V ((normalizedCuspRepresentative N (some p)).val • z)‖) :=
  ((summable_eisensteinInfinity N z (s := 2) (by norm_num)).mul_left C).of_nonneg_of_le
    (fun _ => norm_nonneg _) (norm_cuspPoincareSeed_normalized_le N m V z hV)

theorem cuspPoincareSeries_eq_primitiveRows (N : ℕ) (m : ℤ) (V : ℝ → ℂ) (z : ℍ)
    {C : ℝ} (hV : ∀ y > 0, ‖V y‖ ≤ C * y ^ 2) :
    cuspPoincareSeries N m V z = cuspPoincareSeed m V z +
      ∑' p : EisensteinPrimitiveRow N, cuspPoincareSeed m V ((normalizedCuspRepresentative N (some p)).val • z) := by
  exact cuspPoincareSeries_eq_primitiveRows_of_summable N m V z
    (summable_norm_cuspPoincareSeed_primitiveRows N m V z hV).of_norm

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

