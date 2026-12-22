import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part031


/- Source module R13MassCuspQuotientIntegration

-/
section
open Filter MeasureTheory
open scoped ENNReal UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

set_option maxHeartbeats 900000 in
 
 
theorem gamma0_integral_kernel_exchange (N : ℕ) (P : ℍ → ℍ → ℂ)
    (hP : Measurable (Function.uncurry P))
    (hInv : ∀ (g : Gamma0Perm N) z w, P (g • z) (g • w) = P z w)
    (hInt : Integrable (Function.uncurry P) (((volume : Measure ℍ).restrict (gamma0FundamentalDomain N)).prod volume)) :
    (∫ z in gamma0FundamentalDomain N, ∫ w : ℍ, P z w) =
      ∫ w in gamma0FundamentalDomain N, ∫ z : ℍ, P z w := by
  let D := gamma0FundamentalDomain N
  let μ := (volume : Measure ℍ).restrict D
  let B (g : Gamma0Perm N) (z w : ℍ) := P z (g • w)
  let L (g : Gamma0Perm N) (z w : ℍ) := ‖B g z w‖ₑ
  have hD := gamma0_isFundamentalDomain N
  have hB (g : Gamma0Perm N) : Measurable (Function.uncurry (B g)) := by
    have hg : Measurable (fun w : ℍ => g • w) := (continuous_const_smul g.val).measurable
    exact hP.comp (measurable_fst.prodMk (hg.comp measurable_snd))
  have hL (g : Gamma0Perm N) : Measurable (Function.uncurry (L g)) := (hB g).eNorm
  have hMove (g : Gamma0Perm N) (z w : ℍ) : P z (g • w) = P (g⁻¹ • z) w := by
    simpa only [smul_inv_smul] using hInv g (g⁻¹ • z) w
  have hSum₁ : (∑' g : Gamma0Perm N, ∫⁻ z, ∫⁻ w, L g z w ∂μ ∂μ) < ∞ := by
    calc
      _ = ∫⁻ z, ∑' g : Gamma0Perm N, ∫⁻ w, L g z w ∂μ ∂μ :=
        (lintegral_tsum fun g => ((hL g).lintegral_prod_right (ν := μ)).aemeasurable).symm
      _ = ∫⁻ z, ∫⁻ w : ℍ, ‖P z w‖ₑ ∂volume ∂μ := by
        apply lintegral_congr
        intro z
        exact (hD.lintegral_eq_tsum'' (fun w => ‖P z w‖ₑ)).symm
      _ = ∫⁻ p, ‖Function.uncurry P p‖ₑ ∂(μ.prod volume) := (lintegral_prod _ hP.eNorm.aemeasurable).symm
      _ < ∞ := hInt.hasFiniteIntegral
  have hSwap (g : Gamma0Perm N) : (∫⁻ z, ∫⁻ w, L g z w ∂μ ∂μ) = ∫⁻ w, ∫⁻ z, L g z w ∂μ ∂μ :=
    lintegral_lintegral_swap (hL g).aemeasurable
  have hSum₂ : (∑' g : Gamma0Perm N, ∫⁻ w, ∫⁻ z, L g z w ∂μ ∂μ) < ∞ := by
    rwa [← tsum_congr hSwap]
  have hIntB (g : Gamma0Perm N) : Integrable (Function.uncurry (B g)) (μ.prod μ) := by
    refine ⟨(hB g).aestronglyMeasurable, ?_⟩
    change (∫⁻ p, Function.uncurry (L g) p ∂(μ.prod μ)) < ∞
    rw [lintegral_prod _ (hL g).aemeasurable]
    exact (le_tsum _ g).trans_lt hSum₁
  have hIntR : Integrable (Function.uncurry P) (volume.prod μ) := by
    refine ⟨hP.aestronglyMeasurable, ?_⟩
    change (∫⁻ p, ‖Function.uncurry P p‖ₑ ∂(volume.prod μ)) < ∞
    rw [lintegral_prod_symm _ hP.eNorm.aemeasurable]
    have h := gamma0_lintegral_kernel_exchange N (fun z w => ‖P z w‖ₑ) (fun _ => 1) (fun _ => 1)
      hP.eNorm measurable_const measurable_const
      (fun g z w => congrArg (fun v : ℂ => ‖v‖ₑ) (hInv g z w)) (fun _ _ => rfl) (fun _ _ => rfl)
    simp only [mul_one] at h
    change (∫⁻ w, ∫⁻ z : ℍ, ‖P z w‖ₑ ∂volume ∂μ) < ∞
    rw [← h]
    change (∫⁻ z, ∫⁻ w : ℍ, ‖Function.uncurry P (z, w)‖ₑ ∂volume ∂μ) < ∞
    rw [← lintegral_prod _ hP.eNorm.aemeasurable]
    exact hInt.hasFiniteIntegral
  have hT₁ : (∑' g : Gamma0Perm N, ∫⁻ z, ‖∫ w, B g z w ∂μ‖ₑ ∂μ) ≠ ∞ :=
    ((tsum_le_tsum fun _ => lintegral_mono fun _ => eNorm_integral_le_lintegral_eNorm _).trans_lt hSum₁).ne
  have hT₂ : (∑' g : Gamma0Perm N, ∫⁻ w, ‖∫ z, B g z w ∂μ‖ₑ ∂μ) ≠ ∞ :=
    ((tsum_le_tsum fun _ => lintegral_mono fun _ => eNorm_integral_le_lintegral_eNorm _).trans_lt hSum₂).ne
  calc
    _ = ∫ z, ∑' g : Gamma0Perm N, ∫ w, B g z w ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [hInt.prod_right_ae] with z hz
      exact hD.integral_eq_tsum'' (P z) hz
    _ = ∑' g : Gamma0Perm N, ∫ z, ∫ w, B g z w ∂μ ∂μ :=
      integral_tsum (fun g => (hB g).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable) hT₁
    _ = ∑' g : Gamma0Perm N, ∫ w, ∫ z, B g z w ∂μ ∂μ :=
      tsum_congr fun g => integral_integral_swap (hIntB g)
    _ = ∫ w, ∑' g : Gamma0Perm N, ∫ z, B g z w ∂μ ∂μ :=
      (integral_tsum (fun g => (hB g).stronglyMeasurable.integral_prod_left'.aestronglyMeasurable) hT₂).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hIntR.prod_left_ae] with w hw
      rw [hD.integral_eq_tsum' (fun z => P z w) hw]
      simp_rw [B, hMove]
      rfl

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspRadialDerivative

-/
section
open Complex Filter MeasureTheory Set
open scoped Topology UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

def cuspRadialGradient (z : ℂ) (w : ℍ) : ℂ →L[ℝ] ℝ :=
  ((z.re - w.re) / (z.im * w.im)) • Complex.reCLM +
    (1 / (2 * w.im) - ((z.re - w.re) ^ 2 + w.im ^ 2) / (2 * w.im * z.im ^ 2)) • Complex.imCLM

theorem hasFDerivAt_cuspRadialArgument (z w : ℍ) :
    HasFDerivAt (fun u : ℂ => cuspRadialArgument u.re u.im w.re w.im) (cuspRadialGradient z w) (z : ℂ) := by
  have hX := (Complex.reCLM.hasFDerivAt (x := (z : ℂ))).sub_const w.re
  have hY := Complex.imCLM.hasFDerivAt (x := (z : ℂ))
  have hNum := ((hX.pow 2).add (hY.pow 2)).add_const (w.im ^ 2)
  have hDen := (hY.const_mul 2).mul_const w.im
  have hDen₀ : 2 * z.im * w.im ≠ 0 := (mul_pos (mul_pos (by norm_num) z.im_pos) w.im_pos).ne'
  have hI := (hasDerivAt_inv hDen₀).comp_hasFDerivAt (z : ℂ) hDen
  have h := hNum.mul hI
  convert h using 1
  · funext u
    simp [cuspRadialArgument, div_eq_mul_inv]
  · ext u
    simp [cuspRadialGradient, smul_eq_mul]
    field_simp [z.im_pos.ne', w.im_pos.ne']
    ring

  
theorem continuous_cuspRadialGradient : Continuous (fun p : ℍ × ℍ => cuspRadialGradient p.1 p.2) := by
  let X (p : ℍ × ℍ) := p.1.re - p.2.re
  let Y (p : ℍ × ℍ) := p.1.im
  let V (p : ℍ × ℍ) := p.2.im
  have hX : Continuous X := (UpperHalfPlane.continuous_re.comp continuous_fst).sub
    (UpperHalfPlane.continuous_re.comp continuous_snd)
  have hY : Continuous Y := UpperHalfPlane.continuous_im.comp continuous_fst
  have hV : Continuous V := UpperHalfPlane.continuous_im.comp continuous_snd
  have hA : Continuous (fun p => X p / (Y p * V p)) :=
    hX.div (hY.mul hV) (fun p => mul_ne_zero p.1.im_pos.ne' p.2.im_pos.ne')
  have hB : Continuous (fun p => 1 / (2 * V p) - (X p ^ 2 + V p ^ 2) / (2 * V p * Y p ^ 2)) :=
    (continuous_const.div (continuous_const.mul hV) (fun p => mul_ne_zero (by norm_num) p.2.im_pos.ne')).sub
    (((hX.pow 2).add (hV.pow 2)).div ((continuous_const.mul hV).mul (hY.pow 2))
      (fun p => mul_ne_zero (mul_ne_zero (by norm_num) p.2.im_pos.ne') (pow_ne_zero _ p.1.im_pos.ne')))
  exact (hA.smul continuous_const).add (hB.smul continuous_const)

set_option maxHeartbeats 750000 in
 
 
theorem hasFDerivAt_cuspRadialSmoothing (k dk : ℝ → ℝ) (f : ℍ → ℂ)
    (hk' : ∀ t, HasDerivAt k (dk t) t) (hdk : Continuous dk) (hf : Continuous f)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) (z : ℍ) :
    HasFDerivAt (fun x : ℂ => cuspRadialSmoothing (fun t => (k t : ℂ)) f (UpperHalfPlane.ofComplex x))
      (∫ w in Metric.closedBall z (r + 1),
        (dk (cuspRadialArgument z.re z.im w.re w.im) • cuspRadialGradient z w).smulRight (f w)) (z : ℂ) := by
  let U : Set ℂ := {x | 0 < x.im ∧ UpperHalfPlane.ofComplex x ∈ Metric.ball z 1}
  let W := Metric.closedBall z (r + 1)
  let a (x : ℂ) (w : ℍ) := cuspRadialArgument x.re x.im w.re w.im
  let F (x : ℂ) (w : ℍ) := (k (a x w) : ℝ) • f w
  let D (x : ℂ) (w : ℍ) : ℂ →L[ℝ] ℂ := (dk (a x w) • cuspRadialGradient x w).smulRight (f w)
  have hk : Continuous k := continuous_iff_continuousAt.mpr fun t => (hk' t).continuousAt
  have hPos : {x : ℂ | 0 < x.im} ∈ 𝓝 (z : ℂ) := (isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos
  have hSource : UpperHalfPlane.ofComplex.source ∈ 𝓝 (z : ℂ) :=
    UpperHalfPlane.ofComplex.open_source.mem_nhds ⟨z, mem_univ _, rfl⟩
  have hAt : ContinuousAt UpperHalfPlane.ofComplex (z : ℂ) := UpperHalfPlane.ofComplex.continuousOn.continuousAt hSource
  have hNear : UpperHalfPlane.ofComplex ⁻¹' Metric.ball z 1 ∈ 𝓝 (z : ℂ) :=
    hAt (by simpa only [UpperHalfPlane.ofComplex_apply] using Metric.ball_mem_nhds z zero_lt_one)
  have hU : U ∈ 𝓝 (z : ℂ) := inter_mem hPos hNear
  have hW : IsCompact W := isCompact_closedBall z (r + 1)
  have hVolume : (volume : Measure ℍ) W ≠ ⊤ := hW.measure_ne_top
  have hDer (x : ℂ) (hx : x ∈ U) (w : ℍ) : HasFDerivAt (fun t => F t w) (D x w) x := by
    have hArg : HasFDerivAt (fun t : ℂ => a t w) (cuspRadialGradient x w) x :=
      hasFDerivAt_cuspRadialArgument (⟨x, hx.1⟩ : ℍ) w
    have h := ((hk' (a x w)).comp_hasFDerivAt x hArg).smul_const (f w)
    exact h
  let lift (p : ℂ × ℍ) := (UpperHalfPlane.ofComplex p.1, p.2)
  have hMaps : MapsTo (fun p : ℂ × ℍ => p.1) (U ×ˢ W) UpperHalfPlane.ofComplex.source := by
    intro p hp
    exact ⟨⟨p.1, hp.1.1⟩, mem_univ _, rfl⟩
  have hLift : ContinuousOn lift (U ×ˢ W) :=
    (UpperHalfPlane.ofComplex.continuousOn.comp continuous_fst.continuousOn hMaps).prodMk
      continuous_snd.continuousOn
  have hA : ContinuousOn (Function.uncurry a) (U ×ˢ W) := by
    apply ((Real.continuous_cosh.comp (continuous_fst.dist continuous_snd)).comp_continuousOn hLift).congr
    intro p hp
    change a p.1 p.2 = Real.cosh (dist (UpperHalfPlane.ofComplex p.1) p.2)
    rw [← cuspRadialArgument_eq_cosh_dist, UpperHalfPlane.ofComplex_apply_of_im_pos hp.1.1]
    rfl
  have hF : ContinuousOn (Function.uncurry F) (U ×ˢ W) :=
    (hk.comp_continuousOn hA).smul (hf.comp continuous_snd).continuousOn
  have hGrad : ContinuousOn (fun p : ℂ × ℍ => cuspRadialGradient p.1 p.2) (U ×ˢ W) := by
    apply (continuous_cuspRadialGradient.comp_continuousOn hLift).congr
    intro p hp
    change cuspRadialGradient p.1 p.2 = cuspRadialGradient (UpperHalfPlane.ofComplex p.1) p.2
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hp.1.1]
  have hD : ContinuousOn (Function.uncurry D) (U ×ˢ W) := by
    have h₁ := (ContinuousLinearMap.smulRightL ℝ ℂ ℂ).continuous.comp_continuousOn
      ((hdk.comp_continuousOn hA).smul hGrad)
    exact h₁.clm_apply (hf.comp continuous_snd).continuousOn
  have hFderiv : ContinuousOn (fun p : ℂ × ℍ => fderiv ℝ (F · p.2) p.1) (U ×ˢ W) :=
    hD.congr fun p hp => (hDer p.1 hp.1 p.2).fderiv
  have hDiff (w : ℍ) (_ : w ∈ W) : DifferentiableOn ℝ (fun x => F x w) U :=
    fun x hx => (hDer x hx w).differentiableAt.differentiableWithinAt
  have hIntegral := hasFDerivAt_integral_of_continuousOn_fderiv hU hW hW.measurableSet hVolume
    Subset.rfl hF hDiff hFderiv
  have hAtZ : (z : ℂ) ∈ U := mem_of_mem_nhds hU
  have hI : (∫ w in W, fderiv ℝ (F · w) (z : ℂ)) = ∫ w in W, D z w := by
    exact integral_congr_ae (Eventually.of_forall fun w => (hDer z hAtZ w).fderiv)
  rw [hI] at hIntegral
  apply hIntegral.congr_of_eventuallyEq
  filter_upwards [hU] with x hx
  have hOutside (w : ℍ) (hw : w ∉ W) : F x w = 0 := by
    have hFar : r + 1 < dist w z := lt_of_not_ge hw
    have hNear : dist (UpperHalfPlane.ofComplex x) z < 1 := hx.2
    have hDist : r < dist (UpperHalfPlane.ofComplex x) w := by
      linarith only [hFar, hNear, dist_triangle w (UpperHalfPlane.ofComplex x) z,
        dist_comm w (UpperHalfPlane.ofComplex x)]
    have hArg : a x w = Real.cosh (dist (UpperHalfPlane.ofComplex x) w) := by
      rw [← cuspRadialArgument_eq_cosh_dist, UpperHalfPlane.ofComplex_apply_of_im_pos hx.1]
      rfl
    have hAbove : Real.cosh r < a x w := by
      rw [hArg, Real.cosh_lt_cosh, abs_of_nonneg hr, abs_of_nonneg dist_nonneg]
      exact hDist
    simp [F, hCut _ hAbove]
  change cuspRadialSmoothing (fun t => (k t : ℂ)) f (UpperHalfPlane.ofComplex x) = ∫ w in W, F x w
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hOutside]
  unfold cuspRadialSmoothing F a
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hx.1]
  simp only [Complex.real_smul]
  rfl

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassModularDirichlet

-/
section
open Complex MeasureTheory Set Filter
open scoped ComplexConjugate ENNReal MatrixGroups UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

private theorem realLinearMap_mul_basis_norm_sq (T : ℂ →L[ℝ] ℂ) (v : ℂ) :
    ‖T v‖ ^ 2 + ‖T (v * I)‖ ^ 2 = ‖v‖ ^ 2 * (‖T 1‖ ^ 2 + ‖T I‖ ^ 2) := by
  have h₁ : v = v.re • (1 : ℂ) + v.im • I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have h₂ : v * I = (-v.im) • (1 : ℂ) + v.re • I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.real_smul]
  nth_rw 1 [h₁]
  rw [h₂]
  simp only [map_add, map_smul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.smul_re, Complex.smul_im]
  ring

def hyperbolicDirichletDensity (f : ℍ → ℂ) (z : ℍ) : ℝ :=
  let D := fderiv ℝ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) (z : ℂ)
  z.im ^ 2 * (‖D 1‖ ^ 2 + ‖D I‖ ^ 2)

private theorem hasFDerivAt_modularPullback (f : ℍ → ℂ) (g : GL (Fin 2) ℝ)
    (hg : 0 < g.val.det) (z : ℍ)
    (hf : DifferentiableAt ℝ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) ((g • z : ℍ) : ℂ)) :
    let v : ℂ := g.val.det / (UpperHalfPlane.denom g z) ^ 2
    HasFDerivAt (fun w : ℂ => f (g • UpperHalfPlane.ofComplex w))
      ((fderiv ℝ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) ((g • z : ℍ) : ℂ)).comp
        ((ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ)) (z : ℂ) := by
  let F (w : ℂ) := f (UpperHalfPlane.ofComplex w)
  let G (w : ℂ) : ℂ := ↑(g • UpperHalfPlane.ofComplex w)
  let v : ℂ := g.val.det / (UpperHalfPlane.denom g z) ^ 2
  have hG : HasDerivAt G v (z : ℂ) := (z.hasStrictDerivAt_smul hg).hasDerivAt
  have hGz : G z = ↑(g • z : ℍ) := by simp [G]
  have hD : HasFDerivAt F (fderiv ℝ F ↑(g • z : ℍ)) (G z) := by
    rw [hGz]
    exact hf.hasFDerivAt
  have hcomp := hD.comp (z : ℂ) (hG.hasFDerivAt.restrictScalars ℝ)
  have hfg : (fun w : ℂ => f (g • UpperHalfPlane.ofComplex w)) = F ∘ G := by
    ext w
    simp [F, G]
  simp only [hfg]
  exact hcomp

theorem differentiableAt_modularPullback (f : ℍ → ℂ) (g : GL (Fin 2) ℝ)
    (hg : 0 < g.val.det) (z : ℍ)
    (hf : DifferentiableAt ℝ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) ((g • z : ℍ) : ℂ)) :
    DifferentiableAt ℝ (fun w : ℂ => f (g • UpperHalfPlane.ofComplex w)) (z : ℂ) :=
  (hasFDerivAt_modularPullback f g hg z hf).differentiableAt

theorem continuous_fderiv_modularPullback_apply (f : ℍ → ℂ) (g : GL (Fin 2) ℝ)
    (hg : 0 < g.val.det) (u : ℂ)
    (hf : ∀ z : ℍ, DifferentiableAt ℝ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) (z : ℂ))
    (hC : Continuous (fun z : ℍ => fderiv ℝ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) (z : ℂ))) :
    Continuous (fun z : ℍ => fderiv ℝ (fun w : ℂ => f (g • UpperHalfPlane.ofComplex w)) (z : ℂ) u) := by
  let v (z : ℍ) : ℂ := g.val.det / (UpperHalfPlane.denom g z) ^ 2
  have hv : Continuous v := by
    have hD : Continuous (fun z : ℍ => UpperHalfPlane.denom g z) := by
      unfold UpperHalfPlane.denom
      fun_prop
    exact (continuous_const (y := (g.val.det : ℂ))).div (hD.pow 2)
      (fun z => pow_ne_zero _ (UpperHalfPlane.denom_ne_zero g z))
  have hF : (fun z : ℍ => fderiv ℝ (fun w : ℂ => f (g • UpperHalfPlane.ofComplex w)) (z : ℂ) u) =
      fun z : ℍ => fderiv ℝ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) ((g • z : ℍ) : ℂ) (u * v z) := by
    funext z
    rw [(hasFDerivAt_modularPullback f g hg z (hf (g • z))).fderiv]
    rfl
  have hD : Continuous (fun z : ℍ => fderiv ℝ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) ((g • z : ℍ) : ℂ)) :=
    hC.comp (continuous_const_smul g)
  have hu : Continuous (fun z : ℍ => u * v z) := (continuous_const (y := u)).mul hv
  exact hF.symm ▸ hD.clm_apply hu

theorem hyperbolicDirichletDensity_smul (f : ℍ → ℂ) (g : GL (Fin 2) ℝ)
    (hg : 0 < g.val.det) (z : ℍ)
    (hf : DifferentiableAt ℝ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) ((g • z : ℍ) : ℂ)) :
    hyperbolicDirichletDensity (fun w => f (g • w)) z = hyperbolicDirichletDensity f (g • z) := by
  let F (w : ℂ) := f (UpperHalfPlane.ofComplex w)
  let v : ℂ := g.val.det / (UpperHalfPlane.denom g z) ^ 2
  rw [hyperbolicDirichletDensity, hyperbolicDirichletDensity,
    (hasFDerivAt_modularPullback f g hg z hf).fderiv]
  change z.im ^ 2 * (‖fderiv ℝ F ↑(g • z : ℍ) (1 * v)‖ ^ 2 +
    ‖fderiv ℝ F ↑(g • z : ℍ) (I * v)‖ ^ 2) =
      (g • z).im ^ 2 * (‖fderiv ℝ F ↑(g • z : ℍ) 1‖ ^ 2 + ‖fderiv ℝ F ↑(g • z : ℍ) I‖ ^ 2)
  rw [one_mul, mul_comm I v, realLinearMap_mul_basis_norm_sq, ← mul_assoc]
  have hIm : (g • z).im = g.val.det * z.im / Complex.normSq (UpperHalfPlane.denom g z) := by
    rw [UpperHalfPlane.im_smul_eq_div_normSq]
    change |g.val.det| * z.im / _ = _
    rw [abs_of_pos hg]
  have hNorm : ‖v‖ = g.val.det / Complex.normSq (UpperHalfPlane.denom g z) := by
    simp only [v, norm_div, Complex.norm_real, Real.norm_of_nonneg hg.le, norm_pow, Complex.normSq_eq_norm_sq]
  rw [hIm, hNorm]
  ring

theorem hyperbolicDirichletDensity_gamma0_invariant (N : ℕ) (f : ℍ → ℂ)
    (hf : ∀ (g : Gamma0Perm N) (z : ℍ), f (g • z) = f z)
    (hD : ∀ z : ℍ, DifferentiableAt ℝ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) (z : ℂ))
    (g : Gamma0Perm N) (z : ℍ) :
    hyperbolicDirichletDensity f (g • z) = hyperbolicDirichletDensity f z := by
  obtain ⟨a, ha, hag⟩ := g.property
  change modularPerm a = (g : ModularPermGroup) at hag
  let A := (a : GL (Fin 2) ℝ)
  have hA : ∀ w : ℍ, A • w = g • w := by
    intro w
    change A • w = (g : ModularPermGroup) • w
    rw [← hag, modularPerm_smul, ModularGroup.sl_moeb]
  have hInv : (fun w : ℍ => f (A • w)) = f := funext fun w => (congrArg f (hA w)).trans (hf g w)
  have hdet : A.val.det = 1 := (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) a).property
  have hEnergy := hyperbolicDirichletDensity_smul f A (hdet ▸ zero_lt_one) z (hD (A • z))
  rwa [hInv, hA z, eq_comm] at hEnergy

private theorem realLinearMap_mul_basis_pair (T U : ℂ →L[ℝ] ℂ) (v : ℂ) :
    T v * conj (U v) + T (v * I) * conj (U (v * I)) =
      (‖v‖ ^ 2 : ℝ) • (T 1 * conj (U 1) + T I * conj (U I)) := by
  have h₁ : v = v.re • (1 : ℂ) + v.im • I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have h₂ : v * I = (-v.im) • (1 : ℂ) + v.re • I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.real_smul]
  rw [congrArg T h₁, congrArg U h₁, h₂]
  simp only [map_add, map_smul]
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  push_cast
  ring

def hyperbolicDirichletPair (f g : ℍ → ℂ) (z : ℍ) : ℂ :=
  let D h := fderiv ℝ (fun w : ℂ => h (UpperHalfPlane.ofComplex w)) (z : ℂ)
  z.im ^ 2 • (D f 1 * conj (D g 1) + D f I * conj (D g I))

  
theorem hyperbolicDirichletPair_smul (f g : ℍ → ℂ) (A : GL (Fin 2) ℝ)
    (hA : 0 < A.val.det) (z : ℍ)
    (hf : DifferentiableAt ℝ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) ((A • z : ℍ) : ℂ))
    (hg : DifferentiableAt ℝ (fun w : ℂ => g (UpperHalfPlane.ofComplex w)) ((A • z : ℍ) : ℂ)) :
    hyperbolicDirichletPair (fun w => f (A • w)) (fun w => g (A • w)) z =
      hyperbolicDirichletPair f g (A • z) := by
  let T := fderiv ℝ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) ((A • z : ℍ) : ℂ)
  let U := fderiv ℝ (fun w : ℂ => g (UpperHalfPlane.ofComplex w)) ((A • z : ℍ) : ℂ)
  let v : ℂ := A.val.det / (UpperHalfPlane.denom A z) ^ 2
  simp only [hyperbolicDirichletPair]
  rw [(hasFDerivAt_modularPullback f A hA z hf).fderiv, (hasFDerivAt_modularPullback g A hA z hg).fderiv]
  change z.im ^ 2 • (T (1 * v) * conj (U (1 * v)) + T (I * v) * conj (U (I * v))) =
    (A • z).im ^ 2 • (T 1 * conj (U 1) + T I * conj (U I))
  rw [one_mul, mul_comm I v, realLinearMap_mul_basis_pair, smul_smul]
  have hIm : (A • z).im = A.val.det * z.im / Complex.normSq (UpperHalfPlane.denom A z) := by
    rw [UpperHalfPlane.im_smul_eq_div_normSq]
    change |A.val.det| * z.im / _ = _
    rw [abs_of_pos hA]
  have hNorm : ‖v‖ = A.val.det / Complex.normSq (UpperHalfPlane.denom A z) := by
    simp only [v, norm_div, Complex.norm_real, Real.norm_of_nonneg hA.le, norm_pow, Complex.normSq_eq_norm_sq]
  rw [← mul_pow, hIm, hNorm]
  congr 2
  ring

theorem hyperbolicDirichletDensity_chart_bound (N : ℕ) [NeZero N] {K : Set ℍ} (hK : IsCompact K)
    {a b : ℝ} (ha : 0 < a) (hIm : ∀ z ∈ K, z.im ∈ Icc a b) :
    ∃ J : ℕ, ∀ f : ℍ → ℂ, (∀ (g : Gamma0Perm N) (z : ℍ), f (g • z) = f z) →
      (∀ z : ℍ, DifferentiableAt ℝ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) (z : ℂ)) →
      (∫⁻ z in K, ENNReal.ofReal (hyperbolicDirichletDensity f z)) ≤
        (J : ℝ≥0∞) * ∫⁻ z in gamma0FundamentalDomain N, ENNReal.ofReal (hyperbolicDirichletDensity f z) := by
  obtain ⟨J, hJ⟩ := gamma0_compact_chart_lintegral_le N hK ha hIm
  refine ⟨J, fun f hf hD => hJ _ fun g z => ?_⟩
  rw [hyperbolicDirichletDensity_gamma0_invariant N f hf hD g z]

theorem dirichlet_partials_in_coordinates (f : ℍ → ℂ) (z : ℍ)
    (hf : DifferentiableAt ℝ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) (z : ℂ)) :
    let D := fderiv ℝ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) (z : ℂ)
    HasDerivAt (fun x : ℝ => f (upperFromCoordinates (x, z.im))) (D 1) z.re ∧
      HasDerivAt (fun y : ℝ => f (upperFromCoordinates (z.re, y))) (D I) z.im := by
  let F (w : ℂ) := f (UpperHalfPlane.ofComplex w)
  let H (x : ℝ) := (x : ℂ) + (z.im : ℂ) * I
  let V (y : ℝ) := (z.re : ℂ) + (y : ℂ) * I
  have hcast (x : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt (x := x)
  have hH : HasDerivAt H 1 z.re := (hcast z.re).add_const _
  have hV : HasDerivAt V I z.im := by
    simpa only [one_mul] using ((hcast z.im).mul_const I).const_add (z.re : ℂ)
  have hHz : H z.re = (z : ℂ) := by apply Complex.ext <;> simp [H, Complex.mul_re, Complex.mul_im]
  have hVz : V z.im = (z : ℂ) := by apply Complex.ext <;> simp [V, Complex.mul_re, Complex.mul_im]
  have hHeq : (fun x : ℝ => f (upperFromCoordinates (x, z.im))) = F ∘ H := by
    funext x
    change f (UpperHalfPlane.ofComplex ⟨x, z.im⟩) = f (UpperHalfPlane.ofComplex (H x))
    congr 2
    apply Complex.ext <;> simp [H, Complex.mul_re, Complex.mul_im]
  have hVeq : (fun y : ℝ => f (upperFromCoordinates (z.re, y))) = F ∘ V := by
    funext y
    change f (UpperHalfPlane.ofComplex ⟨z.re, y⟩) = f (UpperHalfPlane.ofComplex (V y))
    congr 2
    apply Complex.ext <;> simp [V, Complex.mul_re, Complex.mul_im]
  constructor
  · rw [hHeq]
    have hDF : HasFDerivAt F (fderiv ℝ F (z : ℂ)) (H z.re) := hHz.symm ▸ hf.hasFDerivAt
    exact hDF.comp_hasDerivAt z.re hH
  · rw [hVeq]
    have hDF : HasFDerivAt F (fderiv ℝ F (z : ℂ)) (V z.im) := hVz.symm ▸ hf.hasFDerivAt
    exact hDF.comp_hasDerivAt z.im hV

 
 
theorem hyperbolicDirichletDensity_lintegral_coordinates (f : ℍ → ℂ) {S : Set ℍ}
    (hS : MeasurableSet S) (hf : Measurable (fun z => ENNReal.ofReal (hyperbolicDirichletDensity f z))) :
    (∫⁻ z in S, ENNReal.ofReal (hyperbolicDirichletDensity f z)) =
      ∫⁻ p in upperCoordinates '' S,
        let D := fderiv ℝ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) ↑(upperFromCoordinates p)
        ENNReal.ofReal (‖D 1‖ ^ 2 + ‖D I‖ ^ 2) := by
  rw [hyperbolic_setLIntegral_coordinates hS _ hf]
  have he : MeasurableEmbedding upperCoordinates :=
    Complex.measurableEquivRealProd.measurableEmbedding.comp UpperHalfPlane.measurableEmbedding_coe
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (ℝ × ℝ))) (he.measurableSet_image.mpr hS)] with p hp
  obtain ⟨z, hz, rfl⟩ := hp
  rw [upperFromCoordinates_upperCoordinates, hyperbolicDirichletDensity]
  change ENNReal.ofReal (z.im ^ 2)⁻¹ * ENNReal.ofReal (z.im ^ 2 * _) = ENNReal.ofReal _
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ z.im_pos.ne'), one_mul]

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspidalTail

-/
section
open MeasureTheory Set Filter
open scoped ENNReal

namespace Goldbach.Dyadic2k.HighModulus.R13Mass

theorem integral_unitInterval_norm_sq_le {g : ℝ → ℂ} (hg : Continuous g) :
    (∫ x in (0 : ℝ)..1, ‖g x‖) ^ 2 ≤ ∫ x in (0 : ℝ)..1, ‖g x‖ ^ 2 := by
  let L := ∫ x in (0 : ℝ)..1, ‖g x‖
  have hA : IntervalIntegrable (fun x => ‖g x‖ ^ 2) volume 0 1 := (hg.norm.pow 2).intervalIntegrable _ _
  have hB : IntervalIntegrable (fun x => (2 * L) * ‖g x‖) volume 0 1 := (continuous_const.mul hg.norm).intervalIntegrable _ _
  have hC : IntervalIntegrable (fun _ : ℝ => L ^ 2) volume 0 1 := continuous_const.intervalIntegrable _ _
  have h : 0 ≤ ∫ x in (0 : ℝ)..1, (‖g x‖ - L) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun x _ => sq_nonneg _)
  simp only [sub_sq, mul_assoc] at h
  rw [show (fun x => ‖g x‖ ^ 2 - 2 * (‖g x‖ * L) + L ^ 2) =
    (fun x => (‖g x‖ ^ 2 - (2 * L) * ‖g x‖) + L ^ 2) by funext x; ring] at h
  rw [intervalIntegral.integral_add (hA.sub hB) hC, intervalIntegral.integral_sub hA hB,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at h
  norm_num [RCLike.real_smul_eq_coe_mul] at h
  change 0 ≤ (∫ x in (0 : ℝ)..1, ‖g x‖ ^ 2) - 2 * L * L + L ^ 2 at h
  change L ^ 2 ≤ _
  nlinarith only [h]

 
 
theorem cuspidal_horizontal_norm_sq_le {f g : ℝ → ℂ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : Continuous g) (hzero : ∫ t in (0 : ℝ)..1, f t = 0) {x : ℝ} (hx : x ∈ Icc 0 1) :
    ‖f x‖ ^ 2 ≤ 4 * ∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2 := by
  let L := ∫ t in (0 : ℝ)..1, ‖g t‖
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hL : 0 ≤ L := intervalIntegral.integral_nonneg (by norm_num) (fun t _ => norm_nonneg _)
  have hPoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖f t - f 0‖ ≤ L := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hg.intervalIntegrable _ _)]
    exact (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
      (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 (Eventually.of_forall fun _ => norm_nonneg _)
        (hg.norm.intervalIntegrable _ _))
  have hDiff (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖f x - f t‖ ≤ 2 * L := by
    rw [show f x - f t = (f x - f 0) - (f t - f 0) by ring]
    exact (norm_sub_le _ _).trans (by linarith [hPoint x hx, hPoint t ht])
  have hMean : (∫ t in (0 : ℝ)..1, f x - f t) = f x := by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      hzero, intervalIntegral.integral_const]
    simp
  have hxf : ‖f x‖ ≤ 2 * L := by
    rw [← hMean]
    apply (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0 : ℝ) ≤ 1)).trans
    calc
      _ ≤ ∫ t in (0 : ℝ)..1, 2 * L := intervalIntegral.integral_mono_on (by norm_num)
        ((continuous_const.sub hc).norm.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) hDiff
      _ = 2 * L := by simp
  calc
    _ ≤ (2 * L) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxf _
    _ = 4 * L ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (integral_unitInterval_norm_sq_le hg) (by norm_num)

theorem cuspidal_horizontal_energy_bound {f g : ℝ → ℂ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : Continuous g) (a : ℝ) {w : ℝ} (hw : 0 < w) (hmean : ∫ x in a..(a + w), f x = 0) :
    (∫ x in a..(a + w), ‖f x‖ ^ 2) ≤ 4 * w ^ 2 * ∫ x in a..(a + w), ‖g x‖ ^ 2 := by
  let F (x : ℝ) := f (w * x + a)
  let G (x : ℝ) := w • g (w * x + a)
  have hF (x : ℝ) : HasDerivAt F (G x) x := by
    apply (hd (w * x + a)).scomp x
    simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul w).add_const a
  have hG : Continuous G := (hg.comp (by fun_prop)).const_smul w
  have hfC : Continuous F := continuous_iff_continuousAt.mpr fun x => (hF x).continuousAt
  have hzero : (∫ x in (0 : ℝ)..1, F x) = 0 := by
    simp only [F, intervalIntegral.integral_comp_mul_add _ hw.ne', mul_zero, zero_add, mul_one, add_comm w a, hmean, smul_zero]
  let B := 4 * ∫ x in (0 : ℝ)..1, ‖G x‖ ^ 2
  have hFInt : IntervalIntegrable (fun x => ‖F x‖ ^ 2) volume 0 1 := (hfC.norm.pow 2).intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on zero_le_one hFInt (intervalIntegrable_const (c := B))
    (fun x hx => cuspidal_horizontal_norm_sq_le hF hG hzero hx)
  rw [intervalIntegral.integral_const] at h
  norm_num at h
  change (∫ x in (0 : ℝ)..1, ‖f (w * x + a)‖ ^ 2) ≤ B at h
  rw [intervalIntegral.integral_comp_mul_add (fun x => ‖f x‖ ^ 2) hw.ne', mul_zero, zero_add,
    mul_one, add_comm w a, smul_eq_mul] at h
  have hB : B = 4 * w * ∫ x in a..(a + w), ‖g x‖ ^ 2 := by
    dsimp only [B, G]
    simp_rw [norm_smul, Real.norm_of_nonneg hw.le, mul_pow, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_comp_mul_add (fun x => ‖g x‖ ^ 2) hw.ne', mul_zero, zero_add,
      mul_one, add_comm w a, smul_eq_mul]
    field_simp [hw.ne']
  rw [hB] at h
  convert (inv_mul_le_iff₀ hw).mp h using 1
  ring

 
 
theorem cuspidal_tail_mass_le_of_width (F Fx : ℝ → ℝ → ℂ) {Y w : ℝ}
    (hY : 0 < Y) (hw : 0 < w) (a : ℝ)
    (hDx : ∀ y > Y, ∀ x, HasDerivAt (F y) (Fx y x) x)
    (hCx : ∀ y > Y, Continuous (Fx y)) (hmean : ∀ y > Y, ∫ x in a..(a + w), F y x = 0) :
    (∫⁻ y in Ioi Y, ENNReal.ofReal ((y ^ 2)⁻¹ * (∫ x in a..(a + w), ‖F y x‖ ^ 2))) ≤
      ENNReal.ofReal (4 * w ^ 2 / Y ^ 2) * (∫⁻ y in Ioi Y, ENNReal.ofReal (∫ x in a..(a + w), ‖Fx y x‖ ^ 2)) := by
  rw [← lintegral_const_mul' (ENNReal.ofReal (4 * w ^ 2 / Y ^ 2)) _ (by simp)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hyy : Y < y := hy
  let M := ∫ x in a..(a + w), ‖Fx y x‖ ^ 2
  have hM : 0 ≤ M := intervalIntegral.integral_nonneg (by linarith) (fun x _ => sq_nonneg _)
  have hbound := cuspidal_horizontal_energy_bound (hDx y hy) (hCx y hy) a hw (hmean y hy)
  rw [← ENNReal.ofReal_mul (show 0 ≤ 4 * w ^ 2 / Y ^ 2 by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hinv : (y ^ 2)⁻¹ ≤ (Y ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hY.le hyy.le _)
  calc
    _ ≤ (y ^ 2)⁻¹ * (4 * w ^ 2 * M) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ ≤ (Y ^ 2)⁻¹ * (4 * w ^ 2 * M) := mul_le_mul_of_nonneg_right hinv (by positivity)
    _ = _ := by ring

theorem cuspidal_tail_mass_le (F Fx : ℝ → ℝ → ℂ) {Y : ℝ} (hY : 0 < Y)
    (hDx : ∀ y > Y, ∀ x, HasDerivAt (F y) (Fx y x) x)
    (hCx : ∀ y > Y, Continuous (Fx y)) (hmean : ∀ y > Y, ∫ x in (0 : ℝ)..1, F y x = 0) :
    (∫⁻ y in Ioi Y, ENNReal.ofReal ((y ^ 2)⁻¹ * (∫ x in (0 : ℝ)..1, ‖F y x‖ ^ 2))) ≤
      ENNReal.ofReal (4 / Y ^ 2) * (∫⁻ y in Ioi Y, ENNReal.ofReal (∫ x in (0 : ℝ)..1, ‖Fx y x‖ ^ 2)) := by
  simpa only [zero_add, one_pow, mul_one] using
    cuspidal_tail_mass_le_of_width F Fx hY zero_lt_one 0 hDx hCx (by simpa using hmean)

end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspidalBandEnergy

-/
section
open MeasureTheory Set Filter
open scoped ENNReal UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

def cuspBand (a b Y : ℝ) : Set ℍ :=
  UpperHalfPlane.re ⁻¹' Ioc a b ∩ UpperHalfPlane.im ⁻¹' Ioi Y

theorem measurableSet_cuspBand (a b Y : ℝ) : MeasurableSet (cuspBand a b Y) :=
  (UpperHalfPlane.continuous_re.measurable measurableSet_Ioc).inter
    (UpperHalfPlane.continuous_im.measurable measurableSet_Ioi)

theorem upperCoordinates_cuspBand (a b : ℝ) {Y : ℝ} (hY : 0 ≤ Y) :
    upperCoordinates '' cuspBand a b Y = Ioc a b ×ˢ Ioi Y := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · rintro ⟨hx, hy⟩
    exact ⟨⟨⟨p.1, p.2⟩, hY.trans_lt (show Y < p.2 from hy)⟩, ⟨hx, hy⟩, rfl⟩

theorem cuspBand_lintegral_coordinates (a b : ℝ) {Y : ℝ} (hY : 0 ≤ Y)
    (F : ℍ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z in cuspBand a b Y, F z) = ∫⁻ y in Ioi Y, ENNReal.ofReal (y ^ 2)⁻¹ *
      (∫⁻ x in Ioc a b, F (upperFromCoordinates (x, y))) := by
  rw [hyperbolic_setLIntegral_coordinates (measurableSet_cuspBand a b Y) F hF,
    upperCoordinates_cuspBand a b hY, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hG : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ 2)⁻¹ * F (upperFromCoordinates p)) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul (hF.comp measurable_upperFromCoordinates)
  rw [lintegral_prod_symm' _ hG]
  apply lintegral_congr
  intro y
  exact lintegral_const_mul' (ENNReal.ofReal (y ^ 2)⁻¹) _ ENNReal.ofReal_ne_top

theorem continuous_horocycle {y : ℝ} (hy : 0 < y) :
    Continuous (fun x : ℝ => upperFromCoordinates (x, y)) := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  have h (x : ℝ) : (upperFromCoordinates (x, y) : ℂ) = ⟨x, y⟩ := by
    simp [upperFromCoordinates, UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨x, y⟩) hy]
  simp_rw [Function.comp_def, h]
  exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)

private theorem lintegral_horocycle_norm_sq {g : ℝ → ℂ} (hg : Continuous g) (a : ℝ) {w : ℝ} (hw : 0 < w) :
    (∫⁻ x in Ioc a (a + w), ENNReal.ofReal (‖g x‖ ^ 2)) =
      ENNReal.ofReal (∫ x in a..(a + w), ‖g x‖ ^ 2) := by
  have hle : a ≤ a + w := by linarith
  have hInt : IntervalIntegrable (fun x => ‖g x‖ ^ 2) volume a (a + w) :=
    (hg.norm.pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_of_le hle]
  exact (ofReal_integral_eq_lintegral_ofReal hInt.1
    (Eventually.of_forall fun _ => sq_nonneg _)).symm

 
 
theorem cuspidal_band_mass_le_energy (f : ℍ → ℂ) (hf : Continuous f)
    (hd : ∀ z : ℍ, DifferentiableAt ℝ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) (z : ℂ))
    (hxC : Continuous (fun z : ℍ => fderiv ℝ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) (z : ℂ) 1))
    (hyC : Continuous (fun z : ℍ => fderiv ℝ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) (z : ℂ) Complex.I))
    (a : ℝ) {w Y : ℝ} (hw : 0 < w) (hY : 0 < Y)
    (hMean : ∀ y > Y, ∫ x in a..(a + w), f (upperFromCoordinates (x, y)) = 0) :
    (∫⁻ z in cuspBand a (a + w) Y, ENNReal.ofReal (‖f z‖ ^ 2)) ≤ ENNReal.ofReal (4 * w ^ 2 / Y ^ 2) *
      (∫⁻ z in cuspBand a (a + w) Y, ENNReal.ofReal (hyperbolicDirichletDensity f z)) := by
  let F (y x : ℝ) := f (upperFromCoordinates (x, y))
  let Dx (z : ℍ) := fderiv ℝ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) (z : ℂ) 1
  let Dy (z : ℍ) := fderiv ℝ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) (z : ℂ) Complex.I
  let Fx (y x : ℝ) := Dx (upperFromCoordinates (x, y))
  have hFcont (y : ℝ) (hy : Y < y) : Continuous (F y) := hf.comp (continuous_horocycle (hY.trans hy))
  have hFxcont (y : ℝ) (hy : Y < y) : Continuous (Fx y) := hxC.comp (continuous_horocycle (hY.trans hy))
  have hDx (y : ℝ) (hy : Y < y) (x : ℝ) : HasDerivAt (F y) (Fx y x) x := by
    let z : ℍ := ⟨⟨x, y⟩, hY.trans hy⟩
    have hZ : upperFromCoordinates (x, y) = z := UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨x, y⟩) (hY.trans hy)
    change HasDerivAt (F y) (Dx (upperFromCoordinates (x, y))) x
    rw [hZ]
    exact (dirichlet_partials_in_coordinates f z (hd z)).1
  have hMass :
      (∫⁻ z in cuspBand a (a + w) Y, ENNReal.ofReal (‖f z‖ ^ 2)) =
        ∫⁻ y in Ioi Y, ENNReal.ofReal ((y ^ 2)⁻¹ * (∫ x in a..(a + w), ‖F y x‖ ^ 2)) := by
    have hM : Measurable (fun z => ENNReal.ofReal (‖f z‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp (hf.norm.pow 2).measurable
    rw [cuspBand_lintegral_coordinates a _ hY.le _ hM]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hy
    rw [lintegral_horocycle_norm_sq (hFcont y hy) a hw, ENNReal.ofReal_mul (by positivity)]
  have hEnergy : Measurable (fun z => ENNReal.ofReal (hyperbolicDirichletDensity f z)) := by
    have hc : Continuous fun z => z.im ^ 2 * (‖Dx z‖ ^ 2 + ‖Dy z‖ ^ 2) :=
      (UpperHalfPlane.continuous_im.pow 2).mul ((hxC.norm.pow 2).add (hyC.norm.pow 2))
    exact ENNReal.measurable_ofReal.comp hc.measurable
  have hHorizontal :
      (∫⁻ y in Ioi Y, ENNReal.ofReal (∫ x in a..(a + w), ‖Fx y x‖ ^ 2)) ≤
        ∫⁻ z in cuspBand a (a + w) Y, ENNReal.ofReal (hyperbolicDirichletDensity f z) := by
    rw [hyperbolicDirichletDensity_lintegral_coordinates f (measurableSet_cuspBand a (a + w) Y) hEnergy,
      upperCoordinates_cuspBand a (a + w) hY.le, Measure.volume_eq_prod, ← Measure.prod_restrict]
    let G (p : ℝ × ℝ) := ENNReal.ofReal (‖Dx (upperFromCoordinates p)‖ ^ 2 + ‖Dy (upperFromCoordinates p)‖ ^ 2)
    change _ ≤ ∫⁻ p, G p ∂_
    have hG : Measurable G :=
      (ENNReal.measurable_ofReal.comp ((hxC.norm.pow 2).add (hyC.norm.pow 2)).measurable).comp
        measurable_upperFromCoordinates
    rw [lintegral_prod_symm' _ hG]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hy
    rw [← lintegral_horocycle_norm_sq (hFxcont y hy) a hw]
    exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))
  rw [hMass]
  apply (cuspidal_tail_mass_le_of_width F Fx hY hw a hDx hFxcont hMean).trans
  gcongr

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspidalTailDomain

-/
section
open MeasureTheory Set Filter
open scoped ENNReal MatrixGroups Pointwise UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

def modularCuspTail (Y : ℝ) : Set ℍ :=
  ModularGroup.fdo ∩ UpperHalfPlane.im ⁻¹' Ioi Y

def gamma0CuspTail (N : ℕ) (Y : ℝ) : Set ℍ :=
  ⋃ i, rightCosetRep (Gamma0Perm N) i • modularCuspTail Y

theorem gamma0FundamentalDomain_subset_core_union_tail (N : ℕ) (Y : ℝ) :
    gamma0FundamentalDomain N ⊆ gamma0TruncatedCore N Y ∪ gamma0CuspTail N Y := by
  intro z hz
  obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.mp hz
  by_cases h : w.im ≤ Y
  · exact Or.inl (mem_iUnion.mpr ⟨i, w, ⟨⟨hw.1.le, hw.2.le⟩, h⟩, rfl⟩)
  · exact Or.inr (mem_iUnion.mpr ⟨i, w, ⟨hw, lt_of_not_ge h⟩, rfl⟩)

private theorem modularCuspTail_ae_eq_cuspBand {Y : ℝ} (hY : 1 ≤ Y) :
    modularCuspTail Y =ᵐ[(volume : Measure ℍ)] cuspBand (-(1 / 2)) (1 / 2) Y := by
  have hBoundary : ∀ᵐ z ∂(volume : Measure ℍ), z.re ≠ 1 / 2 := by
    rw [ae_iff]
    simpa only [ne_eq, not_not] using volume_upperHalfPlane_vertical_line (1 / 2)
  filter_upwards [hBoundary] with z hz
  constructor
  · rintro ⟨hfd, hYz⟩
    obtain ⟨ha, hb⟩ := abs_lt.mp hfd.2
    exact ⟨⟨ha, hb.le⟩, hYz⟩
  · rintro ⟨⟨ha, hb⟩, hYz⟩
    have hIm : 1 < z.im := hY.trans_lt hYz
    have hnorm : 1 < Complex.normSq (z : ℂ) := by
      rw [Complex.normSq_apply]
      change 1 < z.re * z.re + z.im * z.im
      nlinarith only [sq_nonneg z.re,
        pow_lt_pow_left₀ hIm (show (0 : ℝ) ≤ 1 by norm_num) (show (2 : ℕ) ≠ 0 by norm_num)]
    exact ⟨⟨hnorm, abs_lt.mpr ⟨ha, lt_of_le_of_ne hb hz⟩⟩, hYz⟩

private def modularTranslation (j : ℤ) : ModularPermGroup := modularPerm (ModularGroup.T ^ j)

private theorem modularTranslation_smul_cuspBand (j : ℤ) (a b Y : ℝ) :
    modularTranslation j • cuspBand a b Y = cuspBand (a + j) (b + j) Y := by
  ext z
  constructor
  · rintro ⟨w, ⟨hwx, hwy⟩, rfl⟩
    change w.re ∈ Ioc a b at hwx
    change (modularTranslation j • w).re ∈ Ioc (a + j) (b + j) ∧ Y < (modularTranslation j • w).im
    simp only [modularTranslation, modularPerm_smul, ModularGroup.re_T_zpow_smul, ModularGroup.im_T_zpow_smul]
    exact ⟨⟨by linarith [hwx.1], by linarith [hwx.2]⟩, hwy⟩
  · rintro ⟨⟨hz₁, hz₂⟩, hzy⟩
    let w := modularTranslation (-j) • z
    refine ⟨w, ?_, ?_⟩
    · change w.re ∈ Ioc a b ∧ Y < w.im
      simp only [w, modularTranslation, modularPerm_smul, ModularGroup.re_T_zpow_smul,
        ModularGroup.im_T_zpow_smul, Int.cast_neg]
      exact ⟨⟨by linarith, by linarith⟩, hzy⟩
    · change modularPerm (ModularGroup.T ^ j) • (modularPerm (ModularGroup.T ^ (-j)) • z) = z
      rw [← mul_smul, ← modularPerm_zpow, ← modularPerm_zpow, zpow_neg, mul_inv_cancel, one_smul]

private theorem cuspBand_integerWidth_subset (N : ℕ) (Y : ℝ) :
    cuspBand (-(1 / 2)) (-(1 / 2) + (N : ℝ)) Y ⊆
      ⋃ j : Fin N, modularTranslation (j.val : ℤ) • cuspBand (-(1 / 2)) (1 / 2) Y := by
  intro z hz
  let a (j : ℕ) : ℝ := -(1 / 2) + j
  have hX : z.re ∈ Ioc (a 0) (a N) := by simpa [a] using hz.1
  obtain ⟨j, hj⟩ := mem_iUnion.mp (Ioc_subset_biUnion_Ioc N a hX)
  obtain ⟨hj', hjX⟩ := mem_iUnion.mp hj
  refine mem_iUnion.mpr ⟨⟨j, Finset.mem_range.mp hj'⟩, ?_⟩
  rw [modularTranslation_smul_cuspBand]
  have he : a (j + 1) = (1 / 2 : ℝ) + j := by dsimp only [a]; push_cast; ring
  exact ⟨by simpa only [a, Int.cast_natCast] using (he ▸ hjX), hz.2⟩

private theorem modularCuspTail_translate_lintegral_le (N : ℕ) (Y : ℝ) (g : ModularPermGroup)
    (F : ℍ → ℝ≥0∞) (hF : ∀ (h : Gamma0Perm N) (z : ℍ), F (h • z) = F z) :
    (∫⁻ z in g • modularCuspTail Y, F z) ≤ ∫⁻ z in gamma0FundamentalDomain N, F z := by
  let q := Quotient.mk (QuotientGroup.rightRel (Gamma0Perm N)) g
  let r := rightCosetRep (Gamma0Perm N) q
  have hq : Quotient.mk (QuotientGroup.rightRel (Gamma0Perm N)) r =
      Quotient.mk (QuotientGroup.rightRel (Gamma0Perm N)) g := Quotient.out_eq q
  let h : Gamma0Perm N := ⟨g * r⁻¹, QuotientGroup.rightRel_apply.mp (Quotient.exact hq)⟩
  have hg : g = h.val * r := by change g = g * r⁻¹ * r; group
  rw [hg, mul_smul, modular_lintegral_smul_set]
  change (∫⁻ z in r • modularCuspTail Y, F (h • z)) ≤ _
  simp_rw [hF h]
  apply lintegral_mono' ?_ le_rfl
  apply Measure.restrict_mono
  · rintro z ⟨w, hw, rfl⟩
    exact mem_iUnion.mpr ⟨q, w, hw.1, rfl⟩
  · rfl

 
 
theorem gamma0_cuspBand_translate_lintegral_le (N : ℕ) [NeZero N] {Y : ℝ} (hY : 1 ≤ Y)
    (g : ModularPermGroup) (F : ℍ → ℝ≥0∞) (hF : ∀ (h : Gamma0Perm N) (z : ℍ), F (h • z) = F z) :
    (∫⁻ z in g • cuspBand (-(1 / 2)) (-(1 / 2) + (N : ℝ)) Y, F z) ≤
      (N : ℝ≥0∞) * ∫⁻ z in gamma0FundamentalDomain N, F z := by
  let B := cuspBand (-(1 / 2)) (1 / 2) Y
  let T (j : Fin N) := g * modularTranslation (j.val : ℤ)
  have hSub : g • cuspBand (-(1 / 2)) (-(1 / 2) + (N : ℝ)) Y ⊆ ⋃ j, T j • B := by
    rintro z ⟨w, hw, rfl⟩
    obtain ⟨j, v, hv, rfl⟩ := mem_iUnion.mp (cuspBand_integerWidth_subset N Y hw)
    exact mem_iUnion.mpr ⟨j, v, hv, by simp [T, mul_smul]⟩
  have hLe (j : Fin N) : (∫⁻ z in T j • B, F z) ≤ ∫⁻ z in gamma0FundamentalDomain N, F z := by
    rw [modular_lintegral_smul_set, Measure.restrict_congr_set (modularCuspTail_ae_eq_cuspBand hY).symm,
      ← modular_lintegral_smul_set]
    exact modularCuspTail_translate_lintegral_le N Y (T j) F hF
  calc
    _ ≤ ∫⁻ z in ⋃ j, T j • B, F z := lintegral_mono' (Measure.restrict_mono hSub le_rfl) le_rfl
    _ ≤ ∑' j : Fin N, ∫⁻ z in T j • B, F z := lintegral_iUnion_le _ _
    _ ≤ ∑' _ : Fin N, ∫⁻ z in gamma0FundamentalDomain N, F z := tsum_le_tsum hLe
    _ = _ := by simp [tsum_fintype, nsmul_eq_mul]

theorem gamma0_unitCuspBand_lintegral_le (N : ℕ) {Y : ℝ} (hY : 1 ≤ Y)
    (F : ℍ → ℝ≥0∞) (hF : ∀ (h : Gamma0Perm N) (z : ℍ), F (h • z) = F z) :
    (∫⁻ z in cuspBand 0 1 Y, F z) ≤ 2 * ∫⁻ z in gamma0FundamentalDomain N, F z := by
  let B := cuspBand (-(1 / 2)) (1 / 2) Y
  let T := modularTranslation 1
  have hShift : T • B = cuspBand (1 / 2) (3 / 2) Y := by
    dsimp only [T, B]
    rw [modularTranslation_smul_cuspBand]
    norm_num
  have hSub : cuspBand 0 1 Y ⊆ B ∪ T • B := by
    intro z hz
    have hz' : z.re ∈ Ioc (0 : ℝ) 1 ∧ Y < z.im := hz
    rw [hShift]
    by_cases hx : z.re ≤ 1 / 2
    · exact Or.inl ⟨⟨by linarith [hz'.1.1], hx⟩, hz'.2⟩
    · exact Or.inr ⟨⟨lt_of_not_ge hx, by linarith [hz'.1.2]⟩, hz'.2⟩
  have hLe (g : ModularPermGroup) : (∫⁻ z in g • B, F z) ≤ ∫⁻ z in gamma0FundamentalDomain N, F z := by
    rw [modular_lintegral_smul_set, Measure.restrict_congr_set (modularCuspTail_ae_eq_cuspBand hY).symm,
      ← modular_lintegral_smul_set]
    exact modularCuspTail_translate_lintegral_le N Y g F hF
  calc
    _ ≤ ∫⁻ z in B ∪ T • B, F z := lintegral_mono' (Measure.restrict_mono hSub le_rfl) le_rfl
    _ ≤ (∫⁻ z in B, F z) + ∫⁻ z in T • B, F z := lintegral_union_le F B (T • B)
    _ ≤ _ := by
      rw [two_mul]
      exact add_le_add (by simpa only [one_smul] using hLe 1) (hLe T)

 
 
theorem gamma0_cuspTail_mass_le_energy (N : ℕ) [NeZero N] {Y : ℝ} (hY : 1 ≤ Y) (f : ℍ → ℂ)
    (hf : Continuous f) (hInv : ∀ (g : Gamma0Perm N) (z : ℍ), f (g • z) = f z)
    (hD : ∀ z : ℍ, DifferentiableAt ℝ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) (z : ℂ))
    (hDC : Continuous (fun z : ℍ => fderiv ℝ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) (z : ℂ)))
    (hMean : ∀ (g : ModularPermGroup) y, Y < y →
      ∫ x in (-(1 / 2) : ℝ)..(-(1 / 2) + (N : ℝ)), f (g • upperFromCoordinates (x, y)) = 0) :
    (∫⁻ z in gamma0CuspTail N Y, ENNReal.ofReal (‖f z‖ ^ 2)) ≤
      (Nat.card (Quotient (QuotientGroup.rightRel (Gamma0Perm N))) : ℝ≥0∞) *
        (ENNReal.ofReal (4 * (N : ℝ) ^ 2 / Y ^ 2) *
          ((N : ℝ≥0∞) * ∫⁻ z in gamma0FundamentalDomain N, ENNReal.ofReal (hyperbolicDirichletDensity f z))) := by
  let S := modularCuspTail Y
  let B := cuspBand (-(1 / 2)) (-(1 / 2) + (N : ℝ)) Y
  let E (z : ℍ) := ENNReal.ofReal (hyperbolicDirichletDensity f z)
  let F (z : ℍ) := ENNReal.ofReal (‖f z‖ ^ 2)
  let C := ENNReal.ofReal (4 * (N : ℝ) ^ 2 / Y ^ 2)
  let L := (N : ℝ≥0∞) * ∫⁻ z in gamma0FundamentalDomain N, E z
  have hY' : 0 < Y := zero_lt_one.trans_le hY
  have hN : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hS : S ⊆ B := by
    intro z hz
    obtain ⟨hl, hr⟩ := abs_lt.mp hz.1.2
    have hu : z.re ≤ -(1 / 2 : ℝ) + (N : ℝ) := by
      have hNN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
      linarith
    exact ⟨⟨hl, hu⟩, hz.2⟩
  have hE (g : Gamma0Perm N) (z : ℍ) : E (g • z) = E z := by
    exact congrArg ENNReal.ofReal (hyperbolicDirichletDensity_gamma0_invariant N f hInv hD g z)
  have hLocal (g : ModularPermGroup) : (∫⁻ z in g • S, F z) ≤ C * L := by
    obtain ⟨γ, hγ⟩ := modularPerm_surjective g
    let A := (γ : GL (Fin 2) ℝ)
    have hA (z : ℍ) : A • z = g • z := by
      rw [← hγ, modularPerm_smul, ModularGroup.sl_moeb]
    have hdet : 0 < A.val.det := by
      exact (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).property ▸ zero_lt_one
    have hPull := cuspidal_band_mass_le_energy (fun z => f (A • z)) (hf.comp (continuous_const_smul A))
      (fun z => differentiableAt_modularPullback f A hdet z (hD (A • z)))
      (continuous_fderiv_modularPullback_apply f A hdet 1 hD hDC)
      (continuous_fderiv_modularPullback_apply f A hdet Complex.I hD hDC)
      (-(1 / 2)) hN hY' (by simpa only [hA] using hMean g)
    change (∫⁻ z in B, ENNReal.ofReal (‖f (A • z)‖ ^ 2)) ≤ C *
      (∫⁻ z in B, ENNReal.ofReal (hyperbolicDirichletDensity (fun w => f (A • w)) z)) at hPull
    simp_rw [hyperbolicDirichletDensity_smul f A hdet _ (hD _), hA] at hPull
    change (∫⁻ z in B, F (g • z)) ≤ C * (∫⁻ z in B, E (g • z)) at hPull
    rw [← modular_lintegral_smul_set, ← modular_lintegral_smul_set] at hPull
    calc
      _ ≤ ∫⁻ z in g • B, F z := lintegral_mono' (Measure.restrict_mono (image_mono hS) le_rfl) le_rfl
      _ ≤ C * (∫⁻ z in g • B, E z) := hPull
      _ ≤ _ := by gcongr; exact gamma0_cuspBand_translate_lintegral_le N hY g E hE
  let ι := Quotient (QuotientGroup.rightRel (Gamma0Perm N))
  let _ : Fintype ι := Fintype.ofFinite ι
  calc
    _ ≤ ∑' i : ι, ∫⁻ z in rightCosetRep (Gamma0Perm N) i • S, F z := lintegral_iUnion_le _ _
    _ ≤ ∑' _ : ι, C * L := tsum_le_tsum fun i => hLocal (rightCosetRep (Gamma0Perm N) i)
    _ = _ := by simp [tsum_fintype, nsmul_eq_mul, Nat.card_eq_fintype_card, ι, C, L, E]

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspChartComparison

-/
section
open MeasureTheory Set Filter
open scoped ENNReal UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

theorem exists_positive_square_cover_of_isCompact {K : Set ℍ} (hK : IsCompact K) :
    ∃ s t ℓ : ℝ, 0 < s ∧ 0 < ℓ ∧
      K ⊆ upperCoordinates ⁻¹' (Ioc t (t + ℓ) ×ˢ Ioc s (s + ℓ)) := by
  rcases K.eq_empty_or_nonempty with h | hK₀
  · exact ⟨1, 0, 1, zero_lt_one, zero_lt_one, h ▸ empty_subset _⟩
  obtain ⟨z₀, hz₀, hMin⟩ := hK.exists_isMinOn hK₀ UpperHalfPlane.continuous_im.continuousOn
  obtain ⟨M, hM⟩ := (hK.image UpperHalfPlane.continuous_coe.norm).bddAbove
  let B := max 1 M
  let s := z₀.im / 2
  let t := -B - 1
  let ℓ := 2 * B + 2
  have hB : 1 ≤ B := le_max_left _ _
  have hS : 0 < s := half_pos z₀.im_pos
  have hL : 0 < ℓ := by dsimp only [ℓ]; linarith
  refine ⟨s, t, ℓ, hS, hL, ?_⟩
  intro z hz
  have hNorm : ‖(z : ℂ)‖ ≤ B := (hM (mem_image_of_mem _ hz)).trans (le_max_right _ _)
  have hRe : |z.re| ≤ B := (Complex.abs_re_le_norm (z : ℂ)).trans hNorm
  have hIm : z.im ≤ B := (le_abs_self _).trans ((Complex.abs_im_le_norm (z : ℂ)).trans hNorm)
  have hLow : z₀.im ≤ z.im := hMin hz
  obtain ⟨hRe₁, hRe₂⟩ := abs_le.mp hRe
  change (t < z.re ∧ z.re ≤ t + ℓ) ∧ s < z.im ∧ z.im ≤ s + ℓ
  dsimp only [s, t, ℓ] at hS ⊢
  exact ⟨⟨by linarith, by linarith⟩, by linarith [z₀.im_pos], by linarith [z₀.im_pos]⟩

theorem compact_positive_square_lift (s t ℓ : ℝ) (hs : 0 < s) :
    IsCompact (upperCoordinates ⁻¹' (Icc t (t + ℓ) ×ˢ Icc s (s + ℓ))) := by
  let S := Icc t (t + ℓ) ×ˢ Icc s (s + ℓ)
  have hCont : ContinuousOn upperFromCoordinates S := by
    apply UpperHalfPlane.ofComplex.continuousOn.comp Complex.equivRealProdCLM.symm.continuous.continuousOn
    intro p hp
    exact ⟨⟨⟨p.1, p.2⟩, hs.trans_le hp.2.1⟩, mem_univ _, rfl⟩
  convert (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hCont using 1
  ext z
  constructor
  · intro hz
    exact ⟨upperCoordinates z, hz, upperFromCoordinates_upperCoordinates z⟩
  · rintro ⟨p, hp, rfl⟩
    change upperCoordinates (upperFromCoordinates p) ∈ S
    rw [upperFromCoordinates, UpperHalfPlane.ofComplex_apply_of_im_pos (hs.trans_le hp.2.1)]
    exact hp

theorem upperCoordinates_image_positive_square (s t ℓ : ℝ) (hs : 0 < s) :
    upperCoordinates '' (upperCoordinates ⁻¹' (Icc t (t + ℓ) ×ˢ Icc s (s + ℓ))) =
      Icc t (t + ℓ) ×ˢ Icc s (s + ℓ) := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · rintro ⟨hx, hy⟩
    exact ⟨⟨⟨p.1, p.2⟩, hs.trans_le hy.1⟩, ⟨hx, hy⟩, rfl⟩

theorem hyperbolic_chart_lintegral_le (F : ℍ → ℝ≥0∞) (hF : Measurable F)
    {S : Set ℍ} (hS : MeasurableSet S) {a : ℝ} (ha : 0 < a) (hIm : ∀ z ∈ S, a ≤ z.im) :
    (∫⁻ z in S, F z) ≤ ENNReal.ofReal (a ^ 2)⁻¹ * ∫⁻ p in upperCoordinates '' S, F (upperFromCoordinates p) := by
  rw [hyperbolic_setLIntegral_coordinates hS F hF, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have he : MeasurableEmbedding upperCoordinates :=
    Complex.measurableEquivRealProd.measurableEmbedding.comp UpperHalfPlane.measurableEmbedding_coe
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (ℝ × ℝ))) (he.measurableSet_image.mpr hS)] with p hp
  obtain ⟨z, hz, rfl⟩ := hp
  gcongr
  exact hIm z hz

theorem euclidean_chart_lintegral_le (F : ℍ → ℝ≥0∞) (hF : Measurable F)
    {S : Set ℍ} (hS : MeasurableSet S) {b : ℝ} (hIm : ∀ z ∈ S, z.im ≤ b) :
    (∫⁻ p in upperCoordinates '' S, F (upperFromCoordinates p)) ≤ ENNReal.ofReal (b ^ 2) *
      ∫⁻ z in S, F z := by
  rw [hyperbolic_setLIntegral_coordinates hS F hF, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have he : MeasurableEmbedding upperCoordinates :=
    Complex.measurableEquivRealProd.measurableEmbedding.comp UpperHalfPlane.measurableEmbedding_coe
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (ℝ × ℝ))) (he.measurableSet_image.mpr hS)] with p hp
  obtain ⟨z, hz, rfl⟩ := hp
  change F (upperFromCoordinates (upperCoordinates z)) ≤
    ENNReal.ofReal (b ^ 2) * (ENNReal.ofReal (z.im ^ 2)⁻¹ * F (upperFromCoordinates (upperCoordinates z)))
  have h : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (b ^ 2) * ENNReal.ofReal (z.im ^ 2)⁻¹ := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ (sq_pos_of_pos z.im_pos)).mpr (by simpa using pow_le_pow_left₀ z.im_pos.le (hIm z hz) 2)
  rw [← mul_assoc, ← one_mul (F (upperFromCoordinates (upperCoordinates z)))]
  gcongr; simp

theorem gamma0_lintegral_le_chart_and_tail (N : ℕ) [NeZero N] (Y : ℝ)
    (F : ℍ → ℝ≥0∞) (hF : Measurable F) {s t ℓ : ℝ} (hs : 0 < s)
    (hChart : gamma0TruncatedCore N Y ⊆ upperCoordinates ⁻¹' (Ioc t (t + ℓ) ×ˢ Ioc s (s + ℓ))) :
    (∫⁻ z in gamma0FundamentalDomain N, F z) ≤
      ENNReal.ofReal (s ^ 2)⁻¹ * (∫⁻ p in Ioc t (t + ℓ) ×ˢ Ioc s (s + ℓ), F (upperFromCoordinates p)) +
        ∫⁻ z in gamma0CuspTail N Y, F z := by
  let K := gamma0TruncatedCore N Y
  let T := gamma0CuspTail N Y
  have hLower (z : ℍ) (hz : z ∈ K) : s ≤ z.im := ((hChart hz).2.1).le
  have hIm : upperCoordinates '' K ⊆ Ioc t (t + ℓ) ×ˢ Ioc s (s + ℓ) := image_subset_iff.mpr hChart
  calc
    _ ≤ ∫⁻ z in K ∪ T, F z := lintegral_mono'
      (Measure.restrict_mono (gamma0FundamentalDomain_subset_core_union_tail N Y) le_rfl) le_rfl
    _ ≤ (∫⁻ z in K, F z) + ∫⁻ z in T, F z := lintegral_union_le F K T
    _ ≤ _ := by
      apply add_le_add_left
      refine (hyperbolic_chart_lintegral_le F hF (gamma0TruncatedCore_isCompact N Y).measurableSet hs hLower).trans ?_
      gcongr

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspChartExtension

-/
section
open Set Filter
open scoped Topology UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

theorem exists_contDiff_extension_above_height (f : ℍ → ℂ)
    (hD : ∀ z : ℍ, DifferentiableAt ℝ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) (z : ℂ))
    (hDC : Continuous (fun z : ℍ => fderiv ℝ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) (z : ℂ)))
    {a : ℝ} (ha : 0 < a) :
    ∃ F : ℂ → ℂ, ContDiff ℝ 1 F ∧ ∀ z : ℍ, a ≤ z.im → F (z : ℂ) = f z := by
  let U := {z : ℂ | 0 < z.im}
  let g (z : ℂ) := f (UpperHalfPlane.ofComplex z)
  let ψ (z : ℂ) := Real.smoothTransition (2 * z.im / a - 1)
  let F (z : ℂ) := ψ z • g z
  have hU : IsOpen U := UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hG : ContDiffOn ℝ 1 g U := by
    apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hU).mpr
    refine ⟨?_, by simp, ?_⟩
    · intro z hz
      exact (hD ⟨z, hz⟩).differentiableWithinAt
    · rw [contDiffOn_zero]
      have hOf : ContinuousOn UpperHalfPlane.ofComplex U := by
        apply UpperHalfPlane.ofComplex.continuousOn.mono
        intro z hz
        exact ⟨⟨z, hz⟩, mem_univ _, rfl⟩
      have h := hDC.comp_continuousOn hOf
      apply h.congr
      intro z hz
      change 0 < z.im at hz
      rw [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  have hψ : ContDiff ℝ 1 ψ := by
    unfold ψ
    have hIm : ContDiff ℝ 1 (fun z : ℂ => z.im) := Complex.imCLM.contDiff
    exact Real.smoothTransition.contDiff.comp (by fun_prop)
  refine ⟨F, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro z
    by_cases hz : 0 < z.im
    · have hGz := hG.contDiffAt (hU.mem_nhds (show z ∈ U from hz))
      exact (hψ.contDiffAt (x := z)).smul hGz
    · have hzNear : ∀ᶠ w : ℂ in 𝓝 z, w.im < a / 2 :=
        Complex.continuous_im.continuousAt (Iio_mem_nhds ((not_lt.mp hz).trans_lt (half_pos ha)))
      have h0 : F =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hzNear] with w hw
        have hh : 2 * w.im / a ≤ 1 := (div_le_iff₀ ha).mpr (by linarith)
        simp [F, ψ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hh)]
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq h0
  · intro z hz
    have hh : 1 ≤ 2 * z.im / a - 1 := by
      have hlo : (2 : ℝ) ≤ 2 * z.im / a := (le_div_iff₀ ha).mpr (by linarith)
      linarith
    simp [F, ψ, g, Real.smoothTransition.one_of_one_le hh]

theorem fderiv_eq_of_extension_above_height (f : ℍ → ℂ) {F : ℂ → ℂ} {a : ℝ} (ha : 0 ≤ a)
    (hF : ∀ z : ℍ, a ≤ z.im → F (z : ℂ) = f z) {z : ℍ} (hz : a < z.im) :
    fderiv ℝ F (z : ℂ) = fderiv ℝ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) (z : ℂ) := by
  have hEq : F =ᶠ[𝓝 (z : ℂ)] fun w : ℂ => f (UpperHalfPlane.ofComplex w) := by
    have hN : ∀ᶠ w : ℂ in 𝓝 (z : ℂ), a < w.im :=
      Complex.continuous_im.continuousAt (Ioi_mem_nhds hz)
    filter_upwards [hN] with w hw
    have hw₀ : 0 < w.im := ha.trans_lt hw
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw₀]
    exact hF ⟨w, hw₀⟩ hw.le
  exact hEq.fderiv_eq

def complexChartProfile (F : ℂ → ℂ) (x y : ℝ) : ℂ := F ⟨x, y⟩

def complexChartPartial (F : ℂ → ℂ) (u : ℂ) (x y : ℝ) : ℂ := fderiv ℝ F ⟨x, y⟩ u

theorem continuous_complexChartProfile {F : ℂ → ℂ} (hF : Continuous F) :
    Continuous (Function.uncurry (complexChartProfile F)) :=
  hF.comp Complex.equivRealProdCLM.symm.continuous

theorem continuous_complexChartPartial {F : ℂ → ℂ} (hF : ContDiff ℝ 1 F) (u : ℂ) :
    Continuous (Function.uncurry (complexChartPartial F u)) := by
  have hD : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by norm_num)
  exact (hD.comp Complex.equivRealProdCLM.symm.continuous).clm_apply continuous_const

theorem hasDerivAt_complexChartProfile_vertical {F : ℂ → ℂ} (hF : ContDiff ℝ 1 F) (x y : ℝ) :
    HasDerivAt (complexChartProfile F x) (complexChartPartial F Complex.I x y) y := by
  let v (t : ℝ) := (x : ℂ) + (t : ℂ) * Complex.I
  have hcast : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt (x := y)
  have hv : HasDerivAt v Complex.I y := by simpa only [one_mul] using (hcast.mul_const Complex.I).const_add (x : ℂ)
  have he (t : ℝ) : v t = ⟨x, t⟩ := by
    apply Complex.ext <;> simp [v, Complex.mul_re, Complex.mul_im]
  have h := (hF.differentiable (by norm_num) (v y)).hasFDerivAt.comp_hasDerivAt y hv
  change HasDerivAt (fun t => F ⟨x, t⟩) (complexChartPartial F Complex.I x y) y
  simpa only [Function.comp_def, he, complexChartProfile, complexChartPartial] using h

theorem hasDerivAt_complexChartProfile_horizontal {F : ℂ → ℂ} (hF : ContDiff ℝ 1 F) (x y : ℝ) :
    HasDerivAt (fun t => complexChartProfile F t y) (complexChartPartial F 1 x y) x := by
  let v (t : ℝ) := (t : ℂ) + (y : ℂ) * Complex.I
  have hcast : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt (x := x)
  have hv : HasDerivAt v 1 x := hcast.add_const _
  have he (t : ℝ) : v t = ⟨t, y⟩ := by
    apply Complex.ext <;> simp [v, Complex.mul_re, Complex.mul_im]
  have h := (hF.differentiable (by norm_num) (v x)).hasFDerivAt.comp_hasDerivAt x hv
  simpa only [Function.comp_def, he, complexChartProfile, complexChartPartial] using h

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassTwoOldFourier

-/
section
open Filter MeasureTheory Set
open scoped Topology

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

private def fourierWave (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp ((-(n : ℂ) * (2 * ↑Real.pi * Complex.I)) * (x : ℂ))

def orbitFourier (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1, f x * fourierWave n x

theorem orbitFourier_eq_integral_mul_star_fourier (f : ℝ → ℂ) (n : ℤ) :
    orbitFourier f n = ∫ x in (0 : ℝ)..1, f x * star (fourier n (x : UnitAddCircle)) := by
  unfold orbitFourier
  apply intervalIntegral.integral_congr
  intro x _
  apply congrArg (f x * ·)
  rw [fourier_coe_apply]
  change fourierWave n x = (starRingEnd ℂ) (Complex.exp _)
  rw [← Complex.exp_conj]
  unfold fourierWave
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast,
    Complex.ofReal_one, div_one]
  ring

theorem orbitFourier_const_of_ne_zero (c : ℂ) {n : ℤ} (hn : n ≠ 0) :
    orbitFourier (fun _ => c) n = 0 := by
  let A := -(n : ℂ) * (2 * ↑Real.pi * Complex.I)
  have hA : A ≠ 0 := by
    dsimp only [A]
    exact mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hn)) (by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  have hExp : Complex.exp A = 1 := by
    simpa only [A, Int.cast_neg, mul_assoc] using Complex.exp_int_mul_two_pi_mul_I (-n)
  unfold orbitFourier
  change (∫ x in (0 : ℝ)..1, c * Complex.exp (A * (x : ℂ))) = 0
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hA]
  simp [hExp]

private theorem fourierWave_hasDerivAt (n : ℤ) (x : ℝ) :
    HasDerivAt (fourierWave n) (-(n : ℂ) * (2 * ↑Real.pi * Complex.I) * fourierWave n x) x := by
  have hcast : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := by
    exact Complex.ofRealCLM.hasDerivAt (x := x)
  let A := -(n : ℂ) * (2 * ↑Real.pi * Complex.I)
  have h := (hcast.const_mul A).cexp
  change HasDerivAt (fun t : ℝ => Complex.exp (A * (t : ℂ))) (A * Complex.exp (A * (x : ℂ))) x
  rw [mul_comm A]
  simpa only [mul_one] using h

theorem orbitFourier_horizontal_deriv {f f' : ℝ → ℂ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : Continuous f') (hper : f 1 = f 0) (n : ℤ) :
    orbitFourier f' n = ((n : ℂ) * (2 * ↑Real.pi * Complex.I)) * orbitFourier f n := by
  let K := (n : ℂ) * (2 * ↑Real.pi * Complex.I)
  have hfcont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hv : Continuous (fourierWave n) := continuous_iff_continuousAt.mpr fun x =>
    (fourierWave_hasDerivAt n x).continuousAt
  have hv' (x : ℝ) : HasDerivAt (fourierWave n) (-K * fourierWave n x) x := by
    simpa only [K, neg_mul] using fourierWave_hasDerivAt n x
  have hvcont : Continuous (fun x => -K * fourierWave n x) := continuous_const.mul hv
  have h := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt hfcont.continuousOn hv.continuousOn
    (fun x _ => hf x) (fun x _ => hv' x) (hf'.intervalIntegrable 0 1) (hvcont.intervalIntegrable 0 1)
  have hz : fourierWave n 0 = 1 := by simp [fourierWave]
  have ho : fourierWave n 1 = 1 := by
    simpa only [fourierWave, Complex.ofReal_one, mul_one, Int.cast_neg] using
      Complex.exp_int_mul_two_pi_mul_I (-n)
  have h₁ : IntervalIntegrable (fun x => f' x * fourierWave n x) volume 0 1 :=
    (hf'.mul hv).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun x => f x * (-K * fourierWave n x)) volume 0 1 :=
    (hfcont.mul hvcont).intervalIntegrable _ _
  rw [hz, ho, mul_one, mul_one, hper, sub_self, intervalIntegral.integral_add h₁ h₂] at h
  have hphase (x : ℝ) : f x * (-K * fourierWave n x) = -K * (f x * fourierWave n x) := by ring
  simp_rw [hphase, intervalIntegral.integral_const_mul] at h
  change (∫ x in (0 : ℝ)..1, f' x * fourierWave n x) = K * ∫ x in (0 : ℝ)..1, f x * fourierWave n x
  linear_combination h

theorem orbitFourier_horizontal_second_deriv {f f' f'' : ℝ → ℂ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hf'' : Continuous f'') (hper : f 1 = f 0) (hper' : f' 1 = f' 0) (n : ℤ) :
    orbitFourier f'' n = -((2 * ↑Real.pi * (n : ℂ)) ^ 2) * orbitFourier f n := by
  have hf'cont := continuous_iff_continuousAt.mpr (fun x => (hf' x).continuousAt)
  rw [orbitFourier_horizontal_deriv hf' hf'' hper', orbitFourier_horizontal_deriv hf hf'cont hper, ← mul_assoc]
  congr 1
  calc
    _ = (2 * ↑Real.pi * (n : ℂ)) ^ 2 * Complex.I ^ 2 := by ring
    _ = _ := by rw [Complex.I_sq, mul_neg_one]

set_option maxHeartbeats 800000 in
theorem orbitFourier_parameter_hasDerivAt (F F' : ℝ → ℝ → ℂ) (n : ℤ) (y : ℝ)
    (hF : ∀ y, Continuous (F y)) (hF' : Continuous (Function.uncurry F'))
    (hD : ∀ y x, HasDerivAt (fun y => F y x) (F' y x) y) :
    HasDerivAt (fun y => orbitFourier (F y) n) (orbitFourier (F' y) n) y := by
  let S := Icc (y - 1) (y + 1)
  let C (p : ℝ × ℝ) := ‖F' p.1 p.2 * fourierWave n p.2‖
  have hV : Continuous (fourierWave n) := continuous_iff_continuousAt.mpr fun x =>
    (fourierWave_hasDerivAt n x).continuousAt
  have hC : Continuous C := (hF'.mul (hV.comp continuous_snd)).norm
  have hK : IsCompact (S ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := (hK.image hC).bddAbove
  have hs : S ∈ 𝓝 y := Icc_mem_nhds (by linarith) (by linarith)
  have hcont (z : ℝ) : Continuous (fun x => F z x * fourierWave n x) := (hF z).mul hV
  have hcont' (z : ℝ) : Continuous (fun x => F' z x * fourierWave n x) :=
    (hF'.comp (continuous_const.prodMk continuous_id)).mul hV
  have hunif (x : ℝ) (hx : x ∈ uIoc (0 : ℝ) 1) (z : ℝ) (hz : z ∈ S) :
      ‖F' z x * fourierWave n x‖ ≤ M := by
    have hx' : x ∈ Icc (0 : ℝ) 1 := by
      simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc hx
    have hpair : (z, x) ∈ S ×ˢ Icc (0 : ℝ) 1 := ⟨hz, hx'⟩
    have hmem : C (z, x) ∈ C '' (S ×ˢ Icc (0 : ℝ) 1) := mem_image_of_mem C hpair
    exact hM hmem
  let P (z x : ℝ) := F z x * fourierWave n x
  let Q (z x : ℝ) := F' z x * fourierWave n x
  have hP : ∀ᶠ z : ℝ in 𝓝 y, AEStronglyMeasurable (P z) (volume.restrict (uIoc 0 1)) :=
    Eventually.of_forall (fun z => (hcont z).aestronglyMeasurable)
  have hQ : AEStronglyMeasurable (Q y) (volume.restrict (uIoc 0 1)) := (hcont' y).aestronglyMeasurable
  have hM' : IntervalIntegrable (fun _ : ℝ => M) volume 0 1 := intervalIntegrable_const
  have hPd : ∀ᵐ x : ℝ ∂volume, x ∈ uIoc 0 1 → ∀ z ∈ S, HasDerivAt (P · x) (Q z x) z :=
    Eventually.of_forall (fun x _ z _ => (hD z x).mul_const (fourierWave n x))
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := P) (F' := Q)
    hs hP ((hcont y).intervalIntegrable 0 1) hQ (Eventually.of_forall hunif) hM' hPd
  exact h.2

set_option maxHeartbeats 650000 in
  
theorem orbitFourier_parameter_hasDerivAt_of_pos (F F' : ℝ → ℝ → ℂ) (n : ℤ) {y : ℝ} (hy : 0 < y)
    (hF : ∀ t > 0, Continuous (F t)) (hF' : ContinuousOn (Function.uncurry F') {p : ℝ × ℝ | 0 < p.1})
    (hD : ∀ t > 0, ∀ x, HasDerivAt (fun t => F t x) (F' t x) t) :
    HasDerivAt (fun t => orbitFourier (F t) n) (orbitFourier (F' y) n) y := by
  let S := Icc (y / 2) (y + 1)
  let P (t x : ℝ) := F t x * fourierWave n x
  let Q (t x : ℝ) := F' t x * fourierWave n x
  have hs : S ∈ 𝓝 y := Icc_mem_nhds (by linarith) (by linarith)
  have hPos (t : ℝ) (ht : t ∈ S) : 0 < t := (show 0 < y / 2 by positivity).trans_le ht.1
  have hV : Continuous (fourierWave n) := continuous_iff_continuousAt.mpr fun x =>
    (fourierWave_hasDerivAt n x).continuousAt
  have hQ : ContinuousOn (Function.uncurry Q) {p : ℝ × ℝ | 0 < p.1} :=
    hF'.mul (hV.comp continuous_snd).continuousOn
  have hK : IsCompact (S ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hSub : S ×ˢ Icc (0 : ℝ) 1 ⊆ {p : ℝ × ℝ | 0 < p.1} := fun p hp => hPos p.1 hp.1
  let C (p : ℝ × ℝ) := ‖Q p.1 p.2‖
  have hC : ContinuousOn C (S ×ˢ Icc (0 : ℝ) 1) := (hQ.mono hSub).norm
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hC).bddAbove
  have hP (t : ℝ) (ht : 0 < t) : Continuous (P t) := (hF t ht).mul hV
  have hQy : Continuous (Q y) := by
    have hPair : Continuous (fun x : ℝ => (y, x)) := continuous_const.prodMk continuous_id
    have hMap : MapsTo (fun x : ℝ => (y, x)) univ {p : ℝ × ℝ | 0 < p.1} := fun _ _ => hy
    have hC := hF'.comp hPair.continuousOn hMap
    change ContinuousOn (F' y) univ at hC
    exact (continuousOn_univ.mp hC).mul hV
  have hunif (x : ℝ) (hx : x ∈ uIoc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ S) : ‖Q t x‖ ≤ M := by
    have hx' : x ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc hx
    have hp : (t, x) ∈ S ×ˢ Icc (0 : ℝ) 1 := ⟨ht, hx'⟩
    have hmem : C (t, x) ∈ C '' (S ×ˢ Icc (0 : ℝ) 1) := mem_image_of_mem C hp
    exact hM hmem
  have hMeas : ∀ᶠ t : ℝ in 𝓝 y, AEStronglyMeasurable (P t) (volume.restrict (uIoc 0 1)) := by
    filter_upwards [hs] with t ht
    exact (hP t (hPos t ht)).aestronglyMeasurable
  have hPd : ∀ᵐ x : ℝ ∂volume, x ∈ uIoc 0 1 → ∀ t ∈ S, HasDerivAt (P · x) (Q t x) t :=
    Eventually.of_forall (fun x _ t ht => (hD t (hPos t ht) x).mul_const (fourierWave n x))
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := P) (F' := Q)
    hs hMeas ((hP y hy).intervalIntegrable 0 1) hQy.aestronglyMeasurable (Eventually.of_forall hunif)
    intervalIntegrable_const hPd
  exact h.2

 
 
theorem orbitFourier_laplacian {f dx dxx dyy : ℝ → ℂ} {y : ℝ} (hy : 0 < y) (lam : ℂ) (n : ℤ)
    (hdx : ∀ x, HasDerivAt f (dx x) x) (hdxx : ∀ x, HasDerivAt dx (dxx x) x)
    (hcxx : Continuous dxx) (hper : f 1 = f 0) (hper' : dx 1 = dx 0)
    (hPDE : ∀ x, (y : ℂ) ^ 2 * (dxx x + dyy x) + lam * f x = 0) :
    orbitFourier dyy n = (((2 * ↑Real.pi * (n : ℂ)) ^ 2) - lam / (y : ℂ) ^ 2) * orbitFourier f n := by
  let D : ℂ := lam / (y : ℂ) ^ 2
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hyy (x : ℝ) : dyy x = -dxx x - D * f x := by
    apply (mul_left_cancel₀ (pow_ne_zero 2 hy'))
    dsimp only [D]
    field_simp [hy']
    linear_combination hPDE x
  have hWave : Continuous (fourierWave n) := continuous_iff_continuousAt.mpr fun x =>
    (fourierWave_hasDerivAt n x).continuousAt
  have hF : Continuous f := continuous_iff_continuousAt.mpr fun x => (hdx x).continuousAt
  have hIntegral : orbitFourier dyy n = -orbitFourier dxx n - D * orbitFourier f n := by
    unfold orbitFourier
    have hprod (x : ℝ) : dyy x * fourierWave n x =
        -(dxx x * fourierWave n x) - D * (f x * fourierWave n x) := by rw [hyy]; ring
    simp_rw [hprod]
    have h₁ : IntervalIntegrable (fun x => -(dxx x * fourierWave n x)) volume 0 1 :=
      (hcxx.mul hWave).neg.intervalIntegrable _ _
    have h₂ : IntervalIntegrable (fun x => D * (f x * fourierWave n x)) volume 0 1 :=
      (continuous_const.mul (hF.mul hWave)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  rw [hIntegral, orbitFourier_horizontal_second_deriv hdx hdxx hcxx hper hper']
  dsimp only [D]
  ring

 
 
theorem orbitFourier_maass_ode (F Fy Fyy : ℝ → ℝ → ℂ) {dx dxx : ℝ → ℂ}
    {y : ℝ} (hy : 0 < y) (lam : ℂ) (n : ℤ)
    (hF : ∀ y, Continuous (F y)) (hFy : Continuous (Function.uncurry Fy))
    (hFyy : Continuous (Function.uncurry Fyy))
    (hDy : ∀ y x, HasDerivAt (fun y => F y x) (Fy y x) y)
    (hDyy : ∀ y x, HasDerivAt (fun y => Fy y x) (Fyy y x) y)
    (hDx : ∀ x, HasDerivAt (F y) (dx x) x) (hDxx : ∀ x, HasDerivAt dx (dxx x) x)
    (hCxx : Continuous dxx) (hper : F y 1 = F y 0) (hper' : dx 1 = dx 0)
    (hPDE : ∀ x, (y : ℂ) ^ 2 * (dxx x + Fyy y x) + lam * F y x = 0) :
    deriv (deriv (fun a => orbitFourier (F a) n)) y =
      (((2 * ↑Real.pi * (n : ℂ)) ^ 2) - lam / (y : ℂ) ^ 2) * orbitFourier (F y) n := by
  have hfirst : deriv (fun a => orbitFourier (F a) n) = fun a => orbitFourier (Fy a) n :=
    funext fun a => (orbitFourier_parameter_hasDerivAt F Fy n a hF hFy hDy).deriv
  have hCy (a : ℝ) : Continuous (Fy a) := hFy.comp (continuous_const.prodMk continuous_id)
  rw [hfirst, (orbitFourier_parameter_hasDerivAt Fy Fyy n y hCy hFyy hDyy).deriv]
  exact orbitFourier_laplacian hy lam n hDx hDxx hCxx hper hper' hPDE

 

 
theorem wronskian_eq_zero_of_decay {f f' g g' q : ℝ → ℂ}
    (hF : ∀ x > 0, HasDerivAt f (f' x) x) (hG : ∀ x > 0, HasDerivAt g (g' x) x)
    (hF' : ∀ x > 0, HasDerivAt f' (q x * f x) x) (hG' : ∀ x > 0, HasDerivAt g' (q x * g x) x)
    (hf : Tendsto f atTop (𝓝 0)) (hf' : Tendsto f' atTop (𝓝 0))
    (hg : Tendsto g atTop (𝓝 0)) (hg' : Tendsto g' atTop (𝓝 0)) {y : ℝ} (hy : 0 < y) :
    f y * g' y - f' y * g y = 0 := by
  let W (x : ℝ) := f x * g' x - f' x * g x
  have hder (x : ℝ) (hx : 0 < x) : HasDerivAt W 0 x := by
    convert ((hF x hx).mul (hG' x hx)).sub ((hF' x hx).mul (hG x hx)) using 1
    ring
  have hconst (x : ℝ) (hx : 0 < x) : W x = W y :=
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
      (fun x hx => (hder x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hder x hx).deriv) hx hy
  have hlim : Tendsto W atTop (𝓝 0) := by simpa [W] using (hf.mul hg').sub (hf'.mul hg)
  have hlim' : Tendsto W atTop (𝓝 (W y)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (hconst x hx).symm
  exact tendsto_nhds_unique hlim' hlim

 
 
def normalizedU2 (F : ℝ → ℝ → ℂ) (y x : ℝ) : ℂ :=
  (↑(Real.sqrt 2) : ℂ)⁻¹ * (F (y / 2) (x / 2) + F (y / 2) ((x + 1) / 2))

def twiceDilated (F : ℝ → ℝ → ℂ) (y x : ℝ) : ℂ := F (2 * y) (2 * x)

 
 
def weightZeroHeckeTwo (F : ℝ → ℝ → ℂ) (y x : ℝ) : ℂ :=
  normalizedU2 F y x + (↑(Real.sqrt 2) : ℂ)⁻¹ * twiceDilated F y x

theorem normalizedU2_twiceDilated (F : ℝ → ℝ → ℂ)
    (hperiod : ∀ y x, F y (x + 1) = F y x) (y x : ℝ) :
    normalizedU2 (twiceDilated F) y x = (↑(Real.sqrt 2) : ℂ) * F y x := by
  have hs : (↑(Real.sqrt 2) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs₀ : (↑(Real.sqrt 2) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  rw [normalizedU2, twiceDilated, twiceDilated, show 2 * (y / 2) = y by ring,
    show 2 * (x / 2) = x by ring, show 2 * ((x + 1) / 2) = x + 1 by ring, hperiod,
    ← two_mul, ← mul_assoc, ← hs, pow_two, ← mul_assoc, inv_mul_cancel₀ hs₀, one_mul]

  
theorem normalizedU2_linear_twiceDilated (F : ℝ → ℝ → ℂ) (lam ξ ζ : ℂ)
    (hperiod : ∀ y x, F y (x + 1) = F y x)
    (heigen : ∀ y x, weightZeroHeckeTwo F y x = lam * F y x) (y x : ℝ) :
    normalizedU2 (fun y x => ξ * F y x + ζ * twiceDilated F y x) y x =
      (lam * ξ + (↑(Real.sqrt 2) : ℂ) * ζ) * F y x -
        ((↑(Real.sqrt 2) : ℂ)⁻¹ * ξ) * twiceDilated F y x := by
  have hlin : normalizedU2 (fun y x => ξ * F y x + ζ * twiceDilated F y x) y x =
      ξ * normalizedU2 F y x + ζ * normalizedU2 (twiceDilated F) y x := by
    simp only [normalizedU2]
    ring
  have he : normalizedU2 F y x = lam * F y x - (↑(Real.sqrt 2) : ℂ)⁻¹ * twiceDilated F y x := by
    exact eq_sub_of_add_eq (heigen y x)
  rw [hlin, normalizedU2_twiceDilated F hperiod, he]
  ring

private theorem fourierWave_half (n : ℤ) (x : ℝ) : fourierWave (2 * n) (x / 2) = fourierWave n x := by
  unfold fourierWave
  push_cast
  congr 1
  ring

private theorem fourierWave_shift_half (n : ℤ) (x : ℝ) :
    fourierWave (2 * n) ((x + 1) / 2) = fourierWave n x := by
  unfold fourierWave
  rw [show (-(↑(2 * n) : ℂ) * (2 * ↑Real.pi * Complex.I)) * ↑((x + 1) / 2) =
      (-(n : ℂ) * (2 * ↑Real.pi * Complex.I)) * ↑x + (↑(-n) : ℂ) * (2 * ↑Real.pi * Complex.I) by
    push_cast
    ring]
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem orbitFourier_normalizedU2 (F : ℝ → ℝ → ℂ) (y : ℝ) (hF : Continuous (F (y / 2))) (n : ℤ) :
    orbitFourier (normalizedU2 F y) n = (↑(Real.sqrt 2) : ℂ) * orbitFourier (F (y / 2)) (2 * n) := by
  let g (x : ℝ) := F (y / 2) x * fourierWave (2 * n) x
  have hg : Continuous g := by
    have hcont : Continuous (fourierWave (2 * n)) := by unfold fourierWave; fun_prop
    exact hF.mul hcont
  have hterm (x : ℝ) : normalizedU2 F y x * fourierWave n x =
      (↑(Real.sqrt 2) : ℂ)⁻¹ * (g (x / 2) + g ((x + 1) / 2)) := by
    unfold normalizedU2
    dsimp only [g]
    rw [fourierWave_shift_half, fourierWave_half]
    ring
  have hleft : (∫ x in (0 : ℝ)..1, g (x / 2)) = (2 : ℂ) * ∫ x in (0 : ℝ)..(1 / 2), g x := by
    rw [intervalIntegral.integral_comp_div (c := 2) _ (by norm_num)]
    simp [Complex.real_smul]
  have hright : (∫ x in (0 : ℝ)..1, g ((x + 1) / 2)) = (2 : ℂ) * ∫ x in (1 / 2 : ℝ)..1, g x := by
    rw [intervalIntegral.integral_comp_add_right (f := fun x => g (x / 2))]
    rw [intervalIntegral.integral_comp_div (c := 2) _ (by norm_num)]
    norm_num [Complex.real_smul]
  have hs : (↑(Real.sqrt 2) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs₀ : (↑(Real.sqrt 2) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  unfold orbitFourier
  simp_rw [hterm]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add,
    hleft, hright, ← mul_add,
    intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  · change (↑(Real.sqrt 2) : ℂ)⁻¹ * (2 * ∫ x in (0 : ℝ)..1, g x) = _
    rw [← mul_assoc, ← hs, pow_two, ← mul_assoc, inv_mul_cancel₀ hs₀, one_mul]
  · exact (hg.comp (by fun_prop)).intervalIntegrable _ _
  · exact (hg.comp (by fun_prop)).intervalIntegrable _ _

 
 
def maassVerticalCoefficient (F : ℝ → ℝ → ℂ) (y : ℝ) (n : ℤ) : ℂ :=
  (↑(Real.sqrt y) : ℂ)⁻¹ * orbitFourier (F y) n

theorem maassVerticalCoefficient_normalizedU2 (F : ℝ → ℝ → ℂ) {y : ℝ} (hy : 0 < y)
    (hF : Continuous (F (y / 2))) (n : ℤ) :
    maassVerticalCoefficient (normalizedU2 F) y n = maassVerticalCoefficient F (y / 2) (2 * n) := by
  have hprod : (↑(Real.sqrt 2) : ℂ) * (↑(Real.sqrt (y / 2)) : ℂ) = (↑(Real.sqrt y) : ℂ) := by
    exact_mod_cast (show Real.sqrt 2 * Real.sqrt (y / 2) = Real.sqrt y by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), show 2 * (y / 2) = y by ring])
  have hne : (↑(Real.sqrt (y / 2)) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by linarith)).ne'
  have hne' : (↑(Real.sqrt y) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hy).ne'
  unfold maassVerticalCoefficient
  rw [orbitFourier_normalizedU2 F y hF n, ← mul_assoc]
  congr 1
  field_simp [hne, hne']
  exact hprod

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspCellApproximation

-/
section
open MeasureTheory Set

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

private theorem norm_sq_unitIntervalIntegral_le {g : ℝ → ℂ} (hg : Continuous g) :
    ‖∫ x in (0 : ℝ)..1, g x‖ ^ 2 ≤ ∫ x in (0 : ℝ)..1, ‖g x‖ ^ 2 := by
  exact (pow_le_pow_left₀ (norm_nonneg _) (intervalIntegral.norm_integral_le_integral_norm zero_le_one) 2).trans
    (integral_unitInterval_norm_sq_le hg)

private theorem unitInterval_average_error {f g : ℝ → ℂ} (hD : ∀ x, HasDerivAt f (g x) x)
    (hg : Continuous g) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖f x - ∫ t in (0 : ℝ)..1, f t‖ ^ 2 ≤ 4 * ∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2 := by
  let M := ∫ t in (0 : ℝ)..1, f t
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hD x).continuousAt
  have hzero : (∫ t in (0 : ℝ)..1, f t - M) = 0 := by
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp [M]
  exact cuspidal_horizontal_norm_sq_le (fun x => (hD x).sub_const M) hg hzero hx

private theorem unitSquare_horizontalMean_hasDerivAt (F Fy : ℝ → ℝ → ℂ)
    (hF : ∀ y, Continuous (F y)) (hFy : Continuous (Function.uncurry Fy))
    (hDy : ∀ y x, HasDerivAt (fun y => F y x) (Fy y x) y) (y : ℝ) :
    HasDerivAt (fun y => ∫ x in (0 : ℝ)..1, F y x) (∫ x in (0 : ℝ)..1, Fy y x) y := by
  have h (f : ℝ → ℂ) : orbitFourier f 0 = ∫ x in (0 : ℝ)..1, f x := by
    rw [orbitFourier_eq_integral_mul_star_fourier]
    simp
  simpa only [h] using orbitFourier_parameter_hasDerivAt F Fy 0 y hF hFy hDy

private theorem continuous_unitIntervalIntegral {F : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) :
    Continuous (fun y => ∫ x in (0 : ℝ)..1, F y x) := by
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF _ _

 
 
theorem unitSquare_average_error (F Fx Fy : ℝ → ℝ → ℂ)
    (hFc : Continuous (Function.uncurry F)) (hFx : Continuous (Function.uncurry Fx))
    (hFy : Continuous (Function.uncurry Fy))
    (hDx : ∀ y x, HasDerivAt (F y) (Fx y x) x)
    (hDy : ∀ y x, HasDerivAt (fun y => F y x) (Fy y x) y) :
    let A := ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, F y x
    (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, ‖F y x - A‖ ^ 2) ≤
      8 * (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, ‖Fx y x‖ ^ 2) +
        8 * (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, ‖Fy y x‖ ^ 2) := by
  let M (y : ℝ) := ∫ x in (0 : ℝ)..1, F y x
  let My (y : ℝ) := ∫ x in (0 : ℝ)..1, Fy y x
  let A := ∫ y in (0 : ℝ)..1, M y
  let Ex (y : ℝ) := ∫ x in (0 : ℝ)..1, ‖Fx y x‖ ^ 2
  let Ey (y : ℝ) := ∫ x in (0 : ℝ)..1, ‖Fy y x‖ ^ 2
  have hF (y : ℝ) : Continuous (F y) := continuous_iff_continuousAt.mpr fun x => (hDx y x).continuousAt
  have hDxC (y : ℝ) : Continuous (Fx y) := hFx.comp (continuous_const.prodMk continuous_id)
  have hDyC (y : ℝ) : Continuous (Fy y) := hFy.comp (continuous_const.prodMk continuous_id)
  have hMd (y : ℝ) : HasDerivAt M (My y) y := unitSquare_horizontalMean_hasDerivAt F Fy hF hFy hDy y
  have hMyC : Continuous My := by
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFy _ _
  have hEx : Continuous Ex := continuous_unitIntervalIntegral (hFx.norm.pow 2)
  have hEy : Continuous Ey := continuous_unitIntervalIntegral (hFy.norm.pow 2)
  have hA (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : ‖M y - A‖ ^ 2 ≤ 4 * ∫ z in (0 : ℝ)..1, Ey z := by
    apply (unitInterval_average_error hMd hMyC hy).trans
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on zero_le_one ((hMyC.norm.pow 2).intervalIntegrable _ _)
        (hEy.intervalIntegrable _ _) (fun z _ => norm_sq_unitIntervalIntegral_le (hDyC z))) (by norm_num)
  have hPoint (y x : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) :
      ‖F y x - A‖ ^ 2 ≤ 8 * Ex y + 8 * ∫ z in (0 : ℝ)..1, Ey z := by
    let u := ‖F y x - M y‖
    let v := ‖M y - A‖
    have htriangle : ‖F y x - A‖ ≤ u + v := by
      rw [show F y x - A = (F y x - M y) + (M y - A) by ring]
      exact norm_add_le _ _
    have hmix := pow_le_pow_left₀ (norm_nonneg _) htriangle 2
    have hhorizontal : u ^ 2 ≤ 4 * Ex y := unitInterval_average_error (hDx y) (hDxC y) hx
    have hvertical : v ^ 2 ≤ 4 * ∫ z in (0 : ℝ)..1, Ey z := hA y hy
    nlinarith only [hmix, hhorizontal, hvertical, sq_nonneg (u - v)]
  let R (y : ℝ) := 8 * Ex y + 8 * ∫ z in (0 : ℝ)..1, Ey z
  have hR : Continuous R := (continuous_const.mul hEx).add continuous_const
  have hErr : Continuous (fun y => ∫ x in (0 : ℝ)..1, ‖F y x - A‖ ^ 2) :=
    continuous_unitIntervalIntegral ((hFc.sub continuous_const).norm.pow 2)
  change (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, ‖F y x - A‖ ^ 2) ≤ _
  calc
    _ ≤ ∫ y in (0 : ℝ)..1, R y := by
      apply intervalIntegral.integral_mono_on zero_le_one (hErr.intervalIntegrable _ _) (hR.intervalIntegrable _ _)
      intro y hy
      calc
        _ ≤ ∫ x in (0 : ℝ)..1, R y := intervalIntegral.integral_mono_on zero_le_one
          ((((hF y).sub (continuous_const (y := A))).norm.pow 2).intervalIntegrable _ _) intervalIntegrable_const
          (fun x hx => hPoint y x hy hx)
        _ = _ := by simp
    _ = _ := by
      unfold R
      have h₁ : IntervalIntegrable (fun y => 8 * Ex y) volume 0 1 :=
        ((continuous_const (y := (8 : ℝ))).mul hEx).intervalIntegrable _ _
      have h₂ : IntervalIntegrable (fun _ : ℝ => 8 * ∫ z in (0 : ℝ)..1, Ey z) volume 0 1 :=
        intervalIntegrable_const
      rw [intervalIntegral.integral_add h₁ h₂,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp [Ex, Ey]

private theorem integral_square_comp_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → ℝ → E) (a b : ℝ) {d : ℝ} (hd : d ≠ 0) :
    (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, F (d * y + a) (d * x + b)) =
      (d ^ 2)⁻¹ • (∫ y in a..(a + d), ∫ x in b..(b + d), F y x) := by
  simp_rw [intervalIntegral.integral_comp_mul_add (c := d) _ hd, mul_zero, zero_add, mul_one]
  rw [intervalIntegral.integral_smul,
    intervalIntegral.integral_comp_mul_add (fun y => ∫ x in b..(d + b), F y x) hd,
    mul_zero, zero_add, mul_one,
    smul_smul, ← mul_inv, ← pow_two, add_comm d a, add_comm d b]

 
 
theorem square_average_error (F Fx Fy : ℝ → ℝ → ℂ)
    (hF : Continuous (Function.uncurry F)) (hFx : Continuous (Function.uncurry Fx))
    (hFy : Continuous (Function.uncurry Fy))
    (hDx : ∀ y x, HasDerivAt (F y) (Fx y x) x)
    (hDy : ∀ y x, HasDerivAt (fun y => F y x) (Fy y x) y)
    (a b : ℝ) {d : ℝ} (hd : 0 < d) :
    let A := (d ^ 2)⁻¹ • (∫ y in a..(a + d), ∫ x in b..(b + d), F y x)
    (∫ y in a..(a + d), ∫ x in b..(b + d), ‖F y x - A‖ ^ 2) ≤
      8 * d ^ 2 * ((∫ y in a..(a + d), ∫ x in b..(b + d), ‖Fx y x‖ ^ 2) +
        (∫ y in a..(a + d), ∫ x in b..(b + d), ‖Fy y x‖ ^ 2)) := by
  let T (y x : ℝ) := F (d * y + a) (d * x + b)
  let Tx (y x : ℝ) := d • Fx (d * y + a) (d * x + b)
  let Ty (y x : ℝ) := d • Fy (d * y + a) (d * x + b)
  have hmap : Continuous (fun p : ℝ × ℝ => (d * p.1 + a, d * p.2 + b)) := by fun_prop
  have hT : Continuous (Function.uncurry T) := hF.comp hmap
  have hTx : Continuous (Function.uncurry Tx) := (hFx.comp hmap).const_smul d
  have hTy : Continuous (Function.uncurry Ty) := (hFy.comp hmap).const_smul d
  have hAff (p t : ℝ) : HasDerivAt (fun x : ℝ => d * x + p) d t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul d).add_const p
  have hX (y x : ℝ) : HasDerivAt (T y) (Tx y x) x := by
    exact (hDx (d * y + a) (d * x + b)).scomp x (hAff b x)
  have hY (y x : ℝ) : HasDerivAt (fun y => T y x) (Ty y x) y := by
    exact (hDy (d * y + a) (d * x + b)).scomp y (hAff a y)
  have h := unitSquare_average_error T Tx Ty hT hTx hTy hX hY
  change (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
    ‖F (d * y + a) (d * x + b) - ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, T y x‖ ^ 2) ≤ _ at h
  have hmean : (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, T y x) =
      (d ^ 2)⁻¹ • (∫ y in a..(a + d), ∫ x in b..(b + d), F y x) := integral_square_comp_affine F a b hd.ne'
  let A := (d ^ 2)⁻¹ • (∫ y in a..(a + d), ∫ x in b..(b + d), F y x)
  rw [hmean, integral_square_comp_affine (fun y x => ‖F y x - A‖ ^ 2) a b hd.ne'] at h
  have henergy (G : ℝ → ℝ → ℂ) :
      (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, ‖d • G (d * y + a) (d * x + b)‖ ^ 2) =
        ∫ y in a..(a + d), ∫ x in b..(b + d), ‖G y x‖ ^ 2 := by
    simp_rw [norm_smul, Real.norm_of_nonneg hd.le, mul_pow, intervalIntegral.integral_const_mul]
    rw [integral_square_comp_affine (fun y x => ‖G y x‖ ^ 2) a b hd.ne', smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hd.ne'), one_mul]
  dsimp only [Tx, Ty] at h
  rw [henergy, henergy, smul_eq_mul] at h
  have hh := (inv_mul_le_iff₀ (sq_pos_of_pos hd)).mp h
  convert hh using 1
  ring

private theorem sum_integral_grid_square (G : ℝ → ℝ → ℝ) (hG : Continuous (Function.uncurry G))
    (a b : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
      ∫ y in a i..a (i + 1), ∫ x in b j..b (j + 1), G y x) =
      ∫ y in a 0..a k, ∫ x in b 0..b k, G y x := by
  have hGC (y : ℝ) : Continuous (G y) := hG.comp (continuous_const.prodMk continuous_id)
  have hC (s t : ℝ) : Continuous (fun y => ∫ x in s..t, G y x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG s t
  have hInner (i : ℕ) :
      (∑ j ∈ Finset.range k, ∫ y in a i..a (i + 1), ∫ x in b j..b (j + 1), G y x) =
        ∫ y in a i..a (i + 1), ∫ x in b 0..b k, G y x := by
    rw [← intervalIntegral.integral_finsetSum (fun j _ => (hC (b j) (b (j + 1))).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun y _ => ?_
    exact intervalIntegral.sum_integral_adjacent_intervals (fun j _ => (hGC y).intervalIntegrable _ _)
  simp_rw [hInner]
  exact intervalIntegral.sum_integral_adjacent_intervals (fun i _ => (hC (b 0) (b k)).intervalIntegrable _ _)

 
 
theorem square_grid_average_error (F Fx Fy : ℝ → ℝ → ℂ) (hF : Continuous (Function.uncurry F))
    (hFx : Continuous (Function.uncurry Fx)) (hFy : Continuous (Function.uncurry Fy))
    (hDx : ∀ y x, HasDerivAt (F y) (Fx y x) x)
    (hDy : ∀ y x, HasDerivAt (fun y => F y x) (Fy y x) y)
    (s t : ℝ) {d : ℝ} (hd : 0 < d) (k : ℕ) :
    let a (i : ℕ) := s + (i : ℝ) * d
    let b (j : ℕ) := t + (j : ℝ) * d
    let A (i j : ℕ) := (d ^ 2)⁻¹ • (∫ y in a i..a (i + 1), ∫ x in b j..b (j + 1), F y x)
    (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
      ∫ y in a i..a (i + 1), ∫ x in b j..b (j + 1), ‖F y x - A i j‖ ^ 2) ≤
      8 * d ^ 2 * ((∫ y in s..a k, ∫ x in t..b k, ‖Fx y x‖ ^ 2) +
        (∫ y in s..a k, ∫ x in t..b k, ‖Fy y x‖ ^ 2)) := by
  let a (i : ℕ) := s + (i : ℝ) * d
  let b (j : ℕ) := t + (j : ℝ) * d
  let A (i j : ℕ) := (d ^ 2)⁻¹ • (∫ y in a i..a (i + 1), ∫ x in b j..b (j + 1), F y x)
  let Ex (i j : ℕ) := ∫ y in a i..a (i + 1), ∫ x in b j..b (j + 1), ‖Fx y x‖ ^ 2
  let Ey (i j : ℕ) := ∫ y in a i..a (i + 1), ∫ x in b j..b (j + 1), ‖Fy y x‖ ^ 2
  have ha (i : ℕ) : a (i + 1) = a i + d := by dsimp only [a]; push_cast; ring
  have hb (j : ℕ) : b (j + 1) = b j + d := by dsimp only [b]; push_cast; ring
  have hBound (i j : ℕ) :
      (∫ y in a i..a (i + 1), ∫ x in b j..b (j + 1), ‖F y x - A i j‖ ^ 2) ≤
        8 * d ^ 2 * (Ex i j + Ey i j) := by
    simp only [A, Ex, Ey, ha, hb]
    exact square_average_error F Fx Fy hF hFx hFy hDx hDy (a i) (b j) hd
  change (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
    ∫ y in a i..a (i + 1), ∫ x in b j..b (j + 1), ‖F y x - A i j‖ ^ 2) ≤ _
  calc
    _ ≤ ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, 8 * d ^ 2 * (Ex i j + Ey i j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hBound i j
    _ = _ := by
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have hcX : Continuous (Function.uncurry fun y x => ‖Fx y x‖ ^ 2) := by
        change Continuous (fun p : ℝ × ℝ => ‖(Function.uncurry Fx) p‖ ^ 2)
        exact hFx.norm.pow 2
      have hcY : Continuous (Function.uncurry fun y x => ‖Fy y x‖ ^ 2) := by
        change Continuous (fun p : ℝ × ℝ => ‖(Function.uncurry Fy) p‖ ^ 2)
        exact hFy.norm.pow 2
      dsimp only [Ex, Ey]
      rw [sum_integral_grid_square _ hcX, sum_integral_grid_square _ hcY]
      simp only [a, b, Nat.cast_zero, zero_mul, add_zero]

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspGridStep

-/
section
open MeasureTheory Set Filter
open scoped Function

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

private def gridPoint (s d : ℝ) (i : ℕ) : ℝ := s + (i : ℝ) * d

private theorem gridPoint_strictMono (s : ℝ) {d : ℝ} (hd : 0 < d) : StrictMono (gridPoint s d) := by
  intro i j hij
  have h : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  exact add_lt_add_right (mul_lt_mul_of_pos_right h hd) s

private def gridTile (s d : ℝ) (i : ℕ) : Set ℝ := Ioc (gridPoint s d i) (gridPoint s d (i + 1))

private theorem gridTile_disjoint (s : ℝ) {d : ℝ} (hd : 0 < d) :
    Pairwise (Disjoint on gridTile s d) := by
  have hm := (gridPoint_strictMono s hd).monotone
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact disjoint_left.mpr fun x hx hy =>
      (not_lt_of_ge (hx.2.trans (hm (by omega)))) hy.1
  · exact disjoint_left.mpr fun x hx hy =>
      (not_lt_of_ge (hy.2.trans (hm (by omega)))) hx.1

private theorem gridTile_iUnion (s : ℝ) {d : ℝ} (hd : 0 < d) (k : ℕ) :
    (⋃ i : Fin k, gridTile s d i.val) = Ioc s (gridPoint s d k) := by
  have hm := (gridPoint_strictMono s hd).monotone
  ext x
  constructor
  · rintro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    have h0 : gridPoint s d 0 = s := by simp [gridPoint]
    exact ⟨h0 ▸ (hm (Nat.zero_le i.val)).trans_lt hi.1, hi.2.trans (hm i.isLt)⟩
  · intro hx
    have hx' : x ∈ Ioc (gridPoint s d 0) (gridPoint s d k) := by simpa [gridPoint] using hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (Ioc_subset_biUnion_Ioc k (gridPoint s d) hx')
    obtain ⟨hi', hix⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, Finset.mem_range.mp hi'⟩, hix⟩

private def gridCell (s t d : ℝ) (p : ℕ × ℕ) : Set (ℝ × ℝ) :=
  gridTile s d p.1 ×ˢ gridTile t d p.2

private def gridCellMean (F : ℝ → ℝ → ℂ) (s t d : ℝ) (p : ℕ × ℕ) : ℂ :=
  (d ^ 2)⁻¹ • (∫ y in gridPoint s d p.1..gridPoint s d (p.1 + 1),
    ∫ x in gridPoint t d p.2..gridPoint t d (p.2 + 1), F y x)

 
 
def cuspGridStep (F : ℝ → ℝ → ℂ) (s t d : ℝ) (k : ℕ) (z : ℝ × ℝ) : ℂ :=
  ∑ p : Fin k × Fin k, (gridCell s t d (p.1.val, p.2.val)).indicator
    (fun _ => gridCellMean F s t d (p.1.val, p.2.val)) z

private theorem gridCell_pairwise (s t : ℝ) {d : ℝ} (hd : 0 < d) (k : ℕ) :
    Pairwise (Disjoint on fun p : Fin k × Fin k => gridCell s t d (p.1.val, p.2.val)) := by
  intro p q hpq
  apply disjoint_left.mpr
  intro z hp hq
  by_cases h : p.1 = q.1
  · have h' : p.2.val ≠ q.2.val := fun he => hpq (Prod.ext h (Fin.ext he))
    exact disjoint_left.mp (gridTile_disjoint t hd h') hp.2 hq.2
  · have h' : p.1.val ≠ q.1.val := fun he => h (Fin.ext he)
    exact disjoint_left.mp (gridTile_disjoint s hd h') hp.1 hq.1

private theorem gridCell_iUnion (s t : ℝ) {d : ℝ} (hd : 0 < d) (k : ℕ) :
    (⋃ p : Fin k × Fin k, gridCell s t d (p.1.val, p.2.val)) =
      Ioc s (gridPoint s d k) ×ˢ Ioc t (gridPoint t d k) := by
  ext z
  rw [← gridTile_iUnion s hd k, ← gridTile_iUnion t hd k]
  constructor
  · intro hz
    obtain ⟨p, hp⟩ := mem_iUnion.mp hz
    exact ⟨mem_iUnion.mpr ⟨p.1, hp.1⟩, mem_iUnion.mpr ⟨p.2, hp.2⟩⟩
  · rintro ⟨hy, hx⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨(i, j), hi, hj⟩

private theorem cuspGridStep_at (F : ℝ → ℝ → ℂ) (s t : ℝ) {d : ℝ} (hd : 0 < d) {k : ℕ}
    (p : Fin k × Fin k) {z : ℝ × ℝ} (hz : z ∈ gridCell s t d (p.1.val, p.2.val)) :
    cuspGridStep F s t d k z = gridCellMean F s t d (p.1.val, p.2.val) := by
  classical
  unfold cuspGridStep
  rw [Finset.sum_eq_single p, indicator_of_mem hz]
  · intro q _ hq
    exact indicator_of_notMem (fun hz' => disjoint_left.mp (gridCell_pairwise s t hd k hq) hz' hz) _
  · simp

 
 
theorem cuspGridStep_l2_error (F Fx Fy : ℝ → ℝ → ℂ) (hF : Continuous (Function.uncurry F))
    (hFx : Continuous (Function.uncurry Fx)) (hFy : Continuous (Function.uncurry Fy))
    (hDx : ∀ y x, HasDerivAt (F y) (Fx y x) x)
    (hDy : ∀ y x, HasDerivAt (fun y => F y x) (Fy y x) y)
    (s t : ℝ) {d : ℝ} (hd : 0 < d) (k : ℕ) :
    (∫ z in Ioc s (s + (k : ℝ) * d) ×ˢ Ioc t (t + (k : ℝ) * d),
      ‖F z.1 z.2 - cuspGridStep F s t d k z‖ ^ 2) ≤
      8 * d ^ 2 * ((∫ y in s..(s + (k : ℝ) * d), ∫ x in t..(t + (k : ℝ) * d), ‖Fx y x‖ ^ 2) +
        (∫ y in s..(s + (k : ℝ) * d), ∫ x in t..(t + (k : ℝ) * d), ‖Fy y x‖ ^ 2)) := by
  let C (p : Fin k × Fin k) := gridCell s t d (p.1.val, p.2.val)
  let A (p : Fin k × Fin k) := gridCellMean F s t d (p.1.val, p.2.val)
  let E (z : ℝ × ℝ) := ‖F z.1 z.2 - cuspGridStep F s t d k z‖ ^ 2
  let Ep (p : Fin k × Fin k) (z : ℝ × ℝ) := ‖F z.1 z.2 - A p‖ ^ 2
  have hMeas (p : Fin k × Fin k) : MeasurableSet (C p) := measurableSet_Ioc.prod measurableSet_Ioc
  have hEp (p : Fin k × Fin k) : IntegrableOn (Ep p) (C p) volume := by
    have hc : Continuous (Ep p) := (hF.sub (continuous_const (y := A p))).norm.pow 2
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hEq (p : Fin k × Fin k) : E =ᵐ[(volume : Measure (ℝ × ℝ)).restrict (C p)] Ep p := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (ℝ × ℝ))) (hMeas p)] with z hz
    change ‖F z.1 z.2 - cuspGridStep F s t d k z‖ ^ 2 = ‖F z.1 z.2 - A p‖ ^ 2
    rw [cuspGridStep_at F s t hd p hz]
  have hInt (p : Fin k × Fin k) : IntegrableOn E (C p) volume := (hEp p).congr (hEq p).symm
  have hEval (p : Fin k × Fin k) :
      (∫ z in C p, E z) =
        ∫ y in gridPoint s d p.1.val..gridPoint s d (p.1.val + 1),
          ∫ x in gridPoint t d p.2.val..gridPoint t d (p.2.val + 1), ‖F y x - A p‖ ^ 2 := by
    rw [integral_congr_ae (hEq p)]
    simp_rw [intervalIntegral.integral_of_le ((gridPoint_strictMono s hd).monotone (Nat.le_succ _)),
      intervalIntegral.integral_of_le ((gridPoint_strictMono t hd).monotone (Nat.le_succ _))]
    have hProd := hEp p
    change Integrable (Ep p) ((volume : Measure (ℝ × ℝ)).restrict (C p)) at hProd
    dsimp only [C, gridCell, gridTile] at hProd ⊢
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hProd ⊢
    exact integral_prod _ hProd
  change (∫ z in Ioc s (gridPoint s d k) ×ˢ Ioc t (gridPoint t d k), E z) ≤ _
  rw [← gridCell_iUnion s t hd k, integral_iUnion_fintype hMeas (gridCell_pairwise s t hd k) hInt]
  simp_rw [hEval, Fintype.sum_prod_type]
  let R (i j : ℕ) := ∫ y in gridPoint s d i..gridPoint s d (i + 1),
    ∫ x in gridPoint t d j..gridPoint t d (j + 1), ‖F y x - gridCellMean F s t d (i, j)‖ ^ 2
  change (∑ i : Fin k, ∑ j : Fin k, R i.val j.val) ≤ _
  simp_rw [Fin.sum_univ_eq_sum_range]
  rw [Fin.sum_univ_eq_sum_range (f := fun i : ℕ => ∑ j ∈ Finset.range k, R i j)]
  exact square_grid_average_error F Fx Fy hF hFx hFy hDx hDy s t hd k

theorem cuspGridStep_finiteDimensional (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (s t d : ℝ) (k : ℕ) :
    ∃ U : Submodule ℂ (Lp ℂ 2 μ), FiniteDimensional ℂ U ∧
      ∀ F : ℝ → ℝ → ℂ, ∃ u : Lp ℂ 2 μ, u ∈ U ∧
        (fun z => u z) =ᵐ[μ] cuspGridStep F s t d k := by
  classical
  let C (p : Fin k × Fin k) := gridCell s t d (p.1.val, p.2.val)
  have hC (p : Fin k × Fin k) : MeasurableSet (C p) := measurableSet_Ioc.prod measurableSet_Ioc
  let v (p : Fin k × Fin k) : Lp ℂ 2 μ := indicatorConstLp 2 (hC p) (measure_lt_top μ _).ne 1
  let U := Submodule.span ℂ (range v)
  refine ⟨U, FiniteDimensional.span_of_finite ℂ (finite_range v), fun F => ?_⟩
  let A (p : Fin k × Fin k) := gridCellMean F s t d (p.1.val, p.2.val)
  let u : Lp ℂ 2 μ := ∑ p, A p • v p
  have hu : u ∈ U := Submodule.sum_mem _ fun p _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self p))
  refine ⟨u, hu, (Lp.coeFn_finsetSum _ _).trans ?_⟩
  have hTerm (p : Fin k × Fin k) : (fun z => (A p • v p) z) =ᵐ[μ]
      (C p).indicator (fun _ => A p) := by
    refine (Lp.coeFn_smul (A p) (v p)).trans ?_
    have hv : (fun z => v p z) =ᵐ[μ] (C p).indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
    filter_upwards [hv] with z hz
    change A p • v p z = _
    change v p z = (C p).indicator (fun _ => (1 : ℂ)) z at hz
    rw [hz]
    by_cases h : z ∈ C p <;> simp [h, smul_eq_mul]
  filter_upwards [ae_all_iff.mpr hTerm] with z hz
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun p _ => hz p

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspLocalCompactness

-/
section
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

private theorem lp_two_norm_sq_eq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u : Lp ℂ 2 μ) : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq u, MeasureTheory.L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x => real_inner_self_eq_norm_sq (u x))

theorem ofReal_lp_two_norm_sq_eq_lintegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u : Lp ℂ 2 μ) : ENNReal.ofReal (‖u‖ ^ 2) = ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) ∂μ := by
  rw [lp_two_norm_sq_eq_integral]
  exact ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u))
    (Eventually.of_forall fun _ => sq_nonneg _)

def squareChartMeasure (s t ℓ : ℝ) : Measure (ℝ × ℝ) :=
  volume.restrict (Ioc s (s + ℓ) ×ˢ Ioc t (t + ℓ))

instance (s t ℓ : ℝ) : IsFiniteMeasure (squareChartMeasure s t ℓ) := by
  change IsFiniteMeasure (volume.restrict (Ioc s (s + ℓ) ×ˢ Ioc t (t + ℓ)))
  have h : (volume : Measure (ℝ × ℝ)) (Icc s (s + ℓ) ×ˢ Icc t (t + ℓ)) < ∞ :=
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  exact isFiniteMeasure_restrict.mpr
    ((measure_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).trans_lt h).ne

 
 
theorem totallyBounded_square_energyFamily {ι : Type*} (F Fx Fy : ι → ℝ → ℝ → ℂ)
    (hF : ∀ i, Continuous (Function.uncurry (F i))) (hFx : ∀ i, Continuous (Function.uncurry (Fx i)))
    (hFy : ∀ i, Continuous (Function.uncurry (Fy i)))
    (hDx : ∀ i y x, HasDerivAt (F i y) (Fx i y x) x)
    (hDy : ∀ i y x, HasDerivAt (fun y => F i y x) (Fy i y x) y)
    (s t : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hLp : ∀ i, MemLp (Function.uncurry (F i)) 2 (squareChartMeasure s t ℓ))
    {M A : ℝ} (hMass : ∀ i, ‖(hLp i).toLp (Function.uncurry (F i))‖ ≤ M)
    (hEnergy : ∀ i,
      (∫ y in s..(s + ℓ), ∫ x in t..(t + ℓ), ‖Fx i y x‖ ^ 2) +
        (∫ y in s..(s + ℓ), ∫ x in t..(t + ℓ), ‖Fy i y x‖ ^ 2) ≤ A) :
    TotallyBounded (range fun i => (hLp i).toLp (Function.uncurry (F i))) := by
  classical
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hlim : Tendsto (fun k : ℕ => 8 * (ℓ / (k : ℝ)) ^ 2 * A) atTop (𝓝 0) := by
    have hInv : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hSmall : Tendsto (fun k : ℕ => ℓ / (k : ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using hInv.const_mul ℓ
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, zero_mul] using
      ((hSmall.pow 2).const_mul 8).mul_const A
  obtain ⟨k, hk, hE⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (hlim.eventually (Iio_mem_nhds (sq_pos_of_pos hδ)))).exists
  let d : ℝ := ℓ / (k : ℝ)
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hd : 0 < d := div_pos hℓ hk'
  have hkd : (k : ℝ) * d = ℓ := mul_div_cancel₀ ℓ hk'.ne'
  obtain ⟨U, hFin, hStep⟩ := cuspGridStep_finiteDimensional (squareChartMeasure s t ℓ) s t d k
  let B : Set (Lp ℂ 2 (squareChartMeasure s t ℓ)) := Subtype.val '' (closedBall (0 : U) (M + δ))
  have hB : IsCompact B := (isCompact_closedBall (0 : U) (M + δ)).image continuous_subtype_val
  obtain ⟨T, hTf, hTc⟩ := Metric.totallyBounded_iff.mp hB.totallyBounded δ hδ
  refine ⟨T, hTf, ?_⟩
  rintro _ ⟨i, rfl⟩
  let f := (hLp i).toLp (Function.uncurry (F i))
  obtain ⟨u, hu, hU⟩ := hStep (F i)
  have hNorm :
      ‖f - u‖ ^ 2 =
        ∫ z in Ioc s (s + ℓ) ×ˢ Ioc t (t + ℓ), ‖F i z.1 z.2 - cuspGridStep (F i) s t d k z‖ ^ 2 := by
    rw [lp_two_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub f u, (hLp i).coeFn_toLp, hU] with z hs hf hz
    rw [hs, Pi.sub_apply, hf, hz]
    rfl
  have hErr : ‖f - u‖ ^ 2 ≤ 8 * d ^ 2 * A := by
    rw [hNorm]
    have h := cuspGridStep_l2_error (F i) (Fx i) (Fy i) (hF i) (hFx i) (hFy i) (hDx i) (hDy i) s t hd k
    rw [hkd] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hEnergy i) (by positivity))
  have hNear : dist f u < δ := by
    rw [dist_eq_norm]
    exact (lt_of_not_ge fun h => (not_lt_of_ge (pow_le_pow_left₀ hδ.le h 2)) (hErr.trans_lt hE))
  have hUnorm : ‖u‖ ≤ M + δ := by
    calc
      _ = ‖f + (u - f)‖ := by congr 1; abel
      _ ≤ ‖f‖ + ‖u - f‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (hMass i) (by rw [norm_sub_rev, ← dist_eq_norm]; exact hNear.le)
  have hUmem : u ∈ B := ⟨⟨u, hu⟩, by simpa [Metric.mem_closedBall] using hUnorm, rfl⟩
  obtain ⟨v, hv⟩ := mem_iUnion.mp (hTc hUmem)
  obtain ⟨hvT, huv⟩ := mem_iUnion.mp hv
  exact mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨hvT,
    (dist_triangle _ u _).trans_lt (by dsimp only [δ] at *; linarith [hNear, (Metric.mem_ball.mp huv)])⟩⟩

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

