import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part038


/- Source module R11OrbitalIntegral

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson

open MeasureTheory Set

noncomputable section

def kuzHeightOrbitalIntegrand (sameSign : Bool) (k : ℝ → ℂ) (L : ℝ) (p : ℝ × ℝ) : ℂ :=
  p.2⁻¹ • kuzHeightOrbitalRow sameSign k L p.1 p.2

private theorem kuzHeightOrbitalIntegrand_halfPolar (sameSign : Bool) (k : ℝ → ℂ)
    {L : ℝ} (hL : 0 < L) {p : ℝ × ℝ} (hp : p ∈ kuzHalfPolarDomain) :
    |(kuzHalfPolarD L p).det| • kuzHeightOrbitalIntegrand sameSign k L (kuzHalfPolar L p) =
      (2 * L ^ 2 : ℝ) • ∫ s : ℝ, kuzOrbitalComplexIntegrand sameSign k L s p.1 p.2 := by
  have hv : 0 < p.1 := hp.1
  have hθ : 0 < Real.cos p.2 := Real.cos_pos_of_mem_Ioo (by
    simpa only [neg_div] using (show p.2 ∈ Ioo (-Real.pi / 2) (Real.pi / 2) from hp.2))
  rw [kuzHalfPolar_abs_det hL hp]
  change (L ^ 2 * p.1 : ℝ) • ((L * p.1 * Real.cos p.2)⁻¹ •
    kuzHeightOrbitalRow sameSign k L (L * p.1 * Real.sin p.2) (L * p.1 * Real.cos p.2)) = _
  rw [kuzHeightOrbitalRow_polar sameSign k hL hv hθ, smul_smul, smul_smul]
  have hScale : (L ^ 2 * p.1) * (L * p.1 * Real.cos p.2)⁻¹ * (2 * L * Real.cos p.2) =
      2 * L ^ 2 := by field_simp [hL.ne', hv.ne', hθ.ne']
  rw [hScale]
  rfl

private theorem integrable_kuzOrbitalHalfPolar (sameSign : Bool) {k : ℝ → ℂ}
    (hk : Continuous k) (hCut : R11Decay k) (L : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ => ∫ s : ℝ, kuzOrbitalComplexIntegrand sameSign k L s p.1 p.2)
      kuzHalfPolarDomain := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let ν := (volume : Measure ℝ).restrict (Ioo (-Real.pi / 2) (Real.pi / 2))
  have h := integrable_kuzOrbitalComplexIntegrand sameSign hk hCut L
  have hAssoc := (measurePreserving_prodAssoc μ ν (volume : Measure ℝ)).integrable_comp_of_integrable h
  unfold IntegrableOn kuzHalfPolarDomain
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact hAssoc.integral_prod_left

theorem integrable_kuzHeightOrbitalIntegrand (sameSign : Bool) {k : ℝ → ℂ}
    (hk : Continuous k) (hCut : R11Decay k) {L : ℝ} (hL : 0 < L) :
    IntegrableOn (kuzHeightOrbitalIntegrand sameSign k L) kuzPositiveHeightPlane := by
  have hDom : MeasurableSet kuzHalfPolarDomain := measurableSet_Ioi.prod measurableSet_Ioo
  rw [← kuzHalfPolar_image hL, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hDom
    (fun p _ => (kuzHalfPolar_hasFDerivAt L p).hasFDerivWithinAt) (kuzHalfPolar_injOn hL)]
  have hI : Integrable (fun p : ℝ × ℝ => ∫ s : ℝ, kuzOrbitalComplexIntegrand sameSign k L s p.1 p.2)
      (volume.restrict kuzHalfPolarDomain) := integrable_kuzOrbitalHalfPolar sameSign hk hCut L
  refine (hI.const_mul (↑(2 * L ^ 2 : ℝ) : ℂ)).congr ?_
  filter_upwards [ae_restrict_mem hDom] with p hp
  simpa only [Complex.real_smul] using (kuzHeightOrbitalIntegrand_halfPolar sameSign k hL hp).symm

 
 
theorem integral_kuzHeightOrbital_j0 (sameSign : Bool) {k : ℝ → ℂ} (hk : Continuous k)
    (hCut : R11Decay k) {L : ℝ} (hL : 0 < L) :
    (∫ p in kuzPositiveHeightPlane, kuzHeightOrbitalIntegrand sameSign k L p) =
      (2 * L ^ 2 * Real.pi ^ 2 : ℝ) • ∫ r in Ioi (0 : ℝ),
        k r * r9J0 (4 * Real.pi * L * Real.sqrt (r + kuzOffset sameSign)) := by
  have hDom : MeasurableSet kuzHalfPolarDomain := measurableSet_Ioi.prod measurableSet_Ioo
  rw [← kuzHalfPolar_image hL, integral_image_eq_integral_abs_det_fderiv_smul volume hDom
    (fun p _ => (kuzHalfPolar_hasFDerivAt L p).hasFDerivWithinAt) (kuzHalfPolar_injOn hL)]
  rw [setIntegral_congr_fun hDom (fun _ hp => kuzHeightOrbitalIntegrand_halfPolar sameSign k hL hp),
    integral_smul]
  have hI := integrable_kuzOrbitalHalfPolar sameSign hk hCut L
  unfold IntegrableOn kuzHalfPolarDomain at hI
  simp only [kuzHalfPolarDomain, Measure.volume_eq_prod, ← Measure.prod_restrict] at hI ⊢
  rw [integral_prod _ hI, integral_kuzOrbitalComplex_j0 sameSign hk hCut hL, smul_smul]

theorem integral_kuzHeightOrbital_j0_iterated (sameSign : Bool) {k : ℝ → ℂ}
    (hk : Continuous k) (hCut : R11Decay k) {L : ℝ} (hL : 0 < L) :
    (∫ y in Ioi (0 : ℝ), y⁻¹ • ∫ x : ℝ, kuzHeightOrbitalRow sameSign k L x y) =
      (2 * L ^ 2 * Real.pi ^ 2 : ℝ) • ∫ r in Ioi (0 : ℝ),
        k r * r9J0 (4 * Real.pi * L * Real.sqrt (r + kuzOffset sameSign)) := by
  have hI := integrable_kuzHeightOrbitalIntegrand sameSign hk hCut hL
  have h := integral_kuzHeightOrbital_j0 sameSign hk hCut hL
  have hPlane : kuzPositiveHeightPlane = (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := by
    ext p
    simp [kuzPositiveHeightPlane]
  rw [hPlane, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h
  rw [hPlane, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hI
  rw [integral_prod_symm _ hI] at h
  simp_rw [kuzHeightOrbitalIntegrand, integral_smul] at h
  exact h

 
 
theorem integral_norm_kuzHeightOrbital_le (sameSign : Bool) {k : ℝ → ℂ} (hk : Continuous k)
    (hCut : R11Decay k) {L : ℝ} (hL : 0 < L) :
    (∫ p in kuzPositiveHeightPlane, ‖kuzHeightOrbitalIntegrand sameSign k L p‖) ≤
      2 * L ^ 2 * ∫ v in Ioi (0 : ℝ), ∫ θ in Ioo (-Real.pi / 2) (Real.pi / 2), ∫ s : ℝ,
        ‖kuzOrbitalComplexIntegrand sameSign k 0 s v θ‖ := by
  have hDom : MeasurableSet kuzHalfPolarDomain := measurableSet_Ioi.prod measurableSet_Ioo
  let G (p : ℝ × ℝ) := ∫ s : ℝ, ‖kuzOrbitalComplexIntegrand sameSign k 0 s p.1 p.2‖
  have h0 := integrable_kuzOrbitalComplexIntegrand sameSign hk hCut 0
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let ν := (volume : Measure ℝ).restrict (Ioo (-Real.pi / 2) (Real.pi / 2))
  have hI := (measurePreserving_prodAssoc μ ν (volume : Measure ℝ)).integrable_comp_of_integrable h0.norm
  have hG : Integrable G (μ.prod ν) := hI.integral_prod_left
  have hG' : IntegrableOn G kuzHalfPolarDomain volume := by
    simpa only [IntegrableOn, kuzHalfPolarDomain, Measure.volume_eq_prod, ← Measure.prod_restrict] using hG
  rw [← kuzHalfPolar_image hL, integral_image_eq_integral_abs_det_fderiv_smul volume hDom
    (fun p _ => (kuzHalfPolar_hasFDerivAt L p).hasFDerivWithinAt) (kuzHalfPolar_injOn hL)]
  have hE (p : ℝ × ℝ) (hp : p ∈ kuzHalfPolarDomain) :
      |(kuzHalfPolarD L p).det| • ‖kuzHeightOrbitalIntegrand sameSign k L (kuzHalfPolar L p)‖ =
        (2 * L ^ 2) * ‖∫ s : ℝ, kuzOrbitalComplexIntegrand sameSign k L s p.1 p.2‖ := by
    have h := congrArg norm (kuzHeightOrbitalIntegrand_halfPolar sameSign k hL hp)
    simpa only [norm_smul, Real.norm_eq_abs, abs_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * L ^ 2),
      smul_eq_mul] using h
  rw [setIntegral_congr_fun hDom hE, integral_const_mul]
  have hIL := integrable_kuzOrbitalHalfPolar sameSign hk hCut L
  have hIL' : Integrable (fun p : ℝ × ℝ =>
      ∫ s : ℝ, kuzOrbitalComplexIntegrand sameSign k L s p.1 p.2) (volume.restrict kuzHalfPolarDomain) := hIL
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  change (∫ p in kuzHalfPolarDomain, ‖∫ s : ℝ, kuzOrbitalComplexIntegrand sameSign k L s p.1 p.2‖) ≤
    ∫ v, (∫ θ, G (v, θ) ∂ν) ∂μ
  rw [← integral_prod _ hG]
  have hMu : μ.prod ν = volume.restrict kuzHalfPolarDomain := by
    dsimp only [μ, ν, kuzHalfPolarDomain]
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  rw [hMu]
  apply integral_mono hIL'.norm hG'
  intro p
  have hJ (s : ℝ) : ‖kuzOrbitalComplexIntegrand sameSign k L s p.1 p.2‖ =
      ‖kuzOrbitalComplexIntegrand sameSign k 0 s p.1 p.2‖ := by
    simp only [kuzOrbitalComplexIntegrand, norm_mul, Complex.norm_exp, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      sub_zero, Real.exp_zero, mul_one]
  simpa only [G, hJ] using
    norm_integral_le_integral_norm (fun s : ℝ => kuzOrbitalComplexIntegrand sameSign k L s p.1 p.2)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11CrossCommon

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson

open Complex MeasureTheory Set
open scoped UpperHalfPlane

noncomputable section

private theorem kuzRadialU_scale (x y x' y' : ℝ) {c : ℝ} (hc : c ≠ 0) :
    kuzRadialU (c * x) (c * y) (c * x') (c * y') = kuzRadialU x y x' y' := by
  unfold kuzRadialU
  rw [← mul_sub, ← mul_sub, mul_pow, mul_pow, ← mul_add]
  rw [show 4 * (c * y) * (c * y') = c ^ 2 * (4 * y * y') by ring,
    mul_div_mul_left _ _ (pow_ne_zero _ hc)]

private theorem kuzInversionPoint_rescale {M N q L u : ℝ} (hM : 0 < M)
    (hq : 0 < q) (hu : 0 < u) (hL : L ^ 2 = M * N / q ^ 2) (x : ℝ) :
    let w := kuzInversionPoint (x := x / M) hq (div_pos hu hM)
    let W : ℂ := -(L : ℂ) ^ 2 / ((x : ℂ) + (u : ℂ) * I)
    W.re = N * w.re ∧ W.im = N * w.im := by
  let Z : ℂ := (x : ℂ) + (u : ℂ) * I
  have hZ : Z.re = x ∧ Z.im = u := by simp [Z, Complex.mul_re, Complex.mul_im]
  have hSq : normSq Z = x ^ 2 + u ^ 2 := by rw [normSq_apply, hZ.1, hZ.2]; ring
  have hS : 0 < x ^ 2 + u ^ 2 := by positivity
  let w := kuzInversionPoint (x := x / M) hq (div_pos hu hM)
  have hW : q ^ 2 * ((x / M) ^ 2 + (u / M) ^ 2) = q ^ 2 * (x ^ 2 + u ^ 2) / M ^ 2 := by
    field_simp [hM.ne']
  have hRe : w.re = -(x / M / (q ^ 2 * ((x / M) ^ 2 + (u / M) ^ 2))) := rfl
  have hIm : w.im = u / M / (q ^ 2 * ((x / M) ^ 2 + (u / M) ^ 2)) := rfl
  change (-(L : ℂ) ^ 2 / Z).re = N * w.re ∧ (-(L : ℂ) ^ 2 / Z).im = N * w.im
  rw [Complex.div_re, Complex.div_im, hSq, hZ.1, hZ.2, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
    Complex.ofReal_re, Complex.ofReal_im, hRe, hIm, hW, hL]
  constructor <;> field_simp [hM.ne', hq.ne', hS.ne'] <;> ring

private theorem cuspPhase_div_scale (m : ℤ) {M σ : ℝ} (hM : M ≠ 0)
    (hm : (m : ℝ) = σ * M) (x : ℝ) :
    cuspPhase m (x / M) = Complex.exp (((2 * Real.pi * (σ * x) : ℝ) : ℂ) * I) := by
  have hm' : (m : ℂ) = (σ : ℂ) * (M : ℂ) := by exact_mod_cast hm
  unfold cuspPhase
  rw [hm']
  push_cast
  congr 1
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM
  field_simp [hM']

theorem cuspRadialHorizontalProfile_commonHeight (sameSign : Bool) (k : ℝ → ℂ)
    {M N q L u : ℝ} (hM : 0 < M) (hN : 0 < N) (hq : 0 < q) (hu : 0 < u) (hL : L ^ 2 = M * N / q ^ 2)
    {m n : ℤ} (hm : (m : ℝ) = kuzSign sameSign * M) (hn : (n : ℝ) = N) (x : ℝ) :
    cuspRadialHorizontalProfile (fun r => k ((r - 1) / 2)) n
      (kuzInversionPoint (x := x / M) hq (div_pos hu hM)) (u / N) * cuspPhase (-m) (x / M) =
      N⁻¹ • kuzHeightOrbitalRow sameSign k L x u := by
  let w := kuzInversionPoint (x := x / M) hq (div_pos hu hM)
  let W : ℂ := -(L : ℂ) ^ 2 / ((x : ℂ) + (u : ℂ) * I)
  let F (t : ℝ) := k ((cuspRadialArgument w.re w.im t (u / N) - 1) / 2) * cuspPhase n t
  have hChange := Measure.integral_comp_mul_left F N⁻¹
  rw [inv_inv, abs_of_pos hN] at hChange
  have hChange' : (∫ t : ℝ, F t) = N⁻¹ • ∫ s : ℝ, F (s / N) := by
    simp only [div_eq_inv_mul]
    rw [hChange, smul_smul, inv_mul_cancel₀ hN.ne', one_smul]
  have hW : W.re = N * w.re ∧ W.im = N * w.im := kuzInversionPoint_rescale hM hq hu hL x
  have hU (t : ℝ) :
      (cuspRadialArgument w.re w.im (t / N) (u / N) - 1) / 2 = kuzRadialU W.re W.im t u := by
    rw [← kuzRadialU_eq _ _ _ _ w.im_pos (div_pos hu hN), hW.1, hW.2]
    have h := kuzRadialU_scale w.re w.im (t / N) (u / N) hN.ne'
    have hT (a : ℝ) : N * (a / N) = a := by field_simp [hN.ne']
    rw [hT, hT] at h
    exact h.symm
  have hn' : (n : ℝ) = 1 * N := by simpa only [one_mul] using hn
  have hm' : ((-m : ℤ) : ℝ) = (-kuzSign sameSign) * M := by
    simp only [Int.cast_neg, hm, neg_mul]
  have hPt (t : ℝ) : F (t / N) * cuspPhase (-m) (x / M) =
      k (kuzRadialU W.re W.im t u) *
        Complex.exp (((2 * Real.pi * ((-kuzSign sameSign) * x + t) : ℝ) : ℂ) * I) := by
    unfold F
    rw [hU, cuspPhase_div_scale n hN.ne' hn', cuspPhase_div_scale (-m) hM.ne' hm',
      one_mul, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  change (∫ t, F t) * _ = _
  rw [hChange', Complex.real_smul, mul_assoc, ← integral_mul_const, Complex.real_smul]
  simp_rw [hPt]
  rfl

theorem integral_crossCuspCommonHeightRow (sameSign : Bool) (k : ℝ → ℂ)
    {M N q L u : ℝ} (hM : 0 < M) (hN : 0 < N) (hq : 0 < q) (hu : 0 < u)
    (hL : L ^ 2 = M * N / q ^ 2) {m n : ℤ} (hm : (m : ℝ) = kuzSign sameSign * M) (hn : (n : ℝ) = N) :
    (∫ x : ℝ, crossCuspCommonHeightRow k m n hM hq N u x) =
      (M⁻¹ * N⁻¹ : ℝ) • ∫ x : ℝ, kuzHeightOrbitalRow sameSign k L x u := by
  let F := crossCuspCommonHeightRow k m n hM hq N u
  have he := Measure.integral_comp_mul_left F M⁻¹
  rw [inv_inv, abs_of_pos hM] at he
  have he' : (∫ x, F x) = M⁻¹ • ∫ x : ℝ, F (x / M) := by
    simp only [div_eq_inv_mul]
    rw [he, smul_smul, inv_mul_cancel₀ hM.ne', one_smul]
  change (∫ x : ℝ, F x) = _
  rw [he']
  have hPt (x : ℝ) : F (x / M) = N⁻¹ • kuzHeightOrbitalRow sameSign k L x u := by
    simp only [F, crossCuspCommonHeightRow, dite_eq_left hu]
    exact cuspRadialHorizontalProfile_commonHeight sameSign k hM hN hq hu hL hm hn x
  simp_rw [hPt, integral_smul, smul_smul]

 
 
theorem integral_crossCusp_commonHeight_j0 (sameSign : Bool) {k : ℝ → ℂ} (hk : Continuous k)
    (hCut : R11Decay k)
    {M N q L : ℝ} (hM : 0 < M) (hN : 0 < N) (hq : 0 < q) (hL₀ : 0 < L)
    (hL : L ^ 2 = M * N / q ^ 2) {m n : ℤ} (hm : (m : ℝ) = kuzSign sameSign * M) (hn : (n : ℝ) = N) :
    (∫ u in Ioi (0 : ℝ), u⁻¹ • ∫ x : ℝ, crossCuspCommonHeightRow k m n hM hq N u x) =
      (2 * Real.pi ^ 2 / q ^ 2 : ℝ) • ∫ r in Ioi (0 : ℝ),
        k r * r9J0 (4 * Real.pi * L * Real.sqrt (r + kuzOffset sameSign)) := by
  rw [setIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))) (fun u hu => congrArg (u⁻¹ • ·)
    (integral_crossCuspCommonHeightRow sameSign k hM hN hq hu hL hm hn))]
  simp_rw [smul_comm (_ : ℝ) (M⁻¹ * N⁻¹), integral_smul]
  rw [integral_kuzHeightOrbital_j0_iterated sameSign hk hCut hL₀, smul_smul, hL]
  congr 1
  field_simp [hM.ne', hN.ne', hq.ne']

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11CrossBound

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson

open Complex Filter MeasureTheory Set
open scoped UpperHalfPlane

noncomputable section

theorem crossCuspCommonHeight_integrable_norm_bound (sameSign : Bool) {k : ℝ → ℂ} (hk : Continuous k)
    (hCut : R11Decay k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M N q L : ℝ} (hM : 0 < M) (hN : 0 < N) (hq : 0 < q) (hL₀ : 0 < L),
      L ^ 2 = M * N / q ^ 2 → ∀ {m n : ℤ}, (m : ℝ) = kuzSign sameSign * M → (n : ℝ) = N →
      let F (u : ℝ) := u⁻¹ • ∫ x : ℝ, crossCuspCommonHeightRow k m n hM hq N u x
      IntegrableOn F (Ioi (0 : ℝ)) ∧ (∫ u in Ioi (0 : ℝ), ‖F u‖) ≤ C / q ^ 2 := by
  let P := ∫ v in Ioi (0 : ℝ), ∫ θ in Ioo (-Real.pi / 2) (Real.pi / 2), ∫ z : ℝ,
    ‖kuzOrbitalComplexIntegrand sameSign k 0 z v θ‖
  have hP : 0 ≤ P := integral_nonneg (fun _ => integral_nonneg (fun _ => integral_nonneg (fun _ => norm_nonneg _)))
  refine ⟨2 * P, by positivity, ?_⟩
  intro M N q L hM hN hq hL₀ hL m n hm hn
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let H := kuzHeightOrbitalIntegrand sameSign k L
  let J (u : ℝ) := ∫ x : ℝ, H (x, u)
  let F (u : ℝ) := u⁻¹ • ∫ x : ℝ, crossCuspCommonHeightRow k m n hM hq N u x
  have hI : Integrable H ((volume : Measure ℝ).prod μ) := by
    have h := integrable_kuzHeightOrbitalIntegrand sameSign hk hCut hL₀
    have hPlane : kuzPositiveHeightPlane = (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := by ext p; simp [kuzPositiveHeightPlane]
    rwa [hPlane, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h
  have hJ : Integrable J μ := hI.swap.integral_prod_left
  have hF (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) : F u = (M⁻¹ * N⁻¹ : ℝ) • J u := by
    dsimp only [F, J]
    rw [integral_crossCuspCommonHeightRow sameSign k hM hN hq hu hL hm hn,
      smul_comm u⁻¹ (M⁻¹ * N⁻¹), ← integral_smul]
    rfl
  have hFe : F =ᵐ[μ] fun u => (M⁻¹ * N⁻¹ : ℝ) • J u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact hF u hu
  refine ⟨(hJ.smul (M⁻¹ * N⁻¹ : ℝ)).congr hFe.symm, ?_⟩
  change (∫ u, ‖F u‖ ∂μ) ≤ _
  rw [integral_congr_ae (show (fun u => ‖F u‖) =ᵐ[μ]
    (fun u => ‖(M⁻¹ * N⁻¹ : ℝ) • J u‖) from hFe.fun_comp norm)]
  simp only [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ M⁻¹ * N⁻¹), integral_const_mul]
  have hBound : (∫ u, ‖J u‖ ∂μ) ≤ 2 * L ^ 2 * P := by
    have hNorm : Integrable (fun u => ∫ x : ℝ, ‖H (x, u)‖) μ :=
      hI.norm.swap.integral_prod_left
    refine (integral_mono hJ.norm hNorm
      (fun u => norm_integral_le_integral_norm (fun x : ℝ => H (x, u)))).trans ?_
    have hEq : (∫ u, (∫ x : ℝ, ‖H (x, u)‖) ∂μ) =
        ∫ z, ‖H z‖ ∂((volume : Measure ℝ).prod μ) :=
      (integral_prod_symm (fun z => ‖H z‖) hI.norm).symm
    rw [hEq]
    have hB := integral_norm_kuzHeightOrbital_le sameSign hk hCut hL₀
    have hPlane : kuzPositiveHeightPlane = (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := by ext p; simp [kuzPositiveHeightPlane]
    rwa [hPlane, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hB
  refine (mul_le_mul_of_nonneg_left hBound (by positivity)).trans_eq ?_
  rw [hL]
  field_simp [hM.ne', hN.ne', hq.ne']

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10Radial

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set
open scoped ContDiff
variable {r s m n : ℕ} (hs : 0 < s) (hrs : r.Coprime s)
    {a b : ℝ} {g : ℝ → ℂ}

def r10Hankel (ε : ℤ) (P : 𝓢(ℂ, ℂ)) (v : ℝ) : ℂ :=
  (Real.pi:ℝ) • ∫ t in Ioi (if ε = 1 then (1:ℝ) else 0),
     kuzRadialFromPlane (P : ℂ → ℂ) t * r9J0 (v * Real.sqrt t)

theorem r10_hankel_eq (ε : ℤ) (hg : ContDiff ℝ ∞ g) (ha : 0 < a)
    (h₀ : ∀ x ∉ Icc a b, g x = 0) {v : ℝ} (hv : 0 < v) :
    r10Hankel ε (kuzRadialTestInverse g hg ha h₀) v =
      g v - if ε = 1 then 2/(v:ℂ)*r9Disk g a b v else 0 := by
  unfold r10Hankel
  by_cases he : ε = 1
  · rw [ite_eq_left he,ite_eq_left he]
    unfold r9Disk
    rw [integral_r9J0_disk_eq_besselJOddCoefficients hg.continuous ha hv]
    exact integral_kuzRadialTestInverse_positive_tail_eq_besselJOdd hg ha h₀ hv
  · rw [ite_eq_right he,ite_eq_right he,sub_zero]
    have h := integral_kuzRadialFromPlane_j0_inverse (kuzRadialTestPullback g)
      (R := (b / (2 * Real.pi)) ^ 2) (sq_nonneg _) (contDiff_kuzRadialTestPullback hg ha h₀)
      (fun _ ht => kuzRadialTestPullback_zero_above h₀ ht) hv.le
    exact h.trans (kuzRadialTestPullback_sq g hv.le)

theorem r10_center (hg : ContDiff ℝ ∞ g) (ha : 0 < a) (h₀ : ∀ x ∉ Icc a b, g x = 0) :
    kuzRadialFromPlane (kuzRadialTestInverse g hg ha h₀ : ℂ → ℂ) 1 =
      (Real.pi:ℂ)⁻¹*r9J (fun x => g x * (x:ℂ)/2) a b 0 := by
  rw [kuzRadialTestInverse_eq_bessel_integral hg ha h₀ 1,Complex.real_smul,r9J,
    ← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [r9J0,Real.sqrt_one,mul_one,Nat.cast_zero,Complex.ofReal_inv,
    Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

theorem r10_disk_summable (hr : 0 < r) (hg : Continuous g)
    (ha : 0 < a) (hm : 0 < m) (hn : 0 < n) :
    Summable (fun c => r9Arith hs hrs m n c * r9Disk g a b (r9Arg s m n c)) := by
  have hX : 0 < Real.sqrt ((m:ℝ)*n) := by positivity
  have hm' : (m:ℤ) ≠ 0 := by positivity
  have hi := (summable_norm_kuzCrossCusp_holomorphicDisk hr hs hrs (n:=n)
    hm' hX hg (b:=b) ha).of_norm.prod
  apply hi.congr
  intro c
  have hv : 0 < r9Arg s m n c := by
    have hc := c.property.1
    unfold r9Arg r9Modulus
    positivity
  unfold r9Disk
  dsimp only
  rw [tsum_mul_left,integral_r9J0_disk_eq_besselJOddCoefficients hg ha hv]
  rfl

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10Orbital

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set
open scoped ContDiff
variable {r s m n : ℕ} (hs : 0 < s) (hrs : r.Coprime s)
    {a b : ℝ} {g : ℝ → ℂ}

def r10Orbital (ε : ℤ) (P : 𝓢(ℂ,ℂ)) (m n : ℕ) (c : CrossCuspModulus r) :=
  (4*(Real.pi:ℂ)*(Real.sqrt ((m:ℝ)*n):ℂ)) *
    crossCuspHeightArithmetic hs hrs m (ε*n) c / (r9Modulus s c:ℂ)^2 *
    r10Hankel ε P (r9Arg s m n c)

def r10Remove (g : ℝ → ℂ) (a b : ℝ) (m n : ℕ) (ε : ℤ) (c : CrossCuspModulus r) :=
  if ε = 1 then 2 * (r9Arith hs hrs m n c * r9Disk g a b (r9Arg s m n c)) else 0

theorem r10_orbital_eq (hr : 0 < r) (ε : ℤ) (hm : 0 < m) (hn : 0 < n)
    (hg : ContDiff ℝ ∞ g) (ha : 0 < a) (h₀ : ∀ x ∉ Icc a b, g x = 0)
    (c : CrossCuspModulus r) :
    r10Orbital hs hrs ε (kuzRadialTestInverse g hg ha h₀) m n c =
      r9Main hs hrs ε g m n c - r10Remove hs hrs g a b m n ε c := by
  have hc := c.property.1
  have hq : 0 < r9Modulus s c := by unfold r9Modulus; positivity
  have hv : 0 < r9Arg s m n c := by unfold r9Arg; positivity
  have h1 : 4*(Real.pi:ℂ)*(Real.sqrt ((m:ℝ)*n):ℂ)/(r9Modulus s c:ℂ) =
      (r9Arg s m n c:ℂ) := by
    unfold r9Arg
    rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat]
    ring
  unfold r10Orbital r9Main r9Profile r10Remove r9Arith
  rw [r10_hankel_eq ε hg ha h₀ hv, pow_two,div_mul_eq_div_div,
    mul_div_right_comm,h1]
  by_cases he : ε = 1
  · simp only [he,ite_true,one_mul]
    field_simp [Complex.ofReal_ne_zero.mpr hv.ne',Complex.ofReal_ne_zero.mpr hq.ne']
    <;> ring
  · simp only [he,ite_false,sub_zero]
    ring

theorem r10_orbital_sum (hr : 0 < r) (ε : ℤ) (hm : 0 < m) (hn : 0 < n)
    (hg : ContDiff ℝ ∞ g) (ha : 0 < a) (hab : a ≤ b) (h₀ : ∀ x ∉ Icc a b, g x = 0) :
    let F := r10Orbital hs hrs ε (kuzRadialTestInverse g hg ha h₀) m n
    Summable F ∧ (∑' c, F c) = r8MatrixSum r s ε (r9Profile g) m n -
      (if ε = 1 then 2*r9Correction hs hrs g a b m n else 0) := by
  have hu := r9_main_summable hs hrs hr ε hm hn hg ha hab h₀
  have hv : Summable (r10Remove hs hrs g a b m n ε) := by
    unfold r10Remove
    by_cases he : ε = 1
    · simpa only [r10Remove,he,ite_true] using
        (r10_disk_summable hs hrs hr hg.continuous (b:=b) ha hm hn).mul_left (2:ℂ)
    · simp [r10Remove,he]
  have heq := funext (r10_orbital_eq hs hrs hr ε hm hn hg ha h₀)
  dsimp only
  rw [heq]
  refine ⟨hu.sub hv,?_⟩
  rw [hu.tsum_sub hv,← r9_main_sum]
  by_cases he : ε = 1
  · simp only [r10Remove,he,ite_true,tsum_mul_left,r9Correction]
  · simp [r10Remove,he]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11GeoRow

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set
variable {r s m n : ℕ} (hr : 0 < r) (hs : 0 < s) (hrs : r.Coprime s)
    (P : 𝓢(ℂ,ℂ)) {ε : ℤ} (he : |ε| = 1) (hm : 0 < m) (hn : 0 < n)

theorem r11Qpos (hr : 0 < r) (hs : 0 < s) (c : CrossCuspModulus r) :
    0 < r9Modulus s c := by
  have hc := c.property.1
  unfold r9Modulus; positivity

def r11Row (ε : ℤ) (m : ℕ) (hn : 0 < n) (c : CrossCuspModulus r) (u : ℝ) :=
  ∫ x : ℝ, crossCuspCommonHeightRow (r11SpecKernel P ε) (ε*n) m
    (Nat.cast_pos.mpr hn) (r11Qpos hr hs c) m u x

def r11Off (ε : ℤ) (m : ℕ) (hn : 0 < n) (u : ℝ) :=
  2 * (Real.sqrt ((m:ℝ)*n):ℂ) / (u:ℂ) *
    ∑' c, crossCuspHeightArithmetic hs hrs m (ε*n) c * r11Row hr hs P ε m hn c u

def r11Sign (ε : ℤ) : Bool := decide (ε = 1)

theorem r11_sig (he : |ε| = 1) (n : ℕ) :
    ((ε * (n:ℤ) : ℤ):ℝ) = kuzSign (r11Sign ε) * n := by
  rcases (abs_eq (by norm_num : (0:ℤ) ≤ 1)).mp he with rfl|rfl <;> norm_num [kuzSign,r11Sign]

theorem r11_kcont (ε : ℤ) : Continuous (r11SpecKernel P ε) := by
  unfold r11SpecKernel kuzRadialFromPlane; fun_prop

include hm hn in
theorem r11_lpos (c : CrossCuspModulus r) (hr : 0 < r) (hs : 0 < s) :
    0 < Real.sqrt ((m:ℝ)*n)/r9Modulus s c ∧
    (Real.sqrt ((m:ℝ)*n)/r9Modulus s c)^2 = (n:ℝ)*m/(r9Modulus s c)^2 := by
  refine ⟨div_pos (by positivity) (r11Qpos hr hs c),?_⟩
  rw [div_pow,Real.sq_sqrt (by positivity),mul_comm (m:ℝ)]

private theorem r11_shift (d : ℝ) :
    MeasurePreserving (fun x : ℝ => x + d) (volume.restrict (Ioi 0)) (volume.restrict (Ioi d)) := by
  have hemb := (MeasurableEquiv.addRight d).measurableEmbedding
  have hMP := (measurePreserving_add_right (volume : Measure ℝ) d).restrict_image_emb hemb (Ioi 0)
  have he : (fun x : ℝ => x + d) '' Ioi 0 = Ioi d := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact lt_add_of_pos_left d hx
    · intro hz
      exact ⟨z - d, mem_Ioi.mpr (sub_pos.mpr (mem_Ioi.mp hz)), sub_add_cancel _ _⟩
  rwa [he] at hMP

theorem r11_hankel_shift (ε : ℤ) (v : ℝ) :
    r10Hankel ε P v = (Real.pi:ℝ) • ∫ t in Ioi (0:ℝ),
      r11SpecKernel P ε t * r9J0 (v * Real.sqrt (t + kuzOffset (r11Sign ε))) := by
  let d : ℝ := if ε = 1 then 1 else 0
  have hd : kuzOffset (r11Sign ε) = d := by simp [kuzOffset,r11Sign,d]
  rw [r10Hankel,hd,← (r11_shift d).integral_comp (MeasurableEquiv.addRight d).measurableEmbedding]
  rfl

include he hm in
theorem r11_geo_row (c : CrossCuspModulus r) :
    (2 * (Real.sqrt ((m:ℝ)*n):ℂ) * crossCuspHeightArithmetic hs hrs m (ε*n) c) *
    (∫ u in Ioi (0:ℝ), u⁻¹ • r11Row hr hs P ε m hn c u) =
    r10Orbital hs hrs ε P m n c := by
  obtain ⟨hL,hL'⟩ := r11_lpos hm hn c hr hs
  have h := integral_crossCusp_commonHeight_j0 (r11Sign ε) (r11_kcont P ε)
    (r11_decay P ε) (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hm) (r11Qpos hr hs c)
    hL hL' (r11_sig he n) (Int.cast_natCast m)
  unfold r11Row r10Orbital r9Arg
  rw [h,r11_hankel_shift]
  simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  ring
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11GeoSum

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set
variable {r s m n : ℕ} (hr : 0 < r) (hs : 0 < s) (hrs : r.Coprime s)
    (P : 𝓢(ℂ,ℂ)) {ε : ℤ} (he : |ε| = 1) (hm : 0 < m) (hn : 0 < n)

include he hm in
theorem r11_geo_sum :
    IntegrableOn (r11Off hr hs hrs P ε m hn) (Ioi (0:ℝ)) ∧
    (∫ u in Ioi (0:ℝ), r11Off hr hs hrs P ε m hn u) =
      ∑' c, r10Orbital hs hrs ε P m n c := by
  let A := crossCuspHeightArithmetic hs hrs m (ε*n)
  let X := 2 * (Real.sqrt ((m:ℝ)*n):ℂ)
  let F (c : CrossCuspModulus r) (u : ℝ) :=
    X * A c * (u⁻¹ • r11Row hr hs P ε m hn c u)
  have heq : r11Off hr hs hrs P ε m hn = fun u => ∑' c, F c u := by
    funext u
    unfold r11Off
    rw [← tsum_mul_left]
    refine tsum_congr (fun c => ?_)
    simp only [F,X,A,Complex.real_smul,Complex.ofReal_inv,div_eq_mul_inv]
    ring
  obtain ⟨C,hC,h⟩ := crossCuspCommonHeight_integrable_norm_bound (r11Sign ε)
    (r11_kcont P ε) (r11_decay P ε)
  have h0 (c : CrossCuspModulus r) :=
    h (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hm) (r11Qpos hr hs c)
      (r11_lpos hm hn c hr hs).1 (r11_lpos hm hn c hr hs).2 (r11_sig he n) (Int.cast_natCast m)
  have hi (c) : IntegrableOn (F c) (Ioi (0:ℝ)) := (h0 c).1.const_mul _
  have ht : Summable (fun c => ‖A c‖ / (r9Modulus s c)^2) :=
    summable_crossCuspHeightArithmetic_norm_div_sq hr hs hrs (by positivity) _
  have hsum : Summable (fun c => ∫ u in Ioi (0:ℝ), ‖F c u‖) := by
    refine (ht.mul_left (‖X‖*C)).of_nonneg_of_le
      (fun _ => integral_nonneg (fun _ => norm_nonneg _)) (fun c => ?_)
    simp only [F,norm_mul,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (h0 c).2 (by positivity : 0 ≤ ‖X‖*‖A c‖)).trans_eq (by ring)
  rw [heq]
  constructor
  · apply integrable_tsum_of_finite_sum_eNorm (fun i => (hi i).aestronglyMeasurable)
    simp_rw [← fun i => ofReal_integral_norm_eq_lintegral_eNorm (hi i)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hsum]
    exact ENNReal.ofReal_lt_top
  · rw [← integral_tsum_of_summable_integral_norm hi hsum]
    apply tsum_congr
    intro c
    unfold F
    rw [integral_const_mul]
    exact r11_geo_row hr hs hrs P he hm hn c

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11SechFourier

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson BilateralLocal.Petersson.Window

open Complex MeasureTheory Set

noncomputable section

private def sigmoid (u : ℝ) : ℝ := Real.exp (2 * u) / (1 + Real.exp (2 * u))

private theorem sigmoid_mem (u : ℝ) : sigmoid u ∈ Ioo (0 : ℝ) 1 := by
  have he := Real.exp_pos (2 * u)
  have hd : 0 < 1 + Real.exp (2 * u) := by positivity
  exact ⟨div_pos he hd, (div_lt_one hd).mpr (by linarith)⟩

private theorem sigmoid_compl (u : ℝ) : 1 - sigmoid u = (1 + Real.exp (2 * u))⁻¹ := by
  unfold sigmoid
  field_simp [show 0 < 1 + Real.exp (2 * u) by positivity]
  ring

private theorem sigmoid_deriv (u : ℝ) :
    HasDerivAt sigmoid (2 * Real.exp (2 * u) / (1 + Real.exp (2 * u)) ^ 2) u := by
  have h := ((hasDerivAt_id u).const_mul (2 : ℝ)).exp
  have hd : 0 < 1 + Real.exp (2 * u) := by positivity
  convert h.div (h.const_add 1) hd.ne' using 1
  · rfl
  · simp only [id_eq]
    field_simp
    ring

private theorem sigmoid_range : sigmoid '' (univ : Set ℝ) = Ioo 0 1 := by
  ext v
  constructor
  · rintro ⟨u, _, rfl⟩
    exact sigmoid_mem u
  · intro hv
    have hv' : 0 < 1 - v := sub_pos.mpr hv.2
    have he : 0 < v / (1 - v) := div_pos hv.1 hv'
    refine ⟨Real.log (v / (1 - v)) / 2, mem_univ _, ?_⟩
    rw [sigmoid, show (2 : ℝ) * (Real.log (v / (1 - v)) / 2) =
      Real.log (v / (1 - v)) by ring, Real.exp_log he]
    field_simp [hv'.ne']
    ring

private def sechFourierIntegrand (s : ℂ) (u : ℝ) : ℂ :=
  Complex.exp ((2 * s) * (u : ℂ)) / (Real.cosh u : ℂ)

private theorem sigmoid_beta_weight (s : ℂ) (u : ℝ) :
    let z : ℂ := 1 / 2 + s
    (2 * Real.exp (2 * u) / (1 + Real.exp (2 * u)) ^ 2) •
      ((sigmoid u : ℂ) ^ (z - 1) * (1 - (sigmoid u : ℂ)) ^ (1 - z - 1)) =
      sechFourierIntegrand s u := by
  dsimp only
  let L := Real.log (1 + Real.exp (2 * u))
  let D := 1 + Real.exp (2 * u)
  have hD : 0 < D := by dsimp [D]; positivity
  have hLog : Real.log (sigmoid u) = 2 * u - L := by
    rw [sigmoid, Real.log_div (Real.exp_pos _).ne' hD.ne', Real.log_exp]
  have hLogC : Real.log (1 - sigmoid u) = -L := by
    rw [sigmoid_compl, Real.log_inv]
  have hz (a : ℝ) (ha : 0 < a) (s : ℂ) : (a : ℂ) ^ s = Complex.exp ((Real.log a : ℂ) * s) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'), Complex.ofReal_log ha.le]
  have he : Real.exp L = D := Real.exp_log hD
  have hEp : Real.exp (2 * u) = Real.exp u ^ 2 := by rw [pow_two, ← Real.exp_add]; ring_nf
  have hCosh : Real.cosh u = D / (2 * Real.exp u) := by
    rw [Real.cosh_eq, Real.exp_neg]
    dsimp only [D]
    rw [hEp]
    field_simp [(Real.exp_pos u).ne']
    ring
  rw [show (1 - (sigmoid u : ℂ)) = ((1 - sigmoid u : ℝ) : ℂ) by push_cast; rfl,
    hz _ (sigmoid_mem u).1,
    hz _ (sub_pos.mpr (sigmoid_mem u).2), hLog, hLogC, ← Complex.exp_add]
  have hExpo :
      ((2 * u - L : ℝ) : ℂ) * (1 / 2 + s - 1) +
          ((-L : ℝ) : ℂ) * (1 - (1 / 2 + s) - 1) =
        (2 * s) * (u : ℂ) + ((L - u : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hExpo, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_sub, he, sechFourierIntegrand,
    hCosh, Complex.real_smul]
  change ((2 * Real.exp (2 * u) / D ^ 2 : ℝ) : ℂ) * _ = _
  rw [hEp]
  push_cast
  have hD' : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
  have hE' : (Real.exp u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'
  field_simp [hD', hE']

  
theorem integral_sech_bilateral (s : ℂ) (hs : |s.re| < 1 / 2) :
    (∫ u : ℝ, Complex.exp ((2 * s) * (u : ℂ)) / (Real.cosh u : ℂ)) =
      (Real.pi : ℂ) / Complex.cos ((Real.pi : ℂ) * s) := by
  let z : ℂ := 1 / 2 + s
  let F (v : ℝ) : ℂ := (v : ℂ) ^ (z - 1) * (1 - (v : ℂ)) ^ (1 - z - 1)
  have hMono : Monotone sigmoid :=
    (monotone_of_deriv_nonneg (fun u => (sigmoid_deriv u).differentiableAt) (fun u => by
      rw [(sigmoid_deriv u).deriv]; positivity))
  have hJac := integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ
    (fun u _ => (sigmoid_deriv u).hasDerivWithinAt) (hMono.monotoneOn univ) F
  rw [sigmoid_range, setIntegral_univ] at hJac
  simp_rw [show ∀ u : ℝ, (2 * Real.exp (2 * u) / (1 + Real.exp (2 * u)) ^ 2) • F (sigmoid u) =
      sechFourierIntegrand s u from sigmoid_beta_weight s] at hJac
  have hRe : z.re = 1 / 2 + s.re := by norm_num [z]
  have hRe' : (1 - z).re = 1 / 2 - s.re := by simp only [Complex.sub_re, Complex.one_re, hRe]; ring
  have hBeta : (∫ v in Ioo (0 : ℝ) 1, F v) = Complex.betaIntegral z (1 - z) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hSin : Complex.sin ((Real.pi : ℂ) * z) = Complex.cos ((Real.pi : ℂ) * s) := by
    rw [show (Real.pi : ℂ) * z = ((Real.pi / 2 : ℝ) : ℂ) + (Real.pi : ℂ) * s by
      dsimp only [z]; push_cast; ring, Complex.sin_add, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
      Real.sin_pi_div_two, Real.cos_pi_div_two]
    simp
  change (∫ u : ℝ, sechFourierIntegrand s u) = _
  rw [← hJac, hBeta, Complex.betaIntegral_eq_Gamma_mul_div _ _
    (by linarith [(abs_lt.mp hs).1]) (by linarith [(abs_lt.mp hs).2]),
    show z + (1 - z) = 1 by ring, Complex.Gamma_one, div_one, Complex.Gamma_mul_Gamma_one_sub, hSin]

theorem integrable_sech_bilateral (s : ℂ) (hs : |s.re| < 1 / 2) :
    Integrable (fun u : ℝ => Complex.exp ((2 * s) * (u : ℂ)) / (Real.cosh u : ℂ)) := by
  let z : ℂ := 1 / 2 + s
  let F (v : ℝ) : ℂ := (v : ℂ) ^ (z - 1) * (1 - (v : ℂ)) ^ (1 - z - 1)
  have hRe : z.re = 1 / 2 + s.re := by norm_num [z]
  have hRe' : (1 - z).re = 1 / 2 - s.re := by simp only [Complex.sub_re, Complex.one_re, hRe]; ring
  have hB := Complex.betaIntegral_convergent (u := z) (v := 1 - z)
    (by linarith [(abs_lt.mp hs).1]) (by linarith [(abs_lt.mp hs).2])
  have hF : IntegrableOn F (Ioo (0 : ℝ) 1) := by
    have hI : IntegrableOn F (Ioc (0 : ℝ) 1) := hB.1
    exact hI.mono_set Ioo_subset_Ioc_self
  have hMono : Monotone sigmoid :=
    monotone_of_deriv_nonneg (fun u => (sigmoid_deriv u).differentiableAt) (fun u => by
      rw [(sigmoid_deriv u).deriv]; positivity)
  have hJac := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn MeasurableSet.univ
    (fun u _ => (sigmoid_deriv u).hasDerivWithinAt) (hMono.monotoneOn univ) F
  rw [sigmoid_range, integrableOn_univ] at hJac
  simp_rw [show ∀ u : ℝ, (2 * Real.exp (2 * u) / (1 + Real.exp (2 * u)) ^ 2) • F (sigmoid u) =
      sechFourierIntegrand s u from sigmoid_beta_weight s] at hJac
  exact hJac.mp hF

  
theorem integral_sech_fourier (t : ℝ) :
    (∫ u : ℝ, Complex.exp ((2 * (t : ℂ) * I) * (u : ℂ)) / (Real.cosh u : ℂ)) =
      (Real.pi / Real.cosh (Real.pi * t) : ℝ) := by
  have h := integral_sech_bilateral ((t : ℂ) * I) (by norm_num [Complex.mul_re])
  rw [show (Real.pi : ℂ) * ((t : ℂ) * I) = ((Real.pi * t : ℝ) : ℂ) * I by push_cast; ring,
    Complex.cos_mul_I, ← Complex.ofReal_cosh, ← Complex.ofReal_div] at h
  simpa only [mul_assoc] using h

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11KSquareKernel

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson BilateralLocal.Petersson.Window

open Complex MeasureTheory Set

noncomputable section

private def sechProfile (u : ℝ) : ℝ := (Real.cosh u)⁻¹

private theorem integrable_sechProfile : Integrable sechProfile := by
  have h : Continuous sechProfile := Real.continuous_cosh.inv₀ (fun _ => (Real.cosh_pos _).ne')
  refine (integrable_exp_abs_neg.const_mul 2).mono' h.aestronglyMeasurable ?_
  filter_upwards with u
  change ‖(Real.cosh u)⁻¹‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.cosh_pos u))]
  change (Real.cosh u)⁻¹ ≤ 2 * Real.exp (-|u|)
  rw [Real.exp_neg]
  apply (le_div_iff₀ (Real.exp_pos |u|)).mpr
  have hBound := mul_le_mul_of_nonneg_left (exp_abs_le_two_mul_cosh u)
    (inv_nonneg.mpr (Real.cosh_pos u).le)
  calc
    _ ≤ (Real.cosh u)⁻¹ * (2 * Real.cosh u) := hBound
    _ = 2 := by field_simp

theorem norm_exp_spectral_phase (t u : ℝ) : ‖Complex.exp ((t : ℂ) * I * (u : ℂ))‖ = 1 := by
  simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private def phaseSech (z : ℂ) (u : ℝ) : ℂ :=
  Complex.exp ((2 * z) * (u : ℂ)) / (Real.cosh u : ℂ)

private theorem integral_sechProfile : (∫ u, sechProfile u) = Real.pi := by
  have h := integral_sech_fourier 0
  have hC : (∫ u : ℝ, (sechProfile u : ℂ)) = Complex.ofReal (∫ u, sechProfile u) :=
    integral_ofReal (𝕜 := ℂ) (f := sechProfile)
  simp only [ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, Real.cosh_zero, div_one] at h
  rw [← Complex.ofReal_inj, ← hC, ← h]
  congr 1
  funext u
  simp [sechProfile, one_div]

  
def kuznetsovKSquareKernel (z : ℂ) (u v : ℝ) : ℂ :=
  Complex.exp (z * ((u + v : ℝ) : ℂ)) / ((Real.cosh u + Real.cosh v : ℝ) : ℂ)

theorem kuznetsovKSquareKernel_norm (z : ℂ) (u v : ℝ) :
    ‖kuznetsovKSquareKernel z u v‖ = Real.exp (z.re * (u + v)) / (Real.cosh u + Real.cosh v) := by
  rw [kuznetsovKSquareKernel, norm_div, Complex.norm_exp, Complex.norm_real,
    Real.norm_of_nonneg (add_pos (Real.cosh_pos u) (Real.cosh_pos v)).le]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem integrable_kuznetsovKSquareKernel_norm {z : ℂ} (hz : |z.re| < 1 / 2) :
    Integrable (fun uv : ℝ × ℝ => Real.exp (z.re * (uv.1 + uv.2)) / (Real.cosh uv.1 + Real.cosh uv.2))
      ((volume : Measure ℝ).prod volume) := by
  let a := |z.re|
  let b := 1 / 2 - a
  have hb : 0 < b := sub_pos.mpr hz
  let G (u : ℝ) := Real.exp (-(b * |u|))
  have hG : Integrable G := by
    refine (integrable_exp_abs_neg.comp_div (inv_ne_zero hb.ne')).congr ?_
    filter_upwards with u
    change Real.exp (-|u / b⁻¹|) = Real.exp (-(b * |u|))
    rw [abs_div, abs_of_pos (inv_pos.mpr hb), div_inv_eq_mul, mul_comm |u| b]
  have hC : Continuous fun uv : ℝ × ℝ => Real.exp (z.re * (uv.1 + uv.2)) /
      (Real.cosh uv.1 + Real.cosh uv.2) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_fst.add continuous_snd))).div
      ((Real.continuous_cosh.comp continuous_fst).add (Real.continuous_cosh.comp continuous_snd))
      (fun uv => (add_pos (Real.cosh_pos uv.1) (Real.cosh_pos uv.2)).ne')
  refine ((hG.mul_prod hG).const_mul 2).mono' hC.aestronglyMeasurable ?_
  filter_upwards with uv
  rcases uv with ⟨u, v⟩
  have hP := add_pos (Real.cosh_pos u) (Real.cosh_pos v)
  simp only [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) hP)]
  change Real.exp (z.re * (u + v)) / (Real.cosh u + Real.cosh v) ≤ 2 * (G u * G v)
  let A := |u| / 2 + |v| / 2
  have hA : Real.exp A ≤ 2 * (Real.cosh u + Real.cosh v) := by
    rcases le_total |u| |v| with h | h
    · have hA' : A ≤ |v| := by dsimp only [A]; linarith
      linarith only [(Real.exp_le_exp.mpr hA').trans (exp_abs_le_two_mul_cosh v), Real.cosh_pos u]
    · have hA' : A ≤ |u| := by dsimp only [A]; linarith
      linarith only [(Real.exp_le_exp.mpr hA').trans (exp_abs_le_two_mul_cosh u), Real.cosh_pos v]
  have hInv : (Real.cosh u + Real.cosh v)⁻¹ ≤ 2 * Real.exp (-A) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.exp_pos A)).mpr
    calc
      _ ≤ (Real.cosh u + Real.cosh v)⁻¹ * (2 * (Real.cosh u + Real.cosh v)) :=
        mul_le_mul_of_nonneg_left hA (inv_nonneg.mpr hP.le)
      _ = 2 := by field_simp
  have hPhase : z.re * (u + v) ≤ a * (|u| + |v|) := by
    calc
      _ ≤ |z.re * (u + v)| := le_abs_self _
      _ = a * |u + v| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (abs_add_le u v) (abs_nonneg _)
  rw [div_eq_mul_inv]
  calc
    _ ≤ Real.exp (a * (|u| + |v|)) * (2 * Real.exp (-A)) :=
      mul_le_mul (Real.exp_le_exp.mpr hPhase) hInv (inv_nonneg.mpr hP.le) (Real.exp_pos _).le
    _ = _ := by
      dsimp only [G, A, b]
      rw [show ∀ x y : ℝ, x * (2 * y) = 2 * (x * y) by intros; ring,
        ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring

private theorem kuznetsovKSquareKernel_diagonalize (z : ℂ) (u p : ℝ) :
    kuznetsovKSquareKernel z u (2 * p - u) =
      (2 : ℂ)⁻¹ * phaseSech z p * (sechProfile (u - p) : ℂ) := by
  have hC : Real.cosh u + Real.cosh (2 * p - u) = 2 * Real.cosh p * Real.cosh (u - p) := by
    calc
      _ = Real.cosh (p + (u - p)) + Real.cosh (p - (u - p)) :=
        congrArg₂ (fun a b : ℝ => Real.cosh a + Real.cosh b) (by ring) (by ring)
      _ = _ := by rw [Real.cosh_add p (u - p), Real.cosh_sub p (u - p)]; ring
  rw [kuznetsovKSquareKernel, show u + (2 * p - u) = 2 * p by ring, hC]
  unfold phaseSech sechProfile
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  rw [show z * (2 * (p : ℂ)) = (2 * z) * (p : ℂ) by ring]
  ring

private theorem integrable_KSquareKernel_shear (z : ℂ) (hz : |z.re| < 1 / 2) :
    Integrable (fun up : ℝ × ℝ => kuznetsovKSquareKernel z up.1 (2 * up.2 - up.1))
      ((volume : Measure ℝ).prod volume) := by
  have hC : Continuous fun up : ℝ × ℝ => kuznetsovKSquareKernel z up.1 (2 * up.2 - up.1) := by
    unfold kuznetsovKSquareKernel
    apply Continuous.div (by fun_prop)
      (Complex.continuous_ofReal.comp ((Real.continuous_cosh.comp continuous_fst).add
        (Real.continuous_cosh.comp ((continuous_const.mul continuous_snd).sub continuous_fst))))
    exact fun up => Complex.ofReal_ne_zero.mpr (add_pos (Real.cosh_pos _) (Real.cosh_pos _)).ne'
  apply (integrable_prod_iff' hC.aestronglyMeasurable).mpr
  constructor
  · filter_upwards with p
    simp_rw [kuznetsovKSquareKernel_diagonalize]
    exact ((integrable_sechProfile.comp_sub_right p).ofReal).const_mul _
  · have hEq (p : ℝ) : (∫ u : ℝ, ‖kuznetsovKSquareKernel z u (2 * p - u)‖) =
        2⁻¹ * ‖phaseSech z p‖ * Real.pi := by
      have hPoint (u : ℝ) : ‖kuznetsovKSquareKernel z u (2 * p - u)‖ =
          2⁻¹ * ‖phaseSech z p‖ * sechProfile (u - p) := by
        rw [kuznetsovKSquareKernel_diagonalize, norm_mul, norm_mul, norm_inv, norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg
            (show 0 ≤ sechProfile (u - p) from inv_nonneg.mpr (Real.cosh_pos _).le)]
      simp_rw [hPoint]
      rw [integral_const_mul, integral_sub_right_eq_self (μ := volume) sechProfile p, integral_sechProfile]
    simp_rw [hEq]
    exact ((integrable_sech_bilateral z hz).norm.const_mul _).mul_const _

theorem integral_kuznetsovKSquareKernel (z : ℂ) (hz : |z.re| < 1 / 2) :
    (∫ u : ℝ, ∫ v : ℝ, kuznetsovKSquareKernel z u v) =
      (Real.pi : ℂ) ^ 2 / Complex.cos ((Real.pi : ℂ) * z) := by
  have hAffine (u : ℝ) : (∫ v : ℝ, kuznetsovKSquareKernel z u v) =
      2 * ∫ p : ℝ, kuznetsovKSquareKernel z u (2 * p - u) := by
    let F (x : ℝ) := kuznetsovKSquareKernel z u (x - u)
    have hScale := Measure.integral_comp_mul_left F (2 : ℝ)
    rw [abs_inv, abs_of_pos (by norm_num : (0 : ℝ) < 2), Complex.real_smul, Complex.ofReal_inv] at hScale
    have hShift : (∫ x : ℝ, F x) = ∫ x : ℝ, kuznetsovKSquareKernel z u x := integral_sub_right_eq_self _ _
    rw [hShift] at hScale
    norm_num at hScale
    rw [show (fun p : ℝ => F (2 * p)) = (fun p => kuznetsovKSquareKernel z u (2 * p - u)) from rfl] at hScale
    rw [hScale]
    ring
  simp_rw [hAffine]
  rw [integral_const_mul, integral_integral_swap (integrable_KSquareKernel_shear z hz)]
  have hInner (p : ℝ) : (∫ u : ℝ, kuznetsovKSquareKernel z u (2 * p - u)) =
      (2 : ℂ)⁻¹ * phaseSech z p * (Real.pi : ℂ) := by
    simp_rw [kuznetsovKSquareKernel_diagonalize]
    rw [integral_const_mul, integral_sub_right_eq_self (μ := volume) (fun u : ℝ => (sechProfile u : ℂ)) p]
    have hC : (∫ u : ℝ, (sechProfile u : ℂ)) = Complex.ofReal (∫ u, sechProfile u) :=
      integral_ofReal (𝕜 := ℂ) (f := sechProfile)
    rw [hC, integral_sechProfile]
  simp_rw [hInner, mul_assoc]
  rw [integral_const_mul, integral_mul_const]
  change 2 * (2⁻¹ * ((∫ p : ℝ,
    Complex.exp ((2 * z) * (p : ℂ)) / (Real.cosh p : ℂ)) * (Real.pi : ℂ))) = _
  rw [integral_sech_bilateral z hz]
  ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11KSquareIntegral

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson BilateralLocal.Petersson.Window

open Complex MeasureTheory Set

noncomputable section

private def KSquareExponent (z : ℂ) (x : ℝ) (uv : ℝ × ℝ) : ℂ :=
  Complex.exp (z * ((uv.1 + uv.2 : ℝ) : ℂ) -
    ((x * (Real.cosh uv.1 + Real.cosh uv.2) : ℝ) : ℂ))

private theorem KSquareExponent_norm (z : ℂ) (x : ℝ) (uv : ℝ × ℝ) :
    ‖KSquareExponent z x uv‖ =
      Real.exp (z.re * (uv.1 + uv.2)) * Real.exp (-x * (Real.cosh uv.1 + Real.cosh uv.2)) := by
  rw [KSquareExponent, Complex.exp_sub, norm_div, Complex.norm_exp,
    ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    div_eq_mul_inv, ← Real.exp_neg, neg_mul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private theorem integral_exp_neg_mul_Ioi_zero {a : ℝ} (ha : 0 < a) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-x * a)) = a⁻¹ := by
  calc
    _ = ∫ x in Ioi (0 : ℝ), Real.exp (-(a * x)) := by simp [mul_comm]
    _ = a⁻¹ := by
      rw [integral_comp_mul_left_Ioi (fun x => Real.exp (-x)) 0 ha,
        mul_zero, integral_exp_neg_Ioi_zero, smul_eq_mul, mul_one]

private theorem integrable_KSquareExponent_swap (z : ℂ) (hz : |z.re| < 1 / 2) :
    Integrable (fun p : ((ℝ × ℝ) × ℝ) => KSquareExponent z p.2 p.1)
      (((volume : Measure ℝ).prod volume).prod (volume.restrict (Ioi 0))) := by
  have hC : Continuous fun p : ((ℝ × ℝ) × ℝ) => KSquareExponent z p.2 p.1 := by
    unfold KSquareExponent
    fun_prop
  refine (integrable_prod_iff hC.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards with uv
    have hA : 1 ≤ Real.cosh uv.1 + Real.cosh uv.2 := by linarith [Real.one_le_cosh uv.1, Real.one_le_cosh uv.2]
    refine ((integrableOn_exp_neg_Ioi 0).const_mul (Real.exp (z.re * (uv.1 + uv.2)))).mono' ?_ ?_
    · exact (hC.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [KSquareExponent_norm]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        linarith [mul_le_mul_of_nonneg_left hA (le_of_lt hx)])) (Real.exp_nonneg _)
  · simp_rw [KSquareExponent_norm, integral_const_mul, integral_exp_neg_mul_Ioi_zero
      (add_pos (Real.cosh_pos _) (Real.cosh_pos _)), ← div_eq_mul_inv]
    exact integrable_kuznetsovKSquareKernel_norm hz

private theorem integral_KSquareExponent_arg (z : ℂ) (uv : ℝ × ℝ) :
    (∫ x in Ioi (0 : ℝ), KSquareExponent z x uv) = kuznetsovKSquareKernel z uv.1 uv.2 := by
  let A := Real.cosh uv.1 + Real.cosh uv.2
  have hA : 0 < A := add_pos (Real.cosh_pos _) (Real.cosh_pos _)
  have hE (x : ℝ) : KSquareExponent z x uv =
      Complex.exp (z * ((uv.1 + uv.2 : ℝ) : ℂ)) * (Real.exp (-x * A) : ℂ) := by
    rw [KSquareExponent, Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg, Complex.ofReal_exp,
      ← Complex.ofReal_neg, neg_mul]
  simp_rw [hE]
  have hC : (∫ x in Ioi (0 : ℝ), (Real.exp (-x * A) : ℂ)) =
      Complex.ofReal (∫ x in Ioi (0 : ℝ), Real.exp (-x * A)) :=
    integral_ofReal (𝕜 := ℂ) (f := fun x : ℝ => Real.exp (-x * A))
  rw [integral_const_mul, hC, integral_exp_neg_mul_Ioi_zero hA,
    kuznetsovKSquareKernel, Complex.ofReal_inv, div_eq_mul_inv]

private theorem KSquare_pointwise (z : ℂ) (x : ℝ) :
    eisensteinBesselK z x ^ 2 =
      (1 / 4 : ℂ) * ∫ uv : ℝ × ℝ, KSquareExponent z x uv ∂(volume : Measure ℝ).prod volume := by
  let F (u : ℝ) := Complex.exp (z * (u : ℂ) - (x * Real.cosh u : ℝ))
  have hP (uv : ℝ × ℝ) : KSquareExponent z x uv = F uv.1 * F uv.2 := by
    dsimp only [KSquareExponent, F]
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  simp_rw [hP]
  rw [integral_prod_mul]
  change ((1 / 2 : ℂ) * ∫ u, F u) ^ 2 = _
  ring

  
theorem integral_eisensteinBesselK_sq {z : ℂ} (hz : |z.re| < 1 / 2) :
    (∫ x in Ioi (0 : ℝ), eisensteinBesselK z x ^ 2) =
      (Real.pi : ℂ) ^ 2 / (4 * Complex.cos ((Real.pi : ℂ) * z)) := by
  simp_rw [KSquare_pointwise]
  rw [integral_const_mul,
    ← integral_integral_swap (integrable_KSquareExponent_swap z hz)]
  simp_rw [integral_KSquareExponent_arg]
  have hInt : Integrable (fun uv : ℝ × ℝ => kuznetsovKSquareKernel z uv.1 uv.2)
      ((volume : Measure ℝ).prod volume) := by
    apply (integrable_kuznetsovKSquareKernel_norm hz).mono'
    · apply Continuous.aestronglyMeasurable
      unfold kuznetsovKSquareKernel
      apply Continuous.div (by fun_prop)
        (Complex.continuous_ofReal.comp ((Real.continuous_cosh.comp continuous_fst).add
          (Real.continuous_cosh.comp continuous_snd)))
      exact fun _ => Complex.ofReal_ne_zero.mpr (add_pos (Real.cosh_pos _) (Real.cosh_pos _)).ne'
    · filter_upwards with uv
      exact (kuznetsovKSquareKernel_norm z uv.1 uv.2).le
  rw [integral_prod _ hInt, integral_kuznetsovKSquareKernel z hz]
  ring

  
theorem integral_eisensteinBesselK_imaginary_sq (t : ℝ) :
    (∫ x in Ioi (0 : ℝ), eisensteinBesselK ((t : ℂ) * I) x ^ 2) =
      ((Real.pi ^ 2 / (4 * Real.cosh (Real.pi * t))) : ℝ) := by
  rw [integral_eisensteinBesselK_sq (z := (t : ℂ) * I) (by norm_num [Complex.mul_re]),
    show (Real.pi : ℂ) * ((t : ℂ) * I) = ((Real.pi * t : ℝ) : ℂ) * I by push_cast; ring,
    Complex.cos_mul_I, ← Complex.ofReal_cosh]
  push_cast
  rfl

  
theorem integral_eisensteinBesselK_exceptional_sq_two_pi {sigma : ℝ} (h : |sigma| < 1 / 2) :
    (∫ y in Ioi (0 : ℝ), eisensteinBesselK (sigma : ℂ) (2 * Real.pi * y) ^ 2) =
      ((Real.pi / (8 * Real.cos (Real.pi * sigma))) : ℝ) := by
  let F (y : ℝ) := eisensteinBesselK (sigma : ℂ) y ^ 2
  change (∫ y in Ioi (0 : ℝ), F (2 * Real.pi * y)) = _
  rw [integral_comp_mul_left_Ioi F 0 (by positivity : 0 < 2 * Real.pi), mul_zero]
  change (2 * Real.pi)⁻¹ • (∫ y in Ioi (0 : ℝ), eisensteinBesselK (sigma : ℂ) y ^ 2) = _
  rw [integral_eisensteinBesselK_sq (z := (sigma : ℂ)) (by simpa only [Complex.ofReal_re] using h),
    ← Complex.ofReal_mul, ← Complex.ofReal_cos, Complex.real_smul]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne']
  ring

theorem integrableOn_eisensteinBesselK_imaginary_sq (t : ℝ) :
    IntegrableOn (fun x : ℝ => eisensteinBesselK ((t : ℂ) * I) x ^ 2) (Ioi 0) := by
  by_contra h
  have hF := integral_eisensteinBesselK_imaginary_sq t
  rw [integral_undef h] at hF
  exact (Complex.ofReal_ne_zero.mpr (by positivity)) hF.symm

  
theorem integral_eisensteinBesselK_imaginary_sq_two_pi (t : ℝ) :
    (∫ y in Ioi (0 : ℝ), eisensteinBesselK ((t : ℂ) * I) (2 * Real.pi * y) ^ 2) =
      ((Real.pi / (8 * Real.cosh (Real.pi * t))) : ℝ) := by
  let F (y : ℝ) := eisensteinBesselK ((t : ℂ) * I) y ^ 2
  change (∫ y in Ioi (0 : ℝ), F (2 * Real.pi * y)) = _
  rw [integral_comp_mul_left_Ioi F 0 (by positivity : 0 < 2 * Real.pi), mul_zero,
    show (∫ y in Ioi (0 : ℝ), F y) = ((Real.pi ^ 2 / (4 * Real.cosh (Real.pi * t))) : ℝ)
      from integral_eisensteinBesselK_imaginary_sq t, Complex.real_smul]
  rw [← Complex.ofReal_mul, Complex.ofReal_inj]
  field_simp [Real.pi_pos.ne', (Real.cosh_pos _).ne']
  norm_num

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11CommonHeightSpectral

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson BilateralLocal.Petersson.Window

open Complex MeasureTheory Set

noncomputable section

theorem kuzCommonHeight_sqrt_mul_inv {M N u : ℝ} (hM : 0 < M) (hu : 0 < u) :
    (u⁻¹ : ℂ) * ((Real.sqrt (u / M) : ℂ) * (Real.sqrt (u / N) : ℂ)) =
      (Real.sqrt (M * N) : ℂ)⁻¹ := by
  have hS : Real.sqrt (u / M) * Real.sqrt (u / N) = u / Real.sqrt (M * N) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ u / M),
      show (u / M) * (u / N) = u ^ 2 / (M * N) by ring,
      Real.sqrt_div (sq_nonneg u), Real.sqrt_sq hu.le]
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hS,
    div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hu.ne', one_mul, Complex.ofReal_inv]

def kuzCommonRegularKernel (t u : ℝ) : ℂ :=
  eisensteinBesselK ((t : ℂ) * I) (2 * Real.pi * u) ^ 2

theorem integral_norm_kuzCommonRegularKernel (t : ℝ) :
    (∫ u in Ioi (0 : ℝ), ‖kuzCommonRegularKernel t u‖) = Real.pi / (8 * Real.cosh (Real.pi * t)) := by
  have hC := integral_eisensteinBesselK_imaginary_sq_two_pi t
  change (∫ u in Ioi (0 : ℝ), kuzCommonRegularKernel t u) = _ at hC
  have hEq (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) : ‖kuzCommonRegularKernel t u‖ = (kuzCommonRegularKernel t u).re := by
    have hU : 0 < u := hu
    rw [kuzCommonRegularKernel, eisensteinBesselK_imaginary t (by positivity), ← Complex.ofReal_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Complex.ofReal_re]
  have hI : IntegrableOn (kuzCommonRegularKernel t) (Ioi (0 : ℝ)) := by
    by_contra h
    rw [integral_undef h] at hC
    exact (Complex.ofReal_ne_zero.mpr (by positivity)) hC.symm
  have hRe : (∫ u in Ioi (0 : ℝ), (kuzCommonRegularKernel t u).re) =
      (∫ u in Ioi (0 : ℝ), kuzCommonRegularKernel t u).re := integral_re hI
  rw [setIntegral_congr_fun measurableSet_Ioi hEq, hRe, hC, Complex.ofReal_re]

theorem integrableOn_kuzCommonRegularKernel (t : ℝ) :
    IntegrableOn (kuzCommonRegularKernel t) (Ioi (0 : ℝ)) := by
  by_contra h
  have hC := integral_eisensteinBesselK_imaginary_sq_two_pi t
  change (∫ u in Ioi (0 : ℝ), kuzCommonRegularKernel t u) = _ at hC
  rw [integral_undef h] at hC
  exact (Complex.ofReal_ne_zero.mpr (by positivity)) hC.symm

theorem integral_tsum_kuzCommonRegularKernel {ι : Type*} [Countable ι] (p : ι → ℝ) (A : ι → ℂ)
    (hA : Summable (fun i => ‖A i‖ / Real.cosh (Real.pi * p i))) :
    (∫ u in Ioi (0 : ℝ), ∑' i, A i * kuzCommonRegularKernel (p i) u) =
      ∑' i, A i * ((Real.pi / (8 * Real.cosh (Real.pi * p i)) : ℝ) : ℂ) := by
  let F (i : ι) (u : ℝ) := A i * kuzCommonRegularKernel (p i) u
  have hInt (i : ι) : IntegrableOn (F i) (Ioi (0 : ℝ)) :=
    (integrableOn_kuzCommonRegularKernel (p i)).const_mul _
  have hNorm (i : ι) : (∫ u in Ioi (0 : ℝ), ‖F i u‖) =
      (Real.pi / 8) * (‖A i‖ / Real.cosh (Real.pi * p i)) := by
    simp only [F, norm_mul, integral_const_mul, integral_norm_kuzCommonRegularKernel]
    ring
  have hS : Summable (fun i => ∫ u in Ioi (0 : ℝ), ‖F i u‖) := by
    simp_rw [hNorm]
    exact hA.mul_left _
  change (∫ u in Ioi (0 : ℝ), ∑' i, F i u) = _
  rw [← integral_tsum_of_summable_integral_norm hInt hS]
  apply tsum_congr
  intro i
  unfold F kuzCommonRegularKernel
  rw [integral_const_mul, integral_eisensteinBesselK_imaginary_sq_two_pi]

theorem measurable_kuzCommonRegularKernel : Measurable (Function.uncurry kuzCommonRegularKernel) := by
  let F (p : (ℝ × ℝ) × ℝ) :=
    Complex.exp (((p.1.1 : ℂ) * I) * (p.2 : ℂ) - ((2 * Real.pi * p.1.2 * Real.cosh p.2 : ℝ) : ℂ))
  have hF : Continuous F := by dsimp only [F]; fun_prop
  exact (hF.stronglyMeasurable.integral_prod_right'.measurable.const_mul (1 / 2 : ℂ)).pow_const 2

set_option maxHeartbeats 700000 in
theorem integrable_kuzCommonRegularKernel_mul {μ : Measure ℝ} [SigmaFinite μ] {A : ℝ → ℂ}
    (hA : Measurable A) (hI : Integrable (fun t => ‖A t‖ / Real.cosh (Real.pi * t)) μ) :
    Integrable (fun p : ℝ × ℝ => A p.1 * kuzCommonRegularKernel p.1 p.2)
      (μ.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let F (p : ℝ × ℝ) := A p.1 * kuzCommonRegularKernel p.1 p.2
  have hF : Measurable F := (hA.comp measurable_fst).mul measurable_kuzCommonRegularKernel
  have hSec (t : ℝ) : Integrable (fun u => F (t, u)) ν :=
    (integrableOn_kuzCommonRegularKernel t).const_mul (A t)
  change Integrable F (μ.prod ν)
  refine (integrable_prod_iff hF.aestronglyMeasurable).mpr ⟨Filter.Eventually.of_forall hSec, ?_⟩
  have hNorm (t : ℝ) : (∫ u, ‖F (t, u)‖ ∂ν) =
      (Real.pi / 8) * (‖A t‖ / Real.cosh (Real.pi * t)) := by
    simp only [F, norm_mul, integral_const_mul]
    change ‖A t‖ * (∫ u in Ioi (0 : ℝ), ‖kuzCommonRegularKernel t u‖) = _
    rw [integral_norm_kuzCommonRegularKernel]
    ring
  simp_rw [hNorm]
  exact hI.const_mul _

theorem integral_integral_kuzCommonRegularKernel {μ : Measure ℝ} [SigmaFinite μ] {A : ℝ → ℂ}
    (hA : Measurable A) (hI : Integrable (fun t => ‖A t‖ / Real.cosh (Real.pi * t)) μ) :
    (∫ u in Ioi (0 : ℝ), ∫ t, A t * kuzCommonRegularKernel t u ∂μ) =
      ∫ t, A t * ((Real.pi / (8 * Real.cosh (Real.pi * t)) : ℝ) : ℂ) ∂μ := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let F (p : ℝ × ℝ) := A p.1 * kuzCommonRegularKernel p.1 p.2
  have hInt : Integrable F (μ.prod ν) := integrable_kuzCommonRegularKernel_mul hA hI
  change (∫ u, (∫ t, F (t, u) ∂μ) ∂ν) = _
  rw [← integral_prod_symm F hInt, integral_prod F hInt]
  apply integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [F, kuzCommonRegularKernel, integral_const_mul]
  rw [integral_eisensteinBesselK_imaginary_sq_two_pi]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11RealKernel

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson BilateralLocal.Petersson.Window
open Complex MeasureTheory Set Filter
noncomputable section
  
private def realOrderBesselKernel (σ : ℝ) (j : ℕ) (x t : ℝ) : ℝ :=
  (-Real.cosh t) ^ j * Real.exp (-x * Real.cosh t) * Real.cosh (σ * t)

private theorem cosh_mul_le_cosh {σ : ℝ} (hσ : |σ| ≤ 1) (t : ℝ) :
    Real.cosh (σ * t) ≤ Real.cosh t := by
  apply Real.cosh_le_cosh.mpr
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hσ

theorem eisensteinBesselK_realOrder {σ : ℝ} (hσ : |σ| ≤ 1) {x : ℝ} (hx : 0 < x) :
    eisensteinBesselK (σ : ℂ) x = (realOrderBesselKDerivative σ 0 x : ℂ) := by
  let g (t : ℝ) : ℂ := Complex.exp ((σ : ℂ) * (t : ℂ) - (x * Real.cosh t : ℝ))
  have hn (t : ℝ) : ‖g t‖ = Real.exp (σ * t - x * Real.cosh t) := by
    rw [show σ * t - x * Real.cosh t = ((σ : ℂ) * (t : ℂ) - (x * Real.cosh t : ℝ)).re by
      simp [Complex.mul_re]]
    exact Complex.norm_exp _
  have hbound (t : ℝ) : ‖g t‖ ≤ 2 * (Real.cosh t ^ 1 * Real.exp (-x * Real.cosh t)) := by
    rw [hn, sub_eq_add_neg, Real.exp_add, pow_one, ← mul_assoc, neg_mul]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    calc
      _ ≤ 2 * Real.cosh (σ * t) := by rw [Real.cosh_eq]; linarith [Real.exp_nonneg (-(σ * t))]
      _ ≤ _ := by gcongr; exact cosh_mul_le_cosh hσ t
  have hgM : Measurable g := by unfold g; fun_prop
  have hg : Integrable g :=
    ((integrable_cosh_pow_exp_neg_mul_cosh 1 hx).const_mul 2).mono' hgM.aestronglyMeasurable
      (Eventually.of_forall hbound)
  have hg' : Integrable (fun t => g (-t)) := hg.comp_neg
  have hPair (t : ℝ) : g t + g (-t) = (2 : ℂ) * (realOrderBesselKernel σ 0 x t : ℂ) := by
    unfold g realOrderBesselKernel
    simp only [pow_zero, one_mul, Real.cosh_neg, sub_eq_add_neg, Complex.exp_add,
      Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_exp, mul_neg]
    push_cast
    rw [show Complex.cosh ((σ : ℂ) * (t : ℂ)) =
      (Complex.exp ((σ : ℂ) * (t : ℂ)) + Complex.exp (-((σ : ℂ) * (t : ℂ)))) / 2 from rfl]
    ring_nf
  have hReflect : (∫ t in Iic (0 : ℝ), g t) = ∫ t in Ioi (0 : ℝ), g (-t) := by simp
  change (1 / 2 : ℂ) * (∫ t : ℝ, g t) = _
  rw [← integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hg, compl_Ioi, hReflect,
    ← integral_add hg.integrableOn hg'.integrableOn]
  simp_rw [hPair, integral_const_mul]
  let f := realOrderBesselKernel σ 0 x
  change (1 / 2 : ℂ) * (2 * ∫ t : ℝ in Ioi 0, (f t : ℂ)) = _
  have hReal : (∫ t : ℝ in Ioi 0, (f t : ℂ)) = Complex.ofReal (∫ t : ℝ in Ioi 0, f t) :=
    integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioi (0 : ℝ))) (f := f)
  rw [hReal]
  change (1 / 2 : ℂ) * (2 * (realOrderBesselKDerivative σ 0 x : ℂ)) = _
  ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11CommonMaassKernel

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson BilateralLocal.Petersson.Window

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate

noncomputable section

def kuzCommonMaassKernel (ν : ℂ) (u : ℝ) : ℂ :=
  eisensteinBesselK ν (2 * Real.pi * u) ^ 2

theorem eisensteinBesselK_conj_eq_of_axis {ν : ℂ} (hν : |ν.re| < 1 / 2)
    (hAxis : ν.re = 0 ∨ ν.im = 0) {x : ℝ} (hx : 0 < x) :
    conj (eisensteinBesselK ν x) = eisensteinBesselK ν x := by
  rcases hAxis with hI | hR
  · have h : ν = (ν.im : ℂ) * I := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hI]
    rw [h, eisensteinBesselK_imaginary ν.im hx, Complex.conj_ofReal]
  · have h : ν = ν.re := by apply Complex.ext <;> simp [hR]
    rw [h, eisensteinBesselK_realOrder (by linarith : |ν.re| ≤ 1) hx, Complex.conj_ofReal]

theorem real_cos_pi_mul_pos_of_abs_lt_half {t : ℝ} (ht : |t| < 1 / 2) :
    0 < Real.cos (Real.pi * t) := by
  have h := abs_lt.mp ht
  exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [mul_lt_mul_of_pos_left h.1 Real.pi_pos],
    by nlinarith [mul_lt_mul_of_pos_left h.2 Real.pi_pos]⟩

private theorem cos_re_pos_of_axis {ν : ℂ} (hν : |ν.re| < 1 / 2)
    (hAxis : ν.re = 0 ∨ ν.im = 0) : 0 < (Complex.cos ((Real.pi : ℂ) * ν)).re := by
  rcases hAxis with hI | hR
  · have h : ν = (ν.im : ℂ) * I := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hI]
    rw [h, ← mul_assoc, ← Complex.ofReal_mul, Complex.cos_mul_I, ← Complex.ofReal_cosh, Complex.ofReal_re]
    exact Real.cosh_pos _
  · have h : ν = ν.re := by apply Complex.ext <;> simp [hR]
    rw [h, ← Complex.ofReal_mul, ← Complex.ofReal_cos, Complex.ofReal_re]
    exact real_cos_pi_mul_pos_of_abs_lt_half hν

theorem integral_kuzCommonMaassKernel {ν : ℂ} (hν : |ν.re| < 1 / 2)
    (hAxis : ν.re = 0 ∨ ν.im = 0) :
    (∫ u in Ioi (0 : ℝ), kuzCommonMaassKernel ν u) =
      (Real.pi : ℂ) / (8 * Complex.cos ((Real.pi : ℂ) * ν)) := by
  let F (u : ℝ) := eisensteinBesselK ν u ^ 2
  change (∫ u in Ioi (0 : ℝ), F (2 * Real.pi * u)) = _
  rw [integral_comp_mul_left_Ioi F 0 (by positivity : 0 < 2 * Real.pi), mul_zero]
  change (2 * Real.pi)⁻¹ • (∫ u in Ioi (0 : ℝ), eisensteinBesselK ν u ^ 2) = _
  rw [integral_eisensteinBesselK_sq hν, Complex.real_smul]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hCos : Complex.cos ((Real.pi : ℂ) * ν) ≠ 0 := by
    intro he
    have h := cos_re_pos_of_axis hν hAxis
    rw [he, Complex.zero_re] at h
    exact (lt_irrefl 0) h
  push_cast
  field_simp [hπ, hCos]
  norm_num

theorem integrableOn_kuzCommonMaassKernel {ν : ℂ} (hν : |ν.re| < 1 / 2)
    (hAxis : ν.re = 0 ∨ ν.im = 0) :
    IntegrableOn (kuzCommonMaassKernel ν) (Ioi (0 : ℝ)) := by
  by_contra hBad
  have h := integral_kuzCommonMaassKernel hν hAxis
  rw [integral_undef hBad] at h
  have hCos : Complex.cos ((Real.pi : ℂ) * ν) ≠ 0 := by
    intro he
    have hP := cos_re_pos_of_axis hν hAxis
    rw [he, Complex.zero_re] at hP
    exact (lt_irrefl 0) hP
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    (mul_ne_zero (by norm_num) hCos) h.symm

theorem integral_norm_kuzCommonMaassKernel {ν : ℂ} (hν : |ν.re| < 1 / 2)
    (hAxis : ν.re = 0 ∨ ν.im = 0) :
    (∫ u in Ioi (0 : ℝ), ‖kuzCommonMaassKernel ν u‖) =
      Real.pi / (8 * ‖Complex.cos ((Real.pi : ℂ) * ν)‖) := by
  have hInt := integrableOn_kuzCommonMaassKernel hν hAxis
  have hN (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
      ‖kuzCommonMaassKernel ν u‖ = (kuzCommonMaassKernel ν u).re := by
    have hx : 0 < 2 * Real.pi * u := mul_pos (by positivity) hu
    rcases hAxis with hI | hR
    · have h : ν = (ν.im : ℂ) * I := by
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hI]
      rw [h]
      simp only [kuzCommonMaassKernel, eisensteinBesselK_imaginary ν.im hx, ← Complex.ofReal_pow,
        Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), Complex.ofReal_re]
    · have h : ν = ν.re := by apply Complex.ext <;> simp [hR]
      rw [h]
      simp only [kuzCommonMaassKernel, eisensteinBesselK_realOrder (by linarith : |ν.re| ≤ 1) hx,
        ← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), Complex.ofReal_re]
  have hRe : (∫ u in Ioi (0 : ℝ), (kuzCommonMaassKernel ν u).re) =
      (∫ u in Ioi (0 : ℝ), kuzCommonMaassKernel ν u).re := integral_re hInt
  rw [setIntegral_congr_fun measurableSet_Ioi hN, hRe]
  have hP : 0 ≤ (∫ u in Ioi (0 : ℝ), kuzCommonMaassKernel ν u).re := by
    rw [← hRe, ← setIntegral_congr_fun measurableSet_Ioi hN]
    exact integral_nonneg (fun _ => norm_nonneg _)
  have hReal : (∫ u in Ioi (0 : ℝ), kuzCommonMaassKernel ν u).im = 0 := by
    have hC : conj (∫ u in Ioi (0 : ℝ), kuzCommonMaassKernel ν u) =
        ∫ u in Ioi (0 : ℝ), kuzCommonMaassKernel ν u := by
      rw [← integral_conj]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      have hx : 0 < 2 * Real.pi * u := mul_pos (by positivity) hu
      simp only [kuzCommonMaassKernel, map_pow, eisensteinBesselK_conj_eq_of_axis hν hAxis hx]
    have h := congrArg Complex.im hC
    rw [Complex.conj_im] at h
    linarith
  have hZ : (∫ u in Ioi (0 : ℝ), kuzCommonMaassKernel ν u) =
      ((∫ u in Ioi (0 : ℝ), kuzCommonMaassKernel ν u).re : ℂ) := by
    apply Complex.ext <;> simp [hReal]
  rw [← Real.norm_of_nonneg hP, ← Complex.norm_real, ← hZ, integral_kuzCommonMaassKernel hν hAxis,
    norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]

theorem integral_tsum_kuzCommonMaassKernel {ι : Type*} [Countable ι] (ν A : ι → ℂ)
    (hν : ∀ i, |(ν i).re| < 1 / 2) (hAxis : ∀ i, (ν i).re = 0 ∨ (ν i).im = 0)
    (hA : Summable (fun i => ‖A i‖ / ‖Complex.cos ((Real.pi : ℂ) * ν i)‖)) :
    let F (u : ℝ) := ∑' i, A i * kuzCommonMaassKernel (ν i) u
    IntegrableOn F (Ioi (0 : ℝ)) ∧
      (∫ u in Ioi (0 : ℝ), F u) =
        ∑' i, A i * ((Real.pi : ℂ) / (8 * Complex.cos ((Real.pi : ℂ) * ν i))) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let F (i : ι) (u : ℝ) := A i * kuzCommonMaassKernel (ν i) u
  have hInt (i : ι) : Integrable (F i) μ :=
    (integrableOn_kuzCommonMaassKernel (hν i) (hAxis i)).const_mul _
  have hNorm (i : ι) : (∫ u, ‖F i u‖ ∂μ) =
      (Real.pi / 8) * (‖A i‖ / ‖Complex.cos ((Real.pi : ℂ) * ν i)‖) := by
    simp only [F, norm_mul, integral_const_mul]
    change ‖A i‖ * (∫ u in Ioi (0 : ℝ), ‖kuzCommonMaassKernel (ν i) u‖) = _
    rw [integral_norm_kuzCommonMaassKernel (hν i) (hAxis i)]
    ring
  have hS : Summable (fun i => ∫ u, ‖F i u‖ ∂μ) := by
    simp_rw [hNorm]
    exact hA.mul_left _
  change Integrable (fun u => ∑' i, F i u) μ ∧ (∫ u, ∑' i, F i u ∂μ) = _
  constructor
  · apply integrable_tsum_of_finite_sum_eNorm (fun i => (hInt i).aestronglyMeasurable)
    have hE (i : ι) : ENNReal.ofReal (∫ u, ‖F i u‖ ∂μ) = ∫⁻ u, ‖F i u‖ₑ ∂μ :=
      ofReal_integral_norm_eq_lintegral_eNorm (hInt i)
    simp_rw [← hE]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hS]
    exact ENNReal.ofReal_lt_top
  · rw [← integral_tsum_of_summable_integral_norm hInt hS]
    apply tsum_congr
    intro i
    unfold F
    rw [integral_const_mul, integral_kuzCommonMaassKernel (hν i) (hAxis i)]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module CompactLaplaceTest

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Complex Filter MeasureTheory Set
open scoped Topology

noncomputable section

def compactLaplaceTest (a b : ℝ) (f : ℝ → ℂ) (w : ℂ) : ℂ :=
  ∫ x in a..b, f x * Complex.exp (-(x : ℂ) * w)

theorem compactLaplaceTest_add {a b : ℝ} {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (w : ℂ) :
    compactLaplaceTest a b (f + g) w = compactLaplaceTest a b f w + compactLaplaceTest a b g w := by
  let E (x : ℝ) := Complex.exp (-(x : ℂ) * w)
  have he : Continuous E := by dsimp only [E]; fun_prop
  simp only [compactLaplaceTest, Pi.add_apply, add_mul]
  exact intervalIntegral.integral_add ((hf.mul he).intervalIntegrable a b) ((hg.mul he).intervalIntegrable a b)

theorem compactLaplaceTest_sub {a b : ℝ} {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (w : ℂ) :
    compactLaplaceTest a b (f - g) w = compactLaplaceTest a b f w - compactLaplaceTest a b g w := by
  let E (x : ℝ) := Complex.exp (-(x : ℂ) * w)
  have he : Continuous E := by dsimp only [E]; fun_prop
  simp only [compactLaplaceTest, Pi.sub_apply, sub_mul]
  exact intervalIntegral.integral_sub ((hf.mul he).intervalIntegrable a b) ((hg.mul he).intervalIntegrable a b)

private theorem hasDerivAt_compactLaplaceKernel (c : ℂ) (x : ℝ) (w : ℂ) :
    HasDerivAt (fun z : ℂ => c * Complex.exp (-(x : ℂ) * z))
      (c * (Complex.exp (-(x : ℂ) * w) * -(x : ℂ))) w := by
  let a : ℂ := -(x : ℂ)
  let A := ContinuousLinearMap.toSpanSingleton ℂ a
  have hA : HasDerivAt (fun z : ℂ => z * a) a w := by
    have h := A.hasDerivAt (x := w)
    change HasDerivAt (fun z : ℂ => z * a) (1 * a) w at h
    rwa [one_mul] at h
  have h := hA.cexp.mul_const c
  have hEq : (fun z : ℂ => Complex.exp (z * a) * c) =
      (fun z : ℂ => c * Complex.exp (a * z)) := by
    funext z
    rw [mul_comm z a, mul_comm c]
  change HasDerivAt (fun z : ℂ => Complex.exp (z * a) * c)
    ((Complex.exp (w * a) * a) * c) w at h
  rw [hEq, mul_comm w a, mul_comm _ c] at h
  exact h

private theorem hasDerivAt_intervalIntegral_joint (a b : ℝ) {F G : ℂ → ℝ → ℂ}
    (hFc : Continuous (Function.uncurry F)) (hC : Continuous (Function.uncurry G))
    (hD : ∀ (w : ℂ) (x : ℝ), HasDerivAt (fun w' => F w' x) (G w x) w) :
    ∀ z : ℂ, HasDerivAt (fun w : ℂ => ∫ x in a..b, F w x) (∫ x in a..b, G z x) z := by
  intro z
  let S := Metric.closedBall z 1
  let K := S ×ˢ uIcc a b
  have hS : S ∈ 𝓝 z := Metric.closedBall_mem_nhds z (by norm_num)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_uIcc
  obtain ⟨M, hM⟩ := (hK.image hC.norm).bddAbove
  have hF (w : ℂ) : Continuous (F w) := hFc.comp (continuous_const.prodMk continuous_id)
  have hG (w : ℂ) : Continuous (G w) := hC.comp (continuous_const.prodMk continuous_id)
  have hBound : ∀ᵐ x : ℝ ∂volume, x ∈ uIoc a b → ∀ w ∈ S, ‖G w x‖ ≤ M :=
    Eventually.of_forall fun x hx w hw => hM ⟨(w, x), ⟨hw, uIoc_subset_uIcc hx⟩, rfl⟩
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := F) (F' := G)
      (bound := fun _ => M) hS (Eventually.of_forall fun w => (hF w).aestronglyMeasurable)
      ((hF z).intervalIntegrable a b) (hG z).aestronglyMeasurable hBound intervalIntegrable_const
      (Eventually.of_forall fun x _ w _ => hD w x)).2

theorem hasDerivAt_compactLaplaceTest (a b : ℝ) {f : ℝ → ℂ} (hf : Continuous f) (z : ℂ) :
    HasDerivAt (compactLaplaceTest a b f) (-compactLaplaceTest a b (fun x => (x : ℂ) * f x) z) z := by
  let F (w : ℂ) (x : ℝ) := f x * Complex.exp (-(x : ℂ) * w)
  let G (w : ℂ) (x : ℝ) := f x * (Complex.exp (-(x : ℂ) * w) * -(x : ℂ))
  have hX : Continuous (fun p : ℂ × ℝ => -(p.2 : ℂ)) :=
    (Complex.continuous_ofReal.comp continuous_snd).neg
  have hE : Continuous (fun p : ℂ × ℝ => Complex.exp (-(p.2 : ℂ) * p.1)) :=
    Complex.continuous_exp.comp (hX.mul continuous_fst)
  have hF : Continuous (Function.uncurry F) := (hf.comp continuous_snd).mul hE
  have hG : Continuous (Function.uncurry G) := (hf.comp continuous_snd).mul (hE.mul hX)
  have h := hasDerivAt_intervalIntegral_joint a b hF hG
    (fun w x => hasDerivAt_compactLaplaceKernel (f x) x w) z
  change HasDerivAt (fun w => ∫ x in a..b, F w x) _ z
  convert h using 1
  change -(∫ x in a..b, ((x : ℂ) * f x) * Complex.exp (-(x : ℂ) * z)) = ∫ x in a..b, G z x
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [G]
  ring

theorem differentiable_compactLaplaceTest (a b : ℝ) {f : ℝ → ℂ} (hf : Continuous f) :
    Differentiable ℂ (compactLaplaceTest a b f) := fun z =>
  (hasDerivAt_compactLaplaceTest a b hf z).differentiableAt

theorem compactLaplaceTest_derivative {a b : ℝ} {f g : ℝ → ℂ}
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g) (ha : f a = 0) (hb : f b = 0) (w : ℂ) :
    compactLaplaceTest a b g w = w * compactLaplaceTest a b f w := by
  let V (x : ℝ) := Complex.exp (-(x : ℂ) * w)
  have hV (x : ℝ) : HasDerivAt V (-w * V x) x := by
    have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have h := (hc.const_mul (-w))
    convert h.cexp using 1
    · funext t
      dsimp only [V]
      congr 1
      ring
    · dsimp only [V]
      ring_nf
  have hC : Continuous V := by dsimp only [V]; fun_prop
  have hfC : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  have hgV : IntervalIntegrable (fun x => g x * V x) volume a b := (hg.mul hC).intervalIntegrable _ _
  have hfV : IntervalIntegrable (fun x => f x * (-w * V x)) volume a b :=
    (hfC.mul (continuous_const.mul hC)).intervalIntegrable _ _
  have h := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt hfC.continuousOn hC.continuousOn
    (fun x _ => hf x) (fun x _ => hV x) (hg.intervalIntegrable a b)
    ((continuous_const.mul hC).intervalIntegrable a b)
  rw [ha, hb, zero_mul, zero_mul, sub_self, intervalIntegral.integral_add hgV hfV] at h
  have he (x : ℝ) : f x * (-w * V x) = -(w * (f x * V x)) := by ring
  simp_rw [he, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at h
  exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg, compactLaplaceTest, V] using h)

theorem norm_compactLaplaceTest_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {f : ℝ → ℂ} (hf : Continuous f) {w : ℂ} (hw : 0 ≤ w.re) :
    ‖compactLaplaceTest a b f w‖ ≤ ∫ x in a..b, ‖f x‖ := by
  unfold compactLaplaceTest
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
  apply intervalIntegral.integral_mono_on hab
    ((hf.mul (by fun_prop : Continuous fun x : ℝ => Complex.exp (-(x : ℂ) * w))).norm.intervalIntegrable _ _)
    (hf.norm.intervalIntegrable _ _)
  intro x hx
  change ‖f x * Complex.exp (-(x : ℂ) * w)‖ ≤ ‖f x‖
  rw [norm_mul, Complex.norm_exp]
  have hx' : 0 ≤ x := ha.trans hx.1
  have hre : (-(x : ℂ) * w).re = -x * w.re := by simp [Complex.mul_re]
  rw [hre]
  have hex : Real.exp (-x * w.re) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hx', hw])
  exact mul_le_of_le_one_right (norm_nonneg _) hex

theorem norm_compactLaplaceTest_le_inv_sq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {f f' f'' : ℝ → ℂ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hf'' : Continuous f'')
    (ha₀ : f a = 0) (hb₀ : f b = 0) (ha₁ : f' a = 0) (hb₁ : f' b = 0)
    {w : ℂ} (hw : 0 ≤ w.re) (hW : w ≠ 0) :
    ‖compactLaplaceTest a b f w‖ ≤ (∫ x in a..b, ‖f'' x‖) / ‖w‖ ^ 2 := by
  have hf'C : Continuous f' := continuous_iff_continuousAt.mpr (fun x => (hf' x).continuousAt)
  have hTwice : compactLaplaceTest a b f'' w = w ^ 2 * compactLaplaceTest a b f w := by
    rw [compactLaplaceTest_derivative hf' hf'' ha₁ hb₁, compactLaplaceTest_derivative hf hf'C ha₀ hb₀, pow_two]
    exact (mul_assoc w w _).symm
  have h := norm_compactLaplaceTest_le ha hab hf'' hw
  rw [hTwice, norm_mul, norm_pow, mul_comm] at h
  exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hW) 2)).mpr h

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10NegativeContour

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Complex Filter MeasureTheory Set
open scoped Topology

noncomputable section
open BilateralLocal.Petersson.Window

private theorem cosh_strip_coordinates (u v : ℝ) :
    (Complex.cosh ((u : ℂ) + (v : ℂ) * I)).re = Real.cosh u * Real.cos v ∧
    (Complex.cosh ((u : ℂ) + (v : ℂ) * I)).im = Real.sinh u * Real.sin v := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add]
  exact ⟨trivial, trivial⟩

private theorem abs_sinh_le_norm_cosh_horizontal (u v : ℝ) :
    |Real.sinh u| ≤ ‖Complex.cosh ((u : ℂ) + (v : ℂ) * I)‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  have h := cosh_strip_coordinates u v
  rw [sq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, h.1, h.2]
  rw [← pow_two (Real.cosh u * Real.cos v), ← pow_two (Real.sinh u * Real.sin v), mul_pow, mul_pow]
  have hEq : Real.cosh u ^ 2 * Real.cos v ^ 2 + Real.sinh u ^ 2 * Real.sin v ^ 2 =
      Real.sinh u ^ 2 + Real.cos v ^ 2 := by
    linear_combination (Real.cos v ^ 2) * Real.cosh_sq_sub_sinh_sq u +
      (Real.sinh u ^ 2) * Real.sin_sq_add_cos_sq v
  rw [hEq]
  linarith [sq_nonneg (Real.cos v)]

private theorem exp_abs_div_four_le_abs_sinh {u : ℝ} (hu : 1 ≤ |u|) :
    Real.exp |u| / 4 ≤ |Real.sinh u| := by
  rw [Real.abs_sinh, Real.sinh_eq, Real.exp_neg]
  have h : 2 ≤ Real.exp |u| := by linarith [Real.add_one_le_exp |u|]
  have hi : (Real.exp |u|)⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h
  linarith

theorem integrable_exp_neg_absolute : Integrable (fun u : ℝ => Real.exp (-|u|)) := by
  rw [← integrableOn_univ, ← show Ioi (0 : ℝ) ∪ Iic 0 = univ by rw [← compl_Ioi, union_compl_self],
    integrableOn_union]
  constructor
  · refine (integrableOn_exp_neg_Ioi 0).congr_fun ?_ measurableSet_Ioi
    intro u hu
    change Real.exp (-u) = Real.exp (-|u|)
    rw [abs_of_pos (show 0 < u from hu)]
  · refine (integrableOn_exp_Iic 0).congr_fun ?_ measurableSet_Iic
    intro u hu
    change Real.exp u = Real.exp (-|u|)
    rw [abs_of_nonpos (show u ≤ 0 from hu), neg_neg]

def kuzCompactNegativeContour (a b : ℝ) (f : ℝ → ℂ) (ν w : ℂ) : ℂ :=
  Complex.exp (ν * w) * compactLaplaceTest a b f (Complex.cosh w)

theorem kuzCompactNegativeContour_at_boundary (a b : ℝ) (f : ℝ → ℂ) (ν : ℂ) (u : ℝ) :
    kuzCompactNegativeContour a b f ν ((u : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) =
      Complex.exp (ν * ((Real.pi / 2 : ℝ) : ℂ) * I) *
        (Complex.exp (ν * (u : ℂ)) * compactLaplaceTest a b f ((Real.sinh u : ℂ) * I)) := by
  have hCos : Complex.cosh ((u : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) = (Real.sinh u : ℂ) * I := by
    have h := cosh_strip_coordinates u (Real.pi / 2)
    apply Complex.ext
    · rw [h.1, Real.cos_pi_div_two]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, sub_zero]
    · rw [h.2, Real.sin_pi_div_two]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero]
  unfold kuzCompactNegativeContour
  rw [hCos, mul_add, ← mul_assoc ν, Complex.exp_add]
  ring

theorem kuzCompactNegativeContour_strip {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {f f' f'' : ℝ → ℂ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hf'' : Continuous f'')
    (ha₀ : f a = 0) (hb₀ : f b = 0) (ha₁ : f' a = 0) (hb₁ : f' b = 0)
    {ν : ℂ} (hν : |ν.re| ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : ℝ, v ∈ Icc (0 : ℝ) (Real.pi / 2) →
      ‖kuzCompactNegativeContour a b f ν ((u : ℂ) + (v : ℂ) * I)‖ ≤ C * Real.exp (-|u|) := by
  let A := ∫ x in a..b, ‖f x‖
  let B := ∫ x in a..b, ‖f'' x‖
  let D := Real.exp (|ν.im| * (Real.pi / 2))
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab (fun x _ => norm_nonneg (f x))
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg hab (fun x _ => norm_nonneg (f'' x))
  have hD : 0 ≤ D := Real.exp_nonneg _
  have hfC : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  have hf'C : Continuous f' := continuous_iff_continuousAt.mpr (fun x => (hf' x).continuousAt)
  refine ⟨D * (A * Real.exp 2 + 16 * B), by positivity, ?_⟩
  intro u v hv
  let z := (u : ℂ) + (v : ℂ) * I
  let w := Complex.cosh z
  have hw : 0 ≤ w.re := by
    have hv' : v ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hv.1, Real.pi_pos], hv.2⟩
    change 0 ≤ (Complex.cosh ((u : ℂ) + (v : ℂ) * I)).re
    rw [(cosh_strip_coordinates u v).1]
    exact mul_nonneg (Real.cosh_pos u).le (Real.cos_nonneg_of_mem_Icc hv')
  have hPhase : ‖Complex.exp (ν * z)‖ ≤ D * Real.exp |u| := by
    unfold D
    rw [Complex.norm_exp, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change (ν * ((u : ℂ) + (v : ℂ) * I)).re ≤ _
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    have hu' : ν.re * u ≤ |u| := (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hν)
    have hv' : -(ν.im * v) ≤ |ν.im| * (Real.pi / 2) := (neg_le_abs _).trans (by
      rw [abs_mul, abs_of_nonneg hv.1]; exact mul_le_mul_of_nonneg_left hv.2 (abs_nonneg _))
    linarith only [hu', hv']
  have hBase : ‖compactLaplaceTest a b f w‖ ≤ A := norm_compactLaplaceTest_le ha hab hfC hw
  change ‖Complex.exp (ν * z) * compactLaplaceTest a b f w‖ ≤ _
  rw [norm_mul]
  by_cases hU : |u| ≤ 1
  · have hExp : Real.exp |u| = Real.exp (-|u|) * Real.exp (2 * |u|) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hE : Real.exp (2 * |u|) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
    calc
      _ ≤ (D * Real.exp |u|) * A := mul_le_mul hPhase hBase (norm_nonneg _) (by positivity)
      _ = (D * (A * Real.exp (2 * |u|))) * Real.exp (-|u|) := by rw [hExp]; ring
      _ ≤ _ := by gcongr; linarith [mul_le_mul_of_nonneg_left hE hA]
  · have hLow := (exp_abs_div_four_le_abs_sinh (le_of_lt (lt_of_not_ge hU))).trans
      (abs_sinh_le_norm_cosh_horizontal u v)
    have hTwice : compactLaplaceTest a b f'' w = w ^ 2 * compactLaplaceTest a b f w := by
      rw [compactLaplaceTest_derivative hf' hf'' ha₁ hb₁, compactLaplaceTest_derivative hf hf'C ha₀ hb₀,
        pow_two, mul_assoc]
    have hB' := norm_compactLaplaceTest_le ha hab hf'' hw
    rw [hTwice, norm_mul, norm_pow] at hB'
    have hSq := pow_le_pow_left₀ (by positivity : 0 ≤ Real.exp |u| / 4) hLow 2
    have hSmall : ‖compactLaplaceTest a b f w‖ ≤ 16 * B * Real.exp (-|u|) ^ 2 := by
      have h := (mul_le_mul_of_nonneg_right hSq (norm_nonneg (compactLaplaceTest a b f w))).trans hB'
      rw [Real.exp_neg, inv_pow, ← div_eq_mul_inv]
      apply (le_div_iff₀ (pow_pos (Real.exp_pos |u|) 2)).mpr
      rw [div_pow] at h
      nlinarith only [h]
    calc
      _ ≤ (D * Real.exp |u|) * (16 * B * Real.exp (-|u|) ^ 2) :=
        mul_le_mul hPhase hSmall (norm_nonneg _) (by positivity)
      _ = (D * (16 * B)) * Real.exp (-|u|) := by
        rw [Real.exp_neg]
        field_simp [Real.exp_ne_zero]
      _ ≤ _ := by gcongr; linarith [mul_nonneg hA (Real.exp_nonneg 2)]

theorem kuzCompactNegativeContour_boundary {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {f f' f'' : ℝ → ℂ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hf'' : Continuous f'')
    (ha₀ : f a = 0) (hb₀ : f b = 0) (ha₁ : f' a = 0) (hb₁ : f' b = 0)
    {ν : ℂ} (hν : |ν.re| ≤ 1) :
    Integrable (fun u : ℝ => Complex.exp (ν * (u : ℂ)) *
      compactLaplaceTest a b f ((Real.sinh u : ℂ) * I)) ∧
    (∫ u : ℝ, kuzCompactNegativeContour a b f ν (u : ℂ)) =
      Complex.exp (ν * ((Real.pi / 2 : ℝ) : ℂ) * I) *
      ∫ u : ℝ, Complex.exp (ν * (u : ℂ)) *
        compactLaplaceTest a b f ((Real.sinh u : ℂ) * I) := by
  let F := kuzCompactNegativeContour a b f ν
  have hC : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  have hL := differentiable_compactLaplaceTest a b hC
  have hF : Differentiable ℂ F := (((differentiable_const ν).mul differentiable_id).cexp).mul
    (hL.comp Complex.differentiable_cosh)
  obtain ⟨C, _, hBound⟩ := kuzCompactNegativeContour_strip ha hab hf hf' hf'' ha₀ hb₀ ha₁ hb₁ hν
  have hInt (v : ℝ) (hv : v ∈ Icc (0 : ℝ) (Real.pi / 2)) :
      Integrable (fun u : ℝ => F ((u : ℂ) + (v : ℂ) * I)) := by
    apply (integrable_exp_neg_absolute.const_mul C).mono'
    · exact (hF.continuous.comp (by fun_prop)).aestronglyMeasurable
    · exact Eventually.of_forall (fun u => hBound u v hv)
  have hZero : Integrable (fun u : ℝ => F (u : ℂ)) := by
    simpa using hInt 0 ⟨le_rfl, by positivity⟩
  have hLim {l : Filter ℝ} (hl : Tendsto (fun u : ℝ => |u|) l atTop) :
      Tendsto (fun u => C * Real.exp (-|u|)) l (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hl)).const_mul C
  have hShift := integral_horizontal_strip_eq F (by positivity : 0 ≤ Real.pi / 2)
    hF.differentiableOn hZero (hInt (Real.pi / 2) ⟨by positivity, le_rfl⟩) _
    hBound (hLim tendsto_abs_atTop_atTop) (hLim tendsto_abs_atBot_atTop)
  let W (u : ℝ) := Complex.exp (ν * (u : ℂ)) *
    compactLaplaceTest a b f ((Real.sinh u : ℂ) * I)
  let C₀ := Complex.exp (ν * ((Real.pi / 2 : ℝ) : ℂ) * I)
  have hLine (u : ℝ) : F ((u : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) = C₀ * W u :=
    kuzCompactNegativeContour_at_boundary a b f ν u
  refine ⟨?_, ?_⟩
  · have hLineI := hInt (Real.pi / 2) ⟨by positivity, le_rfl⟩
    simp_rw [hLine] at hLineI
    have hNe : C₀ ≠ 0 := Complex.exp_ne_zero _
    exact (hLineI.const_mul C₀⁻¹).congr (Eventually.of_forall fun u => by
      change C₀⁻¹ * (C₀ * W u) = W u
      rw [← mul_assoc, inv_mul_cancel₀ hNe, one_mul])
  · change (∫ u : ℝ, F (u : ℂ)) = C₀ * ∫ u : ℝ, W u
    simp_rw [hLine, integral_const_mul] at hShift
    exact hShift

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10NegativeTest

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Complex Filter MeasureTheory Set
open scoped Topology

noncomputable section
open BilateralLocal.Petersson.Window BilateralLocal.Petersson
theorem strip_exp_le_cosh_majorant {a X u : ℝ} (ha : |a| ≤ 1) (hX : 0 < X) :
    Real.exp (a * u - X * Real.cosh u) ≤ (4 / X) * Real.exp (-(X / 2) * Real.cosh u) := by
  let v := X * Real.cosh u / 2
  have hA : a * u ≤ |u| := by
    have hM := mul_le_mul_of_nonneg_right ha (abs_nonneg u)
    rw [one_mul] at hM
    exact (le_abs_self (a * u)).trans ((abs_mul a u).symm ▸ hM)
  have hC : Real.exp |u| ≤ 2 * Real.cosh u := by
    rw [← Real.cosh_abs u, Real.cosh_eq]
    linarith [Real.exp_nonneg (-|u|)]
  have hv : v * Real.exp (-v) ≤ 1 := by
    have hV : v ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
    have hh := mul_le_mul_of_nonneg_right hV (Real.exp_nonneg (-v))
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hh
  have he : (2 * Real.cosh u) * Real.exp (-v) = (4 / X) * (v * Real.exp (-v)) := by
    dsimp only [v]
    field_simp [hX.ne']
    ring
  calc
    _ = (Real.exp (a * u) * Real.exp (-v)) * Real.exp (-v) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp only [v]
      ring
    _ ≤ ((2 * Real.cosh u) * Real.exp (-v)) * Real.exp (-v) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hA).trans hC) (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [he, show -(X / 2) * Real.cosh u = -v by dsimp only [v]; ring]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (mul_one _))
        (Real.exp_nonneg _)

theorem integral_kuzCompactNegativeContour_real {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {f : ℝ → ℂ} (hf : Continuous f) {ν : ℂ} (hν : |ν.re| ≤ 1) :
    (∫ u : ℝ, kuzCompactNegativeContour a b f ν (u : ℂ)) =
      (2 : ℂ) * ∫ x in a..b, f x * eisensteinBesselK ν x := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  let P (p : ℝ × ℝ) := f p.1 * Complex.exp (ν * (p.2 : ℂ) - (p.1 * Real.cosh p.2 : ℝ))
  let G (u : ℝ) := (4 / a) * Real.exp (-(a / 2) * Real.cosh u)
  have hG : Integrable G := by
    simpa only [G, pow_zero, one_mul] using
      (integrable_cosh_pow_exp_neg_mul_cosh 0 (half_pos ha)).const_mul (4 / a)
  have hF : Integrable (fun x => ‖f x‖) μ := (hf.norm.intervalIntegrable a b).1
  have hP : Continuous P := (hf.comp continuous_fst).mul (by fun_prop)
  have hPi : Integrable P (μ.prod volume) := by
    refine (hF.mul_prod hG).mono' hP.aestronglyMeasurable ?_
    have hAE : ∀ᵐ p : ℝ × ℝ ∂(μ.prod volume), p.1 ∈ Ioc a b := by
      apply (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioc)).mpr
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact Eventually.of_forall (fun _ => hx)
    filter_upwards [hAE] with p hp
    have hx : a ≤ p.1 := hp.1.le
    change ‖P p‖ ≤ ‖f p.1‖ * G p.2
    simp only [P, norm_mul, Complex.norm_exp, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (Real.exp_le_exp.mpr ?_).trans (strip_exp_le_cosh_majorant hν ha)
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right hx (Real.cosh_pos _).le) _
  have hRow (u : ℝ) :
      kuzCompactNegativeContour a b f ν (u : ℂ) = ∫ x, P (x, u) ∂μ := by
    rw [kuzCompactNegativeContour, compactLaplaceTest, intervalIntegral.integral_of_le hab, ← integral_const_mul]
    apply integral_congr_ae (Eventually.of_forall fun x => ?_)
    change Complex.exp (ν * (u : ℂ)) * (f x * Complex.exp (-(x : ℂ) * Complex.cosh (u : ℂ))) =
      f x * Complex.exp (ν * (u : ℂ) - (x * Real.cosh u : ℝ))
    rw [← Complex.ofReal_cosh, ← mul_assoc, mul_comm _ (f x), mul_assoc, ← Complex.exp_add,
      Complex.ofReal_mul]
    congr 2
    ring
  simp_rw [hRow]
  rw [← integral_prod_symm _ hPi, integral_prod _ hPi, intervalIntegral.integral_of_le hab, ← integral_const_mul]
  apply integral_congr_ae (Eventually.of_forall fun x => ?_)
  change (∫ u : ℝ, P (x, u)) = 2 * (f x * eisensteinBesselK ν x)
  simp only [P, eisensteinBesselK]
  rw [integral_const_mul]
  ring

theorem compactLaplaceTest_cosine (a b : ℝ) {f : ℝ → ℂ} (hf : Continuous f) (y : ℝ) :
    (∫ x in a..b, f x * (Real.cos (x * y) : ℂ)) =
      (1 / 2 : ℂ) * (compactLaplaceTest a b f ((y : ℂ) * I) +
        compactLaplaceTest a b f (-((y : ℂ) * I))) := by
  have hR (x : ℝ) :
      f x * (Real.cos (x * y) : ℂ) =
      (1 / 2 : ℂ) * (f x * Complex.exp (-(x : ℂ) * ((y : ℂ) * I)) +
        f x * Complex.exp (-(x : ℂ) * (-((y : ℂ) * I)))) := by
    rw [Complex.ofReal_cos, Complex.cos]
    push_cast
    ring_nf
  unfold compactLaplaceTest
  have hI (w : ℂ) : IntervalIntegrable (fun x : ℝ => f x * Complex.exp (-(x : ℂ) * w)) volume a b :=
    (hf.mul (by fun_prop)).intervalIntegrable a b
  simp_rw [hR, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_add (hI _) (hI _)]

set_option maxHeartbeats 650000 in
 
 
theorem integral_kuz_sinh_cosine_eq_besselK {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {f f' f'' : ℝ → ℂ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hf'' : Continuous f'')
    (ha₀ : f a = 0) (hb₀ : f b = 0) (ha₁ : f' a = 0) (hb₁ : f' b = 0)
    {ν : ℂ} (hν : |ν.re| ≤ 1) :
    (∫ u : ℝ, Complex.exp (ν * (u : ℂ)) * ∫ x in a..b, f x * (Real.cos (x * Real.sinh u) : ℂ)) =
      (2 : ℂ) * Complex.cos (ν * ((Real.pi / 2 : ℝ) : ℂ)) *
        ∫ x in a..b, f x * eisensteinBesselK ν x := by
  let Z := ν * ((Real.pi / 2 : ℝ) : ℂ)
  let L (s : ℂ) (u : ℝ) := Complex.exp (s * (u : ℂ)) *
    compactLaplaceTest a b f ((Real.sinh u : ℂ) * I)
  let U (u : ℝ) := Complex.exp (ν * (u : ℂ)) *
    compactLaplaceTest a b f (-((Real.sinh u : ℂ) * I))
  let J := ∫ x in a..b, f x * eisensteinBesselK ν x
  have hC : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hBound (s : ℂ) (hs : |s.re| ≤ 1) := kuzCompactNegativeContour_boundary ha.le hab
    hf hf' hf'' ha₀ hb₀ ha₁ hb₁ hs
  have hP := hBound ν hν
  have hν' : |(-ν).re| ≤ 1 := by simpa only [Complex.neg_re, abs_neg] using hν
  have hN := hBound (-ν) hν'
  have hU (u : ℝ) : L (-ν) (-u) = U u := by
    simp only [L, U, Complex.ofReal_neg, Real.sinh_neg, neg_mul, mul_neg, neg_neg]
  have hUi : Integrable U := hN.1.comp_neg.congr (Eventually.of_forall hU)
  have hMinus : (∫ u, U u) = ∫ u, L (-ν) u := by
    simp_rw [← hU]
    exact integral_neg_eq_self (L (-ν)) volume
  have heP : (∫ u, L ν u) = Complex.exp (-(Z * I)) * (2 * J) := by
    have hEq := (integral_kuzCompactNegativeContour_real ha hab hC hν).symm.trans hP.2
    change 2 * J = Complex.exp (Z * I) * ∫ u, L ν u at hEq
    rw [hEq, ← mul_assoc, Complex.exp_neg, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]
  have heN : (∫ u, U u) = Complex.exp (Z * I) * (2 * J) := by
    have hEq := (integral_kuzCompactNegativeContour_real ha hab hC hν').symm.trans hN.2
    change (2 : ℂ) * (∫ x in a..b, f x * eisensteinBesselK (-ν) x) =
      Complex.exp ((-ν) * ((Real.pi / 2 : ℝ) : ℂ) * I) * ∫ u, L (-ν) u at hEq
    have hPhase : (-ν) * ((Real.pi / 2 : ℝ) : ℂ) * I = -(Z * I) := by
      dsimp only [Z]
      rw [neg_mul, neg_mul]
    simp only [eisensteinBesselK_neg_order, hPhase] at hEq
    have hEq' : 2 * J = Complex.exp (-(Z * I)) * ∫ u, L (-ν) u := hEq
    rw [hMinus, hEq', ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have hPt (u : ℝ) :
      Complex.exp (ν * (u : ℂ)) * (∫ x in a..b, f x * (Real.cos (x * Real.sinh u) : ℂ)) =
        (1 / 2 : ℂ) * (L ν u + U u) := by
    rw [compactLaplaceTest_cosine a b hC]
    dsimp only [L, U]
    ring
  simp_rw [hPt]
  change (∫ u : ℝ, (1 / 2 : ℂ) * (L ν u + U u)) = (2 : ℂ) * Complex.cos Z * J
  rw [integral_const_mul, integral_add hP.1 hUi, heP, heN, Complex.cos]
  simp only [neg_mul]
  ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10Multiplier

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set Complex BilateralLocal.Petersson.Window
open scoped ContDiff Topology
variable {a b : ℝ} {g : ℝ → ℂ}

def r10Curve (ε : ℤ) (u : ℝ) : ℝ :=
  if ε = 1 then Real.cosh u else Real.sinh u

def r10RadialMultiplier (ε : ℤ) (P : 𝓢(ℂ, ℂ)) (t : ℂ) :=
  4 * (Real.pi:ℂ) * ∫ u : ℝ, Complex.exp ((2*I*t)*(u:ℂ)) *
    kuzAbelSlice (kuzRadialFromPlane (P : ℂ → ℂ)) (r10Curve ε u)

theorem r10_compact (hab : a ≤ b) (h₀ : ∀ x ∉ Icc a b, g x = 0)
    {l u : ℝ} (hl : l ≤ a) (hu : b ≤ u) (F : ℝ → ℂ) :
    (∫ x in l..u, g x*F x) = ∫ x in Icc a b, g x*F x := by
  rw [intervalIntegral.integral_of_le (hl.trans (hab.trans hu)),← integral_Icc_eq_integral_Ioc]
  have h (x) (hx : x ∉ Icc a b) : g x * F x = 0 := by rw [h₀ x hx,zero_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => h x (fun h => hx (Icc_subset_Icc hl hu h)))

theorem r10_multiplier_cos (ε : ℤ) (hg : ContDiff ℝ ∞ g) (ha : 0 < a)
    (hab : a ≤ b) (hSupp : ∀ x ∉ Icc a b, g x = 0) (t : ℂ) :
    r10RadialMultiplier ε (kuzRadialTestInverse g hg ha hSupp) t =
      4 * ∫ u : ℝ, Complex.exp ((2*I*t)*(u:ℂ)) *
        ∫ x in Icc a b, g x * (Real.cos (x * r10Curve ε u) : ℂ) := by
  unfold r10RadialMultiplier
  have hh (u : ℝ) :=
    kuzAbelSlice_kuzRadialTestInverse_cosine hg ha hSupp ha hab Subset.rfl (r10Curve ε u)
  simp_rw [hh,intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc,
    mul_left_comm (Complex.exp _ : ℂ) (Real.pi:ℂ)⁻¹]
  rw [integral_const_mul,← mul_assoc,mul_assoc 4,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),mul_one]

theorem r10_negative (ε : ℤ) (he : ε ≠ 1) (hg : ContDiff ℝ ∞ g) (ha : 0 < a)
    (hab : a ≤ b) (hSupp : ∀ x ∉ Icc a b, g x = 0) (t : ℂ) (ht : |(2*I*t).re| ≤ 1) :
    r10RadialMultiplier ε (kuzRadialTestInverse g hg ha hSupp) t =
      ∫ x in Icc a b, g x * r7BesselK t x := by
  let l := a / 2
  let u := b + a
  have hl : 0 < l := by dsimp [l]; positivity
  have hlu : l ≤ u := by dsimp [l, u]; linarith
  have hla : l < a := by dsimp [l]; linarith
  have hbu : b < u := by dsimp [u]; linarith
  have hG' : ContDiff ℝ ∞ (deriv g) := (show ContDiff ℝ (∞ + 1) g by simpa using hg).deriv'
  have hG'' : Continuous (deriv (deriv g)) :=
    (show ContDiff ℝ (1 + 1) (deriv g) from hG'.of_le (by simp)).deriv'.continuous
  have hDer (x : ℝ) : HasDerivAt g (deriv g x) x := (hg.differentiable (by simp) x).hasDerivAt
  have hDer' (x : ℝ) : HasDerivAt (deriv g) (deriv (deriv g) x) x :=
    (hG'.differentiable (by simp) x).hasDerivAt
  have h₀l : g l = 0 := hSupp l (fun h => (not_le_of_gt hla) h.1)
  have h₀u : g u = 0 := hSupp u (fun h => (not_le_of_gt hbu) h.2)
  have hel : g =ᶠ[𝓝 l] (fun _ => 0) := by
    filter_upwards [gt_mem_nhds hla] with x hx
    exact hSupp x (fun h => (not_le_of_gt hx) h.1)
  have heu : g =ᶠ[𝓝 u] (fun _ => 0) := by
    filter_upwards [lt_mem_nhds hbu] with x hx
    exact hSupp x (fun h => (not_le_of_gt hx) h.2)

  have h := integral_kuz_sinh_cosine_eq_besselK hl hlu hDer hDer' hG'' h₀l h₀u
    (hel.deriv_eq.trans (deriv_const l 0)) (heu.deriv_eq.trans (deriv_const u 0)) ht
  simp_rw [r10_compact hab hSupp hla.le hbu.le] at h
  rw [r10_multiplier_cos ε hg ha hab hSupp]
  simp only [r10Curve,ite_eq_right he]
  rw [h,show 2*I*t*((Real.pi/2:ℝ):ℂ) = ((Real.pi:ℂ)*t)*I by push_cast;ring,Complex.cos_mul_I]
  simp_rw [r7BesselK,mul_left_comm (g _) (8*_)]
  rw [integral_const_mul]
  ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10WeightZero

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open scoped ContDiff
def R10Positive : Prop :=
  ∀ (g : ℝ → ℂ) (a b : ℝ), ContDiff ℝ ∞ g → 0 < a → a ≤ b → (∀ x ∉ Set.Icc a b, g x = 0) →
    ∀ t : ℂ, |(2*Complex.I*t).re| < 1 →
    4 * (∫ u : ℝ, Complex.exp ((2*Complex.I*t)*(u:ℂ)) *
      ∫ x in Set.Icc a b, g x * (Real.cos (x * Real.cosh u) : ℂ)) =
      ∫ x in Set.Icc a b, g x*r7BesselJ t x

open Set Complex R9MS
open scoped ContDiff Topology
namespace R8Spectrum
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.H k₀) := p₀.fH k₀
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) : Fintype p₀.E := p₀.fE
variable {Ω : Type} [MeasurableSpace Ω] {p : R8Spectrum Ω}
  {r s m n : ℕ} {ε : ℤ} {B B' : Ω → ℕ → ℂ}
  {a b : ℝ} {g : ℝ → ℂ}

def r10Product (ε : ℤ) (P : 𝓢(ℂ,ℂ)) (B B' : Ω → ℕ → ℂ)
    (m n : ℕ) (t : ℂ) (i : Ω) :=
  r10RadialMultiplier ε P t / 4 * (conj (B i m)*B' i n)

def radialSeries (p : R8Spectrum Ω) (B B' : Ω → ℕ → ℂ) (P : 𝓢(ℂ,ℂ)) (ε : ℤ) (m n : ℕ) :=
  let V := r10Product ε P B B' m n
  (∑' i : p.I, V (p.u (p.ord i)) (p.ord i)) +
  (∑ i : p.E, V ((p.a (p.exc i):ℂ)*Complex.I) (p.exc i)) +
  (∫ i, V (p.u i) i ∂p.ν)

theorem r10_product (hJ : R10Positive) (ε : ℤ) (B B' : Ω → ℕ → ℂ)
    (hg : ContDiff ℝ ∞ g) (ha : 0 < a) (hab : a ≤ b) (h₀ : ∀ x ∉ Icc a b, g x = 0)
    (hm : 0 < m) (hn : 0 < n) (t : ℂ) (ht : |(2*Complex.I*t).re| < 1) (i : Ω) {h : ℝ} (hh : 0 < h) :
    r10Product ε (kuzRadialTestInverse g hg ha h₀) B B' m n t i =
      r8RhoTerm (fun K => ∫ x in Icc a b, g x * K x) ε m n t h
        (r7WaveRho h (B i)) (r7WaveRho h (B' i)) := by
  have hx : r10RadialMultiplier ε (kuzRadialTestInverse g hg ha h₀) t =
      ∫ x in Icc a b, g x * r8WaveBessel ε t x := by
    by_cases he : ε = 1
    · rw [r10_multiplier_cos ε hg ha hab h₀]
      simp only [r10Curve,r8WaveBessel,he,ite_true]
      exact hJ g a b hg ha hab h₀ t ht
    · simp only [r8WaveBessel,ite_eq_right he]
      exact r10_negative ε he hg ha hab h₀ t ht.le
  unfold r10Product r8RhoTerm
  rw [hx,r7_wave_pair hm hn (B i) (B' i) hh]
  ring

theorem r10_series (hJ : R10Positive) (ε : ℤ) (B B' : Ω → ℕ → ℂ)
    (hg : ContDiff ℝ ∞ g) (ha : 0 < a) (hab : a ≤ b) (h₀ : ∀ x ∉ Icc a b, g x = 0)
    (hm : 0 < m) (hn : 0 < n) (hex : ∀ i, p.a (p.exc i) < 1/2) :
    p.radialSeries B B' (kuzRadialTestInverse g hg ha h₀) ε m n =
      p.waveSeries B B' (fun K => ∫ x in Icc a b, g x * K x) ε m n := by
  have ho (i : Ω) := r10_product hJ ε B B' hg ha hab h₀ hm hn (p.u i:ℂ)
    (by simp) i (Real.cosh_pos (Real.pi*p.u i))
  unfold radialSeries waveSeries
  dsimp only
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (tsum_congr fun i => ho (p.ord i)) ?_)
    (integral_congr_ae (Eventually.of_forall ho))
  apply sum_congr rfl
  intro i _
  have h0 := (p.excData i).2.2
  have h1 := hex i
  have ht : |(2*Complex.I*((p.a (p.exc i):ℂ)*Complex.I)).re| < 1 := by
    rw [show 2*Complex.I*((p.a (p.exc i):ℂ)*Complex.I) = -2*(p.a (p.exc i):ℂ) by
      linear_combination 2*(p.a (p.exc i):ℂ)*I_sq]
    simp
    rw [abs_of_nonneg h0]
    linarith
  exact r10_product hJ ε B B' hg ha hab h₀ hm hn _ ht (p.exc i)
    (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos],by nlinarith [Real.pi_pos]⟩)
end R8Spectrum

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10Trace

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set Complex R9MS
open scoped ContDiff Topology
namespace R8Spectrum
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.H k₀) := p₀.fH k₀
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) : Fintype p₀.E := p₀.fE
variable {Ω : Type} [MeasurableSpace Ω] {p : R8Spectrum Ω}
  {r s m n : ℕ} {ε : ℤ} {B B' : Ω → ℕ → ℂ}
  {a b : ℝ} {g : ℝ → ℂ}

def RadialTrace (p : R8Spectrum Ω) (B B' : Ω → ℕ → ℂ)
    (hs : 0 < s) (hrs : r.Coprime s) (ε : ℤ) : Prop :=
  ∀ P : 𝓢(ℂ, ℂ), IsKuzRadial (P : ℂ → ℂ) →
    ∀ m n : ℕ, 0 < m → 0 < n →
    p.radialSeries B B' P ε m n =
      (∑' c, r10Orbital hs hrs ε P m n c) +
        if ε = 1 then r9Delta r m n * kuzRadialFromPlane (P : ℂ → ℂ) 1 else 0

theorem RadialTrace.wave (hJ : R10Positive) (hr : 0 < r) (hs : 0 < s)
    (hrs : r.Coprime s) (hex : ∀ i, p.a (p.exc i) < 1/2)
    (h : p.RadialTrace B B' hs hrs ε) : p.R9WaveIdentity B B' hs hrs ε := by
  intro g a b hg ha hab h₀ m n hm hn
  have hp : IsKuzRadial (kuzRadialTestInverse g hg ha h₀ : ℂ → ℂ) := by
    unfold kuzRadialTestInverse
    rw [SchwartzMap.fourierInv_coe]
    exact (isKuzRadial_frequency _ _ _ _).fourierInv
  rw [← r10_series hJ ε B B' hg ha hab h₀ hm hn hex,h _ hp m n hm hn,
    (r10_orbital_sum hs hrs hr ε hm hn hg ha hab h₀).2, r10_center hg ha h₀]
  by_cases he : ε = 1
  · simp only [he,ite_true]
    ring
  · simp [he]

end R8Spectrum

def R10Inputs (H : R9PairPredicate) : Prop :=
  ∀ r s : ℕ, Odd r → ∀ hs : Odd s, ∀ hrs : r.Coprime s,
    ∀ ε : ℤ, |ε| = 1 → ∀ [NeZero (r*s)],
      ∃ D : R9System r s ε, let _ := D.mΩ; D.w.PairInput H ∧
        (ε = 1 → D.e.HolComplete ∧ R10Petersson.PoincareInput D.w.hr D.w.hw hs.pos hrs) ∧
        D.p.RadialTrace D.B D.B' hs.pos hrs ε

theorem R10Inputs.trace {H : R9PairPredicate} (hJ : R10Positive) (h : R10Inputs H) :
    R9Trace H := by
  apply R9Inputs.trace
  intro r s hr hs hrs ε he h0
  obtain ⟨D,hg,hp,hw⟩ := h r s hr hs hrs ε he
  let _ := D.mΩ
  refine ⟨D,hg,fun hε => ?_,hw.wave hJ hr.pos hs.pos hrs (fun i => (D.e.exc i).2.1.2)⟩
  exact D.e.poincare_petersson he (hp hε).1 (hp hε).2

theorem frozen_of_radial (hl : R9Transfer) (hJ : R10Positive) (ht : R10Inputs TiledPair) :
    Frozen :=
  frozen_of_weak_inversion (r9_local_of_transfer hl)
    (r9_trace_of_green (fun _ _ _ _ h => TiledPair.greenPair h) (ht.trace hJ))

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10PositiveBoundary

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Complex Filter MeasureTheory Set
open scoped Topology

noncomputable section

def kuzPositiveLaplaceLine (a b : ℝ) (f : ℝ → ℂ) (ν : ℂ) (d v u : ℝ) : ℂ :=
  Complex.exp (ν * (u : ℂ)) * compactLaplaceTest a b f (((d : ℂ) + (v : ℂ) * I) * (Real.cosh u : ℂ))

theorem norm_kuzPositiveLaplaceLine_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {f f' f'' : ℝ → ℂ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hf'' : Continuous f'')
    (ha₀ : f a = 0) (hb₀ : f b = 0) (ha₁ : f' a = 0) (hb₁ : f' b = 0)
    {ν : ℂ} (hν : |ν.re| ≤ 1) {v : ℝ} (hv : |v| = 1) {d : ℝ} (hd : 0 ≤ d) (u : ℝ) :
    ‖kuzPositiveLaplaceLine a b f ν d v u‖ ≤
      (4 * ∫ x in a..b, ‖f'' x‖) * Real.exp (-|u|) := by
  let A := ∫ x in a..b, ‖f'' x‖
  let w := ((d : ℂ) + (v : ℂ) * I) * (Real.cosh u : ℂ)
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab (fun x _ => norm_nonneg (f'' x))
  have hw : 0 ≤ w.re := by simp [w, Complex.mul_re, Complex.add_re, mul_nonneg hd (Real.cosh_pos u).le]
  have hIm : |w.im| = Real.cosh u := by
    simp [w, Complex.mul_im, Complex.add_im, abs_mul, hv, abs_of_pos (Real.cosh_pos u)]
  have hCosh : Real.exp |u| / 2 ≤ Real.cosh u := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    linarith [Real.exp_nonneg (-|u|)]
  have hLower := hCosh.trans (hIm ▸ Complex.abs_im_le_norm w)
  have hIntegrate := norm_compactLaplaceTest_le ha hab hf'' hw
  have hf'C : Continuous f' := continuous_iff_continuousAt.mpr (fun x => (hf' x).continuousAt)
  have hTwice : compactLaplaceTest a b f'' w = w ^ 2 * compactLaplaceTest a b f w := by
    rw [compactLaplaceTest_derivative hf' hf'' ha₁ hb₁, compactLaplaceTest_derivative hf hf'C ha₀ hb₀,
      pow_two]
    exact (mul_assoc w w _).symm
  rw [hTwice, norm_mul, norm_pow] at hIntegrate
  have hBound : ‖compactLaplaceTest a b f w‖ ≤ 4 * A * Real.exp (-|u|) ^ 2 := by
    have hSq := pow_le_pow_left₀ (by positivity : 0 ≤ Real.exp |u| / 2) hLower 2
    have h := (mul_le_mul_of_nonneg_right hSq (norm_nonneg (compactLaplaceTest a b f w))).trans hIntegrate
    rw [Real.exp_neg, inv_pow, ← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).mpr
    rw [div_pow] at h
    nlinarith only [h]
  have hPhase : ‖Complex.exp (ν * (u : ℂ))‖ ≤ Real.exp |u| := by
    rw [Complex.norm_exp, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    apply Real.exp_le_exp.mpr
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hν)
  change ‖Complex.exp (ν * (u : ℂ)) * compactLaplaceTest a b f w‖ ≤ (4 * A) * _
  rw [norm_mul]
  refine (mul_le_mul hPhase hBound (norm_nonneg _) (Real.exp_nonneg _)).trans_eq ?_
  rw [Real.exp_neg]
  field_simp [Real.exp_ne_zero]

set_option maxHeartbeats 600000 in
theorem tendsto_integral_kuzPositiveLaplaceLine {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {f f' f'' : ℝ → ℂ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hf'' : Continuous f'')
    (ha₀ : f a = 0) (hb₀ : f b = 0) (ha₁ : f' a = 0) (hb₁ : f' b = 0)
    {ν : ℂ} (hν : |ν.re| ≤ 1) {v : ℝ} (hv : |v| = 1) :
    Tendsto (fun d => ∫ u : ℝ, kuzPositiveLaplaceLine a b f ν d v u) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ u : ℝ, kuzPositiveLaplaceLine a b f ν 0 v u)) := by
  have hfC : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  have hL := (differentiable_compactLaplaceTest a b hfC).continuous
  apply tendsto_integral_filter_of_dominated_convergence
    (fun u => (4 * ∫ x in a..b, ‖f'' x‖) * Real.exp (-|u|))
  · filter_upwards [] with d
    have hInput : Continuous (fun u : ℝ => ((d : ℂ) + (v : ℂ) * I) * (Real.cosh u : ℂ)) :=
      (Complex.continuous_ofReal.comp Real.continuous_cosh).const_mul _
    exact ((Complex.continuous_exp.comp (Complex.continuous_ofReal.const_mul _)).mul
      (hL.comp hInput)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with d hd
    have hd' : 0 ≤ d := (show 0 < d from hd).le
    exact Eventually.of_forall (norm_kuzPositiveLaplaceLine_le ha hab hf hf' hf'' ha₀ hb₀ ha₁ hb₁ hν hv hd')
  · exact integrable_exp_neg_absolute.const_mul _
  · filter_upwards [] with u
    have hArg : Continuous (fun d : ℝ => ((d : ℂ) + (v : ℂ) * I) * (Real.cosh u : ℂ)) := by fun_prop
    exact (continuous_const.mul (hL.comp hArg)).continuousAt.continuousWithinAt

end
end Goldbach.Dyadic2k.HighModulus
end

