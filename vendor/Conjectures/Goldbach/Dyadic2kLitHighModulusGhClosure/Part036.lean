import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part035


/- Source module R15SpecCuspSpectralPairing

-/
section
open MeasureTheory Set Filter
open scoped UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

private theorem cusp_rectangle_compact {a b : ℝ} (ha : 0 < a) :
    IsCompact {z : ℍ | z.re ∈ Icc 0 1 ∧ z.im ∈ Icc a b} := by
  let S : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc a b
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hC : ContinuousOn upperFromCoordinates S := by
    apply UpperHalfPlane.ofComplex.continuousOn.comp (show ContinuousOn (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) S by
      exact Complex.equivRealProdCLM.symm.continuous.continuousOn)
    intro p hp
    exact ⟨⟨⟨p.1, p.2⟩, ha.trans_le hp.2.1⟩, mem_univ _, rfl⟩
  convert hS.image_of_continuousOn hC using 1
  ext z
  constructor
  · intro hz
    exact ⟨upperCoordinates z, hz, upperFromCoordinates_upperCoordinates z⟩
  · rintro ⟨p, hp, rfl⟩
    exact (by rw [upperFromCoordinates, UpperHalfPlane.ofComplex_apply_of_im_pos (ha.trans_le hp.2.1)]; exact hp)

theorem cuspPoincareSeed_mul_star_integrable (m : ℤ) {V : ℝ → ℂ} {f : ℍ → ℂ}
    (hV : Continuous V) (hf : Continuous f) {a b : ℝ} (ha : 0 < a)
    (hVsupport : ∀ y ∉ Icc a b, V y = 0) :
    IntegrableOn (fun z => cuspPoincareSeed m V z * star (f z)) cuspStrip volume := by
  let K := {z : ℍ | z.re ∈ Icc 0 1 ∧ z.im ∈ Icc a b}
  let F (z : ℍ) := cuspPoincareSeed m V z * star (f z)
  have hK : IsCompact K := cusp_rectangle_compact ha
  have hS : MeasurableSet cuspStrip := UpperHalfPlane.continuous_re.measurable measurableSet_Ico
  have hq : Continuous (fun x : ℝ => (x : UnitAddCircle)) := AddCircle.continuous_mk' (1 : ℝ)
  have hFourier : Continuous (fun z : ℍ => fourier m (z.re : UnitAddCircle)) :=
    (fourier m).continuous.comp (hq.comp UpperHalfPlane.continuous_re)
  have hC : Continuous F := (hV.comp UpperHalfPlane.continuous_im |>.mul hFourier).mul hf.star
  have hInt : IntegrableOn F (cuspStrip ∩ K) volume :=
    (hC.continuousOn.integrableOn_compact hK).mono_set inter_subset_right
  have hzero : IntegrableOn F (cuspStrip \ K) volume := by
    have h₀ : Integrable (fun _ : ℍ => (0 : ℂ)) (volume.restrict (cuspStrip \ K)) := integrable_zero _ _ _
    refine h₀.congr ?_
    filter_upwards [ae_restrict_mem (hS.diff hK.measurableSet)] with z hz
    have hzbar : z.re ∈ Icc 0 1 := ⟨hz.1.1, hz.1.2.le⟩
    have hy : z.im ∉ Icc a b := fun h => hz.2 ⟨hzbar, h⟩
    simp [F, cuspPoincareSeed, hVsupport _ hy]
  change IntegrableOn F cuspStrip volume
  simpa using hInt.union hzero

 
 
theorem cuspPoincareSeries_pair_fourier (N : ℕ) (m : ℤ) (V : ℝ → ℂ) (f : ℍ → ℂ)
    (hf : ∀ (g : Gamma0Perm N) z, f (g • z) = f z)
    (hint : IntegrableOn (fun z => cuspPoincareSeed m V z * star (f z)) cuspStrip volume) :
    (∫ z in gamma0FundamentalDomain N, cuspPoincareSeries N m V z * star (f z)) =
      ∫ y in Ioi (0 : ℝ), (y ^ 2)⁻¹ •
        (V y * star (orbitFourier (fun x => f (upperFromCoordinates (x, y))) m)) := by
  rw [cuspPoincareSeries_unfold N m V f hf hint, cuspStrip_setIntegral _ hint]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  congr 1
  rw [orbitFourier_eq_integral_mul_star_fourier, intervalIntegral.integral_of_le (by norm_num)]
  rw [Measure.restrict_congr_set (Ico_ae_eq_Ioc (μ := (volume : Measure ℝ)))]
  change _ = V y * (starRingEnd ℂ)
    (∫ x in Ioc (0 : ℝ) 1, f (upperFromCoordinates (x, y)) * star (fourier m (x : UnitAddCircle)))
  rw [← integral_conj, ← integral_const_mul]
  apply integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hxy : upperFromCoordinates (x, y) = ⟨⟨x, y⟩, hy⟩ :=
    UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨x, y⟩) hy
  change cuspPoincareSeed m V (upperFromCoordinates (x, y)) * star (f (upperFromCoordinates (x, y))) = _
  rw [hxy]
  change (V y * fourier m (x : UnitAddCircle)) * star (f ⟨⟨x, y⟩, hy⟩) = _
  simp only [map_mul, starRingEnd_apply, star_star, mul_assoc]
  ring

  
theorem cuspPoincareSeries_pair_maassMode (N : ℕ) (m : ℤ) (V : ℝ → ℂ) (f : ℍ → ℂ)
    (r c : ℝ) (ρ : ℂ) (hf : ∀ (g : Gamma0Perm N) z, f (g • z) = f z)
    (hint : IntegrableOn (fun z => cuspPoincareSeed m V z * star (f z)) cuspStrip volume)
    (hmode : ∀ y > 0, orbitFourier (fun x => f (upperFromCoordinates (x, y))) m =
      ρ * (maassWhittaker r c y : ℂ)) :
    (∫ z in gamma0FundamentalDomain N, cuspPoincareSeries N m V z * star (f z)) =
      star ρ * (∫ y in Ioi (0 : ℝ), (y ^ 2)⁻¹ • (V y * (maassWhittaker r c y : ℂ))) := by
  rw [cuspPoincareSeries_pair_fourier N m V f hf hint, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [hmode y hy, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.real_smul, Complex.real_smul]
  ring

  
theorem cuspPoincareSeries_integral_eq_zero (N : ℕ) {m : ℤ} (hm : m ≠ 0) (V : ℝ → ℂ)
    (hV : Continuous V) {a b : ℝ} (ha : 0 < a) (hVsupport : ∀ y ∉ Icc a b, V y = 0) :
    (∫ z in gamma0FundamentalDomain N, cuspPoincareSeries N m V z) = 0 := by
  let f : ℍ → ℂ := fun _ => 1
  have hInt := cuspPoincareSeed_mul_star_integrable m hV (f := f) continuous_const ha hVsupport
  have h := cuspPoincareSeries_pair_fourier N m V f (fun _ _ => rfl) hInt
  simpa only [f, star_one, mul_one, orbitFourier_const_of_ne_zero (1 : ℂ) hm, star_zero, mul_zero,
    smul_zero, integral_zero] using h

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R15SpecCuspPoincareL2

-/
section
open Complex Filter MeasureTheory Set
open scoped Topology UpperHalfPlane MatrixGroups

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

open R10Petersson (latticeDenominator eisensteinLatticeTerm summable_norm_eisensteinLatticeTerm eisensteinLatticeBoundConstant eisensteinLatticeBoundConstant_pos eisensteinLatticeBoundConstant_antitone latticeDenominator_abs_mul_bound eisensteinLatticeMajorant summable_eisensteinLatticeMajorant norm_eisensteinLatticeTerm_le)

theorem cusp_profile_quadratic_bound {V : ℝ → ℂ} (hV : Continuous V) {a b : ℝ} (ha : 0 < a)
    (hSupport : ∀ y ∉ Icc a b, V y = 0) : ∃ C : ℝ, ∀ y > 0, ‖V y‖ ≤ C * y ^ 2 := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image hV.norm).bddAbove
  let C := max 0 M / a ^ 2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, fun y hy => ?_⟩
  by_cases h : y ∈ Icc a b
  · have hy₀ : ‖V y‖ ≤ M := hM (mem_image_of_mem _ h)
    have hpow := pow_le_pow_left₀ ha.le h.1 2
    calc
      _ ≤ M := hy₀
      _ ≤ max 0 M := le_max_right _ _
      _ = C * a ^ 2 := by dsimp only [C]; field_simp [ha.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow hC
  · rw [hSupport y h, norm_zero]
    positivity

private theorem continuous_cuspPoincareSeed (m : ℤ) {V : ℝ → ℂ} (hV : Continuous V) :
    Continuous (cuspPoincareSeed m V) := by
  have hq : Continuous (fun x : ℝ => (x : UnitAddCircle)) := AddCircle.continuous_mk' (1 : ℝ)
  exact (hV.comp UpperHalfPlane.continuous_im).mul
    ((fourier m).continuous.comp (hq.comp UpperHalfPlane.continuous_re))

theorem cuspPoincareSeed_continuous (m : ℤ) {V : ℝ → ℂ} (hV : Continuous V) :
    Continuous (cuspPoincareSeed m V) := continuous_cuspPoincareSeed m hV

theorem continuous_cuspPoincareSeries (N : ℕ) (m : ℤ) {V : ℝ → ℂ} (hV : Continuous V)
    {a b : ℝ} (ha : 0 < a) (hSupport : ∀ y ∉ Icc a b, V y = 0) :
    Continuous (cuspPoincareSeries N m V) := by
  obtain ⟨C, hPoly⟩ := cusp_profile_quadratic_bound hV ha hSupport
  rw [continuous_iff_continuousAt]
  intro z
  classical
  let y₀ := z.im / 2
  let y₁ := 2 * z.im
  let M := ‖(z : ℂ)‖ + 1
  have hy₀ : 0 < y₀ := div_pos z.im_pos (by norm_num)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  let K := eisensteinLatticeBoundConstant y₀ M * (y₁ / a)
  have hK : 0 < K := mul_pos (eisensteinLatticeBoundConstant_pos hy₀ hM) (div_pos (by dsimp [y₁]; positivity) ha)
  let I := Finset.Icc (-⌈K⌉) ⌈K⌉
  let P : Finset (EisensteinPrimitiveRow N) := (I ×ˢ I).subtype (fun p => 0 < p.1 ∧ (N : ℤ) ∣ p.1 ∧ IsCoprime p.1 p.2)
  have hnear : ∀ᶠ w : ℍ in 𝓝 z, y₀ < w.im ∧ w.im < y₁ ∧ ‖(w : ℂ)‖ < M := by
    have hLo : ∀ᶠ w : ℍ in 𝓝 z, y₀ < w.im :=
      UpperHalfPlane.continuous_im.continuousAt (Ioi_mem_nhds (by change z.im / 2 < z.im; linarith [z.im_pos]))
    have hHi : ∀ᶠ w : ℍ in 𝓝 z, w.im < y₁ :=
      UpperHalfPlane.continuous_im.continuousAt (Iio_mem_nhds (by change z.im < 2 * z.im; linarith [z.im_pos]))
    have hNorm : ∀ᶠ w : ℍ in 𝓝 z, ‖(w : ℂ)‖ < M :=
      UpperHalfPlane.continuous_coe.norm.continuousAt (Iio_mem_nhds (by change ‖(z : ℂ)‖ < ‖(z : ℂ)‖ + 1; linarith))
    exact hLo.and (hHi.and hNorm)
  let F (p : EisensteinPrimitiveRow N) (w : ℍ) :=
    cuspPoincareSeed m V ((normalizedCuspRepresentative N (some p)).val • w)
  have hFinite : Continuous (fun w => cuspPoincareSeed m V w + ∑ p ∈ P, F p w) := by
    refine (continuous_cuspPoincareSeed m hV).add (continuous_finsetSum _ fun p _ => ?_)
    have hc : Continuous (fun w : ℍ => (normalizedCuspRepresentative N (some p)).val • w) := by
      simp only [ModularGroup.sl_moeb]
      exact continuous_const_smul _
    exact (continuous_cuspPoincareSeed m hV).comp hc
  apply hFinite.continuousAt.congr
  filter_upwards [hnear] with w ⟨hw₀, hw₁, hwM⟩
  rw [cuspPoincareSeries_eq_primitiveRows N m V w hPoly]
  congr 1
  symm
  apply tsum_eq_sum
  intro p hp
  let w' := (normalizedCuspRepresentative N (some p)).val • w
  by_cases hv : w'.im ∈ Icc a b
  · exfalso
    have hHeight : w'.im = w.im / Complex.normSq (latticeDenominator w p.val) :=
      normalizedCuspRepresentative_height N p w
    let D := Complex.normSq (latticeDenominator w p.val)
    have hD₀ : 0 ≤ D := Complex.normSq_nonneg _
    have hD : 0 < D := by
      by_contra! h
      have hzero : D = 0 := le_antisymm h hD₀
      have hh : w'.im = w.im / D := hHeight
      rw [hzero, div_zero] at hh
      exact w'.im_pos.ne' hh
    have hD₁ : D ≤ y₁ / a := by
      have hh := hv.1
      rw [hHeight] at hh
      have hh' := (le_div_iff₀ hD).mp hh
      exact (le_div_iff₀ ha).mpr (by linarith [hw₁])
    have hBound := latticeDenominator_abs_mul_bound w hwM.le p.val (by
      intro h; have h₁ := p.property.1; rw [h] at h₁; simp at h₁)
    have hProd : (1 + |(p.val.1 : ℝ)|) * (1 + |(p.val.2 : ℝ)|) ≤ K := hBound.trans
      (mul_le_mul (eisensteinLatticeBoundConstant_antitone hy₀ hw₀.le hM) hD₁ hD₀
        (eisensteinLatticeBoundConstant_pos hy₀ hM).le)
    have hOne : |(p.val.1 : ℝ)| ≤ K :=
      (le_add_of_nonneg_left zero_le_one).trans
        ((le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (abs_nonneg (p.val.2 : ℝ)))).trans hProd)
    have hTwo : |(p.val.2 : ℝ)| ≤ K :=
      (le_add_of_nonneg_left zero_le_one).trans
        ((le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (abs_nonneg (p.val.1 : ℝ)))).trans hProd)
    have hI (k : ℤ) (hk : |(k : ℝ)| ≤ K) : k ∈ I := by
      rw [Finset.mem_Icc]
      have hAbs := abs_le.mp (hk.trans (Int.le_ceil K))
      exact ⟨by exact_mod_cast hAbs.1, by exact_mod_cast hAbs.2⟩
    exact hp (Finset.mem_subtype.mpr (Finset.mem_product.mpr ⟨hI _ hOne, hI _ hTwo⟩))
  · change V w'.im * fourier m (w'.re : UnitAddCircle) = 0
    rw [hSupport _ hv, zero_mul]

theorem memLp_cuspPoincareSeries (N : ℕ) (m : ℤ) {V : ℝ → ℂ} (hV : Continuous V)
    {a b : ℝ} (ha : 0 < a) (hSupport : ∀ y ∉ Icc a b, V y = 0) :
    MemLp (cuspPoincareSeries N m V) 2 ((volume : Measure ℍ).restrict (gamma0FundamentalDomain N)) := by
  let f := cuspPoincareSeries N m V
  have hc : Continuous f := continuous_cuspPoincareSeries N m hV ha hSupport
  have hφ := cuspPoincareSeed_mul_star_integrable m hV hc ha hSupport
  have hfull := (poincare_unfold_integrable_integral (gamma0_isFundamentalDomain N) (gamma0Infinity N)
    (gamma0Infinity_isFundamentalDomain N) _ (rightCosetRep_bijective _) _ f
      (cuspPoincareSeed_invariant N m V) (cuspPoincareSeries_invariant N m V) hφ).1
  have hsquare : Integrable (fun z => ‖f z‖ ^ 2) ((volume : Measure ℍ).restrict (gamma0FundamentalDomain N)) := by
    change Integrable (fun z => f z * star (f z)) _ at hfull
    simpa only [norm_mul, norm_star, pow_two] using hfull.norm
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr hsquare

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R15SpecCuspPhaseCompletion

-/
section
open Complex Finset MeasureTheory Set

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

def cuspPhase (m : ℤ) (x : ℝ) : ℂ := Complex.exp (2 * ↑Real.pi * I * (m : ℂ) * (x : ℂ))

theorem cuspPhase_add (m : ℤ) (x y : ℝ) : cuspPhase m (x + y) = cuspPhase m x * cuspPhase m y := by
  rw [cuspPhase, cuspPhase, cuspPhase, ← Complex.exp_add, Complex.ofReal_add]
  congr 1
  ring

theorem cuspPhase_neg (m : ℤ) (x : ℝ) : cuspPhase (-m) x = (cuspPhase m x)⁻¹ := by
  rw [cuspPhase, cuspPhase, ← Complex.exp_neg, Int.cast_neg]
  congr 1
  ring

theorem cuspPhase_int (m k : ℤ) : cuspPhase m k = 1 := by
  unfold cuspPhase
  rw [show 2 * (↑Real.pi : ℂ) * I * (m : ℂ) * (↑(k : ℝ) : ℂ) = (↑(m * k) : ℂ) * 2 * ↑Real.pi * I by
    push_cast; ring]
  simpa only [← mul_assoc] using Complex.exp_int_mul_two_pi_mul_I (m * k)

theorem cuspPhase_norm (m : ℤ) (x : ℝ) : ‖cuspPhase m x‖ = 1 := by
  rw [cuspPhase, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

 
 
theorem integral_periodized_shift_mul_cuspPhase (f : ℝ → ℂ) (hf : Integrable f) (a : ℝ) (n : ℤ) :
    (∫ x in Ico (0 : ℝ) 1, (∑' k : ℤ, f (x + (a + (k : ℝ)))) * cuspPhase (-n) x) =
      cuspPhase n a * ∫ x : ℝ, f x * cuspPhase (-n) x := by
  let F (x : ℝ) := f x * cuspPhase (-n) x
  have hphase : Continuous (cuspPhase (-n)) := by unfold cuspPhase; fun_prop
  have hF : Integrable F := by
    simpa only [F, mul_comm] using hf.bdd_mul (c := 1) hphase.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => (cuspPhase_norm (-n) x).le)
  calc
    _ = ∫ x in Ico (0 : ℝ) 1, cuspPhase n a * ∑' k : ℤ, F (x + (a + (k : ℝ))) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [← tsum_mul_right, ← tsum_mul_left]
      apply tsum_congr
      intro k
      have hc : cuspPhase n a ≠ 0 := Complex.exp_ne_zero _
      dsimp only [F]
      rw [cuspPhase_add, cuspPhase_add (-n) a, cuspPhase_int, mul_one, cuspPhase_neg n a]
      rw [show cuspPhase n a * (f (x + (a + (k : ℝ))) * (cuspPhase (-n) x * (cuspPhase n a)⁻¹)) =
        (cuspPhase n a * (cuspPhase n a)⁻¹) * (f (x + (a + (k : ℝ))) * cuspPhase (-n) x) by ring]
      rw [mul_inv_cancel₀ hc, one_mul]
    _ = _ := by rw [integral_const_mul, integral_periodized_shift F hF a]

theorem cuspPhase_int_div_eq_stdAddChar (q : ℕ) [NeZero q] (m a : ℤ) :
    cuspPhase m ((a : ℝ) / (q : ℝ)) = ZMod.stdAddChar ((m : ZMod q) * (a : ZMod q)) := by
  rw [← Int.cast_mul, ZMod.stdAddChar_coe]
  unfold cuspPhase
  congr 1
  push_cast
  ring

theorem cuspPhase_rep_eq_stdAddChar {q : ℕ} [NeZero q] (m : ℤ) (u : ZMod q) :
    cuspPhase m ((u.val : ℝ) / (q : ℝ)) = ZMod.stdAddChar ((m : ZMod q) * u) := by
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using
    cuspPhase_int_div_eq_stdAddChar q m (u.val : ℤ)

def cuspPoincareGeometricFiber (q : ℕ) [NeZero q] (m : ℤ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ u : (ZMod q)ˣ, cuspPhase m ((↑(↑u⁻¹ : ZMod q).val : ℝ) / q) *
    (∑' k : ℤ, f (x + ((↑(u : ZMod q).val : ℝ) / q + (k : ℝ))))

 
 
theorem integral_cuspPoincareGeometricFiber (q : ℕ) [NeZero q] (m n : ℤ) (f : ℝ → ℂ) (hf : Integrable f) :
    (∫ x in Ico (0 : ℝ) 1, cuspPoincareGeometricFiber q m f x * cuspPhase (-n) x) =
      kloostermanSum q (n : ZMod q) (m : ZMod q) * (∫ x : ℝ, f x * cuspPhase (-n) x) := by
  unfold cuspPoincareGeometricFiber
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum]
  · rw [kloostermanSum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    simp_rw [mul_assoc]
    rw [integral_const_mul, integral_periodized_shift_mul_cuspPhase f hf]
    rw [cuspPhase_rep_eq_stdAddChar, cuspPhase_rep_eq_stdAddChar, AddChar.map_add_eq_mul]
    ring
  · intro u _
    rw [show (fun x => (cuspPhase m ((↑(↑u⁻¹ : ZMod q).val : ℝ) / q) *
        (∑' k : ℤ, f (x + ((↑(u : ZMod q).val : ℝ) / q + (k : ℝ))))) * cuspPhase (-n) x) =
          (fun x => cuspPhase m ((↑(↑u⁻¹ : ZMod q).val : ℝ) / q) *
            ((∑' k : ℤ, f (x + ((↑(u : ZMod q).val : ℝ) / q + (k : ℝ)))) * cuspPhase (-n) x)) by
      funext x; ring]
    have hphase : Continuous (cuspPhase (-n)) := by unfold cuspPhase; fun_prop
    have h := (integrable_periodized_shift f hf ((↑(u : ZMod q).val : ℝ) / q)).bdd_mul (c := 1)
      hphase.aestronglyMeasurable (Filter.Eventually.of_forall fun x => (cuspPhase_norm (-n) x).le)
    simpa only [mul_comm (cuspPhase (-n) _)] using
      h.const_mul (cuspPhase m ((↑(↑u⁻¹ : ZMod q).val : ℝ) / q))

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R15SpecCuspPoincareGeometry

-/
section
open Complex MeasureTheory Set Filter
open scoped ENNReal UpperHalfPlane MatrixGroups

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

open R10Petersson (latticeDenominator eisensteinLatticeTerm summable_norm_eisensteinLatticeTerm eisensteinLatticeBoundConstant eisensteinLatticeBoundConstant_pos eisensteinLatticeBoundConstant_antitone latticeDenominator_abs_mul_bound eisensteinLatticeMajorant summable_eisensteinLatticeMajorant norm_eisensteinLatticeTerm_le)
def horocyclePoint (x y : ℝ) (hy : 0 < y) : ℍ := ⟨⟨x, y⟩, hy⟩
theorem norm_horocyclePoint_le {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hy : 0 < y) :
    ‖(horocyclePoint x y hy : ℂ)‖ ≤ 1 + y := by
  have hz : (horocyclePoint x y hy : ℂ) = (x : ℂ) + (y : ℂ) * I := by
    apply Complex.ext <;> simp [horocyclePoint, Complex.mul_re, Complex.mul_im]
  rw [hz]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hx.1,
    Real.norm_of_nonneg hy.le]
  linarith [hx.2]

def cuspPoincareKernel (q : ℕ) (m : ℤ) (V : ℝ → ℂ) (y x : ℝ) : ℂ :=
  let D := (q : ℝ) ^ 2 * (x ^ 2 + y ^ 2)
  V (y / D) * cuspPhase m (- (x / D))

theorem fourier_eq_cuspPhase (m : ℤ) (x : ℝ) : fourier m (x : UnitAddCircle) = cuspPhase m x := by
  rw [fourier_coe_apply, cuspPhase]
  congr 1
  push_cast
  ring

private theorem normalizedRepresentative_cast_top (N : ℕ) (q : EisensteinDenominator N)
    (u : (ZMod q.val)ˣ) (k : ℤ) :
    let g := (normalizedCuspRepresentative N (some (eisensteinRowOfFiber N ⟨q, u, k⟩))).val
    (g 0 0 : ZMod q.val) = (↑u⁻¹ : ZMod q.val) := by
  let p := eisensteinRowOfFiber N ⟨q, u, k⟩
  let g := (normalizedCuspRepresentative N (some p)).val
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = (1 : ℤ) :=
    (Matrix.det_fin_two g.val).symm.trans g.property
  obtain ⟨hc, hd⟩ := normalizedCuspRepresentative_bottom N p
  change g 1 0 = (q.val : ℤ) at hc
  change g 1 1 = eisensteinUnitRepresentative q.val u k at hd
  rw [hc, hd] at hdet
  have h : (g 0 0 : ZMod q.val) * (u : ZMod q.val) = 1 := by
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one,
      ZMod.natCast_self, mul_zero, sub_zero, cast_eisensteinUnitRepresentative] using
      congrArg (Int.cast : ℤ → ZMod q.val) hdet
  change (g 0 0 : ZMod q.val) = (↑u⁻¹ : ZMod q.val)
  simpa only [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, one_mul] using
    congrArg (fun z : ZMod q.val => z * (↑u⁻¹ : ZMod q.val)) h

theorem cuspPoincareSeed_rowOfFiber (N : ℕ) (m : ℤ) (V : ℝ → ℂ) (x y : ℝ) (hy : 0 < y)
    (q : EisensteinDenominator N) (u : (ZMod q.val)ˣ) (k : ℤ) :
    cuspPoincareSeed m V
        ((normalizedCuspRepresentative N (some (eisensteinRowOfFiber N ⟨q, u, k⟩))).val • horocyclePoint x y hy) =
      cuspPhase m ((↑(↑u⁻¹ : ZMod q.val).val : ℝ) / q.val) *
        cuspPoincareKernel q.val m V y (x + ((↑(u : ZMod q.val).val : ℝ) / q.val + (k : ℝ))) := by
  let p := eisensteinRowOfFiber N ⟨q, u, k⟩
  let g := (normalizedCuspRepresentative N (some p)).val
  let z := horocyclePoint x y hy
  obtain ⟨hc, hd⟩ := normalizedCuspRepresentative_bottom N p
  change g 1 0 = (q.val : ℤ) at hc
  change g 1 1 = eisensteinUnitRepresentative q.val u k at hd
  have hq : (q.val : ℝ) ≠ 0 := by exact_mod_cast q.property.1.ne'
  have hshift : (g 1 1 : ℝ) / (g 1 0 : ℝ) = (↑(u : ZMod q.val).val : ℝ) / q.val + (k : ℝ) := by
    rw [hc, hd, eisensteinUnitRepresentative]
    push_cast
    field_simp [hq]
  obtain ⟨hRe, hIm⟩ := sl_smul_cusp_coordinates g z (by rw [hc]; exact_mod_cast q.property.1.ne')
  rw [hshift, hc, Int.cast_natCast] at hRe hIm
  let X : ℝ := x + ((↑(u : ZMod q.val).val : ℝ) / q.val + (k : ℝ))
  change (g • z).re = (g 0 0 : ℝ) / q.val - X / ((q.val : ℝ) ^ 2 * (X ^ 2 + y ^ 2)) at hRe
  change (g • z).im = y / ((q.val : ℝ) ^ 2 * (X ^ 2 + y ^ 2)) at hIm
  have hPhase : cuspPhase m ((g 0 0 : ℝ) / q.val) = cuspPhase m ((↑(↑u⁻¹ : ZMod q.val).val : ℝ) / q.val) := by
    rw [cuspPhase_int_div_eq_stdAddChar, cuspPhase_rep_eq_stdAddChar, normalizedRepresentative_cast_top N q u k]
  change cuspPoincareSeed m V (g • z) = _
  rw [cuspPoincareSeed, fourier_eq_cuspPhase, hIm, hRe, sub_eq_add_neg, cuspPhase_add, hPhase]
  unfold cuspPoincareKernel
  ring

theorem integrable_cuspPoincareKernel {q : ℕ} [NeZero q] (m : ℤ) {V : ℝ → ℂ} (hV : Continuous V)
    {a b y : ℝ} (ha : 0 < a) (hy : 0 < y) (hSupport : ∀ v ∉ Icc a b, V v = 0) :
    Integrable (cuspPoincareKernel q m V y) := by
  let D (x : ℝ) := (q : ℝ) ^ 2 * (x ^ 2 + y ^ 2)
  have hq : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hD (x : ℝ) : 0 < D x := by dsimp only [D]; positivity
  have hDc : Continuous D := by dsimp only [D]; fun_prop
  have hf : Continuous (cuspPoincareKernel q m V y) := by
    have he : Continuous (cuspPhase m) := by unfold cuspPhase; fun_prop
    exact (hV.comp (continuous_const.div hDc fun x => (hD x).ne')).mul
      (he.comp (continuous_id.div hDc fun x => (hD x).ne').neg)
  let R := max 1 (y / (a * (q : ℝ) ^ 2))
  have hZero (x : ℝ) (hx : x ∉ Icc (-R) R) : cuspPoincareKernel q m V y x = 0 := by
    have habs : R < |x| := lt_of_not_ge fun h => hx (abs_le.mp h)
    have hx1 : (1 : ℝ) ≤ |x| := (le_max_left _ _).trans habs.le
    have hx2 : |x| ≤ x ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hx1) (abs_nonneg x), sq_abs x]
    have hxy : y / (a * (q : ℝ) ^ 2) < x ^ 2 := ((le_max_right _ _).trans_lt habs).trans_le hx2
    have hmul := (div_lt_iff₀ (show 0 < a * (q : ℝ) ^ 2 by positivity)).mp hxy
    have hya : y / D x < a := by
      have hle : x ^ 2 ≤ x ^ 2 + y ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      apply (div_lt_iff₀ (hD x)).mpr
      dsimp only [D]
      have hle' := mul_le_mul_of_nonneg_left hle (show 0 ≤ a * (q : ℝ) ^ 2 by positivity)
      exact hmul.trans_le (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hle')
    change V (y / D x) * cuspPhase m (- (x / D x)) = 0
    rw [hSupport _ (fun h => (not_le_of_gt hya) h.1), zero_mul]
  have hEq : (Icc (-R) R).indicator (cuspPoincareKernel q m V y) = cuspPoincareKernel q m V y := by
    funext x
    by_cases hx : x ∈ Icc (-R) R
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hZero x hx]
  rw [← hEq]
  exact (hf.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc

private def cuspRowSeed (N : ℕ) (m : ℤ) (V : ℝ → ℂ) (z : ℍ) (p : EisensteinPrimitiveRow N) : ℂ :=
  cuspPoincareSeed m V ((normalizedCuspRepresentative N (some p)).val • z)

private theorem summable_norm_cuspRowSeed (N : ℕ) (m : ℤ) (V : ℝ → ℂ) (z : ℍ) {C : ℝ}
    (hV : ∀ y > 0, ‖V y‖ ≤ C * y ^ 2) :
    Summable (fun p : Σ q : EisensteinDenominator N, (ZMod q.val)ˣ × ℤ =>
      ‖cuspRowSeed N m V z (eisensteinRowEquiv N p)‖) :=
  (summable_norm_cuspPoincareSeed_primitiveRows N m V z hV).comp_injective (eisensteinRowEquiv N).injective

private theorem cuspPoincareGeometricFiber_eq_rowSum (N : ℕ) (m : ℤ) (V : ℝ → ℂ)
    (x y : ℝ) (hy : 0 < y) {C : ℝ} (hV : ∀ t > 0, ‖V t‖ ≤ C * t ^ 2)
    (q : EisensteinDenominator N) :
    cuspPoincareGeometricFiber q.val m (cuspPoincareKernel q.val m V y) x =
      ∑' p : (ZMod q.val)ˣ × ℤ, cuspRowSeed N m V (horocyclePoint x y hy) (eisensteinRowEquiv N ⟨q, p⟩) := by
  let F (p : (ZMod q.val)ˣ × ℤ) := cuspRowSeed N m V (horocyclePoint x y hy) (eisensteinRowEquiv N ⟨q, p⟩)
  have hsub : Summable (fun p => ‖F p‖) := (summable_norm_cuspRowSeed N m V _ hV).comp_injective
    (fun a b h => eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  change _ = ∑' p, F p
  rw [hsub.of_norm.tsum_prod', tsum_fintype]
  · apply Finset.sum_congr rfl
    intro u _
    rw [← tsum_mul_left]
    exact tsum_congr fun k => (cuspPoincareSeed_rowOfFiber N m V x y hy q u k).symm
  · intro u
    exact (hsub.comp_injective (Prod.mk_right_injective u)).of_norm

theorem cuspPoincareSeries_eq_geometricFibers (N : ℕ) (m : ℤ) (V : ℝ → ℂ) (x y : ℝ)
    (hy : 0 < y) {C : ℝ} (hV : ∀ t > 0, ‖V t‖ ≤ C * t ^ 2) :
    cuspPoincareSeries N m V (horocyclePoint x y hy) =
      V y * cuspPhase m x + ∑' q : EisensteinDenominator N,
        cuspPoincareGeometricFiber q.val m (cuspPoincareKernel q.val m V y) x := by
  let F := cuspRowSeed N m V (horocyclePoint x y hy)
  let e := eisensteinRowEquiv N
  have habs := summable_norm_cuspRowSeed N m V (horocyclePoint x y hy) hV
  have hsub (q : EisensteinDenominator N) : Summable (fun p : (ZMod q.val)ˣ × ℤ => ‖F (e ⟨q, p⟩)‖) :=
    habs.comp_injective (fun a b h => eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  rw [cuspPoincareSeries_eq_primitiveRows N m V _ hV, cuspPoincareSeed, fourier_eq_cuspPhase]
  change (V y * cuspPhase m x + ∑' p : EisensteinPrimitiveRow N, F p) = _
  rw [← e.tsum_eq F, habs.of_norm.tsum_sigma' (fun q => (hsub q).of_norm)]
  congr 1
  exact tsum_congr fun q => (cuspPoincareGeometricFiber_eq_rowSum N m V x y hy hV q).symm

private theorem cuspPhase_add_freq (m n : ℤ) (x : ℝ) :
    cuspPhase m x * cuspPhase (-n) x = cuspPhase (m - n) x := by
  simp only [cuspPhase, ← Complex.exp_add, Int.cast_sub, Int.cast_neg]
  congr 1
  ring

theorem integral_cuspPhase (m : ℤ) :
    (∫ x in Ico (0 : ℝ) 1, cuspPhase m x) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · simp [hm, cuspPhase, measureReal_def]
  · let A : ℂ := 2 * ↑Real.pi * I * (m : ℂ)
    have hA : A ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero)
        (by exact_mod_cast hm)
    rw [ite_eq_right hm, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    change (∫ x in (0 : ℝ)..1, Complex.exp (A * (x : ℂ))) = 0
    have hexp : Complex.exp A = 1 := by
      have h := Complex.exp_int_mul_two_pi_mul_I m
      convert h using 2
      dsimp only [A]
      ring
    rw [integral_exp_mul_complex hA]
    simp [hexp]

 
 
theorem cuspPoincareSeries_geometric_coefficient (N : ℕ) (m n : ℤ) {V : ℝ → ℂ} (hV : Continuous V)
    {a b y : ℝ} (ha : 0 < a) (hy : 0 < y) (hSupport : ∀ t ∉ Icc a b, V t = 0) :
    (∫ x in Ico (0 : ℝ) 1, cuspPoincareSeries N m V (horocyclePoint x y hy) * cuspPhase (-n) x) =
      (if m = n then V y else 0) + ∑' q : EisensteinDenominator N,
        kloostermanSum q.val (n : ZMod q.val) (m : ZMod q.val) *
          (∫ x : ℝ, cuspPoincareKernel q.val m V y x * cuspPhase (-n) x) := by
  let D := Ico (0 : ℝ) 1
  let μ := (volume : Measure ℝ).restrict D
  obtain ⟨C, hC⟩ := cusp_profile_quadratic_bound hV ha hSupport
  have hC₀ : 0 ≤ C := by simpa using (norm_nonneg (V 1)).trans (hC 1 zero_lt_one)
  let c (p : EisensteinPrimitiveRow N) := ENNReal.ofReal (C * eisensteinLatticeMajorant y (1 + y) 2 p.val)
  let e := eisensteinRowEquiv N
  let B (q : EisensteinDenominator N) := ∑' p : (ZMod q.val)ˣ × ℤ, c (e ⟨q, p⟩)
  let g (q : EisensteinDenominator N) (x : ℝ) :=
    cuspPoincareGeometricFiber q.val m (cuspPoincareKernel q.val m V y) x * cuspPhase (-n) x
  have hμ : μ univ = 1 := by simp [μ, D]
  have hB : (∑' q, B q) < ∞ := by
    unfold B
    rw [← tsum_sigma' (fun p => c (e p)), e.tsum_eq c]
    have h := (summable_eisensteinLatticeMajorant y (1 + y) (show (1 : ℝ) < 2 by norm_num)).mul_left C
    exact (h.comp_injective (Subtype.val_injective (p := fun p : ℤ × ℤ =>
      0 < p.1 ∧ (N : ℤ) ∣ p.1 ∧ IsCoprime p.1 p.2))).tsum_ofReal_lt_top
  have hg (q : EisensteinDenominator N) : Integrable (g q) μ := by
    have hphase : Continuous (cuspPhase (-n)) := by unfold cuspPhase; fun_prop
    unfold g cuspPoincareGeometricFiber
    simp_rw [Finset.sum_mul, mul_assoc]
    apply integrable_finsetSum
    intro u _
    have hper := integrable_periodized_shift _ (integrable_cuspPoincareKernel m hV ha hy hSupport (q := q.val))
      ((↑(u : ZMod q.val).val : ℝ) / q.val)
    have hprod := hper.bdd_mul (c := 1) hphase.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => (cuspPhase_norm (-n) x).le)
    simpa only [mul_comm (cuspPhase (-n) _)] using hprod.const_mul (cuspPhase m ((↑(↑u⁻¹ : ZMod q.val).val : ℝ) / q.val))
  have hpoint (q : EisensteinDenominator N) : ∀ᵐ x ∂μ, ‖g q x‖ₑ ≤ B q := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ico] with x hx
    dsimp only [g]
    rw [← ofReal_norm, norm_mul, cuspPhase_norm, mul_one, ofReal_norm,
      cuspPoincareGeometricFiber_eq_rowSum N m V x y hy hC q]
    refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun p => ?_)
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((norm_cuspPoincareSeed_normalized_le N m V _ hC _).trans ?_)
    exact mul_le_mul_of_nonneg_left
      (norm_eisensteinLatticeTerm_le (horocyclePoint x y hy) (norm_horocyclePoint_le hx hy)
        (s := 2) (by norm_num) _) hC₀
  have hsum : (∑' q, ∫⁻ x, ‖g q x‖ₑ ∂μ) < ∞ :=
    (tsum_le_tsum fun q => (lintegral_mono_ae (hpoint q)).trans_eq
      (by rw [lintegral_const, hμ, mul_one])).trans_lt hB
  have hInt := integrable_tsum_of_finite_sum_eNorm (fun q => (hg q).aestronglyMeasurable) hsum
  let f (x : ℝ) := V y * cuspPhase (m - n) x
  have hf : Integrable f μ := by
    have hc : Continuous f := by unfold f cuspPhase; fun_prop
    exact (hc.continuousOn.integrableOn_compact (μ := volume) (K := Icc 0 1) isCompact_Icc).mono_set Ico_subset_Icc_self
  simp_rw [cuspPoincareSeries_eq_geometricFibers N m V _ y hy hC, add_mul, mul_assoc, cuspPhase_add_freq,
    ← tsum_mul_right]
  change (∫ x, f x + ∑' q, g q x ∂μ) = _
  rw [integral_add hf hInt, integral_tsum (fun q => (hg q).aestronglyMeasurable) hsum.ne]
  congr 1
  · change (∫ x in D, V y * cuspPhase (m - n) x) = _
    rw [integral_const_mul, integral_cuspPhase]
    by_cases h : m = n <;> simp [h, sub_eq_zero]
  · exact tsum_congr fun q =>
      integral_cuspPoincareGeometricFiber q.val m n _ (integrable_cuspPoincareKernel m hV ha hy hSupport)

private theorem star_fourier_eq_cuspPhase (m : ℤ) (x : ℝ) :
    star (fourier m (x : UnitAddCircle)) = cuspPhase (-m) x := by
  rw [fourier_eq_cuspPhase, cuspPhase, cuspPhase]
  change (starRingEnd ℂ) (exp _) = _
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast, Int.cast_neg]
  ring

theorem orbitFourier_eq_Ico_cuspPhase (f : ℝ → ℂ) (m : ℤ) :
    orbitFourier f m = ∫ x in Ico (0 : ℝ) 1, f x * cuspPhase (-m) x := by
  rw [orbitFourier_eq_integral_mul_star_fourier, intervalIntegral.integral_of_le zero_le_one,
    Measure.restrict_congr_set (Ico_ae_eq_Ioc (μ := (volume : Measure ℝ))).symm]
  simp_rw [star_fourier_eq_cuspPhase]

 
 
theorem cuspPoincareSeries_pair_geometric (N : ℕ) (m n : ℤ) {V W : ℝ → ℂ}
    (hV : Continuous V) (hW : Continuous W) {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hVsupport : ∀ t ∉ Icc a b, V t = 0) (hWsupport : ∀ t ∉ Icc c d, W t = 0) :
    (∫ z in gamma0FundamentalDomain N, cuspPoincareSeries N m V z * star (cuspPoincareSeries N n W z)) =
      ∫ y in Ioi (0 : ℝ), (y ^ 2)⁻¹ • (V y * star ((if n = m then W y else 0) +
        ∑' q : EisensteinDenominator N, kloostermanSum q.val (m : ZMod q.val) (n : ZMod q.val) *
          (∫ x : ℝ, cuspPoincareKernel q.val n W y x * cuspPhase (-m) x))) := by
  let f := cuspPoincareSeries N n W
  have hf : Continuous f := continuous_cuspPoincareSeries N n hW hc hWsupport
  have hint := cuspPoincareSeed_mul_star_integrable m hV hf ha hVsupport
  change (∫ z in gamma0FundamentalDomain N, cuspPoincareSeries N m V z * star (f z)) = _
  rw [cuspPoincareSeries_pair_fourier N m V f (cuspPoincareSeries_invariant N n W) hint]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hyPos : 0 < y := hy
  have hxy (x : ℝ) : upperFromCoordinates (x, y) = horocyclePoint x y hyPos :=
    UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨x, y⟩) hyPos
  simp_rw [hxy, orbitFourier_eq_Ico_cuspPhase]
  rw [cuspPoincareSeries_geometric_coefficient N n m hW hc hyPos hWsupport]

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R15SpecCuspMaassNonzeroMode

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Mass

open Complex Filter MeasureTheory Set UpperHalfPlane

noncomputable section
theorem smoothCuspidal_mean_infinity (N : ℕ) [NeZero N] {f : ℍ → ℂ} (hf : SmoothCuspidal N f)
    {y : ℝ} (hy : 0 < y) : orbitFourier (fun x => f (upperFromCoordinates (x, y))) 0 = 0 := by
  let F (x : ℝ) := f (upperFromCoordinates (x, y))
  have hT (x : ℝ) : gamma0Translation N • upperFromCoordinates (x, y) = upperFromCoordinates (x + 1, y) := by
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
  have hPer : Function.Periodic F 1 := fun x => (congrArg f (hT x)).symm.trans (hf.invariant (gamma0Translation N) _)
  have hCont : Continuous F := hf.continuous.comp (continuous_horocycle hy)
  have hPeriod := hPer.intervalIntegral_add_zsmul_eq (N : ℤ) (-(1 / 2))
    (fun u v => hCont.intervalIntegrable u v)
  have hMean : (∫ x in (-(1 / 2) : ℝ)..(-(1 / 2) + (N : ℝ)), F x) = 0 := by
    simpa only [one_smul] using hf.cuspMean 1 y hy
  rw [show (N : ℤ) • (1 : ℝ) = (N : ℝ) by simp [zsmul_eq_mul], hMean] at hPeriod
  have hNℂ : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have hUnit : (∫ x in (-(1 / 2) : ℝ)..(-(1 / 2) + 1), F x) = 0 := by
    rw [zsmul_eq_mul, Int.cast_natCast] at hPeriod
    exact (mul_eq_zero.mp hPeriod.symm).resolve_left hNℂ
  have hZero : (∫ x in (0 : ℝ)..1, F x) = 0 := by
    simpa only [zero_add] using (hPer.intervalIntegral_add_eq 0 (-(1 / 2))).trans hUnit
  rw [orbitFourier_eq_Ico_cuspPhase]
  simpa [F, cuspPhase, intervalIntegral.integral_of_le zero_le_one, integral_Ico_eq_integral_Ioc] using hZero

theorem eq_zero_of_all_orbitFourier_eq_zero {F : ℝ → ℂ}
    (hF : Continuous F) (hP : Function.Periodic F 1) (hMode : ∀ m : ℤ, orbitFourier F m = 0) :
    ∀ x : ℝ, F x = 0 := by
  let G : C(UnitAddCircle, ℂ) := ⟨AddCircle.liftIco 1 0 F,
    AddCircle.liftIco_zero_continuous (by simpa only [zero_add] using (hP 0).symm) hF.continuousOn⟩
  have hCoeff (m : ℤ) : fourierCoeff G m = orbitFourier F m := by
    change fourierCoeff (AddCircle.liftIco (1 : ℝ) 0 F) m = _
    rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral, zero_add, sub_zero, div_one,
      one_smul, orbitFourier_eq_integral_mul_star_fourier]
    apply intervalIntegral.integral_congr
    intro x _
    change fourier (-m) (x : UnitAddCircle) • F x = F x * star (fourier m (x : UnitAddCircle))
    rw [smul_eq_mul, mul_comm]
    simp only [fourier_neg, Complex.star_def]
  have hZero : fourierCoeff G = 0 := funext fun m => (hCoeff m).trans (hMode m)
  have hG (u : UnitAddCircle) : G u = 0 := by
    have hS : Summable (fourierCoeff G) := by rw [hZero]; exact summable_zero
    have h := has_pointwise_sum_fourier_series_of_summable hS u
    rw [hZero] at h
    exact h.tsum_eq.symm.trans (by simp)
  intro x
  let t := x - ⌊x⌋
  have ht : t ∈ Ico (0 : ℝ) 1 := by
    have h₁ := Int.floor_le x
    have h₂ := Int.lt_floor_add_one x
    exact ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
  have hT : F t = 0 :=
    (AddCircle.liftIco_zero_coe_apply (p := (1 : ℝ)) (f := F) ht).symm.trans (hG (t : UnitAddCircle))
  have hX : F t = F x := by
    change F (x - (⌊x⌋ : ℤ)) = F x
    simpa only [zsmul_eq_mul, mul_one] using (hP.sub_zsmul_eq (x := x) ⌊x⌋)
  exact hX.symm.trans hT

theorem CuspMaassRepresentative.exists_nonzero_orbitFourier {N : ℕ} [NeZero N]
    {eigenvalue : ℂ} {u : cuspMassSubmodule N} (f : CuspMaassRepresentative N eigenvalue u) (hu : u ≠ 0) :
    ∃ (m : ℤ) (y : ℝ), m ≠ 0 ∧ 0 < y ∧
      orbitFourier (fun x => f.value (upperFromCoordinates (x, y))) m ≠ 0 := by
  by_contra! h
  have hF (z : ℍ) : f.value z = 0 := by
    let F (x : ℝ) := f.value (upperFromCoordinates (x, z.im))
    have hC : Continuous F := f.smooth.continuous.comp (continuous_horocycle z.im_pos)
    have hP : Function.Periodic F 1 := gamma0_unit_periodic N f.smooth.invariant z.im_pos
    have hMode (m : ℤ) : orbitFourier F m = 0 := by
      by_cases hm : m = 0
      · subst m
        exact smoothCuspidal_mean_infinity N f.smooth z.im_pos
      · exact h m z.im hm z.im_pos
    have hEq := eq_zero_of_all_orbitFourier_eq_zero hC hP hMode z.re
    have hz : upperFromCoordinates (z.re, z.im) = z :=
      UpperHalfPlane.ofComplex_apply_of_im_pos z.im_pos
    rwa [show F z.re = f.value (upperFromCoordinates (z.re, z.im)) from rfl, hz] at hEq
  apply hu
  apply Subtype.ext
  apply MeasureTheory.Lp.ext
  filter_upwards [f.ae_eq_domain, MeasureTheory.Lp.coeFn_zero ℂ 2 (cuspDomainMeasure N)] with z hz hZero
  exact (hz.trans (hF z)).trans hZero.symm

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R15SpecFixedModePoincareRows

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Mass

open Complex MeasureTheory Set

noncomputable section

def fixedModeProfile (n : ℕ) (F : ℝ → ℂ) (y : ℝ) : ℂ :=
  (Real.sqrt (n : ℝ))⁻¹ • F ((n : ℝ) * y)

theorem continuous_fixedModeProfile (n : ℕ) {F : ℝ → ℂ} (hF : Continuous F) :
    Continuous (fixedModeProfile n F) := by
  unfold fixedModeProfile
  exact (continuous_const : Continuous (fun _ : ℝ => (Real.sqrt (n : ℝ))⁻¹)).smul
    (hF.comp (continuous_id.const_mul (n : ℝ)))

theorem fixedModeProfile_support {n : ℕ} (hn : 0 < n) {F : ℝ → ℂ} {a b : ℝ}
    (hS : ∀ x ∉ Icc a b, F x = 0) :
    ∀ y ∉ Icc (a / (n : ℝ)) (b / (n : ℝ)), fixedModeProfile n F y = 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  intro y hy
  unfold fixedModeProfile
  rw [hS, smul_zero]
  intro h
  exact hy ⟨(div_le_iff₀ hn').mpr (by simpa only [mul_comm y] using h.1),
    (le_div_iff₀ hn').mpr (by simpa only [mul_comm y] using h.2)⟩

theorem norm_fixedModeProfile_le {n : ℕ} {F : ℝ → ℂ} {C : ℝ}
    (hC : ∀ x, ‖F x‖ ≤ C) (y : ℝ) :
    ‖fixedModeProfile n F y‖ ≤ C / Real.sqrt n := by
  rw [fixedModeProfile, norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hC _) (by positivity)

theorem norm_integral_fixedModePoincareRow_le {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    {F : ℝ → ℂ} (hF : Continuous F) {a b C : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hS : ∀ x ∉ Icc a b, F x = 0) (hC : ∀ x, ‖F x‖ ≤ C)
    {y : ℝ} (hy : y ∈ Icc (a / (n : ℝ)) (b / (n : ℝ))) (m : ℤ) :
    ‖∫ x : ℝ, cuspPoincareKernel q m (fixedModeProfile n F) y x * cuspPhase (-m) x‖ ≤
      (2 * Real.sqrt (b / a)) * C / ((q : ℝ) * Real.sqrt n) := by
  let A := Real.sqrt (b / a) / (q : ℝ)
  let I := Icc (-A) A
  let G (x : ℝ) := cuspPoincareKernel q m (fixedModeProfile n F) y x * cuspPhase (-m) x
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hy₀ : 0 < y := (div_pos ha hn').trans_le hy.1
  have hb : 0 < b := ha.trans_le hab
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hZero (x : ℝ) (hx : x ∉ I) : G x = 0 := by
    have hZ : 0 < (q : ℝ) ^ 2 * (x ^ 2 + y ^ 2) := by positivity
    have hArg : y / ((q : ℝ) ^ 2 * (x ^ 2 + y ^ 2)) < a / (n : ℝ) := by
      have hx' : A < |x| := lt_of_not_ge (fun h => hx (abs_le.mp h))
      have hSq : A ^ 2 < |x| ^ 2 := pow_lt_pow_left₀ hx' hA (by decide)
      change (Real.sqrt (b / a) / (q : ℝ)) ^ 2 < |x| ^ 2 at hSq
      rw [div_pow, Real.sq_sqrt (by positivity), sq_abs] at hSq
      have hU := (div_lt_iff₀ (by positivity : 0 < (q : ℝ) ^ 2)).mp hSq
      have h := (div_lt_iff₀ ha).mp hU
      have hY := (le_div_iff₀ hn').mp hy.2
      rw [div_lt_iff₀ hZ, div_mul_eq_mul_div, lt_div_iff₀ hn']
      have he : 0 ≤ a * ((q : ℝ) ^ 2 * y ^ 2) := by positivity
      nlinarith only [h, hY, he]
    have hF0 := fixedModeProfile_support hn hS _ (fun h => (not_le_of_gt hArg) h.1)
    simp only [G, cuspPoincareKernel, hF0, zero_mul]
  have hPh (j : ℤ) : Continuous (cuspPhase j) := by unfold cuspPhase; fun_prop
  have hD : Continuous (fun x : ℝ => (q : ℝ) ^ 2 * (x ^ 2 + y ^ 2)) := by fun_prop
  have hNe (x : ℝ) : (q : ℝ) ^ 2 * (x ^ 2 + y ^ 2) ≠ 0 := by positivity
  have hG : Continuous G :=
    (((continuous_fixedModeProfile n hF).comp (continuous_const.div hD hNe)).mul
      ((hPh m).comp (continuous_id.div hD hNe).neg)).mul (hPh (-m))
  have hBound (x : ℝ) : ‖G x‖ ≤ C / Real.sqrt n := by
    simp only [G, cuspPoincareKernel, norm_mul, cuspPhase_norm, mul_one]
    exact norm_fixedModeProfile_le hC _
  let μ := (volume : Measure ℝ).restrict I
  let : IsFiniteMeasure μ := ⟨by simpa only [μ, Measure.restrict_apply_univ] using isCompact_Icc.measure_lt_top⟩
  change ‖∫ x, G x‖ ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hZero]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (hG.integrableOn_Icc).norm (integrable_const _) hBound).trans_eq ?_)
  change (∫ _ : ℝ, C / Real.sqrt n ∂μ) = _
  rw [integral_const, smul_eq_mul, measureReal_def, show μ univ = volume I from Measure.restrict_apply_univ I,
    Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  dsimp only [A]
  ring

theorem integral_fixedModePoincareRow_eq_zero {n q : ℕ} (hn : 0 < n)
    {F : ℝ → ℂ} {a b : ℝ} (ha : 0 < a) (hS : ∀ x ∉ Icc a b, F x = 0)
    {y : ℝ} (hy : a / (n : ℝ) ≤ y) (hq : (n : ℝ) / a < q) (m : ℤ) :
    (∫ x : ℝ, cuspPoincareKernel q m (fixedModeProfile n F) y x * cuspPhase (-m) x) = 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : 0 < a / (n : ℝ) := div_pos ha hn'
  have hy₀ : 0 < y := hL.trans_le hy
  have hq' : (0 : ℝ) < q := (div_pos hn' ha).trans hq
  have hQ : 1 < (q : ℝ) * (a / (n : ℝ)) := by
    rw [← mul_div_assoc, lt_div_iff₀ hn', one_mul]
    exact (div_lt_iff₀ ha).mp hq
  have hSq : 1 < ((q : ℝ) * (a / (n : ℝ))) ^ 2 := by
    simpa only [one_pow] using (pow_lt_pow_left₀ hQ zero_le_one (by decide : 2 ≠ 0))
  have hLarge : 1 < (q : ℝ) ^ 2 * y * (a / (n : ℝ)) := by
    refine hSq.trans_le ?_
    rw [show ((q : ℝ) * (a / (n : ℝ))) ^ 2 =
      ((q : ℝ) ^ 2 * (a / (n : ℝ))) * (a / (n : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy (sq_nonneg _)) hL.le
  have hF (x : ℝ) : cuspPoincareKernel q m (fixedModeProfile n F) y x * cuspPhase (-m) x = 0 := by
    have hD : 0 < (q : ℝ) ^ 2 * (x ^ 2 + y ^ 2) := by positivity
    have hArg : y / ((q : ℝ) ^ 2 * (x ^ 2 + y ^ 2)) < a / (n : ℝ) := by
      rw [div_lt_iff₀ hD]
      have hY := mul_lt_mul_of_pos_right hLarge hy₀
      have hX : 0 ≤ (a / (n : ℝ)) * (q : ℝ) ^ 2 * x ^ 2 := by positivity
      nlinarith only [hY, hX]
    have hF0 := fixedModeProfile_support hn hS _ (fun h => (not_le_of_gt hArg) h.1)
    simp only [cuspPoincareKernel, hF0, zero_mul]
  simp_rw [hF, integral_zero]

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R15SpecFixedModeWeilDivisorBound

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Mass

open Finset

noncomputable section

theorem sum_inv_sqrt_Icc_le (X : ℕ) :
    (∑ q ∈ Icc 1 X, (Real.sqrt q)⁻¹) ≤ 2 * Real.sqrt X := by
  induction X with
  | zero => simp
  | succ X ih =>
    have hset : Icc 1 (X + 1) = insert (X + 1) (Icc 1 X) := by
      ext q
      simp only [mem_Icc, mem_insert]
      omega
    have hmem : X + 1 ∉ Icc 1 X := by
      simp only [mem_Icc]
      omega
    have hX : 0 < Real.sqrt ((X + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    have hS : Real.sqrt (X : ℝ) ≤ Real.sqrt ((X + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ X)
    have hStep : (Real.sqrt ((X + 1 : ℕ) : ℝ))⁻¹ ≤
        2 * (Real.sqrt ((X + 1 : ℕ) : ℝ) - Real.sqrt X) := by
      rw [inv_eq_one_div, div_le_iff₀ hX]
      have hD : (Real.sqrt ((X + 1 : ℕ) : ℝ) - Real.sqrt X) *
          (Real.sqrt ((X + 1 : ℕ) : ℝ) + Real.sqrt X) = 1 := by
        rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        push_cast
        ring
      nlinarith only [hD, mul_nonneg (sub_nonneg.mpr hS) (sub_nonneg.mpr hS)]
    rw [hset, sum_insert hmem]
    linarith

theorem sum_divisor_weighted_sqrt_gcd_le {n X : ℕ} (hn : 0 < n) :
    (∑ q ∈ Icc 1 X, Real.sqrt (q.gcd n) / Real.sqrt q) ≤
      2 * Real.sqrt X * n.divisors.card := by
  let F (d q : ℕ) := if d ∣ q then Real.sqrt d / Real.sqrt q else 0
  have hPoint (q : ℕ) : Real.sqrt (q.gcd n) / Real.sqrt q ≤ ∑ d ∈ n.divisors, F d q := by
    have hp : q.gcd n ∈ n.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hn.ne'⟩
    simpa only [F, ite_eq_left (Nat.gcd_dvd_left q n)] using
      (single_le_sum (f := fun d => F d q) (fun d _ => by dsimp only [F]; split <;> positivity) hp)
  calc
    _ ≤ ∑ q ∈ Icc 1 X, ∑ d ∈ n.divisors, F d q := sum_le_sum fun q _ => hPoint q
    _ = ∑ d ∈ n.divisors, ∑ q ∈ Icc 1 X, F d q := sum_comm
    _ ≤ ∑ _d ∈ n.divisors, 2 * Real.sqrt X := by
      apply sum_le_sum
      intro d hd
      have hd₀ := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hn
      let S := (Icc 1 X).filter (fun q => d ∣ q)
      have hReindex : (∑ q ∈ Icc 1 X, F d q) = ∑ v ∈ Icc 1 (X / d), (Real.sqrt v)⁻¹ := by
        rw [← sum_filter]
        change (∑ q ∈ S, Real.sqrt d / Real.sqrt q) = _
        refine sum_bij' (fun q _ => q / d) (fun v _ => d * v) ?_ ?_ ?_ ?_ ?_
        · intro q hq
          have h := mem_filter.mp hq
          exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp h.1).1 h.2) hd₀,
            Nat.div_le_div_right (mem_Icc.mp h.1).2⟩
        · intro v hv
          have h := mem_Icc.mp hv
          refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd₀ h.1, ?_⟩, dvd_mul_right _ _⟩
          rw [Nat.mul_comm]
          exact (Nat.le_div_iff_mul_le hd₀).mp h.2
        · intro q hq
          exact Nat.mul_div_cancel' (mem_filter.mp hq).2
        · intro v _
          exact Nat.mul_div_cancel_left _ hd₀
        · intro q hq
          obtain ⟨_, hD⟩ := mem_filter.mp hq
          have he : (q : ℝ) = (d : ℝ) * ((q / d : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hD).symm
          rw [he, Real.sqrt_mul (by positivity), div_eq_mul_inv, mul_inv, ← mul_assoc,
            mul_inv_cancel₀ (Real.sqrt_pos.2 (by exact_mod_cast hd₀)).ne', one_mul]
      rw [hReindex]
      exact (sum_inv_sqrt_Icc_le (X / d)).trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by exact_mod_cast Nat.div_le_self X d)) (by norm_num))
    _ = _ := by simp [mul_comm]

theorem norm_diagonal_kloosterman_div_le {q : ℕ} [NeZero q] (hq : 0 < q) (m : ℤ) :
    ‖kloostermanSum q (m : ZMod q) m‖ / (q : ℝ) ≤
      (q.divisors.card : ℝ) * (Real.sqrt (q.gcd m.natAbs) / Real.sqrt q) := by
  have hQ : 0 < (q : ℝ) := by exact_mod_cast hq
  have hD : q.gcd ((m : ZMod q).val.gcd m.natAbs) ∣ q.gcd m.natAbs := by
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  have hG : q.gcd ((m : ZMod q).val.gcd m.natAbs) ≤ q.gcd m.natAbs :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hq) hD
  have hW : ‖kloostermanSum q (m : ZMod q) m‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt (q.gcd m.natAbs) * Real.sqrt q :=
    (norm_kloostermanSum_le_weil q (m : ZMod q) m).trans (by gcongr)
  refine (div_le_div_of_nonneg_right hW hQ.le).trans_eq ?_
  have hSq : Real.sqrt q ^ 2 = (q : ℝ) := Real.sq_sqrt hQ.le
  conv_lhs => rw [← hSq]
  field_simp [(Real.sqrt_pos.2 hQ).ne']
  rw [Real.sqrt_sq (Real.sqrt_nonneg (q : ℝ))]

def diagonalKloostermanNormDiv (m : ℤ) (q : ℕ) : ℝ :=
  if hq : 0 < q then
    letI : NeZero q := ⟨hq.ne'⟩
    ‖kloostermanSum q (m : ZMod q) m‖ / (q : ℝ)
  else 0

theorem diagonalKloostermanNormDiv_nonneg (m : ℤ) (q : ℕ) : 0 ≤ diagonalKloostermanNormDiv m q := by
  unfold diagonalKloostermanNormDiv
  split <;> positivity

theorem sum_norm_diagonal_kloosterman_div_le (B n X : ℕ) (hB : 0 < B) (hn : 0 < n)
    (m : ℤ) (hm : m.natAbs = n) :
    (∑ q ∈ Icc 1 X, diagonalKloostermanNormDiv m q) ≤
      2 * ((B : ℝ) ^ (2 ^ B : ℕ)) ^ 2 * ((X : ℝ) ^ (1 / (B : ℝ)) * Real.sqrt X) *
        (n : ℝ) ^ (1 / (B : ℝ)) := by
  let C := (B : ℝ) ^ (2 ^ B : ℕ)
  let δ := 1 / (B : ℝ)
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hD (q : ℕ) (hq : q ∈ Icc 1 X) : (q.divisors.card : ℝ) ≤ C * (X : ℝ) ^ δ := by
    have hq₀ : 0 < q := (mem_Icc.mp hq).1
    exact (card_divisors_le_rpow B q hB hq₀.ne').trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (mem_Icc.mp hq).2) hδ) hC)
  calc
    _ ≤ ∑ q ∈ Icc 1 X, (C * (X : ℝ) ^ δ) * (Real.sqrt (q.gcd n) / Real.sqrt q) := by
      apply sum_le_sum
      intro q hq
      have hq₀ : 0 < q := (mem_Icc.mp hq).1
      let : NeZero q := ⟨hq₀.ne'⟩
      rw [diagonalKloostermanNormDiv, dite_eq_left hq₀]
      have h := norm_diagonal_kloosterman_div_le hq₀ m
      rw [hm] at h
      exact h.trans (mul_le_mul_of_nonneg_right (hD q hq) (by positivity))
    _ ≤ (C * (X : ℝ) ^ δ) * (2 * Real.sqrt X * n.divisors.card) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_divisor_weighted_sqrt_gcd_le hn) (by positivity)
    _ ≤ (C * (X : ℝ) ^ δ) * (2 * Real.sqrt X * (C * (n : ℝ) ^ δ)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (card_divisors_le_rpow B n hB hn.ne') (by positivity)) (by positivity)
    _ = _ := by dsimp only [C, δ]; ring

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R15SpecFixedModePoincareDiagonal

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Mass

open Complex Filter MeasureTheory Set Finset
open scoped ComplexConjugate ENNReal InnerProductSpace UpperHalfPlane

noncomputable section

def fixedModePoincareLp (N : ℕ) (m : ℤ) (n : ℕ) (hn : 0 < n)
    {F : ℝ → ℂ} (hF : Continuous F) {a b : ℝ} (ha : 0 < a)
    (hS : ∀ x ∉ Set.Icc a b, F x = 0) : cuspDomainLp N :=
  (memLp_cuspPoincareSeries N m (continuous_fixedModeProfile n hF)
    (div_pos ha (by exact_mod_cast hn)) (fixedModeProfile_support hn hS)).toLp
    (cuspPoincareSeries N m (fixedModeProfile n F))

set_option maxHeartbeats 1200000 in
theorem norm_sq_fixedModePoincareLp_le (N : ℕ) (m : ℤ) {n : ℕ} (hn : 0 < n)
    {F : ℝ → ℂ} (hF : Continuous F) {a b C : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hS : ∀ x ∉ Set.Icc a b, F x = 0) (hC : ∀ x, ‖F x‖ ≤ C) :
    let X := ⌊(n : ℝ) / a⌋₊
    ‖fixedModePoincareLp N m n hn hF ha hS‖ ^ 2 ≤
      (b - a) * C ^ 2 / a ^ 2 *
        (1 + (2 * Real.sqrt (b / a)) * ∑ q ∈ Finset.Icc 1 X, diagonalKloostermanNormDiv m q) := by
  let X := ⌊(n : ℝ) / a⌋₊
  let V := fixedModeProfile n F
  let M := (n : ℝ)
  let I := Set.Icc (a / M) (b / M)
  have hM : 0 < M := by dsimp only [M]; exact_mod_cast hn
  have hC₀ : 0 ≤ C := (norm_nonneg (F 0)).trans (hC 0)
  have hL : 0 < a / M := div_pos ha hM
  have hVs := fixedModeProfile_support hn hS
  have hVc := continuous_fixedModeProfile n hF
  let H (q : EisensteinDenominator N) (y : ℝ) : ℂ :=
    kloostermanSum q.val (m : ZMod q.val) (m : ZMod q.val) *
      ∫ x : ℝ, cuspPoincareKernel q.val m V y x * cuspPhase (-m) x
  let T : Finset (EisensteinDenominator N) :=
    (Finset.Icc 1 X).preimage Subtype.val Subtype.val_injective.injOn
  let Z := ∑ q ∈ Finset.Icc 1 X, diagonalKloostermanNormDiv m q
  have hZ : 0 ≤ Z := sum_nonneg fun q _ => diagonalKloostermanNormDiv_nonneg m q
  let B := 2 * Real.sqrt (b / a)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hQ (q : EisensteinDenominator N) : 0 < q.val := q.property.1
  have hFinite (y : ℝ) (hy : y ∈ I) : (∑' q, H q y) = ∑ q ∈ T, H q y := by
    apply tsum_eq_sum
    intro q hq
    have hX : X < q.val := by
      apply lt_of_not_ge
      intro h
      exact hq (Finset.mem_preimage.mpr (Finset.mem_Icc.mpr ⟨hQ q, h⟩))
    have hLarge : (n : ℝ) / a < q.val :=
      (Nat.floor_lt (by positivity)).mp hX
    simp only [H, V, integral_fixedModePoincareRow_eq_zero hn ha hS hy.1 hLarge m, mul_zero]
  have hNorm (y : ℝ) (hy : y ∈ I) : ‖∑' q, H q y‖ ≤ (B * C / Real.sqrt M) * Z := by
    rw [hFinite y hy]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ q ∈ T, (B * C / Real.sqrt M) * diagonalKloostermanNormDiv m q.val := by
        apply sum_le_sum
        intro q _
        have hRow := norm_integral_fixedModePoincareRow_le hn (hQ q) hF ha hab hS hC hy m
        simp only [H, norm_mul]
        refine (mul_le_mul_of_nonneg_left hRow (norm_nonneg _)).trans_eq ?_
        rw [diagonalKloostermanNormDiv, dite_eq_left (hQ q)]
        dsimp only [B, M]
        ring
      _ ≤ _ := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hSub : T.image Subtype.val ⊆ Finset.Icc 1 X := by
          intro q hq
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
          exact Finset.mem_preimage.mp hp
        rw [← Finset.sum_image Subtype.val_injective.injOn]
        exact sum_le_sum_of_subset_of_nonneg hSub (fun q _ _ => diagonalKloostermanNormDiv_nonneg m q)
  let J (y : ℝ) := (y ^ 2)⁻¹ • (V y * conj (V y + ∑' q, H q y))
  have hJ0 (y : ℝ) (hy : y ∉ I) : J y = 0 := by simp only [J, V, hVs y hy, zero_mul, smul_zero]
  have hJ (y : ℝ) (hy : y ∈ I) : ‖J y‖ ≤ M * C ^ 2 / a ^ 2 * (1 + B * Z) := by
    have hy₀ : 0 < y := hL.trans_le hy.1
    have hY : (y ^ 2)⁻¹ ≤ (M / a) ^ 2 := by
      rw [← inv_pow, ← inv_div]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hL hy.1) _
    have hV (y : ℝ) : ‖V y‖ ≤ C / Real.sqrt M := norm_fixedModeProfile_le hC y
    simp only [J, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (y ^ 2)⁻¹), norm_mul, Complex.norm_conj]
    calc
      _ ≤ (M / a) ^ 2 * ((C / Real.sqrt M) * (C / Real.sqrt M + (B * C / Real.sqrt M) * Z)) := by
        exact mul_le_mul hY (mul_le_mul (hV y) ((norm_add_le _ _).trans (add_le_add (hV y) (hNorm y hy)))
          (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = _ := by
        have hSq : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM.le
        rw [show (C / Real.sqrt M) * (C / Real.sqrt M + (B * C / Real.sqrt M) * Z) =
          C ^ 2 / (Real.sqrt M ^ 2) * (1 + B * Z) by ring, hSq]
        field_simp [ha.ne', hM.ne']
  let P := fixedModePoincareLp N m n hn hF ha hS
  let hP := memLp_cuspPoincareSeries N m hVc hL hVs
  have hInn : ⟪P, P⟫_ℂ = ∫ z in gamma0FundamentalDomain N,
      cuspPoincareSeries N m V z * conj (cuspPoincareSeries N m V z) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hP.coeFn_toLp] with z hz
    change P z = cuspPoincareSeries N m V z at hz
    rw [RCLike.inner_apply, hz]
  have hIn : ⟪P, P⟫_ℂ = ∫ y in Ioi (0 : ℝ), J y := by
    rw [hInn]
    simpa only [J, H, ite_true, Complex.star_def] using
      cuspPoincareSeries_pair_geometric N m m hVc hVc hL hL hVs hVs
  have hRestr : (∫ y in Ioi (0 : ℝ), J y) = ∫ y in I, J y := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    · exact fun y hy => hL.trans_le hy.1
    · exact fun y hy => hJ0 y hy.2
  have hI : (volume : Measure ℝ) I < ∞ := isCompact_Icc.measure_lt_top
  have hN := norm_setIntegral_le_of_norm_le_const_ae hI
    ((ae_restrict_mem (μ := volume) measurableSet_Icc).mono fun y hy => hJ y hy)
  have hLen : (volume : Measure ℝ).real I = (b - a) / M := by
    rw [measureReal_def]
    change (volume (Set.Icc (a / M) (b / M))).toReal = _
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr (div_le_div_of_nonneg_right hab hM.le))]
    ring
  rw [← hRestr, ← hIn, inner_self_eq_norm_sq_to_K, norm_pow] at hN
  change ‖((‖P‖ : ℝ) : ℂ)‖ ^ 2 ≤ _ at hN
  rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg P), hLen] at hN
  exact hN.trans_eq (by dsimp only [B, Z, X]; field_simp [ha.ne', hM.ne'])

theorem exists_norm_sq_fixedModePoincareLp_rpow_le (J : ℕ) (hJ : 0 < J)
    {F : ℝ → ℂ} (hF : Continuous F) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hS : ∀ x ∉ Set.Icc a b, F x = 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ (N : ℕ) (m : ℤ) (_hm : m ≠ 0) (n : ℕ) (hn : 0 < n),
      ‖fixedModePoincareLp N m n hn hF ha hS‖ ^ 2 ≤
        D * ((n : ℝ) ^ (1 / 2 + 1 / (J : ℝ)) * (m.natAbs : ℝ) ^ (1 / (J : ℝ))) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.image (hF.norm : Continuous (fun x => ‖F x‖))).bddAbove
  let P := max C 0
  have hP : 0 ≤ P := le_max_right _ _
  have hPF (x : ℝ) : ‖F x‖ ≤ P := by
    by_cases hx : x ∈ Set.Icc a b
    · exact (hC ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    · rw [hS x hx, norm_zero]
      exact hP
  let δ := 1 / (J : ℝ)
  let A := (b - a) * P ^ 2 / a ^ 2
  let B := 2 * Real.sqrt (b / a)
  let Q := (J : ℝ) ^ (2 ^ J : ℕ)
  let T := B * (2 * Q ^ 2) * (a⁻¹) ^ (1 / 2 + δ)
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  refine ⟨1 + A * (1 + T), by positivity, fun N m hm n hn => ?_⟩
  let X := ⌊(n : ℝ) / a⌋₊
  let G := (n : ℝ) ^ (1 / 2 + δ) * (m.natAbs : ℝ) ^ δ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' := Int.natAbs_pos.mpr hm
  have hG : 1 ≤ G := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by exact_mod_cast hn) (by linarith))
    (Real.one_le_rpow (by exact_mod_cast hm') hδ)
  have hX : (X : ℝ) ≤ (n : ℝ) / a := Nat.floor_le (by positivity)
  have hX' : (X : ℝ) ^ δ * Real.sqrt X ≤ (a⁻¹) ^ (1 / 2 + δ) * (n : ℝ) ^ (1 / 2 + δ) := calc
    _ ≤ ((n : ℝ) / a) ^ δ * Real.sqrt ((n : ℝ) / a) :=
      mul_le_mul (Real.rpow_le_rpow (by positivity) hX hδ) (Real.sqrt_le_sqrt hX)
        (Real.sqrt_nonneg _) (Real.rpow_nonneg (by positivity) _)
    _ = _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (div_pos hn' ha), add_comm δ, div_eq_inv_mul,
        Real.mul_rpow (inv_nonneg.mpr ha.le) hn'.le]
  have hZ := sum_norm_diagonal_kloosterman_div_le J m.natAbs X hJ hm' m rfl
  calc
    _ ≤ A * (1 + B * ∑ q ∈ Finset.Icc 1 X, diagonalKloostermanNormDiv m q) :=
      norm_sq_fixedModePoincareLp_le N m hn hF ha hab hS hPF
    _ ≤ A * (1 + T * G) := by
      apply mul_le_mul_of_nonneg_left (add_le_add le_rfl _) hA
      refine (mul_le_mul_of_nonneg_left hZ hB).trans ?_
      dsimp only [T, G, Q, δ] at hX' ⊢
      calc
        _ ≤ B * (2 * ((J : ℝ) ^ (2 ^ J : ℕ)) ^ 2 *
          ((a⁻¹) ^ (1 / 2 + 1 / (J : ℝ)) * (n : ℝ) ^ (1 / 2 + 1 / (J : ℝ))) *
            (m.natAbs : ℝ) ^ (1 / (J : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hX' (by positivity)) (by positivity)) hB
        _ = _ := by ring
    _ ≤ (1 + A * (1 + T)) * G := by
      have hG₀ := zero_le_one.trans hG
      nlinarith only [mul_le_mul_of_nonneg_left hG hA, hG₀]

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R15SpecExceptionalPoincareLargeSieve

-/
section
open Complex MeasureTheory Set Filter
open scoped InnerProductSpace MatrixGroups UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

  
theorem CuspMaassRepresentative.poincare_pair {N : ℕ} [NeZero N] {eigenvalue : ℂ} {u : cuspMassSubmodule N}
    (f : CuspMaassRepresentative N eigenvalue u) (m : ℤ) {V : ℝ → ℂ}
    (hV : Continuous V) {a b : ℝ} (ha : 0 < a) (hSupp : ∀ y ∉ Icc a b, V y = 0) :
    let P := (memLp_cuspPoincareSeries N m hV ha hSupp).toLp (cuspPoincareSeries N m V)
    ⟪(u : cuspDomainLp N), P⟫_ℂ = ∫ y in Ioi (0 : ℝ), (y ^ 2)⁻¹ •
      (V y * star (orbitFourier (fun x => f.value (upperFromCoordinates (x, y))) m)) := by
  let hP := memLp_cuspPoincareSeries N m hV ha hSupp
  let P := hP.toLp (cuspPoincareSeries N m V)
  change ⟪(u : cuspDomainLp N), P⟫_ℂ = _
  calc
    _ = ∫ z in gamma0FundamentalDomain N, cuspPoincareSeries N m V z * star (f.value z) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hP.coeFn_toLp, f.ae_eq_domain] with z hz hfz
      rw [RCLike.inner_apply]
      change P z * star ((u : cuspDomainLp N) z) = _
      rw [hz, hfz]
    _ = _ := cuspPoincareSeries_pair_fourier N m V f.value f.smooth.invariant
      (cuspPoincareSeed_mul_star_integrable m hV f.smooth.continuous ha hSupp)

def scaledPoincareProfile (M : ℝ) (F : ℝ → ℂ) (y : ℝ) : ℂ :=
  (Real.sqrt y : ℂ) * F (M * y)

  
theorem scaledPoincareProfile_pair_whittaker {M : ℝ} (hM : 0 < M) (F K : ℝ → ℂ) :
    (∫ y in Ioi (0 : ℝ), (y ^ 2)⁻¹ • (scaledPoincareProfile M F y * ((Real.sqrt y : ℂ) * K (M * y)))) =
      ∫ u in Ioi (0 : ℝ), F u * K u / (u : ℂ) := by
  let A (u : ℝ) := F u * K u / (u : ℂ)
  have hPoint (y : ℝ) (hy : 0 < y) :
      (y ^ 2)⁻¹ • (scaledPoincareProfile M F y * ((Real.sqrt y : ℂ) * K (M * y))) = M • A (M * y) := by
    simp only [Complex.real_smul, scaledPoincareProfile, A, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow]
    have hs : (↑(Real.sqrt y) : ℂ) * ↑(Real.sqrt y) = y := by
      rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt hy.le]
    have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    field_simp [hyc, hMc]
    linear_combination hs * (F (M * y) * K (M * y))
  calc
    _ = ∫ y in Ioi (0 : ℝ), M • A (M * y) :=
      integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono hPoint)
    _ = _ := by
      rw [integral_smul, integral_comp_mul_left_Ioi A 0 hM, mul_zero, ← mul_smul,
        mul_inv_cancel₀ hM.ne', one_smul]

theorem continuous_scaledPoincareProfile (M : ℝ) {F : ℝ → ℂ} (hF : Continuous F) :
    Continuous (scaledPoincareProfile M F) :=
  (Complex.continuous_ofReal.comp Real.continuous_sqrt).mul (hF.comp (continuous_const.mul continuous_id))

theorem scaledPoincareProfile_support {M Y A B : ℝ} (hM : 0 < M) (hMY : M * Y ≤ A)
    {F : ℝ → ℂ} (hFs : ∀ t ∉ Icc A B, F t = 0) :
    ∀ y ∉ Icc Y (B / M), scaledPoincareProfile M F y = 0 := by
  intro y hy
  unfold scaledPoincareProfile
  rw [hFs, mul_zero]
  intro h
  exact hy ⟨le_of_mul_le_mul_left (hMY.trans h.1) hM,
    (le_div_iff₀ hM).mpr (by simpa only [mul_comm y M] using h.2)⟩

def exceptionalPoincareTransform (σ : ℝ) (F : ℝ → ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), F u * (realOrderBesselKDerivative σ 0 u : ℂ) / (u : ℂ)

theorem CuspMaassRepresentative.scaledPoincarePair_exceptional {N : ℕ} [NeZero N] {ell : ℂ}
    {u : cuspMassSubmodule N} (f : CuspMaassRepresentative N ell u) {m : ℤ} (hm : m ≠ 0)
    {σ : ℝ} {ρ : ℂ}
    (hMode : ∀ y > 0, orbitFourier (fun x => f.value (upperFromCoordinates (x, y))) m =
      ρ * (exceptionalMaassWhittaker σ (2 * Real.pi * |(m : ℝ)|) y : ℂ))
    {F : ℝ → ℂ} (hF : Continuous F) {Y A B : ℝ} (hY : 0 < Y)
    (hM : (2 * Real.pi * |(m : ℝ)|) * Y ≤ A) (hFs : ∀ t ∉ Icc A B, F t = 0) :
    let M := 2 * Real.pi * |(m : ℝ)|
    let V := scaledPoincareProfile M F
    let hM₀ : 0 < M := mul_pos (by positivity) (abs_pos.mpr (by exact_mod_cast hm))
    let P := (memLp_cuspPoincareSeries N m (continuous_scaledPoincareProfile M hF) hY
      (scaledPoincareProfile_support hM₀ hM hFs)).toLp (cuspPoincareSeries N m V)
    ⟪(u : cuspDomainLp N), P⟫_ℂ = star ρ * exceptionalPoincareTransform σ F := by
  let M := 2 * Real.pi * |(m : ℝ)|
  let V := scaledPoincareProfile M F
  have hM₀ : 0 < M := mul_pos (by positivity) (abs_pos.mpr (by exact_mod_cast hm))
  dsimp only
  rw [f.poincare_pair m (continuous_scaledPoincareProfile M hF) hY (scaledPoincareProfile_support hM₀ hM hFs)]
  unfold exceptionalPoincareTransform
  rw [← scaledPoincareProfile_pair_whittaker hM₀ F (fun v => (realOrderBesselKDerivative σ 0 v : ℂ)),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [hMode y hy, star_mul, Complex.star_def, Complex.conj_ofReal, exceptionalMaassWhittaker,
    Complex.ofReal_mul, Complex.real_smul, Complex.real_smul]
  ring

private theorem integrableOn_Ioi_of_continuousOn_supported_Icc {A B : ℝ} {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc A B)) (hs : ∀ x ∉ Icc A B, F x = 0) :
    IntegrableOn F (Ioi (0 : ℝ)) := by
  have h : (Icc A B).indicator F = F := by
    funext x
    by_cases hx : x ∈ Icc A B <;> simp [hx, hs]
  rw [← h]
  exact ((hF.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc).integrableOn

theorem exceptionalPoincareTransform_lower {A B C σ : ℝ} (hA : 0 < A) (hBC : B ≤ C)
    (hC : 1 ≤ C) (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφ₀ : ∀ u, 0 ≤ φ u) (hφs : ∀ u ∉ Icc A B, φ u = 0) :
    (Real.exp (-(C * Real.exp 1)) / 2 * B ^ (-σ)) * (∫ u in Ioi (0 : ℝ), φ u / u) ≤
      ‖exceptionalPoincareTransform σ (fun u => (φ u : ℂ))‖ := by
  let D := Real.exp (-(C * Real.exp 1)) / 2 * B ^ (-σ)
  let K := realOrderBesselKDerivative σ 0
  let H (u : ℝ) := φ u * K u / u
  have hσ : |σ| ≤ 1 := by rwa [abs_of_nonneg hσ₀]
  have hK : ContinuousOn K (Icc A B) := fun u hu =>
    (realOrderBesselKDerivative_hasDerivAt hσ 0 (hA.trans_le hu.1)).continuousAt.continuousWithinAt
  have hI : IntegrableOn H (Ioi 0) := integrableOn_Ioi_of_continuousOn_supported_Icc
    ((hφ.continuousOn.mul hK).div continuous_id.continuousOn (fun _ hu => (hA.trans_le hu.1).ne'))
    (fun u hu => by simp [H, hφs u hu])
  have hL : IntegrableOn (fun u => φ u / u) (Ioi 0) := integrableOn_Ioi_of_continuousOn_supported_Icc (A := A) (B := B)
    (hφ.continuousOn.div continuous_id.continuousOn (fun _ hu => (hA.trans_le hu.1).ne'))
    (fun u hu => by simp [hφs u hu])
  have hLE : D * (∫ u in Ioi (0 : ℝ), φ u / u) ≤ ∫ u in Ioi (0 : ℝ), H u := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hL.const_mul D) hI
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    by_cases hp : v ∈ Icc A B
    · have hK' : D ≤ K v := (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hv hp.2 (neg_nonpos.mpr hσ₀)) (by positivity)).trans
        (realOrderBesselK_lower_rpow hσ₀ hσ₁ hC hv (hp.2.trans hBC))
      calc
        D * (φ v / v) ≤ K v * (φ v / v) := mul_le_mul_of_nonneg_right hK' (div_nonneg (hφ₀ v) hv.le)
        _ = H v := by simp only [H, div_eq_mul_inv]; ring
    · simp [H, hφs v hp]
  have hNorm (P : ℝ) : P ≤ ‖(P : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
  change D * _ ≤ _
  unfold exceptionalPoincareTransform
  simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_div]
  change _ ≤ ‖∫ u in Ioi (0 : ℝ), (H u : ℂ)‖
  have hReal : (∫ u in Ioi (0 : ℝ), (H u : ℂ)) = Complex.ofReal (∫ u in Ioi (0 : ℝ), H u) :=
    integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioi (0 : ℝ))) (f := H)
  rw [hReal]
  exact hLE.trans (hNorm _)

def exceptionalPoincareHat (A u : ℝ) : ℝ := max 0 (min (u / A - 1) (2 - u / A))

theorem exceptionalPoincareHat_continuous (A : ℝ) : Continuous (exceptionalPoincareHat A) :=
  continuous_const.max ((continuous_id.div_const A).sub continuous_const |>.min
    (continuous_const.sub (continuous_id.div_const A)))

theorem exceptionalPoincareHat_nonneg (A u : ℝ) : 0 ≤ exceptionalPoincareHat A u := le_max_left _ _

private theorem exceptionalPoincareHat_le_one (A u : ℝ) : exceptionalPoincareHat A u ≤ 1 := by
  apply max_le zero_le_one
  rcases le_total (u / A) 2 with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

theorem exceptionalPoincareHat_support {A : ℝ} (hA : 0 < A) :
    ∀ u ∉ Icc A (2 * A), exceptionalPoincareHat A u = 0 := by
  intro u hu
  apply max_eq_left
  by_cases h : A ≤ u
  · have hu' : 2 * A < u := lt_of_not_ge fun h' => hu ⟨h, h'⟩
    have hd := (lt_div_iff₀ hA).mpr hu'
    exact (min_le_right _ _).trans (by linarith)
  · have hd := (div_lt_one hA).mpr (lt_of_not_ge h)
    exact (min_le_left _ _).trans (by linarith)

private theorem exceptionalPoincareHat_quarter {A u : ℝ} (hA : 0 < A)
    (hu : u ∈ Icc (5 * A / 4) (7 * A / 4)) : 1 / 4 ≤ exceptionalPoincareHat A u := by
  apply le_trans _ (le_max_right _ _)
  have h₁ : (5 / 4 : ℝ) ≤ u / A := (le_div_iff₀ hA).mpr (by linarith [hu.1])
  have h₂ : u / A ≤ (7 / 4 : ℝ) := (div_le_iff₀ hA).mpr (by linarith [hu.2])
  exact le_min (by linarith) (by linarith)

theorem exceptionalPoincareHat_mass_lower {A : ℝ} (hA : 0 < A) :
    (1 / 16 : ℝ) ≤ ∫ u in Ioi (0 : ℝ), exceptionalPoincareHat A u / u := by
  let D := Icc (5 * A / 4) (7 * A / 4)
  let L (u : ℝ) := exceptionalPoincareHat A u / u
  have hL : IntegrableOn L (Ioi 0) := integrableOn_Ioi_of_continuousOn_supported_Icc (A := A) (B := 2 * A)
    ((exceptionalPoincareHat_continuous A).continuousOn.div continuous_id.continuousOn (fun _ hu => (hA.trans_le hu.1).ne'))
    (fun u hu => by simp [L, exceptionalPoincareHat_support hA u hu])
  have hD : D ⊆ Ioi 0 := fun _ hu => lt_of_lt_of_le (by positivity) hu.1
  have hConst : (∫ _ in D, (1 / (8 * A) : ℝ)) = 1 / 16 := by
    rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.toReal_ofReal]
    · simp only [smul_eq_mul]
      field_simp
      ring
    · linarith
  rw [← hConst]
  apply (integral_mono_ae (integrable_const _) (hL.mono_set hD) ?_).trans
    (setIntegral_mono_set hL ?_ (Eventually.of_forall fun _ hu => hD hu))
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc (a := 5 * A / 4) (b := 7 * A / 4))] with u hu
    have hu₀ : 0 < u := hD hu
    have h₁ : (1 / (8 * A) : ℝ) ≤ (1 / 4) / u := by
      apply (div_le_div_iff₀ (by positivity : 0 < 8 * A) hu₀).mpr
      linarith [hu.2]
    exact h₁.trans (div_le_div_of_nonneg_right (exceptionalPoincareHat_quarter hA hu) hu₀.le)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact div_nonneg (exceptionalPoincareHat_nonneg A u) hu.le

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R15SpecCuspSelbergQuarterBound

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Mass

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace Topology

noncomputable section

private theorem fixedModeProfile_hat_eq {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) :
    fixedModeProfile n (fun t => (Real.sqrt t * exceptionalPoincareHat 1 t : ℝ)) =
      scaledPoincareProfile c (fun t => (exceptionalPoincareHat (c / (n : ℝ)) t : ℂ)) := by
  funext y
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (Real.sqrt (n : ℝ)) ≠ 0 := (Real.sqrt_pos.2 hn').ne'
  have hEq : c * y / (c / (n : ℝ)) = (n : ℝ) * y := by field_simp [hc.ne', hn'.ne']
  simp only [fixedModeProfile, scaledPoincareProfile, Complex.real_smul, ← Complex.ofReal_mul,
    Real.sqrt_mul hn'.le, exceptionalPoincareHat, hEq, div_one]
  simp only [mul_assoc]
  rw [← mul_assoc (Real.sqrt (n : ℝ))⁻¹ (Real.sqrt (n : ℝ)), inv_mul_cancel₀ hN, one_mul]

private def selbergHatProfile (t : ℝ) : ℂ := (Real.sqrt t * exceptionalPoincareHat 1 t : ℝ)

private theorem continuous_selbergHatProfile : Continuous selbergHatProfile :=
  Complex.continuous_ofReal.comp (Real.continuous_sqrt.mul (exceptionalPoincareHat_continuous 1))

private theorem selbergHatProfile_support : ∀ t ∉ Icc (1 : ℝ) 2, selbergHatProfile t = 0 := by
  intro t ht
  simp [selbergHatProfile, exceptionalPoincareHat_support zero_lt_one t (by simpa only [mul_one] using ht)]

private theorem exists_fixedMode_exceptional_pair_lower {N : ℕ} [NeZero N]
    {u : cuspMassSubmodule N} {e : ℂ} (f : CuspMaassRepresentative N e u)
    {m : ℤ} (hm : m ≠ 0) {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    {ρ : ℂ} (hρ : ρ ≠ 0)
    (hMode : ∀ y, 0 < y → orbitFourier (fun x => f.value (upperFromCoordinates (x, y))) m =
      ρ * (exceptionalMaassWhittaker σ (2 * Real.pi * |(m : ℝ)|) y : ℂ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ∀ hn : 0 < n,
      K * (n : ℝ) ^ σ ≤ ‖⟪(u : cuspDomainLp N), fixedModePoincareLp N m n hn
        continuous_selbergHatProfile zero_lt_one selbergHatProfile_support⟫_ℂ‖ := by
  let c := 2 * Real.pi * |(m : ℝ)|
  have hc : 0 < c := mul_pos (by positivity) (abs_pos.mpr (by exact_mod_cast hm))
  let B := max 1 (2 * c)
  have hB : 1 ≤ B := le_max_left _ _
  let D := (Real.exp (-(B * Real.exp 1)) / 2) * (2 * c) ^ (-σ)
  let K := ‖ρ‖ * D / 16
  have hD : 0 < D := by dsimp only [D]; positivity
  have hK : 0 < K := div_pos (mul_pos (norm_pos_iff.mpr hρ) hD) (by norm_num)
  refine ⟨K, hK, fun n hn => ?_⟩
  let A := c / (n : ℝ)
  let φ := exceptionalPoincareHat A
  let Φ (x : ℝ) : ℂ := (φ x : ℝ)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hA : 0 < A := div_pos hc hn'
  have hOne : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hBa : 2 * A ≤ B := (mul_le_mul_of_nonneg_left (div_le_self hc.le hOne) zero_le_two).trans (le_max_right _ _)
  have hY : 0 < 1 / (n : ℝ) := by positivity
  have hYA : c * (1 / (n : ℝ)) ≤ A := by dsimp only [A]; rw [mul_one_div]
  have hΦ : Continuous Φ := Complex.continuous_ofReal.comp (exceptionalPoincareHat_continuous A)
  have hSΦ : ∀ x ∉ Icc A (2 * A), Φ x = 0 := fun x hx => by
    simp only [Φ, φ, exceptionalPoincareHat_support hA x hx, Complex.ofReal_zero]
  have hPair := f.scaledPoincarePair_exceptional hm hMode hΦ hY hYA hSΦ
  let V := scaledPoincareProfile c Φ
  let hV := memLp_cuspPoincareSeries N m (continuous_scaledPoincareProfile c hΦ) hY
    (scaledPoincareProfile_support hc hYA hSΦ)
  let P := fixedModePoincareLp N m n hn continuous_selbergHatProfile zero_lt_one selbergHatProfile_support
  have hVeq : fixedModeProfile n selbergHatProfile = V := fixedModeProfile_hat_eq hn hc
  let hP := memLp_cuspPoincareSeries N m (continuous_fixedModeProfile n continuous_selbergHatProfile) hY
    (fixedModeProfile_support hn selbergHatProfile_support)
  have hP' : P = hV.toLp (cuspPoincareSeries N m V) := by
    apply Lp.ext
    filter_upwards [hP.coeFn_toLp, hV.coeFn_toLp] with z hz hz'
    change P z = cuspPoincareSeries N m (fixedModeProfile n selbergHatProfile) z at hz
    rw [hz, hz', hVeq]
  have hPair' : ⟪(u : cuspDomainLp N), P⟫_ℂ = star ρ * exceptionalPoincareTransform σ Φ := by
    rw [hP']
    exact hPair
  have hBessel := exceptionalPoincareTransform_lower hA hBa hB hσ₀ hσ₁
    (exceptionalPoincareHat_continuous A) (exceptionalPoincareHat_nonneg A)
    (exceptionalPoincareHat_support hA)
  have hScale : (2 * A) ^ (-σ) = (2 * c) ^ (-σ) * (n : ℝ) ^ σ := by
    dsimp only [A]
    rw [← mul_div_assoc, Real.div_rpow (by positivity) hn'.le, Real.rpow_neg hn'.le, div_inv_eq_mul]
  have hLower : D * (n : ℝ) ^ σ / 16 ≤ ‖exceptionalPoincareTransform σ Φ‖ := by
    refine le_trans ?_ hBessel
    have hMass := exceptionalPoincareHat_mass_lower hA
    rw [hScale, ← mul_assoc]
    rw [show D * (n : ℝ) ^ σ / 16 = (D * (n : ℝ) ^ σ) * (1 / 16) by ring]
    exact mul_le_mul_of_nonneg_left hMass (by positivity)
  change K * (n : ℝ) ^ σ ≤ ‖⟪(u : cuspDomainLp N), P⟫_ℂ‖
  rw [hPair', norm_mul, norm_star]
  calc
    _ = ‖ρ‖ * (D * (n : ℝ) ^ σ / 16) := by dsimp only [K]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hLower (norm_nonneg _)

theorem le_of_nat_rpow_bound {s t D : ℝ}
    (h : ∀ n : ℕ, 0 < n → (n : ℝ) ^ s ≤ D * (n : ℝ) ^ t) : s ≤ t := by
  by_contra! ht
  have hE : 0 < s - t := sub_pos.mpr ht
  have hInf : Tendsto (fun n : ℕ => (n : ℝ) ^ (s - t)) atTop atTop :=
    (tendsto_rpow_atTop hE).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hDn, hn⟩ := ((hInf.eventually (eventually_gt_atTop D)).and (eventually_ge_atTop 1)).exists
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN := h n hn
  rw [Real.rpow_sub hn'] at hDn
  exact (not_lt_of_ge ((div_le_iff₀ (Real.rpow_pos_of_pos hn' t)).mpr hN)) hDn

theorem CuspMaassRepresentative.exceptionalParameter_le_quarter {N : ℕ} [NeZero N]
    {u : cuspMassSubmodule N} (hu : u ≠ 0) {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (f : CuspMaassRepresentative N (1 / 4 - (σ : ℂ) ^ 2) u) : σ ≤ 1 / 4 := by
  obtain ⟨m, y, hm, hy, hm'⟩ := f.exists_nonzero_orbitFourier hu
  have hσ : |σ| ≤ 1 := by rwa [abs_of_nonneg hσ₀]
  obtain ⟨ρ, hρ⟩ := f.orbitFourier_exceptional hm hσ rfl
  have hρ₀ : ρ ≠ 0 := by
    intro he
    exact hm' (by rw [hρ y hy, he, zero_mul])
  obtain ⟨K, hK, hPair⟩ := exists_fixedMode_exceptional_pair_lower f hm hσ₀ hσ₁ hρ₀ hρ
  by_contra! hSig
  let ε := 2 * σ - 1 / 2
  have he : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨J, hJ⟩ := exists_nat_gt (max 1 ε⁻¹)
  have hJ₀ : 0 < J := by
    have h := (le_max_left 1 ε⁻¹).trans_lt hJ
    exact_mod_cast zero_lt_one.trans h
  have hδ : 1 / (J : ℝ) < ε := by
    rw [one_div, inv_lt_comm₀ (by exact_mod_cast hJ₀) he]
    exact (le_max_right 1 ε⁻¹).trans_lt hJ
  obtain ⟨D, _, hBound⟩ := exists_norm_sq_fixedModePoincareLp_rpow_le J hJ₀
    continuous_selbergHatProfile zero_lt_one (by norm_num) selbergHatProfile_support
  let C := ‖(u : cuspDomainLp N)‖ ^ 2 * D * (m.natAbs : ℝ) ^ (1 / (J : ℝ)) / K ^ 2
  have hExp : 2 * σ ≤ 1 / 2 + 1 / (J : ℝ) := by
    apply le_of_nat_rpow_bound (D := C)
    intro n hn
    let P := fixedModePoincareLp N m n hn continuous_selbergHatProfile zero_lt_one selbergHatProfile_support
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hLow : K * (n : ℝ) ^ σ ≤ ‖(u : cuspDomainLp N)‖ * ‖P‖ :=
      (hPair n hn).trans (norm_inner_le_norm (𝕜 := ℂ) (u : cuspDomainLp N) P)
    have hSq := pow_le_pow_left₀ (by positivity : 0 ≤ K * (n : ℝ) ^ σ) hLow 2
    rw [mul_pow, mul_pow, pow_two ((n : ℝ) ^ σ), ← Real.rpow_add hn', ← two_mul] at hSq
    have hU := mul_le_mul_of_nonneg_left (hBound N m hm n hn) (sq_nonneg ‖(u : cuspDomainLp N)‖)
    have hAll := hSq.trans hU
    apply (mul_le_mul_iff_right₀ (pow_pos hK 2)).mp
    dsimp only [C]
    refine hAll.trans_eq ?_
    field_simp [hK.ne']
  dsimp only [ε] at hδ
  linarith

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassRep

-/
section
open Complex Filter MeasureTheory Set
open scoped ComplexConjugate UpperHalfPlane MatrixGroups Pointwise InnerProductSpace
namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

variable {N : ℕ}

theorem mass_ae (f : smoothCuspidalSpace N) :
    ((smoothCuspidalMass N f:cuspDomainLp N):ℍ → ℂ) =ᵐ[cuspDomainMeasure N] f.val :=
  f.property.memLp.coeFn_toLp

theorem mass_injective : Function.Injective (smoothCuspidalMass N) := by
  intro f g h
  apply Subtype.ext
  apply f.property.basic.eq_of_ae g.property.basic
  have hf := mass_ae f
  rw [h] at hf
  exact hf.symm.trans (mass_ae g)

variable [NeZero N] {w : ℂ} (hw : w ≠ 0)

def point (v : cuspResolventEigenspace N w) : CuspMaassRepresentative N (w⁻¹-1) v.val :=
  Classical.choice (cuspResolventMaass_representative N hw v)

theorem point_mass (v : cuspResolventEigenspace N w) :
    smoothCuspidalMass N ⟨(point hw v).value,(point hw v).smooth⟩ = v.val := by
  apply Subtype.ext
  apply Lp.ext
  exact (mass_ae _).trans (point hw v).ae_eq_domain.symm

def liftPoint : cuspResolventEigenspace N w →ₗ[ℂ] smoothCuspidalSpace N where
  toFun v := ⟨(point hw v).value,(point hw v).smooth⟩
  map_add' v u := mass_injective (by rw [map_add,point_mass,point_mass,point_mass];rfl)
  map_smul' c v := mass_injective (by rw [map_smul,point_mass,point_mass];rfl)

theorem lift_mass (v : cuspResolventEigenspace N w) :
    smoothCuspidalMass N (liftPoint hw v) = v.val := point_mass hw v

def physical : cuspResolventEigenspace N w →ₗ[ℂ] (ℍ → ℂ) :=
  (smoothCuspidalSpace N).subtype.comp (liftPoint hw)

theorem physical_inj : Function.Injective (physical (N:=N) hw) := by
  intro v u h
  have he : liftPoint hw v = liftPoint hw u := Subtype.ext h
  exact Subtype.ext (by rw [← lift_mass hw v,← lift_mass hw u,he])

theorem physical_closed : IsClosed (LinearMap.range (physical (N:=N) hw) : Set (ℍ → ℂ)) := by
  let : FiniteDimensional ℂ (cuspResolventEigenspace N w) :=
    cuspResolventEigenspace_finiteDimensional N hw
  let : FiniteDimensional ℂ (LinearMap.range (physical (N:=N) hw)) :=
    Module.Finite.of_surjective (physical (N:=N) hw).rangeRestrict (by
      rintro ⟨f,v,rfl⟩
      exact ⟨v,rfl⟩)
  exact (LinearMap.range _).isClosed_of_finiteDimensional

theorem physical_inner {w' : ℂ} (hw' : w' ≠ 0)
    (v : cuspResolventEigenspace N w) (u : cuspResolventEigenspace N w') :
    (∫ z, conj (physical hw v z) * physical hw' u z ∂cuspDomainMeasure N) =
      ⟪v.val,u.val⟫_ℂ := by
  rw [← lift_mass hw v,← lift_mass hw' u]
  simp_rw [mul_comm (conj _)]
  exact (cuspMass_inner_eq_integral (liftPoint hw' u).property.memLp
    (liftPoint hw v).property.memLp).symm

theorem radial_lift (v : cuspResolventEigenspace N w)
    (k : ℝ → ℝ) (hk : ContDiff ℝ 3 k) {r : ℝ} (hr : 0 ≤ r)
    (hCut : ∀ t > Real.cosh r, k t = 0) :
    physical hw (cuspResolventRadial N w k hk hr hCut v) =
      cuspRadialSmoothing (fun t => (k t:ℂ)) (physical hw v) := by
  suffices liftPoint hw (cuspResolventRadial N w k hk hr hCut v) =
      smoothCuspidalRadial N (liftPoint hw v) k (hk.of_le (by norm_num)) hr hCut from
    congrArg Subtype.val this
  apply mass_injective
  rw [lift_mass,← smoothCuspidalRadialMass_apply_core,lift_mass]
  rfl

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCriterion

-/
section
open Complex Filter MeasureTheory Set
open scoped ComplexConjugate UpperHalfPlane MatrixGroups Pointwise InnerProductSpace Topology
namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

theorem Basic.smooth {N : ℕ} [NeZero N] {f : ℍ → ℂ} (hf : Basic N f)
    (k dk : ℝ → ℝ) (hk : ∀ t, HasDerivAt k (dk t) t) (hdk : Continuous dk)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) :
    SmoothCuspidal N (cuspRadialSmoothing (fun t => (k t : ℂ)) f) := by
  have hkC : Continuous k := continuous_iff_continuousAt.mpr fun t => (hk t).continuousAt
  have hC : Continuous (fun t => (k t : ℂ)) := Complex.continuous_ofReal.comp hkC
  have hD := hasFDerivAt_cuspRadialSmoothing_full k dk f hk hdk hf.continuous hr hCut
  refine ⟨?_, cuspRadialSmoothing_invariant N _ f hf.invariant, fun z => (hD z).differentiableAt,
    continuous_fderiv_cuspRadialSmoothing k dk f hk hdk hf.continuous hr hCut,
    fun _ _ hy => cuspRadialSmoothing_cuspMean N _ f hC hf.continuous (Real.one_le_cosh r)
      (fun t ht => by simp [hCut t ht]) hf.invariant hf.cuspMean _ hy,
    cuspRadialSmoothing_signed_memLp N k f hkC hf.continuous hr hCut hf.invariant hf.memLp,
    memLp_weightedCuspPartial_radialSmoothing N k dk f hk hdk hf.continuous hr hCut hf.invariant hf.memLp (Or.inl rfl),
    memLp_weightedCuspPartial_radialSmoothing N k dk f hk hdk hf.continuous hr hCut hf.invariant hf.memLp (Or.inr rfl)⟩
  apply continuous_iff_continuousAt.mpr
  intro z
  simpa only [Function.comp_def, UpperHalfPlane.ofComplex_apply] using
    (hD z).continuousAt.comp_of_eq UpperHalfPlane.continuous_coe.continuousAt rfl

def radial (k : ℝ → ℝ) (f : ℍ → ℂ) := cuspRadialSmoothing (fun t => (k t : ℂ)) f

def RadialEqn (w : ℂ) (f : ℍ → ℂ) : Prop :=
  ∀ (k : ℝ → ℝ), ContDiff ℝ 3 k → ∀ r : ℝ, 0 ≤ r → (∀ t > Real.cosh r, k t = 0) →
    radial (cuspRadialPositiveLaplacian k) f = (w⁻¹-1) • radial k f

variable {N : ℕ} [NeZero N] {w : ℂ} (hw : w ≠ 0)

theorem physical_of_mass (f : smoothCuspidalSpace N)
    (hf : smoothCuspidalMass N f ∈ cuspResolventEigenspace N w) :
    f.val ∈ LinearMap.range (physical (N:=N) hw) := by
  let v : cuspResolventEigenspace N w := ⟨_,hf⟩
  exact ⟨v, congrArg Subtype.val (mass_injective (lift_mass hw v) :
    liftPoint hw v = f)⟩

theorem physical_of_smoothing {f : ℍ → ℂ} (hf : Continuous f)
    (hc : ∀ k : ℝ → ℝ, ContDiff ℝ 3 k → ∀ r : ℝ, 0 ≤ r →
      (∀ t > Real.cosh r, k t = 0) → radial k f ∈ LinearMap.range (physical (N:=N) hw)) :
    f ∈ LinearMap.range (physical (N:=N) hw) := by
  let r (j : ℕ) := (1 : ℝ) / ((j : ℝ) + 1)
  have hr : ∀ j, 0 < r j := fun _ => by dsimp [r]; positivity
  have hLim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose k hSmooth hPos hCut hMass using fun j => exists_normalized_cuspRadialKernel (hr j)
  have hL : Tendsto (fun j => radial (k j) f) atTop (𝓝 f) := tendsto_pi_nhds.mpr
    (cuspRadialSmoothing_tendsto k f hf hLim (fun j => (hr j).le)
      (fun j => (hSmooth j).continuous) hPos hCut hMass)
  exact (physical_closed hw).mem_of_tendsto hL
    (Eventually.of_forall fun j => hc _ ((hSmooth j).of_le (by norm_num)) _ (hr j).le (hCut j))

theorem physical_eqn (v : cuspResolventEigenspace N w) :
    RadialEqn w (physical hw v) := by
  intro k hk r hr hCut
  let f := liftPoint hw v
  let h₁ : ContDiff ℝ 1 k := hk.of_le (by norm_num)
  let q := cuspRadialPositiveLaplacian k
  let h₂ := cuspRadialPositiveLaplacian_contDiff_one k hk
  let hCut₂ := cuspRadialPositiveLaplacian_zero k hCut
  suffices smoothCuspidalRadial N f q h₂ hr hCut₂ =
      (w⁻¹-1) • smoothCuspidalRadial N f k h₁ hr hCut from congrArg Subtype.val this
  apply mass_injective
  rw [map_smul,← smoothCuspidalRadialMass_apply_core,← smoothCuspidalRadialMass_apply_core]
  unfold f
  rw [lift_mass]
  exact smoothCuspidalRadialMass_eigenrelation N k hk hr hCut hw (Module.End.mem_eigenspace_iff.mp v.property)

theorem physical_of_eqn (f : smoothCuspidalSpace N) (h : RadialEqn w f.val) :
    f.val ∈ LinearMap.range (physical (N:=N) hw) := by
  apply physical_of_smoothing hw f.property.continuous
  intro k hk r hr hCut
  let h₁ : ContDiff ℝ 1 k := hk.of_le (by norm_num)
  let q := cuspRadialPositiveLaplacian k
  let h₂ := cuspRadialPositiveLaplacian_contDiff_one k hk
  let hCut₂ := cuspRadialPositiveLaplacian_zero k hCut
  let g := smoothCuspidalRadial N f k h₁ hr hCut
  let l := smoothCuspidalRadial N f q h₂ hr hCut₂
  have hl : l = (w⁻¹-1) • g := Subtype.ext (h k hk r hr hCut)
  apply physical_of_mass hw g
  apply Module.End.mem_eigenspace_iff.mpr
  let R := cuspEnergyResolvent (cuspEnergyEmbedding N)
  let B := smoothCuspidalMass N g
  have hp : B = R (B + smoothCuspidalMass N l) := by
    dsimp only [B,l,g]
    rw [← smoothCuspidalRadialMass_apply_core,← smoothCuspidalRadialMass_apply_core]
    exact smoothCuspidalRadialMass_resolvent_factor N k hk hr hCut (smoothCuspidalMass N f)
  rw [hl,map_smul,show B + (w⁻¹-1) • smoothCuspidalMass N g = w⁻¹ • B by
    change B + (w⁻¹-1) • B = _; module,map_smul] at hp
  change R B = w • B
  exact (congrArg (fun x => w • x) hp).trans (smul_inv_smul₀ hw (R B)) |>.symm

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassAction

-/
section
open Finset Matrix MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R13Mass
open BilateralLocal.Petersson
noncomputable section
 
 
theorem dyadicHeckeOnHalfPlane_invariant {N : ℕ} (hN : Odd N) (f : UpperHalfPlane → ℂ)
    (hf : ∀ γ ∈ CongruenceSubgroup.Gamma0 N, ∀ z : UpperHalfPlane, f (γ • z) = f z)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hγ : γ ∈ CongruenceSubgroup.Gamma0 N)
    (z : UpperHalfPlane) :
    dyadicHeckeOnHalfPlane f (γ • z) = dyadicHeckeOnHalfPlane f z := by
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp hγ)
  let a := γ.val 0 0
  let b := γ.val 0 1
  let d := γ.val 1 1
  have hdetγ := γ.property
  rw [Matrix.det_fin_two, hc] at hdetγ
  have hdet : (1 : ℤ) * a * d - (N : ℤ) * b * c = 1 := by
    dsimp only [a, b, d]
    linear_combination hdetγ
  have hmat : dyadicAtkinLehnerMatrix 1 N a b c d = γ.val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [dyadicAtkinLehnerMatrix, a, b, d, hc]
  let W := dyadicAtkinLehnerGL (by decide : (1 : ℤ) ≠ 0) hdet
  have hW : W = Matrix.SpecialLinearGroup.mapGL ℝ γ := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change ((dyadicAtkinLehnerMatrix 1 N a b c d) i j : ℝ) = (γ.val i j : ℝ)
    rw [hmat]
  have hb := dyadicAtkinLehner_hecke_on_halfPlane (r := 1) (s := N) (by decide : Odd (1 : ℕ))
    hN (by decide : (1 : ℕ) ≠ 0) hdet f (by simpa only [one_mul] using hf) z
  change dyadicHeckeOnHalfPlane f (W • z) = dyadicHeckeOnHalfPlane (fun w => f (W • w)) z at hb
  rw [hW] at hb
  change dyadicHeckeOnHalfPlane f (γ • z) = dyadicHeckeOnHalfPlane (fun w => f (γ • w)) z at hb
  rwa [show (fun w => f (γ • w)) = f from funext (hf γ hγ)] at hb

theorem Basic.Tinv {N : ℕ} {f : ℍ → ℂ} (hf : Basic N f) (hN : Odd N) :
    ∀ γ : Gamma0Perm N, ∀ z : ℍ, dyadicHeckeOnHalfPlane f (γ • z) = dyadicHeckeOnHalfPlane f z := by
  intro γ z
  obtain ⟨g,rfl⟩ := gamma0PermHom_surjective N γ
  exact dyadicHeckeOnHalfPlane_invariant hN f
    (fun a ha => hf.invariant (gamma0PermHom N ⟨a,ha⟩)) g g.property z

theorem Basic.Winv {r s : ℕ} {a b c d : ℤ} {f : ℍ → ℂ} (hf : Basic (r*s) f)
    (hr : (r:ℤ) ≠ 0) (hw : (r:ℤ)*a*d-(s:ℤ)*b*c=1) :
    ∀ γ : Gamma0Perm (r*s), ∀ z : ℍ, f (dyadicAtkinLehnerGL hr hw • (γ • z)) =
      f (dyadicAtkinLehnerGL hr hw • z) := by
  intro γ z
  obtain ⟨g,rfl⟩ := gamma0PermHom_surjective (r*s) γ
  exact dyadicAtkinLehner_preserves_Gamma0 (by exact_mod_cast hr) hw f
    (fun a ha => hf.invariant (gamma0PermHom _ ⟨a,ha⟩)) g g.property z

theorem memLp_atkinLehner_pullback {r s : ℕ} {a b c d : ℤ} (hr : r ≠ 0)
    (had : (r : ℤ) * a * d - (s : ℤ) * b * c = 1) {F : ℍ → ℂ} (hMeas : Measurable F)
    (hInv : ∀ (g : Gamma0Perm (r * s)) z, F (g • z) = F z) (hF : MemLp F 2 (cuspDomainMeasure (r * s))) :
    let W := dyadicAtkinLehnerGL (by exact_mod_cast hr) had
    MemLp (fun z => F (W • z)) 2 (cuspDomainMeasure (r * s)) := by
  let W := dyadicAtkinLehnerGL (by exact_mod_cast hr) had
  have hE : IntegrableOn (fun z => ‖F z‖ ^ 2) (gamma0FundamentalDomain (r * s)) volume :=
    hF.integrable_norm_pow (by norm_num)
  have hE' := ((gamma0_isFundamentalDomain (r * s)).integrableOn_iff
    (atkin_isFundamentalDomain (by exact_mod_cast hr) had) (fun g z => by rw [hInv g z])).mp hE
  have hE'' := ((measurePreserving_smul W (volume : Measure ℍ)).integrableOn_image
    (measurableEmbedding_const_smul W)).mp hE'
  exact (memLp_two_iff_integrable_sq_norm (hMeas.comp (measurable_const_smul W)).aestronglyMeasurable).mpr hE''
theorem dyadicHeckeOnHalfPlane_measurable {f : ℍ → ℂ} (hf : Measurable f) :
    Measurable (dyadicHeckeOnHalfPlane f) := by
  unfold dyadicHeckeOnHalfPlane
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ => hf.comp (measurable_const_smul _))

 
 
theorem dyadicHeckeOnHalfPlane_L2_bound {N : ℕ} (u : ℤ) (hN : (N : ℤ) = 2 * u + 1)
    {f : ℍ → ℂ} (hfMeas : Measurable f)
    (hf : ∀ γ : Gamma0Perm N, ∀ z : ℍ, f (γ • z) = f z)
    (hfLp : MemLp f 2 (cuspDomainMeasure N)) :
    MemLp (dyadicHeckeOnHalfPlane f) 2 (cuspDomainMeasure N) ∧
      (∫ z in gamma0FundamentalDomain N, ‖dyadicHeckeOnHalfPlane f z‖ ^ 2) ≤
        (9 / 2 : ℝ) * ∫ z in gamma0FundamentalDomain N, ‖f z‖ ^ 2 := by
  let D := gamma0FundamentalDomain N
  let S := gamma0FundamentalDomain (2 * N)
  let A := dyadicHeckeGL 0
  let L := heckeTwoPermEvenLower N
  let r (i : Fin 3) := gamma0PermHom N (heckeTwoRightRep u hN i)
  let F (z : ℍ) : ℂ := (‖f z‖ ^ 2 : ℝ)
  let R (z : ℍ) := ∑ i : Fin 3, ‖f (dyadicHeckeGL i • z)‖ ^ 2
  let c : ℝ := (Real.sqrt 2)⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hF (γ : Gamma0Perm N) (z : ℍ) : F (γ • z) = F z := by dsimp only [F]; rw [hf]
  have hFD : IntegrableOn F D := by
    have h := (memLp_two_iff_integrable_sq_norm hfLp.aestronglyMeasurable).mp hfLp
    apply h.mono' (Complex.continuous_ofReal.measurable.comp (hfMeas.norm.pow_const 2)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => by
      change ‖((‖f z‖ ^ 2 : ℝ) : ℂ)‖ ≤ ‖f z‖ ^ 2
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hI : IntegrableOn (fun z => F (A • z)) S :=
    heckeTwo_integrableOn_dilate_levelTwo u hN F hF (heckeTwo_integrableOn_levelTwo u hN F hF hFD)
  have hFA (a : L) (z : ℍ) : F (A • (a • z)) = F (A • z) :=
    heckeTwo_dilate_levelTwo_invariant F hF (heckeTwoFaithful_levelEquiv u hN a) z
  have hSum := (poincare_unfold_integrable_integral (gamma0_isFundamentalDomain N) L
    (heckeTwoFaithful_fundamentalDomain u hN) r (heckeTwoFaithful_rightRep_bijective u hN)
    (fun z => F (A • z)) (fun _ => (1 : ℂ)) hFA (fun _ _ => rfl)
    (by simpa only [star_one, mul_one] using! hI)).1
  have hTF : IntegrableOn (dyadicHeckeOnHalfPlane F) D := by
    rw [show dyadicHeckeOnHalfPlane F =
      (fun z => ((↑(Real.sqrt 2) : ℂ)⁻¹) * ∑ i : Fin 3, F (A • (r i • z))) from
      funext (dyadicHeckeOnHalfPlane_eq_levelTwo_transversal u hN F hF)]
    change Integrable _ ((volume : Measure ℍ).restrict (gamma0FundamentalDomain N))
    simpa only [tsum_fintype, star_one, mul_one] using! hSum.const_mul ((↑(Real.sqrt 2) : ℂ)⁻¹)
  have htF (z : ℍ) : dyadicHeckeOnHalfPlane F z = ((c * R z : ℝ) : ℂ) := by
    unfold dyadicHeckeOnHalfPlane
    push_cast [c, R, F]
    rfl
  have hnormTF (z : ℍ) : ‖dyadicHeckeOnHalfPlane F z‖ = c * R z := by
    rw [htF, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact mul_nonneg hc.le (sum_nonneg fun _ _ => sq_nonneg _)
  have hMass := dyadicHeckeOnHalfPlane_pair_selfAdjoint u hN F (fun _ => 1) hF
    (fun _ _ => rfl) (by simpa only [star_one, mul_one] using! hI)
  have htOne (z : ℍ) : dyadicHeckeOnHalfPlane (fun _ => 1) z = ((3 * c : ℝ) : ℂ) := by
    unfold dyadicHeckeOnHalfPlane
    simp [c, Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hMassR :
      (∫ z in D, ‖dyadicHeckeOnHalfPlane F z‖) = (3 * c) * ∫ z in D, ‖f z‖ ^ 2 := by
    simp_rw [star_one, mul_one, htF, htOne, Complex.star_def, Complex.conj_ofReal] at hMass
    change (∫ z in D, ((c * R z : ℝ) : ℂ)) =
      ∫ z in D, ((‖f z‖ ^ 2 : ℝ) : ℂ) * ((3 * c : ℝ) : ℂ) at hMass
    simp_rw [← Complex.ofReal_mul, integral_complex_ofReal] at hMass
    have hR : (∫ z in D, c * R z) = ∫ z in D, ‖f z‖ ^ 2 * (3 * c) := by exact_mod_cast hMass
    rw [show (fun z => ‖dyadicHeckeOnHalfPlane F z‖) = (fun z => c * R z) from funext hnormTF,
      hR, integral_mul_const, mul_comm]
  have hpoint (z : ℍ) : ‖dyadicHeckeOnHalfPlane f z‖ ^ 2 ≤
      (3 * c) * ‖dyadicHeckeOnHalfPlane F z‖ := by
    let a (i : Fin 3) := f (dyadicHeckeGL i • z)
    have hC := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 3)) (fun _ => (1 : ℝ))
      (fun i => ‖a i‖)
    have hC' : (∑ i : Fin 3, ‖a i‖) ^ 2 ≤ 3 * R z := by
      simpa [R, a, Finset.sum_const, Fintype.card_fin, nsmul_eq_mul] using hC
    have hn : ‖dyadicHeckeOnHalfPlane f z‖ = c * ‖∑ i : Fin 3, a i‖ := by
      simp [dyadicHeckeOnHalfPlane, a, c, norm_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [hn, hnormTF, mul_pow]
    calc
      _ ≤ c ^ 2 * (∑ i : Fin 3, ‖a i‖) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) (sq_nonneg _)
      _ ≤ c ^ 2 * (3 * R z) := mul_le_mul_of_nonneg_left hC' (sq_nonneg _)
      _ = _ := by ring
  have hTFsq : IntegrableOn (fun z => ‖dyadicHeckeOnHalfPlane f z‖ ^ 2) D := by
    apply (hTF.norm.const_mul (3 * c)).mono'
      ((dyadicHeckeOnHalfPlane_measurable hfMeas).norm.pow_const 2).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpoint z
  refine ⟨(memLp_two_iff_integrable_sq_norm (dyadicHeckeOnHalfPlane_measurable hfMeas).aestronglyMeasurable).mpr
    hTFsq, ?_⟩
  change (∫ z in D, ‖dyadicHeckeOnHalfPlane f z‖ ^ 2) ≤ _
  calc
    _ ≤ ∫ z in D, (3 * c) * ‖dyadicHeckeOnHalfPlane F z‖ :=
      integral_mono hTFsq (hTF.norm.const_mul (3 * c)) hpoint
    _ = (3 * c) * ((3 * c) * ∫ z in D, ‖f z‖ ^ 2) := by rw [integral_const_mul, hMassR]
    _ = _ := by
      have hc₂ : c * c = 1 / 2 := by
        dsimp only [c]
        rw [← mul_inv, ← pow_two, Real.sq_sqrt (by norm_num)]
        norm_num
      rw [show 3 * c * (3 * c * ∫ z in D, ‖f z‖ ^ 2) =
        9 * (c * c) * ∫ z in D, ‖f z‖ ^ 2 by ring, hc₂]
      norm_num [D]

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassTransport

-/
section
open Complex Filter MeasureTheory Set
open scoped ComplexConjugate UpperHalfPlane MatrixGroups Pointwise InnerProductSpace Topology
namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

abbrev FunctionOp := Module.End ℝ (ℍ → ℂ)

structure Transports (N : ℕ) (U : FunctionOp) : Prop where
  basic : ∀ f, Basic N f → Basic N (U f)
  commutes : ∀ (k : ℝ → ℝ), ContDiff ℝ 1 k → ∀ r : ℝ, 0 ≤ r → (∀ t > Real.cosh r, k t = 0) →
    ∀ f, Continuous f → radial k (U f) = U (radial k f)

variable {N : ℕ} [NeZero N] {w : ℂ} {U : FunctionOp} (h : Transports N U)
    (hw : w ≠ 0)

include h in
theorem Transports.eqn (v : cuspResolventEigenspace N w) :
    RadialEqn w (U (physical hw v)) := by
  by_cases hv : v.val = 0
  · have hv' : v=0 := Subtype.ext hv
    intro k hk r hr hc
    funext z
    simp [hv',radial,cuspRadialSmoothing]
  obtain ⟨him,_⟩ := cuspEnergyEmbedding_resolvent_eigenvalue_mem_Ioc N hw hv
    (Module.End.mem_eigenspace_iff.mp v.property)
  have hrw : ((w.re⁻¹-1 : ℝ):ℂ) = w⁻¹-1 := by
    rw [Complex.ofReal_sub,Complex.ofReal_inv,Complex.ofReal_one,
      show (w.re:ℂ) = w from Complex.ext rfl (by simpa using him.symm)]
  have hf : Continuous (physical hw v) := (point hw v).smooth.continuous
  intro k hk r hr hc
  rw [h.commutes _ (cuspRadialPositiveLaplacian_contDiff_one k hk) r hr
    (cuspRadialPositiveLaplacian_zero k hc) _ hf,h.commutes k (hk.of_le (by norm_num)) r hr hc _ hf,
    physical_eqn hw v k hk r hr hc,← hrw,Complex.coe_smul,Complex.coe_smul,map_smul]

include h in
theorem Transports.stable (v : cuspResolventEigenspace N w) :
    U (physical hw v) ∈ LinearMap.range (physical (N:=N) hw) := by
  have hf := h.basic (physical hw v) (point hw v).smooth.basic
  apply physical_of_smoothing hw hf.continuous
  intro k hk r hr hc
  let h₁ := hk.of_le (show (1:WithTop ℕ∞) ≤ 3 by norm_num)
  have hs : SmoothCuspidal N (radial k (U (physical hw v))) :=
    hf.smooth k (deriv k) (fun t => (h₁.differentiable one_ne_zero t).hasDerivAt)
      (h₁.continuous_deriv le_rfl) hr hc
  apply physical_of_eqn hw ⟨_,hs⟩
  change RadialEqn w (radial k (U (physical hw v)))
  rw [h.commutes k h₁ r hr hc (physical hw v) (point hw v).smooth.continuous]
  have hval : radial k (physical hw v) = physical hw (cuspResolventRadial N w k hk hr hc v) :=
    (radial_lift hw v k hk hr hc).symm
  rw [hval]
  exact h.eqn hw _

def conjugation : FunctionOp where
  toFun f z := conj (f z)
  map_add' f g := by funext z; simp
  map_smul' c f := by funext z; simp [Complex.real_smul]

omit [NeZero N] in
theorem conj_transports : Transports N conjugation where
  basic f hf := by
    refine ⟨Complex.continuous_conj.comp hf.continuous,fun g z => congrArg conj (hf.invariant g z),?_,?_⟩
    · intro g y hy
      have hp : -(1/2:ℝ) ≤ -(1/2:ℝ) + (N:ℝ) := le_add_of_nonneg_right (by positivity)
      have h0 := hf.cuspMean g y hy
      rw [intervalIntegral.integral_of_le hp] at h0 ⊢
      change ∫ x in Ioc (-(1/2):ℝ) (-(1/2)+(N:ℝ)), conj (f (g • upperFromCoordinates (x,y))) = 0
      rw [integral_conj,h0,map_zero]
    · exact hf.memLp.norm.mono' (Complex.continuous_conj.comp hf.continuous).aestronglyMeasurable
        (ae_of_all _ fun z => (Complex.norm_conj (f z)).le)
  commutes k _ _ _ _ f _ := by
    funext z
    simp only [radial,cuspRadialSmoothing,conjugation,LinearMap.coe_mk,AddHom.coe_mk,
      ← integral_conj,map_mul,Complex.conj_ofReal]

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassOperator

-/
section
open Filter MeasureTheory Set
open scoped ComplexConjugate UpperHalfPlane MatrixGroups Pointwise InnerProductSpace Topology
namespace Goldbach.Dyadic2k.HighModulus.R13Mass
open BilateralLocal.Petersson
noncomputable section

def PreservesReal (U : FunctionOp) : Prop :=
  ∀ f, (∀ z, conj (f z) = f z) → ∀ z, conj (U f z) = U f z

def Hecke : FunctionOp where
  toFun := dyadicHeckeOnHalfPlane
  map_add' f g := by funext z; simp [dyadicHeckeOnHalfPlane,Finset.sum_add_distrib,mul_add]
  map_smul' c f := by
    funext z
    simp [dyadicHeckeOnHalfPlane,Complex.real_smul,← Finset.mul_sum]
    ring

theorem Hecke.real : PreservesReal Hecke := by
  intro f hf z
  simp [Hecke,dyadicHeckeOnHalfPlane,hf]

def pull (g : GL (Fin 2) ℝ) : FunctionOp where
  toFun f z := f (g • z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pull.real (g : GL (Fin 2) ℝ) : PreservesReal (pull g) :=
  fun _ hf _ => hf _

theorem cuspRadialSmoothing_comp_GL_pos (k : ℝ → ℂ) (f : ℍ → ℂ) (g : GL (Fin 2) ℝ)
    (hg : 0 < g.det.val) (z : ℍ) :
    cuspRadialSmoothing k f (g • z) = cuspRadialSmoothing k (fun w => f (g • w)) z := by
  unfold cuspRadialSmoothing
  let F (w : ℍ) := k (cuspRadialArgument (g • z).re (g • z).im w.re w.im) * f w
  change (∫ w : ℍ, F w) = _
  rw [← integral_smul_eq_self F (g := g)]
  apply integral_congr_ae (Eventually.of_forall fun w => ?_)
  change k (cuspRadialArgument (g • z).re (g • z).im (g • w).re (g • w).im) * f (g • w) = _
  rw [cuspRadialArgument_smul g hg z w]

theorem dyadicHeckeOnHalfPlane_commutes_cuspRadialSmoothing {k : ℝ → ℂ} {f : ℍ → ℂ}
    (hk : Continuous k) (hf : Continuous f) {r : ℝ} (hCut : ∀ t > Real.cosh r, k t = 0) (z : ℍ) :
    dyadicHeckeOnHalfPlane (cuspRadialSmoothing k f) z = cuspRadialSmoothing k (dyadicHeckeOnHalfPlane f) z := by
  have hDet (i : Fin 3) : 0 < (dyadicHeckeGL i).det.val := by
    change 0 < ((Int.castRingHom ℝ).mapMatrix (dyadicHeckeMatrix i)).det
    rw [← RingHom.map_det, det_dyadicHeckeMatrix]
    norm_num
  let Q (w : ℍ) := k (cuspRadialArgument z.re z.im w.re w.im)
  have hInt (i : Fin 3) : Integrable (fun w : ℍ => Q w * f (dyadicHeckeGL i • w)) :=
    integrable_cuspRadialSmoothing _ _ hk (hf.comp (continuous_const_smul (dyadicHeckeGL i)))
      (Real.one_le_cosh r) hCut z
  unfold dyadicHeckeOnHalfPlane
  simp_rw [cuspRadialSmoothing_comp_GL_pos k f _ (hDet _), cuspRadialSmoothing]
  change (Real.sqrt 2 : ℂ)⁻¹ * (∑ i : Fin 3, ∫ w : ℍ, Q w * f (dyadicHeckeGL i • w)) =
    ∫ w : ℍ, Q w * ((Real.sqrt 2 : ℂ)⁻¹ * ∑ i : Fin 3, f (dyadicHeckeGL i • w))
  have hIntegrand (w : ℍ) : Q w * ((Real.sqrt 2 : ℂ)⁻¹ * ∑ i : Fin 3, f (dyadicHeckeGL i • w)) =
      (Real.sqrt 2 : ℂ)⁻¹ * ∑ i : Fin 3, Q w * f (dyadicHeckeGL i • w) := by
    rw [mul_left_comm (Q w), Finset.mul_sum]
  simp_rw [hIntegrand]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hInt i]

theorem hecke_commutes (k : ℝ → ℝ) (hk : ContDiff ℝ 1 k) (r : ℝ)
    (_ : 0 ≤ r) (hc : ∀ t > Real.cosh r, k t = 0) (f : ℍ → ℂ) (hf : Continuous f) :
    radial k (Hecke f) = Hecke (radial k f) := by
  funext z
  exact (dyadicHeckeOnHalfPlane_commutes_cuspRadialSmoothing (r:=r)
    (Complex.continuous_ofReal.comp hk.continuous) hf
    (fun t ht => by simp [hc t ht]) z).symm

theorem pull_commutes (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val) (k : ℝ → ℝ)
    (_ : ContDiff ℝ 1 k) (r : ℝ) (_ : 0 ≤ r) (_ : ∀ t > Real.cosh r, k t = 0)
    (f : ℍ → ℂ) (_ : Continuous f) : radial k (pull g f) = pull g (radial k f) :=
  funext fun z => (cuspRadialSmoothing_comp_GL_pos (fun t => (k t:ℂ)) f g hg z).symm

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

