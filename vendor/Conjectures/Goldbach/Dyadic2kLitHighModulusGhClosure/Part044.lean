import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part043


/- Source module R13MassCuspIncompleteEisenstein

-/
section
open Filter MeasureTheory Set
open scoped MatrixGroups Pointwise UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

def gamma0CuspTranslation (N : ℕ) [NeZero N] (a : SL(2, ℤ)) : Gamma0Perm N :=
  let g := a * ModularGroup.T ^ (gamma0CuspWidth N a : ℤ) * a⁻¹
  ⟨modularPerm g, g, (gamma0_conjugate_translation_mem_iff (NeZero.pos N) a _).2 (dvd_refl _), rfl⟩

abbrev gamma0CuspTranslationGroup (N : ℕ) [NeZero N] (a : SL(2, ℤ)) :=
  Subgroup.zpowers (gamma0CuspTranslation N a)

private theorem gamma0CuspTranslation_zpow_coe (N : ℕ) [NeZero N] (a : SL(2, ℤ)) (j : ℤ) :
    ((gamma0CuspTranslation N a ^ j : Gamma0Perm N) : ModularPermGroup) =
      modularPerm (a * ModularGroup.T ^ ((gamma0CuspWidth N a : ℤ) * j) * a⁻¹) := by
  rw [Subgroup.coe_zpow]
  change modularPerm (a * ModularGroup.T ^ (gamma0CuspWidth N a : ℤ) * a⁻¹) ^ j = _
  rw [modularPerm_zpow, zpow_mul]
  have h := map_zpow (MulAut.conj a) (ModularGroup.T ^ (gamma0CuspWidth N a : ℤ)) j
  exact congrArg modularPerm h.symm

theorem gamma0CuspTranslation_coordinate (N : ℕ) [NeZero N] (a : SL(2, ℤ)) (j : ℤ) (z : ℍ) :
    a⁻¹ • (gamma0CuspTranslation N a ^ j • z) =
      ModularGroup.T ^ ((gamma0CuspWidth N a : ℤ) * j) • (a⁻¹ • z) := by
  change a⁻¹ • (((gamma0CuspTranslation N a ^ j : Gamma0Perm N) : ModularPermGroup) • z) = _
  rw [gamma0CuspTranslation_zpow_coe, modularPerm_smul, mul_smul, mul_smul, inv_smul_smul]

def gamma0CuspFullStrip (N : ℕ) (a : SL(2, ℤ)) : Set ℍ :=
  (fun z : ℍ => a⁻¹ • z) ⁻¹' cuspWidthStrip N a 0

theorem gamma0CuspFullStrip_measurable (N : ℕ) (a : SL(2, ℤ)) :
    MeasurableSet (gamma0CuspFullStrip N a) := by
  change MeasurableSet ((fun z : ℍ => modularPerm a⁻¹ • z) ⁻¹' cuspWidthStrip N a 0)
  apply measurable_const_smul (modularPerm a⁻¹)
  exact (isOpen_lt continuous_const UpperHalfPlane.continuous_im).measurableSet.inter
    (UpperHalfPlane.continuous_re.measurable measurableSet_Ico)

theorem gamma0CuspFullStrip_existsUnique (N : ℕ) [NeZero N] (a : SL(2, ℤ)) (z : ℍ) :
    ∃! g : gamma0CuspTranslationGroup N a, g • z ∈ gamma0CuspFullStrip N a := by
  obtain ⟨k, ⟨⟨j, rfl⟩, hk⟩, hu⟩ := cuspWidthStrip_exists_unique_translation (NeZero.pos N) a
    (show a⁻¹ • z ∈ cuspHoroball 0 from (a⁻¹ • z).im_pos)
  let G : gamma0CuspTranslationGroup N a :=
    ⟨gamma0CuspTranslation N a ^ j, Subgroup.zpow_mem_zpowers _ _⟩
  refine ⟨G, ?_, ?_⟩
  · change a⁻¹ • (gamma0CuspTranslation N a ^ j • z) ∈ cuspWidthStrip N a 0
    rwa [gamma0CuspTranslation_coordinate]
  · intro h hh
    obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.mp h.property
    change a⁻¹ • ((h : Gamma0Perm N) • z) ∈ cuspWidthStrip N a 0 at hh
    rw [← hl, gamma0CuspTranslation_coordinate] at hh
    have he := hu ((gamma0CuspWidth N a : ℤ) * l) ⟨dvd_mul_right _ _, hh⟩
    apply Subtype.ext
    apply Subtype.ext
    change ((h : Gamma0Perm N) : ModularPermGroup) =
      ((gamma0CuspTranslation N a ^ j : Gamma0Perm N) : ModularPermGroup)
    rw [← hl, gamma0CuspTranslation_zpow_coe, gamma0CuspTranslation_zpow_coe, he]

theorem gamma0CuspFullStrip_isFundamentalDomain (N : ℕ) [NeZero N] (a : SL(2, ℤ)) :
    IsFundamentalDomain (gamma0CuspTranslationGroup N a) (gamma0CuspFullStrip N a) volume :=
  IsFundamentalDomain.mk' (gamma0CuspFullStrip_measurable N a).nullMeasurableSet
    (gamma0CuspFullStrip_existsUnique N a)

def cuspHeightSeed (a : SL(2, ℤ)) (V : ℝ → ℂ) (z : ℍ) : ℂ :=
  V ((a⁻¹ • z).im)

theorem cuspHeightSeed_invariant (N : ℕ) [NeZero N] (a : SL(2, ℤ)) (V : ℝ → ℂ)
    (g : gamma0CuspTranslationGroup N a) (z : ℍ) :
    cuspHeightSeed a V (g • z) = cuspHeightSeed a V z := by
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp g.property
  change V ((a⁻¹ • ((g : Gamma0Perm N) • z)).im) = _
  rw [← hj, gamma0CuspTranslation_coordinate, ModularGroup.im_T_zpow_smul]
  rfl

def incompleteEisensteinAtCusp (N : ℕ) [NeZero N] (a : SL(2, ℤ)) (V : ℝ → ℂ) (z : ℍ) : ℂ :=
  ∑' i : Quotient (QuotientGroup.rightRel (gamma0CuspTranslationGroup N a)),
    cuspHeightSeed a V (rightCosetRep (gamma0CuspTranslationGroup N a) i • z)

theorem incompleteEisensteinAtCusp_invariant (N : ℕ) [NeZero N] (a : SL(2, ℤ)) (V : ℝ → ℂ)
    (g : Gamma0Perm N) (z : ℍ) :
    incompleteEisensteinAtCusp N a V (g • z) = incompleteEisensteinAtCusp N a V z :=
  poincare_series_invariant _ _ (cuspHeightSeed_invariant N a V) g z

theorem incompleteEisensteinAtCusp_unfold (N : ℕ) [NeZero N] (a : SL(2, ℤ)) (V : ℝ → ℂ)
    (f : ℍ → ℂ) (hf : ∀ (g : Gamma0Perm N) z, f (g • z) = f z)
    (h : IntegrableOn (fun z => cuspHeightSeed a V z * star (f z)) (gamma0CuspFullStrip N a) volume) :
    (∫ z in gamma0FundamentalDomain N, incompleteEisensteinAtCusp N a V z * star (f z)) =
      ∫ z in gamma0CuspFullStrip N a, cuspHeightSeed a V z * star (f z) :=
  poincare_unfold (gamma0_isFundamentalDomain N) (gamma0CuspTranslationGroup N a)
    (gamma0CuspFullStrip_isFundamentalDomain N a) _ (rightCosetRep_bijective _) _ f
    (cuspHeightSeed_invariant N a V) hf h

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspIncompleteEisensteinL2

-/
section
open Filter MeasureTheory Set
open scoped MatrixGroups Pointwise Topology UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

theorem finite_modularPerm_compact_intersections {K L : Set ℍ} (hK : IsCompact K) (hL : IsCompact L) :
    {g : ModularPermGroup | ((fun z : ℍ => g • z) '' K ∩ L).Nonempty}.Finite := by
  let lift (g : ModularPermGroup) := Classical.choose (modularPerm_surjective g)
  have hLift (g : ModularPermGroup) : modularPerm (lift g) = g := Classical.choose_spec (modularPerm_surjective g)
  let f (g : ModularPermGroup) : 𝒮ℒ := ⟨Matrix.SpecialLinearGroup.mapGL ℝ (lift g), lift g, rfl⟩
  have hAct (g : ModularPermGroup) (z : ℍ) : f g • z = g • z := by
    change lift g • z = _
    rw [← modularPerm_smul, hLift]
  have hInj : Function.Injective f := by
    intro g h e
    apply Subtype.ext
    apply Equiv.ext
    intro z
    change g • z = h • z
    rw [← hAct, ← hAct, e]
  have h := finite_disjoint_inter_image (Γ := 𝒮ℒ) hK hL
  refine (h.preimage hInj.injOn).subset ?_
  rintro g ⟨z, ⟨⟨p, hp, rfl⟩, hz⟩⟩
  exact ⟨g • p, ⟨⟨p, hp, hAct g p⟩, hz⟩⟩

def cuspBandBox (w a b : ℝ) : Set ℍ := {z : ℍ | z.re ∈ Icc 0 w ∧ z.im ∈ Icc a b}

theorem cuspBandBox_compact (w : ℝ) {a b : ℝ} (ha : 0 < a) : IsCompact (cuspBandBox w a b) := by
  let S : Set (ℝ × ℝ) := Icc 0 w ×ˢ Icc a b
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hC : ContinuousOn upperFromCoordinates S := by
    apply UpperHalfPlane.ofComplex.continuousOn.comp
      (show ContinuousOn (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) S from
        Complex.equivRealProdCLM.symm.continuous.continuousOn)
    intro p hp
    exact ⟨⟨⟨p.1, p.2⟩, ha.trans_le hp.2.1⟩, mem_univ _, rfl⟩
  convert hS.image_of_continuousOn hC using 1
  ext z
  constructor
  · intro hz
    exact ⟨upperCoordinates z, hz, upperFromCoordinates_upperCoordinates z⟩
  · rintro ⟨p, hp, rfl⟩
    rw [upperFromCoordinates, UpperHalfPlane.ofComplex_apply_of_im_pos (ha.trans_le hp.2.1)]
    exact hp

theorem continuous_cuspHeightSeed (a : SL(2, ℤ)) {V : ℝ → ℂ} (hV : Continuous V) :
    Continuous (cuspHeightSeed a V) := by
  change Continuous (fun z : ℍ => V ((modularPerm a⁻¹ • z).im))
  exact hV.comp (UpperHalfPlane.continuous_im.comp (continuous_const_smul _))

theorem mem_translatedBand {N : ℕ} {a : SL(2, ℤ)} {z : ℍ} {u v : ℝ}
    (hz : z ∈ gamma0CuspFullStrip N a) (hy : (a⁻¹ • z).im ∈ Icc u v) :
    z ∈ modularPerm a • cuspBandBox (gamma0CuspWidth N a : ℝ) u v := by
  change a⁻¹ • z ∈ cuspWidthStrip N a 0 at hz
  refine ⟨a⁻¹ • z, ⟨⟨hz.2.1, hz.2.2.le⟩, hy⟩, ?_⟩
  change modularPerm a • (a⁻¹ • z) = z
  rw [modularPerm_smul, smul_inv_smul]

set_option maxHeartbeats 1500000 in
theorem continuous_incompleteEisensteinAtCusp (N : ℕ) [NeZero N] (a : SL(2, ℤ))
    {V : ℝ → ℂ} (hV : Continuous V) {u v : ℝ} (hu : 0 < u) (hSupp : ∀ y ∉ Icc u v, V y = 0) :
    Continuous (incompleteEisensteinAtCusp N a V) := by
  classical
  let H := gamma0CuspTranslationGroup N a
  let L := modularPerm a • cuspBandBox (gamma0CuspWidth N a : ℝ) u v
  have hL : IsCompact L := (cuspBandBox_compact _ hu).image (continuous_const_smul _)
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨K, hK, hKz⟩ := exists_compact_mem_nhds z
  let A : Set (Gamma0Perm N) := {g | ((fun p : ℍ => g • p) '' K ∩ L).Nonempty}
  have hA : A.Finite := by
    apply (finite_modularPerm_compact_intersections hK hL).preimage
    exact Subtype.val_injective.injOn
  let S : Finset (Quotient (QuotientGroup.rightRel H)) := hA.toFinset.image Quotient.mk''
  have hEq (p : ℍ) (hp : p ∈ K) :
      incompleteEisensteinAtCusp N a V p =
        ∑ i ∈ S, cuspHeightSeed a V (rightCosetRep H i • p) := by
    unfold incompleteEisensteinAtCusp
    refine tsum_eq_sum (fun i hi => ?_)
    by_contra hn
    let g := rightCosetRep H i
    obtain ⟨h, hh, _⟩ := gamma0CuspFullStrip_existsUnique N a (g • p)
    have hNonzero : cuspHeightSeed a V (h • (g • p)) ≠ 0 := by
      rwa [cuspHeightSeed_invariant]
    have hy : (a⁻¹ • (h • (g • p))).im ∈ Icc u v := by
      by_contra hm
      exact hNonzero (hSupp _ hm)
    let g' : Gamma0Perm N := h.val * g
    have hg' : g' ∈ A := ⟨g' • p, ⟨⟨p, hp, rfl⟩, by
      change (h.val * g) • p ∈ L
      rw [mul_smul]
      exact mem_translatedBand hh hy⟩⟩
    have hq : (Quotient.mk'' g' : Quotient (QuotientGroup.rightRel H)) = i := by
      have hq' : (Quotient.mk'' g : Quotient (QuotientGroup.rightRel H)) = Quotient.mk'' g' := by
        apply Quotient.sound
        change (QuotientGroup.rightRel H) g g'
        rw [QuotientGroup.rightRel_apply]
        change g' * g⁻¹ ∈ H
        simp only [g', mul_assoc, mul_inv_cancel, mul_one]
        exact h.property
      exact hq'.symm.trans (Quotient.out_eq i)
    exact hi (Finset.mem_image.mpr ⟨g', hA.mem_toFinset.mpr hg', hq⟩)
  refine ((continuous_finsetSum S (fun i _ => (continuous_cuspHeightSeed a hV).comp
    (continuous_const_smul ((rightCosetRep H i : Gamma0Perm N) : ModularPermGroup)))).continuousAt).congr ?_
  filter_upwards [hKz] with p hp
  exact (hEq p hp).symm

theorem cuspHeightSeed_mul_star_integrable (N : ℕ) (a : SL(2, ℤ))
    {V : ℝ → ℂ} {f : ℍ → ℂ} (hV : Continuous V) (hf : Continuous f)
    {u v : ℝ} (hu : 0 < u) (hSupp : ∀ y ∉ Icc u v, V y = 0) :
    IntegrableOn (fun z => cuspHeightSeed a V z * star (f z)) (gamma0CuspFullStrip N a) volume := by
  let K := modularPerm a • cuspBandBox (gamma0CuspWidth N a : ℝ) u v
  let S := gamma0CuspFullStrip N a
  let F (z : ℍ) := cuspHeightSeed a V z * star (f z)
  have hK : IsCompact K := (cuspBandBox_compact _ hu).image (continuous_const_smul _)
  have hC : Continuous F := (continuous_cuspHeightSeed a hV).mul hf.star
  have hCore : IntegrableOn F (S ∩ K) volume :=
    (hC.continuousOn.integrableOn_compact hK).mono_set inter_subset_right
  have hTail : IntegrableOn F (S \ K) volume := by
    refine (integrable_zero ℍ ℂ (volume.restrict (S \ K))).congr ?_
    filter_upwards [ae_restrict_mem ((gamma0CuspFullStrip_measurable N a).diff hK.measurableSet)] with z hz
    have hy : (a⁻¹ • z).im ∉ Icc u v := fun hy => hz.2 (mem_translatedBand hz.1 hy)
    change 0 = V ((a⁻¹ • z).im) * star (f z)
    rw [hSupp _ hy, zero_mul]
  change IntegrableOn F S volume
  simpa using hCore.union hTail

theorem memLp_incompleteEisensteinAtCusp (N : ℕ) [NeZero N] (a : SL(2, ℤ))
    {V : ℝ → ℂ} (hV : Continuous V) {u v : ℝ} (hu : 0 < u) (hSupp : ∀ y ∉ Icc u v, V y = 0) :
    MemLp (incompleteEisensteinAtCusp N a V) 2 ((volume : Measure ℍ).restrict (gamma0FundamentalDomain N)) := by
  let P := incompleteEisensteinAtCusp N a V
  have hC : Continuous P := continuous_incompleteEisensteinAtCusp N a hV hu hSupp
  have hint := cuspHeightSeed_mul_star_integrable N a hV hC hu hSupp
  have h := (poincare_unfold_integrable_integral (gamma0_isFundamentalDomain N) (gamma0CuspTranslationGroup N a)
    (gamma0CuspFullStrip_isFundamentalDomain N a) _ (rightCosetRep_bijective _) _ P
    (cuspHeightSeed_invariant N a V) (incompleteEisensteinAtCusp_invariant N a V) hint).1
  change Integrable (fun z => P z * star (P z)) _ at h
  exact (memLp_two_iff_integrable_sq_norm hC.aestronglyMeasurable).mpr
    (by simpa only [norm_mul, norm_star, pow_two] using h.norm)

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspAutomorphicDense

-/
section
open Filter MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

theorem gamma0FundamentalDomain_isOpen (N : ℕ) : IsOpen (gamma0FundamentalDomain N) := by
  unfold gamma0FundamentalDomain
  exact isOpen_iUnion (fun i => (Homeomorph.smul (rightCosetRep (Gamma0Perm N) i)).isOpenMap _
    ModularGroup.isOpen_fdo)

private theorem continuous_periodizeLevelMass (N : ℕ) {f : ℍ → ℂ} (hf : Continuous f)
    (hK : HasCompactSupport f) (hSupp : Function.support f ⊆ gamma0FundamentalDomain N) :
    Continuous (periodizeLevelMass N f) := by
  classical
  have hFull : (gamma0FundamentalDomain N).indicator f = f := by
    funext z
    by_cases hz : z ∈ gamma0FundamentalDomain N
    · exact indicator_of_mem hz f
    · rw [indicator_of_notMem hz]
      exact (Function.notMem_support.mp fun hm => hz (hSupp hm)).symm
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨K, hCc, hKz⟩ := exists_compact_mem_nhds z
  let T : Set (Gamma0Perm N) := {g | ((fun w : ℍ => g • w) '' K ∩ tsupport f).Nonempty}
  have hT : T.Finite := (finite_modularPerm_compact_intersections hCc hK).preimage Subtype.val_injective.injOn
  have hEq (w : ℍ) (hw : w ∈ K) : periodizeLevelMass N f w = ∑ g ∈ hT.toFinset, f (g • w) := by
    unfold periodizeLevelMass
    rw [hFull]
    refine tsum_eq_sum (fun g hg => ?_)
    by_contra hne
    exact hg (hT.mem_toFinset.mpr ⟨g • w, ⟨⟨w, hw, rfl⟩, subset_tsupport f hne⟩⟩)
  refine (continuous_finsetSum hT.toFinset (fun g _ =>
    hf.comp (continuous_const_smul (g : ModularPermGroup)))).continuousAt.congr ?_
  filter_upwards [hKz] with w hw
  exact (hEq w hw).symm

private theorem exists_continuous_supported_approx {D : Set ℍ} (hD : IsOpen D) {f : ℍ → ℂ}
    (hf : MemLp f 2 (volume.restrict D)) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : ℍ → ℂ, eLpNorm (f - g) 2 (volume.restrict D) ≤ ε ∧ Continuous g ∧
      MemLp g 2 (volume.restrict D) ∧ HasCompactSupport g ∧ Function.support g ⊆ D := by
  let μ := (volume : Measure ℍ).restrict D
  have hp : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  apply hf.induction_dense hp _ _ _ hε
  rotate_left
  · rintro f g ⟨hfC, hfL, hfK, hfD⟩ ⟨hgC, hgL, hgK, hgD⟩
    refine ⟨hfC.add hgC, hfL.add hgL, hfK.add hgK, ?_⟩
    intro z hz
    by_contra hn
    exact hz (by
      change f z + g z = 0
      rw [Function.notMem_support.mp (fun h => hn (hfD h)),
        Function.notMem_support.mp (fun h => hn (hgD h)), zero_add])
  intro c t ht htμ δ hδ
  obtain ⟨η, hη₀, hη⟩ := exists_Lp_half ℂ μ 2 hδ
  obtain ⟨v, hv₀, hv⟩ : ∃ v : ℝ≥0, 0 < v ∧ ∀ s : Set ℍ, μ s ≤ v → NullMeasurableSet s μ →
      eLpNorm (s.indicator fun _ => c) 2 μ ≤ η :=
    exists_eLpNorm_indicator_le hp c hη₀.ne'
  let t' := t ∩ D
  have ht' : MeasurableSet t' := ht.inter hD.measurableSet
  have ht'μ : μ t' < ∞ := (measure_mono inter_subset_left).trans_lt htμ
  obtain ⟨s, hst, hsc, hscl, hμs⟩ := ht'.exists_isCompact_isClosed_sdiff_lt ht'μ.ne
    (ENNReal.coe_pos.2 hv₀).ne'
  have h₁ : eLpNorm ((s.indicator fun _ => c) - t.indicator fun _ => c) 2 μ ≤ η := by
    have hEq : (t.indicator fun _ => c) =ᵐ[μ] (t'.indicator fun _ => c) := by
      filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
      by_cases h : z ∈ t
      · rw [indicator_of_mem h, indicator_of_mem (show z ∈ t' from ⟨h, hz⟩)]
      · rw [indicator_of_notMem h, indicator_of_notMem (fun h' : z ∈ t' => h h'.1)]
    rw [eLpNorm_congr_ae (Filter.EventuallyEq.rfl.sub hEq), ← eLpNorm_neg, neg_sub, ← indicator_sdiff hst]
    exact hv _ hμs.le (ht'.diff hscl.measurableSet).nullMeasurableSet
  obtain ⟨K, hK, hsK, hKD⟩ := exists_compact_between hsc hD (hst.trans inter_subset_right)
  obtain ⟨g, hgC, hgError, _, hgK, hgL⟩ :=
    exists_continuous_eLpNorm_sub_le_of_closed (μ := μ) hp hscl isOpen_interior hsK
      ((measure_mono hst).trans_lt ht'μ).ne c hη₀.ne'
  refine ⟨g, ?_, hgC, hgL, HasCompactSupport.intro hK ?_, hgK.trans (interior_subset.trans hKD)⟩
  · convert (hη _ _ hgError h₁).le using 2
    ext z
    simp
  · intro z hz
    exact Function.notMem_support.mp fun h => hz (interior_subset (hgK h))

theorem exists_continuous_automorphic_approx (N : ℕ) (u : cuspDomainLp N)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ f : ℍ → ℂ, Continuous f ∧ (∀ (g : Gamma0Perm N) z, f (g • z) = f z) ∧
      MemLp f 2 (cuspDomainMeasure N) ∧ eLpNorm ((u : ℍ → ℂ) - f) 2 (cuspDomainMeasure N) ≤ ε := by
  obtain ⟨g, hgError, hgC, hgLp, hgK, hgD⟩ := exists_continuous_supported_approx
    (gamma0FundamentalDomain_isOpen N) (Lp.memLp u) hε
  let f := periodizeLevelMass N g
  have hEq : f =ᵐ[cuspDomainMeasure N] g := periodizeLevelMass_ae_eq N g
  exact ⟨f, continuous_periodizeLevelMass N hgC hgK hgD, periodizeLevelMass_invariant N g,
    (memLp_congr_ae hEq).2 hgLp, (eLpNorm_congr_ae (Filter.EventuallyEq.rfl.sub hEq)).trans_le hgError⟩

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspAmbientRadialApprox

-/
section
open Filter MeasureTheory Set
open scoped ENNReal Topology UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

def ambientRadialLp (N : ℕ) [NeZero N] (k : ℝ → ℝ) (hk : Continuous k) (hk₀ : ∀ t, 0 ≤ k t)
    {R : ℝ} (hR : 1 ≤ R) (hCut : ∀ t > R, k t = 0)
    (hMass : cuspRadialSmoothing (fun t => (k t : ℂ)) (fun _ => 1) UpperHalfPlane.I = 1)
    (u : cuspDomainLp N) : cuspDomainLp N :=
  (cuspRadialSmoothing_ambient_memLp N u k hk hk₀ hR hCut hMass).toLp
    (cuspRadialSmoothing (fun t => (k t : ℂ)) (automorphicMassRepresentative N u))

private theorem ambientRadialLp_rep (N : ℕ) [NeZero N] (k : ℝ → ℝ) (hk : Continuous k) (hk₀ : ∀ t, 0 ≤ k t)
    {R : ℝ} (hR : 1 ≤ R) (hCut : ∀ t > R, k t = 0)
    (hMass : cuspRadialSmoothing (fun t => (k t : ℂ)) (fun _ => 1) UpperHalfPlane.I = 1)
    {f : ℍ → ℂ} (hAut : ∀ (g : Gamma0Perm N) z, f (g • z) = f z) (hLp : MemLp f 2 (cuspDomainMeasure N))
    (hS : MemLp (cuspRadialSmoothing (fun t => (k t : ℂ)) f) 2 (cuspDomainMeasure N)) :
    ambientRadialLp N k hk hk₀ hR hCut hMass (hLp.toLp f) =
      hS.toLp (cuspRadialSmoothing (fun t => (k t : ℂ)) f) := by
  have h := automorphic_ae_eq_of_restrict N (automorphicMassRepresentative_invariant N (hLp.toLp f)) hAut
    ((automorphicMassRepresentative_ae_eq N (hLp.toLp f)).trans hLp.coeFn_toLp)
  apply MemLp.toLp_congr
  exact Eventually.of_forall fun _ => integral_congr_ae (h.mono (fun _ hw => by simp only [hw]))

theorem ambientRadialLp_dist_le (N : ℕ) [NeZero N] (k : ℝ → ℝ) (hk : Continuous k) (hk₀ : ∀ t, 0 ≤ k t)
    {R : ℝ} (hR : 1 ≤ R) (hCut : ∀ t > R, k t = 0)
    (hMass : cuspRadialSmoothing (fun t => (k t : ℂ)) (fun _ => 1) UpperHalfPlane.I = 1)
    (u v : cuspDomainLp N) :
    dist (ambientRadialLp N k hk hk₀ hR hCut hMass u) (ambientRadialLp N k hk hk₀ hR hCut hMass v) ≤ dist u v := by
  let f := automorphicMassRepresentative N u
  let g := automorphicMassRepresentative N v
  let hF := cuspRadialSmoothing_ambient_memLp N u k hk hk₀ hR hCut hMass
  let hG := cuspRadialSmoothing_ambient_memLp N v k hk hk₀ hR hCut hMass
  have hf : Measurable f := automorphicMassRepresentative_measurable N u
  have hg : Measurable g := automorphicMassRepresentative_measurable N v
  have hEq := (automorphicMassRepresentative_ae_eq N u).sub (automorphicMassRepresentative_ae_eq N v)
  have hLp : MemLp (f - g) 2 (cuspDomainMeasure N) :=
    (memLp_congr_ae (hEq.trans (Lp.coeFn_sub u v).symm)).2 (Lp.memLp (u - v))
  have hInv (a : Gamma0Perm N) (z : ℍ) : (f - g) (a • z) = (f - g) z := by
    change f (a • z) - g (a • z) = f z - g z
    dsimp only [f, g]
    rw [automorphicMassRepresentative_invariant N u, automorphicMassRepresentative_invariant N v]
  obtain ⟨hS, hBound⟩ := cuspRadialSmoothing_memLp_norm_le N _ k (hf.sub hg) hInv hLp hk hk₀ hR hCut hMass
  have hDiff := cuspRadialSmoothing_sub_of_local k hk hR hCut hf hg
    (fun _ hK => automorphicMassRepresentative_local_integrable N u hK)
    (fun _ hK => automorphicMassRepresentative_local_integrable N v hK)
  have hLeft : (hS.toLp _) = (ambientRadialLp N k hk hk₀ hR hCut hMass u -
      ambientRadialLp N k hk hk₀ hR hCut hMass v) := by
    change _ = hF.toLp _ - hG.toLp _
    rw [← MemLp.toLp_sub]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun z => congrFun hDiff z)
  have hRight : hLp.toLp (f - g) = u - v := by
    apply Lp.ext
    exact (hLp.coeFn_toLp.trans hEq).trans (Lp.coeFn_sub u v).symm
  rw [dist_eq_norm, dist_eq_norm, ← hLeft, ← hRight]
  exact hBound

private theorem lp_two_norm_sq_integral {f : ℍ → ℂ} {μ : Measure ℍ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ z : ℍ, ‖f z‖ ^ 2 ∂μ := by
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hpos : ∀ᵐ z ∂μ, 0 ≤ ‖f z‖ ^ 2 := Eventually.of_forall (fun z => sq_nonneg ‖f z‖)
  have hEq : ENNReal.ofReal (‖hf.toLp f‖ ^ 2) = ENNReal.ofReal (∫ z : ℍ, ‖f z‖ ^ 2 ∂μ) := by
    rw [ofReal_lp_two_norm_sq_eq_lintegral, ofReal_integral_eq_lintegral_ofReal hi hpos]
    exact lintegral_congr_ae (hf.coeFn_toLp.mono fun z hz => congrArg (fun c : ℂ => ENNReal.ofReal (‖c‖ ^ 2)) hz)
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (integral_nonneg (fun z => sq_nonneg ‖f z‖))]
    using congrArg ENNReal.toReal hEq

set_option maxHeartbeats 1300000 in
theorem ambientRadialLp_tendsto (N : ℕ) [NeZero N] (k : ℕ → ℝ → ℝ) (hk : ∀ j, Continuous (k j))
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hr₀ : ∀ j, 0 ≤ r j)
    (hCut : ∀ j t, t > Real.cosh (r j) → k j t = 0) (hPos : ∀ j t, 0 ≤ k j t)
    (hMass : ∀ j, cuspRadialSmoothing (fun t => (k j t : ℂ)) (fun _ => 1) UpperHalfPlane.I = 1)
    (u : cuspDomainLp N) :
    Tendsto (fun j => ambientRadialLp N (k j) (hk j) (hPos j) (Real.one_le_cosh _) (hCut j) (hMass j) u) atTop (𝓝 u) := by
  let A (j : ℕ) := ambientRadialLp N (k j) (hk j) (hPos j) (Real.one_le_cosh _) (hCut j) (hMass j)
  have hCore {f : ℍ → ℂ} (hf : Continuous f) (hAut : ∀ (g : Gamma0Perm N) z, f (g • z) = f z)
      (hLp : MemLp f 2 (cuspDomainMeasure N)) : Tendsto (fun j => A j (hLp.toLp f)) atTop (𝓝 (hLp.toLp f)) := by
    let S (j : ℕ) := cuspRadialSmoothing (fun t => (k j t : ℂ)) f
    have hSLp (j : ℕ) : MemLp (S j) 2 (cuspDomainMeasure N) :=
      cuspRadialSmoothing_memLp N (k j) f (hk j) hf (hPos j) (Real.one_le_cosh _) (hCut j) (hMass j) hAut hLp
    have hSeq (j : ℕ) : dist (A j (hLp.toLp f)) (hLp.toLp f) ^ 2 =
        ∫ z in gamma0FundamentalDomain N, ‖S j z - f z‖ ^ 2 := by
      have he : A j (hLp.toLp f) = (hSLp j).toLp (S j) :=
        ambientRadialLp_rep N (k j) (hk j) (hPos j) (Real.one_le_cosh _) (hCut j) (hMass j) hAut hLp (hSLp j)
      rw [he, dist_eq_norm, ← MemLp.toLp_sub, lp_two_norm_sq_integral]
      rfl
    have hL := cuspRadialSmoothing_l2_tendsto N k f hf hr hr₀ hk hPos hCut hMass hAut hLp
    have hL' : Tendsto (fun j => dist (A j (hLp.toLp f)) (hLp.toLp f) ^ 2) atTop (𝓝 0) :=
      hL.congr (fun j => (hSeq j).symm)
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq dist_nonneg] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hL'
  have hLip (j : ℕ) (a b : cuspDomainLp N) : dist (A j a) (A j b) ≤ dist a b :=
    ambientRadialLp_dist_le N (k j) (hk j) (hPos j) (Real.one_le_cosh _) (hCut j) (hMass j) a b
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ : (0 : ℝ) < ε / 4 := by positivity
  obtain ⟨f, hf, hAut, hLp, hNear⟩ := exists_continuous_automorphic_approx N u (ENNReal.ofReal_pos.mpr hδ).ne'
  have hEquiv : (Lp.memLp u |>.sub hLp).toLp ((u : ℍ → ℂ) - f) = u - hLp.toLp f := by
    apply Lp.ext
    exact ((Lp.memLp u).sub hLp).coeFn_toLp.trans
      (((Lp.coeFn_sub u (hLp.toLp f)).trans (EventuallyEq.rfl.sub hLp.coeFn_toLp)).symm)
  have hClose : dist u (hLp.toLp f) ≤ ε / 4 := by
    rw [dist_eq_norm, ← hEquiv, Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal hδ.le hNear
  filter_upwards [Metric.tendsto_nhds.mp (hCore hf hAut hLp) (ε / 4) hδ] with j hj
  have hTri := dist_triangle (A j u) (A j (hLp.toLp f)) u
  have hTri' := dist_triangle (A j (hLp.toLp f)) (hLp.toLp f) u
  have hI := hLip j u (hLp.toLp f)
  rw [dist_comm (hLp.toLp f) u] at hTri'
  linarith

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspIncompleteEisensteinMean

-/
section
open Filter MeasureTheory Set
open scoped InnerProductSpace MatrixGroups Pointwise Topology UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

theorem gamma0_cuspWidth_periodic {N : ℕ} [NeZero N] {f : ℍ → ℂ}
    (hf : ∀ (g : Gamma0Perm N) z, f (g • z) = f z) (a : SL(2, ℤ)) {y : ℝ} (hy : 0 < y) :
    Function.Periodic (fun x => f (a • upperFromCoordinates (x, y))) (gamma0CuspWidth N a : ℝ) := by
  let W := gamma0CuspWidth N a
  intro x
  have hCoord : ModularGroup.T ^ (W : ℤ) • upperFromCoordinates (x, y) =
      upperFromCoordinates (x + W, y) := by
    have hxy (s : ℝ) : upperFromCoordinates (s, y) = ⟨⟨s, y⟩, hy⟩ :=
      UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨s, y⟩) hy
    rw [hxy, hxy]
    apply UpperHalfPlane.ext_re_im
    · rw [ModularGroup.re_T_zpow_smul]
      simp
    · rw [ModularGroup.im_T_zpow_smul]
      rfl
  change f (a • upperFromCoordinates (x + W, y)) = f (a • upperFromCoordinates (x, y))
  rw [← hCoord]
  exact gamma0_pullback_invariant_cuspWidth (NeZero.pos N) a hf _

theorem SmoothCuspidal.cuspWidth_mean_eq_zero {N : ℕ} [NeZero N] {f : ℍ → ℂ} (hf : SmoothCuspidal N f)
    (a : SL(2, ℤ)) {y : ℝ} (hy : 0 < y) :
    (∫ x in Ico (0 : ℝ) (gamma0CuspWidth N a : ℝ), f (a • upperFromCoordinates (x, y))) = 0 := by
  let W := gamma0CuspWidth N a
  let F (x : ℝ) := f (a • upperFromCoordinates (x, y))
  have hW : 0 < W := gamma0CuspWidth_pos (NeZero.pos N) a
  have hWℝ : (0 : ℝ) < W := by exact_mod_cast hW
  have hC : Continuous F := hf.continuous.comp
    ((continuous_const_smul (modularPerm a)).comp (continuous_horocycle hy))
  have hP : Function.Periodic F (W : ℝ) := gamma0_cuspWidth_periodic hf.invariant a hy
  obtain ⟨d, hd⟩ := gamma0CuspWidth_dvd N a
  change N = W * d at hd
  have hd₀ : d ≠ 0 := by
    intro h
    exact NeZero.ne N (by simpa [h] using hd)
  have hScale : (d : ℤ) • (W : ℝ) = (N : ℝ) := by
    rw [zsmul_eq_mul, Int.cast_natCast, hd, Nat.cast_mul, mul_comm]
  have hZero := hf.cuspMean (modularPerm a) y hy
  change (∫ x in (-(1 / 2) : ℝ)..(-(1 / 2) + (N : ℝ)), F x) = 0 at hZero
  have hPeriod := hP.intervalIntegral_add_zsmul_eq (d : ℤ) (-(1 / 2))
    (fun s t => hC.intervalIntegrable s t)
  rw [hScale, hZero, zsmul_eq_mul, Int.cast_natCast] at hPeriod
  have hdℂ : (d : ℂ) ≠ 0 := by exact_mod_cast hd₀
  have hWidth : (∫ x in (-(1 / 2) : ℝ)..(-(1 / 2) + (W : ℝ)), F x) = 0 :=
    (mul_eq_zero.mp hPeriod.symm).resolve_left hdℂ
  have hStart := (hP.intervalIntegral_add_eq 0 (-(1 / 2))).trans hWidth
  rw [zero_add, intervalIntegral.integral_of_le hWℝ.le, ← integral_Ico_eq_integral_Ioc] at hStart
  exact hStart

theorem incompleteEisensteinAtCusp_pair_mean_of_integrable (N : ℕ) [NeZero N] (a : SL(2, ℤ))
    (V : ℝ → ℂ) (f : ℍ → ℂ)
    (hInv : ∀ (g : Gamma0Perm N) z, f (g • z) = f z)
    (hInt : IntegrableOn (fun z => cuspHeightSeed a V z * star (f z)) (gamma0CuspFullStrip N a) volume) :
    (∫ z in gamma0FundamentalDomain N, incompleteEisensteinAtCusp N a V z * star (f z)) =
      ∫ y in Ioi (0 : ℝ), (y ^ 2)⁻¹ •
        (V y * star (∫ x in Ico (0 : ℝ) (gamma0CuspWidth N a : ℝ), f (a • upperFromCoordinates (x, y)))) := by
  let W := gamma0CuspWidth N a
  let S := UpperHalfPlane.re ⁻¹' Ico (0 : ℝ) (W : ℝ)
  let R := gamma0CuspFullStrip N a
  let F (z : ℍ) := cuspHeightSeed a V z * star (f z)
  let A := modularPerm a
  have hRS : A • S = R := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      change a⁻¹ • (modularPerm a • p) ∈ cuspWidthStrip N a 0
      rw [modularPerm_smul, inv_smul_smul]
      exact ⟨p.im_pos, hp⟩
    · intro hz
      change a⁻¹ • z ∈ cuspWidthStrip N a 0 at hz
      refine ⟨a⁻¹ • z, hz.2, ?_⟩
      change modularPerm a • (a⁻¹ • z) = z
      rw [modularPerm_smul, smul_inv_smul]
  have hEmb := (MeasurableEquiv.smul A : ℍ ≃ᵐ ℍ).measurableEmbedding
  have hMap : MeasurePreserving (fun z : ℍ => A • z) (volume.restrict S) (volume.restrict R) := by
    rw [← hRS]
    exact (measurePreserving_smul A volume).restrict_image_emb hEmb S
  have hIntS : IntegrableOn (fun z : ℍ => F (A • z)) S volume := (hMap.integrable_comp_emb hEmb).2 hInt
  rw [incompleteEisensteinAtCusp_unfold N a V f hInv hInt]
  change (∫ z in R, F z) = _
  rw [← hMap.integral_comp hEmb F, horizontalStrip_setIntegral (D := Ico 0 (W : ℝ)) measurableSet_Ico _ hIntS]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  congr 1
  change _ = V y * (starRingEnd ℂ) (∫ x in Ico (0 : ℝ) (W : ℝ), f (a • upperFromCoordinates (x, y)))
  rw [← integral_conj, ← integral_const_mul]
  apply integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hxy : upperFromCoordinates (x, y) = ⟨⟨x, y⟩, hy⟩ :=
    UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨x, y⟩) hy
  change V ((a⁻¹ • (a • upperFromCoordinates (x, y))).im) * star (f (a • upperFromCoordinates (x, y))) = _
  rw [inv_smul_smul, hxy]
  rfl

theorem incompleteEisensteinAtCusp_pair_mean (N : ℕ) [NeZero N] (a : SL(2, ℤ))
    {V : ℝ → ℂ} {f : ℍ → ℂ} (hV : Continuous V) (hf : Continuous f)
    (hInv : ∀ (g : Gamma0Perm N) z, f (g • z) = f z)
    {u v : ℝ} (hu : 0 < u) (hSupp : ∀ y ∉ Icc u v, V y = 0) :
    (∫ z in gamma0FundamentalDomain N, incompleteEisensteinAtCusp N a V z * star (f z)) =
      ∫ y in Ioi (0 : ℝ), (y ^ 2)⁻¹ •
        (V y * star (∫ x in Ico (0 : ℝ) (gamma0CuspWidth N a : ℝ), f (a • upperFromCoordinates (x, y)))) :=
  incompleteEisensteinAtCusp_pair_mean_of_integrable N a V f hInv
    (cuspHeightSeed_mul_star_integrable N a hV hf hu hSupp)

theorem incompleteEisensteinAtCusp_mem_cusp_orthogonal (N : ℕ) [NeZero N] (a : SL(2, ℤ))
    {V : ℝ → ℂ} (hV : Continuous V) {u v : ℝ} (hu : 0 < u) (hSupp : ∀ y ∉ Icc u v, V y = 0) :
    (memLp_incompleteEisensteinAtCusp N a hV hu hSupp).toLp (incompleteEisensteinAtCusp N a V) ∈
      (cuspMassSubmodule N)ᗮ := by
  let hE := memLp_incompleteEisensteinAtCusp N a hV hu hSupp
  let e := hE.toLp (incompleteEisensteinAtCusp N a V)
  have hPair (f : smoothCuspidalSpace N) : ⟪f.property.memLp.toLp f.val, e⟫_ℂ = 0 := by
    rw [L2.inner_def]
    trans ∫ z in gamma0FundamentalDomain N, incompleteEisensteinAtCusp N a V z * star (f.val z)
    · apply integral_congr_ae
      filter_upwards [f.property.memLp.coeFn_toLp, hE.coeFn_toLp] with z hF hEz
      rw [RCLike.inner_apply]
      change e z * star ((f.property.memLp.toLp f.val) z) = _
      rw [hF, hEz]
    rw [incompleteEisensteinAtCusp_pair_mean N a hV f.property.continuous f.property.invariant hu hSupp]
    trans ∫ _ in Ioi (0 : ℝ), (0 : ℂ)
    · apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [f.property.cuspWidth_mean_eq_zero a hy, star_zero, mul_zero, smul_zero]
    · simp
  let P := PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 3 => cuspDomainLp N) 0
  let A := {z : cuspDomainLp N | ⟪z, e⟫_ℂ = 0}
  have hA : IsClosed A := isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hCore : ((smoothCuspidalVector N).range : Set (cuspDomainTriple N)) ⊆ P ⁻¹' A := by
    rintro _ ⟨f, rfl⟩
    exact hPair f
  have hEnergy : ((cuspEnergyAmbientEmbedding N).range : Set (cuspDomainLp N)) ⊆ A := by
    rintro _ ⟨z, rfl⟩
    exact closure_minimal hCore (hA.preimage P.continuous) z.property
  intro z hz
  exact closure_minimal hEnergy hA hz

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspWeakMean

-/
section
open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace MatrixGroups Pointwise Topology UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

def automorphicCuspMean (N : ℕ) (a : SL(2, ℤ)) (u : cuspDomainLp N) (y : ℝ) : ℂ :=
  ∫ x in Ico (0 : ℝ) (gamma0CuspWidth N a : ℝ),
    automorphicMassRepresentative N u (a • upperFromCoordinates (x, y))

theorem cuspHeightSeed_mul_star_mass_integrable (N : ℕ) [NeZero N] (a : SL(2, ℤ))
    (u : cuspDomainLp N) {V : ℝ → ℂ} (hV : Continuous V) {b c : ℝ} (hb : 0 < b)
    (hSupp : ∀ y ∉ Icc b c, V y = 0) :
    IntegrableOn (fun z => cuspHeightSeed a V z * star (automorphicMassRepresentative N u z))
      (gamma0CuspFullStrip N a) volume := by
  let K := modularPerm a • cuspBandBox (gamma0CuspWidth N a : ℝ) b c
  let S := gamma0CuspFullStrip N a
  let f := automorphicMassRepresentative N u
  let G (z : ℍ) := cuspHeightSeed a V z * star (f z)
  have hK : IsCompact K := (cuspBandBox_compact _ hb).image (continuous_const_smul _)
  have hFm : Measurable f := automorphicMassRepresentative_measurable N u
  have hVm := continuous_cuspHeightSeed a hV
  let _ : IsFiniteMeasure ((volume : Measure ℍ).restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have hf : Integrable f (volume.restrict K) :=
    (automorphicMassRepresentative_local_memLp N u hK).integrable (by norm_num)
  obtain ⟨B, hB⟩ := ((isCompact_Icc : IsCompact (Icc b c)).image hV.norm).bddAbove
  have hCore : IntegrableOn G (S ∩ K) volume := by
    apply IntegrableOn.mono_set _ inter_subset_right
    change Integrable G (volume.restrict K)
    have hFstar : Integrable (fun z => star (f z)) (volume.restrict K) :=
      hf.norm.mono' (Complex.continuous_conj.measurable.comp hFm).aestronglyMeasurable
        (Eventually.of_forall fun z => (norm_star (f z)).le)
    have hBound : ∀ᵐ z ∂(volume.restrict K), ‖cuspHeightSeed a V z‖ ≤ B := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
      obtain ⟨p, hp, rfl⟩ := hz
      change ‖V ((a⁻¹ • (a • p)).im)‖ ≤ B
      rw [inv_smul_smul]
      exact hB ⟨p.im, hp.2, rfl⟩
    simpa only [G, mul_comm] using hFstar.bdd_mul hVm.aestronglyMeasurable hBound
  have hTail : IntegrableOn G (S \ K) volume := by
    refine (integrable_zero ℍ ℂ (volume.restrict (S \ K))).congr ?_
    filter_upwards [ae_restrict_mem ((gamma0CuspFullStrip_measurable N a).diff hK.measurableSet)] with z hz
    have hy : (a⁻¹ • z).im ∉ Icc b c := fun hy => hz.2 (mem_translatedBand hz.1 hy)
    change 0 = V ((a⁻¹ • z).im) * star (f z)
    rw [hSupp _ hy, zero_mul]
  change IntegrableOn G S volume
  simpa using hCore.union hTail

private theorem automorphicCuspMean_weighted_integrableOn (N : ℕ) [NeZero N] (a : SL(2, ℤ))
    (u : cuspDomainLp N) {b c : ℝ} (hb : 0 < b) :
    IntegrableOn (fun y : ℝ => (y ^ 2)⁻¹ • star (automorphicCuspMean N a u y)) (Icc b c) volume := by
  let w := (gamma0CuspWidth N a : ℝ)
  let B := cuspBandBox w b c
  let A := modularPerm a
  let R : Set ℍ := {z : ℍ | z.re ∈ Ico 0 w ∧ z.im ∈ Icc b c}
  let F (z : ℍ) := star (automorphicMassRepresentative N u (A • z))
  have hAB : IsCompact (A • B) := (cuspBandBox_compact w hb).image (continuous_const_smul A)
  let _ : IsFiniteMeasure ((volume : Measure ℍ).restrict (A • B)) :=
    ⟨by simpa using hAB.measure_lt_top (μ := (volume : Measure ℍ))⟩
  have hE := (MeasurableEquiv.smul A : ℍ ≃ᵐ ℍ).measurableEmbedding
  have hMP : MeasurePreserving (fun z : ℍ => A • z) (volume.restrict B) (volume.restrict (A • B)) :=
    (measurePreserving_smul A volume).restrict_image_emb hE B
  have hLin : Integrable (automorphicMassRepresentative N u) (volume.restrict (A • B)) :=
    (automorphicMassRepresentative_local_memLp N u hAB).integrable (by norm_num)
  have hF : IntegrableOn F B volume := (hMP.integrable_comp_emb hE).2
    (hLin.norm.mono' (Complex.continuous_conj.measurable.comp (automorphicMassRepresentative_measurable N u)).aestronglyMeasurable
      (Eventually.of_forall fun z => (norm_star (automorphicMassRepresentative N u z)).le))
  have hR : MeasurableSet R := (UpperHalfPlane.continuous_re.measurable measurableSet_Ico).inter
    (UpperHalfPlane.continuous_im.measurable measurableSet_Icc)
  have hFR : IntegrableOn F R volume := hF.mono_set (fun _ hz => ⟨⟨hz.1.1, hz.1.2.le⟩, hz.2⟩)
  have hRC : upperCoordinates '' R = Ico 0 w ×ˢ Icc b c := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hp
      exact ⟨⟨⟨p.1, p.2⟩, hb.trans_le hp.2.1⟩, hp, rfl⟩
  have hP := (integrableOn_hyperbolic_iff hR F).mp hFR
  rw [hRC] at hP
  change Integrable _ ((volume : Measure (ℝ × ℝ)).restrict _) at hP
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hP
  refine hP.integral_prod_right.congr (Eventually.of_forall fun y => ?_)
  change (∫ x in Ico 0 w, (y ^ 2)⁻¹ • star (automorphicMassRepresentative N u (a • upperFromCoordinates (x, y)))) = _
  rw [integral_smul]
  congr 1
  exact integral_conj

private theorem automorphicCuspMean_weighted_locallyIntegrable (N : ℕ) [NeZero N] (a : SL(2, ℤ))
    (u : cuspDomainLp N) :
    LocallyIntegrableOn (fun y : ℝ => (y ^ 2)⁻¹ • star (automorphicCuspMean N a u y)) (Ioi 0) volume := by
  intro y hy
  change 0 < y at hy
  refine ⟨Icc (y / 2) (y + 1), ?_, automorphicCuspMean_weighted_integrableOn N a u (by positivity)⟩
  exact mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))

private theorem exists_test_band {f : ℝ → ℝ} (hc : HasCompactSupport f) (hpos : tsupport f ⊆ Ioi (0 : ℝ)) :
    ∃ b c : ℝ, 0 < b ∧ ∀ y ∉ Icc b c, f y = 0 := by
  by_cases h : (tsupport f).Nonempty
  · obtain ⟨b, hb, hbmin⟩ := hc.exists_isMinOn h continuous_id.continuousOn
    obtain ⟨c, hc', hcmax⟩ := hc.exists_isMaxOn h continuous_id.continuousOn
    refine ⟨b, c, hpos hb, fun y hy => ?_⟩
    by_contra hf
    have hmem := subset_tsupport f (show y ∈ Function.support f from hf)
    exact hy ⟨hbmin hmem, hcmax hmem⟩
  · refine ⟨1, 1, zero_lt_one, fun y _ => ?_⟩
    by_contra hf
    exact h ⟨y, subset_tsupport f hf⟩

set_option maxHeartbeats 1400000 in
 
 
theorem automorphicCuspMean_ae_zero_of_smooth_incompleteEisenstein_orthogonal
    (N : ℕ) [NeZero N] (a : SL(2, ℤ)) (u : cuspDomainLp N)
    (hOrth : ∀ (V : ℝ → ℂ) (hV : ContDiff ℝ ∞ V) (b c : ℝ) (hb : 0 < b)
        (hSupp : ∀ y ∉ Icc b c, V y = 0),
      ⟪u, (memLp_incompleteEisensteinAtCusp N a hV.continuous hb hSupp).toLp (incompleteEisensteinAtCusp N a V)⟫_ℂ = 0) :
    ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))), automorphicCuspMean N a u y = 0 := by
  let F (y : ℝ) := (y ^ 2)⁻¹ • star (automorphicCuspMean N a u y)
  have hWeak : ∀ᵐ y ∂(volume : Measure ℝ), y ∈ Ioi (0 : ℝ) → F y = 0 := by
    apply isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (automorphicCuspMean_weighted_locallyIntegrable N a u)
    intro g hg hK hPos
    obtain ⟨b, c, hb, hBand⟩ := exists_test_band hK hPos
    let V (y : ℝ) := (g y : ℂ)
    have hSmooth : ContDiff ℝ ∞ V := Complex.ofRealCLM.contDiff.comp hg
    have hV : Continuous V := hSmooth.continuous
    have hSupp : ∀ y ∉ Icc b c, V y = 0 := fun y hy => by simp [V, hBand y hy]
    let hLp := memLp_incompleteEisensteinAtCusp N a hV hb hSupp
    have hPair :
        (∫ z in gamma0FundamentalDomain N, incompleteEisensteinAtCusp N a V z *
          star (automorphicMassRepresentative N u z)) = 0 := by
      rw [← hOrth V hSmooth b c hb hSupp, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hLp.coeFn_toLp, automorphicMassRepresentative_ae_eq N u] with z hE hF
      rw [RCLike.inner_apply]
      change incompleteEisensteinAtCusp N a V z * star (automorphicMassRepresentative N u z) =
        hLp.toLp (incompleteEisensteinAtCusp N a V) z * star (u z)
      rw [hE, hF]
    rw [incompleteEisensteinAtCusp_pair_mean_of_integrable N a V (automorphicMassRepresentative N u)
      (automorphicMassRepresentative_invariant N u) (cuspHeightSeed_mul_star_mass_integrable N a u hV hb hSupp)] at hPair
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (f := fun y => g y • F y) (s := Ioi (0 : ℝ)) (fun y hy => by
        have h₀ : g y = 0 := by
          by_contra hn
          exact hy (hPos (subset_tsupport g hn))
        simp only [h₀, zero_smul])]
    convert hPair using 1
    apply integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [F, V, automorphicCuspMean, Complex.real_smul]
    ring
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).2 hWeak, ae_restrict_mem measurableSet_Ioi] with y hY hy
  have hne : (y ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (ne_of_gt hy))
  exact star_eq_zero.mp ((smul_eq_zero.mp hY).resolve_left hne)

theorem automorphicCuspMean_ae_zero_of_incompleteEisenstein_orthogonal
    (N : ℕ) [NeZero N] (a : SL(2, ℤ)) (u : cuspDomainLp N)
    (hOrth : ∀ (V : ℝ → ℂ) (hV : Continuous V) (b c : ℝ) (hb : 0 < b)
        (hSupp : ∀ y ∉ Icc b c, V y = 0),
      ⟪u, (memLp_incompleteEisensteinAtCusp N a hV hb hSupp).toLp (incompleteEisensteinAtCusp N a V)⟫_ℂ = 0) :
    ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))), automorphicCuspMean N a u y = 0 :=
  automorphicCuspMean_ae_zero_of_smooth_incompleteEisenstein_orthogonal N a u
    (fun V hV b c hb hSupp => hOrth V hV.continuous b c hb hSupp)

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspRadialWeakMean

-/
section
open Filter MeasureTheory Set
open scoped ENNReal MatrixGroups Pointwise Topology UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

set_option maxHeartbeats 1200000 in
private theorem integrable_cuspShift_product {f : ℍ → ℂ} (hf : Measurable f)
    (hLocal : ∀ K : Set ℍ, IsCompact K → IntegrableOn f K volume)
    {A : ℍ → ℂ} (hA : Continuous A) {K : Set ℍ} (hK : IsCompact K)
    (hSupp : ∀ w ∉ K, A w = 0) (T : ℝ) :
    Integrable (fun p : ℝ × ℍ => A p.2 * f (cuspShiftMatrix p.1 • p.2))
      ((volume.restrict (Ioc 0 T)).prod volume) := by
  let I := Ioc (0 : ℝ) T
  let ν := (volume : Measure ℝ).restrict I
  let G (p : ℝ × ℍ) := A p.2 * f (cuspShiftMatrix p.1 • p.2)
  let Z := (fun p : ℝ × ℍ => cuspShiftMatrix p.1 • p.2) '' (Icc 0 T ×ˢ K)
  have hZm : IsCompact Z := (isCompact_Icc.prod hK).image continuous_cuspShiftMatrix_smul
  obtain ⟨B, hB⟩ := (hK.image hA.norm).bddAbove
  have hMeas : Measurable G := (hA.measurable.comp measurable_snd).mul
    (hf.comp continuous_cuspShiftMatrix_smul.measurable)
  refine ⟨hMeas.aestronglyMeasurable, ?_⟩
  change (∫⁻ p, ‖G p‖ₑ ∂ν.prod volume) < ∞
  rw [lintegral_prod _ hMeas.eNorm.aemeasurable]
  let L := ∫⁻ w in Z, ‖f w‖ₑ
  have hL : L < ∞ := (hLocal Z hZm).hasFiniteIntegral
  have hBound : ∀ᵐ x ∂ν, (∫⁻ w : ℍ, ‖G (x, w)‖ₑ) ≤ ENNReal.ofReal B * L := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet I)] with x hx
    let g := cuspShiftMatrix x
    have hEmb : MeasurableEmbedding (fun w : ℍ => g • w) :=
      (MeasurableEquiv.smul g : ℍ ≃ᵐ ℍ).measurableEmbedding
    have hMP : MeasurePreserving (fun w : ℍ => g • w) (volume.restrict K) (volume.restrict (g • K)) :=
      (measurePreserving_smul g volume).restrict_image_emb hEmb K
    have hImage : g • K ⊆ Z := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨(x, w), ⟨Ioc_subset_Icc_self hx, hw⟩, rfl⟩
    have hCut : (∫⁻ w : ℍ, ‖G (x, w)‖ₑ) = ∫⁻ w in K, ‖G (x, w)‖ₑ := by
      rw [← lintegral_indicator hK.measurableSet]
      apply lintegral_congr fun w => ?_
      by_cases hw : w ∈ K
      · rw [indicator_of_mem hw]
      · rw [indicator_of_notMem hw]
        simp only [G, hSupp w hw, zero_mul, eNorm_zero]
    rw [hCut]
    calc
      _ ≤ ∫⁻ w in K, ENNReal.ofReal B * ‖f (g • w)‖ₑ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hK.measurableSet] with w hw
        change ‖A w * f (g • w)‖ₑ ≤ _
        rw [eNorm_mul, ← ofReal_norm (A w)]
        gcongr
        exact hB ⟨w, hw, rfl⟩
      _ = ENNReal.ofReal B * (∫⁻ w in g • K, ‖f w‖ₑ) := by
        have hFun : Measurable (fun w : ℍ => ‖f (g • w)‖ₑ) := hf.eNorm.comp (measurable_const_smul g)
        rw [lintegral_const_mul _ hFun, ← hMP.map_eq, hEmb.lintegral_map]
      _ ≤ _ := by
        gcongr
        exact lintegral_mono_set hImage
  refine (lintegral_mono_ae hBound).trans_lt ?_
  rw [lintegral_const, Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hL) (Real.volume_Ioc ▸ ENNReal.ofReal_lt_top)

set_option maxHeartbeats 1200000 in
theorem cuspRadialSmoothing_mean_zero_of_ae (k : ℝ → ℂ) (f : ℍ → ℂ)
    (hk : Continuous k) (hf : Measurable f)
    (hLocal : ∀ K : Set ℍ, IsCompact K → IntegrableOn f K volume)
    {R T y : ℝ} (hR : 1 ≤ R) (hCut : ∀ t > R, k t = 0) (hT : 0 < T) (hy : 0 < y)
    (hPer : ∀ v > 0, Function.Periodic (fun x => f (upperFromCoordinates (x, v))) T)
    (hMean : ∀ᵐ v ∂(volume.restrict (Ioi (0 : ℝ))),
      (∫ x in Ioc (0 : ℝ) T, f (upperFromCoordinates (x, v))) = 0) :
    (∫ x in Ioc (0 : ℝ) T, cuspRadialSmoothing k f (upperFromCoordinates (x, y))) = 0 := by
  let z : ℍ := ⟨⟨0, y⟩, hy⟩
  let K : Set ℍ := {w | cuspRadialArgument z.re z.im w.re w.im ≤ R}
  let A (w : ℍ) := k (cuspRadialArgument z.re z.im w.re w.im)
  let G (p : ℝ × ℍ) := A p.2 * f (cuspShiftMatrix p.1 • p.2)
  have hInt : Integrable G ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) :=
    integrable_cuspShift_product hf hLocal (hk.comp (continuous_cuspRadialArgument_right z))
      (isCompact_cuspRadialSublevel z hR) (fun _ hw => hCut _ (lt_of_not_ge hw)) T
  have hRep (x : ℝ) : cuspRadialSmoothing k f (upperFromCoordinates (x, y)) = ∫ w : ℍ, G (x, w) := by
    have hZ : cuspShiftMatrix x • z = upperFromCoordinates (x, y) := by
      simpa [z] using cuspShiftMatrix_horocycle x z
    have hx : 0 < (cuspShiftMatrix x).det.val := by simp [cuspShiftMatrix, Matrix.det_fin_two]
    rw [← hZ]
    unfold cuspRadialSmoothing
    rw [← integral_smul_eq_self _ (g := cuspShiftMatrix x)]
    apply integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp [G, A, cuspRadialArgument_smul _ hx]
  simp_rw [hRep]
  rw [integral_integral_swap hInt]
  trans ∫ _ : ℍ, (0 : ℂ)
  · apply integral_congr_ae
    filter_upwards [quasiMeasurePreserving_upperHalfPlane_im.ae hMean] with w hw
    simp only [G, cuspShiftMatrix_horocycle, integral_const_mul]
    have hShift : (∫ x in Ioc (0 : ℝ) T, f (upperFromCoordinates (x + w.re, w.im))) = 0 := by
      let F (u : ℝ) := f (upperFromCoordinates (u, w.im))
      change (∫ x in Ioc (0 : ℝ) T, F (x + w.re)) = 0
      rw [← intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_comp_add_right,
        zero_add, add_comm T w.re]
      exact ((hPer w.im w.im_pos).intervalIntegral_add_eq w.re 0).trans (by
        rw [zero_add, intervalIntegral.integral_of_le hT.le, hw])
    rw [hShift, mul_zero]
  · simp

theorem cuspRadialSmoothing_automorphicCuspMean_zero (N : ℕ) [NeZero N] (a : SL(2, ℤ))
    (u : cuspDomainLp N) (k : ℝ → ℂ) (hk : Continuous k) {R : ℝ} (hR : 1 ≤ R)
    (hCut : ∀ t > R, k t = 0) {y : ℝ} (hy : 0 < y)
    (hMean : ∀ᵐ v ∂(volume.restrict (Ioi (0 : ℝ))), automorphicCuspMean N a u v = 0) :
    (∫ x in Ico (0 : ℝ) (gamma0CuspWidth N a : ℝ),
      cuspRadialSmoothing k (automorphicMassRepresentative N u) (a • upperFromCoordinates (x, y))) = 0 := by
  let A := modularPerm a
  let f := automorphicMassRepresentative N u
  let F (z : ℍ) := f (A • z)
  have hF : Measurable F := (automorphicMassRepresentative_measurable N u).comp (measurable_const_smul A)
  have hLocal (K : Set ℍ) (hK : IsCompact K) : IntegrableOn F K volume := by
    have hAK : IsCompact (A • K) := hK.image (continuous_const_smul A)
    let _ : IsFiniteMeasure ((volume : Measure ℍ).restrict (A • K)) :=
      ⟨by simpa using hAK.measure_lt_top (μ := (volume : Measure ℍ))⟩
    have hEmb := (MeasurableEquiv.smul A : ℍ ≃ᵐ ℍ).measurableEmbedding
    have hMap : MeasurePreserving (fun z : ℍ => A • z) (volume.restrict K) (volume.restrict (A • K)) :=
      (measurePreserving_smul A volume).restrict_image_emb hEmb K
    exact (hMap.integrable_comp_emb hEmb).2
      ((automorphicMassRepresentative_local_memLp N u hAK).integrable (by norm_num))
  have hPer (v : ℝ) (hv : 0 < v) :
      Function.Periodic (fun x => F (upperFromCoordinates (x, v))) (gamma0CuspWidth N a : ℝ) :=
    gamma0_cuspWidth_periodic (automorphicMassRepresentative_invariant N u) a hv
  have hWeak : ∀ᵐ v ∂(volume.restrict (Ioi (0 : ℝ))),
      (∫ x in Ioc (0 : ℝ) (gamma0CuspWidth N a : ℝ), F (upperFromCoordinates (x, v))) = 0 := by
    filter_upwards [hMean] with v hv
    rw [← integral_Ico_eq_integral_Ioc]
    exact hv
  rw [integral_Ico_eq_integral_Ioc]
  change (∫ x in Ioc (0 : ℝ) (gamma0CuspWidth N a : ℝ),
    cuspRadialSmoothing k f (A • upperFromCoordinates (x, y))) = 0
  simp_rw [cuspRadialSmoothing_comp_modular]
  have hWidth : (0 : ℝ) < gamma0CuspWidth N a := by exact_mod_cast gamma0CuspWidth_pos (NeZero.pos N) a
  exact cuspRadialSmoothing_mean_zero_of_ae k F hk hF hLocal hR hCut hWidth hy hPer hWeak

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspAmbientRadialEnergy

-/
section
open Complex Filter MeasureTheory Set
open scoped ENNReal MatrixGroups Topology UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

private def radialDerivativeKernel (dk : ℝ → ℝ) (z w : ℍ) : ℂ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (dk (cuspRadialArgument z.re z.im w.re w.im) • cuspRadialGradient z w)

private theorem radialDerivativeKernel_continuous (dk : ℝ → ℝ) (hdk : Continuous dk) :
    Continuous (Function.uncurry (radialDerivativeKernel dk)) := by
  exact (ContinuousLinearMap.compL ℝ ℂ ℝ ℂ Complex.ofRealCLM).continuous.comp
    ((hdk.comp continuous_cuspRadialArgument_pair).smul continuous_cuspRadialGradient)

private theorem radialDerivativeKernel_smul (dk : ℝ → ℝ) (f : ℍ → ℂ) (z w : ℍ) :
    f w • radialDerivativeKernel dk z w = cuspRadialDifferential dk f z w := by
  ext v
  simp [radialDerivativeKernel, cuspRadialDifferential, Complex.real_smul, mul_comm]

private theorem integrable_indicator_radialDerivativeKernel (dk : ℝ → ℝ) (hdk : Continuous dk) (z : ℍ)
    {f : ℍ → ℂ} {K : Set ℍ} (hK : IsCompact K) (hLoc : IntegrableOn f K volume) :
    Integrable (K.indicator (fun w => f w • radialDerivativeKernel dk z w)) := by
  have hPair : Continuous (fun w : ℍ => (z, w)) := continuous_const.prodMk continuous_id
  have hC : Continuous (radialDerivativeKernel dk z) := by
    change Continuous (Function.uncurry (radialDerivativeKernel dk) ∘ fun w : ℍ => (z, w))
    exact (radialDerivativeKernel_continuous dk hdk).comp hPair
  exact (cuspCompact_integrable_smul_left hK hLoc hC.continuousOn).integrable_indicator hK.measurableSet

private theorem radialDerivativeKernel_indicator_eq (dk : ℝ → ℝ) (z : ℍ) (f : ℍ → ℂ)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, dk t = 0) :
    (Metric.closedBall z r).indicator (fun w => f w • radialDerivativeKernel dk z w) =
      cuspRadialDifferential dk f z := by
  funext w
  by_cases hw : w ∈ Metric.closedBall z r
  · rw [indicator_of_mem hw]
    exact radialDerivativeKernel_smul dk f z w
  · have hdist : r < dist w z := lt_of_not_ge hw
    have hzero : cuspRadialDifferential dk f z w = 0 :=
      cuspRadialDifferential_eq_zero (f := f) (z := z) (w := w) hr hCut ((dist_comm w z) ▸ hdist)
    rw [indicator_of_notMem hw, hzero]

private theorem integrable_radialDifferential_of_local (dk : ℝ → ℝ) (hdk : Continuous dk) (z : ℍ)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, dk t = 0) {f : ℍ → ℂ}
    (hLoc : IntegrableOn f (Metric.closedBall z r) volume) :
    Integrable (cuspRadialDifferential dk f z) := by
  rw [← radialDerivativeKernel_indicator_eq dk z f hr hCut]
  exact integrable_indicator_radialDerivativeKernel dk hdk z (isCompact_closedBall z r) hLoc

theorem radialFDeriv_of_local (k dk : ℝ → ℝ) (hk : ∀ t, HasDerivAt k (dk t) t)
    (hdk : Continuous dk) {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0)
    (f : ℍ → ℂ) (hLoc : ∀ K : Set ℍ, IsCompact K → IntegrableOn f K volume) (z : ℍ) :
    HasFDerivAt (fun x : ℂ => cuspRadialSmoothing (fun t => (k t : ℂ)) f (UpperHalfPlane.ofComplex x))
      (∫ w : ℍ, cuspRadialDifferential dk f z w) (z : ℂ) := by
  have hCut' (t : ℝ) (ht : Real.cosh r < t) : dk t = 0 := cuspRadialDerivative_vanishes hk hCut ht
  have h := cuspRadialSmoothing_hasFDerivAt_of_local k dk hk hdk z hr hCut
    (hLoc _ (isCompact_closedBall z (r + 1)))
  change HasFDerivAt _ (∫ w in Metric.closedBall z (r + 1), f w • radialDerivativeKernel dk z w) _ at h
  simp_rw [radialDerivativeKernel_smul] at h
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero] at h
  intro w hw
  apply cuspRadialDifferential_eq_zero hr hCut'
  have hw' : r + 1 < dist w z := lt_of_not_ge hw
  rw [dist_comm]
  linarith

theorem continuous_radialFDeriv_of_local (k dk : ℝ → ℝ) (hk : ∀ t, HasDerivAt k (dk t) t)
    (hdk : Continuous dk) {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0)
    (f : ℍ → ℂ) (hLoc : ∀ K : Set ℍ, IsCompact K → IntegrableOn f K volume) :
    Continuous (fun z : ℍ => fderiv ℝ
      (fun x : ℂ => cuspRadialSmoothing (fun t => (k t : ℂ)) f (UpperHalfPlane.ofComplex x)) z) := by
  have hCut' (t : ℝ) (ht : Real.cosh r < t) : dk t = 0 := cuspRadialDerivative_vanishes hk hCut ht
  simp_rw [(radialFDeriv_of_local k dk hk hdk hr hCut f hLoc _).fderiv]
  rw [continuous_iff_continuousAt]
  intro z
  let K := Metric.closedBall z (r + 1)
  let s := Metric.closedBall z 1
  have hK : IsCompact K := isCompact_closedBall _ _
  have hs : IsCompact s := isCompact_closedBall _ _
  have hN : s ∈ 𝓝 z := Metric.closedBall_mem_nhds _ zero_lt_one
  have hC := cuspCompact_continuousOn_integral_smul hK (hLoc K hK) hs
    (F := radialDerivativeKernel dk) (radialDerivativeKernel_continuous dk hdk).continuousOn
  refine (hC.continuousAt hN).congr_of_eventuallyEq ?_
  filter_upwards [hN] with x hx
  simp_rw [radialDerivativeKernel_smul]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro w hw
  apply cuspRadialDifferential_eq_zero hr hCut'
  have hw' : r + 1 < dist w z := lt_of_not_ge hw
  have hzx : dist x z ≤ 1 := hx
  rw [dist_comm x w]
  linarith [dist_triangle w x z]

set_option maxHeartbeats 1300000 in
theorem cuspRadialSmoothing_ambient_partial_memLp (N : ℕ) [NeZero N] (u : cuspDomainLp N) (k : ℝ → ℝ)
    (hk : ContDiff ℝ 1 k) {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0)
    {v : ℂ} (hv : v = 1 ∨ v = Complex.I) :
    MemLp (weightedCuspPartial
      (cuspRadialSmoothing (fun t => (k t : ℂ)) (automorphicMassRepresentative N u)) v) 2 (cuspDomainMeasure N) := by
  let f := automorphicMassRepresentative N u
  let F (w : ℍ) := (‖f w‖ : ℂ)
  let dk := deriv k
  have hF : Measurable F := Complex.continuous_ofReal.measurable.comp (automorphicMassRepresentative_measurable N u).norm
  have hLp : MemLp f 2 (cuspDomainMeasure N) :=
    (memLp_congr_ae (automorphicMassRepresentative_ae_eq N u)).2 (Lp.memLp u)
  have hFLp : MemLp F 2 (cuspDomainMeasure N) := hLp.mono hF.aestronglyMeasurable
    (Eventually.of_forall fun w => by simp [F])
  have hD (t : ℝ) : HasDerivAt k (dk t) t := (hk.differentiable one_ne_zero t).hasDerivAt
  have hdk : Continuous dk := hk.continuous_deriv le_rfl
  have hCut' (t : ℝ) (ht : Real.cosh r < t) : dk t = 0 := cuspRadialDerivative_vanishes hD hCut ht
  have hpCut (t : ℝ) (ht : Real.cosh r < t) : |dk t| = 0 := by rw [hCut' t ht, abs_zero]
  let S := cuspRadialSmoothing (fun t => (k t : ℂ)) f
  have hLoc (K : Set ℍ) (hK : IsCompact K) : IntegrableOn f K volume :=
    automorphicMassRepresentative_local_integrable N u hK
  obtain ⟨C, hC, b, hb, hb₀, hbCut, hbMajor, hbMass⟩ :=
    exists_normalized_radial_majorant (fun t => |dk t|) hdk.abs (fun _ => abs_nonneg _) hr hpCut
  let G := cuspRadialSmoothing (fun t => (b t : ℂ)) F
  obtain ⟨hG, _⟩ := cuspRadialSmoothing_memLp_norm_le N F b hF
    (fun g w => by dsimp only [F, f]; rw [automorphicMassRepresentative_invariant])
    hFLp hb hb₀ (Real.one_le_cosh _) hbCut hbMass
  have hCont : Continuous (weightedCuspPartial S v) := UpperHalfPlane.continuous_im.smul
    ((continuous_radialFDeriv_of_local k dk hD hdk hr hCut f hLoc).clm_apply continuous_const)
  apply (hG.norm.const_mul (Real.cosh r * C)).mono' hCont.aestronglyMeasurable
  filter_upwards with z
  let a (w : ℍ) := cuspRadialArgument z.re z.im w.re w.im
  have h₁ : Integrable (fun w : ℍ => |dk (a w)| * ‖f w‖) :=
    integrable_weighted_radial_of_local hdk.abs (Real.one_le_cosh _) hpCut z
      (hLoc _ (isCompact_cuspRadialSublevel z (Real.one_le_cosh _))).norm
  have h₂ : Integrable (fun w : ℍ => b (a w) * ‖f w‖) :=
    integrable_weighted_radial_of_local hb (Real.one_le_cosh _) hbCut z
      (hLoc _ (isCompact_cuspRadialSublevel z (Real.one_le_cosh _))).norm
  have hEq : (∫ w : ℍ, b (a w) * ‖f w‖) = ‖G z‖ := by
    have hCast : G z = Complex.ofReal (∫ w : ℍ, b (a w) * ‖f w‖) := by
      change (∫ w : ℍ, (b (a w) : ℂ) * (‖f w‖ : ℂ)) = _
      exact (integral_congr_ae (Eventually.of_forall fun w => (Complex.ofReal_mul (b (a w)) ‖f w‖).symm)).trans
        (integral_ofReal (𝕜 := ℂ) (μ := volume) (f := fun w : ℍ => b (a w) * ‖f w‖))
    rw [hCast, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => mul_nonneg (hb₀ _) (norm_nonneg _))]
  change ‖weightedCuspPartial S v z‖ ≤ Real.cosh r * C * ‖G z‖
  calc
    _ ≤ Real.cosh r * ∫ w : ℍ, |dk (a w)| * ‖f w‖ :=
      weightedCuspPartial_radialSmoothing_le_of_fderiv k dk f hCut' z hv
        (radialFDeriv_of_local k dk hD hdk hr hCut f hLoc z).fderiv
        (integrable_radialDifferential_of_local dk hdk z hr hCut' (hLoc _ (isCompact_closedBall z r))) h₁
    _ ≤ Real.cosh r * ∫ w : ℍ, C * (b (a w) * ‖f w‖) := by
      apply mul_le_mul_of_nonneg_left (integral_mono h₁ (h₂.const_mul C) ?_) (zero_le_one.trans (Real.one_le_cosh _))
      intro w
      change |dk (a w)| * ‖f w‖ ≤ C * (b (a w) * ‖f w‖)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hbMajor _) (norm_nonneg _)
    _ = _ := by rw [integral_const_mul, hEq, mul_assoc]

theorem cuspRadialSmoothing_ambient_smoothCuspidal (N : ℕ) [NeZero N] (u : cuspDomainLp N)
    (k : ℝ → ℝ) (hk : ContDiff ℝ 1 k) (hk₀ : ∀ t, 0 ≤ k t) {r : ℝ} (hr : 0 ≤ r)
    (hCut : ∀ t > Real.cosh r, k t = 0)
    (hMass : cuspRadialSmoothing (fun t => (k t : ℂ)) (fun _ => 1) UpperHalfPlane.I = 1)
    (hMean : ∀ a : SL(2, ℤ), ∀ᵐ v ∂volume.restrict (Ioi (0 : ℝ)), automorphicCuspMean N a u v = 0) :
    SmoothCuspidal N (cuspRadialSmoothing (fun t => (k t : ℂ)) (automorphicMassRepresentative N u)) := by
  let f := automorphicMassRepresentative N u
  let S := cuspRadialSmoothing (fun t => (k t : ℂ)) f
  have hCont : Continuous S := cuspRadialSmoothing_ambient_continuous N u k hk hr hCut
  have hInv (g : Gamma0Perm N) (z : ℍ) : S (g • z) = S z := cuspRadialSmoothing_invariant N _ f
    (automorphicMassRepresentative_invariant N u) g z
  have hLoc (K : Set ℍ) (hK : IsCompact K) : IntegrableOn f K volume :=
    automorphicMassRepresentative_local_integrable N u hK
  have hD (t : ℝ) : HasDerivAt k (deriv k t) t := (hk.differentiable one_ne_zero t).hasDerivAt
  have hdk : Continuous (deriv k) := hk.continuous_deriv le_rfl
  refine ⟨hCont, hInv, fun z => (radialFDeriv_of_local k _ hD hdk hr hCut f hLoc z).differentiableAt,
    continuous_radialFDeriv_of_local k _ hD hdk hr hCut f hLoc, ?_,
    cuspRadialSmoothing_ambient_memLp N u k hk.continuous hk₀ (Real.one_le_cosh _) hCut hMass,
    cuspRadialSmoothing_ambient_partial_memLp N u k hk hr hCut (Or.inl rfl),
    cuspRadialSmoothing_ambient_partial_memLp N u k hk hr hCut (Or.inr rfl)⟩
  intro g y hy
  obtain ⟨a, rfl⟩ := modularPerm_surjective g
  let W := gamma0CuspWidth N a
  let F (x : ℝ) := S (a • upperFromCoordinates (x, y))
  have hF : Continuous F := hCont.comp
    ((continuous_const_smul (modularPerm a)).comp (continuous_horocycle hy))
  have hP : Function.Periodic F (W : ℝ) := gamma0_cuspWidth_periodic hInv a hy
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have hZero := cuspRadialSmoothing_automorphicCuspMean_zero N a u (fun t => (k t : ℂ))
    (Complex.continuous_ofReal.comp hk.continuous) (Real.one_le_cosh r)
    (fun t ht => by rw [hCut t ht, Complex.ofReal_zero]) hy (hMean a)
  change (∫ x in Ico (0 : ℝ) (W : ℝ), F x) = 0 at hZero
  have hStart : (∫ x in (0 : ℝ)..(0 + (W : ℝ)), F x) = 0 := by
    rw [zero_add, intervalIntegral.integral_of_le hW, ← integral_Ico_eq_integral_Ioc]
    exact hZero
  have hShift := (hP.intervalIntegral_add_eq (-(1 / 2)) 0).trans hStart
  obtain ⟨d, hd⟩ := gamma0CuspWidth_dvd N a
  have hFactor : (d : ℤ) • (W : ℝ) = (N : ℝ) := by
    rw [zsmul_eq_mul, Int.cast_natCast, hd, Nat.cast_mul]
    exact mul_comm _ _
  have hLong := hP.intervalIntegral_add_zsmul_eq (d : ℤ) (-(1 / 2))
    (fun s t => hF.intervalIntegrable s t)
  rw [hFactor, hShift, smul_zero] at hLong
  exact hLong

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspEisensteinComplement

-/
section
open Filter MeasureTheory Set
open scoped InnerProductSpace MatrixGroups Topology UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

theorem mem_cuspMassSubmodule_of_weakMean (N : ℕ) [NeZero N] (u : cuspDomainLp N)
    (hMean : ∀ a : SL(2, ℤ), ∀ᵐ v ∂volume.restrict (Ioi (0 : ℝ)), automorphicCuspMean N a u v = 0) :
    u ∈ cuspMassSubmodule N := by
  let r (j : ℕ) := (1 : ℝ) / ((j : ℝ) + 1)
  have hr : ∀ j, 0 < r j := fun _ => by dsimp [r]; positivity
  have hLim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose k hSmooth hPos hCut hMass using fun j => exists_normalized_cuspRadialKernel (hr j)
  have hk (j : ℕ) : ContDiff ℝ 1 (k j) := (hSmooth j).of_le (by norm_num)
  let A (j : ℕ) := ambientRadialLp N (k j) (hk j).continuous (hPos j) (Real.one_le_cosh _) (hCut j) (hMass j) u
  have hA (j : ℕ) : A j ∈ cuspMassSubmodule N := by
    let f : smoothCuspidalSpace N :=
      ⟨_, cuspRadialSmoothing_ambient_smoothCuspidal N u (k j) (hk j) (hPos j) (hr j).le (hCut j) (hMass j) hMean⟩
    exact (smoothCuspidalMass N f).property
  exact ((cuspEnergyAmbientEmbedding N).range.isClosed_topologicalClosure).mem_of_tendsto
    (ambientRadialLp_tendsto N k (fun j => (hk j).continuous) hLim (fun j => (hr j).le) hCut hPos hMass u)
    (Eventually.of_forall hA)

def incompleteEisensteinSpan (N : ℕ) [NeZero N] : Submodule ℂ (cuspDomainLp N) :=
  Submodule.span ℂ {w | ∃ (a : SL(2, ℤ)) (V : ℝ → ℂ) (hV : Continuous V) (b c : ℝ)
    (hb : 0 < b) (hSupp : ∀ y ∉ Icc b c, V y = 0),
    (memLp_incompleteEisensteinAtCusp N a hV hb hSupp).toLp (incompleteEisensteinAtCusp N a V) = w}

theorem cuspMassSubmodule_eq_incompleteEisenstein_orthogonal (N : ℕ) [NeZero N] :
    cuspMassSubmodule N = (incompleteEisensteinSpan N)ᗮ := by
  apply le_antisymm
  · have hSpan : incompleteEisensteinSpan N ≤ (cuspMassSubmodule N)ᗮ := by
      apply Submodule.span_le.2
      rintro _ ⟨a, V, hV, b, c, hb, hSupp, rfl⟩
      exact incompleteEisensteinAtCusp_mem_cusp_orthogonal N a hV hb hSupp
    intro u hu
    exact (Submodule.mem_orthogonal _ _).2 fun v hv =>
      (Submodule.mem_orthogonal' _ _).1 (hSpan hv) _ hu
  · intro u hu
    apply mem_cuspMassSubmodule_of_weakMean N u
    intro a
    apply automorphicCuspMean_ae_zero_of_incompleteEisenstein_orthogonal N a u
    intro V hV b c hb hSupp
    exact (Submodule.mem_orthogonal' _ _).1 hu _
      (Submodule.subset_span ⟨a, V, hV, b, c, hb, hSupp, rfl⟩)

theorem incompleteEisensteinSpan_closure_eq_cusp_orthogonal (N : ℕ) [NeZero N] :
    (incompleteEisensteinSpan N).topologicalClosure = (cuspMassSubmodule N)ᗮ := by
  rw [cuspMassSubmodule_eq_incompleteEisenstein_orthogonal, Submodule.orthogonal_orthogonal_eq_closure]

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R12Abel

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set R8Spectrum
open scoped MatrixGroups
def r12Abel (k : ℝ → ℂ) (t : ℂ) : ℂ :=
  4 * ∫ u : ℝ, Complex.exp (2*Complex.I*t*(u:ℂ)) * kuzAbelSlice k (Real.sinh u)

theorem r12_abel (P : 𝓢(ℂ,ℂ)) (ε : ℤ) (t : ℂ) :
    (Real.pi:ℂ) * r12Abel (r11SpecKernel P ε) t = r10RadialMultiplier ε P t := by
  have hh (u : ℝ) :
      kuzAbelSlice (r11SpecKernel P ε) (Real.sinh u) =
        kuzAbelSlice (kuzRadialFromPlane (P : ℂ → ℂ)) (r10Curve ε u) := by
    unfold kuzAbelSlice r11SpecKernel r10Curve
    apply integral_congr_ae
    filter_upwards with v
    by_cases h : ε = 1
    · simp only [h,ite_true]
      congr 1
      nlinarith [Real.cosh_sq_sub_sinh_sq u]
    · simp [h]
  unfold r12Abel r10RadialMultiplier
  simp_rw [hh]
  ring

theorem r12_raw_table {f : ℍ → ℂ} {t : ℝ} {A : ℤ → ℂ}
    (ha : rawExpansion f A t) {ε : ℤ} (he : |ε| = 1) :
    whittakerTable f ε (r8Unbar A ε t) (ordinaryK t) := by
  intro n hn y hy
  have h0 : ε ≠ 0 := by intro h; simp [h] at he
  have h1 : |((ε * (n:ℤ) : ℤ):ℝ)| = n := by
    rw [Int.cast_mul,abs_mul,← Int.cast_abs,he,Int.cast_one,one_mul,
      Int.cast_natCast,abs_of_nonneg (by positivity)]
  have hq : (Real.sqrt (Real.cosh (Real.pi*t)):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Real.cosh_pos _)).ne'
  rw [ha _ (mul_ne_zero h0 (by positivity)) _ hy,modeKernel,h1,r8Unbar,ordinaryK]
  push_cast
  field_simp
  <;> ring

def r12Term (k : ℝ → ℂ) (t : ℂ) (f : ℍ → ℂ) (A : GL (Fin 2) ℝ)
    (ε : ℤ) (m n : ℕ) (u : ℝ) :=
  (2 * (Real.sqrt ((m:ℝ)*n):ℂ) / (u:ℂ)) *
    (r12Abel k t * conj (horizontal f m (u/m)) *
      horizontal (fun z => f (A • z)) (ε*n) (u/n))

set_option maxHeartbeats 600000 in
theorem r12_term_eq {A : GL (Fin 2) ℝ} {B B' : ℕ → ℂ} {f : ℍ → ℂ}
    {ε : ℤ} {m n : ℕ} {u : ℝ} {K : ℝ → ℝ} (P : 𝓢(ℂ,ℂ)) (t : ℂ)
    (hl : whittakerTable f 1 B K) (hr : whittakerTable (fun z => f (A • z)) ε B' K)
    (hm : 0 < m) (hn : 0 < n) (hu : 0 < u) :
    r12Term (r11SpecKernel P ε) t f A ε m n u =
      r10RadialMultiplier ε P t / 4 * (conj (B m)*B' n) *
      ((8/(Real.pi:ℂ))*(K (2*Real.pi*u):ℂ)^2) := by
  have hL := hl m hm (u/m) (by positivity)
  rw [one_mul,show 2*Real.pi*m*(u/m) = 2*Real.pi*u by field_simp] at hL
  have hR := hr n hn (u/n) (by positivity)
  rw [show 2*Real.pi*n*(u/n) = 2*Real.pi*u by field_simp] at hR
  have hs : (Real.sqrt ((m:ℝ)*n):ℂ) * (Real.sqrt (u/m):ℂ) * (Real.sqrt (u/n):ℂ) = u := by
    rw [← Complex.ofReal_mul,← Complex.ofReal_mul,
      ← Real.sqrt_mul (by positivity),← Real.sqrt_mul (by positivity),
      show (m:ℝ)*n*(u/m)*(u/n) = u^2 by field_simp,Real.sqrt_sq hu.le]
  unfold r12Term
  rw [hL,hR,map_mul,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,← r12_abel]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,Complex.ofReal_ne_zero.mpr hu.ne']
  <;> ring_nf
  all_goals try rw [← hs] <;> ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R12Projection

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open R8Spectrum R9MS Set
open scoped MatrixGroups
namespace R9System
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) : Fintype p₀.E := p₀.fE
variable {r s : ℕ} {ε : ℤ} (D : R9System r s ε)

def W := let _ := D.mΩ; dyadicAtkinLehnerGL D.w.hr D.w.hw

def kernelSeries (k : ℝ → ℂ) (m n : ℕ) (u : ℝ) :=
  let _ := D.mΩ
  (∑' i : D.p.I, r12Term k (D.p.u (D.p.ord i)) (D.e.d.f i) D.W ε m n u) +
  (∑ i : D.p.E, r12Term k ((D.p.a (D.p.exc i):ℂ)*Complex.I) (D.e.d.g i) D.W ε m n u) +
  (∫ i, r12Term k (D.p.u i) (D.w.F i) D.W ε m n u ∂D.p.ν)

set_option maxHeartbeats 850000 in
theorem projection (P : 𝓢(ℂ,ℂ)) (he : |ε| = 1) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {u : ℝ} (hu : 0 < u) :
    let _ := D.mΩ
    D.kernelSeries (r11SpecKernel P ε) m n u = D.p.r11Common D.B D.B' P ε m n u := by
  let _ := D.mΩ
  dsimp only [kernelSeries,r11Common]
  refine congrArg₂ (·+·) (congrArg₂ (·+·) (tsum_congr fun i => ?_)
    (Finset.sum_congr rfl fun i _ => ?_)) (integral_congr_ae ?_)
  · rw [r11_reg _ hu]
    exact r12_term_eq P _ (D.e.d.ordTable i) (D.e.ordR i) hm hn hu
  · have ha : |D.p.a (D.p.exc i)| < 1/2 := by
      rw [abs_of_nonneg (D.p.excData i).2.2]; exact (D.e.exc i).2.1.2
    rw [r11_exc ha hu]
    exact r12_term_eq P _ (D.e.d.excTable i) (D.e.excR i) hm hn hu
  · filter_upwards [D.w.q.full] with i hi
    have hL := r12_raw_table (D.w.left i hi) (by norm_num : |(1:ℤ)| = 1)
    have hR := r12_raw_table (D.w.right i hi) he
    rw [← (D.w.table i hi).1] at hL
    rw [← (D.w.table i hi).2] at hR
    rw [r11_reg _ hu]
    exact r12_term_eq P _ hL hR hm hn hu
end R9System

open R12Ortho

def R12ProjectedInputs : Prop :=
  ∀ r s : ℕ, ∀ hr : Odd r, ∀ hs : Odd s, r.Coprime s → ∀ [NeZero (r*s)], ∃ M : Maass r s,
    ∀ ε : ℤ, ∀ he : |ε| = 1, ∀ P : 𝓢(ℂ,ℂ), IsKuzRadial (P : ℂ → ℂ) →
      ∀ m n : ℕ, 0 < m → ∀ hn : 0 < n, ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)),
        (M.system hr hs he).kernelSeries (r11SpecKernel P ε) m n u =
        r11SpecGeometric hr.pos (s:=s) (b:=M.b) (d:=M.d) (by simpa using M.hw) P ε m hn u

theorem R12ProjectedInputs.out (h : R12ProjectedInputs) : R11HeightInputs := by
  intro r s hr hs hc ε he hnz
  obtain ⟨M,hM⟩ := h r s hr hs hc
  refine ⟨M.system hr hs he,M.pair hr hs he,fun _ => M.complete hr hs he,?_⟩
  intro P hp m n hm hn
  filter_upwards [hM ε he P hp m n hm hn,ae_restrict_mem measurableSet_Ioi] with u h hu
  exact ((M.system hr hs he).projection P he hm hn hu).symm.trans h

theorem frozen_of_projected_maass (hl : R12Transfer) (ht : R12ProjectedInputs) : Frozen :=
  frozen_of_height hl ht.out
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R12Pair

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set R8Spectrum R9MS
open scoped MatrixGroups
namespace R12

def dx : Measure ℝ := volume.restrict (Ico 0 1)
instance : IsFiniteMeasure dx := by
  constructor
  simp [dx,Real.volume_Ico]

def circle (y x : ℝ) := upperFromCoordinates (x,y)
def character (m n : ℤ) (p : ℝ × ℝ) := cuspPhase m p.2 * cuspPhase (-n) p.1
def pair (A : GL (Fin 2) ℝ) (u v : ℝ) (m n : ℤ) (K : ℍ → ℍ → ℂ) (p : ℝ × ℝ) :=
  K (circle u p.2) (A • circle v p.1) * character m n p

def rankOne (a : ℂ) (f : ℍ → ℂ) (z w : ℍ) := a * conj (f z) * f w

theorem phaseConj (m : ℤ) (x : ℝ) : conj (cuspPhase (-m) x) = cuspPhase m x := by
  rw [cuspPhase,cuspPhase,← Complex.exp_conj]
  simp [map_mul,show conj (2:ℂ) = 2 by rw [show (2:ℂ)=1+1 by norm_num,map_add,map_one]]
  <;> ring_nf

theorem character_norm (m n : ℤ) (p : ℝ × ℝ) : ‖character m n p‖ = 1 := by
  simp [character,R10Petersson.cuspPhase_norm]

theorem character_cont (m n : ℤ) : Continuous (character m n) := by
  unfold character cuspPhase; fun_prop

theorem char_int (m n : ℤ) (hm : m ≠ 0) (c : ℂ) :
    (∫ p, c * character m n p ∂dx.prod dx) = 0 := by
  rw [integral_const_mul]
  have he : character m n = fun p => cuspPhase (-n) p.1 * cuspPhase m p.2 := by
    funext p; exact mul_comm _ _
  rw [he,integral_prod_mul]
  simp only [dx,integral_cuspPhase,ite_eq_right hm,mul_zero]

theorem rank_pair (A : GL (Fin 2) ℝ) (u v : ℝ) (m n : ℤ) (a : ℂ) (f : ℍ → ℂ) :
    (∫ p, pair A u v m n (rankOne a f) p ∂dx.prod dx) =
      a * conj (horizontal f m u) * horizontal (fun z => f (A • z)) n v := by
  let W (x : ℝ) := f (A • circle v x) * cuspPhase (-n) x
  let Z (x : ℝ) := f (circle u x) * cuspPhase (-m) x
  have he : pair A u v m n (rankOne a f) = fun p => W p.1 * (a * conj (Z p.2)) := by
    funext p
    simp only [pair,rankOne,character,W,Z,map_mul,phaseConj]
    ring
  rw [he,integral_prod_mul W (fun y => a * conj (Z y)),integral_const_mul,integral_conj,mul_comm]
  rfl

variable {ι : Type} [MeasurableSpace ι] {μ : Measure ι} {H : ι → ℂ} {F : ι → ℍ → ℂ}

def Normal (μ : Measure ι) (H : ι → ℂ) (F : ι → ℍ → ℂ) : Prop :=
  ∀ K : Set ℍ, IsCompact K → ∃ C : ℝ,
    ∀ z ∈ K, ∀ w ∈ K, Integrable (fun i => rankOne (H i) (F i) z w) μ ∧
      (∫ i, ‖rankOne (H i) (F i) z w‖ ∂μ) ≤ C

def block (μ : Measure ι) (H : ι → ℂ) (F : ι → ℍ → ℂ) (z w : ℍ) :=
  ∫ i, rankOne (H i) (F i) z w ∂μ

theorem Normal.int (h : Normal μ H F) (z w : ℍ) :
    Integrable (fun i => rankOne (H i) (F i) z w) μ := by
  obtain ⟨_,hK⟩ := h {z,w} ((Set.finite_singleton w).insert z).isCompact
  exact (hK z (by simp) w (by simp)).1

end R12
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R12Exchange

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set R8Spectrum R9MS
open scoped MatrixGroups
namespace R12

variable {ι : Type} [MeasurableSpace ι] {μ : Measure ι} [SFinite μ]
  {H : ι → ℂ} {F : ι → ℍ → ℂ}
theorem Normal.project (h : Normal μ H F) (hH : Measurable H)
    (hF : Measurable (Function.uncurry F))
    (A : GL (Fin 2) ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (m n : ℤ) :
    let g := fun i => H i * conj (horizontal (F i) m u) * horizontal (fun z => F i (A • z)) n v
    Integrable (pair A u v m n (block μ H F)) (dx.prod dx) ∧ Integrable g μ ∧
    (∫ p, pair A u v m n (block μ H F) p ∂dx.prod dx) = ∫ i, g i ∂μ := by
  let Z := circle u
  let W (x : ℝ) := A • circle v x
  have hZ : Continuous Z := continuous_horocycle hu
  have hW : Continuous W := (continuous_const_smul A).comp (continuous_horocycle hv)
  let S := Icc (0:ℝ) 1
  obtain ⟨C,hC⟩ := h ((Z '' S) ∪ (W '' S))
    ((isCompact_Icc.image hZ).union (isCompact_Icc.image hW))
  let f (p : ℝ × ℝ) (i : ι) := pair A u v m n (rankOne (H i) (F i)) p
  have hf : Measurable (Function.uncurry f) := by
    have hz : Measurable (fun p : (ℝ × ℝ) × ι => F p.2 (Z p.1.2)) :=
      hF.comp (measurable_snd.prodMk (hZ.measurable.comp (measurable_snd.comp measurable_fst)))
    have hw : Measurable (fun p : (ℝ × ℝ) × ι => F p.2 (W p.1.1)) :=
      hF.comp (measurable_snd.prodMk (hW.measurable.comp (measurable_fst.comp measurable_fst)))
    exact (((hH.comp measurable_snd).mul (Complex.continuous_conj.measurable.comp hz)).mul hw).mul
      ((character_cont m n).measurable.comp measurable_fst)
  have hAe : ∀ᵐ p ∂dx.prod dx,
      Integrable (f p) μ ∧ (∫ i, ‖f p i‖ ∂μ) ≤ C := by
    have hu' : ∀ᵐ x ∂dx, x ∈ S :=
      (ae_restrict_mem measurableSet_Ico).mono (fun _ hx => Ico_subset_Icc_self hx)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu',
      Measure.quasiMeasurePreserving_snd.ae hu'] with p hx hy
    obtain ⟨hi,hb⟩ := hC (Z p.2) (Or.inl (mem_image_of_mem _ hy))
      (W p.1) (Or.inr (mem_image_of_mem _ hx))
    refine ⟨hi.mul_const _,?_⟩
    simpa only [f,pair,norm_mul,character_norm,mul_one,Z,W] using hb
  have hi : Integrable (Function.uncurry f) ((dx.prod dx).prod μ) := by
    refine (integrable_prod_iff hf.aestronglyMeasurable).mpr ⟨hAe.mono fun _ h => h.1,
      (integrable_const C).mono' hf.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_⟩
    filter_upwards [hAe] with p hp
    rw [Real.norm_of_nonneg (integral_nonneg fun i => norm_nonneg _)]
    exact hp.2
  have hb : pair A u v m n (block μ H F) = fun p => ∫ i, f p i ∂μ := by
    funext p
    simp only [f,pair,block,integral_mul_const]
  dsimp only
  rw [hb]
  have hj := hi.swap.integral_prod_left
  change Integrable (fun i => ∫ p, f p i ∂dx.prod dx) μ at hj
  simp only [f,rank_pair] at hj
  refine ⟨hi.integral_prod_left,hj,?_⟩
  rw [integral_integral_swap hi]
  simp only [f,rank_pair]
end R12
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R12Normal

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set R8Spectrum R9MS
open scoped MatrixGroups
namespace R12

variable {ι : Type} [MeasurableSpace ι] {μ : Measure ι}
  {H : ι → ℂ} {F : ι → ℍ → ℂ}

  
def Diagonal (μ : Measure ι) (H : ι → ℂ) (F : ι → ℍ → ℂ) : Prop :=
  ∀ K : Set ℍ, IsCompact K → ∃ C : ℝ,
    ∀ z ∈ K, Integrable (fun i => ‖H i‖ * ‖F i z‖^2) μ ∧
      (∫ i, ‖H i‖ * ‖F i z‖^2 ∂μ) ≤ C

theorem Diagonal.normal (h : Diagonal μ H F) (hH : Measurable H)
    (hF : Measurable (Function.uncurry F)) : Normal μ H F := by
  intro K hK
  obtain ⟨C,hC⟩ := h K hK
  refine ⟨2*C,fun z hz w hw => ?_⟩
  have hm (u : ℍ) : Measurable (fun i => F i u) :=
    hF.comp (measurable_id.prodMk measurable_const)
  have hr : Measurable (fun i => rankOne (H i) (F i) z w) :=
    (hH.mul (Complex.continuous_conj.measurable.comp (hm z))).mul (hm w)
  have hle (i) : ‖rankOne (H i) (F i) z w‖ ≤
      ‖H i‖*‖F i z‖^2 + ‖H i‖*‖F i w‖^2 := by
    simp only [rankOne,norm_mul,RCLike.norm_conj,← mul_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖F i z‖-‖F i w‖)]) (norm_nonneg _)
  obtain ⟨hi,he⟩ := hC z hz
  obtain ⟨hj,hf⟩ := hC w hw
  have hi' := (hi.add hj).mono' hr.aestronglyMeasurable (Eventually.of_forall hle)
  refine ⟨hi',(integral_mono hi'.norm (hi.add hj) hle).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hi hj]
  linarith

theorem finite_diag [Fintype ι] [MeasurableSingletonClass ι]
    (H : ι → ℂ) (hc : ∀ i, Continuous (F i)) : Diagonal Measure.count H F := by
  intro K hK
  have h : Continuous (fun z => ∑ i, ‖H i‖ * ‖F i z‖^2) :=
    continuous_finsetSum _ (fun i _ => continuous_const.mul ((hc i).norm.pow 2))
  obtain ⟨C,hC⟩ := hK.bddAbove_image h.continuousOn
  refine ⟨C,fun z hz => ⟨?_,?_⟩⟩
  · exact Integrable.of_finite
  · rw [MeasureTheory.integral_count]
    exact hC (mem_image_of_mem _ hz)

theorem abel_meas {k : ℝ → ℂ} (hk : Continuous k) : Measurable (r12Abel k) := by
  have hS : Measurable (fun t : ℝ => kuzAbelSlice k (Real.sinh t)) := by
    have hm : Measurable (fun p : ℝ × ℝ => k ((Real.sinh p.1)^2+p.2^2)) := hk.measurable.comp (by fun_prop)
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hm : Measurable (fun p : ℂ × ℝ => Complex.exp (2*Complex.I*p.1*(p.2:ℂ)) *
      kuzAbelSlice k (Real.sinh p.2)) :=
    Measurable.mul (by fun_prop) (hS.comp measurable_snd)
  exact measurable_const.mul hm.stronglyMeasurable.integral_prod_right'.measurable

theorem count_meas [Countable ι] [MeasurableSingletonClass ι] (h : ∀ i, Continuous (F i)) :
    Measurable (Function.uncurry F) := measurable_from_prod_countable_right (fun x => (h x).measurable)
end R12
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11SpecTranslate

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Set Complex MeasureTheory Filter
open scoped SchwartzMap UpperHalfPlane MatrixGroups
open BilateralLocal.Petersson R10Petersson
noncomputable section

private theorem int_bound : Summable (fun j : ℤ => ((1 + |(j:ℝ)|)^2)⁻¹) := by
  have h := (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).comp_injective Nat.succ_injective
  have h' : Summable (fun d : ℕ => ((1 + (d:ℝ))^2)⁻¹) := by
    simpa only [Function.comp_def,Nat.cast_succ,add_comm] using h
  apply Summable.of_nat_of_neg_add_one
  · simpa using h'
  · convert h'.comp_injective Nat.succ_injective using 1
    funext d
    push_cast
    simp only [abs_neg,abs_of_nonneg (show 0 ≤ (d:ℝ)+1 by positivity),Function.comp_def,Nat.cast_succ]

private theorem shift_bound (a : ℝ) {y : ℝ} (hy : 0 < y) (j : ℤ) :
    (1 + ((a + (j:ℝ))/y)^2)⁻¹ ≤
      (8+2*y^2) * ((1+|((j+⌊a⌋:ℤ):ℝ)|)^2)⁻¹ := by
  let A := a+(j:ℝ)
  have h : |((j+⌊a⌋:ℤ):ℝ)| ≤ |A|+1 := by
    rw [Int.cast_add,abs_le]
    constructor <;> dsimp only [A] <;>
      linarith [Int.floor_le a,Int.lt_floor_add_one a,le_abs_self (a+j),neg_le_abs (a+j)]
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h' : (1+|((j+⌊a⌋:ℤ):ℝ)|)^2 ≤ (2+|A|)^2 := by
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  refine h'.trans ?_
  have h'' : (2+|A|)^2 ≤ 8+2*A^2 := by nlinarith [sq_abs A,sq_nonneg (2-|A|)]
  refine h''.trans ?_
  change _ ≤ (8+2*y^2)*(1+(A/y)^2)
  field_simp
  nlinarith only [sq_nonneg A,sq_nonneg (y^2)]

def r11SpecCap (z w : ℍ) : ℝ :=
  (4/z.im)^2 * w.im^2 * (1+((z.re-w.re)/z.im)^2)⁻¹

theorem r11_spec_cap_nonneg (z w : ℍ) : 0 ≤ r11SpecCap z w := by
  unfold r11SpecCap
  positivity

theorem r11_spec_translate {y : ℝ} (hy : 0 < y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : ℍ) (X : ℝ),
      let F (j : ℤ) := (4/y)^2 * w.im^2 * (1+((X-w.re+(j:ℝ))/y)^2)⁻¹
      Summable F ∧ (∑' j, F j) ≤ C*w.im^2 := by
  let A := (4/y)^2
  let b (j : ℤ) := ((1 + |(j:ℝ)|)^2)⁻¹
  have hb : Summable b := int_bound
  have hA : 0 ≤ A := sq_nonneg _
  have hB : 0 ≤ ∑' j, b j := tsum_nonneg (fun j => by unfold b; positivity)
  refine ⟨A*(8+2*y^2)*(∑' j, b j),by positivity,fun w X => ?_⟩
  let e := Equiv.addRight ⌊X-w.re⌋
  have hs := (hb.comp_injective e.injective).mul_left (A*w.im^2*(8+2*y^2))
  have h (j : ℤ) : A*w.im^2*(1+((X-w.re+(j:ℝ))/y)^2)⁻¹ ≤
      A*w.im^2*(8+2*y^2)*(b (e j)) := by
    rw [mul_assoc (A*w.im^2)]
    exact mul_le_mul_of_nonneg_left (shift_bound (X-w.re) hy j) (by positivity)
  have hsum := hs.of_nonneg_of_le (fun _ => by positivity) h
  refine ⟨hsum,(hsum.tsum_le_tsum h hs).trans_eq ?_⟩
  rw [tsum_mul_left]
  simp only [e.tsum_eq b]
  ring

theorem r11_spec_cap_decay (z w : ℍ) :
    (1 + (cuspRadialArgument w.re w.im z.re z.im - 1)/2)⁻¹ ^ 2 ≤ r11SpecCap z w := by
  let t := ((z.re-w.re)^2+(z.im-w.im)^2)/(4*z.im*w.im)
  have hz := z.im_pos
  have hw := w.im_pos
  have ht : 0 ≤ t := by unfold t; positivity
  have harg : (cuspRadialArgument w.re w.im z.re z.im - 1)/2 = t := by
    unfold t cuspRadialArgument
    field_simp
    ring
  let B := 1 + ((z.re-w.re)/z.im)^2
  have hB : 1 ≤ B := le_add_of_nonneg_right (sq_nonneg _)
  have hpos : 0 < B := zero_lt_one.trans_le hB
  have hAB : B ≤ (4/z.im*w.im)*(1+t) := by
    unfold B t
    field_simp
    nlinarith only [sq_nonneg w.im,mul_nonneg hz.le hw.le]
  have hC : B ≤ (4/z.im*w.im)^2 * (1+t)^2 := by
    rw [← mul_pow]
    nlinarith only [hAB,hB]
  unfold r11SpecCap
  rw [harg,inv_pow,← one_div,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) hpos,
    one_mul,← mul_pow]
  exact hC

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11SpecGroup

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Set Complex MeasureTheory Filter
open scoped SchwartzMap UpperHalfPlane MatrixGroups
open BilateralLocal.Petersson R10Petersson
noncomputable section

abbrev R11SpecClass (N : ℕ) := Quotient (QuotientGroup.rightRel (gamma0Infinity N))

def r11SpecOrbit (N : ℕ) (k : ℝ → ℂ) (z w : ℍ) : ℂ :=
  ∑' γ : Gamma0Perm N, k ((cuspRadialArgument (γ • w).re (γ • w).im z.re z.im - 1)/2)

theorem r11_spec_translation (N : ℕ) (j : ℤ) (z : ℍ) :
    gamma0Translation N ^ j • z = ModularGroup.T ^ j • z := by
  change ((gamma0Translation N ^ j : Gamma0Perm N) : ModularPermGroup) • z = _
  rw [Subgroup.coe_zpow]
  change (modularPerm ModularGroup.T ^ j) • z = _
  rw [modularPerm_zpow, modularPerm_smul]

def r11SpecShift (N : ℕ) : ℤ ≃ gamma0Infinity N :=
  Equiv.ofBijective (fun j => ⟨gamma0Translation N ^ (-j), Subgroup.zpow_mem_zpowers _ _⟩) (by
    constructor
    · intro j k hjk
      have h := congrArg (fun g : gamma0Infinity N => ((g:Gamma0Perm N) • UpperHalfPlane.I).re) hjk
      change (gamma0Translation N ^ (-j) • UpperHalfPlane.I).re =
        (gamma0Translation N ^ (-k) • UpperHalfPlane.I).re at h
      simpa only [r11_spec_translation,ModularGroup.re_T_zpow_smul, add_right_inj,Int.cast_inj,neg_inj] using h
    · intro g
      obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp g.property
      exact ⟨-k,Subtype.ext (by simpa only [neg_neg] using hk)⟩)

def r11SpecGroup (N : ℕ) : (R11SpecClass N × ℤ) ≃ Gamma0Perm N :=
  (Equiv.prodCongr (Equiv.refl _) (r11SpecShift N)).trans
    ((Equiv.prodComm _ _).trans (Equiv.ofBijective _ (rightCosetRep_bijective _)))

theorem r11_spec_group_apply (N : ℕ) (i : R11SpecClass N) (j : ℤ) (w : ℍ) :
    r11SpecGroup N (i,j) • w =
      ModularGroup.T ^ (-j) • (rightCosetRep (gamma0Infinity N) i • w) := by
  change (gamma0Translation N ^ (-j) * rightCosetRep (gamma0Infinity N) i) • w = _
  rw [mul_smul,r11_spec_translation]

theorem r11_spec_class_height (N : ℕ) (w : ℍ) :
    Summable (fun i : R11SpecClass N => (rightCosetRep (gamma0Infinity N) i • w).im ^ 2) := by
  let e := (orientedPrimitiveRowOptionEquiv N).symm.trans (normalizedCuspClassEquiv N)
  rw [← e.summable_iff]
  have hs : Summable (fun p : EisensteinOrientedPrimitiveRow N => ‖eisensteinLatticeTerm w 2 p.val‖) :=
    (summable_norm_eisensteinLatticeTerm w (s:=2) (by norm_num)).comp_injective Subtype.val_injective
  refine hs.congr ?_
  intro p
  rw [← r11_spec_height]
  let L := gamma0Infinity N
  let a := rightCosetRep L (e p)
  let b := gamma0PermHom N (orientedPrimitiveRowRepresentative N p)
  have hab : Quotient.mk (QuotientGroup.rightRel L) a = Quotient.mk (QuotientGroup.rightRel L) b :=
    Quotient.out_eq (e p)
  obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp (QuotientGroup.rightRel_apply.mp (Quotient.exact hab))
  have he : b = gamma0Translation N ^ j * a := by rw [hj]; group
  change (b • w).im ^ 2 = (a • w).im ^ 2
  rw [he,mul_smul,r11_spec_translation,ModularGroup.im_T_zpow_smul]

theorem r11_spec_class_majorant (N : ℕ) (z w : ℍ) :
    Summable (fun γ : Gamma0Perm N => r11SpecCap z (γ • w)) := by
  obtain ⟨C,_,h⟩ := r11_spec_translate z.im_pos
  rw [← (r11SpecGroup N).summable_iff]
  apply (summable_prod_of_nonneg (fun _ => r11_spec_cap_nonneg _ _)).mpr
  let W (i : R11SpecClass N) := rightCosetRep (gamma0Infinity N) i • w
  have he (i : R11SpecClass N) (j : ℤ) :
      r11SpecCap z (r11SpecGroup N (i,j) • w) =
      (4/z.im)^2*(W i).im^2 * (1+((z.re-(W i).re+(j:ℝ))/z.im)^2)⁻¹ := by
    rw [r11SpecCap,r11_spec_group_apply,ModularGroup.re_T_zpow_smul,ModularGroup.im_T_zpow_smul]
    unfold W
    push_cast
    ring_nf
  simp only [he]
  refine ⟨fun i => (h (W i) z.re).1,?_⟩
  exact ((r11_spec_class_height N w).mul_left C).of_nonneg_of_le
    (fun _ => tsum_nonneg (fun _ => by positivity)) (fun i => (h (W i) z.re).2)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R12Pretrace

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set R8Spectrum R9MS
open scoped MatrixGroups
namespace R12

variable {r s : ℕ} {ε : ℤ} (D : R9System r s ε) (k : ℝ → ℂ)
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) : Fintype p₀.E := p₀.fE

def hO (i : @R8Spectrum.I D.Ω D.mΩ D.p) := let _ := D.mΩ; r12Abel k (D.p.u (D.p.ord i))
def hE (i : @R8Spectrum.E D.Ω D.mΩ D.p) := let _ := D.mΩ; r12Abel k ((D.p.a (D.p.exc i):ℂ)*Complex.I)
def hC (i : D.Ω) := let _ := D.mΩ; r12Abel k (D.p.u i)

 
 
def Pretrace : Prop :=
  let _ := D.mΩ
  let _ : MeasurableSpace D.p.I := ⊤
  let _ : MeasurableSpace D.p.E := ⊤
  Diagonal Measure.count (hO D k) D.e.d.f ∧ Diagonal D.p.ν (hC D k) D.w.F ∧
    ∃ c : ℂ, ∀ z w : ℍ, r11SpecOrbit (r*s) k z w = c +
      block Measure.count (hO D k) D.e.d.f z w +
      block Measure.count (hE D k) D.e.d.g z w +
      block D.p.ν (hC D k) D.w.F z w

def scaled (A : GL (Fin 2) ℝ) (ε : ℤ) (m n : ℕ) (u : ℝ) (K : ℍ → ℍ → ℂ) :=
  (2 * (Real.sqrt ((m:ℝ)*n):ℂ) / (u:ℂ)) *
    ∫ p, pair A (u/m) (u/n) m (ε*n) K p ∂dx.prod dx

set_option maxHeartbeats 1200000 in
theorem Pretrace.scaled_eq [NeZero (r*s)] (hk : Continuous k)
    (hp : let _ := D.mΩ; D.w.PairInput PhysicalPair)
    (h : Pretrace D k) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {u : ℝ} (hu : 0 < u) :
    scaled D.W ε m n u (r11SpecOrbit (r*s) k) = D.kernelSeries k m n u := by
  let _ := D.mΩ
  let _ : MeasurableSpace D.p.I := ⊤
  let _ : MeasurableSpace D.p.E := ⊤
  let _ : DiscreteMeasurableSpace D.p.I := ⟨fun _ => trivial⟩
  let _ : DiscreteMeasurableSpace D.p.E := ⟨fun _ => trivial⟩
  let _ := D.p.countableI
  let _ := D.w.q.sfinite
  have hG : D.w.PairInput GreenPair := fun a b => PhysicalPair.greenPair (hp a b)
  have hf := (D.w.incoming (D.w.family hG)).joint
  have hc : Measurable (hC D k) :=
    (abel_meas hk).comp (Complex.continuous_ofReal.measurable.comp D.p.mu)
  have ho := measurable_of_countable (hO D k)
  have he := measurable_of_countable (hE D k)
  have hfO := count_meas D.e.d.ordGram.cont
  have hfE := count_meas D.e.d.excGram.cont
  obtain ⟨h₁,h₂,c,hc'⟩ := h
  have h₃ := finite_diag (hE D k) D.e.d.excGram.cont
  have hy : 0 < u/m := by positivity
  have hv : 0 < u/n := by positivity
  obtain ⟨ao,bo,co⟩ := (h₁.normal ho hfO).project ho hfO D.W hy hv m (ε*n)
  obtain ⟨ae,be,ce⟩ := (h₃.normal he hfE).project he hfE D.W hy hv m (ε*n)
  obtain ⟨ac,bc,cc⟩ := (h₂.normal hc hf).project hc hf D.W hy hv m (ε*n)
  have hi : Integrable (fun p => c * character m (ε*n) p) (dx.prod dx) := by
    refine (integrable_const ‖c‖).mono' (measurable_const.mul
      (character_cont m (ε*n)).measurable).aestronglyMeasurable ?_
    exact Eventually.of_forall (by intro p; simp [norm_mul,character_norm])
  let pr := pair D.W (u/m) (u/n) m (ε*n)
  have hEq : pr (r11SpecOrbit (r*s) k) =
      (fun p => c * character m (ε*n) p) +
      pr (block Measure.count (hO D k) D.e.d.f) +
      pr (block Measure.count (hE D k) D.e.d.g) +
      pr (block D.p.ν (hC D k) D.w.F) := by
    funext p
    simp only [pr,pair,hc',Pi.add_apply,add_mul]
  unfold scaled
  change _ * (∫ p, pr (r11SpecOrbit (r*s) k) p ∂dx.prod dx) = _
  rw [hEq,integral_add' ((hi.add ao).add ae) ac,integral_add' (hi.add ao) ae,
    integral_add' hi ao,char_int _ _ (by positivity),zero_add,co,ce,cc,
    integral_countable bo,MeasureTheory.integral_count]
  simp only [Measure.real,Measure.count_singleton,ENNReal.toReal_one,one_smul,
    mul_add,← tsum_mul_left,Finset.mul_sum,← integral_const_mul]
  rfl
end R12
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11SpecRadial

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Set Complex MeasureTheory Filter
open scoped SchwartzMap UpperHalfPlane MatrixGroups Topology
open BilateralLocal.Petersson R10Petersson
noncomputable section

theorem cuspRadialArgument_symm (x y u v : ℝ) :
    cuspRadialArgument x y u v = cuspRadialArgument u v x y := by
  unfold cuspRadialArgument
  ring_nf

theorem cuspRadialArgument_eq_normSq (z w : ℍ) :
    cuspRadialArgument z.re z.im w.re w.im = 1 + Complex.normSq ((z : ℂ) - (w : ℂ)) / (2 * z.im * w.im) := by
  rw [cuspRadialArgument, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  change ((z.re - w.re) ^ 2 + z.im ^ 2 + w.im ^ 2) / (2 * z.im * w.im) =
    1 + ((z.re - w.re) * (z.re - w.re) + (z.im - w.im) * (z.im - w.im)) / (2 * z.im * w.im)
  field_simp [z.im_pos.ne', w.im_pos.ne']
  ring
  
theorem cuspRadialArgument_smul (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val) (z w : ℍ) :
    cuspRadialArgument (g • z).re (g • z).im (g • w).re (g • w).im = cuspRadialArgument z.re z.im w.re w.im := by
  have hZ := UpperHalfPlane.denom_ne_zero g z
  have hW := UpperHalfPlane.denom_ne_zero g w
  have hDiff : ((g • z : ℍ) : ℂ) - ((g • w : ℍ) : ℂ) =
      (g.det.val : ℂ) * ((z : ℂ) - (w : ℂ)) / (UpperHalfPlane.denom g z * UpperHalfPlane.denom g w) := by
    rw [UpperHalfPlane.coe_smul_of_det_pos hg, UpperHalfPlane.coe_smul_of_det_pos hg]
    field_simp [hZ, hW]
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, Matrix.GeneralLinearGroup.val_det_apply,
      Matrix.det_fin_two, Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  rw [cuspRadialArgument_eq_normSq, cuspRadialArgument_eq_normSq, hDiff,
    UpperHalfPlane.im_smul_eq_div_normSq, UpperHalfPlane.im_smul_eq_div_normSq, abs_of_pos hg,
    Complex.normSq_div, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal]
  field_simp [z.im_pos.ne', w.im_pos.ne', hg.ne',
    (Complex.normSq_pos.mpr hZ).ne', (Complex.normSq_pos.mpr hW).ne']
theorem cuspRadialArgument_modular_invariant (g : ModularPermGroup) (z w : ℍ) :
    cuspRadialArgument (g • z).re (g • z).im (g • w).re (g • w).im =
      cuspRadialArgument z.re z.im w.re w.im := by
  obtain ⟨a, rfl⟩ := modularPerm_surjective g
  simp only [modularPerm_smul, ModularGroup.sl_moeb]
  apply cuspRadialArgument_smul
  simp

def r11SpecD (z w : ℍ) := cuspRadialArgument z.re z.im w.re w.im

theorem r11_spec_D_one (z : ℍ) : r11SpecD z z = 1 := by
  simp [r11SpecD,cuspRadialArgument_eq_normSq]

theorem r11_spec_D_ge (z w : ℍ) : 1 ≤ r11SpecD z w := by
  rw [r11SpecD,cuspRadialArgument_eq_normSq]
  exact le_add_of_nonneg_right (div_nonneg (Complex.normSq_nonneg _)
    (mul_nonneg (mul_nonneg (by norm_num) z.im_pos.le) w.im_pos.le))

theorem r11_spec_D_cont : Continuous (fun p : ℍ × ℍ => r11SpecD p.1 p.2) := by
  unfold r11SpecD cuspRadialArgument
  have hz : Continuous (fun p : ℍ × ℍ => p.1.re) := UpperHalfPlane.continuous_re.comp continuous_fst
  have hw : Continuous (fun p : ℍ × ℍ => p.2.re) := UpperHalfPlane.continuous_re.comp continuous_snd
  have hy : Continuous (fun p : ℍ × ℍ => p.1.im) := UpperHalfPlane.continuous_im.comp continuous_fst
  have hv : Continuous (fun p : ℍ × ℍ => p.2.im) := UpperHalfPlane.continuous_im.comp continuous_snd
  exact ((((hz.sub hw).pow 2).add (hy.pow 2)).add (hv.pow 2)).div ((hy.const_mul 2).mul hv)
    (fun p => (mul_pos (mul_pos (by norm_num) p.1.im_pos) p.2.im_pos).ne')

theorem r11_spec_triangle (z v w : ℍ) :
    r11SpecD z w ≤ 8 * r11SpecD z v * r11SpecD v w := by
  let A := (z.re-v.re)^2+z.im^2+v.im^2
  let B := (v.re-w.re)^2+v.im^2+w.im^2
  let C := (z.re-w.re)^2+z.im^2+w.im^2
  have ha : v.im^2 ≤ A := by unfold A; nlinarith [sq_nonneg (z.re-v.re)]
  have hb : v.im^2 ≤ B := by unfold B; nlinarith [sq_nonneg (v.re-w.re)]
  have hc : C ≤ 2*A+2*B := by
    unfold A B C
    nlinarith [sq_nonneg (z.re-2*v.re+w.re)]
  have hz := z.im_pos
  have hw := w.im_pos
  have hv := v.im_pos
  change C/(2*z.im*w.im) ≤ 8*(A/(2*z.im*v.im))*(B/(2*v.im*w.im))
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg v.im),
    mul_le_mul_of_nonneg_left ha ((sq_nonneg _).trans hb),
    mul_le_mul_of_nonneg_left hb ((sq_nonneg _).trans ha)]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11SpecUniform

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Set Complex MeasureTheory Filter
open scoped SchwartzMap UpperHalfPlane MatrixGroups Topology
open BilateralLocal.Petersson R10Petersson
noncomputable section

theorem r11_spec_near (P : 𝓢(ℂ,ℂ)) (ε : ℤ) (z w z' w' : ℍ)
    {R : ℝ} (hR : 1 ≤ R) (h : r11SpecD w z ≤ R * r11SpecD w' z') :
    ‖r11SpecKernel P ε ((r11SpecD w' z'-1)/2)‖ ≤
      (r11SpecDecay P * R^2) * r11SpecCap z w := by
  let A := 1 + (r11SpecD w z-1)/2
  let B := (r11SpecD w' z'-1)/2 + (if ε=1 then (1:ℝ) else 0)
  have hA : 0 < A := by unfold A; linarith [r11_spec_D_ge w z]
  have ht : 0 ≤ (if ε=1 then (1:ℝ) else 0) := by split <;> norm_num
  have hB : 0 ≤ B := add_nonneg (by linarith [r11_spec_D_ge w' z']) ht
  have hab : A ≤ R*(1+B) := by
    unfold A B
    linarith only [h,hR,mul_nonneg (zero_le_one.trans hR) ht]
  have hcap : A⁻¹^2 ≤ r11SpecCap z w := r11_spec_cap_decay z w
  have hD := r11_spec_decay_nonneg P
  change ‖kuzRadialFromPlane (P : ℂ → ℂ) B‖ ≤ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcap (by positivity))
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  have hh := pow_le_pow_left₀ hA.le hab 2
  rw [mul_pow] at hh
  refine (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans ?_
  rw [mul_assoc,mul_comm (r11SpecDecay P)]
  exact mul_le_mul_of_nonneg_left (r11_spec_decay P hB) (sq_nonneg _)

theorem r11_spec_orbit_summable (N : ℕ) (P : 𝓢(ℂ,ℂ)) (ε : ℤ) (z w : ℍ) :
    Summable (fun γ : Gamma0Perm N =>
      ‖r11SpecKernel P ε ((cuspRadialArgument (γ • w).re (γ • w).im z.re z.im-1)/2)‖) := by
  exact ((r11_spec_class_majorant N z w).mul_left (r11SpecDecay P * 1^2)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun γ =>
      r11_spec_near P ε z (γ • w) z (γ • w) le_rfl (by simp))

private theorem dcomp {f g : ℍ × ℍ → ℍ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun p => r11SpecD (f p) (g p)) :=
  by
    have hc := r11_spec_D_cont.comp (hf.prodMk hg)
    simp only [Function.comp_def] at hc
    exact hc

set_option maxHeartbeats 500000 in
theorem r11_spec_orbit_continuous (N : ℕ) (P : 𝓢(ℂ,ℂ)) (ε : ℤ) :
    Continuous (fun p : ℍ × ℍ => r11SpecOrbit N (r11SpecKernel P ε) p.1 p.2) := by
  let F (γ : Gamma0Perm N) (p : ℍ × ℍ) :=
    r11SpecKernel P ε ((r11SpecD (γ • p.2) p.1-1)/2)
  have hF (γ : Gamma0Perm N) : Continuous (F γ) := by
    have hw : Continuous (fun p : ℍ × ℍ => γ • p.2) :=
      (show Continuous (fun z : ℍ => (γ:ModularPermGroup) • z) from continuous_const_smul _).comp continuous_snd
    have hc : Continuous (fun p : ℍ × ℍ => r11SpecD (γ • p.2) p.1) :=
      dcomp hw continuous_fst
    unfold F r11SpecKernel kuzRadialFromPlane
    fun_prop
  rw [continuous_iff_continuousAt]
  intro p
  let K := {q : ℍ × ℍ | r11SpecD p.2 q.2 < 2 ∧ r11SpecD q.1 p.1 < 2}
  have hK : K ∈ 𝓝 p := by
    have hw : Continuous (fun q : ℍ × ℍ => r11SpecD p.2 q.2) :=
      dcomp (continuous_const (y:=p.2)) continuous_snd
    have hz : Continuous (fun q : ℍ × ℍ => r11SpecD q.1 p.1) :=
      dcomp continuous_fst (continuous_const (y:=p.1))
    have h1 : ∀ᶠ q in 𝓝 p, r11SpecD p.2 q.2 < 2 :=
      hw.continuousAt (Iio_mem_nhds (show r11SpecD p.2 p.2 < 2 by rw [r11_spec_D_one]; norm_num))
    have h2 : ∀ᶠ q in 𝓝 p, r11SpecD q.1 p.1 < 2 :=
      hz.continuousAt (Iio_mem_nhds (show r11SpecD p.1 p.1 < 2 by rw [r11_spec_D_one]; norm_num))
    exact h1.and h2
  let B := fun γ : Gamma0Perm N => (r11SpecDecay P * 256^2) * r11SpecCap p.1 (γ • p.2)
  have hs : Summable B := (r11_spec_class_majorant N p.1 p.2).mul_left _
  have h (γ : Gamma0Perm N) : ∀ q ∈ K, ‖F γ q‖ ≤ B γ := by
    intro q hq
    refine r11_spec_near P ε p.1 (γ • p.2) q.1 (γ • q.2) (by norm_num : (1:ℝ) ≤ 256) ?_
    have h1 := r11_spec_triangle (γ • p.2) (γ • q.2) p.1
    rw [show r11SpecD (γ • p.2) (γ • q.2) = r11SpecD p.2 q.2 from
      cuspRadialArgument_modular_invariant (γ:ModularPermGroup) _ _] at h1
    have h2 := r11_spec_triangle (γ • q.2) q.1 p.1
    have h3 : r11SpecD p.2 q.2 ≤ 2 := hq.1.le
    have h4 : r11SpecD q.1 p.1 ≤ 2 := hq.2.le
    linarith only [h1,h2,
      mul_le_mul_of_nonneg_right h3 (zero_le_one.trans (r11_spec_D_ge (γ • q.2) p.1)),
      mul_le_mul_of_nonneg_left h4 (zero_le_one.trans (r11_spec_D_ge (γ • q.2) q.1))]
  exact ((continuousOn_tsum (fun γ => (hF γ).continuousOn) hs h) p (mem_of_mem_nhds hK)).continuousAt hK

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11SpecInnerBound

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Set Complex MeasureTheory Filter
open scoped SchwartzMap UpperHalfPlane MatrixGroups Topology
open BilateralLocal.Petersson R10Petersson
noncomputable section

theorem r11_spec_inner_bound (P : 𝓢(ℂ,ℂ)) (hp : IsKuzRadial (P : ℂ → ℂ)) (ε m : ℤ)
    {y : ℝ} (hy : 0 < y) :
    ∃ C : ℝ, ∀ z : ℍ, let f (X : ℝ) := r11SpecRaw (r11SpecKernel P ε) z y X * cuspPhase m X
      IntegrableOn f (Ico (0:ℝ) 1) ∧ (∫ X in Ico (0:ℝ) 1, ‖f X‖) ≤ C*z.im^2 := by
  let A := r11SpecDecay P * (4/y)^2
  let b (X : ℝ) := (1+(X/y)^2)⁻¹
  have hb : Integrable b := integrable_inv_one_add_sq.comp_div hy.ne'
  refine ⟨A*(∫ x, b x),fun z => ?_⟩
  let f := r11DiagProfile P (if ε=1 then 1 else 0) y z.im
  have hi : Integrable f := r11_diag_profile_int P hp (by split <;> norm_num) hy z.im_pos
  have hi' := periodized_shift_integrable_integral_norm f hi (-z.re)
  have he (X : ℝ) : r11SpecRaw (r11SpecKernel P ε) z y X =
      ∑' j : ℤ, f (X+(-z.re+(j:ℝ))) := by
    unfold r11SpecRaw
    refine tsum_congr (fun j => ?_)
    rw [r11_kernel_argument P ε z hy,show X+(j:ℝ)-z.re = X+(-z.re+j) by ring]
  have hm : Continuous (cuspPhase m) := by unfold cuspPhase; fun_prop
  simp only [he,norm_mul,cuspPhase_norm,mul_one]
  constructor
  · simpa only [IntegrableOn,mul_comm (cuspPhase m _)] using hi'.1.bdd_mul
      (c:=1) hm.aestronglyMeasurable (Eventually.of_forall fun x => (cuspPhase_norm m x).le)
  · refine hi'.2.2.trans ((integral_mono hi.norm (hb.const_mul (A*z.im^2)) ?_).trans_eq ?_)
    · intro X
      exact r11_spec_slice_le P (by split <;> norm_num) hy z.im_pos X
    · rw [integral_const_mul]
      ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11SpecOrbit

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Set Complex MeasureTheory Filter
open scoped SchwartzMap UpperHalfPlane MatrixGroups Topology
open BilateralLocal.Petersson R10Petersson
noncomputable section

theorem r11_spec_orbit_raw (N : ℕ) (P : 𝓢(ℂ,ℂ)) (ε : ℤ) (z w : ℍ) :
    r11SpecOrbit N (r11SpecKernel P ε) z w =
      ∑' i : R11SpecClass N, r11SpecRaw (r11SpecKernel P ε)
        (rightCosetRep (gamma0Infinity N) i • w) z.im z.re := by
  let F (γ : Gamma0Perm N) :=
    r11SpecKernel P ε ((cuspRadialArgument (γ • w).re (γ • w).im z.re z.im-1)/2)
  have h : Summable (fun j => F (r11SpecGroup N j)) :=
    (r11_spec_orbit_summable N P ε z w).of_norm.comp_injective (r11SpecGroup N).injective
  change (∑' γ, F γ) = _
  rw [← (r11SpecGroup N).tsum_eq F,h.tsum_prod]
  apply tsum_congr
  intro i
  unfold r11SpecRaw
  apply tsum_congr
  intro j
  unfold F
  rw [r11_spec_group_apply,ModularGroup.re_T_zpow_smul,ModularGroup.im_T_zpow_smul]
  unfold cuspRadialArgument
  rw [Int.cast_neg,show ∀ a b c : ℝ, a + -b - c = a - (c+b) from fun a b c => by ring]

theorem r11_spec_orbit_inner (N : ℕ) (P : 𝓢(ℂ,ℂ)) (hp : IsKuzRadial (P : ℂ → ℂ))
    (ε m : ℤ) {y : ℝ} (hy : 0 < y) (w : ℍ) :
    (∫ X in Ico (0:ℝ) 1, r11SpecOrbit N (r11SpecKernel P ε) (horocyclePoint X y hy) w *
      cuspPhase m X) = cuspPoincareSeries N m (r11SpecProfile P ε m y) w := by
  let W (i : R11SpecClass N) := rightCosetRep (gamma0Infinity N) i • w
  let F (i : R11SpecClass N) (X : ℝ) :=
    r11SpecRaw (r11SpecKernel P ε) (W i) y X * cuspPhase m X
  have he (X : ℝ) : r11SpecOrbit N (r11SpecKernel P ε) (horocyclePoint X y hy) w *
      cuspPhase m X = ∑' i, F i X := by
    rw [r11_spec_orbit_raw,← tsum_mul_right]
    rfl
  obtain ⟨C,hC⟩ := r11_spec_inner_bound P hp ε m hy
  have hi (i) : IntegrableOn (F i) (Ico (0:ℝ) 1) := (hC (W i)).1
  have hs : Summable (fun i => ∫ X in Ico (0:ℝ) 1, ‖F i X‖) :=
    ((r11_spec_class_height N w).mul_left C).of_nonneg_of_le
      (fun i => integral_nonneg (fun X => norm_nonneg (F i X))) (fun i => (hC (W i)).2)
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  exact r11_spec_raw_quotient P hp ε m hy N w

theorem r11_spec_orbit_geometric {r s m n : ℕ} {b d : ℤ}
    (hr : 0 < r) (hBez : (r:ℤ)*d - (s:ℤ)*b = 1)
    (P : 𝓢(ℂ,ℂ)) (hp : IsKuzRadial (P : ℂ → ℂ))
    (ε : ℤ) (hm : 0 < m) (hn : 0 < n) {u : ℝ} (hu : 0 < u) :
    2 * (Real.sqrt ((m:ℝ)*n):ℂ) / (u:ℂ) *
    (∫ x in Ico (0:ℝ) 1, (∫ X in Ico (0:ℝ) 1,
      r11SpecOrbit (r*s) (r11SpecKernel P ε)
        (horocyclePoint X (u/m) (div_pos hu (Nat.cast_pos.mpr hm)))
        (r11SpecW hr hBez • horocyclePoint x (u/n) (div_pos hu (Nat.cast_pos.mpr hn))) *
        cuspPhase m X) * cuspPhase (-(ε*n)) x) =
    r11SpecGeometric hr hBez P ε m hn u := by
  unfold r11SpecGeometric
  rw [dite_eq_left hu]
  simp_rw [r11_spec_orbit_inner (r*s) P hp ε m]
  rfl

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R13LocalProduct

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open MeasureTheory

theorem r13_count_sum {ι : Type} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Countable ι] {f : ι → ℂ} (hf : Integrable f Measure.count) :
    (∫ x, f x ∂Measure.count) = ∑' x, f x := by
  simpa using integral_countable hf

theorem r13_has_sum_pi {ι : Type} [Fintype ι] {f : ι → ℕ → ℂ} {g : ι → ℂ}
    (h : ∀ i, HasSum (f i) (g i)) :
    HasSum (fun d : ι → ℕ => ∏ i, f i (d i)) (∏ i, g i) := by
  classical
  have hm : Measure.pi (fun _ : ι => (Measure.count : Measure ℕ)) = Measure.count :=
    Measure.ext_of_singleton fun _ => by simp
  have hf (i : ι) : Integrable (f i) Measure.count :=
    integrable_count_iff.mpr (h i).summable.norm
  have hi := Integrable.fintype_prod hf
  rw [hm] at hi
  apply (summable_norm_iff.mp (integrable_count_iff.mp hi)).hasSum_iff.mpr
  rw [← r13_count_sum hi,← hm,integral_fintype_prod_eq_prod (μ := fun _ => Measure.count) f]
  exact prod_congr rfl fun i _ => (r13_count_sum (hf i)).trans (h i).tsum_eq

theorem r13_local_prod (a : R8Pair → ℂ) (w : ℂ) (h : ∀ i, ‖a i*w‖ < 1) :
    HasSum (fun k : ℕ => r8Coeff a k * w^k) (∏ i, (1-a i*w)⁻¹) := by
  classical
  let F := fun d : R8Pair → ℕ => ∏ i, (a i*w)^(d i)
  have hp : HasSum F (∏ i, (1-a i*w)⁻¹) :=
    r13_has_sum_pi (f := fun i k => (a i*w)^k) fun i => hasSum_geometric_of_norm_lt_one (h i)
  refine (hp.tsum_fiberwise fun d => ∑ i, d i).congr_fun ?_
  intro k
  let S := (univ : Finset R8Pair).piAntidiag k
  have he : (fun d : R8Pair → ℕ => ∑ i, d i) ⁻¹' {k} = (S : Set (R8Pair → ℕ)) := by
    ext d
    simp [S,mem_piAntidiag]
  rw [he,tsum_fintype]
  change _ = ∑ b : S, F b.val
  rw [Finset.sum_coe_sort,r8Coeff,sum_mul]
  exact sum_congr rfl fun d hd => by
    simp only [F,mul_pow,prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
      (mem_piAntidiag.mp hd).1]

end
end Goldbach.Dyadic2k.HighModulus
end

