import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part032


/- Source module R13MassCuspChartBounds

-/
section
open MeasureTheory Set Filter
open scoped ENNReal UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

private theorem upperFromCoordinates_coe_of_pos (p : ℝ × ℝ) (hp : 0 < p.2) :
    (upperFromCoordinates p : ℂ) = ⟨p.1, p.2⟩ :=
  congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨p.1, p.2⟩) hp)

private theorem ofReal_chart_integral_eq_lintegral {G : ℝ × ℝ → ℝ} (hG : Continuous G) (hPos : ∀ p, 0 ≤ G p)
    (s t : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ENNReal.ofReal (∫ x in t..(t + ℓ), ∫ y in s..(s + ℓ), G (x, y)) =
      ∫⁻ p, ENNReal.ofReal (G p) ∂(squareChartMeasure t s ℓ) := by
  have hInt : Integrable G (squareChartMeasure t s ℓ) :=
    (hG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hPos)]
  congr 1
  rw [intervalIntegral.integral_of_le (show t ≤ t + ℓ by linarith)]
  simp_rw [intervalIntegral.integral_of_le (show s ≤ s + ℓ by linarith)]
  unfold squareChartMeasure at hInt ⊢
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hInt ⊢
  exact (integral_prod _ hInt).symm

theorem gamma0_squareChart_bounds (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s)
    (t : ℝ) {ℓ : ℝ} :
    ∃ J : ℕ, ∀ (f : ℍ → ℂ) (F : ℂ → ℂ), Continuous f →
      (∀ (g : Gamma0Perm N) (z : ℍ), f (g • z) = f z) →
      (∀ z : ℍ, DifferentiableAt ℝ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) (z : ℂ)) →
      Continuous (fun z : ℍ => fderiv ℝ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) (z : ℂ)) →
      (∀ z : ℍ, s / 2 ≤ z.im → F (z : ℂ) = f z) →
      ((∫⁻ p, ENNReal.ofReal (‖complexChartProfile F p.1 p.2‖ ^ 2) ∂squareChartMeasure t s ℓ) ≤
        ENNReal.ofReal ((s + ℓ) ^ 2) * ((J : ℝ≥0∞) *
          ∫⁻ z in gamma0FundamentalDomain N, ENNReal.ofReal (‖f z‖ ^ 2))) ∧
      (∀ u : ℂ, u = 1 ∨ u = Complex.I →
        (∫⁻ p, ENNReal.ofReal (‖complexChartPartial F u p.1 p.2‖ ^ 2) ∂squareChartMeasure t s ℓ) ≤
        (J : ℝ≥0∞) * ∫⁻ z in gamma0FundamentalDomain N, ENNReal.ofReal (hyperbolicDirichletDensity f z)) := by
  let Q := Icc t (t + ℓ) ×ˢ Icc s (s + ℓ)
  let Q' := Ioc t (t + ℓ) ×ˢ Ioc s (s + ℓ)
  let K := upperCoordinates ⁻¹' Q
  have hK : IsCompact K := compact_positive_square_lift s t ℓ hs
  have hKheight (z : ℍ) (hz : z ∈ K) : z.im ∈ Icc s (s + ℓ) := hz.2
  have hKQ : upperCoordinates '' K = Q := upperCoordinates_image_positive_square s t ℓ hs
  have hQ' : Q' ⊆ Q := Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  obtain ⟨J, hJ⟩ := gamma0_compact_chart_lintegral_le N hK hs hKheight
  refine ⟨J, fun f F hf hInv hD hDC hMatch => ?_⟩
  have hPoint (p : ℝ × ℝ) (hp : p ∈ Q) : (upperFromCoordinates p : ℂ) = ⟨p.1, p.2⟩ :=
    upperFromCoordinates_coe_of_pos p (hs.trans_le hp.2.1)
  have hHeight (p : ℝ × ℝ) (hp : p ∈ Q) : s ≤ (upperFromCoordinates p).im := by
    have he : (upperFromCoordinates p).im = p.2 := congrArg Complex.im (hPoint p hp)
    rw [he]
    exact hp.2.1
  have hMatch' (p : ℝ × ℝ) (hp : p ∈ Q) : complexChartProfile F p.1 p.2 = f (upperFromCoordinates p) := by
    unfold complexChartProfile
    rw [← hPoint p hp]
    exact hMatch _ (by linarith [hHeight p hp])
  let M (z : ℍ) := ENNReal.ofReal (‖f z‖ ^ 2)
  let E (z : ℍ) := ENNReal.ofReal (hyperbolicDirichletDensity f z)
  have hM : Measurable M := ENNReal.measurable_ofReal.comp (hf.norm.pow 2).measurable
  have hE : Measurable E := by
    have h₁ := hDC.clm_apply (continuous_const (y := (1 : ℂ)))
    have h₂ := hDC.clm_apply (continuous_const (y := Complex.I))
    exact ENNReal.measurable_ofReal.comp
      ((UpperHalfPlane.continuous_im.pow 2).mul ((h₁.norm.pow 2).add (h₂.norm.pow 2))).measurable
  constructor
  · change (∫⁻ p in Q', ENNReal.ofReal (‖complexChartProfile F p.1 p.2‖ ^ 2)) ≤ _
    calc
      _ ≤ ∫⁻ p in Q, ENNReal.ofReal (‖complexChartProfile F p.1 p.2‖ ^ 2) :=
        lintegral_mono' (Measure.restrict_mono hQ' le_rfl) le_rfl
      _ = ∫⁻ p in upperCoordinates '' K, M (upperFromCoordinates p) := by
        rw [hKQ]
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure (ℝ × ℝ))) (measurableSet_Icc.prod measurableSet_Icc)]
          with p hp
        exact congrArg (fun z : ℂ => ENNReal.ofReal (‖z‖ ^ 2)) (hMatch' p hp)
      _ ≤ ENNReal.ofReal ((s + ℓ) ^ 2) * (∫⁻ z in K, M z) :=
        euclidean_chart_lintegral_le M hM hK.measurableSet (fun z hz => (hKheight z hz).2)
      _ ≤ _ := by
        gcongr
        exact hJ M (fun g z => by simp only [M, hInv g z])
  · intro u hu
    change (∫⁻ p in Q', ENNReal.ofReal (‖complexChartPartial F u p.1 p.2‖ ^ 2)) ≤ _
    let D (z : ℍ) := fderiv ℝ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) (z : ℂ)
    have hDchart (p : ℝ × ℝ) (hp : p ∈ Q) :
        complexChartPartial F u p.1 p.2 = D (upperFromCoordinates p) u := by
      have hlt : s / 2 < (upperFromCoordinates p).im := by linarith [hHeight p hp]
      unfold complexChartPartial D
      rw [← hPoint p hp, fderiv_eq_of_extension_above_height f (by positivity : 0 ≤ s / 2) hMatch hlt]
    calc
      _ ≤ ∫⁻ p in Q, ENNReal.ofReal (‖complexChartPartial F u p.1 p.2‖ ^ 2) :=
        lintegral_mono' (Measure.restrict_mono hQ' le_rfl) le_rfl
      _ ≤ ∫⁻ p in Q, ENNReal.ofReal (‖D (upperFromCoordinates p) 1‖ ^ 2 + ‖D (upperFromCoordinates p) Complex.I‖ ^ 2) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure (ℝ × ℝ))) (measurableSet_Icc.prod measurableSet_Icc)]
          with p hp
        rw [hDchart p hp]
        rcases hu with rfl | rfl
        · exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))
        · exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (sq_nonneg _))
      _ = ∫⁻ z in K, E z := by
        rw [hyperbolicDirichletDensity_lintegral_coordinates f hK.measurableSet hE, hKQ]
      _ ≤ _ := hJ E (fun g z =>
        congrArg ENNReal.ofReal (hyperbolicDirichletDensity_gamma0_invariant N f hInv hD g z))

private theorem le_toReal_of_ofReal_le {x : ℝ} {r : ℝ≥0∞} (hr : r ≠ ∞) (h : ENNReal.ofReal x ≤ r) :
    x ≤ r.toReal := by
  by_cases hx : 0 ≤ x
  · simpa only [ENNReal.toReal_ofReal hx] using ENNReal.toReal_mono hr h
  · exact (le_of_lt (lt_of_not_ge hx)).trans ENNReal.toReal_nonneg

theorem gamma0_squareChart_profiles_totallyBounded (N : ℕ) [NeZero N] {ι : Type*}
    (f : ι → ℍ → ℂ) (hf : ∀ i, Continuous (f i))
    (hInv : ∀ i (g : Gamma0Perm N) (z : ℍ), f i (g • z) = f i z)
    (hD : ∀ i (z : ℍ), DifferentiableAt ℝ (fun w : ℂ => f i (UpperHalfPlane.ofComplex w)) (z : ℂ))
    (hDC : ∀ i, Continuous (fun z : ℍ => fderiv ℝ (fun w : ℂ => f i (UpperHalfPlane.ofComplex w)) (z : ℂ)))
    {M A : NNReal}
    (hMass : ∀ i, (∫⁻ z in gamma0FundamentalDomain N, ENNReal.ofReal (‖f i z‖ ^ 2)) ≤ (M : ℝ≥0∞))
    (hEnergy : ∀ i, (∫⁻ z in gamma0FundamentalDomain N, ENNReal.ofReal (hyperbolicDirichletDensity (f i) z)) ≤ (A : ℝ≥0∞))
    {s : ℝ} (hs : 0 < s) (t : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ F : ι → ℂ → ℂ, (∀ i (z : ℍ), s / 2 ≤ z.im → F i (z : ℂ) = f i z) ∧
      ∃ hLp : ∀ i, MemLp (Function.uncurry (complexChartProfile (F i))) 2 (squareChartMeasure t s ℓ),
        TotallyBounded (range fun i => (hLp i).toLp (Function.uncurry (complexChartProfile (F i)))) := by
  classical
  choose F hF hMatch using fun i => exists_contDiff_extension_above_height (f i) (hD i) (hDC i) (half_pos hs)
  refine ⟨F, hMatch, ?_⟩
  let μ := squareChartMeasure t s ℓ
  let G (i : ι) := complexChartProfile (F i)
  let GX (i : ι) := complexChartPartial (F i) Complex.I
  let GY (i : ι) := complexChartPartial (F i) 1
  have hG (i : ι) : Continuous (Function.uncurry (G i)) := continuous_complexChartProfile (hF i).continuous
  have hGX (i : ι) : Continuous (Function.uncurry (GX i)) := continuous_complexChartPartial (hF i) _
  have hGY (i : ι) : Continuous (Function.uncurry (GY i)) := continuous_complexChartPartial (hF i) _
  have hLp (i : ι) : MemLp (Function.uncurry (G i)) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm (hG i).aestronglyMeasurable).mpr
    exact (((hG i).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  refine ⟨hLp, ?_⟩
  obtain ⟨J, hJ⟩ := gamma0_squareChart_bounds N hs t (ℓ := ℓ)
  let M' := ENNReal.ofReal ((s + ℓ) ^ 2) * ((J : ℝ≥0∞) * (M : ℝ≥0∞))
  let A' := (J : ℝ≥0∞) * (A : ℝ≥0∞)
  have hM' : M' ≠ ∞ := by unfold M'; finiteness
  have hA' : A' ≠ ∞ := by unfold A'; finiteness
  have hBound (i : ι) := hJ (f i) (F i) (hf i) (hInv i) (hD i) (hDC i) (hMatch i)
  have hNorm (i : ι) : ‖(hLp i).toLp (Function.uncurry (G i))‖ ≤ Real.sqrt M'.toReal := by
    let u := (hLp i).toLp (Function.uncurry (G i))
    have hu : ENNReal.ofReal (‖u‖ ^ 2) ≤ M' := by
      rw [ofReal_lp_two_norm_sq_eq_lintegral]
      refine (le_of_eq (lintegral_congr_ae ?_)).trans ((hBound i).1.trans ?_)
      · exact (hLp i).coeFn_toLp.mono fun p hp => congrArg (fun z : ℂ => ENNReal.ofReal (‖z‖ ^ 2)) hp
      · dsimp only [M']; gcongr; exact hMass i
    exact (Real.le_sqrt (norm_nonneg _) ENNReal.toReal_nonneg).mpr (le_toReal_of_ofReal_le hM' hu)
  have hPartial (i : ι) (u : ℂ) (hu : u = 1 ∨ u = Complex.I) :
      (∫ x in t..(t + ℓ), ∫ y in s..(s + ℓ), ‖complexChartPartial (F i) u x y‖ ^ 2) ≤ A'.toReal := by
    apply le_toReal_of_ofReal_le hA'
    have hCont : Continuous (fun p : ℝ × ℝ => ‖complexChartPartial (F i) u p.1 p.2‖ ^ 2) :=
      (continuous_complexChartPartial (hF i) u).norm.pow 2
    rw [ofReal_chart_integral_eq_lintegral hCont (fun _ => sq_nonneg _) s t hℓ]
    refine ((hBound i).2 u hu).trans ?_
    dsimp only [A']
    gcongr
    exact hEnergy i
  exact totallyBounded_square_energyFamily G GX GY hG hGX hGY
    (fun i => hasDerivAt_complexChartProfile_vertical (hF i))
    (fun i => hasDerivAt_complexChartProfile_horizontal (hF i))
    t s hℓ hLp (A := 2 * A'.toReal) hNorm
      (fun i => by linarith [hPartial i Complex.I (Or.inr rfl), hPartial i 1 (Or.inl rfl)])

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspGlobalCompactness

-/
section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

private theorem ofReal_dist_toLp_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ENNReal.ofReal (dist (hf.toLp f) (hg.toLp g) ^ 2) =
      ∫⁻ x, ENNReal.ofReal (‖f x - g x‖ ^ 2) ∂μ := by
  rw [dist_eq_norm, ofReal_lp_two_norm_sq_eq_lintegral]
  apply lintegral_congr_ae
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp] with x h hf' hg'
  rw [h, Pi.sub_apply, hf', hg']

private theorem square_norm_sub_le (x y : ℂ) : ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2
  nlinarith only [h, sq_nonneg (‖x‖ - ‖y‖)]

private theorem lintegral_square_norm_sub_le {μ : Measure ℍ} {f g : ℍ → ℂ}
    (hf : Continuous f) :
    (∫⁻ z, ENNReal.ofReal (‖f z - g z‖ ^ 2) ∂μ) ≤
      2 * ((∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂μ) + (∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2) ∂μ)) := by
  have hF : Measurable (fun z => ENNReal.ofReal (‖f z‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hf.norm.pow 2).measurable
  rw [← lintegral_add_left hF, ← lintegral_const_mul' 2 _ (by norm_num)]
  apply lintegral_mono
  intro z
  refine (ENNReal.ofReal_le_ofReal (square_norm_sub_le (f z) (g z))).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ENNReal.ofReal_ofNat]

private theorem gamma0_cuspTail_uniform_height (N : ℕ) [NeZero N] (A : NNReal) {η : ℝ} (hη : 0 < η) :
    ∃ Y > 1,
      (Nat.card (Quotient (QuotientGroup.rightRel (Gamma0Perm N))) : ℝ≥0∞) *
        (ENNReal.ofReal (4 * (N : ℝ) ^ 2 / Y ^ 2) * ((N : ℝ≥0∞) * (A : ℝ≥0∞))) ≤ ENNReal.ofReal η := by
  let I := Nat.card (Quotient (QuotientGroup.rightRel (Gamma0Perm N)))
  let H (Y : ℝ) := (I : ℝ) * ((4 * (N : ℝ) ^ 2 / Y ^ 2) * ((N : ℝ) * (A : ℝ)))
  have hT : Tendsto H atTop (𝓝 0) := by
    have hInv : Tendsto (fun Y : ℝ => Y⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa only [H, div_eq_mul_inv, inv_pow, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, zero_mul]
      using (((hInv.pow 2).const_mul (4 * (N : ℝ) ^ 2)).mul_const ((N : ℝ) * (A : ℝ))).const_mul (I : ℝ)
  obtain ⟨Y, hY, hYη⟩ := ((eventually_gt_atTop (1 : ℝ)).and (hT.eventually (Iio_mem_nhds hη))).exists
  refine ⟨Y, hY, ?_⟩
  have hEq : ENNReal.ofReal (H Y) = (I : ℝ≥0∞) *
      (ENNReal.ofReal (4 * (N : ℝ) ^ 2 / Y ^ 2) * ((N : ℝ≥0∞) * (A : ℝ≥0∞))) := by
    dsimp only [H]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg I), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      ENNReal.ofReal_coe_nnreal]
  exact hEq ▸ ENNReal.ofReal_le_ofReal (show H Y ≤ η from hYη.le)

private theorem gamma0_profile_dist_of_chart (N : ℕ) [NeZero N] (Y : ℝ) {s t ℓ ε : ℝ}
    (hs : 0 < s) (hε : 0 < ε)
    (hChart : gamma0TruncatedCore N Y ⊆ upperCoordinates ⁻¹' (Ioc t (t + ℓ) ×ˢ Ioc s (s + ℓ)))
    {f g : ℍ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfLp : MemLp f 2 (volume.restrict (gamma0FundamentalDomain N)))
    (hgLp : MemLp g 2 (volume.restrict (gamma0FundamentalDomain N)))
    (hfTail : (∫⁻ z in gamma0CuspTail N Y, ENNReal.ofReal (‖f z‖ ^ 2)) ≤ ENNReal.ofReal ((ε / 4) ^ 2))
    (hgTail : (∫⁻ z in gamma0CuspTail N Y, ENNReal.ofReal (‖g z‖ ^ 2)) ≤ ENNReal.ofReal ((ε / 4) ^ 2))
    {F G : ℂ → ℂ}
    (hF : ∀ z : ℍ, s / 2 ≤ z.im → F (z : ℂ) = f z)
    (hG : ∀ z : ℍ, s / 2 ≤ z.im → G (z : ℂ) = g z)
    (hFLp : MemLp (Function.uncurry (complexChartProfile F)) 2 (squareChartMeasure t s ℓ))
    (hGLp : MemLp (Function.uncurry (complexChartProfile G)) 2 (squareChartMeasure t s ℓ))
    (hNear : dist (hFLp.toLp (Function.uncurry (complexChartProfile F)))
      (hGLp.toLp (Function.uncurry (complexChartProfile G))) < s * (ε / 2)) :
    dist (hfLp.toLp f) (hgLp.toLp g) < ε := by
  let Q := Ioc t (t + ℓ) ×ˢ Ioc s (s + ℓ)
  let A (z : ℍ) := ENNReal.ofReal (‖f z - g z‖ ^ 2)
  let D₀ := dist (hFLp.toLp (Function.uncurry (complexChartProfile F)))
    (hGLp.toLp (Function.uncurry (complexChartProfile G)))
  let D₁ := dist (hfLp.toLp f) (hgLp.toLp g)
  have hA : Measurable A := ENNReal.measurable_ofReal.comp (((hf.sub hg).norm.pow 2).measurable)
  have hD₀ : (∫⁻ p in Q, A (upperFromCoordinates p)) = ENNReal.ofReal (D₀ ^ 2) := by
    rw [ofReal_dist_toLp_sq hFLp hGLp]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (ℝ × ℝ))) (measurableSet_Ioc.prod measurableSet_Ioc)]
      with p hp
    let z : ℍ := ⟨⟨p.1, p.2⟩, hs.trans hp.2.1⟩
    have hz : upperFromCoordinates p = z := UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨p.1, p.2⟩) z.im_pos
    have hsz : s / 2 ≤ z.im := by change s / 2 ≤ p.2; linarith [hp.2.1, hs]
    change ENNReal.ofReal (‖f (upperFromCoordinates p) - g (upperFromCoordinates p)‖ ^ 2) =
      ENNReal.ofReal (‖F (z : ℂ) - G (z : ℂ)‖ ^ 2)
    rw [hz, hF z hsz, hG z hsz]
  have hLocal : ENNReal.ofReal (s ^ 2)⁻¹ * ENNReal.ofReal (D₀ ^ 2) ≤ ENNReal.ofReal ((ε / 2) ^ 2) := by
    calc
      _ ≤ ENNReal.ofReal (s ^ 2)⁻¹ * ENNReal.ofReal ((s * (ε / 2)) ^ 2) := by
        gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [mul_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hs.ne'), one_mul]
  have hTail : (∫⁻ z in gamma0CuspTail N Y, A z) ≤ ENNReal.ofReal (4 * (ε / 4) ^ 2) := by
    calc
      _ ≤ 2 * ((∫⁻ z in gamma0CuspTail N Y, ENNReal.ofReal (‖f z‖ ^ 2)) +
          (∫⁻ z in gamma0CuspTail N Y, ENNReal.ofReal (‖g z‖ ^ 2))) :=
        lintegral_square_norm_sub_le hf
      _ ≤ 2 * (ENNReal.ofReal ((ε / 4) ^ 2) + ENNReal.ofReal ((ε / 4) ^ 2)) := by gcongr
      _ = _ := by
        have hTwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
        rw [← hTwo, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
  have hD₁ : ENNReal.ofReal (D₁ ^ 2) ≤ ENNReal.ofReal ((ε / 2) ^ 2 + 4 * (ε / 4) ^ 2) := by
    rw [ofReal_dist_toLp_sq hfLp hgLp]
    refine (gamma0_lintegral_le_chart_and_tail N Y A hA hs hChart).trans ?_
    rw [hD₀, ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
    exact add_le_add hLocal hTail
  have hSmall : ENNReal.ofReal (D₁ ^ 2) < ENNReal.ofReal (ε ^ 2) :=
    hD₁.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε)).mpr (by nlinarith))
  exact lt_of_not_ge fun h => (not_lt_of_ge (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.le h 2))) hSmall

 

 
theorem gamma0_smoothCuspidalFamily_totallyBounded (N : ℕ) [NeZero N] {ι : Type*}
    (f : ι → ℍ → ℂ) (hf : ∀ i, Continuous (f i))
    (hInv : ∀ i (g : Gamma0Perm N) (z : ℍ), f i (g • z) = f i z)
    (hD : ∀ i (z : ℍ), DifferentiableAt ℝ (fun w : ℂ => f i (UpperHalfPlane.ofComplex w)) (z : ℂ))
    (hDC : ∀ i, Continuous (fun z : ℍ => fderiv ℝ (fun w : ℂ => f i (UpperHalfPlane.ofComplex w)) (z : ℂ)))
    (hMean : ∀ i (g : ModularPermGroup) y, 1 < y →
      ∫ x in (-(1 / 2) : ℝ)..(-(1 / 2) + (N : ℝ)), f i (g • upperFromCoordinates (x, y)) = 0)
    (hLp : ∀ i, MemLp (f i) 2 (volume.restrict (gamma0FundamentalDomain N)))
    {M A : NNReal}
    (hMass : ∀ i, (∫⁻ z in gamma0FundamentalDomain N, ENNReal.ofReal (‖f i z‖ ^ 2)) ≤ (M : ℝ≥0∞))
    (hEnergy : ∀ i, (∫⁻ z in gamma0FundamentalDomain N, ENNReal.ofReal (hyperbolicDirichletDensity (f i) z)) ≤ (A : ℝ≥0∞)) :
    TotallyBounded (range fun i => (hLp i).toLp (f i)) := by
  classical
  let global (i : ι) := (hLp i).toLp (f i)
  change TotallyBounded (range global)
  apply Metric.totallyBounded_of_finite_discretization
  intro ε hε
  obtain ⟨Y, hY, hCoeff⟩ := gamma0_cuspTail_uniform_height N A (sq_pos_of_pos (by positivity : 0 < ε / 4))
  have hTail (i : ι) : (∫⁻ z in gamma0CuspTail N Y, ENNReal.ofReal (‖f i z‖ ^ 2)) ≤
      ENNReal.ofReal ((ε / 4) ^ 2) := by
    refine (gamma0_cuspTail_mass_le_energy N hY.le (f i) (hf i) (hInv i) (hD i) (hDC i)
      (fun g y hy => hMean i g y (hY.trans hy))).trans ?_
    apply le_trans _ hCoeff
    gcongr
    exact hEnergy i
  obtain ⟨s, t, ℓ, hs, hℓ, hChart⟩ :=
    exists_positive_square_cover_of_isCompact (gamma0TruncatedCore_isCompact N Y)
  obtain ⟨F, hF, hFLp, hCompact⟩ :=
    gamma0_squareChart_profiles_totallyBounded N f hf hInv hD hDC hMass hEnergy hs t hℓ
  let chart (i : ι) := (hFLp i).toLp (Function.uncurry (complexChartProfile (F i)))
  let r := s * (ε / 4)
  obtain ⟨T, hT, hCover⟩ := Metric.totallyBounded_iff.mp hCompact r (by dsimp only [r]; positivity)
  have hRep (i : ι) : ∃ j : T, dist (chart i) j.val < r := by
    obtain ⟨v, hv⟩ := mem_iUnion.mp (hCover (mem_range_self i))
    obtain ⟨hvT, hvBall⟩ := mem_iUnion.mp hv
    exact ⟨⟨v, hvT⟩, hvBall⟩
  choose label hLabel using hRep
  let rep (x : range global) := Classical.choose x.property
  have hRepEq (x : range global) : global (rep x) = x.val := Classical.choose_spec x.property
  refine ⟨T, hT.fintype, fun x => label (rep x), ?_⟩
  intro x y hxy
  have hNear : dist (chart (rep x)) (chart (rep y)) < s * (ε / 2) := by
    have h₁ := hLabel (rep x)
    have h₂ := hLabel (rep y)
    change label (rep x) = label (rep y) at hxy
    rw [← hxy, dist_comm] at h₂
    have hSum := add_lt_add h₁ h₂
    have hr : r + r = s * (ε / 2) := by dsimp only [r]; ring
    rw [hr] at hSum
    exact (dist_triangle _ _ _).trans_lt hSum
  rw [← hRepEq x, ← hRepEq y]
  exact gamma0_profile_dist_of_chart N Y hs hε hChart
    (hf (rep x)) (hf (rep y)) (hLp (rep x)) (hLp (rep y)) (hTail (rep x)) (hTail (rep y))
    (hF (rep x)) (hF (rep y)) (hFLp (rep x)) (hFLp (rep y)) hNear

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspEnergyResolvent

-/
section
open Module End Filter
open scoped InnerProductSpace

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def cuspEnergyResolvent (J : V →L[ℂ] H) : H →L[ℂ] H := J.comp J.adjoint

theorem cuspEnergyResolvent_isSelfAdjoint (J : V →L[ℂ] H) : IsSelfAdjoint (cuspEnergyResolvent J) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', cuspEnergyResolvent,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

theorem cuspEnergyResolvent_ker (J : V →L[ℂ] H) (hJ : DenseRange J) : (cuspEnergyResolvent J).ker = ⊥ := by
  have hJ' : J.range.topologicalClosure = ⊤ := by
    apply SetLike.coe_injective
    exact hJ.closure_eq
  rw [cuspEnergyResolvent, ContinuousLinearMap.ker_self_comp_adjoint, ← J.orthogonal_range,
    ← Submodule.orthogonal_closure, hJ', Submodule.top_orthogonal_eq_bot]

omit [CompleteSpace V] in
 
 
theorem cuspEnergyEmbedding_compact_of_cell_approximations (J : V →L[ℂ] H) (d : ℕ → ℕ)
    (A : (i : ℕ) → V →L[ℂ] (Fin (d i) → ℂ))
    (B : (i : ℕ) → (Fin (d i) → ℂ) →L[ℂ] H)
    (hApprox : Tendsto (fun i => (B i).comp (A i)) atTop (nhds J)) :
    IsCompactOperator J := by
  exact isCompactOperator_of_tendsto hApprox (Eventually.of_forall fun i =>
    (isCompactOperator_of_locallyCompactSpace_dom (A i)).clm_comp (B i))

 
 
theorem cuspEnergyResolvent_complete (J : V →L[ℂ] H) (hJ : DenseRange J) (hc : IsCompactOperator J) :
    (⨆ w : {w : ℂ // w ≠ 0}, eigenspace ((cuspEnergyResolvent J : H →L[ℂ] H) : End ℂ H) (w : ℂ))ᗮ = ⊥ := by
  let R := cuspEnergyResolvent J
  have hR : IsCompactOperator R := hc.comp_clm J.adjoint
  have hR' : R.IsSymmetric := (cuspEnergyResolvent_isSelfAdjoint J).isSymmetric
  have hzero : eigenspace (R : End ℂ H) 0 = ⊥ := by rw [eigenspace_zero]; exact cuspEnergyResolvent_ker J hJ
  have hsup : (⨆ w : {w : ℂ // w ≠ 0}, eigenspace (R : End ℂ H) (w : ℂ)) =
      ⨆ w : ℂ, eigenspace (R : End ℂ H) w := by
    apply le_antisymm
    · exact iSup_le fun w => le_iSup (fun μ : ℂ => eigenspace (R : End ℂ H) μ) w.val
    · apply iSup_le
      intro w
      by_cases h : w = 0
      · rw [h, hzero]
        exact bot_le
      · exact le_iSup (fun μ : {w : ℂ // w ≠ 0} => eigenspace (R : End ℂ H) (μ : ℂ)) ⟨w, h⟩
  rw [hsup]
  exact ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hR hR'

 
 
theorem cuspEnergyResolvent_isHilbertSum (J : V →L[ℂ] H) (hJ : DenseRange J) (hc : IsCompactOperator J) :
    let E (w : {w : ℂ // w ≠ 0}) := eigenspace (cuspEnergyResolvent J : End ℂ H) (w : ℂ)
    IsHilbertSum ℂ (fun w => E w) (fun w => (E w).subtypeₗᵢ) := by
  let R := cuspEnergyResolvent J
  let E (w : {w : ℂ // w ≠ 0}) := eigenspace (R : End ℂ H) (w : ℂ)
  have hE (w : {w : ℂ // w ≠ 0}) :
      E w = (R - (w : ℂ) • ContinuousLinearMap.id ℂ H).ker := by
    ext x
    change (x ∈ E w) ↔ R x - (w : ℂ) • x = 0
    exact mem_eigenspace_iff.trans sub_eq_zero.symm
  have hEc (w : {w : ℂ // w ≠ 0}) : IsClosed (E w : Set H) := by
    rw [hE]
    exact ContinuousLinearMap.isClosed_ker _
  have (w : {w : ℂ // w ≠ 0}) : CompleteSpace (E w) := (hEc w).completeSpace_coe
  have hR : R.IsSymmetric := (cuspEnergyResolvent_isSelfAdjoint J).isSymmetric
  have ho : OrthogonalFamily ℂ (fun w => E w) (fun w => (E w).subtypeₗᵢ) :=
    hR.orthogonalFamily_eigenspaces.comp Subtype.val_injective
  apply IsHilbertSum.mkInternal E ho
  have horth := cuspEnergyResolvent_complete J hJ hc
  change (⨆ w, E w)ᗮ = ⊥ at horth
  rw [← Submodule.orthogonal_closure, Submodule.orthogonal_eq_bot_iff] at horth
  exact horth.ge

theorem cuspEnergyResolvent_hasSum (J : V →L[ℂ] H) (hJ : DenseRange J) (hc : IsCompactOperator J) (f : H) :
    let E (w : {w : ℂ // w ≠ 0}) := eigenspace (cuspEnergyResolvent J : End ℂ H) (w : ℂ)
    ∃ u : lp (fun w => E w) 2, HasSum (fun w => (u w : H)) f := by
  have h := cuspEnergyResolvent_isHilbertSum J hJ hc
  let u := h.linearIsometryEquiv f
  refine ⟨u, ?_⟩
  have hSum := h.hasSum_linearIsometryEquiv_symm u
  change HasSum (fun w => (u w : H)) (h.linearIsometryEquiv.symm (h.linearIsometryEquiv f)) at hSum
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hSum

 
 
theorem cuspEnergyResolvent_weak_eigenvalue (J : V →L[ℂ] H) {w : ℂ} (hw : w ≠ 0) {z : H}
    (hz : cuspEnergyResolvent J z = w • z) :
    ∃ u : V, J u = w • z ∧ ∀ v : V, ⟪v, u⟫_ℂ = w⁻¹ * ⟪J v, J u⟫_ℂ := by
  refine ⟨J.adjoint z, hz, fun v => ?_⟩
  change J (J.adjoint z) = w • z at hz
  rw [J.adjoint_inner_right, hz, inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hw, one_mul]

theorem cuspEnergyResolvent_eigenvalue_mem_Ioc (J : V →L[ℂ] H) (hJ : ∀ u : V, ‖J u‖ ≤ ‖u‖)
    {w : ℂ} (hw : w ≠ 0) {z : H} (hz₀ : z ≠ 0) (hz : cuspEnergyResolvent J z = w • z) :
    w.im = 0 ∧ w.re ∈ Set.Ioc (0 : ℝ) 1 := by
  let e := J.adjoint z
  have hR : J e = w • z := hz
  have he₀ : e ≠ 0 := by
    intro h
    rw [h, map_zero] at hR
    exact (smul_ne_zero hw hz₀) hR.symm
  have hE : 0 < ‖e‖ := norm_pos_iff.mpr he₀
  have hZ : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz₀)
  have hPair : ⟪e, e⟫_ℂ = ⟪z, J e⟫_ℂ := J.adjoint_inner_left e z
  have h : ⟪e, e⟫_ℂ = w * ⟪z, z⟫_ℂ := by
    rw [hR, inner_smul_right] at hPair
    exact hPair
  have hEr : (⟪e, e⟫_ℂ).re = ‖e‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) e).symm
  have hZr : (⟪z, z⟫_ℂ).re = ‖z‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) z).symm
  have hEi : (⟪e, e⟫_ℂ).im = 0 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), pow_two, Complex.mul_im]
    simp
  have hZi : (⟪z, z⟫_ℂ).im = 0 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), pow_two, Complex.mul_im]
    simp
  have hi : 0 = w.im * ‖z‖ ^ 2 := by
    simpa only [hEi, hZi, hZr, Complex.mul_im, mul_zero, zero_add] using congrArg Complex.im h
  have hr : ‖e‖ ^ 2 = w.re * ‖z‖ ^ 2 := by
    simpa only [hEr, hZi, hZr, Complex.mul_re, mul_zero, sub_zero] using congrArg Complex.re h
  have hSq : ‖e‖ ^ 2 ≤ ‖z‖ * ‖e‖ := by
    calc
      _ = (⟪z, J e⟫_ℂ).re := by
        rw [← hPair]
        exact norm_sq_eq_re_inner (𝕜 := ℂ) e
      _ ≤ ‖⟪z, J e⟫_ℂ‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
      _ ≤ ‖z‖ * ‖J e‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hJ e) (norm_nonneg _)
  have hNorm : ‖e‖ ≤ ‖z‖ := by
    apply le_of_not_gt
    intro hlt
    exact (not_lt_of_ge hSq) (by simpa only [pow_two] using mul_lt_mul_of_pos_right hlt hE)
  refine ⟨(mul_eq_zero.mp hi.symm).resolve_right hZ.ne', ?_, ?_⟩
  · exact (mul_pos_iff_of_pos_right hZ).mp (hr ▸ sq_pos_of_pos hE)
  · apply le_of_not_gt
    intro hlt
    have hlt' := mul_lt_mul_of_pos_right hlt hZ
    rw [one_mul, ← hr] at hlt'
    exact (not_lt_of_ge (pow_le_pow_left₀ (norm_nonneg _) hNorm 2)) hlt'

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspidalEnergySpace

-/
section
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

abbrev cuspDomainMeasure (N : ℕ) : Measure ℍ := volume.restrict (gamma0FundamentalDomain N)

abbrev cuspDomainLp (N : ℕ) := Lp ℂ 2 (cuspDomainMeasure N)

def weightedCuspPartial (f : ℍ → ℂ) (u : ℂ) (z : ℍ) : ℂ :=
  z.im • (fderiv ℝ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) (z : ℂ) u)

structure SmoothCuspidal (N : ℕ) (f : ℍ → ℂ) : Prop where
  continuous : Continuous f
  invariant : ∀ (g : Gamma0Perm N) (z : ℍ), f (g • z) = f z
  differentiable : ∀ z : ℍ, DifferentiableAt ℝ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) (z : ℂ)
  continuousFderiv : Continuous (fun z : ℍ => fderiv ℝ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) (z : ℂ))
  cuspMean : ∀ (g : ModularPermGroup) y, 0 < y →
    ∫ x in (-(1 / 2) : ℝ)..(-(1 / 2) + (N : ℝ)), f (g • upperFromCoordinates (x, y)) = 0
  memLp : MemLp f 2 (cuspDomainMeasure N)
  memLpHorizontal : MemLp (weightedCuspPartial f 1) 2 (cuspDomainMeasure N)
  memLpVertical : MemLp (weightedCuspPartial f Complex.I) 2 (cuspDomainMeasure N)

private theorem SmoothCuspidal.incuspContinuous {N : ℕ} {f : ℍ → ℂ} (hf : SmoothCuspidal N f)
    (g : ModularPermGroup) {y : ℝ} (hy : 0 < y) :
    Continuous (fun x : ℝ => f (g • upperFromCoordinates (x, y))) :=
  hf.continuous.comp ((continuous_const_smul g).comp (continuous_horocycle hy))

private theorem cuspFderiv_add {N : ℕ} {f g : ℍ → ℂ} (hf : SmoothCuspidal N f) (hg : SmoothCuspidal N g)
    (z : ℍ) :
    fderiv ℝ (fun w : ℂ => (f + g) (UpperHalfPlane.ofComplex w)) (z : ℂ) =
      fderiv ℝ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) (z : ℂ) +
        fderiv ℝ (fun w : ℂ => g (UpperHalfPlane.ofComplex w)) (z : ℂ) :=
  fderiv_add (hf.differentiable z) (hg.differentiable z)

private theorem cuspFderiv_smul {N : ℕ} {f : ℍ → ℂ} (hf : SmoothCuspidal N f) (c : ℂ) (z : ℍ) :
    fderiv ℝ (fun w : ℂ => (c • f) (UpperHalfPlane.ofComplex w)) (z : ℂ) =
      c • fderiv ℝ (fun w : ℂ => f (UpperHalfPlane.ofComplex w)) (z : ℂ) :=
  fderiv_const_smul (hf.differentiable z) c

theorem weightedCuspPartial_add {N : ℕ} {f g : ℍ → ℂ} (hf : SmoothCuspidal N f) (hg : SmoothCuspidal N g) (u : ℂ) :
    weightedCuspPartial (f + g) u = weightedCuspPartial f u + weightedCuspPartial g u := by
  funext z
  unfold weightedCuspPartial
  rw [cuspFderiv_add hf hg z]
  simp only [add_apply, Pi.add_apply, smul_add]

theorem weightedCuspPartial_smul {N : ℕ} {f : ℍ → ℂ} (hf : SmoothCuspidal N f) (c u : ℂ) :
    weightedCuspPartial (c • f) u = c • weightedCuspPartial f u := by
  funext z
  unfold weightedCuspPartial
  rw [cuspFderiv_smul hf c z]
  simp only [smul_apply, Pi.smul_apply]
  exact smul_comm z.im c _

theorem smoothCuspidal_zero (N : ℕ) : SmoothCuspidal N 0 := by
  have hPartial (u : ℂ) : weightedCuspPartial (0 : ℍ → ℂ) u = 0 := by
    funext z
    simp [weightedCuspPartial]
  refine ⟨continuous_const, fun _ _ => rfl, fun _ => differentiableAt_const _, ?_, ?_, ?_, ?_, ?_⟩
  · change Continuous (fun z : ℍ => fderiv ℝ (fun _ : ℂ => (0 : ℂ)) (z : ℂ))
    simp only [fderiv_fun_const]
    exact continuous_const
  · simp
  · exact MemLp.zero
  · rw [hPartial]
    exact MemLp.zero
  · rw [hPartial]
    exact MemLp.zero

theorem SmoothCuspidal.add {N : ℕ} {f g : ℍ → ℂ} (hf : SmoothCuspidal N f) (hg : SmoothCuspidal N g) :
    SmoothCuspidal N (f + g) := by
  refine ⟨hf.continuous.add hg.continuous, ?_, fun z => (hf.differentiable z).add (hg.differentiable z),
    ?_, ?_, hf.memLp.add hg.memLp, ?_, ?_⟩
  · intro a z
    simp only [Pi.add_apply, hf.invariant a z, hg.invariant a z]
  · simp_rw [cuspFderiv_add hf hg]
    exact hf.continuousFderiv.add hg.continuousFderiv
  · intro a y hy
    change (∫ x in (-(1 / 2) : ℝ)..(-(1 / 2) + (N : ℝ)),
      f (a • upperFromCoordinates (x, y)) + g (a • upperFromCoordinates (x, y))) = 0
    rw [intervalIntegral.integral_add ((hf.incuspContinuous a hy).intervalIntegrable _ _)
      ((hg.incuspContinuous a hy).intervalIntegrable _ _), hf.cuspMean a y hy, hg.cuspMean a y hy, add_zero]
  · rw [weightedCuspPartial_add hf hg]
    exact hf.memLpHorizontal.add hg.memLpHorizontal
  · rw [weightedCuspPartial_add hf hg]
    exact hf.memLpVertical.add hg.memLpVertical

theorem SmoothCuspidal.smul {N : ℕ} {f : ℍ → ℂ} (hf : SmoothCuspidal N f) (c : ℂ) :
    SmoothCuspidal N (c • f) := by
  refine ⟨hf.continuous.const_smul c, ?_, fun z => (hf.differentiable z).const_smul c,
    ?_, ?_, hf.memLp.const_smul c, ?_, ?_⟩
  · intro a z
    simp only [Pi.smul_apply, hf.invariant a z]
  · simp_rw [cuspFderiv_smul hf c]
    exact hf.continuousFderiv.const_smul c
  · intro a y hy
    change (∫ x in (-(1 / 2) : ℝ)..(-(1 / 2) + (N : ℝ)), c • f (a • upperFromCoordinates (x, y))) = 0
    rw [intervalIntegral.integral_smul, hf.cuspMean a y hy, smul_zero]
  · rw [weightedCuspPartial_smul hf]
    exact hf.memLpHorizontal.const_smul c
  · rw [weightedCuspPartial_smul hf]
    exact hf.memLpVertical.const_smul c

def smoothCuspidalSpace (N : ℕ) : Submodule ℂ (ℍ → ℂ) :=
  { carrier := {f | SmoothCuspidal N f}
  , add_mem' := SmoothCuspidal.add
  , zero_mem' := smoothCuspidal_zero N
  , smul_mem' c _ hf := SmoothCuspidal.smul hf c
  }

abbrev cuspDomainTriple (N : ℕ) := PiLp 2 (fun _ : Fin 3 => cuspDomainLp N)

def smoothCuspidalVector (N : ℕ) : smoothCuspidalSpace N →ₗ[ℂ] cuspDomainTriple N where
  toFun f := WithLp.toLp 2 ![f.property.memLp.toLp f.val,
    f.property.memLpHorizontal.toLp (weightedCuspPartial f.val 1),
    f.property.memLpVertical.toLp (weightedCuspPartial f.val Complex.I)]
  map_add' f g := by
    ext1 i
    fin_cases i
    · exact f.property.memLp.toLp_add g.property.memLp
    · have h := weightedCuspPartial_add f.property g.property 1
      change (f + g).property.memLpHorizontal.toLp (weightedCuspPartial (f.val + g.val) 1) = _
      exact (MemLp.toLp_congr _ _ (Eventually.of_forall fun z => congrFun h z)).trans
        (f.property.memLpHorizontal.toLp_add g.property.memLpHorizontal)
    · have h := weightedCuspPartial_add f.property g.property Complex.I
      change (f + g).property.memLpVertical.toLp (weightedCuspPartial (f.val + g.val) Complex.I) = _
      exact (MemLp.toLp_congr _ _ (Eventually.of_forall fun z => congrFun h z)).trans
        (f.property.memLpVertical.toLp_add g.property.memLpVertical)
  map_smul' c f := by
    ext1 i
    fin_cases i
    · exact MemLp.toLp_const_smul c f.property.memLp
    · have h := weightedCuspPartial_smul f.property c 1
      change (c • f).property.memLpHorizontal.toLp (weightedCuspPartial (c • f.val) 1) = _
      exact (MemLp.toLp_congr _ _ (Eventually.of_forall fun z => congrFun h z)).trans
        (MemLp.toLp_const_smul c f.property.memLpHorizontal)
    · have h := weightedCuspPartial_smul f.property c Complex.I
      change (c • f).property.memLpVertical.toLp (weightedCuspPartial (c • f.val) Complex.I) = _
      exact (MemLp.toLp_congr _ _ (Eventually.of_forall fun z => congrFun h z)).trans
        (MemLp.toLp_const_smul c f.property.memLpVertical)

private theorem ofReal_norm_toLp_sq_eq_lintegral {f : ℍ → ℂ} {μ : Measure ℍ} (hf : MemLp f 2 μ) :
    ENNReal.ofReal (‖hf.toLp f‖ ^ 2) = ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂μ := by
  rw [ofReal_lp_two_norm_sq_eq_lintegral]
  exact lintegral_congr_ae (hf.coeFn_toLp.mono fun z hz =>
    congrArg (fun a : ℂ => ENNReal.ofReal (‖a‖ ^ 2)) hz)

theorem hyperbolicDirichletDensity_eq_weightedCuspPartials (f : ℍ → ℂ) (z : ℍ) :
    hyperbolicDirichletDensity f z =
      ‖weightedCuspPartial f 1 z‖ ^ 2 + ‖weightedCuspPartial f Complex.I z‖ ^ 2 := by
  simp only [hyperbolicDirichletDensity, weightedCuspPartial, norm_smul, Real.norm_of_nonneg z.im_pos.le, mul_pow]
  ring

theorem smoothCuspidalVector_mass_le (N : ℕ) (f : smoothCuspidalSpace N) {R : ℝ}
    (h : ‖smoothCuspidalVector N f‖ ≤ R) :
    (∫⁻ z in gamma0FundamentalDomain N, ENNReal.ofReal (‖f.val z‖ ^ 2)) ≤ ENNReal.ofReal (R ^ 2) := by
  rw [← ofReal_norm_toLp_sq_eq_lintegral f.property.memLp]
  apply ENNReal.ofReal_le_ofReal
  exact pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le (smoothCuspidalVector N f) 0).trans h) 2

theorem smoothCuspidalVector_energy_le (N : ℕ) (f : smoothCuspidalSpace N) {R : ℝ}
    (h : ‖smoothCuspidalVector N f‖ ≤ R) :
    (∫⁻ z in gamma0FundamentalDomain N, ENNReal.ofReal (hyperbolicDirichletDensity f.val z)) ≤
      ENNReal.ofReal (2 * R ^ 2) := by
  let X := weightedCuspPartial f.val 1
  let Y := weightedCuspPartial f.val Complex.I
  have hX : ‖f.property.memLpHorizontal.toLp X‖ ≤ R :=
    (PiLp.norm_apply_le (smoothCuspidalVector N f) 1).trans h
  have hY : ‖f.property.memLpVertical.toLp Y‖ ≤ R :=
    (PiLp.norm_apply_le (smoothCuspidalVector N f) 2).trans h
  simp_rw [hyperbolicDirichletDensity_eq_weightedCuspPartials, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  have hMeas : AEMeasurable (fun z => ENNReal.ofReal (‖X z‖ ^ 2)) (cuspDomainMeasure N) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (f.property.memLpHorizontal.aestronglyMeasurable.norm.aemeasurable.pow_const _)
  rw [lintegral_add_left' hMeas, ← ofReal_norm_toLp_sq_eq_lintegral f.property.memLpHorizontal,
    ← ofReal_norm_toLp_sq_eq_lintegral f.property.memLpVertical,
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  exact (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hX 2)
    (pow_le_pow_left₀ (norm_nonneg _) hY 2)).trans_eq (by ring)

def cuspEnergySubmodule (N : ℕ) : Submodule ℂ (cuspDomainTriple N) :=
  (smoothCuspidalVector N).range.topologicalClosure

instance (N : ℕ) : CompleteSpace (cuspEnergySubmodule N) :=
  ((smoothCuspidalVector N).range.isClosed_topologicalClosure).completeSpace_coe

def cuspEnergyAmbientEmbedding (N : ℕ) : cuspEnergySubmodule N →L[ℂ] cuspDomainLp N :=
  (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 3 => cuspDomainLp N) 0).comp (cuspEnergySubmodule N).subtypeL

def cuspMassSubmodule (N : ℕ) : Submodule ℂ (cuspDomainLp N) :=
  (cuspEnergyAmbientEmbedding N).range.topologicalClosure

instance (N : ℕ) : CompleteSpace (cuspMassSubmodule N) :=
  ((cuspEnergyAmbientEmbedding N).range.isClosed_topologicalClosure).completeSpace_coe

def cuspEnergyEmbedding (N : ℕ) : cuspEnergySubmodule N →L[ℂ] cuspMassSubmodule N :=
  (cuspEnergyAmbientEmbedding N).codRestrict (cuspMassSubmodule N)
    (fun f => Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ f))

theorem cuspEnergyEmbedding_denseRange (N : ℕ) : DenseRange (cuspEnergyEmbedding N) := by
  intro f
  rw [closure_subtype]
  have h : Subtype.val '' range (cuspEnergyEmbedding N) = range (cuspEnergyAmbientEmbedding N) := by
    ext z
    constructor
    · rintro ⟨w, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨cuspEnergyEmbedding N u, ⟨u, rfl⟩, rfl⟩
  rw [h]
  exact f.property

theorem cuspEnergyAmbientEmbedding_compact (N : ℕ) [NeZero N] :
    IsCompactOperator (cuspEnergyAmbientEmbedding N) := by
  let S := {f : smoothCuspidalSpace N // ‖smoothCuspidalVector N f‖ ≤ 2}
  let G (f : S) := f.val.property.memLp.toLp f.val.val
  have hBound : TotallyBounded (range G) := by
    apply gamma0_smoothCuspidalFamily_totallyBounded N (fun f : S => f.val.val)
      (fun f => f.val.property.continuous) (fun f => f.val.property.invariant)
      (fun f => f.val.property.differentiable) (fun f => f.val.property.continuousFderiv)
      (fun f g y hy => f.val.property.cuspMean g y (zero_lt_one.trans hy))
      (fun f => f.val.property.memLp) (M := 4) (A := 8)
    · intro f
      convert smoothCuspidalVector_mass_le N f.val f.property using 1; norm_num
    · intro f
      convert smoothCuspidalVector_energy_le N f.val f.property using 1; norm_num
  let P := PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 3 => cuspDomainLp N) 0
  let V := LinearMap.range (smoothCuspidalVector N)
  apply (isCompactOperator_iff_exists_mem_nhds_image_subset_compact _).mpr
  have hCompact : IsCompact (closure (range G)) :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨hBound.closure, isClosed_closure.isComplete⟩
  refine ⟨Metric.ball 0 1, Metric.ball_mem_nhds _ zero_lt_one, closure (range G), hCompact, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx' : (x : cuspDomainTriple N) ∈ Metric.ball 0 2 := by
    rw [Metric.mem_ball, dist_zero_right]
    change ‖x‖ < 2
    exact (show ‖x‖ < (1 : ℝ) from by simpa only [Metric.mem_ball, dist_zero_right] using hx).trans (by norm_num)
  have hxV : (x : cuspDomainTriple N) ∈ closure (V : Set (cuspDomainTriple N)) := x.property
  have hNear : Metric.ball (0 : cuspDomainTriple N) 2 ∈ 𝓝 (x : cuspDomainTriple N) := Metric.isOpen_ball.mem_nhds hx'
  have hxMeet : (x : cuspDomainTriple N) ∈ closure ((V : Set (cuspDomainTriple N)) ∩ Metric.ball 0 2) := by
    apply mem_closure_iff_nhds.mpr
    intro U hU
    obtain ⟨v, ⟨hvU, hvNear⟩, hvV⟩ := mem_closure_iff_nhds.mp hxV _ (inter_mem hU hNear)
    exact ⟨v, hvU, hvV, hvNear⟩
  have hSub : P '' ((V : Set (cuspDomainTriple N)) ∩ Metric.ball 0 2) ⊆ range G := by
    rintro _ ⟨z, ⟨⟨f, rfl⟩, hf⟩, rfl⟩
    have hf' : ‖smoothCuspidalVector N f‖ ≤ 2 := by
      simpa only [Metric.mem_ball, dist_zero_right] using (show dist (smoothCuspidalVector N f) 0 < 2 from hf).le
    exact ⟨⟨f, hf'⟩, rfl⟩
  exact closure_mono hSub (image_closure_subset_closure_image P.continuous (mem_image_of_mem P hxMeet))

theorem cuspEnergyEmbedding_compact (N : ℕ) [NeZero N] :
    IsCompactOperator (cuspEnergyEmbedding N) :=
  (cuspEnergyAmbientEmbedding_compact N).codRestrict _ (cuspEnergyAmbientEmbedding N).range.isClosed_topologicalClosure

theorem cuspEnergyEmbedding_resolvent_hasSum (N : ℕ) [NeZero N] (f : cuspMassSubmodule N) :
    let R := cuspEnergyResolvent (cuspEnergyEmbedding N)
    let E (w : {w : ℂ // w ≠ 0}) := Module.End.eigenspace (R : Module.End ℂ (cuspMassSubmodule N)) (w : ℂ)
    ∃ u : lp (fun w => E w) 2, HasSum (fun w => (u w : cuspMassSubmodule N)) f :=
  cuspEnergyResolvent_hasSum _ (cuspEnergyEmbedding_denseRange N) (cuspEnergyEmbedding_compact N) f

 
 
theorem cuspEnergyEmbedding_pair_spectral_split (N : ℕ) [NeZero N] (f g : cuspDomainLp N) :
    let K := cuspMassSubmodule N
    let R := cuspEnergyResolvent (cuspEnergyEmbedding N)
    let E (w : {w : ℂ // w ≠ 0}) := Module.End.eigenspace (R : Module.End ℂ K) (w : ℂ)
    ∃ u : lp (fun w => E w) 2,
      HasSum (fun w => ⟪K.orthogonalProjectionOnto f, (u w : K)⟫_ℂ)
        (⟪f, g⟫_ℂ - ⟪f - K.starProjection f, g - K.starProjection g⟫_ℂ) := by
  let K := cuspMassSubmodule N
  let P := K.orthogonalProjectionOnto
  let Q := K.starProjection
  obtain ⟨u, hu⟩ := cuspEnergyEmbedding_resolvent_hasSum N (P g)
  refine ⟨u, ?_⟩
  have hsum := hu.mapL ((innerSL ℂ) (P f))
  have hSplit : ⟪f, g⟫_ℂ = ⟪Q f, Q g⟫_ℂ + ⟪f - Q f, g - Q g⟫_ℂ := by
    have hF : f - Q f ∈ Kᗮ := K.sub_starProjection_mem_orthogonal f
    have hG : g - Q g ∈ Kᗮ := K.sub_starProjection_mem_orthogonal g
    have hf : Q f ∈ K := (P f).property
    have hg : Q g ∈ K := (P g).property
    calc
      _ = ⟪Q f + (f - Q f), Q g + (g - Q g)⟫_ℂ := by rw [add_sub_cancel, add_sub_cancel]
      _ = _ := by rw [inner_add_left, inner_add_right, inner_add_right,
        Submodule.inner_right_of_mem_orthogonal hf hG,
        Submodule.inner_left_of_mem_orthogonal hg hF, add_zero, zero_add]
  rw [hSplit, add_sub_cancel_right]
  exact hsum

theorem cuspEnergyEmbedding_norm_apply_le (N : ℕ) (u : cuspEnergySubmodule N) :
    ‖cuspEnergyEmbedding N u‖ ≤ ‖u‖ :=
  PiLp.norm_apply_le u.val 0

theorem cuspEnergyEmbedding_resolvent_eigenvalue_mem_Ioc (N : ℕ) {w : ℂ} (hw : w ≠ 0) {z : cuspMassSubmodule N}
    (hz₀ : z ≠ 0) (hz : cuspEnergyResolvent (cuspEnergyEmbedding N) z = w • z) :
    w.im = 0 ∧ w.re ∈ Ioc (0 : ℝ) 1 :=
  cuspEnergyResolvent_eigenvalue_mem_Ioc (cuspEnergyEmbedding N)
    (cuspEnergyEmbedding_norm_apply_le N) hw hz₀ hz

 
 
theorem cuspEnergyEmbedding_weak_laplacian (N : ℕ) {w : ℂ} (hw : w ≠ 0) {z : cuspMassSubmodule N}
    (hz : cuspEnergyResolvent (cuspEnergyEmbedding N) z = w • z) :
    ∃ u : cuspEnergySubmodule N, cuspEnergyEmbedding N u = w • z ∧
      ∀ v : cuspEnergySubmodule N,
        ⟪v, u⟫_ℂ - ⟪cuspEnergyEmbedding N v, cuspEnergyEmbedding N u⟫_ℂ =
          (w⁻¹ - 1) * ⟪cuspEnergyEmbedding N v, cuspEnergyEmbedding N u⟫_ℂ := by
  obtain ⟨u, hu, hWeak⟩ := cuspEnergyResolvent_weak_eigenvalue (cuspEnergyEmbedding N) hw hz
  refine ⟨u, hu, fun v => ?_⟩
  rw [hWeak v, sub_mul, one_mul]

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspRadialEnergy

-/
section
open Complex Filter MeasureTheory Set
open scoped Topology UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass

noncomputable section

def cuspRadialDifferential (dk : ℝ → ℝ) (f : ℍ → ℂ) (z w : ℍ) : ℂ →L[ℝ] ℂ :=
  (dk (cuspRadialArgument z.re z.im w.re w.im) • cuspRadialGradient z w).smulRight (f w)

theorem cuspRadialDerivative_vanishes {k dk : ℝ → ℝ} (hk : ∀ t, HasDerivAt k (dk t) t)
    {R : ℝ} (hCut : ∀ t > R, k t = 0) {t : ℝ} (ht : R < t) : dk t = 0 := by
  have hZero : k =ᶠ[𝓝 t] (fun _ : ℝ => 0) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hCut s hs
  exact (hk t).unique ((hasDerivAt_const (x := t) (c := (0 : ℝ))).congr_of_eventuallyEq hZero)

theorem cuspRadialDifferential_eq_zero {dk : ℝ → ℝ} {f : ℍ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hCut : ∀ t > Real.cosh r, dk t = 0) {z w : ℍ} (hw : r < dist z w) :
    cuspRadialDifferential dk f z w = 0 := by
  have hA : Real.cosh r < cuspRadialArgument z.re z.im w.re w.im := by
    rw [cuspRadialArgument_eq_cosh_dist, Real.cosh_lt_cosh, abs_of_nonneg hr, abs_of_nonneg dist_nonneg]
    exact hw
  simp [cuspRadialDifferential, hCut _ hA]

theorem continuous_cuspRadialDifferential (dk : ℝ → ℝ) (f : ℍ → ℂ) (hdk : Continuous dk) (hf : Continuous f) :
    Continuous (Function.uncurry (cuspRadialDifferential dk f)) := by
  have hA : Continuous (fun p : ℍ × ℍ => cuspRadialArgument p.1.re p.1.im p.2.re p.2.im) := by
    simp_rw [cuspRadialArgument_eq_cosh_dist]
    exact Real.continuous_cosh.comp (continuous_fst.dist continuous_snd)
  have hOp := (ContinuousLinearMap.smulRightL ℝ ℂ ℂ).continuous.comp
    ((hdk.comp hA).smul continuous_cuspRadialGradient)
  exact hOp.clm_apply (hf.comp continuous_snd)

theorem continuous_cuspRadialDifferential_integral (dk : ℝ → ℝ) (f : ℍ → ℂ)
    (hdk : Continuous dk) (hf : Continuous f) {r : ℝ} (hr : 0 ≤ r)
    (hCut : ∀ t > Real.cosh r, dk t = 0) :
    Continuous (fun z : ℍ => ∫ w : ℍ, cuspRadialDifferential dk f z w) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let U := Metric.ball z 1
  let W := Metric.closedBall z (r + 1)
  have hSupp (a w : ℍ) (ha : a ∈ U) (hw : w ∉ W) : cuspRadialDifferential dk f a w = 0 := by
    have hFar : r + 1 < dist w z := lt_of_not_ge hw
    have hNear : dist a z < 1 := ha
    apply cuspRadialDifferential_eq_zero hr hCut
    linarith only [hFar, hNear, dist_triangle w a z, dist_comm w a]
  have h := continuousOn_integral_of_compact_support (μ := (volume : Measure ℍ))
    (isCompact_closedBall z (r + 1)) (continuous_cuspRadialDifferential dk f hdk hf).continuousOn hSupp
  exact (h z (Metric.mem_ball_self zero_lt_one)).continuousAt (Metric.ball_mem_nhds _ zero_lt_one)

theorem hasFDerivAt_cuspRadialSmoothing_full (k dk : ℝ → ℝ) (f : ℍ → ℂ)
    (hk : ∀ t, HasDerivAt k (dk t) t) (hdk : Continuous dk) (hf : Continuous f)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) (z : ℍ) :
    HasFDerivAt (fun x : ℂ => cuspRadialSmoothing (fun t => (k t : ℂ)) f (UpperHalfPlane.ofComplex x))
      (∫ w : ℍ, cuspRadialDifferential dk f z w) (z : ℂ) := by
  have h := hasFDerivAt_cuspRadialSmoothing k dk f hk hdk hf hr hCut z
  change HasFDerivAt _ (∫ w in Metric.closedBall z (r + 1), cuspRadialDifferential dk f z w) _ at h
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at h
  · exact h
  · intro w hw
    have hFar : r + 1 < dist w z := lt_of_not_ge hw
    exact cuspRadialDifferential_eq_zero hr (fun _ ht => cuspRadialDerivative_vanishes hk hCut ht)
      (by linarith only [hFar, dist_comm w z])

theorem continuous_fderiv_cuspRadialSmoothing (k dk : ℝ → ℝ) (f : ℍ → ℂ)
    (hk : ∀ t, HasDerivAt k (dk t) t) (hdk : Continuous dk) (hf : Continuous f)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) :
    Continuous (fun z : ℍ => fderiv ℝ
      (fun x : ℂ => cuspRadialSmoothing (fun t => (k t : ℂ)) f (UpperHalfPlane.ofComplex x)) (z : ℂ)) := by
  have h := continuous_cuspRadialDifferential_integral dk f hdk hf hr
    (fun _ ht => cuspRadialDerivative_vanishes hk hCut ht)
  exact h.congr fun z => (hasFDerivAt_cuspRadialSmoothing_full k dk f hk hdk hf hr hCut z).fderiv.symm

theorem cuspRadialGradient_basis_sq (z w : ℍ) :
    z.im ^ 2 * ((cuspRadialGradient z w 1) ^ 2 + (cuspRadialGradient z w Complex.I) ^ 2) =
      cuspRadialArgument z.re z.im w.re w.im ^ 2 - 1 := by
  simp [cuspRadialGradient, cuspRadialArgument, smul_eq_mul]
  field_simp [z.im_pos.ne', w.im_pos.ne']
  ring

theorem weighted_cuspRadialGradient_basis_le {z w : ℍ} {R : ℝ} (hR : 1 ≤ R)
    (h : cuspRadialArgument z.re z.im w.re w.im ≤ R) {u : ℂ} (hu : u = 1 ∨ u = Complex.I) :
    z.im * |cuspRadialGradient z w u| ≤ R := by
  have hA₀ : 0 ≤ cuspRadialArgument z.re z.im w.re w.im := by
    rw [cuspRadialArgument_eq_cosh_dist]
    exact zero_le_one.trans (Real.one_le_cosh _)
  have hb : (cuspRadialGradient z w u) ^ 2 ≤
      (cuspRadialGradient z w 1) ^ 2 + (cuspRadialGradient z w Complex.I) ^ 2 := by
    rcases hu with rfl | rfl
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  apply (sq_le_sq₀ (mul_nonneg z.im_pos.le (abs_nonneg _)) (zero_le_one.trans hR)).mp
  rw [mul_pow, sq_abs]
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans ?_
  rw [cuspRadialGradient_basis_sq]
  exact (sub_le_self _ zero_le_one).trans ((sq_le_sq₀ hA₀ (zero_le_one.trans hR)).mpr h)

theorem integrable_cuspRadialDifferential (dk : ℝ → ℝ) (f : ℍ → ℂ) (hdk : Continuous dk) (hf : Continuous f)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, dk t = 0) (z : ℍ) :
    Integrable (cuspRadialDifferential dk f z) := by
  have hPair : Continuous (fun w : ℍ => (z, w)) := continuous_const.prodMk continuous_id
  have hComp := (continuous_cuspRadialDifferential dk f hdk hf).comp hPair
  have h : Continuous (cuspRadialDifferential dk f z) := hComp
  apply h.integrable_of_hasCompactSupport
  refine (isCompact_closedBall z r).of_isClosed_subset isClosed_closure (closure_minimal ?_ Metric.isClosed_closedBall)
  intro w hw
  by_contra hFar
  have hDist : r < dist z w := by rw [dist_comm z w]; exact lt_of_not_ge hFar
  exact hw (cuspRadialDifferential_eq_zero hr hCut hDist)

theorem weightedCuspPartial_radialSmoothing_le_of_fderiv (k dk : ℝ → ℝ) (f : ℍ → ℂ)
    {r : ℝ} (hCut' : ∀ t > Real.cosh r, dk t = 0) (z : ℍ) {u : ℂ} (hu : u = 1 ∨ u = Complex.I)
    (hGrad : fderiv ℝ (fun x : ℂ => cuspRadialSmoothing (fun t => (k t : ℂ)) f (UpperHalfPlane.ofComplex x))
      z = ∫ w : ℍ, cuspRadialDifferential dk f z w)
    (hInt : Integrable (cuspRadialDifferential dk f z))
    (hMajor : Integrable (fun w : ℍ => |dk (cuspRadialArgument z.re z.im w.re w.im)| * ‖f w‖)) :
    ‖weightedCuspPartial (cuspRadialSmoothing (fun t => (k t : ℂ)) f) u z‖ ≤
      Real.cosh r * ∫ w : ℍ, |dk (cuspRadialArgument z.re z.im w.re w.im)| * ‖f w‖ := by
  let D := cuspRadialDifferential dk f z
  let evalU := ContinuousLinearMap.apply ℝ ℂ u
  let R := Real.cosh r
  have hEval : Integrable (fun w => D w u) := evalU.integrable_comp hInt
  unfold weightedCuspPartial
  rw [hGrad]
  change ‖z.im • evalU (∫ w : ℍ, D w)‖ ≤ _
  rw [← evalU.integral_comp_comm hInt, norm_smul, Real.norm_of_nonneg z.im_pos.le]
  calc
    _ ≤ z.im * ∫ w : ℍ, ‖D w u‖ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) z.im_pos.le
    _ = ∫ w : ℍ, z.im * ‖D w u‖ := (integral_const_mul _ _).symm
    _ ≤ ∫ w : ℍ, R * (|dk (cuspRadialArgument z.re z.im w.re w.im)| * ‖f w‖) := by
      apply integral_mono (hEval.norm.const_mul _) (hMajor.const_mul _)
      intro w
      by_cases hw : cuspRadialArgument z.re z.im w.re w.im ≤ R
      · have hB := weighted_cuspRadialGradient_basis_le (Real.one_le_cosh r) hw hu
        simp only [D, cuspRadialDifferential, ContinuousLinearMap.smulRight_apply,
          smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_mul]
        calc
          _ = (z.im * |cuspRadialGradient z w u|) * (|dk (cuspRadialArgument z.re z.im w.re w.im)| * ‖f w‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hB (mul_nonneg (abs_nonneg _) (norm_nonneg _))
      · simp [D, cuspRadialDifferential, hCut' _ (lt_of_not_ge hw)]
    _ = _ := integral_const_mul _ _

theorem weightedCuspPartial_radialSmoothing_le (k dk : ℝ → ℝ) (f : ℍ → ℂ)
    (hk : ∀ t, HasDerivAt k (dk t) t) (hdk : Continuous dk) (hf : Continuous f)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) (z : ℍ) {u : ℂ} (hu : u = 1 ∨ u = Complex.I) :
    ‖weightedCuspPartial (cuspRadialSmoothing (fun t => (k t : ℂ)) f) u z‖ ≤
      Real.cosh r * ∫ w : ℍ, |dk (cuspRadialArgument z.re z.im w.re w.im)| * ‖f w‖ := by
  have hCut' : ∀ t > Real.cosh r, dk t = 0 := fun _ ht => cuspRadialDerivative_vanishes hk hCut ht
  exact weightedCuspPartial_radialSmoothing_le_of_fderiv k dk f hCut' z hu
    (hasFDerivAt_cuspRadialSmoothing_full k dk f hk hdk hf hr hCut z).fderiv
    (integrable_cuspRadialDifferential dk f hdk hf hr hCut' z)
    (integrable_weighted_radial hdk.abs (fun _ => abs_nonneg _) (Real.one_le_cosh r)
      (fun t ht => by simp [hCut' t ht]) hf.norm (fun _ => norm_nonneg _) z)

theorem exists_normalized_radial_majorant (p : ℝ → ℝ) (hp : Continuous p) (hp₀ : ∀ t, 0 ≤ p t)
    {r : ℝ} (hr : 0 ≤ r) (hpCut : ∀ t > Real.cosh r, p t = 0) :
    ∃ M : ℝ, 0 < M ∧ ∃ b : ℝ → ℝ, Continuous b ∧ (∀ t, 0 ≤ b t) ∧
      (∀ t > Real.cosh (r + 1), b t = 0) ∧ (∀ t, p t ≤ M * b t) ∧
      cuspRadialSmoothing (fun t => (b t : ℂ)) (fun _ => 1) UpperHalfPlane.I = 1 := by
  let R := Real.cosh (r + 1)
  have hR₁ : 1 ≤ R := Real.one_le_cosh _
  have hR : Real.cosh r ≤ R := by
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg hr, abs_of_nonneg (by linarith : 0 ≤ r + 1)]
    linarith
  obtain ⟨b₀, hb₀, hb₀n, hb₀Cut, hb₀Mass⟩ := exists_normalized_cuspRadialKernel (show 0 < r + 1 by linarith)
  let q (t : ℝ) := p t + b₀ t
  let a (w : ℍ) := cuspRadialArgument UpperHalfPlane.I.re UpperHalfPlane.I.im w.re w.im
  let M : ℝ := ∫ w : ℍ, q (a w)
  have hpS : ∀ t > R, p t = 0 := fun t ht => hpCut t (lt_of_le_of_lt hR ht)
  have hq : Continuous q := hp.add hb₀.continuous
  have hq₀ (t : ℝ) : 0 ≤ q t := add_nonneg (hp₀ t) (hb₀n t)
  have hqS (t : ℝ) (ht : R < t) : q t = 0 := by simp [q, hpS t ht, hb₀Cut t ht]
  have hIp : Integrable (fun w : ℍ => p (a w)) := by
    simpa only [mul_one] using integrable_weighted_radial hp hp₀ hR₁ hpS
      (F := fun _ => 1) continuous_const (fun _ => zero_le_one) UpperHalfPlane.I
  have hIb : Integrable (fun w : ℍ => b₀ (a w)) := by
    simpa only [mul_one] using integrable_weighted_radial hb₀.continuous hb₀n hR₁ hb₀Cut
      (F := fun _ => 1) continuous_const (fun _ => zero_le_one) UpperHalfPlane.I
  have hM : 0 < M := by
    change 0 < ∫ w : ℍ, p (a w) + b₀ (a w)
    rw [integral_add hIp hIb, cuspRadialSmoothing_realMass b₀ hb₀Mass UpperHalfPlane.I]
    exact add_pos_of_nonneg_of_pos (integral_nonneg fun _ => hp₀ _) zero_lt_one
  let b (t : ℝ) := q t / M
  refine ⟨M, hM, b, hq.div_const M, fun t => div_nonneg (hq₀ t) hM.le,
    fun t ht => by simp [b, hqS t ht], ?_, ?_⟩
  · intro t
    change p t ≤ M * (q t / M)
    rw [mul_comm M, div_mul_cancel₀ _ hM.ne']
    exact le_add_of_nonneg_right (hb₀n t)
  · have hReal : (∫ w : ℍ, q (a w) / M) = 1 := by
      rw [integral_div]
      exact div_self hM.ne'
    have h := integral_ofReal (𝕜 := ℂ) (μ := volume) (f := fun w : ℍ => q (a w) / M)
    change (∫ w : ℍ, Complex.ofReal (q (a w) / M) * (1 : ℂ)) = 1
    simp only [mul_one]
    exact h.trans (congrArg Complex.ofReal hReal |>.trans Complex.ofReal_one)

theorem memLp_weightedCuspPartial_radialSmoothing (N : ℕ) (k dk : ℝ → ℝ) (f : ℍ → ℂ)
    (hk : ∀ t, HasDerivAt k (dk t) t) (hdk : Continuous dk) (hf : Continuous f)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0)
    (hAut : ∀ (g : Gamma0Perm N) z, f (g • z) = f z) (hLp : MemLp f 2 (cuspDomainMeasure N))
    {u : ℂ} (hu : u = 1 ∨ u = Complex.I) :
    MemLp (weightedCuspPartial (cuspRadialSmoothing (fun t => (k t : ℂ)) f) u) 2 (cuspDomainMeasure N) := by
  let F (w : ℍ) := Complex.ofReal ‖f w‖
  have hF : Continuous F := Complex.continuous_ofReal.comp hf.norm
  have hFLp : MemLp F 2 (cuspDomainMeasure N) := by
    apply hLp.mono hF.aestronglyMeasurable
    exact Eventually.of_forall fun w => by simp [F]
  have hpCut (t : ℝ) (ht : Real.cosh r < t) : |dk t| = 0 := by
    simp [cuspRadialDerivative_vanishes hk hCut ht]
  obtain ⟨M, hM, b, hb, hb₀, hbCut, hbMajor, hbMass⟩ :=
    exists_normalized_radial_majorant (fun t => |dk t|) hdk.abs (fun _ => abs_nonneg _) hr hpCut
  let G := cuspRadialSmoothing (fun t => (b t : ℂ)) F
  have hG : MemLp G 2 (cuspDomainMeasure N) :=
    cuspRadialSmoothing_memLp N b F hb hF hb₀ (Real.one_le_cosh _) hbCut hbMass
      (fun g w => by dsimp only [F]; rw [hAut g w]) hFLp
  have hCont : Continuous (weightedCuspPartial (cuspRadialSmoothing (fun t => (k t : ℂ)) f) u) :=
    UpperHalfPlane.continuous_im.smul ((continuous_fderiv_cuspRadialSmoothing k dk f hk hdk hf hr hCut).clm_apply continuous_const)
  apply (hG.norm.const_mul (Real.cosh r * M)).mono' hCont.aestronglyMeasurable
  filter_upwards with z
  let a (w : ℍ) := cuspRadialArgument z.re z.im w.re w.im
  have h₁ : Integrable (fun w : ℍ => |dk (a w)| * ‖f w‖) :=
    integrable_weighted_radial hdk.abs (fun _ => abs_nonneg _) (Real.one_le_cosh _) hpCut hf.norm (fun _ => norm_nonneg _) z
  have h₂ : Integrable (fun w : ℍ => b (a w) * ‖f w‖) :=
    integrable_weighted_radial hb hb₀ (Real.one_le_cosh _) hbCut hf.norm (fun _ => norm_nonneg _) z
  have hEq : (∫ w : ℍ, b (a w) * ‖f w‖) = ‖G z‖ := by
    have hCast : G z = Complex.ofReal (∫ w : ℍ, b (a w) * ‖f w‖) := by
      change (∫ w : ℍ, (b (a w) : ℂ) * (‖f w‖ : ℂ)) = _
      exact (integral_congr_ae (Eventually.of_forall fun w => (Complex.ofReal_mul (b (a w)) ‖f w‖).symm)).trans
        (integral_ofReal (𝕜 := ℂ) (μ := volume) (f := fun w : ℍ => b (a w) * ‖f w‖))
    rw [hCast, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => mul_nonneg (hb₀ _) (norm_nonneg _))]
  change ‖weightedCuspPartial (cuspRadialSmoothing (fun t => (k t : ℂ)) f) u z‖ ≤ Real.cosh r * M * ‖G z‖
  calc
    _ ≤ Real.cosh r * ∫ w : ℍ, |dk (a w)| * ‖f w‖ := weightedCuspPartial_radialSmoothing_le k dk f hk hdk hf hr hCut z hu
    _ ≤ Real.cosh r * ∫ w : ℍ, M * (b (a w) * ‖f w‖) := by
      apply mul_le_mul_of_nonneg_left (integral_mono h₁ (h₂.const_mul M) ?_) (zero_le_one.trans (Real.one_le_cosh _))
      intro w
      change |dk (a w)| * ‖f w‖ ≤ M * (b (a w) * ‖f w‖)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hbMajor _) (norm_nonneg _)
    _ = _ := by rw [integral_const_mul, hEq, mul_assoc]

theorem cuspRadialSmoothing_signed_bound (N : ℕ) (k : ℝ → ℝ) (hk : Continuous k)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ f : ℍ → ℂ, Continuous f →
      (∀ (g : Gamma0Perm N) w, f (g • w) = f w) →
      (∫⁻ z in gamma0FundamentalDomain N,
        ENNReal.ofReal (‖cuspRadialSmoothing (fun t => (k t : ℂ)) f z‖ ^ 2)) ≤
        ENNReal.ofReal (M ^ 2) * ∫⁻ z in gamma0FundamentalDomain N, ENNReal.ofReal (‖f z‖ ^ 2) := by
  obtain ⟨M, hM, b, hb, hb₀, hbCut, hMajor, hbMass⟩ := exists_normalized_radial_majorant
    (fun t => |k t|) hk.abs (fun _ => abs_nonneg _) hr (fun t ht => by simp [hCut t ht])
  refine ⟨M, hM, fun f hf hAut => ?_⟩
  let F (w : ℍ) := Complex.ofReal ‖f w‖
  let B := cuspRadialSmoothing (fun t => (b t : ℂ)) F
  have hF : Continuous F := Complex.continuous_ofReal.comp hf.norm
  have hInv (g : Gamma0Perm N) (w : ℍ) : F (g • w) = F w := by simp [F, hAut g w]
  have hSq := cuspRadialSmoothing_l2_contract N b F hb hF hb₀ (Real.one_le_cosh _) hbCut hbMass hInv
  have hPoint (z : ℍ) : ‖cuspRadialSmoothing (fun t => (k t : ℂ)) f z‖ ≤ M * ‖B z‖ := by
    let a (w : ℍ) := cuspRadialArgument z.re z.im w.re w.im
    have h₁ : Integrable (fun w : ℍ => |k (a w)| * ‖f w‖) :=
      integrable_weighted_radial hk.abs (fun _ => abs_nonneg _) (Real.one_le_cosh r) (fun t ht => by simp [hCut t ht])
        hf.norm (fun _ => norm_nonneg _) z
    have h₂ : Integrable (fun w : ℍ => b (a w) * ‖f w‖) :=
      integrable_weighted_radial hb hb₀ (Real.one_le_cosh _) hbCut hf.norm (fun _ => norm_nonneg _) z
    have hCast : B z = Complex.ofReal (∫ w : ℍ, b (a w) * ‖f w‖) := by
      change (∫ w : ℍ, (b (a w) : ℂ) * (‖f w‖ : ℂ)) = _
      exact (integral_congr_ae (Eventually.of_forall fun w => (Complex.ofReal_mul (b (a w)) ‖f w‖).symm)).trans
        (integral_ofReal (𝕜 := ℂ) (μ := volume) (f := fun w : ℍ => b (a w) * ‖f w‖))
    rw [hCast, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => mul_nonneg (hb₀ _) (norm_nonneg _))]
    calc
      _ ≤ ∫ w : ℍ, |k (a w)| * ‖f w‖ := by
        simpa only [cuspRadialSmoothing, norm_mul, Complex.norm_real, Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (fun w : ℍ => (k (a w) : ℂ) * f w))
      _ ≤ ∫ w : ℍ, M * (b (a w) * ‖f w‖) := by
        apply integral_mono h₁ (h₂.const_mul M)
        intro w
        change |k (a w)| * ‖f w‖ ≤ M * (b (a w) * ‖f w‖)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hMajor _) (norm_nonneg _)
      _ = _ := integral_const_mul _ _
  have hMeas : Measurable (fun z => ENNReal.ofReal (‖B z‖ ^ 2)) := by
    have hC : Continuous (fun p : ℍ × ℍ => (b (cuspRadialArgument p.1.re p.1.im p.2.re p.2.im) : ℂ) * F p.2) :=
      (Complex.continuous_ofReal.comp (hb.comp continuous_cuspRadialArgument_pair)).mul (hF.comp continuous_snd)
    have hB : StronglyMeasurable B := hC.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℍ))
    exact ENNReal.measurable_ofReal.comp (hB.measurable.norm.pow_const 2)
  calc
    _ ≤ ∫⁻ z in gamma0FundamentalDomain N, ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (‖B z‖ ^ 2) := by
      apply lintegral_mono
      intro z
      change ENNReal.ofReal (‖cuspRadialSmoothing (fun t => (k t : ℂ)) f z‖ ^ 2) ≤
        ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (‖B z‖ ^ 2)
      rw [← ENNReal.ofReal_mul (sq_nonneg M), ← mul_pow]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hPoint z) 2)
    _ = ENNReal.ofReal (M ^ 2) * ∫⁻ z in gamma0FundamentalDomain N, ENNReal.ofReal (‖B z‖ ^ 2) :=
      lintegral_const_mul _ hMeas
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ zero_le
      simpa only [B, F, Complex.norm_of_nonneg (norm_nonneg _)] using hSq

theorem cuspRadialSmoothing_signed_memLp (N : ℕ) (k : ℝ → ℝ) (f : ℍ → ℂ) (hk : Continuous k)
    (hf : Continuous f) {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0)
    (hAut : ∀ (g : Gamma0Perm N) w, f (g • w) = f w) (hLp : MemLp f 2 (cuspDomainMeasure N)) :
    MemLp (cuspRadialSmoothing (fun t => (k t : ℂ)) f) 2 (cuspDomainMeasure N) := by
  obtain ⟨M, _, hM⟩ := cuspRadialSmoothing_signed_bound N k hk hr hCut
  have hC : Continuous (fun p : ℍ × ℍ => (k (cuspRadialArgument p.1.re p.1.im p.2.re p.2.im) : ℂ) * f p.2) :=
    (Complex.continuous_ofReal.comp (hk.comp continuous_cuspRadialArgument_pair)).mul (hf.comp continuous_snd)
  have hS : StronglyMeasurable (cuspRadialSmoothing (fun t => (k t : ℂ)) f) :=
    hC.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℍ))
  apply (memLp_two_iff_integrable_sq_norm hS.aestronglyMeasurable).mpr
  refine ⟨(hS.norm.pow 2).aestronglyMeasurable, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).mpr
  exact (hM f hf hAut).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).mp
      ((memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp).hasFiniteIntegral))

  
theorem SmoothCuspidal.radialSmoothing {N : ℕ} [NeZero N] {f : ℍ → ℂ} (hf : SmoothCuspidal N f)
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

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspRadialAdjoint

-/
section
open Complex Filter MeasureTheory
open scoped ENNReal UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

set_option maxHeartbeats 750000 in
theorem integrable_of_radial_majorant (N : ℕ) {P : ℍ → ℍ → ℂ} (hP : Measurable (Function.uncurry P))
    (b : ℝ → ℝ) (hb : Continuous b) (hb₀ : ∀ t, 0 ≤ b t) {R : ℝ} (hR : 1 ≤ R)
    (hbCut : ∀ t > R, b t = 0)
    (hbMass : cuspRadialSmoothing (fun t => (b t : ℂ)) (fun _ => 1) UpperHalfPlane.I = 1)
    (G F : ℍ → ℝ≥0∞) (hG : Measurable G) (hF : Measurable F)
    (hInv : ∀ (g : Gamma0Perm N) w, F (g • w) = F w)
    (hFinG : (∫⁻ z in gamma0FundamentalDomain N, G z) < ∞)
    (hFinF : (∫⁻ w in gamma0FundamentalDomain N, F w) < ∞)
    {C : ℝ≥0∞} (hC : C < ∞)
    (hBound : ∀ z w, ‖P z w‖ₑ ≤ C * ENNReal.ofReal (b (cuspRadialArgument z.re z.im w.re w.im)) * (G z + F w)) :
    Integrable (Function.uncurry P) ((cuspDomainMeasure N).prod volume) := by
  let μ := cuspDomainMeasure N
  let B (z w : ℍ) := ENNReal.ofReal (b (cuspRadialArgument z.re z.im w.re w.im))
  let A₁ (p : ℍ × ℍ) := B p.1 p.2 * G p.1
  let A₂ (p : ℍ × ℍ) := B p.1 p.2 * F p.2
  have hB : Measurable (Function.uncurry B) :=
    ENNReal.measurable_ofReal.comp (hb.measurable.comp continuous_cuspRadialArgument_pair.measurable)
  have hA₁ : Measurable A₁ := hB.mul (hG.comp measurable_fst)
  have hA₂ : Measurable A₂ := hB.mul (hF.comp measurable_snd)
  have hM := cuspRadialSmoothing_lintegral_mass b hb hb₀ hR hbCut hbMass
  have hFinite₁ : (∫⁻ p, A₁ p ∂(μ.prod volume)) < ∞ := by
    rw [lintegral_prod _ hA₁.aemeasurable]
    refine lt_of_eq_of_lt ?_ hFinG
    apply lintegral_congr
    intro z
    have hPair : Measurable (fun w : ℍ => (z, w)) := measurable_const.prodMk measurable_id
    have hMeas := hB.comp hPair
    change (∫⁻ w : ℍ, B z w * G z) = G z
    have hMz : (∫⁻ w : ℍ, B z w) = 1 := hM z
    rw [lintegral_mul_const _ (show Measurable (B z) from hMeas), hMz, one_mul]
  have hFinite₂ : (∫⁻ p, A₂ p ∂(μ.prod volume)) < ∞ := by
    rw [lintegral_prod _ hA₂.aemeasurable]
    have hNorm (w : ℍ) : (∫⁻ z : ℍ, B z w) = 1 := by
      simp_rw [B, cuspRadialArgument_symm _ _ w.re w.im]
      exact hM w
    exact lt_of_eq_of_lt (gamma0_lintegral_radial_preserves N (fun t => ENNReal.ofReal (b t)) F
      (ENNReal.measurable_ofReal.comp hb.measurable) hF hInv hNorm) hFinF
  refine ⟨hP.aestronglyMeasurable, ?_⟩
  change (∫⁻ p, ‖Function.uncurry P p‖ₑ ∂(μ.prod volume)) < ∞
  calc
    _ ≤ ∫⁻ p, C * (A₁ p + A₂ p) ∂(μ.prod volume) := lintegral_mono fun p => by
      have h := hBound p.1 p.2
      rw [mul_assoc, mul_add] at h
      exact h
    _ < ∞ := by
      have hSum : Measurable (fun p => A₁ p + A₂ p) := hA₁.add hA₂
      rw [lintegral_const_mul _ hSum, lintegral_add_left hA₁]
      exact ENNReal.mul_lt_top hC (ENNReal.add_lt_top.mpr ⟨hFinite₁, hFinite₂⟩)

theorem lintegral_norm_sq_lt_top {N : ℕ} {f : ℍ → ℂ} (hf : MemLp f 2 (cuspDomainMeasure N)) :
    (∫⁻ z in gamma0FundamentalDomain N, ENNReal.ofReal (‖f z‖ ^ 2)) < ∞ :=
  (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).mp
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).hasFiniteIntegral

  
theorem cuspRadialSmoothing_pair_symm (N : ℕ) (k : ℝ → ℝ) (f g : ℍ → ℂ)
    (hk : Continuous k) (hf : Continuous f) (hg : Continuous g)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0)
    (hfAut : ∀ (γ : Gamma0Perm N) w, f (γ • w) = f w)
    (hgAut : ∀ (γ : Gamma0Perm N) z, g (γ • z) = g z)
    (hfLp : MemLp f 2 (cuspDomainMeasure N)) (hgLp : MemLp g 2 (cuspDomainMeasure N)) :
    (∫ z in gamma0FundamentalDomain N, cuspRadialSmoothing (fun t => (k t : ℂ)) f z * star (g z)) =
      ∫ w in gamma0FundamentalDomain N, f w * star (cuspRadialSmoothing (fun t => (k t : ℂ)) g w) := by
  let a (z w : ℍ) := cuspRadialArgument z.re z.im w.re w.im
  let P (z w : ℍ) := (k (a z w) : ℂ) * f w * star (g z)
  have hP : Measurable (Function.uncurry P) :=
    (((Complex.continuous_ofReal.comp (hk.comp continuous_cuspRadialArgument_pair)).mul
      (hf.comp continuous_snd)).mul (hg.star.comp continuous_fst)).measurable
  have hInv (γ : Gamma0Perm N) (z w : ℍ) : P (γ • z) (γ • w) = P z w := by
    have ha : a (γ • z) (γ • w) = a z w := cuspRadialArgument_modular_invariant γ.val z w
    simp only [P, hfAut γ w, hgAut γ z, ha]
  obtain ⟨M, hM, b, hb, hb₀, hbCut, hMajor, hbMass⟩ := exists_normalized_radial_majorant
    (fun t => |k t|) hk.abs (fun _ => abs_nonneg _) hr (fun t ht => by simp [hCut t ht])
  have hInt : Integrable (Function.uncurry P) ((cuspDomainMeasure N).prod volume) := by
    apply integrable_of_radial_majorant N hP b hb hb₀ (Real.one_le_cosh _) hbCut hbMass
      (fun z => ENNReal.ofReal (‖g z‖ ^ 2)) (fun w => ENNReal.ofReal (‖f w‖ ^ 2))
      (ENNReal.measurable_ofReal.comp (hg.norm.pow 2).measurable)
      (ENNReal.measurable_ofReal.comp (hf.norm.pow 2).measurable) (fun γ w => by simp [hfAut γ w])
      (lintegral_norm_sq_lt_top hgLp) (lintegral_norm_sq_lt_top hfLp) ENNReal.ofReal_lt_top
    intro z w
    have hfg : ‖f w‖ * ‖g z‖ ≤ ‖g z‖ ^ 2 + ‖f w‖ ^ 2 := by nlinarith [sq_nonneg (‖f w‖ - ‖g z‖)]
    rw [← ofReal_norm]
    simp only [P, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul hM.le,
      ← ENNReal.ofReal_mul (mul_nonneg hM.le (hb₀ _))]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc |k (a z w)|]
    exact mul_le_mul (hMajor _) hfg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hM.le (hb₀ _))
  have hSwap := gamma0_integral_kernel_exchange N P hP hInv hInt
  calc
    _ = ∫ z in gamma0FundamentalDomain N, ∫ w : ℍ, P z w := by
      apply integral_congr_ae (Eventually.of_forall fun z => ?_)
      unfold cuspRadialSmoothing P
      rw [integral_mul_const]
    _ = ∫ w in gamma0FundamentalDomain N, ∫ z : ℍ, P z w := hSwap
    _ = _ := by
      apply integral_congr_ae (Eventually.of_forall fun w => ?_)
      unfold cuspRadialSmoothing
      change (∫ z : ℍ, P z w) = f w * (starRingEnd ℂ) (∫ z : ℍ, (k (a w z) : ℂ) * g z)
      rw [← integral_conj, ← integral_const_mul]
      apply integral_congr_ae (Eventually.of_forall fun z => ?_)
      have ha : a w z = a z w := cuspRadialArgument_symm _ _ _ _
      rw [ha]
      simp only [P, map_mul, starRingEnd_apply]
      rw [show star ((k (a z w) : ℝ) : ℂ) = ((k (a z w) : ℝ) : ℂ) by simp]
      ring

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspRadialGreen

-/
section
open Complex Filter MeasureTheory Set
open scoped Topology UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

private theorem integrable_smul_of_support_upper {A : ℂ → ℝ} {G : ℂ → ℂ}
    (hA : Continuous A) (hc : HasCompactSupport A) (hs : tsupport A ⊆ {z : ℂ | 0 < z.im})
    (hG : ContinuousOn G {z : ℂ | 0 < z.im}) : Integrable (fun x => A x • G x) := by
  have hOpen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hCont : Continuous (fun x => A x • G x) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ tsupport A
    · exact hA.continuousAt.smul (hG.continuousAt (hOpen.mem_nhds (hs hx)))
    · have h₀ : (fun x => A x • G x) =ᶠ[𝓝 x] (fun _ : ℂ => (0 : ℂ)) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
        simp [hy]
      exact continuousAt_const.congr h₀.symm
  apply hCont.integrable_of_hasCompactSupport
  apply hc.mono'
  intro x hx
  apply subset_tsupport A
  intro ha
  exact hx (by simp [ha])

set_option maxHeartbeats 900000 in
private theorem cuspChart_green_direction_integrable (A : ℂ → ℝ) (G : ℂ → ℂ) (v : ℂ)
    (hA : ContDiff ℝ 2 A) (hc : HasCompactSupport A) (hs : tsupport A ⊆ {z : ℂ | 0 < z.im})
    (hG : ContinuousOn G {z : ℂ | 0 < z.im}) (hg' : ContinuousOn (fderiv ℝ G) {z : ℂ | 0 < z.im}) :
    Integrable (fun x : ℂ => fderiv ℝ (fun z => fderiv ℝ A z v) x v • G x) ∧
      Integrable (fun x : ℂ => fderiv ℝ A x v • fderiv ℝ G x v) ∧
      Integrable (fun x : ℂ => fderiv ℝ A x v • G x) := by
  let P (x : ℂ) := fderiv ℝ A x v
  have hP : ContDiff ℝ 1 P := (hA.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).clm_apply contDiff_const
  have hcP : HasCompactSupport P := hc.fderiv_apply ℝ v
  have hsP : tsupport P ⊆ {z : ℂ | 0 < z.im} := (tsupport_fderiv_apply_subset ℝ v).trans hs
  have hPD : Continuous (fun x : ℂ => fderiv ℝ P x v) :=
    (hP.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcPD : HasCompactSupport (fun x : ℂ => fderiv ℝ P x v) := hcP.fderiv_apply ℝ v
  have hsPD : tsupport (fun x : ℂ => fderiv ℝ P x v) ⊆ {z : ℂ | 0 < z.im} :=
    (tsupport_fderiv_apply_subset ℝ v).trans hsP
  have h₁ : Integrable (fun x : ℂ => fderiv ℝ P x v • G x) :=
    integrable_smul_of_support_upper hPD hcPD hsPD hG
  have h₂ : Integrable (fun x : ℂ => P x • fderiv ℝ G x v) :=
    integrable_smul_of_support_upper hP.continuous hcP hsP (hg'.clm_apply continuousOn_const)
  have h₃ : Integrable (fun x : ℂ => P x • G x) := integrable_smul_of_support_upper hP.continuous hcP hsP hG
  exact ⟨h₁, h₂, h₃⟩

  
theorem cuspChart_green_direction (A : ℂ → ℝ) (G : ℂ → ℂ) (v : ℂ)
    (hA : ContDiff ℝ 2 A) (hc : HasCompactSupport A) (hs : tsupport A ⊆ {z : ℂ | 0 < z.im})
    (hG : ContinuousOn G {z : ℂ | 0 < z.im}) (hg : ∀ x : ℂ, 0 < x.im → DifferentiableAt ℝ G x)
    (hg' : ContinuousOn (fderiv ℝ G) {z : ℂ | 0 < z.im}) :
    (∫ x : ℂ, fderiv ℝ A x v • fderiv ℝ G x v) =
      -∫ x : ℂ, fderiv ℝ (fun z => fderiv ℝ A z v) x v • G x := by
  obtain ⟨h₁, h₂, h₃⟩ := cuspChart_green_direction_integrable A G v hA hc hs hG hg'
  have hP : ContDiff ℝ 1 (fun x => fderiv ℝ A x v) :=
    (hA.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).clm_apply contDiff_const
  have hsP : tsupport (fun x => fderiv ℝ A x v) ⊆ {z : ℂ | 0 < z.im} :=
    (tsupport_fderiv_apply_subset ℝ v).trans hs
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable h₁ h₂ h₃
    (fun x _ => (hP.differentiable one_ne_zero) x) (fun x hx => hg x (hsP hx))

  
def cuspRadialChartKernel (k : ℝ → ℝ) (w : ℍ) (x : ℂ) : ℝ :=
  if 0 < x.im then k (cuspRadialArgument x.re x.im w.re w.im) else 0

theorem cuspRadialChartKernel_support (k : ℝ → ℝ) (w : ℍ) {r : ℝ} (hr : 0 ≤ r)
    (hCut : ∀ t > Real.cosh r, k t = 0) :
    tsupport (cuspRadialChartKernel k w) ⊆ ((↑) : ℍ → ℂ) '' Metric.closedBall w r := by
  have hK : IsCompact (((↑) : ℍ → ℂ) '' Metric.closedBall w r) :=
    (isCompact_closedBall w r).image UpperHalfPlane.continuous_coe
  apply closure_minimal _ hK.isClosed
  intro x hx
  have hne : cuspRadialChartKernel k w x ≠ 0 := hx
  have hx₀ : 0 < x.im := by
    by_contra hn
    exact hne (by simp [cuspRadialChartKernel, hn])
  let z : ℍ := ⟨x, hx₀⟩
  have hArg : cuspRadialArgument x.re x.im w.re w.im ≤ Real.cosh r := by
    by_contra! h
    exact hne (by simp [cuspRadialChartKernel, hx₀, hCut _ h])
  refine ⟨z, ?_, rfl⟩
  change cuspRadialArgument z.re z.im w.re w.im ≤ Real.cosh r at hArg
  rw [cuspRadialArgument_eq_cosh_dist, Real.cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg hr] at hArg
  exact hArg

theorem hasCompactSupport_cuspRadialChartKernel (k : ℝ → ℝ) (w : ℍ) {r : ℝ} (hr : 0 ≤ r)
    (hCut : ∀ t > Real.cosh r, k t = 0) : HasCompactSupport (cuspRadialChartKernel k w) :=
  ((isCompact_closedBall w r).image UpperHalfPlane.continuous_coe).of_isClosed_subset
    (isClosed_tsupport _) (cuspRadialChartKernel_support k w hr hCut)

theorem cuspRadialChartKernel_contDiff (k : ℝ → ℝ) {m : ℕ∞} (hk : ContDiff ℝ m k) (w : ℍ)
    {r : ℝ} (hCut : ∀ t > Real.cosh r, k t = 0) : ContDiff ℝ m (cuspRadialChartKernel k w) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : 0 < x.im
  · have hRe : ContDiff ℝ m (fun z : ℂ => z.re) := Complex.reCLM.contDiff
    have hIm : ContDiff ℝ m (fun z : ℂ => z.im) := Complex.imCLM.contDiff
    have hA : ContDiffAt ℝ m (fun z : ℂ => cuspRadialArgument z.re z.im w.re w.im) x := by
      unfold cuspRadialArgument
      exact ((((hRe.sub contDiff_const).pow 2).add (hIm.pow 2)).add contDiff_const).contDiffAt.div
        ((contDiff_const.mul hIm).mul contDiff_const).contDiffAt
        (mul_ne_zero (mul_ne_zero (by norm_num) hx.ne') w.im_pos.ne')
    apply (hk.contDiffAt.comp x hA).congr_of_eventuallyEq
    have hOpen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    filter_upwards [hOpen.mem_nhds (show x ∈ {z : ℂ | 0 < z.im} from hx)] with y hy
    exact ite_eq_left hy
  · let R := Real.cosh r
    let b := w.im / (2 * R)
    have hR : 1 ≤ R := Real.one_le_cosh _
    have hb : 0 < b := div_pos w.im_pos (mul_pos (by norm_num) (zero_lt_one.trans_le hR))
    have hEq : cuspRadialChartKernel k w =ᶠ[𝓝 x] (fun _ : ℂ => 0) := by
      have hn : x.im < b := (le_of_not_gt hx).trans_lt hb
      filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hn] with y hy
      by_cases hy₀ : 0 < y.im
      · let z : ℍ := ⟨y, hy₀⟩
        have ha : R < cuspRadialArgument y.re y.im w.re w.im := by
          by_contra! h
          have h' : cuspRadialArgument w.re w.im z.re z.im ≤ R :=
            (cuspRadialArgument_symm z.re z.im w.re w.im) ▸ h
          exact (not_le_of_gt hy) (cuspRadialArgument_sublevel_bounds w z hR h').1
        simp [cuspRadialChartKernel, hy₀, hCut _ ha]
      · simp [cuspRadialChartKernel, hy₀]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hEq

private theorem second_fderiv_line (A : ℂ → ℝ) (hA : ContDiff ℝ 2 A)
    (L : ℝ → ℂ) (v : ℂ) (hL : ∀ t, HasDerivAt L v t) (t : ℝ) :
    fderiv ℝ (fun z => fderiv ℝ A z v) (L t) v = deriv (deriv (A ∘ L)) t := by
  let P (z : ℂ) := fderiv ℝ A z v
  have hP : ContDiff ℝ 1 P := (hA.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).clm_apply contDiff_const
  have hEq : deriv (A ∘ L) = P ∘ L := by
    funext s
    exact (((hA.differentiable (by norm_num) (L s)).hasFDerivAt).comp_hasDerivAt s (hL s)).deriv
  rw [hEq]
  exact (((hP.differentiable one_ne_zero (L t)).hasFDerivAt).comp_hasDerivAt t (hL t)).deriv.symm

theorem hasFDerivAt_cuspRadialChartKernel (k dk : ℝ → ℝ) (hk : ∀ t, HasDerivAt k (dk t) t) (z w : ℍ) :
    HasFDerivAt (cuspRadialChartKernel k w)
      (dk (cuspRadialArgument z.re z.im w.re w.im) • cuspRadialGradient z w) (z : ℂ) := by
  have h := (hk (cuspRadialArgument z.re z.im w.re w.im)).hasFDerivAt.comp (z : ℂ)
    (hasFDerivAt_cuspRadialArgument z w)
  have hCLM : (ContinuousLinearMap.toSpanSingleton ℝ (dk (cuspRadialArgument z.re z.im w.re w.im))).comp
      (cuspRadialGradient z w) = dk (cuspRadialArgument z.re z.im w.re w.im) • cuspRadialGradient z w := by
    ext v
    exact mul_comm _ _
  rw [hCLM] at h
  have hOpen : IsOpen {x : ℂ | 0 < x.im} := isOpen_lt continuous_const Complex.continuous_im
  apply h.congr_of_eventuallyEq
  filter_upwards [hOpen.mem_nhds (show (z : ℂ) ∈ {x : ℂ | 0 < x.im} from z.im_pos)] with x hx
  exact ite_eq_left hx

  
def cuspRadialPositiveLaplacian (k : ℝ → ℝ) (a : ℝ) : ℝ :=
  -((a ^ 2 - 1) * deriv (deriv k) a + 2 * a * deriv k a)

theorem cuspRadialPositiveLaplacian_continuous (k : ℝ → ℝ) (hk : ContDiff ℝ 2 k) :
    Continuous (cuspRadialPositiveLaplacian k) := by
  have hd : ContDiff ℝ 1 (deriv k) := (hk.of_le (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).deriv'
  unfold cuspRadialPositiveLaplacian
  exact ((((continuous_id.pow 2).sub continuous_const).mul (hd.continuous_deriv le_rfl)).add
    ((continuous_const.mul continuous_id).mul hd.continuous)).neg

theorem cuspRadialPositiveLaplacian_zero (k : ℝ → ℝ) {R : ℝ}
    (hCut : ∀ t > R, k t = 0) : ∀ t > R, cuspRadialPositiveLaplacian k t = 0 := by
  have hD t (ht : R < t) : deriv k t = 0 := by
    have he : k =ᶠ[𝓝 t] (fun _ : ℝ => 0) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs using hCut s hs
    simp [he.deriv_eq]
  intro t ht
  have he : deriv k =ᶠ[𝓝 t] (fun _ : ℝ => 0) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using hD s hs
  simp [cuspRadialPositiveLaplacian, hD t ht, he.deriv_eq]

theorem cuspRadialChartKernel_laplacian (k : ℝ → ℝ) (hk : ContDiff ℝ 2 k) (z w : ℍ)
    {r : ℝ} (hCut : ∀ t > Real.cosh r, k t = 0) :
    -z.im ^ 2 * (fderiv ℝ (fun x => fderiv ℝ (cuspRadialChartKernel k w) x 1) z 1 +
      fderiv ℝ (fun x => fderiv ℝ (cuspRadialChartKernel k w) x I) z I) =
    cuspRadialPositiveLaplacian k (cuspRadialArgument z.re z.im w.re w.im) := by
  let A := cuspRadialChartKernel k w
  let X (t : ℝ) : ℂ := (t : ℂ) + (z.im : ℂ) * I
  let Y (t : ℝ) : ℂ := (z.re : ℂ) + (t : ℂ) * I
  have hA : ContDiff ℝ 2 A := cuspRadialChartKernel_contDiff k hk w hCut
  have hX t : HasDerivAt X 1 t := by simpa [X] using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((z.im : ℂ) * I)
  have hY t : HasDerivAt Y I t := by simpa [Y] using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I |>.const_add (z.re : ℂ)
  have hXre t : (X t).re = t := by simp [X, Complex.mul_re]
  have hXim t : (X t).im = z.im := by simp [X, Complex.mul_im]
  have hYre t : (Y t).re = z.re := by simp [Y, Complex.mul_re]
  have hYim t : (Y t).im = t := by simp [Y, Complex.mul_im]
  have hXz : X z.re = (z : ℂ) := Complex.ext (hXre _) (hXim _)
  have hYz : Y z.im = (z : ℂ) := Complex.ext (hYre _) (hYim _)
  have hXeq : A ∘ X = fun t => k (cuspRadialArgument t z.im w.re w.im) := by
    funext t
    simp [A, cuspRadialChartKernel, hXre, hXim, z.im_pos]
  have hYeq : (A ∘ Y) =ᶠ[𝓝 z.im] (fun t => k (cuspRadialArgument z.re t w.re w.im)) := by
    filter_upwards [Ioi_mem_nhds z.im_pos] with t ht
    simp [A, cuspRadialChartKernel, hYre, hYim, show 0 < t from ht]
  have hX₂ := second_fderiv_line A hA X 1 hX z.re
  have hY₂ := second_fderiv_line A hA Y I hY z.im
  rw [hXz, hXeq] at hX₂
  have hYeq₂ : deriv (A ∘ Y) =ᶠ[𝓝 z.im] deriv (fun t => k (cuspRadialArgument z.re t w.re w.im)) := by
    filter_upwards [hYeq.eventually_nhds] with t ht
    exact (show (A ∘ Y) =ᶠ[𝓝 t] (fun s => k (cuspRadialArgument z.re s w.re w.im)) from ht).deriv_eq
  rw [hYz, hYeq₂.deriv_eq] at hY₂
  change -z.im ^ 2 * (fderiv ℝ (fun x => fderiv ℝ A x 1) z 1 + fderiv ℝ (fun x => fderiv ℝ A x I) z I) = _
  rw [hX₂, hY₂, neg_mul]
  have hdk : Differentiable ℝ (deriv k) :=
    (hk.of_le (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).deriv'.differentiable one_ne_zero
  rw [cuspRadialKernel_laplacian k (deriv k) (deriv (deriv k))
    (fun s => (hk.differentiable (by norm_num) s).hasDerivAt) (fun s => (hdk s).hasDerivAt)
    z.re z.im w.re w.im z.im_pos w.im_pos]
  rfl

  
theorem cuspRadialChartKernel_green (k : ℝ → ℝ) (hk : ContDiff ℝ 2 k) (w : ℍ)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) (G : ℂ → ℂ)
    (hG : ContinuousOn G {z : ℂ | 0 < z.im}) (hg : ∀ x : ℂ, 0 < x.im → DifferentiableAt ℝ G x)
    (hg' : ContinuousOn (fderiv ℝ G) {z : ℂ | 0 < z.im}) :
    let A := cuspRadialChartKernel k w
    (∫ z : ℍ, z.im ^ 2 • (fderiv ℝ A z 1 • fderiv ℝ G z 1 + fderiv ℝ A z I • fderiv ℝ G z I)) =
      ∫ z : ℍ, cuspRadialPositiveLaplacian k (cuspRadialArgument z.re z.im w.re w.im) • G z := by
  dsimp only
  let A := cuspRadialChartKernel k w
  have hA : ContDiff ℝ 2 A := cuspRadialChartKernel_contDiff k hk w hCut
  have hc : HasCompactSupport A := hasCompactSupport_cuspRadialChartKernel k w hr hCut
  have hs : tsupport A ⊆ {z : ℂ | 0 < z.im} := by
    intro x hx
    obtain ⟨z, _, rfl⟩ := cuspRadialChartKernel_support k w hr hCut hx
    exact z.im_pos
  let E (x v : ℂ) := fderiv ℝ A x v • fderiv ℝ G x v
  let D (x v : ℂ) := fderiv ℝ (fun y => fderiv ℝ A y v) x v • G x
  have hE (x v : ℂ) (hx : x.im ≤ 0) : E x v = 0 := by
    have hs' := (tsupport_fderiv_apply_subset ℝ (f := A) v).trans hs
    have hn : x ∉ Function.support (fun y => fderiv ℝ A y v) := fun h =>
      (not_lt_of_ge hx) (hs' (subset_tsupport _ h))
    have hz : fderiv ℝ A x v = 0 := by simpa [Function.mem_support] using hn
    simp [E, hz]
  have hD (x v : ℂ) (hx : x.im ≤ 0) : D x v = 0 := by
    have hs' := (tsupport_fderiv_apply_subset ℝ (f := A) v).trans hs
    have hs'' := (tsupport_fderiv_apply_subset ℝ (f := fun y => fderiv ℝ A y v) v).trans hs'
    have hn : x ∉ Function.support (fun z => fderiv ℝ (fun y => fderiv ℝ A y v) z v) := fun h =>
      (not_lt_of_ge hx) (hs'' (subset_tsupport _ h))
    have hz : fderiv ℝ (fun y => fderiv ℝ A y v) x v = 0 := by simpa [Function.mem_support] using hn
    simp [D, hz]
  have hEInt (v : ℂ) : Integrable (fun x => E x v) :=
    (cuspChart_green_direction_integrable A G v hA hc hs hG hg').2.1
  have hDInt (v : ℂ) : Integrable (fun x => D x v) :=
    (cuspChart_green_direction_integrable A G v hA hc hs hG hg').1
  change (∫ z : ℍ, z.im ^ 2 • (E z 1 + E z I)) = _
  rw [hyperbolic_integral_im_sq_smul (fun x : ℂ => E x 1 + E x I)
    (fun x hx => by simp [hE x 1 hx, hE x I hx]), integral_add (hEInt 1) (hEInt I)]
  have hIBP (v : ℂ) : (∫ x : ℂ, E x v) = -∫ x : ℂ, D x v := cuspChart_green_direction A G v hA hc hs hG hg hg'
  rw [hIBP, hIBP, ← neg_add, ← integral_add (hDInt 1) (hDInt I),
    ← hyperbolic_integral_im_sq_smul (fun x : ℂ => D x 1 + D x I)
      (fun x hx => by simp [hD x 1 hx, hD x I hx]), ← integral_neg]
  apply integral_congr_ae (Eventually.of_forall fun z => ?_)
  rw [show -(z.im ^ 2 • (D z 1 + D z I)) =
    (-z.im ^ 2 * (fderiv ℝ (fun x => fderiv ℝ A x 1) z 1 + fderiv ℝ (fun x => fderiv ℝ A x I) z I)) • G z by
      simp only [D, ← add_smul, smul_smul, neg_mul, neg_smul]]
  rw [cuspRadialChartKernel_laplacian k hk z w hCut]

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspRadialDirichlet

-/
section
open Complex Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal MatrixGroups Topology UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

private def radialSection (k : ℝ → ℝ) (w z : ℍ) : ℂ :=
  (k (cuspRadialArgument z.re z.im w.re w.im) : ℂ)

private theorem radialSection_fderiv (k dk : ℝ → ℝ) (hk : ∀ t, HasDerivAt k (dk t) t) (z w : ℍ) :
    HasFDerivAt (fun x : ℂ => radialSection k w (UpperHalfPlane.ofComplex x))
      (Complex.ofRealCLM.comp (dk (cuspRadialArgument z.re z.im w.re w.im) • cuspRadialGradient z w))
      (z : ℂ) := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp (z : ℂ) (hasFDerivAt_cuspRadialChartKernel k dk hk z w)
  apply h.congr_of_eventuallyEq
  have hOpen : IsOpen {x : ℂ | 0 < x.im} := isOpen_lt continuous_const Complex.continuous_im
  filter_upwards [hOpen.mem_nhds (show (z : ℂ) ∈ {x : ℂ | 0 < x.im} from z.im_pos)] with x hx
  have hx₀ : 0 < x.im := hx
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hx₀]
  simp only [Function.comp_def, radialSection, cuspRadialChartKernel, ite_eq_left hx₀]
  rfl

private theorem radialSection_dirichlet (k dk : ℝ → ℝ) (hk : ∀ t, HasDerivAt k (dk t) t)
    (g : ℍ → ℂ) (z w : ℍ) :
    let D := fderiv ℝ (g ∘ UpperHalfPlane.ofComplex) (z : ℂ)
    hyperbolicDirichletPair (radialSection k w) g z = z.im ^ 2 •
      ((dk (cuspRadialArgument z.re z.im w.re w.im) * cuspRadialGradient z w 1) • conj (D 1) +
        (dk (cuspRadialArgument z.re z.im w.re w.im) * cuspRadialGradient z w I) • conj (D I)) := by
  simp only [hyperbolicDirichletPair]
  rw [(radialSection_fderiv k dk hk z w).fderiv]
  rfl

private theorem radialSection_green {N : ℕ} (k : ℝ → ℝ) (hk : ContDiff ℝ 2 k) (w : ℍ)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) {g : ℍ → ℂ} (hg : SmoothCuspidal N g) :
    (∫ z : ℍ, hyperbolicDirichletPair (radialSection k w) g z) =
      ∫ z : ℍ, radialSection (cuspRadialPositiveLaplacian k) w z * conj (g z) := by
  let G (x : ℂ) := conj (g (UpperHalfPlane.ofComplex x))
  let S : Set ℂ := {z : ℂ | 0 < z.im}
  have hCo : ContinuousOn UpperHalfPlane.ofComplex S := by
    apply UpperHalfPlane.ofComplex.continuousOn_toFun.mono
    rintro x hx
    exact ⟨⟨x, hx⟩, trivial, rfl⟩
  have hD (x : ℂ) (hx : x ∈ S) : HasFDerivAt G
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (g ∘ UpperHalfPlane.ofComplex) x)) x := by
    have hgD := (hg.differentiable (⟨x, hx⟩ : ℍ)).hasFDerivAt
    exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x hgD
  have hC : ContinuousOn G S := Complex.conjCLE.continuous.comp_continuousOn (hg.continuous.comp_continuousOn hCo)
  have hCD : ContinuousOn (fderiv ℝ G) S := by
    have h := hg.continuousFderiv.comp_continuousOn hCo
    have hp : Continuous (fun T : ℂ →L[ℝ] ℂ => Complex.conjCLE.toContinuousLinearMap.comp T) :=
      (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ Complex.conjCLE.toContinuousLinearMap).continuous
    apply (hp.comp_continuousOn h).congr
    intro x hx
    simp only [Function.comp_apply, (hD x hx).fderiv, UpperHalfPlane.ofComplex_apply_of_im_pos hx]
    rfl
  have h := cuspRadialChartKernel_green k hk w hr hCut G hC (fun x hx => (hD x hx).differentiableAt) hCD
  convert h using 1
  · apply integral_congr_ae (Eventually.of_forall fun z => ?_)
    rw [radialSection_dirichlet k (deriv k) (fun t => (hk.differentiable (by norm_num) t).hasDerivAt),
      (hasFDerivAt_cuspRadialChartKernel k (deriv k) (fun t => (hk.differentiable (by norm_num) t).hasDerivAt) z w).fderiv,
      (hD (z : ℂ) z.im_pos).fderiv]
    rfl
  · exact integral_congr_ae (Eventually.of_forall fun z => by
      simp only [G, UpperHalfPlane.ofComplex_apply, radialSection, Complex.real_smul])

private theorem radialSection_dirichlet_invariant {N : ℕ} (k dk : ℝ → ℝ) (hk : ∀ t, HasDerivAt k (dk t) t)
    {g : ℍ → ℂ} (hg : SmoothCuspidal N g) (γ : Gamma0Perm N) (z w : ℍ) :
    hyperbolicDirichletPair (radialSection k (γ • w)) g (γ • z) = hyperbolicDirichletPair (radialSection k w) g z := by
  obtain ⟨a, _, ha⟩ := γ.property
  change modularPerm a = (γ : ModularPermGroup) at ha
  let A := (a : GL (Fin 2) ℝ)
  have hA (u : ℍ) : A • u = γ • u := by
    change A • u = (γ : ModularPermGroup) • u
    rw [← ha, modularPerm_smul, ModularGroup.sl_moeb]
  have hDet : A.val.det = 1 := (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) a).property
  have hPos : 0 < A.val.det := hDet ▸ zero_lt_one
  have h₂ : (fun u : ℍ => g (A • u)) = g := funext fun u => (congrArg g (hA u)).trans (hg.invariant γ u)
  have h₁ : (fun u : ℍ => radialSection k (γ • w) (A • u)) = radialSection k w := by
    funext u
    rw [← hA w]
    unfold radialSection
    rw [cuspRadialArgument_smul A hPos u w]
  rw [← hA z, ← hyperbolicDirichletPair_smul _ _ A hPos z
    (radialSection_fderiv k dk hk (A • z) (γ • w)).differentiableAt (hg.differentiable (A • z)), h₁, h₂]

private theorem radialSection_dirichlet_norm_le (k dk : ℝ → ℝ) (hk : ∀ t, HasDerivAt k (dk t) t)
    (g : ℍ → ℂ) {r : ℝ} (hCut : ∀ t > Real.cosh r, k t = 0) (z w : ℍ) :
    ‖hyperbolicDirichletPair (radialSection k w) g z‖ ≤
      Real.cosh r * |dk (cuspRadialArgument z.re z.im w.re w.im)| *
        (‖weightedCuspPartial g 1 z‖ + ‖weightedCuspPartial g I z‖) := by
  let a := cuspRadialArgument z.re z.im w.re w.im
  let R := Real.cosh r
  by_cases ha : a ≤ R
  · have hb (u : ℂ) (hu : u = 1 ∨ u = I) : z.im * |cuspRadialGradient z w u| ≤ R :=
      weighted_cuspRadialGradient_basis_le (Real.one_le_cosh r) ha hu
    rw [radialSection_dirichlet k dk hk]
    let D := fderiv ℝ (g ∘ UpperHalfPlane.ofComplex) (z : ℂ)
    let C (u : ℂ) := (dk a * cuspRadialGradient z w u) • conj (D u)
    have h (u : ℂ) (hu : u = 1 ∨ u = I) : z.im ^ 2 * ‖C u‖ ≤ R * |dk a| * ‖weightedCuspPartial g u z‖ := by
      change z.im ^ 2 * ‖(dk a * cuspRadialGradient z w u) • conj (D u)‖ ≤ R * |dk a| * ‖z.im • D u‖
      simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos z.im_pos, norm_conj]
      calc
        _ = (z.im * |cuspRadialGradient z w u|) * (|dk a| * (z.im * ‖D u‖)) := by ring
        _ ≤ R * (|dk a| * (z.im * ‖D u‖)) := mul_le_mul_of_nonneg_right (hb u hu) (by positivity)
        _ = _ := by ring
    change ‖z.im ^ 2 • (C 1 + C I)‖ ≤ R * |dk a| * _
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), mul_add]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)).trans
      (by rw [mul_add]; exact add_le_add (h 1 (Or.inl rfl)) (h I (Or.inr rfl)))
  · have hd : dk a = 0 := cuspRadialDerivative_vanishes hk hCut (lt_of_not_ge ha)
    rw [radialSection_dirichlet k dk hk]
    change ‖z.im ^ 2 • ((dk a * _) • _ + (dk a * _) • _)‖ ≤ R * |dk a| * _
    simp [hd]

private theorem radialSection_dirichlet_continuous (k dk : ℝ → ℝ) (hk : ∀ t, HasDerivAt k (dk t) t)
    (hdk : Continuous dk) {N : ℕ} {g : ℍ → ℂ} (hg : SmoothCuspidal N g) :
    Continuous (fun p : ℍ × ℍ => hyperbolicDirichletPair (radialSection k p.2) g p.1) := by
  have h₁ : Continuous (fun p : ℍ × ℍ => dk (cuspRadialArgument p.1.re p.1.im p.2.re p.2.im)) :=
    hdk.comp continuous_cuspRadialArgument_pair
  have h (u : ℂ) : Continuous (fun p : ℍ × ℍ =>
      (dk (cuspRadialArgument p.1.re p.1.im p.2.re p.2.im) * cuspRadialGradient p.1 p.2 u) •
        conj (fderiv ℝ (g ∘ UpperHalfPlane.ofComplex) (p.1 : ℂ) u)) :=
    (h₁.mul (continuous_cuspRadialGradient.clm_apply continuous_const)).smul
      (((hg.continuousFderiv.comp continuous_fst).clm_apply continuous_const).star)
  have hc := ((UpperHalfPlane.continuous_im.comp (continuous_fst : Continuous (Prod.fst : ℍ × ℍ → ℍ))).pow 2).smul
    ((h 1).add (h I))
  exact hc.congr fun p => (radialSection_dirichlet k dk hk g p.1 p.2).symm

private theorem radialSection_dirichlet_integral (k dk : ℝ → ℝ) (hk : ∀ t, HasDerivAt k (dk t) t)
    (hdk : Continuous dk) (f g : ℍ → ℂ) (hf : Continuous f)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) (z : ℍ) :
    (∫ w : ℍ, f w * hyperbolicDirichletPair (radialSection k w) g z) =
      hyperbolicDirichletPair (cuspRadialSmoothing (fun t => (k t : ℂ)) f) g z := by
  let D := cuspRadialDifferential dk f z
  let G := fderiv ℝ (g ∘ UpperHalfPlane.ofComplex) (z : ℂ)
  have hInt : Integrable D := integrable_cuspRadialDifferential dk f hdk hf hr
    (fun _ ht => cuspRadialDerivative_vanishes hk hCut ht) z
  let L : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ := z.im ^ 2 •
    (((ContinuousLinearMap.toSpanSingleton ℂ (conj (G 1))).restrictScalars ℝ).comp
      (ContinuousLinearMap.apply ℝ ℂ 1) +
      ((ContinuousLinearMap.toSpanSingleton ℂ (conj (G I))).restrictScalars ℝ).comp
      (ContinuousLinearMap.apply ℝ ℂ I))
  have hL (T : ℂ →L[ℝ] ℂ) : L T = z.im ^ 2 • (T 1 * conj (G 1) + T I * conj (G I)) := rfl
  calc
    _ = ∫ w : ℍ, L (D w) := by
      apply integral_congr_ae (Eventually.of_forall fun w => ?_)
      rw [hL, radialSection_dirichlet k dk hk]
      simp only [D, cuspRadialDifferential, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
        Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    _ = L (∫ w : ℍ, D w) := L.integral_comp_comm hInt
    _ = _ := by
      simp only [hyperbolicDirichletPair, (hasFDerivAt_cuspRadialSmoothing_full k dk f hk hdk hf hr hCut z).fderiv, hL]
      rfl

set_option maxHeartbeats 900000 in
private theorem radialSection_dirichlet_integrable {N : ℕ} (k dk : ℝ → ℝ) (hk : ∀ t, HasDerivAt k (dk t) t)
    (hdk : Continuous dk) {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0)
    {f g : ℍ → ℂ} (hf : SmoothCuspidal N f) (hg : SmoothCuspidal N g) :
    Integrable (fun p : ℍ × ℍ => f p.2 * hyperbolicDirichletPair (radialSection k p.2) g p.1)
      ((cuspDomainMeasure N).prod volume) := by
  let R := Real.cosh r
  let P (z w : ℍ) := f w * hyperbolicDirichletPair (radialSection k w) g z
  have hP : Measurable (Function.uncurry P) :=
    ((hf.continuous.comp continuous_snd).mul (radialSection_dirichlet_continuous k dk hk hdk hg)).measurable
  let U (z : ℍ) := ‖weightedCuspPartial g 1 z‖
  let V (z : ℍ) := ‖weightedCuspPartial g I z‖
  let A (z : ℍ) := ENNReal.ofReal (U z ^ 2) + ENNReal.ofReal (V z ^ 2)
  let F (w : ℍ) := ENNReal.ofReal (‖f w‖ ^ 2)
  have hW (v : ℂ) : Continuous (weightedCuspPartial g v) :=
    UpperHalfPlane.continuous_im.smul (hg.continuousFderiv.clm_apply continuous_const)
  have hA₁ : Measurable (fun z => ENNReal.ofReal (U z ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((hW 1).norm.pow 2).measurable
  have hA₂ : Measurable (fun z => ENNReal.ofReal (V z ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((hW I).norm.pow 2).measurable
  have hA : Measurable A := hA₁.add hA₂
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (hf.continuous.norm.pow 2).measurable
  have hFinA : (∫⁻ z in gamma0FundamentalDomain N, A z) < ∞ := by
    unfold A
    rw [lintegral_add_left hA₁]
    exact ENNReal.add_lt_top.mpr ⟨lintegral_norm_sq_lt_top hg.memLpHorizontal, lintegral_norm_sq_lt_top hg.memLpVertical⟩
  obtain ⟨M, hM, b, hb, hb₀, hbCut, hMajor, hbMass⟩ := exists_normalized_radial_majorant
    (fun t => |dk t|) hdk.abs (fun _ => abs_nonneg _) hr (fun t ht => by simp [cuspRadialDerivative_vanishes hk hCut ht])
  apply integrable_of_radial_majorant N hP b hb hb₀ (Real.one_le_cosh _) hbCut hbMass A F hA hF
    (fun γ w => by simp [F, hf.invariant γ w]) hFinA (lintegral_norm_sq_lt_top hf.memLp)
    (C := ENNReal.ofReal (R * M)) ENNReal.ofReal_lt_top
  intro z w
  let a := cuspRadialArgument z.re z.im w.re w.im
  have hR : 0 ≤ R := zero_le_one.trans (Real.one_le_cosh r)
  have hUV : ‖f w‖ * (U z + V z) ≤ U z ^ 2 + V z ^ 2 + ‖f w‖ ^ 2 := by
    nlinarith only [sq_nonneg (‖f w‖ - U z), sq_nonneg (‖f w‖ - V z), sq_nonneg (U z), sq_nonneg (V z)]
  rw [← ofReal_norm]
  change ENNReal.ofReal ‖P z w‖ ≤ ENNReal.ofReal (R * M) * ENNReal.ofReal (b a) * (A z + F w)
  dsimp only [A, F]
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg hR hM.le), ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hR hM.le) (hb₀ a))]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ‖f w‖ * (R * |dk a| * (U z + V z)) := by
      change ‖f w * hyperbolicDirichletPair (radialSection k w) g z‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (radialSection_dirichlet_norm_le k dk hk g hCut z w) (norm_nonneg _)
    _ = R * |dk a| * (‖f w‖ * (U z + V z)) := by ring
    _ ≤ R * (M * b a) * (U z ^ 2 + V z ^ 2 + ‖f w‖ ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hMajor a) hR) hUV (by positivity)
        (mul_nonneg hR (mul_nonneg hM.le (hb₀ a)))
    _ = _ := by ring

  
theorem cuspRadialSmoothing_dirichlet_pair {N : ℕ} (k : ℝ → ℝ) (hk : ContDiff ℝ 2 k)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0)
    {f g : ℍ → ℂ} (hf : SmoothCuspidal N f) (hg : SmoothCuspidal N g) :
    (∫ z in gamma0FundamentalDomain N, hyperbolicDirichletPair
      (cuspRadialSmoothing (fun t => (k t : ℂ)) f) g z) =
    ∫ z in gamma0FundamentalDomain N, cuspRadialSmoothing (fun t => (cuspRadialPositiveLaplacian k t : ℂ)) f z * conj (g z) := by
  let dk := deriv k
  let P (z w : ℍ) := f w * hyperbolicDirichletPair (radialSection k w) g z
  let B := cuspRadialPositiveLaplacian k
  have hd (t : ℝ) : HasDerivAt k (dk t) t := (hk.differentiable (by norm_num) t).hasDerivAt
  have hdC : Continuous dk := hk.continuous_deriv (by norm_num)
  have hP : Measurable (Function.uncurry P) :=
    ((hf.continuous.comp continuous_snd).mul (radialSection_dirichlet_continuous k dk hd hdC hg)).measurable
  have hInv (γ : Gamma0Perm N) (z w : ℍ) : P (γ • z) (γ • w) = P z w := by
    simp only [P, hf.invariant γ w, radialSection_dirichlet_invariant k dk hd hg γ z w]
  have hInt : Integrable (Function.uncurry P) ((cuspDomainMeasure N).prod volume) :=
    radialSection_dirichlet_integrable k dk hd hdC hr hCut hf hg
  calc
    _ = ∫ z in gamma0FundamentalDomain N, ∫ w : ℍ, P z w := by
      exact integral_congr_ae (Eventually.of_forall fun z => (radialSection_dirichlet_integral k dk hd hdC f g hf.continuous hr hCut z).symm)
    _ = ∫ w in gamma0FundamentalDomain N, ∫ z : ℍ, P z w := gamma0_integral_kernel_exchange N P hP hInv hInt
    _ = ∫ w in gamma0FundamentalDomain N, f w * conj (cuspRadialSmoothing (fun t => (B t : ℂ)) g w) := by
      apply integral_congr_ae (Eventually.of_forall fun w => ?_)
      unfold P
      rw [integral_const_mul, radialSection_green k hk w hr hCut hg]
      congr 1
      unfold cuspRadialSmoothing
      rw [← integral_conj]
      apply integral_congr_ae (Eventually.of_forall fun z => ?_)
      rw [cuspRadialArgument_symm w.re w.im z.re z.im]
      simp [radialSection, B, map_mul]
    _ = _ := (cuspRadialSmoothing_pair_symm N B f g (cuspRadialPositiveLaplacian_continuous k hk)
      hf.continuous hg.continuous hr (cuspRadialPositiveLaplacian_zero k hCut)
      hf.invariant hg.invariant hf.memLp hg.memLp).symm

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

