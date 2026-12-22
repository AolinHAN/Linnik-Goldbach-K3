import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part033


/- Source module R13MassCuspRadialWeak

-/
section
open Complex Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

def smoothCuspidalEnergy (N : ℕ) (f : smoothCuspidalSpace N) : cuspEnergySubmodule N :=
  ⟨smoothCuspidalVector N f, Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ f)⟩

theorem smoothCuspidalEnergy_denseRange (N : ℕ) : DenseRange (smoothCuspidalEnergy N) := by
  intro x
  rw [closure_subtype]
  have h : Subtype.val '' range (smoothCuspidalEnergy N) = range (smoothCuspidalVector N) := by
    ext z
    constructor
    · rintro ⟨y, ⟨f, rfl⟩, rfl⟩
      exact ⟨f, rfl⟩
    · rintro ⟨f, rfl⟩
      exact ⟨smoothCuspidalEnergy N f, ⟨f, rfl⟩, rfl⟩
  rw [h]
  exact x.property

private theorem integrable_mass_product {N : ℕ} {f g : ℍ → ℂ}
    (hf : MemLp f 2 (cuspDomainMeasure N)) (hg : MemLp g 2 (cuspDomainMeasure N)) :
    Integrable (fun z => f z * conj (g z)) (cuspDomainMeasure N) := by
  apply (L2.integrable_inner (𝕜 := ℂ) (hg.toLp g) (hf.toLp f)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z hF hG
  rw [RCLike.inner_apply]
  change (hf.toLp f) z * conj ((hg.toLp g) z) = _
  rw [hF, hG]

theorem cuspMass_inner_eq_integral {N : ℕ} {f g : ℍ → ℂ}
    (hf : MemLp f 2 (cuspDomainMeasure N)) (hg : MemLp g 2 (cuspDomainMeasure N)) :
    ⟪hg.toLp g, hf.toLp f⟫_ℂ = ∫ z in gamma0FundamentalDomain N, f z * conj (g z) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z hF hG
  rw [RCLike.inner_apply]
  change (hf.toLp f) z * conj ((hg.toLp g) z) = _
  rw [hF, hG]

private theorem cuspDirichlet_pair_weighted (f g : ℍ → ℂ) (z : ℍ) : hyperbolicDirichletPair f g z =
    weightedCuspPartial f 1 z * conj (weightedCuspPartial g 1 z) +
      weightedCuspPartial f I z * conj (weightedCuspPartial g I z) := by
  simp only [hyperbolicDirichletPair, weightedCuspPartial, Complex.real_smul, Complex.ofReal_pow, map_mul, Complex.conj_ofReal]
  ring

theorem smoothCuspidalEnergy_dirichlet_pair {N : ℕ} (f g : smoothCuspidalSpace N) :
    ⟪smoothCuspidalEnergy N g, smoothCuspidalEnergy N f⟫_ℂ -
      ⟪cuspEnergyEmbedding N (smoothCuspidalEnergy N g), cuspEnergyEmbedding N (smoothCuspidalEnergy N f)⟫_ℂ =
    ∫ z in gamma0FundamentalDomain N, hyperbolicDirichletPair f.val g.val z := by
  rw [Submodule.coe_inner, PiLp.inner_apply, Fin.sum_univ_three, Submodule.coe_inner]
  change (⟪g.property.memLp.toLp g.val, f.property.memLp.toLp f.val⟫_ℂ +
      ⟪g.property.memLpHorizontal.toLp (weightedCuspPartial g.val 1),
        f.property.memLpHorizontal.toLp (weightedCuspPartial f.val 1)⟫_ℂ +
      ⟪g.property.memLpVertical.toLp (weightedCuspPartial g.val I),
        f.property.memLpVertical.toLp (weightedCuspPartial f.val I)⟫_ℂ) -
    ⟪g.property.memLp.toLp g.val, f.property.memLp.toLp f.val⟫_ℂ = _
  rw [cuspMass_inner_eq_integral f.property.memLpHorizontal g.property.memLpHorizontal,
    cuspMass_inner_eq_integral f.property.memLpVertical g.property.memLpVertical]
  simp_rw [cuspDirichlet_pair_weighted]
  rw [integral_add (integrable_mass_product f.property.memLpHorizontal g.property.memLpHorizontal)
    (integrable_mass_product f.property.memLpVertical g.property.memLpVertical)]
  ring

theorem cuspRadialPositiveLaplacian_contDiff_one (k : ℝ → ℝ) (hk : ContDiff ℝ 3 k) :
    ContDiff ℝ 1 (cuspRadialPositiveLaplacian k) := by
  have hd₂ : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (deriv k) :=
    (hk.of_le (show ((1 : WithTop ℕ∞) + 1) + 1 ≤ 3 by norm_num)).deriv'
  have hd₁ : ContDiff ℝ 1 (deriv k) := hd₂.of_le (by norm_num)
  unfold cuspRadialPositiveLaplacian
  exact ((((contDiff_id.pow 2).sub contDiff_const).mul hd₂.deriv').add
    ((contDiff_const.mul contDiff_id).mul hd₁)).neg

def smoothCuspidalRadial (N : ℕ) [NeZero N] (g : smoothCuspidalSpace N) (k : ℝ → ℝ) (hk : ContDiff ℝ 1 k)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) : smoothCuspidalSpace N :=
  ⟨cuspRadialSmoothing (fun t => (k t : ℂ)) g.val,
    g.property.radialSmoothing k (deriv k) (fun t => (hk.differentiable one_ne_zero t).hasDerivAt)
      (hk.continuous_deriv le_rfl) hr hCut⟩

theorem cuspEnergy_smooth_radial_laplacian (N : ℕ) [NeZero N] (k : ℝ → ℝ) (hk : ContDiff ℝ 3 k)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) (g : smoothCuspidalSpace N)
    (u : cuspEnergySubmodule N) :
    let R := smoothCuspidalEnergy N (smoothCuspidalRadial N g k (hk.of_le (by norm_num)) hr hCut)
    let L := smoothCuspidalEnergy N (smoothCuspidalRadial N g (cuspRadialPositiveLaplacian k)
      (cuspRadialPositiveLaplacian_contDiff_one k hk) hr (cuspRadialPositiveLaplacian_zero k hCut))
    ⟪R, u⟫_ℂ - ⟪cuspEnergyEmbedding N R, cuspEnergyEmbedding N u⟫_ℂ =
      ⟪cuspEnergyEmbedding N L, cuspEnergyEmbedding N u⟫_ℂ := by
  let B := cuspRadialPositiveLaplacian k
  let F := smoothCuspidalRadial N g k (hk.of_le (by norm_num)) hr hCut
  let G := smoothCuspidalRadial N g B (cuspRadialPositiveLaplacian_contDiff_one k hk) hr
    (cuspRadialPositiveLaplacian_zero k hCut)
  let R := smoothCuspidalEnergy N F
  let L := smoothCuspidalEnergy N G
  let i := cuspEnergyEmbedding N
  let S := {z : cuspEnergySubmodule N | ⟪R, z⟫_ℂ - ⟪i R, i z⟫_ℂ = ⟪i L, i z⟫_ℂ}
  have hS : IsClosed S := isClosed_eq ((continuous_const.inner continuous_id).sub
    (continuous_const.inner i.continuous)) (continuous_const.inner i.continuous)
  have hCore (f : smoothCuspidalSpace N) : smoothCuspidalEnergy N f ∈ S := by
    have h₁ := smoothCuspidalEnergy_dirichlet_pair F f
    change _ = ∫ z in gamma0FundamentalDomain N, hyperbolicDirichletPair
      (cuspRadialSmoothing (fun t => (k t : ℂ)) g.val) f.val z at h₁
    rw [cuspRadialSmoothing_dirichlet_pair k (hk.of_le (by norm_num)) hr hCut g.property f.property] at h₁
    have h₂ : ⟪i (smoothCuspidalEnergy N f), i L⟫_ℂ =
        ∫ z in gamma0FundamentalDomain N, cuspRadialSmoothing (fun t => (B t : ℂ)) g.val z * conj (f.val z) :=
      cuspMass_inner_eq_integral G.property.memLp f.property.memLp
    rw [← h₂] at h₁
    have hc := congrArg (starRingEnd ℂ) h₁
    let s := smoothCuspidalEnergy N f
    change conj (⟪s, R⟫_ℂ - ⟪i s, i R⟫_ℂ) = conj ⟪i s, i L⟫_ℂ at hc
    have hC₁ : conj ⟪s, R⟫_ℂ = ⟪R, s⟫_ℂ := inner_conj_symm (𝕜 := ℂ) R s
    have hC₂ (x : cuspMassSubmodule N) : conj ⟪i s, x⟫_ℂ = ⟪x, i s⟫_ℂ := inner_conj_symm (𝕜 := ℂ) x (i s)
    rw [map_sub, hC₁, hC₂, hC₂] at hc
    exact hc
  exact hS.closure_subset (closure_mono (range_subset_iff.mpr hCore) (smoothCuspidalEnergy_denseRange N u))

  
theorem cuspEnergyResolvent_radial_eigenpair (N : ℕ) [NeZero N] (k : ℝ → ℝ) (hk : ContDiff ℝ 3 k)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) (g : smoothCuspidalSpace N)
    {w : ℂ} (hw : w ≠ 0) {z : cuspMassSubmodule N}
    (hz : cuspEnergyResolvent (cuspEnergyEmbedding N) z = w • z) :
    let R := smoothCuspidalEnergy N (smoothCuspidalRadial N g k (hk.of_le (by norm_num)) hr hCut)
    let L := smoothCuspidalEnergy N (smoothCuspidalRadial N g (cuspRadialPositiveLaplacian k)
      (cuspRadialPositiveLaplacian_contDiff_one k hk) hr (cuspRadialPositiveLaplacian_zero k hCut))
    ⟪cuspEnergyEmbedding N L, z⟫_ℂ = (w⁻¹ - 1) * ⟪cuspEnergyEmbedding N R, z⟫_ℂ := by
  obtain ⟨u, hu, hWeak⟩ := cuspEnergyEmbedding_weak_laplacian N hw hz
  let R := smoothCuspidalEnergy N (smoothCuspidalRadial N g k (hk.of_le (by norm_num)) hr hCut)
  let L := smoothCuspidalEnergy N (smoothCuspidalRadial N g (cuspRadialPositiveLaplacian k)
    (cuspRadialPositiveLaplacian_contDiff_one k hk) hr (cuspRadialPositiveLaplacian_zero k hCut))
  have he := (cuspEnergy_smooth_radial_laplacian N k hk hr hCut g u).symm.trans (hWeak R)
  change ⟪cuspEnergyEmbedding N L, cuspEnergyEmbedding N u⟫_ℂ =
    (w⁻¹ - 1) * ⟪cuspEnergyEmbedding N R, cuspEnergyEmbedding N u⟫_ℂ at he
  have hSmul (v : cuspMassSubmodule N) : ⟪v, w • z⟫_ℂ = w * ⟪v, z⟫_ℂ := inner_smul_right (𝕜 := ℂ) v z w
  rw [hu, hSmul, hSmul, mul_left_comm (w⁻¹ - 1) w] at he
  exact mul_left_cancel₀ hw he

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspRadialMass

-/
section
open Complex Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

def smoothCuspidalMass (N : ℕ) : smoothCuspidalSpace N →ₗ[ℂ] cuspMassSubmodule N := by
  let E : smoothCuspidalSpace N →ₗ[ℂ] cuspEnergySubmodule N :=
    { toFun := smoothCuspidalEnergy N
      map_add' := fun f g => Subtype.ext ((smoothCuspidalVector N).map_add f g)
      map_smul' := by
        intro c f
        apply Subtype.ext
        change smoothCuspidalVector N (c • f) = c • smoothCuspidalVector N f
        exact (smoothCuspidalVector N).map_smul c f }
  exact (cuspEnergyEmbedding N).toLinearMap.comp E

theorem smoothCuspidalMass_denseRange (N : ℕ) : DenseRange (smoothCuspidalMass N) := by
  exact (cuspEnergyEmbedding_denseRange N).comp (smoothCuspidalEnergy_denseRange N) (cuspEnergyEmbedding N).continuous

def smoothCuspidalRadialLinear (N : ℕ) [NeZero N] (k : ℝ → ℝ) (hk : ContDiff ℝ 1 k)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) :
    smoothCuspidalSpace N →ₗ[ℂ] smoothCuspidalSpace N where
  toFun f := smoothCuspidalRadial N f k hk hr hCut
  map_add' f g := by
    apply Subtype.ext
    funext z
    let A (w : ℍ) := (k (cuspRadialArgument z.re z.im w.re w.im) : ℂ)
    change (∫ w : ℍ, A w * (f.val w + g.val w)) = (∫ w : ℍ, A w * f.val w) + ∫ w : ℍ, A w * g.val w
    have hI (F : smoothCuspidalSpace N) : Integrable (fun w => A w * F.val w) :=
      integrable_cuspRadialSmoothing _ _ (Complex.continuous_ofReal.comp hk.continuous) F.property.continuous
        (Real.one_le_cosh r) (fun t ht => by simp [hCut t ht]) z
    simp only [mul_add]
    exact integral_add (hI f) (hI g)
  map_smul' c f := by
    apply Subtype.ext
    funext z
    let A (w : ℍ) := (k (cuspRadialArgument z.re z.im w.re w.im) : ℂ)
    change (∫ w : ℍ, A w * (c * f.val w)) = c * ∫ w : ℍ, A w * f.val w
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun w => mul_left_comm _ _ _)

private theorem cuspMass_norm_sq (N : ℕ) (f : smoothCuspidalSpace N) :
    ENNReal.ofReal (‖smoothCuspidalMass N f‖ ^ 2) =
      ∫⁻ z in gamma0FundamentalDomain N, ENNReal.ofReal (‖f.val z‖ ^ 2) := by
  change ENNReal.ofReal (‖f.property.memLp.toLp f.val‖ ^ 2) = _
  rw [ofReal_lp_two_norm_sq_eq_lintegral]
  exact lintegral_congr_ae (f.property.memLp.coeFn_toLp.mono fun z hz =>
    congrArg (fun a : ℂ => ENNReal.ofReal (‖a‖ ^ 2)) hz)

private theorem smoothCuspidalRadial_mass_norm_bound (N : ℕ) [NeZero N] (k : ℝ → ℝ) (hk : ContDiff ℝ 1 k)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ f : smoothCuspidalSpace N,
      ‖smoothCuspidalMass N (smoothCuspidalRadialLinear N k hk hr hCut f)‖ ≤ M * ‖smoothCuspidalMass N f‖ := by
  obtain ⟨M, hM, hBound⟩ := cuspRadialSmoothing_signed_bound N k hk.continuous hr hCut
  refine ⟨M, hM, fun f => ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM.le (norm_nonneg _))).mp
  rw [mul_pow]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_mul (sq_nonneg M), cuspMass_norm_sq, cuspMass_norm_sq]
  exact hBound f.val f.property.continuous f.property.invariant

private theorem exists_dense_range_bounded_extension {V X E : Type*}
    [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (T : V →ₗ[ℂ] X) (hT : DenseRange T) (R : V →ₗ[ℂ] E) (M : ℝ)
    (hM : ∀ f : V, ‖R f‖ ≤ M * ‖T f‖) : ∃ A : X →L[ℂ] E, ∀ f : V, A (T f) = R f := by
  have hKer : T.ker ≤ R.ker := by
    intro f hf
    have h := hM f
    change ‖R f‖ ≤ M * ‖T f‖ at h
    rw [LinearMap.mem_ker.mp hf, norm_zero, mul_zero] at h
    exact LinearMap.mem_ker.mpr (norm_le_zero_iff.mp h)
  let S := T.range
  let Q : S →ₗ[ℂ] E := (T.ker.liftQ R hKer).comp T.quotKerEquivRange.symm.toLinearMap
  have hQ (f : V) : Q (T.rangeRestrict f) = R f := by
    have hf : T.quotKerEquivRange (Submodule.Quotient.mk f) = T.rangeRestrict f :=
      Subtype.ext (T.quotKerEquivRange_apply_mk f)
    rw [← hf]
    simp [Q]
  have hNorm (s : S) : ‖Q s‖ ≤ M * ‖s‖ := by
    obtain ⟨f, hf⟩ := s.property
    have eq : T.rangeRestrict f = s := Subtype.ext hf
    rw [← eq, hQ]
    exact hM f
  let F : S →L[ℂ] E := LinearMap.mkContinuous (E := S) (F := E) Q M hNorm
  let : IsUniformAddGroup S := inferInstanceAs (IsUniformAddGroup S.toAddSubgroup)
  let incl := S.subtypeL
  have hD : DenseRange incl := by
    intro x
    apply closure_mono _ (hT x)
    rintro _ ⟨f, rfl⟩
    exact ⟨T.rangeRestrict f, rfl⟩
  have hi : IsUniformInducing incl := (show Isometry incl from fun _ _ => rfl).isUniformInducing
  let A : X →L[ℂ] E := ContinuousLinearMap.extend (E := S) (F := E) (Eₗ := X) F incl
  refine ⟨A, fun f => ?_⟩
  exact (ContinuousLinearMap.extend_eq (E := S) (F := E) (Eₗ := X) F hD hi (T.rangeRestrict f)).trans (hQ f)

theorem exists_cuspMassCore_extension (N : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (R : smoothCuspidalSpace N →ₗ[ℂ] E) (M : ℝ)
    (hM : ∀ f : smoothCuspidalSpace N, ‖R f‖ ≤ M * ‖smoothCuspidalMass N f‖) :
    ∃ A : cuspMassSubmodule N →L[ℂ] E, ∀ f : smoothCuspidalSpace N,
      A (smoothCuspidalMass N f) = R f :=
  exists_dense_range_bounded_extension (smoothCuspidalMass N) (smoothCuspidalMass_denseRange N) R M hM

private theorem exists_smoothCuspidalRadialMass (N : ℕ) [NeZero N] (k : ℝ → ℝ) (hk : ContDiff ℝ 1 k)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) :
    ∃ A : cuspMassSubmodule N →L[ℂ] cuspMassSubmodule N, ∀ f : smoothCuspidalSpace N,
      A (smoothCuspidalMass N f) = smoothCuspidalMass N (smoothCuspidalRadial N f k hk hr hCut) := by
  obtain ⟨M, _, hM⟩ := smoothCuspidalRadial_mass_norm_bound N k hk hr hCut
  exact exists_cuspMassCore_extension N ((smoothCuspidalMass N).comp (smoothCuspidalRadialLinear N k hk hr hCut)) M hM

def smoothCuspidalRadialMass (N : ℕ) [NeZero N] (k : ℝ → ℝ) (hk : ContDiff ℝ 1 k)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) : cuspMassSubmodule N →L[ℂ] cuspMassSubmodule N :=
  (exists_smoothCuspidalRadialMass N k hk hr hCut).choose

theorem smoothCuspidalRadialMass_apply_core (N : ℕ) [NeZero N] (k : ℝ → ℝ) (hk : ContDiff ℝ 1 k)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) (f : smoothCuspidalSpace N) :
    smoothCuspidalRadialMass N k hk hr hCut (smoothCuspidalMass N f) =
      smoothCuspidalMass N (smoothCuspidalRadial N f k hk hr hCut) :=
  (exists_smoothCuspidalRadialMass N k hk hr hCut).choose_spec f

private theorem smoothCuspidalMass_inner {N : ℕ} (f g : smoothCuspidalSpace N) :
    ⟪smoothCuspidalMass N g, smoothCuspidalMass N f⟫_ℂ =
      ∫ z in gamma0FundamentalDomain N, f.val z * conj (g.val z) :=
  cuspMass_inner_eq_integral f.property.memLp g.property.memLp

theorem smoothCuspidalRadialMass_symmetric (N : ℕ) [NeZero N] (k : ℝ → ℝ) (hk : ContDiff ℝ 1 k)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) (x y : cuspMassSubmodule N) :
    let R := smoothCuspidalRadialMass N k hk hr hCut
    ⟪R x, y⟫_ℂ = ⟪x, R y⟫_ℂ := by
  let R := smoothCuspidalRadialMass N k hk hr hCut
  let T := smoothCuspidalMass N
  have hc (f g : smoothCuspidalSpace N) : ⟪R (T f), T g⟫_ℂ = ⟪T f, R (T g)⟫_ℂ := by
    change ⟪R (smoothCuspidalMass N f), smoothCuspidalMass N g⟫_ℂ = ⟪smoothCuspidalMass N f, R (smoothCuspidalMass N g)⟫_ℂ
    rw [smoothCuspidalRadialMass_apply_core, smoothCuspidalRadialMass_apply_core,
      smoothCuspidalMass_inner, smoothCuspidalMass_inner]
    exact (cuspRadialSmoothing_pair_symm N k g.val f.val hk.continuous g.property.continuous f.property.continuous
      hr hCut g.property.invariant f.property.invariant g.property.memLp f.property.memLp).symm
  have hy (f : smoothCuspidalSpace N) : ⟪R (T f), y⟫_ℂ = ⟪T f, R y⟫_ℂ := by
    let S := {v : cuspMassSubmodule N | ⟪R (T f), v⟫_ℂ = ⟪T f, R v⟫_ℂ}
    have h₁ : Continuous (fun v : cuspMassSubmodule N => ⟪R (T f), v⟫_ℂ) :=
      (continuous_const (y := R (T f))).inner (𝕜 := ℂ) continuous_id
    have h₂ : Continuous (fun v : cuspMassSubmodule N => ⟪T f, R v⟫_ℂ) :=
      (continuous_const (y := T f)).inner (𝕜 := ℂ) R.continuous
    have hS : IsClosed S := isClosed_eq h₁ h₂
    exact hS.closure_subset (closure_mono (range_subset_iff.mpr (hc f)) (smoothCuspidalMass_denseRange N y))
  let S := {v : cuspMassSubmodule N | ⟪R v, y⟫_ℂ = ⟪v, R y⟫_ℂ}
  have h₁ : Continuous (fun v : cuspMassSubmodule N => ⟪R v, y⟫_ℂ) :=
    R.continuous.inner (𝕜 := ℂ) (continuous_const (y := y))
  have h₂ : Continuous (fun v : cuspMassSubmodule N => ⟪v, R y⟫_ℂ) :=
    continuous_id.inner (𝕜 := ℂ) (continuous_const (y := R y))
  have hS : IsClosed S := isClosed_eq h₁ h₂
  exact hS.closure_subset (closure_mono (range_subset_iff.mpr hy) (smoothCuspidalMass_denseRange N x))

  
theorem smoothCuspidalRadialMass_eigenrelation (N : ℕ) [NeZero N] (k : ℝ → ℝ) (hk : ContDiff ℝ 3 k)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0)
    {w : ℂ} (hw : w ≠ 0) {z : cuspMassSubmodule N}
    (hz : cuspEnergyResolvent (cuspEnergyEmbedding N) z = w • z) :
    let R := smoothCuspidalRadialMass N k (hk.of_le (by norm_num)) hr hCut
    let L := smoothCuspidalRadialMass N (cuspRadialPositiveLaplacian k) (cuspRadialPositiveLaplacian_contDiff_one k hk)
      hr (cuspRadialPositiveLaplacian_zero k hCut)
    L z = (w⁻¹ - 1) • R z := by
  let R := smoothCuspidalRadialMass N k (hk.of_le (by norm_num)) hr hCut
  let L := smoothCuspidalRadialMass N (cuspRadialPositiveLaplacian k) (cuspRadialPositiveLaplacian_contDiff_one k hk)
    hr (cuspRadialPositiveLaplacian_zero k hCut)
  let A := L z
  let B := (w⁻¹ - 1) • R z
  let S := {v : cuspMassSubmodule N | ⟪v, A⟫_ℂ = ⟪v, B⟫_ℂ}
  have hCont (v : cuspMassSubmodule N) : Continuous (fun x : cuspMassSubmodule N => ⟪x, v⟫_ℂ) :=
    continuous_id.inner (𝕜 := ℂ) (continuous_const (y := v))
  have hS : IsClosed S := isClosed_eq (hCont A) (hCont B)
  have hCore (f : smoothCuspidalSpace N) : smoothCuspidalMass N f ∈ S := by
    let T := smoothCuspidalMass N f
    have hR : ⟪R T, z⟫_ℂ = ⟪T, R z⟫_ℂ := smoothCuspidalRadialMass_symmetric N k _ hr hCut T z
    have hL : ⟪L T, z⟫_ℂ = ⟪T, L z⟫_ℂ := smoothCuspidalRadialMass_symmetric N _ _ hr
      (cuspRadialPositiveLaplacian_zero k hCut) T z
    have he := cuspEnergyResolvent_radial_eigenpair N k hk hr hCut f hw hz
    have hTR : R T = cuspEnergyEmbedding N (smoothCuspidalEnergy N
        (smoothCuspidalRadial N f k (hk.of_le (by norm_num)) hr hCut)) :=
      smoothCuspidalRadialMass_apply_core N k _ hr hCut f
    have hTL : L T = cuspEnergyEmbedding N (smoothCuspidalEnergy N
        (smoothCuspidalRadial N f (cuspRadialPositiveLaplacian k) (cuspRadialPositiveLaplacian_contDiff_one k hk)
          hr (cuspRadialPositiveLaplacian_zero k hCut))) :=
      smoothCuspidalRadialMass_apply_core N _ _ hr (cuspRadialPositiveLaplacian_zero k hCut) f
    change ⟪T, L z⟫_ℂ = ⟪T, (w⁻¹ - 1) • R z⟫_ℂ
    calc
      _ = ⟪L T, z⟫_ℂ := hL.symm
      _ = (w⁻¹ - 1) * ⟪R T, z⟫_ℂ := by rw [hTR, hTL]; exact he
      _ = (w⁻¹ - 1) * ⟪T, R z⟫_ℂ := by rw [hR]
      _ = _ := (inner_smul_right (𝕜 := ℂ) T (R z) (w⁻¹ - 1)).symm
  change A = B
  apply ext_inner_left ℂ
  intro v
  exact hS.closure_subset (closure_mono (range_subset_iff.mpr hCore) (smoothCuspidalMass_denseRange N v))

def smoothCuspidalRadialEnergy (N : ℕ) [NeZero N] (k : ℝ → ℝ) (hk : ContDiff ℝ 3 k)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) : cuspMassSubmodule N →L[ℂ] cuspEnergySubmodule N :=
  let B := smoothCuspidalRadialMass N k (hk.of_le (by norm_num)) hr hCut
  let C := smoothCuspidalRadialMass N (cuspRadialPositiveLaplacian k) (cuspRadialPositiveLaplacian_contDiff_one k hk)
    hr (cuspRadialPositiveLaplacian_zero k hCut)
  (cuspEnergyEmbedding N).adjoint.comp (B + C)

theorem smoothCuspidalRadialEnergy_apply_core (N : ℕ) [NeZero N] (k : ℝ → ℝ) (hk : ContDiff ℝ 3 k)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) (f : smoothCuspidalSpace N) :
    smoothCuspidalRadialEnergy N k hk hr hCut (smoothCuspidalMass N f) =
      smoothCuspidalEnergy N (smoothCuspidalRadial N f k (hk.of_le (by norm_num)) hr hCut) := by
  let h₁ : ContDiff ℝ 1 k := hk.of_le (by norm_num)
  let q := cuspRadialPositiveLaplacian k
  let h₂ := cuspRadialPositiveLaplacian_contDiff_one k hk
  let hCut₂ := cuspRadialPositiveLaplacian_zero k hCut
  let B := smoothCuspidalRadialMass N k h₁ hr hCut
  let C := smoothCuspidalRadialMass N q h₂ hr hCut₂
  let i := cuspEnergyEmbedding N
  let T := smoothCuspidalMass N f
  let b := smoothCuspidalEnergy N (smoothCuspidalRadial N f k h₁ hr hCut)
  let c := smoothCuspidalEnergy N (smoothCuspidalRadial N f q h₂ hr hCut₂)
  have hb : B T = i b := smoothCuspidalRadialMass_apply_core N k h₁ hr hCut f
  have hc : C T = i c := smoothCuspidalRadialMass_apply_core N q h₂ hr hCut₂ f
  change i.adjoint (B T + C T) = b
  symm
  apply ext_inner_right ℂ
  intro v
  have h := cuspEnergy_smooth_radial_laplacian N k hk hr hCut f v
  change ⟪b, v⟫_ℂ - ⟪i b, i v⟫_ℂ = ⟪i c, i v⟫_ℂ at h
  rw [i.adjoint_inner_left, hb, hc, inner_add_left]
  linear_combination h

  
theorem smoothCuspidalRadialMass_resolvent_factor (N : ℕ) [NeZero N] (k : ℝ → ℝ) (hk : ContDiff ℝ 3 k)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) (u : cuspMassSubmodule N) :
    let B := smoothCuspidalRadialMass N k (hk.of_le (by norm_num)) hr hCut
    let C := smoothCuspidalRadialMass N (cuspRadialPositiveLaplacian k) (cuspRadialPositiveLaplacian_contDiff_one k hk)
      hr (cuspRadialPositiveLaplacian_zero k hCut)
    B u = cuspEnergyResolvent (cuspEnergyEmbedding N) (B u + C u) := by
  let h₁ : ContDiff ℝ 1 k := hk.of_le (by norm_num)
  let q := cuspRadialPositiveLaplacian k
  let h₂ := cuspRadialPositiveLaplacian_contDiff_one k hk
  let hCut₂ := cuspRadialPositiveLaplacian_zero k hCut
  let B := smoothCuspidalRadialMass N k h₁ hr hCut
  let C := smoothCuspidalRadialMass N q h₂ hr hCut₂
  let i := cuspEnergyEmbedding N
  let R := cuspEnergyResolvent i
  let S := {v : cuspMassSubmodule N | B v = R (B v + C v)}
  have hS : IsClosed S := isClosed_eq B.continuous (R.continuous.comp (B.continuous.add C.continuous))
  have hc (f : smoothCuspidalSpace N) : smoothCuspidalMass N f ∈ S := by
    let T := smoothCuspidalMass N f
    let b := smoothCuspidalEnergy N (smoothCuspidalRadial N f k h₁ hr hCut)
    have hb : B T = i b := smoothCuspidalRadialMass_apply_core N k h₁ hr hCut f
    have hEq : i.adjoint (B T + C T) = b := smoothCuspidalRadialEnergy_apply_core N k hk hr hCut f
    change B T = R (B T + C T)
    exact hb.trans (congrArg i hEq.symm)
  exact hS.closure_subset (closure_mono (range_subset_iff.mpr hc) (smoothCuspidalMass_denseRange N u))

theorem smoothCuspidalRadialMass_preserves_eigenvalue (N : ℕ) [NeZero N] (k : ℝ → ℝ) (hk : ContDiff ℝ 3 k)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0)
    {w : ℂ} {u : cuspMassSubmodule N} (hu : cuspEnergyResolvent (cuspEnergyEmbedding N) u = w • u) :
    let B := smoothCuspidalRadialMass N k (hk.of_le (by norm_num)) hr hCut
    cuspEnergyResolvent (cuspEnergyEmbedding N) (B u) = w • B u := by
  let B := smoothCuspidalRadialMass N k (hk.of_le (by norm_num)) hr hCut
  let C := smoothCuspidalRadialMass N (cuspRadialPositiveLaplacian k) (cuspRadialPositiveLaplacian_contDiff_one k hk)
    hr (cuspRadialPositiveLaplacian_zero k hCut)
  let i := cuspEnergyEmbedding N
  let R := cuspEnergyResolvent i
  have hFac (v : cuspMassSubmodule N) : B v = R (B v + C v) :=
    smoothCuspidalRadialMass_resolvent_factor N k hk hr hCut v
  have hS (a b : cuspMassSubmodule N) : ⟪R a, b⟫_ℂ = ⟪a, R b⟫_ℂ := by
    have hAdj : R.adjoint = R := (cuspEnergyResolvent_isSelfAdjoint i).adjoint_eq
    exact (congrArg (fun A : cuspMassSubmodule N →L[ℂ] cuspMassSubmodule N => ⟪A a, b⟫_ℂ) hAdj.symm).trans
      (R.adjoint_inner_left b a)
  have hFlip : B u = B (R u) + C (R u) := by
    apply ext_inner_left ℂ
    intro v
    calc
      ⟪v, B u⟫_ℂ = ⟪B v, u⟫_ℂ := (smoothCuspidalRadialMass_symmetric N k _ hr hCut v u).symm
      _ = ⟪R (B v + C v), u⟫_ℂ := congrArg (fun x => ⟪x, u⟫_ℂ) (hFac v)
      _ = ⟪B v + C v, R u⟫_ℂ := hS _ _
      _ = ⟪v, B (R u) + C (R u)⟫_ℂ := by
        rw [inner_add_left, inner_add_right, smoothCuspidalRadialMass_symmetric N k _ hr hCut,
          smoothCuspidalRadialMass_symmetric N _ _ hr (cuspRadialPositiveLaplacian_zero k hCut)]
  change R (B u) = w • B u
  change R u = w • u at hu
  calc
    _ = R (B (R u) + C (R u)) := congrArg R hFlip
    _ = R (w • (B u + C u)) := by rw [hu, B.map_smul, C.map_smul, smul_add]
    _ = _ := by rw [R.map_smul, ← hFac u]

theorem smoothCuspidalRadialMass_contract (N : ℕ) [NeZero N] (k : ℝ → ℝ) (hk : ContDiff ℝ 1 k)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) (hPos : ∀ t, 0 ≤ k t)
    (hMass : cuspRadialSmoothing (fun t => (k t : ℂ)) (fun _ => 1) UpperHalfPlane.I = 1)
    (u : cuspMassSubmodule N) : ‖smoothCuspidalRadialMass N k hk hr hCut u‖ ≤ ‖u‖ := by
  let R := smoothCuspidalRadialMass N k hk hr hCut
  let S := {v : cuspMassSubmodule N | ‖R v‖ ≤ ‖v‖}
  have hS : IsClosed S := isClosed_le R.continuous.norm continuous_norm
  have hCore (f : smoothCuspidalSpace N) : smoothCuspidalMass N f ∈ S := by
    change ‖smoothCuspidalRadialMass N k hk hr hCut (smoothCuspidalMass N f)‖ ≤ ‖smoothCuspidalMass N f‖
    rw [smoothCuspidalRadialMass_apply_core]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
    rw [cuspMass_norm_sq, cuspMass_norm_sq]
    exact cuspRadialSmoothing_l2_contract N k f.val hk.continuous f.property.continuous hPos (Real.one_le_cosh r)
      hCut hMass f.property.invariant
  exact hS.closure_subset (closure_mono (range_subset_iff.mpr hCore) (smoothCuspidalMass_denseRange N u))

private theorem cuspMass_norm_sq_integral (N : ℕ) (f : smoothCuspidalSpace N) :
    ‖smoothCuspidalMass N f‖ ^ 2 = ∫ w in gamma0FundamentalDomain N, ‖f.val w‖ ^ 2 := by
  have hI := (memLp_two_iff_integrable_sq_norm f.property.memLp.aestronglyMeasurable).mp f.property.memLp
  have hp : 0 ≤ ∫ w in gamma0FundamentalDomain N, ‖f.val w‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h := cuspMass_norm_sq N f
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ => sq_nonneg _)] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) hp).mp h

set_option maxHeartbeats 1000000 in
  
theorem smoothCuspidalRadialMass_tendsto (N : ℕ) [NeZero N] (k : ℕ → ℝ → ℝ) (hk : ∀ j, ContDiff ℝ 1 (k j))
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hr₀ : ∀ j, 0 ≤ r j)
    (hCut : ∀ j t, t > Real.cosh (r j) → k j t = 0) (hPos : ∀ j t, 0 ≤ k j t)
    (hMass : ∀ j, cuspRadialSmoothing (fun t => (k j t : ℂ)) (fun _ => 1) UpperHalfPlane.I = 1)
    (u : cuspMassSubmodule N) : Tendsto (fun j => smoothCuspidalRadialMass N (k j) (hk j) (hr₀ j) (hCut j) u) atTop (𝓝 u) := by
  let A (j : ℕ) := smoothCuspidalRadialMass N (k j) (hk j) (hr₀ j) (hCut j)
  let T := smoothCuspidalMass N
  have hCore (f : smoothCuspidalSpace N) : Tendsto (fun j => A j (T f)) atTop (𝓝 (T f)) := by
    let E (j : ℕ) := smoothCuspidalRadial N f (k j) (hk j) (hr₀ j) (hCut j)
    have hSeq (j : ℕ) : dist (A j (T f)) (T f) ^ 2 =
        ∫ w in gamma0FundamentalDomain N, ‖cuspRadialSmoothing (fun t => (k j t : ℂ)) f.val w - f.val w‖ ^ 2 := by
      have he : A j (T f) = T (E j) := smoothCuspidalRadialMass_apply_core N (k j) (hk j) (hr₀ j) (hCut j) f
      rw [he, dist_eq_norm, ← T.map_sub, cuspMass_norm_sq_integral]
      rfl
    have hL := cuspRadialSmoothing_l2_tendsto N k f.val f.property.continuous hr hr₀
      (fun j => (hk j).continuous) hPos hCut hMass f.property.invariant f.property.memLp
    have hL' : Tendsto (fun j => dist (A j (T f)) (T f) ^ 2) atTop (𝓝 0) := hL.congr (fun j => (hSeq j).symm)
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (dist_nonneg)] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hL'
  have hLip (j : ℕ) (a b : cuspMassSubmodule N) : dist (A j a) (A j b) ≤ dist a b := by
    rw [dist_eq_norm, dist_eq_norm, ← (A j).map_sub]
    exact smoothCuspidalRadialMass_contract N (k j) (hk j) (hr₀ j) (hCut j) (hPos j) (hMass j) (a - b)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨v, ⟨f, rfl⟩, hf⟩ := Metric.mem_closure_iff.mp (smoothCuspidalMass_denseRange N u) (ε / 3) (by positivity)
  have hd : dist (T f) u < ε / 3 := by simpa only [dist_comm] using hf
  filter_upwards [Metric.tendsto_nhds.mp (hCore f) (ε / 3) (by positivity)] with j hj
  have hTri := dist_triangle (A j u) (A j (T f)) u
  have hTri' := dist_triangle (A j (T f)) (T f) u
  have hL := hLip j u (T f)
  rw [dist_comm u (T f)] at hL
  linarith

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspMaassSpanning

-/
section
open Filter Set
open scoped Topology UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

abbrev cuspResolventEigenspace (N : ℕ) (w : ℂ) :=
  Module.End.eigenspace ((cuspEnergyResolvent (cuspEnergyEmbedding N) :
    cuspMassSubmodule N →L[ℂ] cuspMassSubmodule N) : Module.End ℂ (cuspMassSubmodule N)) w

theorem cuspResolventEigenspace_finiteDimensional (N : ℕ) [NeZero N] {w : ℂ} (hw : w ≠ 0) :
    FiniteDimensional ℂ (cuspResolventEigenspace N w) := by
  let H := cuspMassSubmodule N
  let E := cuspResolventEigenspace N w
  let R := cuspEnergyResolvent (cuspEnergyEmbedding N)
  have hR : IsCompactOperator R := (cuspEnergyEmbedding_compact N).comp_clm (cuspEnergyEmbedding N).adjoint
  have hClosed : IsClosed (E : Set H) := by
    have hSet : (E : Set H) = {v : H | R v = w • v} := by
      ext v
      exact Module.End.mem_eigenspace_iff
    rw [hSet]
    exact isClosed_eq R.continuous (continuous_const_smul w)
  let A : E →L[ℂ] E := (R.comp E.subtypeL).codRestrict E (fun v => by
    change R (v : H) ∈ E
    have hv : R (v : H) = w • (v : H) := Module.End.mem_eigenspace_iff.mp v.property
    rw [hv]
    exact E.smul_mem w v.property)
  have hA : IsCompactOperator A := (hR.comp_clm E.subtypeL).codRestrict _ hClosed
  have he : (ContinuousLinearMap.id ℂ E) = w⁻¹ • A := by
    apply ContinuousLinearMap.ext
    intro v
    apply Subtype.ext
    change (v : H) = w⁻¹ • R (v : H)
    have hv : R (v : H) = w • (v : H) := Module.End.mem_eigenspace_iff.mp v.property
    rw [hv, smul_smul, inv_mul_cancel₀ hw, one_smul]
  have hid : IsCompactOperator (ContinuousLinearMap.id ℂ E) := he.symm ▸ hA.smul w⁻¹
  exact (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ) (E := E)).mp hid

def cuspResolventRadial (N : ℕ) [NeZero N] (w : ℂ) (k : ℝ → ℝ) (hk : ContDiff ℝ 3 k)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) :
    cuspResolventEigenspace N w →L[ℂ] cuspResolventEigenspace N w :=
  let E := cuspResolventEigenspace N w
  let R := smoothCuspidalRadialMass N k (hk.of_le (by norm_num)) hr hCut
  (R.comp E.subtypeL).codRestrict E fun v => Module.End.mem_eigenspace_iff.mpr
    (smoothCuspidalRadialMass_preserves_eigenvalue N k hk hr hCut (Module.End.mem_eigenspace_iff.mp v.property))

private theorem span_range_eq_top_of_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (A : ℕ → E → E) (hLim : ∀ v : E, Tendsto (fun j => A j v) atTop (𝓝 v)) :
    Submodule.span ℂ (⋃ j : ℕ, range (A j)) = ⊤ := by
  let S := Submodule.span ℂ (⋃ j : ℕ, range (A j))
  have hClosed : IsClosed (S : Set E) := S.isClosed_of_finiteDimensional
  apply top_unique
  intro v _
  exact hClosed.mem_of_tendsto (hLim v) (Eventually.of_forall fun j => Submodule.subset_span
    (mem_iUnion.mpr ⟨j, mem_range_self v⟩))

  
theorem cuspResolventRadial_span (N : ℕ) [NeZero N] {w : ℂ} (hw : w ≠ 0)
    (k : ℕ → ℝ → ℝ) (hk : ∀ j, ContDiff ℝ 3 (k j)) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hr₀ : ∀ j, 0 ≤ r j)
    (hCut : ∀ j t, t > Real.cosh (r j) → k j t = 0) (hPos : ∀ j t, 0 ≤ k j t)
    (hMass : ∀ j, cuspRadialSmoothing (fun t => (k j t : ℂ)) (fun _ => 1) UpperHalfPlane.I = 1) :
    Submodule.span ℂ (⋃ j : ℕ, range (cuspResolventRadial N w (k j) (hk j) (hr₀ j) (hCut j))) = ⊤ := by
  let E := cuspResolventEigenspace N w
  let A (j : ℕ) := cuspResolventRadial N w (k j) (hk j) (hr₀ j) (hCut j)
  let : FiniteDimensional ℂ E := cuspResolventEigenspace_finiteDimensional N hw
  refine span_range_eq_top_of_tendsto (E := E) (fun j v => A j v) (fun v => ?_)
  apply tendsto_subtype_rng.mpr
  exact smoothCuspidalRadialMass_tendsto N k (fun j => (hk j).of_le (by norm_num)) hr hr₀ hCut hPos hMass v.val

  
theorem exists_cuspResolventRadial_basis (N : ℕ) [NeZero N] {w : ℂ} (hw : w ≠ 0) :
    ∃ (S : Set (cuspResolventEigenspace N w)) (b : Module.Basis S ℂ (cuspResolventEigenspace N w)),
      ∀ i : S, ∃ (k : ℝ → ℝ) (hk : ContDiff ℝ 3 k) (r : ℝ) (hr : 0 ≤ r)
        (hCut : ∀ t > Real.cosh r, k t = 0) (v : cuspResolventEigenspace N w),
        b i = cuspResolventRadial N w k hk hr hCut v := by
  let r (j : ℕ) := (1 : ℝ) / ((j : ℝ) + 1)
  have hr : ∀ j, 0 < r j := fun _ => by dsimp [r]; positivity
  have hLim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose k hSmooth hPos hCut hMass using fun j => exists_normalized_cuspRadialKernel (hr j)
  have hk (j : ℕ) : ContDiff ℝ 3 (k j) := (hSmooth j).of_le (by norm_num)
  let A (j : ℕ) := cuspResolventRadial N w (k j) (hk j) (hr j).le (hCut j)
  let E := cuspResolventEigenspace N w
  let U : Set E := ⋃ j : ℕ, range (A j)
  have hSpan : Submodule.span ℂ U = ⊤ :=
    cuspResolventRadial_span N hw k hk hLim (fun j => (hr j).le) hCut hPos hMass
  obtain ⟨S, hSub, hS, hInd⟩ := exists_linearIndependent ℂ U
  have hRange : range ((↑) : S → E) = S := by
    ext x
    exact ⟨fun ⟨v, hv⟩ => hv ▸ v.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  let b : Module.Basis S ℂ E := Module.Basis.mk (v := ((↑) : S → E)) hInd (by rw [hRange, hS, hSpan])
  refine ⟨S, b, fun i => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hSub i.property)
  obtain ⟨v, hv⟩ := hj
  refine ⟨k j, hk j, r j, (hr j).le, hCut j, v, ?_⟩
  exact (Module.Basis.mk_apply _ _ i).trans hv.symm

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspLocalMass

-/
section
open Filter MeasureTheory Set
open scoped ENNReal Topology UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

theorem cuspCompact_height_bounds {K : Set ℍ} (hK : IsCompact K) :
    ∃ a b : ℝ, 0 < a ∧ ∀ z ∈ K, z.im ∈ Icc a b := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, 1, zero_lt_one, fun _ h => False.elim h⟩
  obtain ⟨u, hu, hmin⟩ := hK.exists_isMinOn hne UpperHalfPlane.continuous_im.continuousOn
  obtain ⟨v, hv, hmax⟩ := hK.exists_isMaxOn hne UpperHalfPlane.continuous_im.continuousOn
  exact ⟨u.im, v.im, u.im_pos, fun z hz => ⟨hmin hz, hmax hz⟩⟩

theorem gamma0_compact_lintegral_le (N : ℕ) [NeZero N] {K : Set ℍ} (hK : IsCompact K) :
    ∃ J : ℕ, ∀ F : ℍ → ℝ≥0∞, (∀ (g : Gamma0Perm N) (z : ℍ), F (g • z) = F z) →
      (∫⁻ z in K, F z) ≤ (J : ℝ≥0∞) * ∫⁻ z in gamma0FundamentalDomain N, F z := by
  obtain ⟨a, b, ha, hIm⟩ := cuspCompact_height_bounds hK
  exact gamma0_compact_chart_lintegral_le N hK ha hIm

theorem cuspLocal_memLp (N : ℕ) [NeZero N] {K : Set ℍ} (hK : IsCompact K) (f : smoothCuspidalSpace N) :
    MemLp f.val 2 ((volume : Measure ℍ).restrict K) := by
  have hMeas := f.property.continuous.aestronglyMeasurable (μ := (volume : Measure ℍ).restrict K)
  apply (memLp_two_iff_integrable_sq_norm hMeas).mpr
  refine ⟨hMeas.norm.pow 2, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).mpr
  obtain ⟨J, hJ⟩ := gamma0_compact_lintegral_le N hK
  apply (hJ (fun z => ENNReal.ofReal (‖f.val z‖ ^ 2)) (fun g z => by rw [f.property.invariant g z])).trans_lt
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top J) (lintegral_norm_sq_lt_top f.property.memLp)

private def smoothCuspidalLocalLp (N : ℕ) [NeZero N] {K : Set ℍ} (hK : IsCompact K) :
    smoothCuspidalSpace N →ₗ[ℂ] Lp ℂ 2 ((volume : Measure ℍ).restrict K) where
  toFun f := (cuspLocal_memLp N hK f).toLp f.val
  map_add' f g := (cuspLocal_memLp N hK f).toLp_add (cuspLocal_memLp N hK g)
  map_smul' c f := MemLp.toLp_const_smul c (cuspLocal_memLp N hK f)

private theorem cuspLocal_norm_sq {μ : Measure ℍ} {f : ℍ → ℂ} (hf : MemLp f 2 μ) :
    ENNReal.ofReal (‖hf.toLp f‖ ^ 2) = ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂μ := by
  rw [ofReal_lp_two_norm_sq_eq_lintegral]
  exact lintegral_congr_ae (hf.coeFn_toLp.mono fun z hz => congrArg (fun a : ℂ => ENNReal.ofReal (‖a‖ ^ 2)) hz)

  
theorem exists_cuspMass_localLp (N : ℕ) [NeZero N] {K : Set ℍ} (hK : IsCompact K) :
    ∃ A : cuspMassSubmodule N →L[ℂ] Lp ℂ 2 ((volume : Measure ℍ).restrict K), ∀ f : smoothCuspidalSpace N,
      A (smoothCuspidalMass N f) = (cuspLocal_memLp N hK f).toLp f.val := by
  obtain ⟨J, hJ⟩ := gamma0_compact_lintegral_le N hK
  apply exists_cuspMassCore_extension N (smoothCuspidalLocalLp N hK) (Real.sqrt J)
  intro f
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (J : ℝ)), ENNReal.ofReal_natCast]
  change ENNReal.ofReal (‖(cuspLocal_memLp N hK f).toLp f.val‖ ^ 2) ≤
    (J : ℝ≥0∞) * ENNReal.ofReal (‖f.property.memLp.toLp f.val‖ ^ 2)
  rw [cuspLocal_norm_sq, cuspLocal_norm_sq]
  exact hJ (fun z => ENNReal.ofReal (‖f.val z‖ ^ 2)) (fun g z => by rw [f.property.invariant g z])

def cuspMass_localLp (N : ℕ) [NeZero N] {K : Set ℍ} (hK : IsCompact K) :
    cuspMassSubmodule N →L[ℂ] Lp ℂ 2 ((volume : Measure ℍ).restrict K) :=
  (exists_cuspMass_localLp N hK).choose

theorem cuspMass_localLp_apply_core (N : ℕ) [NeZero N] {K : Set ℍ} (hK : IsCompact K)
    (f : smoothCuspidalSpace N) : cuspMass_localLp N hK (smoothCuspidalMass N f) = (cuspLocal_memLp N hK f).toLp f.val :=
  (exists_cuspMass_localLp N hK).choose_spec f

private theorem ae_eq_of_localLp_limits {μ ν η : Measure ℍ} (hμ : η ≤ μ) (hν : η ≤ ν)
    {f : ℕ → Lp ℂ 2 μ} {g : ℕ → Lp ℂ 2 ν} {F : Lp ℂ 2 μ} {G : Lp ℂ 2 ν}
    (hf : Tendsto f atTop (𝓝 F)) (hg : Tendsto g atTop (𝓝 G))
    (hEq : ∀ j, (fun z => f j z) =ᵐ[η] (fun z => g j z)) : (fun z => F z) =ᵐ[η] (fun z => G z) := by
  obtain ⟨a, ha, hfa⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  have hg' : Tendsto (g ∘ a) atTop (𝓝 G) := hg.comp ha.tendsto_atTop
  obtain ⟨b, hb, hgb⟩ := (tendstoInMeasure_of_tendsto_Lp hg').exists_seq_tendsto_ae
  filter_upwards [hfa.filter_mono (ae_mono hμ), hgb.filter_mono (ae_mono hν), ae_all_iff.mpr hEq] with z hfz hgz he
  have hfz' : Tendsto (fun j => f (a (b j)) z) atTop (𝓝 (F z)) := hfz.comp hb.tendsto_atTop
  have hSeq : (fun j => f (a (b j)) z) = fun j => g (a (b j)) z := funext fun j => he (a (b j))
  rw [hSeq] at hfz'
  exact tendsto_nhds_unique hfz' hgz

  
theorem cuspMass_localLp_ae_eq_ambient (N : ℕ) [NeZero N] {K : Set ℍ} (hK : IsCompact K)
    (u : cuspMassSubmodule N) : (fun z : ℍ => cuspMass_localLp N hK u z) =ᵐ[(cuspDomainMeasure N).restrict K]
      (fun z : ℍ => (u : cuspDomainLp N) z) := by
  let L := cuspMass_localLp N hK
  let T := smoothCuspidalMass N
  let μ := (volume : Measure ℍ).restrict K
  let ν := cuspDomainMeasure N
  let η := ν.restrict K
  have hν : η ≤ ν := Measure.restrict_le_self
  have hμ : η ≤ μ := Measure.restrict_mono Subset.rfl Measure.restrict_le_self
  obtain ⟨a, ha, hlim⟩ := mem_closure_iff_seq_limit.mp (smoothCuspidalMass_denseRange N u)
  choose f hf using ha
  have ha' : (fun n : ℕ => T (f n)) = a := funext hf
  have hlim' : Tendsto (fun n : ℕ => T (f n)) atTop (𝓝 u) := ha'.symm ▸ hlim
  apply ae_eq_of_localLp_limits (f := fun j => L (T (f j))) (g := fun j => (T (f j) : cuspDomainLp N)) hμ hν
    (L.continuous.continuousAt.tendsto.comp hlim') (continuous_subtype_val.continuousAt.tendsto.comp hlim')
  intro j
  change (fun z => cuspMass_localLp N hK (smoothCuspidalMass N (f j)) z) =ᵐ[η]
    (fun z => ((f j).property.memLp.toLp (f j).val) z)
  rw [cuspMass_localLp_apply_core]
  exact ((cuspLocal_memLp N hK (f j)).coeFn_toLp.filter_mono (ae_mono hμ)).trans
    (((f j).property.memLp.coeFn_toLp.filter_mono (ae_mono hν)).symm)

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspCompactDifferentiation

-/
section
open Complex Filter MeasureTheory Set
open scoped Topology UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

private theorem cuspCompact_norm_bounded {E : Type*} [NormedAddCommGroup E] {K : Set ℍ} (hK : IsCompact K)
    {F : ℍ → E} (hF : ContinuousOn F K) : ∃ C : ℝ, ∀ w ∈ K, ‖F w‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn hF.norm).bddAbove
  exact ⟨C, fun w hw => hC (mem_image_of_mem _ hw)⟩

theorem cuspCompact_integrable_smul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K : Set ℍ} (hK : IsCompact K) {f : ℍ → ℂ} (hf : IntegrableOn f K volume)
    {F : ℍ → E} (hF : ContinuousOn F K) : IntegrableOn (fun w => f w • F w) K volume := by
  obtain ⟨C, hC⟩ := cuspCompact_norm_bounded hK hF
  apply (hf.norm.const_mul C).mono' (hf.aestronglyMeasurable.smul (hF.aestronglyMeasurable hK.measurableSet))
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℍ)) hK.measurableSet] with w hw
  change ‖f w • F w‖ ≤ C * ‖f w‖
  rw [norm_smul, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC w hw) (norm_nonneg _)

theorem cuspCompact_continuousOn_integral_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] {K : Set ℍ} (hK : IsCompact K) {f : ℍ → ℂ}
    (hf : IntegrableOn f K volume) {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {s : Set X} (hs : IsCompact s) {F : X → ℍ → E}
    (hF : ContinuousOn (Function.uncurry F) (s ×ˢ K)) : ContinuousOn (fun x => ∫ w in K, f w • F x w) s := by
  obtain ⟨M, hM⟩ := ((hs.prod hK).image_of_continuousOn hF.norm).bddAbove
  have hMeas (x : X) (hx : x ∈ s) : AEStronglyMeasurable (F x) ((volume : Measure ℍ).restrict K) := by
    have hp : Continuous (fun w : ℍ => (x, w)) := continuous_const.prodMk continuous_id
    have hC : ContinuousOn (F x) K := hF.comp hp.continuousOn (fun _ hw => ⟨hx, hw⟩)
    exact hC.aestronglyMeasurable hK.measurableSet
  intro x hx
  apply tendsto_integral_filter_of_dominated_convergence (fun w => M * ‖f w‖)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact hf.aestronglyMeasurable.smul (hMeas t ht)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℍ)) hK.measurableSet] with w hw
    rw [norm_smul, mul_comm M]
    have hp : (t, w) ∈ s ×ˢ K := ⟨ht, hw⟩
    exact mul_le_mul_of_nonneg_left (hM (mem_image_of_mem _ hp)) (norm_nonneg _)
  · exact hf.norm.const_mul M
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℍ)) hK.measurableSet] with w hw
    have hp : Continuous (fun t : X => (t, w)) := continuous_id.prodMk continuous_const
    have hC : ContinuousOn (fun t => F t w) s := hF.comp hp.continuousOn (fun _ ht => ⟨ht, hw⟩)
    exact ((hC x hx).const_smul (f w)).tendsto

set_option maxHeartbeats 650000 in
  
theorem cuspCompact_hasFDerivAt_integral_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [SMulCommClass ℝ ℂ E]
    {K : Set ℍ} (hK : IsCompact K) {f : ℍ → ℂ} (hf : IntegrableOn f K volume)
    {s : Set ℂ} (hs : IsCompact s) {z : ℂ} (hz : s ∈ 𝓝 z)
    {F : ℂ → ℍ → E} {D : ℂ → ℍ → ℂ →L[ℝ] E}
    (hF : ContinuousOn (Function.uncurry F) (s ×ˢ K)) (hD : ContinuousOn (Function.uncurry D) (s ×ˢ K))
    (hDer : ∀ x ∈ s, ∀ w ∈ K, HasFDerivAt (F · w) (D x w) x) :
    HasFDerivAt (fun x => ∫ w in K, f w • F x w) (∫ w in K, f w • D z w) z := by
  have hz₀ : z ∈ s := mem_of_mem_nhds hz
  have hFC (x : ℂ) (hx : x ∈ s) : ContinuousOn (F x) K :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun w hw => ⟨hx, hw⟩)
  have hDC : ContinuousOn (D z) K :=
    hD.comp (continuous_const.prodMk continuous_id).continuousOn (fun w hw => ⟨hz₀, hw⟩)
  obtain ⟨M, hM⟩ := ((hs.prod hK).image_of_continuousOn hD.norm).bddAbove
  have hMem := ae_restrict_mem (μ := (volume : Measure ℍ)) hK.measurableSet
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun x w => f w • F x w)
    (F' := fun x w => f w • D x w) (bound := fun w => M * ‖f w‖) hz
  · filter_upwards [hz] with x hx
    exact hf.aestronglyMeasurable.smul ((hFC x hx).aestronglyMeasurable hK.measurableSet)
  · exact cuspCompact_integrable_smul_left hK hf (hFC z hz₀)
  · exact hf.aestronglyMeasurable.smul (hDC.aestronglyMeasurable hK.measurableSet)
  · filter_upwards [hMem] with w hw
    intro x hx
    rw [norm_smul, mul_comm M]
    have hp : (x, w) ∈ s ×ˢ K := ⟨hx, hw⟩
    exact mul_le_mul_of_nonneg_left (hM (mem_image_of_mem _ hp)) (norm_nonneg _)
  · exact hf.norm.const_mul M
  · filter_upwards [hMem] with w hw
    exact fun x hx => (hDer x hx w hw).const_smul (f w)

set_option maxHeartbeats 650000 in
  
theorem cuspCompact_hasFDerivAt_integral_partial_smul
    {K : Set ℍ} (hK : IsCompact K) {f : ℍ → ℂ} (hf : IntegrableOn f K volume)
    {s : Set ℂ} (hs : IsCompact s) {z : ℂ} (hz : s ∈ 𝓝 z) (v : ℂ)
    {F : ℂ → ℍ → ℂ} {D E : ℂ → ℍ → ℂ →L[ℝ] ℂ}
    (hF : ContinuousOn (Function.uncurry F) (s ×ˢ K)) (hD : ContinuousOn (Function.uncurry D) (s ×ˢ K))
    (hE : ContinuousOn (Function.uncurry E) (s ×ˢ K))
    (hDer : ∀ x ∈ s, ∀ w ∈ K, HasFDerivAt (F · w) (D x w) x)
    (hDer₂ : ∀ x ∈ s, ∀ w ∈ K, HasFDerivAt (fun t => D t w v) (E x w) x) :
    HasFDerivAt (fun x => fderiv ℝ (fun t => ∫ w in K, f w • F t w) x v)
      (∫ w in K, f w • E z w) z := by
  let H (t : ℂ) := ∫ w in K, f w • F t w
  let ev := ContinuousLinearMap.apply ℝ ℂ v
  have hV : ContinuousOn (fun p : ℂ × ℍ => D p.1 p.2 v) (s ×ˢ K) := hD.clm_apply continuousOn_const
  have hSecond := cuspCompact_hasFDerivAt_integral_smul hK hf hs hz
    (F := fun x w => D x w v) (D := E) hV hE hDer₂
  apply hSecond.congr_of_eventuallyEq
  filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hz)] with x hx
  have hxs : s ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
  have hd := cuspCompact_hasFDerivAt_integral_smul hK hf hs hxs hF hD hDer
  have hDx : ContinuousOn (D x) K := hD.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun w hw => ⟨interior_subset hx, hw⟩)
  have hI : IntegrableOn (fun w => f w • D x w) K volume := cuspCompact_integrable_smul_left hK hf hDx
  change fderiv ℝ H x v = ∫ w in K, f w • D x w v
  rw [hd.fderiv]
  change ev (∫ w in K, f w • D x w) = _
  exact (ev.integral_comp_comm hI).symm

private theorem cusp_fderiv_eq_two_coordinates (A : ℂ →L[ℝ] ℂ) :
    Complex.reCLM.smulRight (A 1) + Complex.imCLM.smulRight (A I) = A := by
  apply ContinuousLinearMap.ext
  intro v
  have hv : v = v.re • (1 : ℂ) + v.im • I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have h : A v = v.re • A 1 + v.im • A I := by simpa only [map_add, map_smul] using congrArg A hv
  exact h.symm

set_option maxHeartbeats 1200000 in
  
theorem cuspCompact_contDiffOn_two_integral_smul {K : Set ℍ} (hK : IsCompact K) {f : ℍ → ℂ}
    (hf : IntegrableOn f K volume) {s : Set ℂ} (hs : IsCompact s)
    {F : ℂ → ℍ → ℂ} {D : ℂ → ℍ → ℂ →L[ℝ] ℂ} {E : ℂ → ℂ → ℍ → ℂ →L[ℝ] ℂ}
    (hF : ContinuousOn (Function.uncurry F) (s ×ˢ K)) (hD : ContinuousOn (Function.uncurry D) (s ×ˢ K))
    (hE : ∀ v, ContinuousOn (Function.uncurry (E v)) (s ×ˢ K))
    (hDer : ∀ x ∈ s, ∀ w ∈ K, HasFDerivAt (F · w) (D x w) x)
    (hDer₂ : ∀ v x, x ∈ s → ∀ w ∈ K, HasFDerivAt (fun t => D t w v) (E v x w) x) :
    ContDiffOn ℝ 2 (fun x => ∫ w in K, f w • F x w) (interior s) := by
  let G (x : ℂ) := ∫ w in K, f w • F x w
  let P (v x : ℂ) := fderiv ℝ G x v
  have hPart (v : ℂ) : ContDiffOn ℝ 1 (P v) (interior s) := by
    have hDiff (x : ℂ) (hx : x ∈ interior s) := cuspCompact_hasFDerivAt_integral_partial_smul hK hf hs
      (mem_interior_iff_mem_nhds.mp hx) v hF hD (hE v) hDer (hDer₂ v)
    have hCont : ContinuousOn (fderiv ℝ (P v)) (interior s) := by
      have h := (cuspCompact_continuousOn_integral_smul hK hf hs (hE v)).mono interior_subset
      exact h.congr fun x hx => (hDiff x hx).fderiv
    have h := (contDiffOn_succ_iff_fderiv_of_isOpen (n := (0 : WithTop ℕ∞)) isOpen_interior).mpr
      ⟨fun x hx => (hDiff x hx).differentiableAt.differentiableWithinAt, by norm_num, contDiffOn_zero.mpr hCont⟩
    simpa only [zero_add] using h
  have h₁ : ContDiffOn ℝ 1 (fun x => Complex.reCLM.smulRight (P 1 x)) (interior s) :=
    ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ) Complex.reCLM).contDiff.comp_contDiffOn (hPart 1)
  have h₂ : ContDiffOn ℝ 1 (fun x => Complex.imCLM.smulRight (P I x)) (interior s) :=
    ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ) Complex.imCLM).contDiff.comp_contDiffOn (hPart I)
  have hC : ContDiffOn ℝ 1 (fderiv ℝ G) (interior s) :=
    (h₁.add h₂).congr fun x _ => (cusp_fderiv_eq_two_coordinates (fderiv ℝ G x)).symm
  exact (contDiffOn_succ_iff_fderiv_of_isOpen (n := (1 : WithTop ℕ∞)) isOpen_interior).mpr
    ⟨fun x hx => (cuspCompact_hasFDerivAt_integral_smul hK hf hs (mem_interior_iff_mem_nhds.mp hx) hF hD hDer).differentiableAt.differentiableWithinAt,
      by norm_num, hC⟩

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspRadialJoint

-/
section
open Complex Filter Set
open scoped Topology UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

private def radialJointArea : Set (ℂ × ℂ) := {p | 0 < p.1.im ∧ 0 < p.2.im}

private theorem radialJointArea_isOpen : IsOpen radialJointArea := by
  have h₁ : IsOpen {p : ℂ × ℂ | 0 < p.1.im} := isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)
  have h₂ : IsOpen {p : ℂ × ℂ | 0 < p.2.im} := isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd)
  exact h₁.inter h₂

private def radialJoint (k : ℝ → ℝ) (p : ℂ × ℂ) : ℂ :=
  (k (cuspRadialArgument p.1.re p.1.im p.2.re p.2.im) : ℂ)

private theorem radialJoint_contDiffOn (k : ℝ → ℝ) (hk : ContDiff ℝ 2 k) :
    ContDiffOn ℝ 2 (radialJoint k) radialJointArea := by
  have hx : ContDiff ℝ 2 (fun p : ℂ × ℂ => p.1.re) := Complex.reCLM.contDiff.comp contDiff_fst
  have hy : ContDiff ℝ 2 (fun p : ℂ × ℂ => p.1.im) := Complex.imCLM.contDiff.comp contDiff_fst
  have hu : ContDiff ℝ 2 (fun p : ℂ × ℂ => p.2.re) := Complex.reCLM.contDiff.comp contDiff_snd
  have hv : ContDiff ℝ 2 (fun p : ℂ × ℂ => p.2.im) := Complex.imCLM.contDiff.comp contDiff_snd
  have hA : ContDiffOn ℝ 2 (fun p : ℂ × ℂ => cuspRadialArgument p.1.re p.1.im p.2.re p.2.im) radialJointArea := by
    unfold cuspRadialArgument
    exact ((((hx.sub hu).pow 2).add (hy.pow 2)).add (hv.pow 2)).contDiffOn.div
      (((contDiff_const.mul hy).mul hv).contDiffOn)
      (fun p hp => mul_ne_zero (mul_ne_zero (by norm_num) hp.1.ne') hp.2.ne')
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn (hk.comp_contDiffOn hA)

private abbrev xInclusion : ℂ →L[ℝ] ℂ × ℂ := ContinuousLinearMap.inl ℝ ℂ ℂ

def cuspRadialKernelFirst (k : ℝ → ℝ) (x : ℂ) (w : ℍ) : ℂ →L[ℝ] ℂ :=
  (fderiv ℝ (radialJoint k) (x, (w : ℂ))).comp xInclusion

private def radialJointFirstSlot (k : ℝ → ℝ) (v : ℂ) (p : ℂ × ℂ) : ℂ :=
  fderiv ℝ (radialJoint k) p (v, 0)

def cuspRadialKernelSecond (k : ℝ → ℝ) (v x : ℂ) (w : ℍ) : ℂ →L[ℝ] ℂ :=
  (fderiv ℝ (radialJointFirstSlot k v) (x, (w : ℂ))).comp xInclusion

private theorem radialJointFirstSlot_contDiffOn (k : ℝ → ℝ) (hk : ContDiff ℝ 2 k) (v : ℂ) :
    ContDiffOn ℝ 1 (radialJointFirstSlot k v) radialJointArea :=
  ((radialJoint_contDiffOn k hk).fderiv_of_isOpen radialJointArea_isOpen
    (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).clm_apply contDiffOn_const

private theorem radialJoint_mapTo : MapsTo (fun p : ℂ × ℍ => (p.1, (p.2 : ℂ))) {p | 0 < p.1.im} radialJointArea :=
  fun p hp => ⟨hp, p.2.im_pos⟩

private theorem radialJoint_lift_continuous : Continuous (fun p : ℂ × ℍ => (p.1, (p.2 : ℂ))) :=
  continuous_fst.prodMk (UpperHalfPlane.continuous_coe.comp continuous_snd)

theorem cuspRadialKernelFirst_continuousOn (k : ℝ → ℝ) (hk : ContDiff ℝ 2 k) :
    ContinuousOn (Function.uncurry (cuspRadialKernelFirst k)) {p : ℂ × ℍ | 0 < p.1.im} := by
  have h := ((radialJoint_contDiffOn k hk).fderiv_of_isOpen radialJointArea_isOpen
    (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).continuousOn.comp radialJoint_lift_continuous.continuousOn radialJoint_mapTo
  have hc : Continuous (fun A : (ℂ × ℂ) →L[ℝ] ℂ => A.comp xInclusion) :=
    ((ContinuousLinearMap.compL ℝ ℂ (ℂ × ℂ) ℂ).flip xInclusion).continuous
  exact hc.comp_continuousOn h

theorem cuspRadialKernelSecond_continuousOn (k : ℝ → ℝ) (hk : ContDiff ℝ 2 k) (v : ℂ) :
    ContinuousOn (Function.uncurry (cuspRadialKernelSecond k v)) {p : ℂ × ℍ | 0 < p.1.im} := by
  have h := ((radialJointFirstSlot_contDiffOn k hk v).fderiv_of_isOpen radialJointArea_isOpen
    (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)).continuousOn.comp radialJoint_lift_continuous.continuousOn radialJoint_mapTo
  have hc : Continuous (fun A : (ℂ × ℂ) →L[ℝ] ℂ => A.comp xInclusion) :=
    ((ContinuousLinearMap.compL ℝ ℂ (ℂ × ℂ) ℂ).flip xInclusion).continuous
  exact hc.comp_continuousOn h

private theorem hasFDerivAt_pair_const (x : ℂ) (w : ℍ) :
    HasFDerivAt (fun t : ℂ => (t, (w : ℂ))) xInclusion x := by
  exact (hasFDerivAt_id x).prodMk (hasFDerivAt_const (x := x) (c := (w : ℂ)))

theorem hasFDerivAt_cuspRadialKernelFirst (k : ℝ → ℝ) (hk : ContDiff ℝ 2 k)
    (x : ℂ) (hx : 0 < x.im) (w : ℍ) :
    HasFDerivAt (fun t : ℂ => (cuspRadialChartKernel k w t : ℂ)) (cuspRadialKernelFirst k x w) x := by
  have hIn : (x, (w : ℂ)) ∈ radialJointArea := ⟨hx, w.im_pos⟩
  have h := ((radialJoint_contDiffOn k hk).differentiableOn (by norm_num) _ hIn).differentiableAt
    (radialJointArea_isOpen.mem_nhds hIn)
  apply (h.hasFDerivAt.comp x (hasFDerivAt_pair_const x w)).congr_of_eventuallyEq
  have hOpen : IsOpen {t : ℂ | 0 < t.im} := isOpen_lt continuous_const Complex.continuous_im
  filter_upwards [hOpen.mem_nhds (show x ∈ {t : ℂ | 0 < t.im} from hx)] with t ht
  simp [cuspRadialChartKernel, radialJoint, show 0 < t.im from ht]

theorem hasFDerivAt_cuspRadialKernelSecond (k : ℝ → ℝ) (hk : ContDiff ℝ 2 k)
    (v x : ℂ) (hx : 0 < x.im) (w : ℍ) :
    HasFDerivAt (fun t : ℂ => cuspRadialKernelFirst k t w v) (cuspRadialKernelSecond k v x w) x := by
  have hIn : (x, (w : ℂ)) ∈ radialJointArea := ⟨hx, w.im_pos⟩
  have h := ((radialJointFirstSlot_contDiffOn k hk v).differentiableOn one_ne_zero _ hIn).differentiableAt
    (radialJointArea_isOpen.mem_nhds hIn)
  exact h.hasFDerivAt.comp x (hasFDerivAt_pair_const x w)

theorem cuspRadialKernelSecond_trace (k : ℝ → ℝ) (hk : ContDiff ℝ 2 k) (z w : ℍ)
    {r : ℝ} (hCut : ∀ t > Real.cosh r, k t = 0) :
    -(z.im ^ 2) • (cuspRadialKernelSecond k 1 z w 1 + cuspRadialKernelSecond k I z w I) =
      (cuspRadialPositiveLaplacian k (cuspRadialArgument z.re z.im w.re w.im) : ℂ) := by
  let A := cuspRadialChartKernel k w
  have hA := cuspRadialChartKernel_contDiff k hk w hCut
  have h₁ (x : ℂ) (hx : 0 < x.im) : cuspRadialKernelFirst k x w = Complex.ofRealCLM.comp (fderiv ℝ A x) := by
    have h := (hA.differentiable (by norm_num) x).hasFDerivAt
    exact (hasFDerivAt_cuspRadialKernelFirst k hk x hx w).fderiv.symm.trans
      (Complex.ofRealCLM.hasFDerivAt.comp x h).fderiv
  have h₂ (v : ℂ) : cuspRadialKernelSecond k v z w v = (fderiv ℝ (fun x => fderiv ℝ A x v) z v : ℂ) := by
    let B (x : ℂ) := fderiv ℝ A x v
    have hB : ContDiff ℝ 1 B := (hA.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).clm_apply contDiff_const
    have hDer := Complex.ofRealCLM.hasFDerivAt.comp (z : ℂ) ((hB.differentiable one_ne_zero z).hasFDerivAt)
    have he : (fun x => cuspRadialKernelFirst k x w v) =ᶠ[𝓝 (z : ℂ)] Complex.ofRealCLM ∘ B := by
      have hOpen : IsOpen {x : ℂ | 0 < x.im} := isOpen_lt continuous_const Complex.continuous_im
      filter_upwards [hOpen.mem_nhds (show (z : ℂ) ∈ {x : ℂ | 0 < x.im} from z.im_pos)] with x hx
      rw [h₁ x hx]
      rfl
    rw [← (hasFDerivAt_cuspRadialKernelSecond k hk v z z.im_pos w).fderiv, (hDer.congr_of_eventuallyEq he).fderiv]
    rfl
  rw [h₂ 1, h₂ I]
  change -(z.im ^ 2) • ((fderiv ℝ (fun x => fderiv ℝ A x 1) z 1 : ℂ) +
    (fderiv ℝ (fun x => fderiv ℝ A x I) z I : ℂ)) = _
  rw [← Complex.ofReal_add, Complex.real_smul, ← Complex.ofReal_mul,
    cuspRadialChartKernel_laplacian k hk z w hCut]

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspRadialPointwise

-/
section
open Complex Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace Topology UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

private def cuspMassRadialAt (N : ℕ) [NeZero N] (k : ℝ → ℝ) (z : ℍ)
    {K : Set ℍ} (hK : IsCompact K) (u : cuspMassSubmodule N) : ℂ :=
  ∫ w in K, (k (cuspRadialArgument z.re z.im w.re w.im) : ℂ) * cuspMass_localLp N hK u w

set_option maxHeartbeats 800000 in
private theorem cuspMassRadialAt_continuous (N : ℕ) [NeZero N] (k : ℝ → ℝ) (hk : Continuous k) (z : ℍ)
    {K : Set ℍ} (hK : IsCompact K) : Continuous (cuspMassRadialAt N k z hK) := by
  let Q (w : ℍ) := (k (cuspRadialArgument z.re z.im w.re w.im) : ℂ)
  have hZ : Continuous (fun w : ℍ => (z, w)) := continuous_const.prodMk continuous_id
  have hArg := continuous_cuspRadialArgument_pair.comp hZ
  change Continuous (fun w : ℍ => cuspRadialArgument z.re z.im w.re w.im) at hArg
  have hQ' := Complex.continuous_ofReal.comp (hk.comp hArg)
  have hQ : Continuous Q := hQ'
  have hLp : MemLp Q 2 ((volume : Measure ℍ).restrict K) :=
    (memLp_two_iff_integrable_sq_norm hQ.aestronglyMeasurable).mpr
      (ContinuousOn.integrableOn_compact hK (hQ.norm.pow 2).continuousOn)
  have he (u : cuspMassSubmodule N) : ⟪hLp.toLp Q, cuspMass_localLp N hK u⟫_ℂ = cuspMassRadialAt N k z hK u := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hLp.coeFn_toLp] with w hw
    rw [RCLike.inner_apply]
    change cuspMass_localLp N hK u w * conj ((hLp.toLp Q) w) = Q w * cuspMass_localLp N hK u w
    rw [hw, show conj (Q w) = Q w by exact Complex.conj_ofReal _, mul_comm]
  exact ((continuous_const (y := hLp.toLp Q)).inner (𝕜 := ℂ) (cuspMass_localLp N hK).continuous).congr he

private theorem cuspMassRadialAt_apply_core (N : ℕ) [NeZero N] (k : ℝ → ℝ) (z : ℍ)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0)
    {K : Set ℍ} (hK : IsCompact K) (hBall : Metric.closedBall z r ⊆ K) (f : smoothCuspidalSpace N) :
    cuspMassRadialAt N k z hK (smoothCuspidalMass N f) = cuspRadialSmoothing (fun t => (k t : ℂ)) f.val z := by
  unfold cuspMassRadialAt
  rw [cuspMass_localLp_apply_core]
  let Q (w : ℍ) := (k (cuspRadialArgument z.re z.im w.re w.im) : ℂ)
  calc
    _ = ∫ w in K, Q w * f.val w := by
      apply integral_congr_ae
      filter_upwards [(cuspLocal_memLp N hK f).coeFn_toLp] with w hw
      exact congrArg (Q w * ·) hw
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by
      have hFar : r < dist z w := by
        rw [dist_comm]
        exact lt_of_not_ge fun h => hw (hBall h)
      have hAbove : Real.cosh r < cuspRadialArgument z.re z.im w.re w.im := by
        rw [cuspRadialArgument_eq_cosh_dist, Real.cosh_lt_cosh, abs_of_nonneg hr, abs_of_nonneg dist_nonneg]
        exact hFar
      simp [Q, hCut _ hAbove]

def cuspMassRadialFunction (N : ℕ) [NeZero N] (k : ℝ → ℝ) (r : ℝ) (u : cuspMassSubmodule N) (z : ℍ) : ℂ :=
  cuspMassRadialAt N k z (isCompact_closedBall z r) u

theorem cuspMassRadialFunction_apply_core (N : ℕ) [NeZero N] (k : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hCut : ∀ t > Real.cosh r, k t = 0) (f : smoothCuspidalSpace N) (z : ℍ) :
    cuspMassRadialFunction N k r (smoothCuspidalMass N f) z = cuspRadialSmoothing (fun t => (k t : ℂ)) f.val z :=
  cuspMassRadialAt_apply_core N k z hr hCut (isCompact_closedBall z r) Subset.rfl f

theorem cuspMassRadialFunction_local (N : ℕ) [NeZero N] (k : ℝ → ℝ) (hk : Continuous k) (z : ℍ)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0)
    {K : Set ℍ} (hK : IsCompact K) (hBall : Metric.closedBall z r ⊆ K) (u : cuspMassSubmodule N) :
    cuspMassRadialFunction N k r u z =
      ∫ w in K, (k (cuspRadialArgument z.re z.im w.re w.im) : ℂ) * cuspMass_localLp N hK u w := by
  let E₁ := cuspMassRadialAt N k z (isCompact_closedBall z r)
  let E₂ := cuspMassRadialAt N k z hK
  let S := {v : cuspMassSubmodule N | E₁ v = E₂ v}
  have hS : IsClosed S := isClosed_eq (cuspMassRadialAt_continuous N k hk z _) (cuspMassRadialAt_continuous N k hk z _)
  have hCore (f : smoothCuspidalSpace N) : smoothCuspidalMass N f ∈ S := by
    change E₁ (smoothCuspidalMass N f) = E₂ (smoothCuspidalMass N f)
    exact (cuspMassRadialAt_apply_core N k z hr hCut _ Subset.rfl f).trans
      (cuspMassRadialAt_apply_core N k z hr hCut hK hBall f).symm
  exact hS.closure_subset (closure_mono (range_subset_iff.mpr hCore) (smoothCuspidalMass_denseRange N u))

theorem cuspMassRadialFunction_invariant (N : ℕ) [NeZero N] (k : ℝ → ℝ) (hk : Continuous k)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) (u : cuspMassSubmodule N)
    (γ : Gamma0Perm N) (z : ℍ) : cuspMassRadialFunction N k r u (γ • z) = cuspMassRadialFunction N k r u z := by
  let A (x : ℍ) := cuspMassRadialAt N k x (isCompact_closedBall x r)
  let S := {v : cuspMassSubmodule N | A (γ • z) v = A z v}
  have hS : IsClosed S := isClosed_eq (cuspMassRadialAt_continuous N k hk _ _) (cuspMassRadialAt_continuous N k hk _ _)
  have hCore (f : smoothCuspidalSpace N) : smoothCuspidalMass N f ∈ S := by
    change A (γ • z) (smoothCuspidalMass N f) = A z (smoothCuspidalMass N f)
    have h (x : ℍ) : A x (smoothCuspidalMass N f) = cuspRadialSmoothing (fun t => (k t : ℂ)) f.val x :=
      cuspMassRadialAt_apply_core N k x hr hCut (isCompact_closedBall x r) Subset.rfl f
    rw [h (γ • z), h z]
    exact cuspRadialSmoothing_invariant N _ f.val f.property.invariant γ z
  exact hS.closure_subset (closure_mono (range_subset_iff.mpr hCore) (smoothCuspidalMass_denseRange N u))

private theorem cuspPositiveChart_pair_continuous :
    ContinuousOn (fun p : ℂ × ℍ => (UpperHalfPlane.ofComplex p.1, p.2)) {p | 0 < p.1.im} := by
  have hMap : MapsTo (fun p : ℂ × ℍ => p.1) {p | 0 < p.1.im} UpperHalfPlane.ofComplex.source := by
    intro p hp
    exact ⟨⟨p.1, hp⟩, mem_univ _, rfl⟩
  exact (UpperHalfPlane.ofComplex.continuousOn.comp continuous_fst.continuousOn hMap).prodMk continuous_snd.continuousOn

private theorem cuspRadialChartKernel_continuous_pair (k : ℝ → ℝ) (hk : Continuous k) :
    ContinuousOn (fun p : ℂ × ℍ => (cuspRadialChartKernel k p.2 p.1 : ℂ)) {p | 0 < p.1.im} := by
  apply ((Complex.continuous_ofReal.comp (hk.comp continuous_cuspRadialArgument_pair)).comp_continuousOn
    cuspPositiveChart_pair_continuous).congr
  intro p hp
  have hPos : 0 < p.1.im := hp
  simp only [Function.comp_apply, cuspRadialChartKernel, ite_eq_left hPos, UpperHalfPlane.ofComplex_apply_of_im_pos hPos]
  rfl

private theorem cuspMassRadialFunction_local_eventually (N : ℕ) [NeZero N] (k : ℝ → ℝ) (hk : Continuous k) (z : ℍ)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) (u : cuspMassSubmodule N) :
    let K := Metric.closedBall z (r + 1)
    let f := cuspMass_localLp N (isCompact_closedBall z (r + 1)) u
    (fun x : ℂ => cuspMassRadialFunction N k r u (UpperHalfPlane.ofComplex x)) =ᶠ[𝓝 (z : ℂ)]
      (fun x : ℂ => ∫ w in K, f w • (cuspRadialChartKernel k w x : ℂ)) := by
  have hSource : UpperHalfPlane.ofComplex.source ∈ 𝓝 (z : ℂ) :=
    UpperHalfPlane.ofComplex.open_source.mem_nhds ⟨z, mem_univ _, rfl⟩
  have hAt : ContinuousAt UpperHalfPlane.ofComplex (z : ℂ) := UpperHalfPlane.ofComplex.continuousOn.continuousAt hSource
  have hNear : UpperHalfPlane.ofComplex ⁻¹' Metric.ball z 1 ∈ 𝓝 (z : ℂ) :=
    hAt (by simpa only [UpperHalfPlane.ofComplex_apply] using Metric.ball_mem_nhds z zero_lt_one)
  have hPos : {x : ℂ | 0 < x.im} ∈ 𝓝 (z : ℂ) := (isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos
  filter_upwards [hNear, hPos] with x hx hx₀
  let K := Metric.closedBall z (r + 1)
  let f := cuspMass_localLp N (isCompact_closedBall z (r + 1)) u
  have hBall : Metric.closedBall (UpperHalfPlane.ofComplex x) r ⊆ K := by
    intro w hw
    have hx' : dist (UpperHalfPlane.ofComplex x) z < 1 := hx
    exact (dist_triangle w (UpperHalfPlane.ofComplex x) z).trans (add_le_add hw hx'.le)
  change cuspMassRadialFunction N k r u (UpperHalfPlane.ofComplex x) = ∫ w in K, f w • (cuspRadialChartKernel k w x : ℂ)
  rw [cuspMassRadialFunction_local N k hk _ hr hCut (isCompact_closedBall z (r + 1)) hBall u]
  apply integral_congr_ae (Eventually.of_forall fun w => ?_)
  rw [cuspRadialChartKernel, ite_eq_left (show 0 < x.im from hx₀), smul_eq_mul, mul_comm]
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hx₀]
  rfl

private theorem cuspRadialChartKernel_deriv_pair (dk : ℝ → ℝ) (hdk : Continuous dk) :
    ContinuousOn (fun p : ℂ × ℍ => Complex.ofRealCLM.comp
      (dk (cuspRadialArgument p.1.re p.1.im p.2.re p.2.im) • cuspRadialGradient p.1 p.2)) {p | 0 < p.1.im} := by
  let G (p : ℂ × ℍ) := (UpperHalfPlane.ofComplex p.1, p.2)
  have hG : ContinuousOn G {p | 0 < p.1.im} := cuspPositiveChart_pair_continuous
  have hComp : Continuous (fun A : ℂ →L[ℝ] ℝ => Complex.ofRealCLM.comp A) :=
    (ContinuousLinearMap.compL ℝ ℂ ℝ ℂ Complex.ofRealCLM).continuous
  have hc : ContinuousOn (fun p : ℂ × ℍ => Complex.ofRealCLM.comp
      (dk (cuspRadialArgument (G p).1.re (G p).1.im (G p).2.re (G p).2.im) •
        cuspRadialGradient (G p).1 (G p).2)) {p | 0 < p.1.im} :=
    hComp.comp_continuousOn (((hdk.comp continuous_cuspRadialArgument_pair).comp_continuousOn hG).smul
      (continuous_cuspRadialGradient.comp_continuousOn hG))
  apply hc.congr
  intro p hp
  simp only [G, UpperHalfPlane.ofComplex_apply_of_im_pos (show 0 < p.1.im from hp)]
  rfl

private theorem cuspRadialChart_local_hasFDerivAt (k dk : ℝ → ℝ)
    (hk : ∀ t, HasDerivAt k (dk t) t) (hdk : Continuous dk) (z : ℍ) {K : Set ℍ} (hK : IsCompact K)
    {f : ℍ → ℂ} (hInt : IntegrableOn f K volume) :
    HasFDerivAt (fun x : ℂ => ∫ w in K, f w • (cuspRadialChartKernel k w x : ℂ))
      (∫ w in K, f w • Complex.ofRealCLM.comp
        (dk (cuspRadialArgument z.re z.im w.re w.im) • cuspRadialGradient z w)) (z : ℂ) := by
  have hCont : Continuous k := continuous_iff_continuousAt.mpr fun t => (hk t).continuousAt
  have hOf : IsOpen {x : ℂ | 0 < x.im} := isOpen_lt continuous_const Complex.continuous_im
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp (hOf.mem_nhds (show (z : ℂ) ∈ {x : ℂ | 0 < x.im} from z.im_pos))
  let s := Metric.closedBall (z : ℂ) (ε / 2)
  have hS : IsCompact s := isCompact_closedBall _ _
  have hs : s ∈ 𝓝 (z : ℂ) := Metric.closedBall_mem_nhds _ (by positivity)
  have hPos (x : ℂ) (hx : x ∈ s) : 0 < x.im := by
    have hd : dist x (z : ℂ) ≤ ε / 2 := hx
    exact he (hd.trans_lt (by linarith))
  have hSub : s ×ˢ K ⊆ {p : ℂ × ℍ | 0 < p.1.im} := fun p hp => hPos p.1 hp.1
  let D (x : ℂ) (w : ℍ) := Complex.ofRealCLM.comp
    (dk (cuspRadialArgument x.re x.im w.re w.im) • cuspRadialGradient x w)
  have hDer (x : ℂ) (hx : x ∈ s) (w : ℍ) (_ : w ∈ K) :
      HasFDerivAt (fun t : ℂ => (cuspRadialChartKernel k w t : ℂ)) (D x w) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_cuspRadialChartKernel k dk hk ⟨x, hPos x hx⟩ w)
  exact cuspCompact_hasFDerivAt_integral_smul hK hInt hS hs
    (F := fun x w => (cuspRadialChartKernel k w x : ℂ)) (D := D)
    ((cuspRadialChartKernel_continuous_pair k hCont).mono hSub)
    ((cuspRadialChartKernel_deriv_pair dk hdk).mono hSub) hDer

  
theorem cuspMassRadialFunction_hasFDerivAt (N : ℕ) [NeZero N] (k dk : ℝ → ℝ)
    (hk : ∀ t, HasDerivAt k (dk t) t) (hdk : Continuous dk) (z : ℍ)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) (u : cuspMassSubmodule N) :
    let K := Metric.closedBall z (r + 1)
    let f := cuspMass_localLp N (isCompact_closedBall z (r + 1)) u
    HasFDerivAt (fun x : ℂ => cuspMassRadialFunction N k r u (UpperHalfPlane.ofComplex x))
      (∫ w in K, f w • Complex.ofRealCLM.comp
        (dk (cuspRadialArgument z.re z.im w.re w.im) • cuspRadialGradient z w)) (z : ℂ) := by
  let K := Metric.closedBall z (r + 1)
  let hK : IsCompact K := isCompact_closedBall z (r + 1)
  let f := cuspMass_localLp N hK u
  let _ : IsFiniteMeasure ((volume : Measure ℍ).restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have hInt : IntegrableOn f K volume := (Lp.memLp f).integrable (by norm_num)
  have hCont : Continuous k := continuous_iff_continuousAt.mpr fun t => (hk t).continuousAt
  exact (cuspRadialChart_local_hasFDerivAt k dk hk hdk z hK hInt).congr_of_eventuallyEq
    (cuspMassRadialFunction_local_eventually N k hCont z hr hCut u)

theorem cuspRadialSmoothing_hasFDerivAt_of_local (k dk : ℝ → ℝ)
    (hk : ∀ t, HasDerivAt k (dk t) t) (hdk : Continuous dk) (z : ℍ)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) {f : ℍ → ℂ}
    (hInt : IntegrableOn f (Metric.closedBall z (r + 1)) volume) :
    HasFDerivAt (fun x : ℂ => cuspRadialSmoothing (fun t => (k t : ℂ)) f (UpperHalfPlane.ofComplex x))
      (∫ w in Metric.closedBall z (r + 1), f w • Complex.ofRealCLM.comp
        (dk (cuspRadialArgument z.re z.im w.re w.im) • cuspRadialGradient z w)) (z : ℂ) := by
  let K := Metric.closedBall z (r + 1)
  apply (cuspRadialChart_local_hasFDerivAt k dk hk hdk z (isCompact_closedBall z (r + 1)) hInt).congr_of_eventuallyEq
  have hSource : UpperHalfPlane.ofComplex.source ∈ 𝓝 (z : ℂ) :=
    UpperHalfPlane.ofComplex.open_source.mem_nhds ⟨z, mem_univ _, rfl⟩
  have hAt : ContinuousAt UpperHalfPlane.ofComplex (z : ℂ) :=
    UpperHalfPlane.ofComplex.continuousOn.continuousAt hSource
  have hNear : UpperHalfPlane.ofComplex ⁻¹' Metric.ball z 1 ∈ 𝓝 (z : ℂ) :=
    hAt (by simpa only [UpperHalfPlane.ofComplex_apply] using Metric.ball_mem_nhds z zero_lt_one)
  have hPos : {x : ℂ | 0 < x.im} ∈ 𝓝 (z : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos
  filter_upwards [hNear, hPos] with x hx hx₀
  have hBall : Metric.closedBall (UpperHalfPlane.ofComplex x) r ⊆ K := by
    intro w hw
    have hx' : dist (UpperHalfPlane.ofComplex x) z < 1 := hx
    exact (dist_triangle w (UpperHalfPlane.ofComplex x) z).trans (add_le_add hw hx'.le)
  unfold cuspRadialSmoothing
  have hz (w : ℍ) (hw : w ∉ K) :
      (k (cuspRadialArgument (UpperHalfPlane.ofComplex x).re (UpperHalfPlane.ofComplex x).im w.re w.im) : ℂ) * f w = 0 := by
    have hd : r < dist w (UpperHalfPlane.ofComplex x) := lt_of_not_ge (fun hl => hw (hBall hl))
    rw [cuspRadialArgument_eq_cosh_dist, dist_comm]
    have hD : Real.cosh r < Real.cosh (dist w (UpperHalfPlane.ofComplex x)) := by
      rw [Real.cosh_lt_cosh, abs_of_nonneg hr, abs_of_nonneg dist_nonneg]
      exact hd
    rw [hCut _ hD, Complex.ofReal_zero, zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  apply integral_congr_ae (Eventually.of_forall fun w => ?_)
  rw [cuspRadialChartKernel, ite_eq_left (show 0 < x.im from hx₀), smul_eq_mul, mul_comm]
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hx₀]
  rfl

theorem cuspMassRadialFunction_continuous (N : ℕ) [NeZero N] (k : ℝ → ℝ) (hk : ContDiff ℝ 1 k)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) (u : cuspMassSubmodule N) :
    Continuous (cuspMassRadialFunction N k r u) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have h := cuspMassRadialFunction_hasFDerivAt N k (deriv k) (fun t => (hk.differentiable one_ne_zero t).hasDerivAt)
    (hk.continuous_deriv le_rfl) z hr hCut u
  simpa only [Function.comp_def, UpperHalfPlane.ofComplex_apply] using
    h.continuousAt.comp_of_eq UpperHalfPlane.continuous_coe.continuousAt rfl

set_option maxHeartbeats 900000 in
  
theorem cuspMassRadialFunction_ae_eq (N : ℕ) [NeZero N] (k : ℝ → ℝ) (hk : ContDiff ℝ 1 k)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0)
    (u : cuspMassSubmodule N) {K : Set ℍ} (hK : IsCompact K) :
    (fun w : ℍ => cuspMass_localLp N hK (smoothCuspidalRadialMass N k hk hr hCut u) w) =ᵐ[volume.restrict K]
      cuspMassRadialFunction N k r u := by
  let T := smoothCuspidalMass N
  let R := smoothCuspidalRadialMass N k hk hr hCut
  let L := cuspMass_localLp N hK
  obtain ⟨a, ha, hlim⟩ := mem_closure_iff_seq_limit.mp (smoothCuspidalMass_denseRange N u)
  choose f hf using ha
  have ha' : (fun n : ℕ => T (f n)) = a := funext hf
  have hlim' : Tendsto (fun n : ℕ => T (f n)) atTop (𝓝 u) := ha'.symm ▸ hlim
  have hLp : Tendsto (fun n : ℕ => L (R (T (f n)))) atTop (𝓝 (L (R u))) :=
    (L.continuous.continuousAt.tendsto.comp (R.continuous.continuousAt.tendsto.comp hlim'))
  have hMeas := tendstoInMeasure_of_tendsto_Lp hLp
  obtain ⟨idx, hidx, hAe⟩ := hMeas.exists_seq_tendsto_ae
  have he (n : ℕ) : (fun w : ℍ => L (R (T (f n))) w) =ᵐ[volume.restrict K]
      cuspMassRadialFunction N k r (T (f n)) := by
    change (fun w : ℍ => cuspMass_localLp N hK (smoothCuspidalRadialMass N k hk hr hCut (smoothCuspidalMass N (f n))) w) =ᵐ[volume.restrict K] _
    rw [smoothCuspidalRadialMass_apply_core, cuspMass_localLp_apply_core]
    refine (cuspLocal_memLp N hK _).coeFn_toLp.mono fun w hw => hw.trans ?_
    exact (cuspMassRadialAt_apply_core N k w hr hCut (isCompact_closedBall w r) Subset.rfl (f n)).symm
  filter_upwards [hAe, ae_all_iff.mpr he] with w hAeW hEq
  have hPt : Tendsto (fun n : ℕ => cuspMassRadialFunction N k r (T (f (idx n))) w) atTop
      (𝓝 (cuspMassRadialFunction N k r u w)) :=
    (cuspMassRadialAt_continuous N k hk.continuous w (isCompact_closedBall w r)).continuousAt.tendsto.comp
      (hlim'.comp hidx.tendsto_atTop)
  have hSeq : (fun n : ℕ => L (R (T (f (idx n)))) w) =
    fun n : ℕ => cuspMassRadialFunction N k r (T (f (idx n))) w := funext fun n => hEq (idx n)
  rw [← hSeq] at hPt
  exact tendsto_nhds_unique hAeW hPt

theorem cuspMassRadialFunction_ae_eq_domain (N : ℕ) [NeZero N] (k : ℝ → ℝ) (hk : ContDiff ℝ 1 k)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) (u : cuspMassSubmodule N) :
    (fun z : ℍ => (smoothCuspidalRadialMass N k hk hr hCut u : cuspDomainLp N) z) =ᵐ[cuspDomainMeasure N]
      cuspMassRadialFunction N k r u := by
  let R := smoothCuspidalRadialMass N k hk hr hCut
  have hLoc (n : ℕ) : ∀ᵐ z ∂cuspDomainMeasure N, z ∈ Metric.closedBall UpperHalfPlane.I (n : ℝ) →
      (R u : cuspDomainLp N) z = cuspMassRadialFunction N k r u z := by
    let K := Metric.closedBall UpperHalfPlane.I (n : ℝ)
    let hK : IsCompact K := isCompact_closedBall _ _
    have hμ : (cuspDomainMeasure N).restrict K ≤ (volume : Measure ℍ).restrict K :=
      Measure.restrict_mono Subset.rfl Measure.restrict_le_self
    apply (ae_restrict_iff' hK.measurableSet).mp
    exact (cuspMass_localLp_ae_eq_ambient N hK (R u)).symm.trans
      ((cuspMassRadialFunction_ae_eq N k hk hr hCut u hK).filter_mono (ae_mono hμ))
  filter_upwards [ae_all_iff.mpr hLoc] with z hz
  obtain ⟨n, hn⟩ := exists_nat_gt (dist z UpperHalfPlane.I)
  exact hz n hn.le

def cuspPositiveLaplacianAt (F : ℍ → ℂ) (z : ℍ) : ℂ :=
  let G := F ∘ UpperHalfPlane.ofComplex
  (-(z.im ^ 2) : ℝ) • (fderiv ℝ (fun x => fderiv ℝ G x 1) z 1 + fderiv ℝ (fun x => fderiv ℝ G x I) z I)

private theorem cuspRadialKernelSecond_integrable (k : ℝ → ℝ) (hk : ContDiff ℝ 2 k) (v : ℂ) (z : ℍ)
    {K : Set ℍ} (hK : IsCompact K) {f : ℍ → ℂ} (hf : IntegrableOn f K volume) :
    IntegrableOn (fun w => f w • cuspRadialKernelSecond k v z w) K volume := by
  let P (w : ℍ) := ((z : ℂ), w)
  have hP : Continuous P := continuous_const.prodMk continuous_id
  have hMap : MapsTo P K {p : ℂ × ℍ | 0 < p.1.im} := fun _ _ => z.im_pos
  have hC := (cuspRadialKernelSecond_continuousOn k hk v).comp hP.continuousOn hMap
  change ContinuousOn (cuspRadialKernelSecond k v z) K at hC
  exact cuspCompact_integrable_smul_left hK hf hC

set_option maxHeartbeats 1050000 in
  
theorem cuspMassRadialFunction_hasFDerivAt_partial (N : ℕ) [NeZero N] (k : ℝ → ℝ) (hk : ContDiff ℝ 2 k)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) (u : cuspMassSubmodule N) (z : ℍ) (v : ℂ) :
    let K := Metric.closedBall z (r + 1)
    let f := cuspMass_localLp N (isCompact_closedBall z (r + 1)) u
    let G := cuspMassRadialFunction N k r u ∘ UpperHalfPlane.ofComplex
    HasFDerivAt (fun x => fderiv ℝ G x v) (∫ w in K, f w • cuspRadialKernelSecond k v z w) (z : ℂ) := by
  let K := Metric.closedBall z (r + 1)
  let hK : IsCompact K := isCompact_closedBall z (r + 1)
  let f := cuspMass_localLp N hK u
  let G := cuspMassRadialFunction N k r u ∘ UpperHalfPlane.ofComplex
  let F (x : ℂ) (w : ℍ) := (cuspRadialChartKernel k w x : ℂ)
  let H (x : ℂ) := ∫ w in K, f w • F x w
  let D := cuspRadialKernelFirst k
  let E (v : ℂ) := cuspRadialKernelSecond k v
  have hLoc : G =ᶠ[𝓝 (z : ℂ)] H := cuspMassRadialFunction_local_eventually N k hk.continuous z hr hCut u
  have hOf : IsOpen {x : ℂ | 0 < x.im} := isOpen_lt continuous_const Complex.continuous_im
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp (hOf.mem_nhds (show (z : ℂ) ∈ {x : ℂ | 0 < x.im} from z.im_pos))
  let s := Metric.closedBall (z : ℂ) (ε / 2)
  have hs : s ∈ 𝓝 (z : ℂ) := Metric.closedBall_mem_nhds _ (by positivity)
  have hPos (x : ℂ) (hx : x ∈ s) : 0 < x.im := by
    have hd : dist x (z : ℂ) ≤ ε / 2 := hx
    exact he (hd.trans_lt (by linarith))
  have hInt : IntegrableOn f K volume := by
    let : IsFiniteMeasure ((volume : Measure ℍ).restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    exact (Lp.memLp f).integrable (by norm_num)
  have hSub : s ×ˢ K ⊆ {p : ℂ × ℍ | 0 < p.1.im} := fun p hp => hPos p.1 hp.1
  have h := cuspCompact_hasFDerivAt_integral_partial_smul hK hInt (isCompact_closedBall _ _) hs v
    (F := F) (D := D) (E := E v)
    ((cuspRadialChartKernel_continuous_pair k hk.continuous).mono hSub)
    ((cuspRadialKernelFirst_continuousOn k hk).mono hSub)
    ((cuspRadialKernelSecond_continuousOn k hk v).mono hSub)
    (fun x hx w _ => hasFDerivAt_cuspRadialKernelFirst k hk x (hPos x hx) w)
    (fun x hx w _ => hasFDerivAt_cuspRadialKernelSecond k hk v x (hPos x hx) w)
  have hLoc' : (fun x => fderiv ℝ G x v) =ᶠ[𝓝 (z : ℂ)] (fun x => fderiv ℝ H x v) := by
    filter_upwards [hLoc.eventually_nhds] with x hx
    exact congrArg (fun A : ℂ →L[ℝ] ℂ => A v) (show G =ᶠ[𝓝 x] H from hx).fderiv_eq
  exact h.congr_of_eventuallyEq hLoc'

set_option maxHeartbeats 1000000 in
theorem cuspMassRadialFunction_contDiffOn_two (N : ℕ) [NeZero N] (k : ℝ → ℝ) (hk : ContDiff ℝ 2 k)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) (u : cuspMassSubmodule N) :
    ContDiffOn ℝ 2 (cuspMassRadialFunction N k r u ∘ UpperHalfPlane.ofComplex) {x : ℂ | 0 < x.im} := by
  intro x hx
  let z : ℍ := ⟨x, hx⟩
  let K := Metric.closedBall z (r + 1)
  let hK : IsCompact K := isCompact_closedBall z (r + 1)
  let f := cuspMass_localLp N hK u
  let F (t : ℂ) (w : ℍ) := (cuspRadialChartKernel k w t : ℂ)
  let D := cuspRadialKernelFirst k
  let E := cuspRadialKernelSecond k
  have hOf : IsOpen {t : ℂ | 0 < t.im} := isOpen_lt continuous_const Complex.continuous_im
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp (hOf.mem_nhds hx)
  let s := Metric.closedBall x (ε / 2)
  have hs : s ∈ 𝓝 x := Metric.closedBall_mem_nhds _ (by positivity)
  have hPos (t : ℂ) (ht : t ∈ s) : 0 < t.im := by
    have hd : dist t x ≤ ε / 2 := ht
    exact he (hd.trans_lt (by linarith))
  have hInt : IntegrableOn f K volume := by
    let : IsFiniteMeasure ((volume : Measure ℍ).restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    exact (Lp.memLp f).integrable (by norm_num)
  have hSub : s ×ˢ K ⊆ {p : ℂ × ℍ | 0 < p.1.im} := fun p hp => hPos p.1 hp.1
  have hCD := cuspCompact_contDiffOn_two_integral_smul hK hInt (isCompact_closedBall _ _)
    (F := F) (D := D) (E := E)
    ((cuspRadialChartKernel_continuous_pair k hk.continuous).mono hSub)
    ((cuspRadialKernelFirst_continuousOn k hk).mono hSub)
    (fun v => (cuspRadialKernelSecond_continuousOn k hk v).mono hSub)
    (fun t ht w _ => hasFDerivAt_cuspRadialKernelFirst k hk t (hPos t ht) w)
    (fun v t ht w _ => hasFDerivAt_cuspRadialKernelSecond k hk v t (hPos t ht) w)
  have hInterior : interior s ∈ 𝓝 x := isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hs)
  have hLoc := cuspMassRadialFunction_local_eventually N k hk.continuous z hr hCut u
  exact ((hCD.contDiffAt hInterior).congr_of_eventuallyEq hLoc).contDiffWithinAt

set_option maxHeartbeats 750000 in
  
theorem cuspMassRadialFunction_laplacian (N : ℕ) [NeZero N] (k : ℝ → ℝ) (hk : ContDiff ℝ 2 k)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) (u : cuspMassSubmodule N) (z : ℍ) :
    cuspPositiveLaplacianAt (cuspMassRadialFunction N k r u) z =
      cuspMassRadialFunction N (cuspRadialPositiveLaplacian k) r u z := by
  let K := Metric.closedBall z (r + 1)
  let hK : IsCompact K := isCompact_closedBall z (r + 1)
  let f := cuspMass_localLp N hK u
  let G := cuspMassRadialFunction N k r u ∘ UpperHalfPlane.ofComplex
  let E (v : ℂ) := cuspRadialKernelSecond k v
  let B := cuspRadialPositiveLaplacian k
  have hInt : IntegrableOn f K volume := by
    let : IsFiniteMeasure ((volume : Measure ℍ).restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    exact (Lp.memLp f).integrable (by norm_num)
  have hEInt (v : ℂ) : IntegrableOn (fun w => f w • E v z w) K volume :=
    cuspRadialKernelSecond_integrable k hk v z hK hInt
  have h₂ (v : ℂ) : fderiv ℝ (fun x => fderiv ℝ G x v) z v = ∫ w in K, f w • E v z w v := by
    rw [(cuspMassRadialFunction_hasFDerivAt_partial N k hk hr hCut u z v).fderiv]
    exact ((ContinuousLinearMap.apply ℝ ℂ v).integral_comp_comm (hEInt v)).symm
  have hBE (v : ℂ) : IntegrableOn (fun w => f w • E v z w v) K volume :=
    (ContinuousLinearMap.apply ℝ ℂ v).integrable_comp (hEInt v)
  have hBall : Metric.closedBall z r ⊆ K := Metric.closedBall_subset_closedBall (by linarith)
  change -(z.im ^ 2) • (fderiv ℝ (fun x => fderiv ℝ G x 1) z 1 + fderiv ℝ (fun x => fderiv ℝ G x I) z I) = _
  rw [h₂ 1, h₂ I, ← integral_add (hBE 1) (hBE I), ← integral_smul,
    cuspMassRadialFunction_local N B (cuspRadialPositiveLaplacian_continuous k hk) z hr
      (cuspRadialPositiveLaplacian_zero k hCut) hK hBall u]
  apply integral_congr_ae (Eventually.of_forall fun w => ?_)
  change -(z.im ^ 2) • (f w • E 1 z w 1 + f w • E I z w I) = (B (cuspRadialArgument z.re z.im w.re w.im) : ℂ) * f w
  rw [← smul_add, smul_comm, cuspRadialKernelSecond_trace k hk z w hCut, smul_eq_mul, mul_comm]

theorem hyperbolic_volume_isOpenPosMeasure : (volume : Measure ℍ).IsOpenPosMeasure := by
  refine ⟨fun U hU hne hZero => ?_⟩
  obtain ⟨z, hz⟩ := hne
  obtain ⟨ρ, hρ, hSub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz)
  obtain ⟨b, _, _, hCut, hMass⟩ := exists_normalized_cuspRadialKernel (show 0 < ρ / 2 by positivity)
  let A (w : ℍ) := b (cuspRadialArgument z.re z.im w.re w.im)
  have hSupp (w : ℍ) (hw : w ∉ U) : A w = 0 := by
    have hFar : ρ / 2 < dist z w := by
      rw [dist_comm]
      exact (show ρ / 2 < ρ by linarith).trans_le (not_lt.mp fun h => hw (hSub h))
    have hFar' : Real.cosh (ρ / 2) < cuspRadialArgument z.re z.im w.re w.im := by
      rw [cuspRadialArgument_eq_cosh_dist, Real.cosh_lt_cosh, abs_of_pos (by positivity : 0 < ρ / 2), abs_of_nonneg dist_nonneg]
      exact hFar
    exact hCut _ hFar'
  have h := (setIntegral_eq_integral_of_forall_compl_eq_zero hSupp).trans (cuspRadialSmoothing_realMass b hMass z)
  rw [Measure.restrict_eq_zero.mpr hZero, integral_zero_measure] at h
  exact zero_ne_one h

set_option maxHeartbeats 950000 in
  
theorem cuspMassRadialFunction_eigenLaplacian (N : ℕ) [NeZero N] (k : ℝ → ℝ) (hk : ContDiff ℝ 3 k)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0)
    {w : ℂ} (hw : w ≠ 0) {u : cuspMassSubmodule N}
    (hu : cuspEnergyResolvent (cuspEnergyEmbedding N) u = w • u) (z : ℍ) :
    cuspPositiveLaplacianAt (cuspMassRadialFunction N k r u) z = (w⁻¹ - 1) • cuspMassRadialFunction N k r u z := by
  let B := cuspRadialPositiveLaplacian k
  let lam := w⁻¹ - 1
  have h₁ : ContDiff ℝ 1 k := hk.of_le (by norm_num)
  have h₂ : ContDiff ℝ 1 B := cuspRadialPositiveLaplacian_contDiff_one k hk
  have hCut₂ := cuspRadialPositiveLaplacian_zero k hCut
  let R := smoothCuspidalRadialMass N k h₁ hr hCut
  let Q := smoothCuspidalRadialMass N B h₂ hr hCut₂
  have hOp : Q u = lam • R u := smoothCuspidalRadialMass_eigenrelation N k hk hr hCut hw hu
  have hLoc (n : ℕ) : ∀ᵐ x : ℍ, x ∈ Metric.closedBall UpperHalfPlane.I (n : ℝ) →
      cuspMassRadialFunction N B r u x = lam • cuspMassRadialFunction N k r u x := by
    let K := Metric.closedBall UpperHalfPlane.I (n : ℝ)
    let hK : IsCompact K := isCompact_closedBall _ _
    let L := cuspMass_localLp N hK
    apply (ae_restrict_iff' hK.measurableSet).mp
    have hA : (fun x : ℍ => L (Q u) x) =ᵐ[volume.restrict K] cuspMassRadialFunction N B r u :=
      cuspMassRadialFunction_ae_eq N B h₂ hr hCut₂ u hK
    have hB : (fun x : ℍ => L (R u) x) =ᵐ[volume.restrict K] cuspMassRadialFunction N k r u :=
      cuspMassRadialFunction_ae_eq N k h₁ hr hCut u hK
    have hProd : (fun x : ℍ => L (Q u) x) =ᵐ[volume.restrict K] (fun x : ℍ => lam • L (R u) x) := by
      rw [hOp, L.map_smul]
      exact Lp.coeFn_smul lam (L (R u))
    exact hA.symm.trans (hProd.trans (hB.mono fun x hx => congrArg (lam • ·) hx))
  have hAll : cuspMassRadialFunction N B r u =ᵐ[volume] (fun x => lam • cuspMassRadialFunction N k r u x) := by
    filter_upwards [ae_all_iff.mpr hLoc] with x hx
    obtain ⟨n, hn⟩ := exists_nat_gt (dist x UpperHalfPlane.I)
    exact hx n hn.le
  let : (volume : Measure ℍ).IsOpenPosMeasure := hyperbolic_volume_isOpenPosMeasure
  have hEq := (cuspMassRadialFunction_continuous N B h₂ hr hCut₂ u).ae_eq_iff_eq (volume : Measure ℍ)
    ((cuspMassRadialFunction_continuous N k h₁ hr hCut u).const_smul lam)
  exact (cuspMassRadialFunction_laplacian N k (hk.of_le (by norm_num)) hr hCut u z).trans (congrFun (hEq.mp hAll) z)

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspRadialMean

-/
section
open Complex Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace Interval Topology UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

private theorem cuspRadialKernel_uniform_bound (k : ℝ → ℝ) (hk : Continuous k) {r : ℝ}
    (hCut : ∀ t > Real.cosh r, k t = 0) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z w : ℍ,
    ‖(k (cuspRadialArgument z.re z.im w.re w.im) : ℂ)‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image hk.norm : IsCompact ((fun t => ‖k t‖) '' Icc 1 (Real.cosh r))).bddAbove
  refine ⟨max M 0, le_max_right _ _, fun z w => ?_⟩
  let t := cuspRadialArgument z.re z.im w.re w.im
  by_cases ht : t ≤ Real.cosh r
  · have h₁ : 1 ≤ t := by rw [show t = Real.cosh (dist z w) from cuspRadialArgument_eq_cosh_dist z w]; exact Real.one_le_cosh _
    change ‖(k t : ℂ)‖ ≤ max M 0
    rw [Complex.norm_real]
    exact (hM (mem_image_of_mem _ (show t ∈ Icc 1 (Real.cosh r) from ⟨h₁, ht⟩))).trans (le_max_left _ _)
  · change ‖(k t : ℂ)‖ ≤ max M 0
    rw [hCut t (lt_of_not_ge ht), Complex.ofReal_zero, norm_zero]
    exact le_max_right _ _

set_option maxHeartbeats 1100000 in
theorem cuspMassRadialFunction_integral_curve_continuous (N : ℕ) [NeZero N] (k : ℝ → ℝ) (hk : Continuous k)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0)
    {W : ℝ → ℍ} (hW : Continuous W) {a b : ℝ} :
    Continuous (fun u : cuspMassSubmodule N => ∫ x in Ioc a b, cuspMassRadialFunction N k r u (W x)) := by
  obtain ⟨M, _, hM⟩ := cuspRadialKernel_uniform_bound k hk hCut
  let o := UpperHalfPlane.I
  obtain ⟨D, hD⟩ := (isCompact_Icc.image (hW.dist (continuous_const (y := o))) :
    IsCompact ((fun x => dist (W x) o) '' Icc a b)).bddAbove
  let K := Metric.closedBall o (r + D)
  let hK : IsCompact K := isCompact_closedBall _ _
  let L := cuspMass_localLp N hK
  let μ := (volume : Measure ℍ).restrict K
  let ν := (volume : Measure ℝ).restrict (Ioc a b)
  let : IsFiniteMeasure μ := ⟨by simp only [μ, Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  let : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  let A (x : ℝ) (w : ℍ) := (k (cuspRadialArgument (W x).re (W x).im w.re w.im) : ℂ)
  have hA : Continuous (Function.uncurry A) := by
    have hPair : Continuous (fun p : ℝ × ℍ => (W p.1, p.2)) := (hW.comp continuous_fst).prodMk continuous_snd
    have hArg := continuous_cuspRadialArgument_pair.comp hPair
    exact Complex.continuous_ofReal.comp (hk.comp hArg)
  let B (w : ℍ) := ∫ x, A x w ∂ν
  have hStar (w : ℍ) : conj (B w) = B w := by
    unfold B
    rw [← integral_conj]
    exact integral_congr_ae (Eventually.of_forall fun x => Complex.conj_ofReal _)
  have hB : MemLp B 2 μ := by
    apply MemLp.of_bound (hA.stronglyMeasurable.integral_prod_left' (μ := ν)).aestronglyMeasurable (∫ _ : ℝ, M ∂ν)
    filter_upwards with w
    have hS : Continuous (fun x : ℝ => (x, w)) := continuous_id.prodMk continuous_const
    have h₀ : AEStronglyMeasurable (fun x => ‖A x w‖) ν := (hA.comp hS).norm.aestronglyMeasurable
    have h₁ : Integrable (fun x => ‖A x w‖) ν := Integrable.of_bound h₀ M
      (Eventually.of_forall fun x => by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hM (W x) w)
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono_ae h₁ (integrable_const M) (Eventually.of_forall fun x => hM (W x) w))
  have hPair (u : cuspMassSubmodule N) : ⟪hB.toLp B, L u⟫_ℂ = ∫ w, B w * L u w ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hB.coeFn_toLp] with w hw
    rw [RCLike.inner_apply]
    change L u w * conj ((hB.toLp B) w) = B w * L u w
    rw [hw, hStar, mul_comm]
  have hC : Continuous (fun u : cuspMassSubmodule N => ⟪hB.toLp B, L u⟫_ℂ) :=
    (continuous_const (y := hB.toLp B)).inner (𝕜 := ℂ) L.continuous
  apply hC.congr
  intro u
  let P (x : ℝ) (w : ℍ) := A x w * L u w
  have hI : Integrable (fun w => L u w) μ := (Lp.memLp (L u)).integrable (by norm_num)
  have hInt : Integrable (Function.uncurry P) (ν.prod μ) := by
    apply ((hI.norm.const_mul M).comp_snd ν).mono'
      (hA.aestronglyMeasurable.mul hI.aestronglyMeasurable.comp_snd)
    exact Eventually.of_forall fun p => by
      change ‖A p.1 p.2 * L u p.2‖ ≤ M * ‖L u p.2‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM (W p.1) p.2) (norm_nonneg _)
  rw [hPair]
  calc
    _ = ∫ w, ∫ x, P x w ∂ν ∂μ := by
      exact integral_congr_ae (Eventually.of_forall fun w => (integral_mul_const _ _).symm)
    _ = ∫ x, ∫ w, P x w ∂μ ∂ν := (integral_integral_swap hInt).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with x hx
      have hBall : Metric.closedBall (W x) r ⊆ K := by
        intro w hw
        have hx' : x ∈ Icc a b := ⟨hx.1.le, hx.2⟩
        exact (dist_triangle w (W x) o).trans (add_le_add hw (hD (mem_image_of_mem _ hx')))
      exact (cuspMassRadialFunction_local N k hk (W x) hr hCut hK hBall u).symm

theorem cuspMassRadialFunction_cuspMean (N : ℕ) [NeZero N] (k : ℝ → ℝ) (hk : ContDiff ℝ 1 k)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) (u : cuspMassSubmodule N)
    (g : ModularPermGroup) {y : ℝ} (hy : 0 < y) :
    ∫ x in (-(1 / 2) : ℝ)..(-(1 / 2) + (N : ℝ)),
      cuspMassRadialFunction N k r u (g • upperFromCoordinates (x, y)) = 0 := by
  let W (x : ℝ) := g • upperFromCoordinates (x, y)
  let a : ℝ := -(1 / 2)
  let b : ℝ := a + (N : ℝ)
  let V (v : cuspMassSubmodule N) := ∫ x in Ioc a b, cuspMassRadialFunction N k r v (W x)
  let S := {v : cuspMassSubmodule N | V v = 0}
  have hW : Continuous W := (continuous_const_smul g).comp (continuous_horocycle hy)
  have hab : a ≤ b := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hS : IsClosed S := isClosed_eq (cuspMassRadialFunction_integral_curve_continuous N k hk.continuous hr hCut hW) continuous_const
  have hCore (f : smoothCuspidalSpace N) : smoothCuspidalMass N f ∈ S := by
    change V (smoothCuspidalMass N f) = 0
    have hEq (x : ℝ) : cuspMassRadialFunction N k r (smoothCuspidalMass N f) (W x) =
        (smoothCuspidalRadial N f k hk hr hCut).val (W x) := cuspMassRadialFunction_apply_core N k hr hCut f (W x)
    simp only [V, hEq, ← intervalIntegral.integral_of_le hab]
    exact (smoothCuspidalRadial N f k hk hr hCut).property.cuspMean g y hy
  rw [intervalIntegral.integral_of_le hab]
  exact hS.closure_subset (closure_mono (range_subset_iff.mpr hCore) (smoothCuspidalMass_denseRange N u))

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspRadialEnergyRepresentative

-/
section
open Complex Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace Topology UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

set_option maxHeartbeats 900000 in
private theorem cuspMassRadial_partial_continuous (N : ℕ) [NeZero N] (k dk : ℝ → ℝ)
    (hk : ∀ t, HasDerivAt k (dk t) t) (hdk : Continuous dk) {r : ℝ} (hr : 0 ≤ r)
    (hCut : ∀ t > Real.cosh r, k t = 0) (v : ℂ) (z : ℍ) :
    Continuous (fun u : cuspMassSubmodule N => weightedCuspPartial (cuspMassRadialFunction N k r u) v z) := by
  let K := Metric.closedBall z (r + 1)
  let hK : IsCompact K := isCompact_closedBall _ _
  let L := cuspMass_localLp N hK
  let Q (w : ℍ) := (dk (cuspRadialArgument z.re z.im w.re w.im) • cuspRadialGradient z w)
  let B (w : ℍ) := (Q w v : ℂ)
  have hPair : Continuous (fun w : ℍ => (z, w)) := continuous_const.prodMk continuous_id
  have hArg := continuous_cuspRadialArgument_pair.comp hPair
  have hDQ := continuous_cuspRadialGradient.comp hPair
  have hQ : Continuous Q := (hdk.comp hArg).smul hDQ
  have hB : Continuous B := Complex.continuous_ofReal.comp (hQ.clm_apply continuous_const)
  have hLp : MemLp B 2 ((volume : Measure ℍ).restrict K) :=
    (memLp_two_iff_integrable_sq_norm hB.aestronglyMeasurable).mpr
      (ContinuousOn.integrableOn_compact hK (hB.norm.pow 2).continuousOn)
  have hMean (u : cuspMassSubmodule N) : ⟪hLp.toLp B, L u⟫_ℂ = ∫ w in K, L u w * B w := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hLp.coeFn_toLp] with w hw
    rw [RCLike.inner_apply]
    change L u w * conj ((hLp.toLp B) w) = L u w * B w
    rw [hw, show conj (B w) = B w by exact Complex.conj_ofReal _]
  have hC : Continuous (fun u : cuspMassSubmodule N => z.im • ⟪hLp.toLp B, L u⟫_ℂ) :=
    ((continuous_const (y := hLp.toLp B)).inner (𝕜 := ℂ) L.continuous).const_smul z.im
  apply hC.congr
  intro u
  rw [hMean]
  let V (w : ℍ) := Complex.ofRealCLM.comp (Q w)
  have hV : Continuous V := (ContinuousLinearMap.compL ℝ ℂ ℝ ℂ Complex.ofRealCLM).continuous.comp hQ
  have hf : IntegrableOn (fun w => L u w) K volume := by
    let : IsFiniteMeasure ((volume : Measure ℍ).restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    exact (Lp.memLp (L u)).integrable (by norm_num)
  have hI := cuspCompact_integrable_smul_left hK hf hV.continuousOn
  have h := cuspMassRadialFunction_hasFDerivAt N k dk hk hdk z hr hCut u
  unfold weightedCuspPartial
  rw [h.fderiv]
  change z.im • (∫ w in K, L u w * B w) = z.im • (∫ w in K, L u w • V w) v
  exact congrArg (z.im • ·) ((ContinuousLinearMap.apply ℝ ℂ v).integral_comp_comm hI)

set_option maxHeartbeats 1050000 in
  
theorem cuspMassRadialFunction_partial_ae_eq_energy (N : ℕ) [NeZero N] (k : ℝ → ℝ) (hk : ContDiff ℝ 3 k)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) (u : cuspMassSubmodule N)
    {v : ℂ} (hv : v = 1 ∨ v = I) :
    let j : Fin 3 := if v = 1 then 1 else 2
    (fun z : ℍ => ((smoothCuspidalRadialEnergy N k hk hr hCut u).val.ofLp j) z)
      =ᵐ[cuspDomainMeasure N] weightedCuspPartial (cuspMassRadialFunction N k r u) v := by
  classical
  let h₁ : ContDiff ℝ 1 k := hk.of_le (by norm_num)
  let A := smoothCuspidalRadialEnergy N k hk hr hCut
  let T := smoothCuspidalMass N
  let j : Fin 3 := if v = 1 then 1 else 2
  let L := (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 3 => cuspDomainLp N) j).comp (cuspEnergySubmodule N).subtypeL
  let P := L.comp A
  obtain ⟨a, ha, hlim⟩ := mem_closure_iff_seq_limit.mp (smoothCuspidalMass_denseRange N u)
  choose f hf using ha
  have ha' : (fun n : ℕ => T (f n)) = a := funext hf
  have hlim' : Tendsto (fun n : ℕ => T (f n)) atTop (𝓝 u) := ha'.symm ▸ hlim
  have hLp : Tendsto (fun n : ℕ => P (T (f n))) atTop (𝓝 (P u)) := P.continuous.continuousAt.tendsto.comp hlim'
  obtain ⟨idx, hidx, hAe⟩ := (tendstoInMeasure_of_tendsto_Lp hLp).exists_seq_tendsto_ae
  have he (n : ℕ) : (fun z : ℍ => P (T (f n)) z) =ᵐ[cuspDomainMeasure N]
      weightedCuspPartial (cuspMassRadialFunction N k r (T (f n))) v := by
    let g := smoothCuspidalRadial N (f n) k h₁ hr hCut
    have hG : cuspMassRadialFunction N k r (T (f n)) = g.val := funext
      (cuspMassRadialFunction_apply_core N k hr hCut (f n))
    have hP : A (T (f n)) = smoothCuspidalEnergy N g := smoothCuspidalRadialEnergy_apply_core N k hk hr hCut (f n)
    change (fun z : ℍ => L (A (T (f n))) z) =ᵐ[cuspDomainMeasure N] _
    rw [hG, hP]
    rcases hv with rfl | rfl
    · have hj : j = 1 := ite_eq_left rfl
      change (fun z => ((smoothCuspidalVector N g).ofLp j) z) =ᵐ[cuspDomainMeasure N] _
      rw [hj]
      exact g.property.memLpHorizontal.coeFn_toLp
    · have hI : I ≠ (1 : ℂ) := by
        intro h
        have hp := congrArg Complex.im h
        simp at hp
      have hj : j = 2 := ite_eq_right hI
      change (fun z => ((smoothCuspidalVector N g).ofLp j) z) =ᵐ[cuspDomainMeasure N] _
      rw [hj]
      exact g.property.memLpVertical.coeFn_toLp
  change (fun z : ℍ => P u z) =ᵐ[cuspDomainMeasure N] _
  filter_upwards [hAe, ae_all_iff.mpr he] with z hz hEq
  have hCont := cuspMassRadial_partial_continuous N k (deriv k) (fun t => (h₁.differentiable one_ne_zero t).hasDerivAt)
    (h₁.continuous_deriv le_rfl) hr hCut v z
  have hPt : Tendsto (fun n => weightedCuspPartial (cuspMassRadialFunction N k r (T (f (idx n)))) v z) atTop
      (𝓝 (weightedCuspPartial (cuspMassRadialFunction N k r u) v z)) := hCont.continuousAt.tendsto.comp (hlim'.comp hidx.tendsto_atTop)
  have hSeq : (fun n : ℕ => P (T (f (idx n))) z) =
    fun n : ℕ => weightedCuspPartial (cuspMassRadialFunction N k r (T (f (idx n)))) v z := funext fun n => hEq (idx n)
  rw [← hSeq] at hPt
  exact tendsto_nhds_unique hz hPt

theorem cuspMassRadialFunction_partial_memLp (N : ℕ) [NeZero N] (k : ℝ → ℝ) (hk : ContDiff ℝ 3 k)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) (u : cuspMassSubmodule N)
    {v : ℂ} (hv : v = 1 ∨ v = I) :
    MemLp (weightedCuspPartial (cuspMassRadialFunction N k r u) v) 2 (cuspDomainMeasure N) :=
  (memLp_congr_ae (cuspMassRadialFunction_partial_ae_eq_energy N k hk hr hCut u hv)).mp (Lp.memLp _)

theorem smoothCuspidal_cuspMassRadialFunction (N : ℕ) [NeZero N] (k : ℝ → ℝ) (hk : ContDiff ℝ 3 k)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) (u : cuspMassSubmodule N) :
    SmoothCuspidal N (cuspMassRadialFunction N k r u) := by
  let F := cuspMassRadialFunction N k r u
  have h₁ : ContDiff ℝ 1 k := hk.of_le (by norm_num)
  have h₂ : ContDiff ℝ 2 k := hk.of_le (by norm_num)
  have hCD := cuspMassRadialFunction_contDiffOn_two N k h₂ hr hCut u
  have hOpen : IsOpen {x : ℂ | 0 < x.im} := isOpen_lt continuous_const Complex.continuous_im
  have hC := ((hCD.fderiv_of_isOpen hOpen (show (0 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).continuousOn).comp_continuous
    UpperHalfPlane.continuous_coe (fun z => z.im_pos)
  have hDiff (z : ℍ) : DifferentiableAt ℝ (fun x : ℂ => F (UpperHalfPlane.ofComplex x)) (z : ℂ) :=
    ((hCD.differentiableOn (by norm_num)) _ z.im_pos).differentiableAt (hOpen.mem_nhds z.im_pos)
  have hLp : MemLp F 2 (cuspDomainMeasure N) :=
    (memLp_congr_ae (cuspMassRadialFunction_ae_eq_domain N k h₁ hr hCut u)).mp
      (Lp.memLp (smoothCuspidalRadialMass N k h₁ hr hCut u : cuspDomainLp N))
  exact ⟨cuspMassRadialFunction_continuous N k h₁ hr hCut u,
    cuspMassRadialFunction_invariant N k hk.continuous hr hCut u, hDiff, hC,
    fun g _ hy => cuspMassRadialFunction_cuspMean N k h₁ hr hCut u g hy, hLp,
    cuspMassRadialFunction_partial_memLp N k hk hr hCut u (Or.inl rfl),
    cuspMassRadialFunction_partial_memLp N k hk hr hCut u (Or.inr rfl)⟩

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassBasic

-/
section
open Complex Filter MeasureTheory Set
open scoped ComplexConjugate UpperHalfPlane MatrixGroups Pointwise
namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

structure Basic (N : ℕ) (f : ℍ → ℂ) : Prop where
  continuous : Continuous f
  invariant : ∀ (g : Gamma0Perm N) (z : ℍ), f (g • z) = f z
  cuspMean : ∀ (g : ModularPermGroup) y, 0 < y →
    ∫ x in (-(1 / 2) : ℝ)..(-(1 / 2) + (N : ℝ)), f (g • upperFromCoordinates (x, y)) = 0
  memLp : MemLp f 2 (cuspDomainMeasure N)

theorem SmoothCuspidal.basic {N : ℕ} {f : ℍ → ℂ} (hf : SmoothCuspidal N f) :
    Basic N f := ⟨hf.continuous,hf.invariant,hf.cuspMean,hf.memLp⟩

theorem gamma0FundamentalDomain_measurable (N : ℕ) : MeasurableSet (gamma0FundamentalDomain N) := by
  unfold gamma0FundamentalDomain
  exact MeasurableSet.iUnion fun i =>
    (MeasurableEquiv.smul (rightCosetRep (Gamma0Perm N) i)).measurableEmbedding.measurableSet_image.mpr
      ModularGroup.isOpen_fdo.measurableSet
theorem automorphic_ae_eq_of_restrict (N : ℕ) {f h : ℍ → ℂ}
    (hf : ∀ (g : Gamma0Perm N) z, f (g • z) = f z)
    (hh : ∀ (g : Gamma0Perm N) z, h (g • z) = h z)
    (he : f =ᵐ[cuspDomainMeasure N] h) : f =ᵐ[(volume : Measure ℍ)] h := by
  have hbase : ∀ᵐ z ∂(volume : Measure ℍ), z ∈ gamma0FundamentalDomain N → f z = h z :=
    (ae_restrict_iff' (gamma0FundamentalDomain_measurable N)).1 he
  have hmove (g : Gamma0Perm N) : ∀ᵐ z ∂(volume : Measure ℍ),
      g • z ∈ gamma0FundamentalDomain N → f (g • z) = h (g • z) :=
    (measurePreserving_smul (g : ModularPermGroup) volume).quasiMeasurePreserving.ae hbase
  filter_upwards [(gamma0_isFundamentalDomain N).ae_covers, ae_all_iff.mpr hmove] with z hz ha
  obtain ⟨g, hg⟩ := hz
  simpa only [hf, hh] using ha g hg

theorem automorphic_continuous_eq_of_restrict_ae (N : ℕ) {f g : ℍ → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (hfΓ : ∀ (γ : Gamma0Perm N) z, f (γ • z) = f z)
    (hgΓ : ∀ (γ : Gamma0Perm N) z, g (γ • z) = g z)
    (he : f =ᵐ[cuspDomainMeasure N] g) : f = g := by
  let : (volume : Measure ℍ).IsOpenPosMeasure := R12Ortho.volume_open
  exact (hf.ae_eq_iff_eq (volume : Measure ℍ) hg).mp (automorphic_ae_eq_of_restrict N hfΓ hgΓ he)

theorem Basic.eq_of_ae {N : ℕ} {f g : ℍ → ℂ} (hf : Basic N f) (hg : Basic N g)
    (he : f =ᵐ[cuspDomainMeasure N] g) : f = g :=
  automorphic_continuous_eq_of_restrict_ae N hf.continuous hg.continuous hf.invariant hg.invariant he

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspMaassBasis

-/
section
open Complex Filter MeasureTheory Set
open scoped InnerProductSpace UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

structure CuspMaassRepresentative (N : ℕ) (eigenvalue : ℂ) (u : cuspMassSubmodule N) where
  value : ℍ → ℂ
  smooth : SmoothCuspidal N value
  contDiff_chart : ContDiffOn ℝ 2 (value ∘ UpperHalfPlane.ofComplex) {x : ℂ | 0 < x.im}
  laplacian : ∀ z : ℍ, cuspPositiveLaplacianAt value z = eigenvalue • value z
  ae_eq_domain : (fun z : ℍ => (u : cuspDomainLp N) z) =ᵐ[cuspDomainMeasure N] value

theorem CuspMaassRepresentative.differentiable_partial {N : ℕ} {eigenvalue : ℂ} {u : cuspMassSubmodule N}
    (f : CuspMaassRepresentative N eigenvalue u) (z : ℍ) (v : ℂ) :
    DifferentiableAt ℝ (fun x => fderiv ℝ (f.value ∘ UpperHalfPlane.ofComplex) x v) (z : ℂ) := by
  have hOpen : IsOpen {x : ℂ | 0 < x.im} := isOpen_lt continuous_const Complex.continuous_im
  have h := (f.contDiff_chart.fderiv_of_isOpen hOpen (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).clm_apply
    (contDiffOn_const (c := v))
  exact ((h.differentiableOn one_ne_zero) _ z.im_pos).differentiableAt
    (hOpen.mem_nhds (show (z : ℂ) ∈ {x : ℂ | 0 < x.im} from z.im_pos))

  
theorem exists_cuspResolventMaass_basis (N : ℕ) [NeZero N] {w : ℂ} (hw : w ≠ 0) :
    ∃ (S : Set (cuspResolventEigenspace N w)) (b : Module.Basis S ℂ (cuspResolventEigenspace N w)),
      ∀ j : S, Nonempty (CuspMaassRepresentative N (w⁻¹ - 1) (b j : cuspMassSubmodule N)) := by
  obtain ⟨S, b, hb⟩ := exists_cuspResolventRadial_basis N hw
  refine ⟨S, b, fun j => ?_⟩
  obtain ⟨k, hk, r, hr, hCut, v, hv⟩ := hb j
  have h₁ : ContDiff ℝ 1 k := hk.of_le (by norm_num)
  have h₂ : ContDiff ℝ 2 k := hk.of_le (by norm_num)
  have hEig : cuspEnergyResolvent (cuspEnergyEmbedding N) (v : cuspMassSubmodule N) = w • (v : cuspMassSubmodule N) :=
    Module.End.mem_eigenspace_iff.mp v.property
  have he : (b j : cuspMassSubmodule N) = smoothCuspidalRadialMass N k h₁ hr hCut v.val := congrArg Subtype.val hv
  rw [he]
  exact ⟨⟨cuspMassRadialFunction N k r v.val, smoothCuspidal_cuspMassRadialFunction N k hk hr hCut v.val,
    cuspMassRadialFunction_contDiffOn_two N k h₂ hr hCut v.val,
    cuspMassRadialFunction_eigenLaplacian N k hk hr hCut hw hEig,
    cuspMassRadialFunction_ae_eq_domain N k h₁ hr hCut v.val⟩⟩

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

