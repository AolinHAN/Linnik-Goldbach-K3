import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part030


/- Source module R12OrthoSystem

-/
section
open Filter Set MeasureTheory UpperHalfPlane Matrix
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm Pointwise
namespace Goldbach.Dyadic2k.HighModulus.R12Ortho.Maass
open BilateralLocal.Petersson R8Spectrum R9MS
noncomputable section
local instance {r₀ s₀ : ℕ} (M₀ : R12Ortho.Maass r₀ s₀) : MeasurableSpace M₀.Label := M₀.labelMeas
local instance {r₀ s₀ : ℕ} (M₀ : R12Ortho.Maass r₀ s₀) : MeasurableSpace M₀.C := M₀.channelMeas
local instance {r₀ s₀ : ℕ} (M₀ : R12Ortho.Maass r₀ s₀) : DiscreteMeasurableSpace M₀.Label := M₀.labelDisc
local instance {r₀ s₀ : ℕ} (M₀ : R12Ortho.Maass r₀ s₀) : DiscreteMeasurableSpace M₀.C := M₀.channelDisc
variable {r s : ℕ} [NeZero (r*s)] (M : Maass r s) (hr : Odd r) (hs : Odd s)

def waves (ε : ℤ) : M.spectrum.Waves r s ε (M.B hr hs) (M.B' hr hs ε) where
  q := M.plane
  F := Sum.elim (fun _ => 0) (fun z => M.F z.1 z.2)
  A := Sum.elim (fun _ => 0) (fun z => atNonzero (M.A z.1 z.2))
  A' := Sum.elim (fun _ => 0) (fun z => atNonzero (M.A' z.1 z.2))
  hr := M.hr
  b := M.b
  d := M.d
  hw := M.hw
  off := by
    rintro (l|⟨c,t⟩) hn
    · exact ⟨rfl,rfl,rfl⟩
    · exact False.elim (hn (M.wave_mem c t))
  labels := by
    rintro (l|⟨c,t⟩)
    · cases l with
      | hol k i => exact .inl ⟨k,i.property,i,rfl⟩
      | ord i => exact .inr (.inl ⟨i,rfl⟩)
      | exc i => exact .inr (.inr (.inl ⟨i,rfl⟩))
    · exact .inr (.inr (.inr (M.wave_mem c t)))
  axis _ _ ht := ⟨positive_eq ht,rfl⟩
  base := by
    rintro (l|⟨c,t⟩) hm
    · exact False.elim (M.disc_not_mem l hm)
    · exact M.base c t t.property
  left := by
    rintro (l|⟨c,t⟩) hm
    · exact False.elim (M.disc_not_mem l hm)
    · exact nonzero_expansion (M.left c t t.property)
  right := by
    rintro (l|⟨c,t⟩) hm
    · exact False.elim (M.disc_not_mem l hm)
    · exact nonzero_expansion (M.right c t t.property)
  table := by
    rintro (l|z) hm
    · exact False.elim (M.disc_not_mem l hm)
    · exact ⟨rfl,rfl⟩

variable {ε : ℤ} (he : |ε|=1)

def system : R9System r s ε where
  Ω := M.Ω
  mΩ := inferInstance
  mS := M.singleton
  p := M.spectrum
  B := M.B hr hs
  B' := M.B' hr hs ε
  w := M.waves hr hs ε
  e := M.eigensystem hr hs he

theorem pair : let D := M.system hr hs he; let _ := D.mΩ; D.w.PairInput PhysicalPair := by
  intro D _ c d
  exact pair_positive (M.physical c d)

theorem complete : let D := M.system hr hs he; let _ := D.mΩ; D.e.HolComplete := by
  intro D _ j
  exact M.spanning hr hs _ (by omega)

theorem petersson (hrs : r.Coprime s) :
    let D := M.system hr hs he
    let _ := D.mΩ
    R9Petersson (D.e.joint he).d ((D.e.joint he).right he) hs.pos hrs :=
  R9EigenData.complete_petersson (M.eigensystem hr hs he) he (M.complete hr hs he)

end
end Goldbach.Dyadic2k.HighModulus.R12Ortho.Maass
end

/- Source module R13MassBase

-/
section

end

/- Source module R13MassCuspRadialKernel

-/
section
open Filter MeasureTheory Set
open scoped MatrixGroups Topology UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

def cuspRadialArgument (x y u v : ℝ) : ℝ := ((x - u) ^ 2 + y ^ 2 + v ^ 2) / (2 * y * v)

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

 
 
theorem cuspRadialArgument_sublevel_bounds (z w : ℍ) {R : ℝ} (hR : 1 ≤ R)
    (h : cuspRadialArgument z.re z.im w.re w.im ≤ R) :
    z.im / (2 * R) ≤ w.im ∧ w.im ≤ 2 * R * z.im ∧ |z.re - w.re| ≤ 2 * R * z.im := by
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hZ := z.im_pos
  have hW := w.im_pos
  have hPos : 0 < 2 * z.im * w.im := by positivity
  have hQuad := (div_le_iff₀ hPos).mp h
  have hLow : z.im ≤ 2 * R * w.im := by
    by_contra! hlt
    nlinarith only [mul_lt_mul_of_pos_left hlt hZ, hQuad, sq_nonneg (z.re - w.re), sq_nonneg w.im]
  have hHigh : w.im ≤ 2 * R * z.im := by
    by_contra! hlt
    nlinarith only [mul_lt_mul_of_pos_left hlt hW, hQuad, sq_nonneg (z.re - w.re), sq_nonneg z.im]
  refine ⟨(div_le_iff₀ (by positivity)).2 (by linarith only [hLow]), hHigh, ?_⟩
  have hSq : (z.re - w.re) ^ 2 ≤ (2 * R * z.im) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hHigh (by positivity : 0 ≤ 2 * R * z.im),
      hQuad, sq_nonneg z.im, sq_nonneg w.im]
  by_contra! hlt
  have h' := (sq_lt_sq₀ (by positivity : 0 ≤ 2 * R * z.im) (abs_nonneg (z.re - w.re))).mpr hlt
  rw [sq_abs] at h'
  exact (not_lt_of_ge hSq) h'

  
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

private def radialHeightConstant (x u v : ℝ) : ℝ := ((x - u) ^ 2 + v ^ 2) / (2 * v)

private theorem radialArgument_height (x y u v : ℝ) (hy : y ≠ 0) (hv : v ≠ 0) :
    cuspRadialArgument x y u v = radialHeightConstant x u v / y + y / (2 * v) := by
  unfold cuspRadialArgument radialHeightConstant
  field_simp [hy, hv]
  ring

private theorem hasDerivAt_radialArgument_horizontal (x y u v : ℝ) (hy : y ≠ 0) (hv : v ≠ 0) :
    HasDerivAt (fun t => cuspRadialArgument t y u v) ((x - u) / (y * v)) x := by
  unfold cuspRadialArgument
  have h := (((((hasDerivAt_id x).sub_const u).pow 2).add_const (y ^ 2)).add_const (v ^ 2)).div_const (2 * y * v)
  convert h using 1
  · simp
  · simp only [id_eq]
    field_simp [hy, hv]
    ring

private theorem hasDerivAt_radialArgument_vertical (x y u v : ℝ) (hy : y ≠ 0) (hv : v ≠ 0) :
    HasDerivAt (fun t => cuspRadialArgument x t u v) (1 / (2 * v) - radialHeightConstant x u v / y ^ 2) y := by
  have hA := (hasDerivAt_const (x := y) (c := radialHeightConstant x u v)).div (hasDerivAt_id y) hy
  have hB := (hasDerivAt_id y).div_const (2 * v)
  have h := hA.add hB
  have hEq : (fun t : ℝ => radialHeightConstant x u v / t + t / (2 * v)) =ᶠ[𝓝 y]
      (fun t => cuspRadialArgument x t u v) := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds (show y ∈ ({0} : Set ℝ)ᶜ by simpa using hy)] with t ht
    exact (radialArgument_height x t u v (by simpa using ht) hv).symm
  convert h.congr_of_eventuallyEq hEq.symm using 1
  simp [sub_eq_add_neg, add_comm, neg_div]

private theorem hasDerivAt_radialArgument_horizontal_deriv (x y u v : ℝ) :
    HasDerivAt (fun t => (t - u) / (y * v)) (1 / (y * v)) x :=
  ((hasDerivAt_id x).sub_const u).div_const _

private theorem hasDerivAt_radialArgument_vertical_deriv (x y u v : ℝ) (hy : y ≠ 0) :
    HasDerivAt (fun t => 1 / (2 * v) - radialHeightConstant x u v / t ^ 2)
      (2 * radialHeightConstant x u v / y ^ 3) y := by
  have hA := (hasDerivAt_const (x := y) (c := radialHeightConstant x u v)).div
    ((hasDerivAt_id y).pow 2) (pow_ne_zero _ hy)
  have hB := (hasDerivAt_const (x := y) (c := 1 / (2 * v))).sub hA
  convert hB using 1
  · rfl
  · simp only [id_eq, Pi.pow_apply]
    field_simp [hy]
    ring

 
 
theorem cuspRadialArgument_gradient_sq (x y u v : ℝ) (hy : 0 < y) (hv : 0 < v) :
    y ^ 2 * ((deriv (fun t => cuspRadialArgument t y u v) x) ^ 2 +
      (deriv (fun t => cuspRadialArgument x t u v) y) ^ 2) = cuspRadialArgument x y u v ^ 2 - 1 := by
  rw [(hasDerivAt_radialArgument_horizontal x y u v hy.ne' hv.ne').deriv,
    (hasDerivAt_radialArgument_vertical x y u v hy.ne' hv.ne').deriv]
  unfold cuspRadialArgument radialHeightConstant
  field_simp [hy.ne', hv.ne']
  ring

set_option maxHeartbeats 1000000 in
 
 
theorem cuspRadialKernel_laplacian (f df ddf : ℝ → ℝ) (hf : ∀ s, HasDerivAt f (df s) s)
    (hdf : ∀ s, HasDerivAt df (ddf s) s) (x y u v : ℝ) (hy : 0 < y) (hv : 0 < v) :
    y ^ 2 * (deriv (deriv (fun t => f (cuspRadialArgument t y u v))) x +
      deriv (deriv (fun t => f (cuspRadialArgument x t u v))) y) =
    (cuspRadialArgument x y u v ^ 2 - 1) * ddf (cuspRadialArgument x y u v) +
      2 * cuspRadialArgument x y u v * df (cuspRadialArgument x y u v) := by
  let a := cuspRadialArgument x y u v
  let dX := (x - u) / (y * v)
  let dY := 1 / (2 * v) - radialHeightConstant x u v / y ^ 2
  have hX₁ (t : ℝ) : deriv (fun t => f (cuspRadialArgument t y u v)) t =
      df (cuspRadialArgument t y u v) * ((t - u) / (y * v)) := by
    have h := (hf (cuspRadialArgument t y u v)).comp t (hasDerivAt_radialArgument_horizontal t y u v hy.ne' hv.ne')
    exact h.deriv
  have hY₁ : deriv (fun t => f (cuspRadialArgument x t u v)) =ᶠ[𝓝 y]
      (fun t => df (cuspRadialArgument x t u v) * (1 / (2 * v) - radialHeightConstant x u v / t ^ 2)) := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    have ht₀ : t ≠ 0 := ne_of_gt (show 0 < t from ht)
    have h := (hf (cuspRadialArgument x t u v)).comp t (hasDerivAt_radialArgument_vertical x t u v ht₀ hv.ne')
    exact h.deriv
  have hX₂ := ((hdf a).comp x (hasDerivAt_radialArgument_horizontal x y u v hy.ne' hv.ne')).mul
    (hasDerivAt_radialArgument_horizontal_deriv x y u v)
  have hY₂ := ((hdf a).comp y (hasDerivAt_radialArgument_vertical x y u v hy.ne' hv.ne')).mul
    (hasDerivAt_radialArgument_vertical_deriv x y u v hy.ne')
  have hDx : deriv (deriv (fun t => f (cuspRadialArgument t y u v))) x =
      ddf a * dX * dX + df a * (1 / (y * v)) := by
    exact (hX₂.congr_of_eventuallyEq (Eventually.of_forall hX₁)).deriv
  have hDy : deriv (deriv (fun t => f (cuspRadialArgument x t u v))) y =
      ddf a * dY * dY + df a * (2 * radialHeightConstant x u v / y ^ 3) := by
    exact (hY₂.congr_of_eventuallyEq hY₁).deriv
  rw [hDx, hDy]
  change y ^ 2 * (_ + _) = (a ^ 2 - 1) * ddf a + 2 * a * df a
  generalize ddf a = p
  generalize df a = q
  dsimp only [a, dX, dY, cuspRadialArgument, radialHeightConstant]
  field_simp [hy.ne', hv.ne']
  ring

  
theorem cuspRadialKernel_laplacian_exchange (f df ddf : ℝ → ℝ) (hf : ∀ s, HasDerivAt f (df s) s)
    (hdf : ∀ s, HasDerivAt df (ddf s) s) (x y u v : ℝ) (hy : 0 < y) (hv : 0 < v) :
    y ^ 2 * (deriv (deriv (fun t => f (cuspRadialArgument t y u v))) x +
      deriv (deriv (fun t => f (cuspRadialArgument x t u v))) y) =
    v ^ 2 * (deriv (deriv (fun t => f (cuspRadialArgument x y t v))) u +
      deriv (deriv (fun t => f (cuspRadialArgument x y u t))) v) := by
  simp_rw [cuspRadialKernel_laplacian f df ddf hf hdf x y u v hy hv]
  conv_rhs =>
    rw [show (fun t => f (cuspRadialArgument x y t v)) = fun t => f (cuspRadialArgument t v x y) by
      funext t; rw [cuspRadialArgument_symm x y t v]]
    rw [show (fun t => f (cuspRadialArgument x y u t)) = fun t => f (cuspRadialArgument u t x y) by
      funext t; rw [cuspRadialArgument_symm x y u t]]
  rw [cuspRadialKernel_laplacian f df ddf hf hdf u v x y hv hy, cuspRadialArgument_symm x y u v]

 
 
theorem cuspHorizontalSmoothing_mean (f k : ℝ → ℂ) {T : ℝ} (hT : 0 < T)
    (hf : Function.Periodic f T)
    (hInt : Integrable (fun p : ℝ × ℝ => k p.2 * f (p.1 + p.2))
      ((volume.restrict (Ioc 0 T)).prod volume)) :
    (∫ x in Ioc (0 : ℝ) T, ∫ u : ℝ, k u * f (x + u)) =
      (∫ u : ℝ, k u) * (∫ x in Ioc (0 : ℝ) T, f x) := by
  have hShift (u : ℝ) : (∫ x in Ioc (0 : ℝ) T, f (x + u)) = ∫ x in Ioc (0 : ℝ) T, f x := by
    simp only [← intervalIntegral.integral_of_le hT.le]
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm T u]
    simpa only [zero_add] using hf.intervalIntegral_add_eq u 0
  rw [integral_integral_swap hInt]
  simp_rw [integral_const_mul, hShift]
  exact integral_mul_const _ _

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassModularMeasure

-/
section
open MeasureTheory Set Filter
open scoped ENNReal Pointwise MatrixGroups Function UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

 
 
abbrev ModularPermGroup := (MulAction.toPermHom (SL(2, ℤ)) ℍ).range

def modularPerm (g : SL(2, ℤ)) : ModularPermGroup :=
  ⟨MulAction.toPermHom _ _ g, ⟨g, rfl⟩⟩

def modularPermHom : SL(2, ℤ) →* ModularPermGroup where
  toFun := modularPerm
  map_one' := Subtype.ext (map_one (MulAction.toPermHom (SL(2, ℤ)) ℍ))
  map_mul' a b := Subtype.ext (map_mul (MulAction.toPermHom (SL(2, ℤ)) ℍ) a b)

theorem modularPerm_surjective : Function.Surjective modularPerm := by
  intro g
  obtain ⟨a, ha⟩ := g.property
  exact ⟨a, Subtype.ext ha⟩

instance : Countable ModularPermGroup := by
  let hMatrix : Countable (Matrix (Fin 2) (Fin 2) ℤ) := by
    change Countable (Fin 2 → Fin 2 → ℤ)
    infer_instance
  let hSL : Countable (SL(2, ℤ)) := Subtype.val_injective.countable
  exact modularPerm_surjective.countable

theorem modularPerm_smul (g : SL(2, ℤ)) (z : ℍ) : modularPerm g • z = g • z := rfl

instance : ContinuousConstSMul ModularPermGroup ℍ where
  continuous_const_smul g := by
    obtain ⟨a, rfl⟩ := modularPerm_surjective g
    simp only [modularPerm_smul, ModularGroup.sl_moeb]
    exact continuous_const_smul (a : GL (Fin 2) ℝ)

@[simp] theorem modularPerm_zpow (g : SL(2, ℤ)) (j : ℤ) : modularPerm g ^ j = modularPerm (g ^ j) :=
  (map_zpow modularPermHom g j).symm

instance : MeasurableConstSMul ModularPermGroup ℍ where
  measurable_const_smul g := by
    obtain ⟨a, rfl⟩ := modularPerm_surjective g
    exact (measurable_const_smul (a : GL (Fin 2) ℝ))

instance : SMulInvariantMeasure ModularPermGroup ℍ volume where
  measure_preimage_smul g := by
    obtain ⟨a, rfl⟩ := modularPerm_surjective g
    intro s hs
    exact SMulInvariantMeasure.measure_preimage_smul (a : GL (Fin 2) ℝ) hs

theorem modular_lintegral_smul_set (g : ModularPermGroup) (S : Set ℍ) (F : ℍ → ℝ≥0∞) :
    (∫⁻ z in g • S, F z) = ∫⁻ z in S, F (g • z) := by
  have hE : MeasurableEmbedding (fun z : ℍ => g • z) := (MeasurableEquiv.smul g).measurableEmbedding
  have hMP : MeasurePreserving (fun z : ℍ => g • z) (volume.restrict S)
      ((volume : Measure ℍ).restrict (g • S)) :=
    (measurePreserving_smul g volume).restrict_image_emb hE S
  rw [← hMP.map_eq, hE.lintegral_map]

private theorem volume_vertical_line (a : ℝ) : volume {z : ℂ | z.re = a} = 0 := by
  let e := Complex.measurableEquivRealProd
  have h := Complex.volume_preserving_equiv_real_prod
  have hS : MeasurableSet (({a} : Set ℝ) ×ˢ (univ : Set ℝ)) := (measurableSet_singleton _).prod MeasurableSet.univ
  rw [show {z : ℂ | z.re = a} = e ⁻¹' (({a} : Set ℝ) ×ˢ (univ : Set ℝ)) by ext; simp [e],
    h.measure_preimage hS.nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  simp

theorem volume_upperHalfPlane_vertical_line (a : ℝ) :
    (volume : Measure ℍ) {z | z.re = a} = 0 := by
  rw [UpperHalfPlane.volume_eq_lintegral]
  apply setLIntegral_measure_zero
  refine measure_mono_null ?_ (volume_vertical_line a)
  rintro _ ⟨z, hz, rfl⟩
  exact hz

private theorem volume_unit_circle : volume (Metric.sphere (0 : ℂ) 1) = 0 := by
  have hball : volume (Metric.ball (0 : ℂ) 1) ≠ ∞ :=
    ne_top_of_le_ne_top ((isCompact_closedBall (0 : ℂ) 1).measure_ne_top) (measure_mono Metric.ball_subset_closedBall)
  rw [← Metric.closedBall_sdiff_ball,
    measure_sdiff Metric.ball_subset_closedBall Metric.isOpen_ball.measurableSet.nullMeasurableSet hball,
    Complex.volume_closedBall, Complex.volume_ball, tsub_self]

private theorem volume_modular_boundary : (volume : Measure ℍ) (ModularGroup.fd \ ModularGroup.fdo) = 0 := by
  rw [UpperHalfPlane.volume_eq_lintegral]
  apply setLIntegral_measure_zero
  let B := Metric.sphere (0 : ℂ) 1 ∪ ({z : ℂ | z.re = 1 / 2} ∪ {z : ℂ | z.re = -(1 / 2)})
  have hB : volume B = 0 := measure_union_null volume_unit_circle
    (measure_union_null (volume_vertical_line _) (volume_vertical_line _))
  apply measure_mono_null _ hB
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨⟨h₁, h₂⟩, hnot⟩ := hz
  by_cases h : 1 < Complex.normSq (z : ℂ)
  · have hs : ¬ |z.re| < 1 / 2 := fun h' => hnot ⟨h, h'⟩
    have heq : |z.re| = 1 / 2 := le_antisymm h₂ (le_of_not_gt hs)
    exact Or.inr ((eq_or_eq_neg_of_abs_eq heq))
  · have heq : Complex.normSq (z : ℂ) = 1 := le_antisymm (le_of_not_gt h) h₁
    have hn : ‖(z : ℂ)‖ = 1 := by
      rw [Complex.normSq_eq_norm_sq] at heq
      nlinarith [norm_nonneg (z : ℂ)]
    exact Or.inl (by simpa only [Metric.mem_sphere, dist_zero_right] using hn)

 
 
theorem modular_isFundamentalDomain : IsFundamentalDomain ModularPermGroup ModularGroup.fdo volume := by
  refine ⟨ModularGroup.isOpen_fdo.measurableSet.nullMeasurableSet, ?_, ?_⟩
  · have hnull (a : ModularPermGroup) : ∀ᵐ z ∂(volume : Measure ℍ),
        a • z ∉ ModularGroup.fd \ ModularGroup.fdo := by
      have hm := measurePreserving_smul a (volume : Measure ℍ)
      have hS := ModularGroup.isClosed_fd.measurableSet.diff ModularGroup.isOpen_fdo.measurableSet
      apply ae_iff.mpr
      simpa only [not_not, preimage] using (hm.measure_preimage hS.nullMeasurableSet).trans volume_modular_boundary
    filter_upwards [ae_all_iff.mpr hnull] with z hz
    obtain ⟨a, ha⟩ := ModularGroup.exists_smul_mem_fd z
    refine ⟨modularPerm a, ?_⟩
    exact not_not.mp (fun h => hz (modularPerm a) ⟨ha, h⟩)
  · intro a b hab
    change (volume : Measure ℍ) (a • ModularGroup.fdo ∩ b • ModularGroup.fdo) = 0
    suffices h : a • ModularGroup.fdo ∩ b • ModularGroup.fdo = ∅ by rw [h, measure_empty]
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨⟨z, hz, hzx⟩, ⟨w, hw, hwx⟩⟩
    change a • z = x at hzx
    change b • w = x at hwx
    have heq : (b⁻¹ * a) • z = w := by rw [mul_smul, hzx, ← hwx, inv_smul_smul]
    obtain ⟨g, hg⟩ := modularPerm_surjective (b⁻¹ * a)
    have hgz : g • z ∈ ModularGroup.fdo := by rw [← modularPerm_smul, hg, heq]; exact hw
    have hinv : modularPerm g = 1 := by
      apply Subtype.ext
      apply Equiv.ext
      intro t
      change g • t = t
      rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo hz hgz with h | h
      · rw [h, one_smul]
      · rw [h, ModularGroup.SL_neg_smul, one_smul]
    apply hab
    calc
      a = b * (b⁻¹ * a) := by group
      _ = b := by rw [← hg, hinv, mul_one]

theorem modularPerm_eq_iff (a b : SL(2, ℤ)) : modularPerm a = modularPerm b ↔ a = b ∨ a = -b := by
  constructor
  · intro h
    let z : ℍ := ⟨⟨0, 2⟩, by norm_num⟩
    have hz : z ∈ ModularGroup.fdo := by norm_num [ModularGroup.fdo, Complex.normSq_apply, z]
    have hfix : (b⁻¹ * a) • z = z := by
      have heq : modularPerm (b⁻¹ * a) = 1 := by
        change modularPermHom (b⁻¹ * a) = 1
        rw [map_mul, map_inv, show modularPermHom a = modularPermHom b from h, inv_mul_cancel]
      simpa only [modularPerm_smul, one_smul] using congrArg (fun g : ModularPermGroup => g • z) heq
    have hcases := ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo hz (hfix ▸ hz)
    rcases hcases with hh | hh
    · left
      simpa [mul_assoc] using congrArg (fun t => b * t) hh
    · right
      simpa [mul_assoc] using congrArg (fun t => b * t) hh
  · rintro (h | h)
    · rw [h]
    · rw [h]
      apply Subtype.ext
      apply Equiv.ext
      intro z
      exact ModularGroup.SL_neg_smul b z

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspPeriodization

-/
section
open MeasureTheory Set Filter
open scoped ENNReal

namespace Goldbach.Dyadic2k.HighModulus.R13Mass

theorem integrable_tsum_of_finite_sum_eNorm {X I : Type*} [MeasurableSpace X] [Countable I]
    {μ : Measure X} {F : I → X → ℂ} (hm : ∀ i, AEStronglyMeasurable (F i) μ)
    (h : (∑' i, ∫⁻ x, ‖F i x‖ₑ ∂μ) < ∞) : Integrable (fun x => ∑' i, F i x) μ := by
  refine ⟨?_, ?_⟩
  · let g (i : I) := (hm i).mk (F i)
    have hG : StronglyMeasurable (fun x => ∑' i, g i x) :=
      StronglyMeasurable.tsum (fun i => (hm i).stronglyMeasurable_mk)
    refine hG.aestronglyMeasurable.congr ?_
    have hH : ∀ᵐ x ∂μ, ∀ i, g i x = F i x := ae_all_iff.mpr (fun i => (hm i).ae_eq_mk.symm)
    filter_upwards [hH] with x hx
    exact tsum_congr hx
  · rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_le_of_lt (lintegral_mono (fun _ => eNorm_tsum_le_tsum_eNorm)) ?_
    rwa [lintegral_tsum (fun i => (hm i).eNorm)]

private theorem shifted_tiles_disjoint (a : ℝ) :
    Pairwise (fun m n : ℤ => Disjoint (Ico (a + (m : ℝ)) (a + m + 1)) (Ico (a + (n : ℝ)) (a + n + 1))) := by
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with hm | hn
  · have h : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show m + 1 ≤ n by omega)
    exact disjoint_left.mpr (fun x hx hy => (not_lt_of_ge ((show a + m + 1 ≤ a + n by linarith).trans hy.1)) hx.2)
  · have h : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show n + 1 ≤ m by omega)
    exact disjoint_left.mpr (fun x hx hy => (not_lt_of_ge ((show a + n + 1 ≤ a + m by linarith).trans hx.1)) hy.2)

private theorem shifted_tiles_cover (a : ℝ) : (⋃ n : ℤ, Ico (a + (n : ℝ)) (a + n + 1)) = univ := by
  refine eq_univ_of_forall fun x => mem_iUnion.mpr ⟨⌊x - a⌋, ?_⟩
  exact ⟨by linarith [Int.floor_le (x - a)], by linarith [Int.lt_floor_add_one (x - a)]⟩

  
theorem periodized_shift_integrable_integral_norm (f : ℝ → ℂ) (hf : Integrable f) (a : ℝ) :
    IntegrableOn (fun x => ∑' n : ℤ, f (x + (a + (n : ℝ)))) (Ico (0 : ℝ) 1) volume ∧
      (∫ x in Ico (0 : ℝ) 1, ∑' n : ℤ, f (x + (a + (n : ℝ)))) = (∫ x, f x) ∧
      (∫ x in Ico (0 : ℝ) 1, ‖∑' n : ℤ, f (x + (a + (n : ℝ)))‖) ≤ ∫ x, ‖f x‖ := by
  let tile (n : ℤ) := Ico (a + (n : ℝ)) (a + n + 1)
  let D := Ico (0 : ℝ) 1
  have hμ : (volume : Measure ℝ) = Measure.sum (fun n => volume.restrict (tile n)) := by
    rw [← Measure.restrict_iUnion (shifted_tiles_disjoint a) (fun _ => measurableSet_Ico)]
    rw [shifted_tiles_cover a, Measure.restrict_univ]
  have hmap (n : ℤ) : MeasurePreserving (fun x : ℝ => x + (a + n)) (volume.restrict D)
      (volume.restrict (tile n)) := by
    have hMP := measurePreserving_add_right (volume : Measure ℝ) (a + (n : ℝ))
    have hemb : MeasurableEmbedding (fun x : ℝ => x + (a + n)) :=
      (MeasurableEquiv.addRight (a + (n : ℝ))).measurableEmbedding
    have h := hMP.restrict_image_emb hemb D
    have himage : ((fun x : ℝ => x + (a + n)) '' D) = tile n := by
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · intro hx
        refine ⟨x - (a + n), ⟨by linarith [hx.1], by linarith [hx.2]⟩, by ring⟩
    rwa [himage] at h
  have hMeas (n : ℤ) : AEStronglyMeasurable (fun x => f (x + (a + (n : ℝ)))) (volume.restrict D) :=
    hf.aestronglyMeasurable.restrict.comp_measurePreserving (hmap n)
  have hLin (n : ℤ) : (∫⁻ x in D, ‖f (x + (a + (n : ℝ)))‖ₑ) = ∫⁻ x in tile n, ‖f x‖ₑ := by
    rw [← (hmap n).map_eq, lintegral_map' _ (hmap n).measurable.aemeasurable]
    rw [(hmap n).map_eq]
    exact hf.aestronglyMeasurable.restrict.eNorm
  have hSum : (∑' n : ℤ, ∫⁻ x in D, ‖f (x + (a + (n : ℝ)))‖ₑ) < ∞ := by
    simp_rw [hLin]
    rw [← lintegral_sum_measure, ← hμ]
    exact hf.hasFiniteIntegral
  have hInt := integrable_tsum_of_finite_sum_eNorm hMeas hSum
  refine ⟨hInt, ?_, ?_⟩
  swap
  · apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x => norm_nonneg (f x))).mp
    rw [ofReal_integral_norm_eq_lintegral_eNorm hInt, ofReal_integral_norm_eq_lintegral_eNorm hf]
    calc
      _ ≤ ∫⁻ x in D, ∑' n : ℤ, ‖f (x + (a + (n : ℝ)))‖ₑ :=
        lintegral_mono (fun x => eNorm_tsum_le_tsum_eNorm)
      _ = _ := by
        rw [lintegral_tsum (fun n => (hMeas n).eNorm)]
        simp_rw [hLin]
        rw [← lintegral_sum_measure, ← hμ]
  change (∫ x in D, ∑' n : ℤ, f (x + (a + (n : ℝ)))) = _
  rw [integral_tsum hMeas hSum.ne]
  calc
    _ = ∑' n : ℤ, ∫ x in tile n, f x := by
      apply tsum_congr
      intro n
      have hEmb : MeasurableEmbedding (fun x : ℝ => x + (a + (n : ℝ))) :=
        (MeasurableEquiv.addRight (a + (n : ℝ))).measurableEmbedding
      rw [← (hmap n).map_eq, hEmb.integral_map]
    _ = _ := by
      conv_rhs => rw [hμ]
      exact (integral_sum_measure (hμ ▸ hf)).symm

 
 
theorem periodized_shift_integrable_integral (f : ℝ → ℂ) (hf : Integrable f) (a : ℝ) :
    IntegrableOn (fun x => ∑' n : ℤ, f (x + (a + (n : ℝ)))) (Ico (0 : ℝ) 1) volume ∧
      (∫ x in Ico (0 : ℝ) 1, ∑' n : ℤ, f (x + (a + (n : ℝ)))) = ∫ x, f x :=
  let h := periodized_shift_integrable_integral_norm f hf a
  ⟨h.1, h.2.1⟩

theorem integrable_periodized_shift (f : ℝ → ℂ) (hf : Integrable f) (a : ℝ) :
    IntegrableOn (fun x => ∑' n : ℤ, f (x + (a + (n : ℝ)))) (Ico (0 : ℝ) 1) volume :=
  (periodized_shift_integrable_integral f hf a).1

theorem integral_periodized_shift (f : ℝ → ℂ) (hf : Integrable f) (a : ℝ) :
    (∫ x in Ico (0 : ℝ) 1, ∑' n : ℤ, f (x + (a + (n : ℝ)))) = ∫ x, f x :=
  (periodized_shift_integrable_integral f hf a).2

end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassPoincareUnfold

-/
section
open MeasureTheory Set Filter
open scoped ENNReal Pointwise Function

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

variable {G X I : Type*} [Group G] [Countable G] [MeasurableSpace X]
  [MulAction G X] [MeasurableConstSMul G X] [Countable I]
  {μ : Measure X} [SMulInvariantMeasure G X μ]

def rightCosetRep (L : Subgroup G) (q : Quotient (QuotientGroup.rightRel L)) : G := q.out

omit [Countable G] in
theorem rightCosetRep_bijective (L : Subgroup G) :
    Function.Bijective (fun hi : L × Quotient (QuotientGroup.rightRel L) => (↑hi.1 : G) * rightCosetRep L hi.2) := by
  let Q := QuotientGroup.rightRel L
  have hclass (h : L) (i : Quotient Q) : Quotient.mk Q ((h : G) * rightCosetRep L i) = i := by
    have hq : Quotient.mk Q (rightCosetRep L i) = Quotient.mk Q ((h : G) * rightCosetRep L i) := by
      apply Quotient.sound
      change (QuotientGroup.rightRel L) (rightCosetRep L i) ((h : G) * rightCosetRep L i)
      rw [QuotientGroup.rightRel_apply, mul_assoc, mul_inv_cancel, mul_one]
      exact h.property
    exact hq.symm.trans (Quotient.out_eq i)
  constructor
  · rintro ⟨h, i⟩ ⟨k, j⟩ hEq
    change (h : G) * rightCosetRep L i = (k : G) * rightCosetRep L j at hEq
    have hij : i = j := (hclass h i).symm.trans ((congrArg (Quotient.mk Q) hEq).trans (hclass k j))
    subst j
    exact Prod.ext (Subtype.ext (mul_right_cancel hEq)) rfl
  · intro g
    let i : Quotient Q := Quotient.mk Q g
    have hi : g * (rightCosetRep L i)⁻¹ ∈ L :=
      QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq i))
    refine ⟨(⟨g * (rightCosetRep L i)⁻¹, hi⟩, i), ?_⟩
    change g * (rightCosetRep L i)⁻¹ * rightCosetRep L i = g
    simp [mul_assoc]

private def rightCosetMul (L : Subgroup G) (g : G) :
    Quotient (QuotientGroup.rightRel L) → Quotient (QuotientGroup.rightRel L) :=
  Quotient.map' (· * g) (fun a b h => by
    change (QuotientGroup.rightRel L) a b at h
    rwa [QuotientGroup.rightRel_apply, mul_inv_rev, mul_assoc b, ← mul_assoc g, mul_inv_cancel, one_mul,
      ← QuotientGroup.rightRel_apply])

private def rightCosetMulEquiv (L : Subgroup G) (g : G) :
    Quotient (QuotientGroup.rightRel L) ≃ Quotient (QuotientGroup.rightRel L) where
  toFun := rightCosetMul L g
  invFun := rightCosetMul L g⁻¹
  left_inv i := Quotient.inductionOn i (fun a => by
    change Quotient.mk _ ((a * g) * g⁻¹) = Quotient.mk _ a
    rw [mul_assoc, mul_inv_cancel, mul_one])
  right_inv i := Quotient.inductionOn i (fun a => by
    change Quotient.mk _ ((a * g⁻¹) * g) = Quotient.mk _ a
    rw [mul_assoc, inv_mul_cancel, mul_one])

omit [Countable G] [MeasurableConstSMul G X] [MeasurableSpace X] in
  
theorem poincare_series_invariant (L : Subgroup G) (φ : X → ℂ) (hφ : ∀ (h : L) x, φ (h • x) = φ x)
    (g : G) (x : X) :
    (∑' i, φ (rightCosetRep L i • (g • x))) = ∑' i, φ (rightCosetRep L i • x) := by
  let e := rightCosetMulEquiv L g
  calc
    _ = ∑' i, φ (rightCosetRep L (e i) • x) := by
      apply tsum_congr
      intro i
      have hi : Quotient.mk (QuotientGroup.rightRel L) (rightCosetRep L i * g) =
          Quotient.mk (QuotientGroup.rightRel L) (rightCosetRep L (e i)) := by
        calc
          _ = e (Quotient.mk _ (rightCosetRep L i)) := rfl
          _ = e i := congrArg e (Quotient.out_eq i)
          _ = _ := (Quotient.out_eq (e i)).symm
      let h : L := ⟨rightCosetRep L (e i) * (rightCosetRep L i * g)⁻¹,
        QuotientGroup.rightRel_apply.mp (Quotient.exact hi)⟩
      have hrel : (h : G) * (rightCosetRep L i * g) = rightCosetRep L (e i) := by
        dsimp only [h]
        simp [mul_assoc]
      calc
        _ = φ (h • ((rightCosetRep L i * g) • x)) := by rw [hφ, mul_smul]
        _ = _ := by
          change φ ((h : G) • ((rightCosetRep L i * g) • x)) = _
          rw [← mul_smul, hrel]
    _ = _ := e.tsum_eq (fun i : Quotient (QuotientGroup.rightRel L) => φ (rightCosetRep L i • x))

omit [Countable G] [MeasurableConstSMul G X] [Countable I] [SMulInvariantMeasure G X μ] in
private theorem aedisjoint_coset_tiles {D : Set X} (hD : IsFundamentalDomain G D μ)
    (L : Subgroup G) (r : I → G) (hr : Function.Injective (fun hi : L × I => (↑hi.1 : G) * r hi.2)) :
    Pairwise (AEDisjoint μ on fun i => r i • D) := by
  intro i j hij
  apply hD.aedisjoint
  intro h
  apply hij
  have hpair : ((1 : L), i) = (1, j) := hr (by simpa using h)
  exact congrArg Prod.snd hpair

omit [Countable G] in
 
 
theorem coset_tiles_isFundamentalDomain {D : Set X} (hD : IsFundamentalDomain G D μ)
    (L : Subgroup G) (r : I → G) (hr : Function.Bijective (fun hi : L × I => (↑hi.1 : G) * r hi.2)) :
    IsFundamentalDomain L (⋃ i, r i • D) μ := by
  classical
  refine ⟨NullMeasurableSet.iUnion (fun i => hD.nullMeasurableSet_smul (r i)), ?_, ?_⟩
  · filter_upwards [hD.ae_covers] with x hx
    obtain ⟨g, hg⟩ := hx
    obtain ⟨⟨h, i⟩, hri⟩ := hr.surjective g⁻¹
    change (h : G) * r i = g⁻¹ at hri
    refine ⟨h⁻¹, mem_iUnion.mpr ⟨i, ?_⟩⟩
    refine ⟨g • x, hg, ?_⟩
    change r i • (g • x) = (↑h : G)⁻¹ • x
    rw [← mul_smul]
    have heq : r i * g = (↑h : G)⁻¹ := by
      calc
        _ = (↑h : G)⁻¹ * (((h : G) * r i) * g) := by simp [mul_assoc]
        _ = _ := by rw [hri, inv_mul_cancel, mul_one]
    rw [heq]
  · intro h k hhk
    have hTile (a : L) : a • (⋃ i, r i • D) = ⋃ i, ((a : G) * r i) • D := by
      change (a : G) • (⋃ i, r i • D) = _
      simp only [Set.smul_set_iUnion, mul_smul]
    simp only [Function.onFun, hTile]
    rw [AEDisjoint, Set.iUnion_inter, measure_iUnion_null_iff]
    intro i
    rw [Set.inter_iUnion, measure_iUnion_null_iff]
    intro j
    apply AEDisjoint.eq (hD.aedisjoint _)
    intro hEq
    have hPair : (h, i) = (k, j) := hr.injective hEq
    exact hhk (congrArg Prod.fst hPair)

 

 
theorem poincare_unfold_integrable_integral {D S : Set X} (hD : IsFundamentalDomain G D μ) (L : Subgroup G)
    (hS : IsFundamentalDomain L S μ) (r : I → G)
    (hr : Function.Bijective (fun hi : L × I => (↑hi.1 : G) * r hi.2))
    (φ f : X → ℂ) (hφ : ∀ (h : L) x, φ (h • x) = φ x) (hf : ∀ (g : G) x, f (g • x) = f x)
    (hint : IntegrableOn (fun x => φ x * star (f x)) S μ) :
    IntegrableOn (fun x => (∑' i, φ (r i • x)) * star (f x)) D μ ∧
      (∫ x in D, (∑' i, φ (r i • x)) * star (f x) ∂μ) = ∫ x in S, φ x * star (f x) ∂μ := by
  classical
  let F (x : X) := φ x * star (f x)
  let tile (i : I) := r i • D
  let U := ⋃ i, tile i
  have hU : IsFundamentalDomain L U μ := coset_tiles_isFundamentalDomain hD L r hr
  have hF (h : L) (x : X) : F (h • x) = F x := by
    simp only [F, hφ, show f (h • x) = f x from hf (h : G) x]
  have hInt : IntegrableOn F U μ := (hS.integrableOn_iff hU hF).mp hint
  have hμ : μ.restrict U = Measure.sum (fun i => μ.restrict (tile i)) :=
    Measure.restrict_iUnion_ae (aedisjoint_coset_tiles hD L r hr.injective) (fun i => hD.nullMeasurableSet_smul _)
  have hSum : (∑' i, ∫⁻ x in tile i, ‖F x‖ₑ ∂μ) < ∞ := by
    rw [← lintegral_sum_measure, ← hμ]
    exact hInt.hasFiniteIntegral
  have hMap (i : I) : MeasurePreserving (fun x : X => r i • x) (μ.restrict D) (μ.restrict (tile i)) := by
    exact (measurePreserving_smul (r i) μ).restrict_image_emb (measurableEmbedding_const_smul _) _
  have hMeas (i : I) : AEStronglyMeasurable (fun x => F (r i • x)) (μ.restrict D) :=
    ((hInt.mono_set (subset_iUnion tile i)).aestronglyMeasurable).comp_measurePreserving (hMap i)
  have hEq (i : I) : (∫⁻ x in D, ‖F (r i • x)‖ₑ ∂μ) = ∫⁻ x in tile i, ‖F x‖ₑ ∂μ := by
    rw [← (hMap i).map_eq, lintegral_map' _ (hMap i).measurable.aemeasurable]
    rw [(hMap i).map_eq]
    exact (hInt.mono_set (subset_iUnion tile i)).aestronglyMeasurable.eNorm
  have hFin : (∑' i, ∫⁻ x in D, ‖F (r i • x)‖ₑ ∂μ) < ∞ := by simpa only [hEq] using hSum
  have hPoint (x : X) : (∑' i, φ (r i • x)) * star (f x) = ∑' i, F (r i • x) := by
    simp only [F, hf, tsum_mul_right]
  refine ⟨(integrable_tsum_of_finite_sum_eNorm hMeas hFin).congr (Eventually.of_forall fun x => (hPoint x).symm), ?_⟩
  calc
    _ = ∫ x in D, ∑' i, F (r i • x) ∂μ := integral_congr_ae (Eventually.of_forall hPoint)
    _ = ∑' i, ∫ x in D, F (r i • x) ∂μ := integral_tsum hMeas hFin.ne
    _ = ∑' i, ∫ x in tile i, F x ∂μ := by
      apply tsum_congr
      intro i
      exact ((measurePreserving_smul (r i) μ).setIntegral_image_emb (measurableEmbedding_const_smul _) F D).symm
    _ = ∫ x in U, F x ∂μ := by
      rw [hμ]
      exact (integral_sum_measure (hμ ▸ hInt)).symm
    _ = _ := hU.setIntegral_eq hS hF

theorem poincare_unfold {D S : Set X} (hD : IsFundamentalDomain G D μ) (L : Subgroup G)
    (hS : IsFundamentalDomain L S μ) (r : I → G)
    (hr : Function.Bijective (fun hi : L × I => (↑hi.1 : G) * r hi.2))
    (φ f : X → ℂ) (hφ : ∀ (h : L) x, φ (h • x) = φ x) (hf : ∀ (g : G) x, f (g • x) = f x)
    (hint : IntegrableOn (fun x => φ x * star (f x)) S μ) :
    (∫ x in D, (∑' i, φ (r i • x)) * star (f x) ∂μ) = ∫ x in S, φ x * star (f x) ∂μ :=
  (poincare_unfold_integrable_integral hD L hS r hr φ f hφ hf hint).2

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassModularPoincare

-/
section
open MeasureTheory Set Filter
open scoped ENNReal Pointwise MatrixGroups Function UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

abbrev Gamma0Perm (N : ℕ) : Subgroup ModularPermGroup := (CongruenceSubgroup.Gamma0 N).map modularPermHom

def gamma0FundamentalDomain (N : ℕ) : Set ℍ := ⋃ i, rightCosetRep (Gamma0Perm N) i • ModularGroup.fdo

theorem gamma0_isFundamentalDomain (N : ℕ) : IsFundamentalDomain (Gamma0Perm N) (gamma0FundamentalDomain N) volume :=
  coset_tiles_isFundamentalDomain modular_isFundamentalDomain _ _ (rightCosetRep_bijective _)

def gamma0Translation (N : ℕ) : Gamma0Perm N :=
  ⟨modularPerm ModularGroup.T, ⟨ModularGroup.T,
    CongruenceSubgroup.Gamma0_mem.mpr (by simp [ModularGroup.T]), rfl⟩⟩

abbrev gamma0Infinity (N : ℕ) : Subgroup (Gamma0Perm N) := Subgroup.zpowers (gamma0Translation N)

def cuspStrip : Set ℍ := UpperHalfPlane.re ⁻¹' Ico (0 : ℝ) 1

private theorem gamma0Translation_zpow_smul (N : ℕ) (j : ℤ) (z : ℍ) :
    gamma0Translation N ^ j • z = ModularGroup.T ^ j • z := by
  change ((gamma0Translation N ^ j : Gamma0Perm N) : ModularPermGroup) • z = _
  rw [Subgroup.coe_zpow]
  change (modularPerm ModularGroup.T ^ j) • z = _
  rw [modularPerm_zpow, modularPerm_smul]

theorem gamma0Infinity_isFundamentalDomain (N : ℕ) :
    IsFundamentalDomain (gamma0Infinity N) cuspStrip volume := by
  refine IsFundamentalDomain.mk' (UpperHalfPlane.continuous_re.measurable measurableSet_Ico).nullMeasurableSet ?_
  intro z
  let j := -⌊z.re⌋
  have hj : z.re + j ∈ Ico (0 : ℝ) 1 := by
    constructor <;> dsimp only [j] <;> push_cast <;> linarith [Int.floor_le z.re, Int.lt_floor_add_one z.re]
  let g : gamma0Infinity N := ⟨gamma0Translation N ^ j, Subgroup.zpow_mem_zpowers _ _⟩
  refine ⟨g, ?_, ?_⟩
  · change ((gamma0Translation N ^ j) • z).re ∈ Ico (0 : ℝ) 1
    rw [gamma0Translation_zpow_smul, ModularGroup.re_T_zpow_smul]
    exact hj
  · intro h hh
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h.property
    change ((h : Gamma0Perm N) • z).re ∈ Ico (0 : ℝ) 1 at hh
    rw [← hk, gamma0Translation_zpow_smul, ModularGroup.re_T_zpow_smul] at hh
    have hkj : k = j := by
      have hlt : (k : ℝ) - (j : ℝ) < 1 := by linarith [hh.2, hj.1]
      have hgt : (j : ℝ) - (k : ℝ) < 1 := by linarith [hj.2, hh.1]
      have hleft : k - j < 1 := by exact_mod_cast hlt
      have hright : j - k < 1 := by exact_mod_cast hgt
      omega
    exact Subtype.ext (hk.symm.trans (by rw [hkj]))

def cuspPoincareSeed (m : ℤ) (V : ℝ → ℂ) (z : ℍ) : ℂ :=
  V z.im * fourier m (z.re : UnitAddCircle)

theorem cuspPoincareSeed_invariant (N : ℕ) (m : ℤ) (V : ℝ → ℂ) (h : gamma0Infinity N) (z : ℍ) :
    cuspPoincareSeed m V (h • z) = cuspPoincareSeed m V z := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h.property
  change cuspPoincareSeed m V ((h : Gamma0Perm N) • z) = _
  rw [← hk, gamma0Translation_zpow_smul]
  unfold cuspPoincareSeed
  rw [ModularGroup.im_T_zpow_smul, ModularGroup.re_T_zpow_smul]
  congr 2
  rw [AddCircle.coe_add]
  simp

def cuspPoincareSeries (N : ℕ) (m : ℤ) (V : ℝ → ℂ) (z : ℍ) : ℂ :=
  ∑' i : Quotient (QuotientGroup.rightRel (gamma0Infinity N)),
    cuspPoincareSeed m V (rightCosetRep (gamma0Infinity N) i • z)

theorem cuspPoincareSeries_invariant (N : ℕ) (m : ℤ) (V : ℝ → ℂ) (g : Gamma0Perm N) (z : ℍ) :
    cuspPoincareSeries N m V (g • z) = cuspPoincareSeries N m V z :=
  poincare_series_invariant _ _ (cuspPoincareSeed_invariant N m V) g z

 
 
theorem cuspPoincareSeries_unfold (N : ℕ) (m : ℤ) (V : ℝ → ℂ) (f : ℍ → ℂ)
    (hf : ∀ (g : Gamma0Perm N) z, f (g • z) = f z)
    (hint : IntegrableOn (fun z => cuspPoincareSeed m V z * star (f z)) cuspStrip volume) :
    (∫ z in gamma0FundamentalDomain N, cuspPoincareSeries N m V z * star (f z)) =
      ∫ z in cuspStrip, cuspPoincareSeed m V z * star (f z) :=
  poincare_unfold (gamma0_isFundamentalDomain N) (gamma0Infinity N) (gamma0Infinity_isFundamentalDomain N)
    _ (rightCosetRep_bijective _) _ f (cuspPoincareSeed_invariant N m V) hf hint

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspStripIntegral

-/
section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Pointwise UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

def upperCoordinates (z : ℍ) : ℝ × ℝ := (z.re, z.im)

def upperFromCoordinates (p : ℝ × ℝ) : ℍ := UpperHalfPlane.ofComplex ⟨p.1, p.2⟩

@[simp] theorem upperFromCoordinates_upperCoordinates (z : ℍ) :
    upperFromCoordinates (upperCoordinates z) = z := UpperHalfPlane.ofComplex_apply z

private theorem measurableEmbedding_upperCoordinates : MeasurableEmbedding upperCoordinates :=
  Complex.measurableEquivRealProd.measurableEmbedding.comp UpperHalfPlane.measurableEmbedding_coe

theorem measurable_upperFromCoordinates : Measurable upperFromCoordinates := by
  classical
  apply measurableEmbedding_upperCoordinates.measurable_comp_iff.mp
  let S : Set (ℝ × ℝ) := Prod.snd ⁻¹' Ioi (0 : ℝ)
  have hS : MeasurableSet S := measurable_snd measurableSet_Ioi
  have h : upperCoordinates ∘ upperFromCoordinates =
      S.piecewise id (fun _ => upperCoordinates (upperFromCoordinates (0, 0))) := by
    funext p
    by_cases hp : 0 < p.2
    · have hpS : p ∈ S := hp
      rw [Function.comp_apply, Set.piecewise_eq_of_mem S _ _ hpS, id_eq, upperFromCoordinates,
        UpperHalfPlane.ofComplex_apply_of_im_pos hp]
      rfl
    · have hpS : p ∉ S := hp
      rw [Function.comp_apply, Set.piecewise_eq_of_notMem S _ _ hpS]
      exact congrArg upperCoordinates
        (UpperHalfPlane.ofComplex_apply_eq_of_im_nonpos (not_lt.mp hp) (by norm_num : (⟨0, 0⟩ : ℂ).im ≤ 0))
  rw [h]
  exact measurable_id.piecewise hS measurable_const

private theorem areaCoordinateMap (S : Set ℍ) :
    MeasurePreserving upperCoordinates (((volume : Measure ℂ).comap UpperHalfPlane.coe).restrict S)
      ((volume : Measure (ℝ × ℝ)).restrict (upperCoordinates '' S)) := by
  have hco : MeasurePreserving UpperHalfPlane.coe ((volume : Measure ℂ).comap UpperHalfPlane.coe)
      ((volume : Measure ℂ).restrict (range UpperHalfPlane.coe)) :=
    ⟨UpperHalfPlane.measurable_coe, UpperHalfPlane.measurableEmbedding_coe.map_comap _⟩
  have h₁ := hco.restrict_image_emb UpperHalfPlane.measurableEmbedding_coe S
  rw [Measure.restrict_restrict' (UpperHalfPlane.measurableEmbedding_coe.measurableSet_range),
    inter_eq_self_of_subset_left (image_subset_range _ _)] at h₁
  have h₂ := Complex.volume_preserving_equiv_real_prod.restrict_image_emb
    Complex.measurableEquivRealProd.measurableEmbedding (UpperHalfPlane.coe '' S)
  have h := h₂.comp h₁
  rwa [image_image] at h

private def areaDensity (z : ℍ) : ℝ≥0 := (1 / NNReal.mk z.im z.im_pos.le) ^ 2

def coordinateIntegrand (F : ℍ → ℂ) (p : ℝ × ℝ) : ℂ := (p.2 ^ 2)⁻¹ • F (upperFromCoordinates p)

private theorem coordinateIntegrand_comp (F : ℍ → ℂ) (z : ℍ) :
    coordinateIntegrand F (upperCoordinates z) = areaDensity z • F z := by
  change (z.im ^ 2)⁻¹ • F (upperFromCoordinates (upperCoordinates z)) = (↑(areaDensity z) : ℝ) • F z
  rw [upperFromCoordinates_upperCoordinates]
  congr 1
  simp [areaDensity, one_div, inv_pow]

private theorem measurable_areaDensity : Measurable areaDensity := by
  unfold areaDensity
  have hm : Measurable (fun z : ℍ => (⟨z.im, z.im_pos.le⟩ : ℝ≥0)) :=
    UpperHalfPlane.continuous_im.measurable.subtype_mk
  fun_prop

  
theorem hyperbolic_integral_im_sq_smul (G : ℂ → ℂ) (hG : ∀ x : ℂ, x.im ≤ 0 → G x = 0) :
    (∫ z : ℍ, z.im ^ 2 • G (z : ℂ)) = ∫ x : ℂ, G x := by
  rw [UpperHalfPlane.volume_def]
  change (∫ z : ℍ, z.im ^ 2 • G (z : ℂ) ∂((volume : Measure ℂ).comap UpperHalfPlane.coe).withDensity
      (fun z => (areaDensity z : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul measurable_areaDensity]
  have hco : MeasurePreserving UpperHalfPlane.coe ((volume : Measure ℂ).comap UpperHalfPlane.coe)
      ((volume : Measure ℂ).restrict (range UpperHalfPlane.coe)) :=
    ⟨UpperHalfPlane.measurable_coe, UpperHalfPlane.measurableEmbedding_coe.map_comap _⟩
  calc
    _ = ∫ z : ℍ, G (z : ℂ) ∂(volume : Measure ℂ).comap UpperHalfPlane.coe := by
      apply integral_congr_ae (Eventually.of_forall fun z => ?_)
      change (↑(areaDensity z) : ℝ) • (z.im ^ 2 • G (z : ℂ)) = G (z : ℂ)
      rw [smul_smul, show (↑(areaDensity z) : ℝ) = (z.im ^ 2)⁻¹ by simp [areaDensity, one_div, inv_pow],
        inv_mul_cancel₀ (pow_ne_zero _ z.im_pos.ne'), one_smul]
    _ = ∫ x in range UpperHalfPlane.coe, G x := hco.integral_comp UpperHalfPlane.measurableEmbedding_coe G
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      hG x (le_of_not_gt fun h => hx ⟨⟨x, h⟩, rfl⟩)

theorem integrableOn_hyperbolic_iff {S : Set ℍ} (hS : MeasurableSet S) (F : ℍ → ℂ) :
    IntegrableOn F S volume ↔ IntegrableOn (coordinateIntegrand F) (upperCoordinates '' S) volume := by
  change Integrable F ((volume : Measure ℍ).restrict S) ↔ _
  rw [UpperHalfPlane.volume_def, restrict_withDensity hS]
  change Integrable F ((((volume : Measure ℂ).comap UpperHalfPlane.coe).restrict S).withDensity
      (fun z => (areaDensity z : ℝ≥0∞))) ↔ _
  rw [integrable_withDensity_iff_integrable_smul measurable_areaDensity]
  have h := (areaCoordinateMap S).integrable_comp_emb measurableEmbedding_upperCoordinates (g := coordinateIntegrand F)
  simpa only [Function.comp_def, coordinateIntegrand_comp, IntegrableOn] using h

theorem hyperbolic_setIntegral_coordinates {S : Set ℍ} (hS : MeasurableSet S) (F : ℍ → ℂ) :
    (∫ z in S, F z) = ∫ p in upperCoordinates '' S, coordinateIntegrand F p := by
  rw [UpperHalfPlane.volume_def, restrict_withDensity hS]
  change (∫ z, F z ∂(((volume : Measure ℂ).comap UpperHalfPlane.coe).restrict S).withDensity
      (fun z => (areaDensity z : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul measurable_areaDensity]
  rw [← (areaCoordinateMap S).map_eq, measurableEmbedding_upperCoordinates.integral_map]
  simp only [coordinateIntegrand_comp]

theorem hyperbolic_setLIntegral_coordinates {S : Set ℍ} (hS : MeasurableSet S)
    (F : ℍ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z in S, F z) = ∫⁻ p in upperCoordinates '' S,
      ENNReal.ofReal ((p.2 ^ 2)⁻¹) * F (upperFromCoordinates p) := by
  rw [UpperHalfPlane.volume_def, restrict_withDensity hS]
  change (∫⁻ z, F z ∂(((volume : Measure ℂ).comap UpperHalfPlane.coe).restrict S).withDensity
      (fun z => (areaDensity z : ℝ≥0∞))) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ measurable_areaDensity.coe_nnreal_ennreal hF,
    ← (areaCoordinateMap S).map_eq, measurableEmbedding_upperCoordinates.lintegral_map]
  apply lintegral_congr
  intro z
  rw [upperFromCoordinates_upperCoordinates]
  change (areaDensity z : ℝ≥0∞) * F z = ENNReal.ofReal (z.im ^ 2)⁻¹ * F z
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 2
  simp [areaDensity, one_div, inv_pow]

private theorem upperCoordinates_horizontalStrip (D : Set ℝ) :
    upperCoordinates '' (UpperHalfPlane.re ⁻¹' D) = D ×ˢ Ioi (0 : ℝ) := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, z.im_pos⟩
  · rintro ⟨hx, hy⟩
    exact ⟨⟨⟨p.1, p.2⟩, hy⟩, hx, rfl⟩

theorem quasiMeasurePreserving_upperHalfPlane_im :
    QuasiMeasurePreserving UpperHalfPlane.im volume (volume.restrict (Ioi (0 : ℝ))) := by
  have hR := areaCoordinateMap (univ : Set ℍ)
  rw [Measure.restrict_univ, ← preimage_univ (f := UpperHalfPlane.re), upperCoordinates_horizontalStrip,
    Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hR
  have hQ : QuasiMeasurePreserving UpperHalfPlane.im ((volume : Measure ℂ).comap UpperHalfPlane.coe)
      (volume.restrict (Ioi (0 : ℝ))) := Measure.quasiMeasurePreserving_snd.comp hR.quasiMeasurePreserving
  rw [UpperHalfPlane.volume_def]
  exact hQ.mono (withDensity_absolutelyContinuous _ _) Measure.AbsolutelyContinuous.rfl

theorem horizontalStrip_setIntegral {D : Set ℝ} (hD : MeasurableSet D) (F : ℍ → ℂ)
    (hF : IntegrableOn F (UpperHalfPlane.re ⁻¹' D) volume) :
    (∫ z in UpperHalfPlane.re ⁻¹' D, F z) =
      ∫ y in Ioi (0 : ℝ), (y ^ 2)⁻¹ • ∫ x in D, F (upperFromCoordinates (x, y)) := by
  have hs : MeasurableSet (UpperHalfPlane.re ⁻¹' D) := UpperHalfPlane.continuous_re.measurable hD
  have hInt := (integrableOn_hyperbolic_iff hs F).mp hF
  rw [hyperbolic_setIntegral_coordinates hs F, upperCoordinates_horizontalStrip]
  rw [upperCoordinates_horizontalStrip] at hInt
  change Integrable _ ((volume : Measure (ℝ × ℝ)).restrict _) at hInt
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hInt ⊢
  rw [integral_prod_symm _ hInt]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  exact integral_smul _ _

theorem cuspStrip_setIntegral (F : ℍ → ℂ) (hF : IntegrableOn F cuspStrip volume) :
    (∫ z in cuspStrip, F z) =
      ∫ y in Ioi (0 : ℝ), (y ^ 2)⁻¹ • ∫ x in Ico (0 : ℝ) 1, F (upperFromCoordinates (x, y)) :=
  horizontalStrip_setIntegral measurableSet_Ico F hF

theorem hyperbolic_integral_horizontal (F : ℍ → ℂ) (hF : Integrable F) :
    (∫ z : ℍ, F z) = ∫ y in Ioi (0 : ℝ), (y ^ 2)⁻¹ • ∫ x : ℝ, F (upperFromCoordinates (x, y)) := by
  have h : IntegrableOn F (UpperHalfPlane.re ⁻¹' (univ : Set ℝ)) volume := by simpa using hF
  simpa using horizontalStrip_setIntegral MeasurableSet.univ F h

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassPoincareMobius

-/
section
open Complex Matrix
open scoped MatrixGroups UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass

theorem modular_denominator (g : SL(2, ℤ)) (z : ℍ) :
    UpperHalfPlane.denom (g : GL (Fin 2) ℝ) z = (g 1 0 : ℂ) * z + (g 1 1 : ℂ) := by
  simp [UpperHalfPlane.denom, SpecialLinearGroup.toGL]

private theorem modular_numerator (g : SL(2, ℤ)) (z : ℍ) :
    UpperHalfPlane.num (g : GL (Fin 2) ℝ) z = (g 0 0 : ℂ) * z + (g 0 1 : ℂ) := by
  simp [UpperHalfPlane.num, SpecialLinearGroup.toGL]

theorem coe_sl_smul_eq_shifted_inverse (g : SL(2, ℤ)) (z : ℍ) (hc : g 1 0 ≠ 0) :
    ((g • z : ℍ) : ℂ) = (g 0 0 : ℂ) / (g 1 0 : ℂ) -
      ((g 1 0 : ℂ) ^ 2 * ((z : ℂ) + (g 1 1 : ℂ) / (g 1 0 : ℂ)))⁻¹ := by
  have hc' : (g 1 0 : ℂ) ≠ 0 := by exact_mod_cast hc
  have hdet : (g 0 0 : ℂ) * (g 1 1 : ℂ) - (g 0 1 : ℂ) * (g 1 0 : ℂ) = 1 := by
    exact_mod_cast (show g 0 0 * g 1 1 - g 0 1 * g 1 0 = (1 : ℤ) from
      (Matrix.det_fin_two g.val).symm.trans g.property)
  have hD : (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
    rw [← modular_denominator g z]
    exact UpperHalfPlane.denom_ne_zero _ _
  rw [ModularGroup.sl_moeb, UpperHalfPlane.coe_smul_of_det_pos (by simp), modular_numerator, modular_denominator]
  have hshift : (g 1 0 : ℂ) ^ 2 * ((z : ℂ) + (g 1 1 : ℂ) / (g 1 0 : ℂ)) =
      (g 1 0 : ℂ) * ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) := by field_simp
  rw [hshift]
  let D : ℂ := (g 1 0 : ℂ) * z + (g 1 1 : ℂ)
  apply (div_eq_iff hD).mpr
  calc
    _ = ((g 0 0 : ℂ) * D - 1) / (g 1 0 : ℂ) := by
      apply (eq_div_iff hc').mpr
      dsimp only [D]
      linear_combination -hdet
    _ = _ := by
      have hDD : D ≠ 0 := hD
      have hi : ((g 1 0 : ℂ) * D)⁻¹ * D = 1 / (g 1 0 : ℂ) := by field_simp [hc', hDD]
      rw [sub_mul, hi, div_mul_eq_mul_div, ← sub_div]

 
 
theorem sl_smul_cusp_coordinates (g : SL(2, ℤ)) (z : ℍ) (hc : g 1 0 ≠ 0) :
    let u : ℝ := z.re + (g 1 1 : ℝ) / (g 1 0 : ℝ)
    let D := (g 1 0 : ℝ) ^ 2 * (u ^ 2 + z.im ^ 2)
    (g • z).re = (g 0 0 : ℝ) / (g 1 0 : ℝ) - u / D ∧ (g • z).im = z.im / D := by
  let A : ℂ := (g 0 0 : ℂ) / (g 1 0 : ℂ)
  let u : ℝ := z.re + (g 1 1 : ℝ) / (g 1 0 : ℝ)
  have hU : (z : ℂ) + (g 1 1 : ℂ) / (g 1 0 : ℂ) = (⟨u, z.im⟩ : ℂ) := by
    have h := (Complex.ofReal_div (g 1 1 : ℝ) (g 1 0 : ℝ))
    simp only [Complex.ofReal_intCast] at h
    rw [← h]
    apply Complex.ext <;> simp [u]
  have hA : A = ((g 0 0 : ℝ) / (g 1 0 : ℝ) : ℝ) := by simp [A, Complex.ofReal_div]
  have hInv : ((((g 1 0 : ℂ) ^ 2 * (⟨u, z.im⟩ : ℂ)))⁻¹) =
      (⟨u / ((g 1 0 : ℝ) ^ 2 * (u ^ 2 + z.im ^ 2)),
        -z.im / ((g 1 0 : ℝ) ^ 2 * (u ^ 2 + z.im ^ 2))⟩ : ℂ) := by
    rw [dyadicClosureGlobalMulInvRev]
    have hcast : (g 1 0 : ℂ) ^ 2 = ((g 1 0 : ℝ) ^ 2 : ℝ) := by simp
    rw [hcast, ← Complex.ofReal_inv]
    apply Complex.ext <;>
      simp only [Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add,
        div_eq_mul_inv, dyadicClosureGlobalMulInvRev, pow_two] <;> ring
  have hMob := coe_sl_smul_eq_shifted_inverse g z hc
  change ((g • z : ℍ) : ℂ) = A - _ at hMob
  rw [hA, hU, hInv] at hMob
  constructor
  · exact congrArg Complex.re hMob
  · change (↑(g • z : ℍ) : ℂ).im = z.im / ((g 1 0 : ℝ) ^ 2 * (u ^ 2 + z.im ^ 2))
    simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_div, neg_neg] using congrArg Complex.im hMob

end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspidalCore

-/
section
open Set MeasureTheory Filter
open scoped ENNReal MatrixGroups Pointwise UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

instance (N : ℕ) [NeZero N] : (Gamma0Perm N).FiniteIndex := by
  apply Subgroup.finiteIndex_iff.mpr
  have hdiv := (CongruenceSubgroup.Gamma0 N).index_map_dvd
    (show Function.Surjective modularPermHom from modularPerm_surjective)
  exact ne_zero_of_dvd_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := CongruenceSubgroup.Gamma0 N)) hdiv

instance (N : ℕ) [NeZero N] : Finite (Quotient (QuotientGroup.rightRel (Gamma0Perm N))) := by
  exact Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel (Gamma0Perm N)).symm

private theorem modular_fd_im_lower {z : ℍ} (hz : z ∈ ModularGroup.fd) : (1 / 2 : ℝ) ≤ z.im := by
  have hRe : |z.re| ≤ 1 / 2 := hz.2
  have hSq := hz.1
  change 1 ≤ Complex.normSq (z : ℂ) at hSq
  rw [Complex.normSq_apply] at hSq
  by_contra! hy
  have hReSq := pow_le_pow_left₀ (abs_nonneg z.re) hRe 2
  have hImSq := pow_le_pow_left₀ z.im_pos.le hy.le 2
  rw [sq_abs] at hReSq
  change 1 ≤ z.re * z.re + z.im * z.im at hSq
  nlinarith only [hSq, hReSq, hImSq]

theorem modular_truncated_isCompact (Y : ℝ) :
    IsCompact (ModularGroup.fd ∩ UpperHalfPlane.im ⁻¹' Iic Y) := by
  let R := Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc (1 / 2 : ℝ) Y
  let K := Complex.equivRealProdCLM.symm '' R
  let A := {z : ℂ | 1 ≤ Complex.normSq z}
  have hA : IsClosed A := isClosed_le continuous_const Complex.continuous_normSq
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  rw [UpperHalfPlane.isEmbedding_coe.isCompact_iff]
  have hImage : (fun z : ℍ => (z : ℂ)) '' (ModularGroup.fd ∩ UpperHalfPlane.im ⁻¹' Iic Y) = K ∩ A := by
    ext w
    constructor
    · rintro ⟨z, ⟨hz, hY⟩, rfl⟩
      refine ⟨⟨(z.re, z.im), ⟨abs_le.mp hz.2, modular_fd_im_lower hz, hY⟩, ?_⟩, hz.1⟩
      exact Complex.ext (by rfl) (by rfl)
    · rintro ⟨⟨p, ⟨hp, hy⟩, rfl⟩, hw⟩
      let w : ℂ := Complex.equivRealProdCLM.symm p
      have hIm : w.im = p.2 := rfl
      have hz : 0 < w.im := by rw [hIm]; exact (by norm_num : (0 : ℝ) < 1 / 2).trans_le hy.1
      exact ⟨⟨w, hz⟩, ⟨⟨hw, abs_le.mpr hp⟩, hy.2⟩, rfl⟩
  rw [hImage]
  exact hK.inter_right hA

def gamma0TruncatedCore (N : ℕ) (Y : ℝ) : Set ℍ :=
  ⋃ i, rightCosetRep (Gamma0Perm N) i • (ModularGroup.fd ∩ UpperHalfPlane.im ⁻¹' Iic Y)

theorem gamma0TruncatedCore_isCompact (N : ℕ) [NeZero N] (Y : ℝ) :
    IsCompact (gamma0TruncatedCore N Y) := by
  unfold gamma0TruncatedCore
  apply isCompact_iUnion
  intro i
  obtain ⟨g, hg⟩ := modularPerm_surjective (rightCosetRep (Gamma0Perm N) i)
  rw [← hg]
  exact (modular_truncated_isCompact Y).image (by
    simp only [modularPerm_smul, ModularGroup.sl_moeb]
    exact continuous_const_smul _)

theorem gamma0FundamentalDomain_subset_core_union_cusps (N : ℕ) (Y : ℝ) :
    gamma0FundamentalDomain N ⊆ gamma0TruncatedCore N Y ∪
      (⋃ i, rightCosetRep (Gamma0Perm N) i • (UpperHalfPlane.re ⁻¹' Ioc (-(1 / 2)) (1 / 2) ∩
        UpperHalfPlane.im ⁻¹' Ioi Y)) := by
  intro z hz
  obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.mp hz
  have hwfd : w ∈ ModularGroup.fd := ⟨hw.1.le, hw.2.le⟩
  by_cases h : w.im ≤ Y
  · exact Or.inl (mem_iUnion.mpr ⟨i, w, ⟨hwfd, h⟩, rfl⟩)
  · have hx : -(1 / 2 : ℝ) < w.re ∧ w.re ≤ 1 / 2 := by
      obtain ⟨hl, hr⟩ := abs_lt.mp hw.2
      exact ⟨hl, hr.le⟩
    exact Or.inr (mem_iUnion.mpr ⟨i, w, ⟨hx, lt_of_not_ge h⟩, rfl⟩)

instance : ProperlyDiscontinuousSMul ModularPermGroup ℍ := by
  rw [properlyDiscontinuousSMul_iff]
  intro K L hK hL
  let F (g : 𝒮ℒ) := modularPerm (Classical.choose g.property)
  have hF (g : 𝒮ℒ) (z : ℍ) : F g • z = g • z := by
    dsimp only [F]
    rw [modularPerm_smul, ModularGroup.sl_moeb]
    change (Matrix.SpecialLinearGroup.mapGL ℝ (Classical.choose g.property)) • z = (g : GL (Fin 2) ℝ) • z
    rw [Classical.choose_spec g.property]
  have hSurj : Function.Surjective F := by
    intro γ
    obtain ⟨g, rfl⟩ := modularPerm_surjective γ
    let A : 𝒮ℒ := ⟨(g : GL (Fin 2) ℝ), g, rfl⟩
    refine ⟨A, Subtype.ext (Equiv.ext fun z => ?_)⟩
    change F A • z = g • z
    rw [hF, ModularGroup.sl_moeb]
    rfl
  have h := (properlyDiscontinuousSMul_iff.mp (inferInstance : ProperlyDiscontinuousSMul 𝒮ℒ ℍ)) hK hL
  apply (h.image F).subset
  rintro γ hγ
  obtain ⟨g, rfl⟩ := hSurj γ
  have hset : F g • K = g • K := by
    change (fun z : ℍ => F g • z) '' K = (fun z : ℍ => g • z) '' K
    simp_rw [hF]
  refine ⟨g, ?_, rfl⟩
  change (g • K ∩ L).Nonempty
  rwa [← hset]

private theorem modular_height_le_max (g : SL(2, ℤ)) (z : ℍ) :
    (g • z).im ≤ max z.im (1 / z.im) := by
  rw [ModularGroup.im_smul_eq_div_normSq, modular_denominator]
  by_cases hc : g 1 0 = 0
  · have hd : g 1 1 ≠ 0 := by
      intro h
      have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = (1 : ℤ) :=
        (Matrix.det_fin_two g.val).symm.trans g.property
      simp [hc, h] at hdet
    have hD : (1 : ℝ) ≤ (g 1 1 : ℝ) ^ 2 := by
      exact_mod_cast (one_le_sq_iff_one_le_abs _).mpr (Int.one_le_abs hd)
    have hnorm : Complex.normSq ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) = (g 1 1 : ℝ) ^ 2 := by
      simp [hc, Complex.normSq_apply, pow_two]
    rw [hnorm]
    exact (div_le_self z.im_pos.le hD).trans (le_max_left _ _)
  · have hC : (1 : ℝ) ≤ (g 1 0 : ℝ) ^ 2 := by
      exact_mod_cast (one_le_sq_iff_one_le_abs _).mpr (Int.one_le_abs hc)
    have hnorm : Complex.normSq ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) =
        ((g 1 0 : ℝ) * z.re + (g 1 1 : ℝ)) ^ 2 + (g 1 0 : ℝ) ^ 2 * z.im ^ 2 := by
      simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
      ring
    have hD : z.im ^ 2 ≤ Complex.normSq ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) := by
      rw [hnorm]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hC) (sq_nonneg z.im),
        sq_nonneg ((g 1 0 : ℝ) * z.re + (g 1 1 : ℝ))]
    have hDiv := div_le_div_of_nonneg_left z.im_pos.le (sq_pos_of_pos z.im_pos) hD
    exact hDiv.trans (by rw [show z.im / z.im ^ 2 = 1 / z.im by field_simp]; exact le_max_right _ _)

 
 
theorem modular_finite_fd_translates_inter {K : Set ℍ} (hK : IsCompact K) {a b : ℝ} (ha : 0 < a)
    (hIm : ∀ z ∈ K, z.im ∈ Icc a b) :
    {g : ModularPermGroup | (g • ModularGroup.fd ∩ K).Nonempty}.Finite := by
  let Y := max b (1 / a)
  have h := (properlyDiscontinuousSMul_iff.mp (inferInstance : ProperlyDiscontinuousSMul ModularPermGroup ℍ))
    (modular_truncated_isCompact Y) hK
  apply h.subset
  rintro γ ⟨z, ⟨w, hw, hzw⟩, hz⟩
  obtain ⟨g, hg⟩ := modularPerm_surjective γ
  have hgw : g • w = z := by rw [← modularPerm_smul, hg]; exact hzw
  have hwIm : w.im ≤ Y := by
    have hgz : g⁻¹ • z = w := by rw [← hgw, inv_smul_smul]
    rw [← hgz]
    exact (modular_height_le_max g⁻¹ z).trans
      (max_le_max (hIm z hz).2 (one_div_le_one_div_of_le ha (hIm z hz).1))
  exact ⟨z, ⟨w, ⟨hw, hwIm⟩, hzw⟩, hz⟩

theorem gamma0_finite_domain_translates_inter (N : ℕ) [NeZero N] {K : Set ℍ} (hK : IsCompact K)
    {a b : ℝ} (ha : 0 < a) (hIm : ∀ z ∈ K, z.im ∈ Icc a b) :
    {g : Gamma0Perm N | (g • gamma0FundamentalDomain N ∩ K).Nonempty}.Finite := by
  let T := {g : ModularPermGroup | (g • ModularGroup.fd ∩ K).Nonempty}
  let R := Set.range (rightCosetRep (Gamma0Perm N))
  have hT : T.Finite := modular_finite_fd_translates_inter hK ha hIm
  have hR : R.Finite := Set.finite_range _
  refine ((hT.mul hR.inv).preimage Subtype.val_injective.injOn).subset ?_
  rintro γ ⟨z, ⟨v, hv, hγv⟩, hz⟩
  obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.mp hv
  let r := rightCosetRep (Gamma0Perm N) i
  have hMult : (γ.val * r) ∈ T := by
    refine ⟨z, ⟨w, ⟨hw.1.le, hw.2.le⟩, ?_⟩, hz⟩
    change (γ.val * r) • w = z
    rw [mul_smul]
    exact hγv
  have hr : r ∈ R := ⟨i, rfl⟩
  have hrInv : r⁻¹ ∈ R⁻¹ := by simpa only [Set.mem_inv, inv_inv] using hr
  exact ⟨γ.val * r, hMult, r⁻¹, hrInv, by group⟩

theorem gamma0_compact_chart_ae_covered (N : ℕ) [NeZero N] {K : Set ℍ} (hK : IsCompact K)
    {a b : ℝ} (ha : 0 < a) (hIm : ∀ z ∈ K, z.im ∈ Icc a b) :
    ∃ T : Finset (Gamma0Perm N), ∀ᵐ z ∂((volume : Measure ℍ).restrict K),
      ∃ g ∈ T, z ∈ g • gamma0FundamentalDomain N := by
  classical
  let T := (gamma0_finite_domain_translates_inter N hK ha hIm).toFinset
  refine ⟨T, ?_⟩
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℍ)) hK.measurableSet,
    ae_restrict_of_ae (gamma0_isFundamentalDomain N).ae_covers] with z hz ⟨g, hg⟩
  have hz' : z ∈ g⁻¹ • gamma0FundamentalDomain N := ⟨g • z, hg, inv_smul_smul _ _⟩
  refine ⟨g⁻¹, ?_, hz'⟩
  simp only [T, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨z, hz', hz⟩

 
 
theorem gamma0_compact_chart_lintegral_le (N : ℕ) [NeZero N] {K : Set ℍ} (hK : IsCompact K)
    {a b : ℝ} (ha : 0 < a) (hIm : ∀ z ∈ K, z.im ∈ Icc a b) :
    ∃ J : ℕ, ∀ F : ℍ → ℝ≥0∞, (∀ (g : Gamma0Perm N) (z : ℍ), F (g • z) = F z) →
      (∫⁻ z in K, F z) ≤ (J : ℝ≥0∞) * ∫⁻ z in gamma0FundamentalDomain N, F z := by
  classical
  obtain ⟨T, hT⟩ := gamma0_compact_chart_ae_covered N hK ha hIm
  let D := gamma0FundamentalDomain N
  let U := ⋃ g : T, (g.val : Gamma0Perm N) • D
  refine ⟨T.card, fun F hF => ?_⟩
  have hSub : K ≤ᵐ[(volume : Measure ℍ)] U := by
    apply (ae_restrict_iff' hK.measurableSet).mp
    exact hT.mono fun z ⟨g, hg, hz⟩ => mem_iUnion.mpr ⟨⟨g, hg⟩, hz⟩
  have hEq (g : Gamma0Perm N) :
      (∫⁻ z in g • D, F z) = ∫⁻ z in D, F z := by
    have hE : MeasurableEmbedding (fun z : ℍ => g • z) := (MeasurableEquiv.smul g).measurableEmbedding
    have hMP : MeasurePreserving (fun z : ℍ => g • z) (volume.restrict D)
        ((volume : Measure ℍ).restrict (g • D)) :=
      (measurePreserving_smul g volume).restrict_image_emb hE D
    rw [← hMP.map_eq, hE.lintegral_map]
    simp_rw [hF]
  calc
    _ ≤ ∫⁻ z in U, F z := lintegral_mono' (Measure.restrict_mono_ae hSub) le_rfl
    _ ≤ ∑' g : T, ∫⁻ z in g.val • D, F z := lintegral_iUnion_le _ _
    _ = _ := by
      simp only [hEq, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, D,
        nsmul_eq_mul]

 
 
theorem gamma0_pullback_invariant_T_pow (N : ℕ) (g : SL(2, ℤ)) {E : Type*}
    {f : ℍ → E} (hf : ∀ (h : Gamma0Perm N) (z : ℍ), f (h • z) = f z) (z : ℍ) :
    f (g • (ModularGroup.T ^ (N : ℤ) • z)) = f (g • z) := by
  let t := ModularGroup.T ^ (N : ℤ)
  have hT : t ∈ CongruenceSubgroup.Gamma N := by
    have hMat : t.val = !![1, (N : ℤ); 0, 1] := ModularGroup.coe_T_zpow (N : ℤ)
    rw [CongruenceSubgroup.Gamma_mem]
    rw [hMat]
    simp
  have hΓ : g * t * g⁻¹ ∈ CongruenceSubgroup.Gamma N := by
    rw [CongruenceSubgroup.Gamma_mem'] at hT ⊢
    rw [map_mul, map_mul, hT, mul_one, map_inv, mul_inv_cancel]
  have hΓ₀ : g * t * g⁻¹ ∈ CongruenceSubgroup.Gamma0 N :=
    CongruenceSubgroup.Gamma0_mem.mpr (CongruenceSubgroup.Gamma_mem.mp hΓ).2.2.1
  let h : Gamma0Perm N := ⟨modularPerm (g * t * g⁻¹), g * t * g⁻¹, hΓ₀, rfl⟩
  have hh : (h : ModularPermGroup) • (g • z) = g • (t • z) := by
    change modularPerm (g * t * g⁻¹) • (g • z) = _
    rw [modularPerm_smul, mul_smul, inv_smul_smul, mul_smul]
  exact hh ▸ hf h (g • z)

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspRadialSmoothing

-/
section
open MeasureTheory Set
open scoped ENNReal MatrixGroups NNReal Topology UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

def cuspRadialSmoothing (k : ℝ → ℂ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  ∫ w : ℍ, k (cuspRadialArgument z.re z.im w.re w.im) * f w

theorem cuspRadialArgument_eq_cosh_dist (z w : ℍ) :
    cuspRadialArgument z.re z.im w.re w.im = Real.cosh (dist z w) := by
  rw [UpperHalfPlane.cosh_dist, cuspRadialArgument_eq_normSq, Complex.normSq_eq_norm_sq, dist_eq_norm]

theorem cuspRadialArgument_modular_invariant (g : ModularPermGroup) (z w : ℍ) :
    cuspRadialArgument (g • z).re (g • z).im (g • w).re (g • w).im =
      cuspRadialArgument z.re z.im w.re w.im := by
  obtain ⟨a, rfl⟩ := modularPerm_surjective g
  simp only [modularPerm_smul, ModularGroup.sl_moeb]
  apply cuspRadialArgument_smul
  simp

theorem cuspRadialSmoothing_comp_modular (k : ℝ → ℂ) (f : ℍ → ℂ) (g : ModularPermGroup) (z : ℍ) :
    cuspRadialSmoothing k f (g • z) = cuspRadialSmoothing k (fun w => f (g • w)) z := by
  unfold cuspRadialSmoothing
  let F (w : ℍ) := k (cuspRadialArgument (g • z).re (g • z).im w.re w.im) * f w
  change (∫ w : ℍ, F w) = _
  rw [← integral_smul_eq_self F (g := g)]
  apply integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  change k (cuspRadialArgument (g • z).re (g • z).im (g • w).re (g • w).im) * f (g • w) = _
  rw [cuspRadialArgument_modular_invariant g z w]

  
theorem cuspRadialSmoothing_invariant (N : ℕ) (k : ℝ → ℂ) (f : ℍ → ℂ)
    (hf : ∀ (g : Gamma0Perm N) z, f (g • z) = f z) (g : Gamma0Perm N) (z : ℍ) :
    cuspRadialSmoothing k f (g • z) = cuspRadialSmoothing k f z := by
  have h : (fun w : ℍ => f (g.val • w)) = f := funext (hf g)
  exact (cuspRadialSmoothing_comp_modular k f g.val z).trans (congrArg (fun F => cuspRadialSmoothing k F z) h)

  
theorem cuspRadialSmoothing_mass (k : ℝ → ℂ) (z : ℍ) :
    cuspRadialSmoothing k (fun _ => 1) z = cuspRadialSmoothing k (fun _ => 1) UpperHalfPlane.I := by
  let g : GL (Fin 2) ℝ := z.toSL2R
  have hdet : 0 < g.det.val := by simp [g]
  have hz : g • UpperHalfPlane.I = z := z.toSL2R_smul_I
  rw [← hz]
  unfold cuspRadialSmoothing
  let F (w : ℍ) := k (cuspRadialArgument (g • UpperHalfPlane.I).re (g • UpperHalfPlane.I).im w.re w.im) * 1
  change (∫ w : ℍ, F w) = _
  rw [← integral_smul_eq_self F (g := g)]
  apply integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  change k (cuspRadialArgument (g • UpperHalfPlane.I).re (g • UpperHalfPlane.I).im (g • w).re (g • w).im) * 1 = _
  rw [cuspRadialArgument_smul g hdet UpperHalfPlane.I w]

theorem continuous_cuspRadialArgument_right (z : ℍ) :
    Continuous (fun w : ℍ => cuspRadialArgument z.re z.im w.re w.im) := by
  unfold cuspRadialArgument
  exact (by fun_prop : Continuous (fun w : ℍ => (z.re - w.re) ^ 2 + z.im ^ 2 + w.im ^ 2)).div
    (by fun_prop) (fun w => (mul_pos (mul_pos (by norm_num) z.im_pos) w.im_pos).ne')

theorem isCompact_cuspRadialSublevel (z : ℍ) {R : ℝ} (hR : 1 ≤ R) :
    IsCompact {w : ℍ | cuspRadialArgument z.re z.im w.re w.im ≤ R} := by
  let A := 2 * R * z.im
  let B := z.im / (2 * R)
  let D := Icc (z.re - A) (z.re + A) ×ˢ Icc B A
  let K : Set ℍ := {w | (w.re, w.im) ∈ D}
  have hB : 0 < B := div_pos z.im_pos (mul_pos (by norm_num) (zero_lt_one.trans_le hR))
  let F := upperFromCoordinates
  have hFD : ContinuousOn F D := by
    apply UpperHalfPlane.ofComplex.continuousOn.comp
      (show ContinuousOn (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) D from
        Complex.equivRealProdCLM.symm.continuous.continuousOn)
    intro p hp
    exact ⟨⟨⟨p.1, p.2⟩, hB.trans_le hp.2.1⟩, Set.mem_univ _, rfl⟩
  have hFK : F '' D = K := by
    ext w
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp₀ : 0 < p.2 := hB.trans_le hp.2.1
      change F p ∈ K
      rw [show F p = ⟨⟨p.1, p.2⟩, hp₀⟩ from
        UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨p.1, p.2⟩) hp₀]
      exact hp
    · intro hw
      exact ⟨upperCoordinates w, hw, upperFromCoordinates_upperCoordinates w⟩
  have hK : IsCompact K := hFK ▸ (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hFD
  refine hK.of_isClosed_subset (isClosed_le (continuous_cuspRadialArgument_right z) continuous_const) ?_
  intro w h
  have h' : cuspRadialArgument z.re z.im w.re w.im ≤ R := h
  obtain ⟨hMin, hMax, hWidth⟩ := cuspRadialArgument_sublevel_bounds z w hR h'
  change (w.re ∈ Icc (z.re - A) (z.re + A)) ∧ w.im ∈ Icc B A
  rw [abs_le] at hWidth
  exact ⟨⟨by dsimp [A]; linarith only [hWidth.2], by dsimp [A]; linarith only [hWidth.1]⟩, ⟨hMin, hMax⟩⟩

 
 
theorem integrable_cuspRadialSmoothing (k : ℝ → ℂ) (f : ℍ → ℂ) (hk : Continuous k)
    (hf : Continuous f) {R : ℝ} (hR : 1 ≤ R) (hCutoff : ∀ t > R, k t = 0) (z : ℍ) :
    Integrable (fun w : ℍ => k (cuspRadialArgument z.re z.im w.re w.im) * f w) := by
  let G (w : ℍ) := k (cuspRadialArgument z.re z.im w.re w.im) * f w
  have hG : Continuous G := (hk.comp (continuous_cuspRadialArgument_right z)).mul hf
  let K := {w : ℍ | cuspRadialArgument z.re z.im w.re w.im ≤ R}
  have hK : IsCompact K := isCompact_cuspRadialSublevel z hR
  have hSupp : Function.support G ⊆ K := by
    intro w hw
    change cuspRadialArgument z.re z.im w.re w.im ≤ R
    exact le_of_not_gt fun hlt => hw (by simp [G, hCutoff _ hlt])
  have hc : HasCompactSupport G := by
    exact hK.of_isClosed_subset isClosed_closure (closure_minimal hSupp hK.isClosed)
  exact hG.integrable_of_hasCompactSupport hc

 
 
theorem cuspRadialSmoothing_norm_sub_le (k : ℝ → ℝ) (f : ℍ → ℂ) (hk : Continuous k) (hf : Continuous f)
    (hNonneg : ∀ t, 0 ≤ k t) {r ε : ℝ} (hr : 0 ≤ r)
    (hCutoff : ∀ t > Real.cosh r, k t = 0)
    (hMass : cuspRadialSmoothing (fun t => (k t : ℂ)) (fun _ => 1) UpperHalfPlane.I = 1)
    (z : ℍ) (hOsc : ∀ w ∈ Metric.closedBall z r, ‖f w - f z‖ ≤ ε) :
    ‖cuspRadialSmoothing (fun t => (k t : ℂ)) f z - f z‖ ≤ ε := by
  let K (w : ℍ) := k (cuspRadialArgument z.re z.im w.re w.im)
  have hkC : Continuous (fun t => (k t : ℂ)) := Complex.continuous_ofReal.comp hk
  have hR : 1 ≤ Real.cosh r := Real.one_le_cosh r
  have hCut (t : ℝ) (ht : Real.cosh r < t) : (k t : ℂ) = 0 := by rw [hCutoff t ht, Complex.ofReal_zero]
  have hC : Integrable (fun w : ℍ => (K w : ℂ)) := by
    simpa only [K, mul_one] using integrable_cuspRadialSmoothing (fun t => (k t : ℂ)) (fun _ => 1)
      hkC continuous_const hR hCut z
  have hInt : Integrable K := by
    apply hC.norm.congr
    filter_upwards with w
    rw [Complex.norm_real, Real.norm_of_nonneg (hNonneg _)]
  have hF : Integrable (fun w : ℍ => (K w : ℂ) * f w) :=
    integrable_cuspRadialSmoothing (fun t => (k t : ℂ)) f hkC hf hR hCut z
  have hMassZ : (∫ w : ℍ, (K w : ℂ)) = 1 := by
    have h := (cuspRadialSmoothing_mass (fun t => (k t : ℂ)) z).trans hMass
    simpa only [cuspRadialSmoothing, K, mul_one] using h
  have hMassReal : (∫ w : ℍ, K w) = 1 := by
    have h : (∫ w : ℍ, (K w : ℂ)) = Complex.ofReal (∫ w : ℍ, K w) :=
      integral_ofReal (𝕜 := ℂ) (μ := volume) (f := K)
    exact Complex.ofReal_injective (h.symm.trans (hMassZ.trans Complex.ofReal_one.symm))
  have hSub : Integrable (fun w : ℍ => (K w : ℂ) * (f w - f z)) := by
    apply (hF.sub (hC.mul_const (f z))).congr
    filter_upwards with w
    exact (mul_sub (K w : ℂ) (f w) (f z)).symm
  have hBound (w : ℍ) : ‖(K w : ℂ) * (f w - f z)‖ ≤ K w * ε := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hNonneg _)]
    by_cases hw : dist w z ≤ r
    · exact mul_le_mul_of_nonneg_left (hOsc w hw) (hNonneg _)
    · have ht : Real.cosh r < cuspRadialArgument z.re z.im w.re w.im := by
        rw [cuspRadialArgument_eq_cosh_dist, dist_comm z w, Real.cosh_lt_cosh,
          abs_of_nonneg hr, abs_of_nonneg dist_nonneg]
        exact lt_of_not_ge hw
      simp [K, hCutoff _ ht]
  have hEq : (∫ w : ℍ, (K w : ℂ) * (f w - f z)) =
      cuspRadialSmoothing (fun t => (k t : ℂ)) f z - f z := by
    simp_rw [mul_sub]
    rw [integral_sub hF (hC.mul_const (f z)), integral_mul_const, hMassZ, one_mul]
    rfl
  rw [← hEq]
  calc
    _ ≤ ∫ w : ℍ, ‖(K w : ℂ) * (f w - f z)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ w : ℍ, K w * ε := integral_mono hSub.norm (hInt.mul_const ε) hBound
    _ = ε := by rw [integral_mul_const, hMassReal, one_mul]

 
 
theorem cuspRadialSmoothing_tendsto (k : ℕ → ℝ → ℝ) (f : ℍ → ℂ) (hf : Continuous f) {r : ℕ → ℝ}
    (hr : Filter.Tendsto r Filter.atTop (𝓝 0)) (hr₀ : ∀ j, 0 ≤ r j)
    (hk : ∀ j, Continuous (k j)) (hNonneg : ∀ j t, 0 ≤ k j t)
    (hCutoff : ∀ j t, Real.cosh (r j) < t → k j t = 0)
    (hMass : ∀ j, cuspRadialSmoothing (fun t => (k j t : ℂ)) (fun _ => 1) UpperHalfPlane.I = 1) (z : ℍ) :
    Filter.Tendsto (fun j => cuspRadialSmoothing (fun t => (k j t : ℂ)) f z) Filter.atTop (𝓝 (f z)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hOsc⟩ := Metric.continuousAt_iff.mp hf.continuousAt (ε / 2) (half_pos hε)
  filter_upwards [hr.eventually (Iio_mem_nhds hδ)] with j hj
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (cuspRadialSmoothing_norm_sub_le (k j) f (hk j) hf (hNonneg j)
    (hr₀ j) (hCutoff j) (hMass j) z ?_) (half_lt_self hε)
  intro w hw
  have h := hOsc (show dist w z < δ from hw.trans_lt hj)
  rw [dist_eq_norm] at h
  exact h.le

private theorem upperVolume_pos_open {U : Set ℍ} (hU : IsOpen U) (hU₀ : U.Nonempty) :
    0 < (volume : Measure ℍ) U := by
  let μ := (volume : Measure ℂ).comap ((↑) : ℍ → ℂ)
  let d (z : ℍ) : ℝ≥0∞ := ↑((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2)
  have hd : Measurable d := by
    unfold d
    have h : Measurable (fun z : ℍ => (⟨z.im, z.im_pos.le⟩ : ℝ≥0)) :=
      UpperHalfPlane.continuous_im.measurable.subtype_mk
    fun_prop
  have hd₀ : ∀ᵐ z ∂μ, d z ≠ 0 := Filter.Eventually.of_forall fun z => by
    have h : (NNReal.mk z.im z.im_pos.le : ℝ≥0) ≠ 0 := by
      intro h
      have h' : z.im = 0 := congrArg ((↑) : ℝ≥0 → ℝ) h
      exact z.im_pos.ne' h'
    exact ENNReal.coe_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero one_ne_zero h))
  have hAC : μ ≪ (volume : Measure ℍ) := by
    rw [UpperHalfPlane.volume_def]
    exact withDensity_absolutelyContinuous' hd.aemeasurable hd₀
  have hpos : 0 < μ U := by
    rw [show μ U = (volume : Measure ℂ) (((↑) : ℍ → ℂ) '' U) from UpperHalfPlane.measurableEmbedding_coe.comap_apply _ _]
    exact (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hU).measure_pos _ (hU₀.image _)
  exact pos_iff_ne_zero.mpr fun h => hpos.ne' (hAC h)

 
 
theorem exists_normalized_cuspRadialKernel {r : ℝ} (hr : 0 < r) :
    ∃ k : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) k ∧ (∀ t, 0 ≤ k t) ∧
      (∀ t > Real.cosh r, k t = 0) ∧
      cuspRadialSmoothing (fun t => (k t : ℂ)) (fun _ => 1) UpperHalfPlane.I = 1 := by
  let R := Real.cosh r
  have hR : 1 < R := by
    rw [show (1 : ℝ) = Real.cosh 0 by simp, Real.cosh_lt_cosh, abs_zero, abs_of_pos hr]
    exact hr
  let ψ (t : ℝ) := Real.smoothTransition ((R - t) / (R - 1))
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    have h : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (R - t) / (R - 1)) := by fun_prop
    exact Real.smoothTransition.contDiff.comp h
  have hψ₀ (t : ℝ) : 0 ≤ ψ t := Real.smoothTransition.nonneg _
  have hψSupp (t : ℝ) (ht : R < t) : ψ t = 0 :=
    Real.smoothTransition.zero_iff_nonpos.mpr (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.le) (sub_nonneg.mpr hR.le))
  let I := UpperHalfPlane.I
  let P (w : ℍ) := ψ (cuspRadialArgument I.re I.im w.re w.im)
  have hP : Continuous P := hψ.continuous.comp (continuous_cuspRadialArgument_right I)
  have hPC : Integrable (fun w : ℍ => (P w : ℂ)) := by
    simpa only [P, mul_one] using integrable_cuspRadialSmoothing (fun t => (ψ t : ℂ)) (fun _ => 1)
      (Complex.continuous_ofReal.comp hψ.continuous) continuous_const hR.le
      (fun t ht => by rw [hψSupp t ht, Complex.ofReal_zero]) I
  have hPI : Integrable P := by
    apply hPC.norm.congr
    filter_upwards with w
    rw [Complex.norm_real, Real.norm_of_nonneg (hψ₀ _)]
  have hBase : P I = 1 := by
    dsimp only [P, ψ]
    rw [cuspRadialArgument_eq_cosh_dist, dist_self, Real.cosh_zero, div_self (sub_ne_zero.mpr hR.ne')]
    exact Real.smoothTransition.one_of_one_le le_rfl
  let m : ℝ := ∫ w : ℍ, P w
  have hm : 0 < m := by
    apply (integral_pos_iff_support_of_nonneg (fun w => hψ₀ _) hPI).2
    have hI : I ∈ Function.support P := by
      change P I ≠ 0
      rw [hBase]
      exact one_ne_zero
    exact upperVolume_pos_open (isClosed_eq hP continuous_const).isOpen_compl ⟨I, hI⟩
  let k (t : ℝ) := ψ t / m
  refine ⟨k, hψ.div_const _, fun t => div_nonneg (hψ₀ t) hm.le, fun t ht => by simp [k, hψSupp t ht], ?_⟩
  unfold cuspRadialSmoothing
  simp only [mul_one, k, Complex.ofReal_div]
  change (∫ w : ℍ, (P w : ℂ) / (m : ℂ)) = 1
  have hIntegral : (∫ w : ℍ, (P w : ℂ)) = Complex.ofReal m :=
    integral_ofReal (𝕜 := ℂ) (μ := volume) (f := P)
  rw [integral_div, hIntegral, div_self (Complex.ofReal_ne_zero.mpr hm.ne')]

def cuspShiftMatrix (t : ℝ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, t; 0, 1] (by simp [Matrix.det_fin_two])

private theorem cuspShiftMatrix_apply (t : ℝ) (w : ℍ) :
    ((cuspShiftMatrix t • w : ℍ) : ℂ) = (w : ℂ) + t := by
  have ht : 0 < (cuspShiftMatrix t).det.val := by simp [cuspShiftMatrix, Matrix.det_fin_two]
  rw [UpperHalfPlane.coe_smul_of_det_pos ht]
  simp [cuspShiftMatrix, UpperHalfPlane.num, UpperHalfPlane.denom]

theorem cuspShiftMatrix_horocycle (t : ℝ) (w : ℍ) :
    cuspShiftMatrix t • w = upperFromCoordinates (t + w.re, w.im) := by
  rw [show upperFromCoordinates (t + w.re, w.im) = ⟨⟨t + w.re, w.im⟩, w.im_pos⟩ from
    UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨t + w.re, w.im⟩) w.im_pos]
  apply UpperHalfPlane.ext_re_im
  · change (((cuspShiftMatrix t • w : ℍ) : ℂ)).re = t + w.re
    rw [cuspShiftMatrix_apply, Complex.add_re, Complex.ofReal_re, add_comm]
    rfl
  · change (((cuspShiftMatrix t • w : ℍ) : ℂ)).im = w.im
    rw [cuspShiftMatrix_apply, Complex.add_im, Complex.ofReal_im, add_zero]
    rfl

theorem continuous_cuspShiftMatrix_smul : Continuous (fun p : ℝ × ℍ => cuspShiftMatrix p.1 • p.2) := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  change Continuous (fun p : ℝ × ℍ => ((cuspShiftMatrix p.1 • p.2 : ℍ) : ℂ))
  simp_rw [cuspShiftMatrix_apply]
  exact (UpperHalfPlane.continuous_coe.comp continuous_snd).add (Complex.continuous_ofReal.comp continuous_fst)

 
 
theorem cuspRadialSmoothing_mean_zero (k : ℝ → ℂ) (f : ℍ → ℂ) (hk : Continuous k) (hf : Continuous f)
    {R T y : ℝ} (hR : 1 ≤ R) (hCutoff : ∀ t > R, k t = 0) (hT : 0 < T) (hy : 0 < y)
    (hPer : ∀ v > 0, Function.Periodic (fun u => f (upperFromCoordinates (u, v))) T)
    (hMean : ∀ v > 0, (∫ u in Ioc (0 : ℝ) T, f (upperFromCoordinates (u, v))) = 0) :
    (∫ x in Ioc (0 : ℝ) T, cuspRadialSmoothing k f (upperFromCoordinates (x, y))) = 0 := by
  let z : ℍ := ⟨⟨0, y⟩, hy⟩
  let K : Set ℍ := {w | cuspRadialArgument z.re z.im w.re w.im ≤ R}
  let A (w : ℍ) := k (cuspRadialArgument z.re z.im w.re w.im)
  let G (p : ℝ × ℍ) := A p.2 * f (cuspShiftMatrix p.1 • p.2)
  have hG : Continuous G := ((hk.comp (continuous_cuspRadialArgument_right z)).comp continuous_snd).mul
    (hf.comp continuous_cuspShiftMatrix_smul)
  have hK : IsCompact K := isCompact_cuspRadialSublevel z hR
  have hSupported (p : ℝ × ℍ) (hp : p.2 ∉ K) : G p = 0 := by
    have h := hCutoff _ (lt_of_not_ge hp)
    simp [G, A, h]
  let D := Ioc (0 : ℝ) T ×ˢ (univ : Set ℍ)
  let S := Icc (0 : ℝ) T ×ˢ K
  let μ : Measure (ℝ × ℍ) := volume.prod volume
  have hD : MeasurableSet D := measurableSet_Ioc.prod MeasurableSet.univ
  have hS : IsCompact S := isCompact_Icc.prod hK
  have hMain : IntegrableOn G (D ∩ S) μ :=
    (hG.continuousOn.integrableOn_compact hS).mono_set inter_subset_right
  have hRest : IntegrableOn G (D \ S) μ := by
    refine (integrable_zero _ _ _).congr ?_
    filter_upwards [ae_restrict_mem (hD.diff hS.measurableSet)] with p hp
    exact (hSupported p (fun hw => hp.2 ⟨Ioc_subset_Icc_self hp.1.1, hw⟩)).symm
  have hInt : Integrable G ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) := by
    have h := hMain.union hRest
    rw [inter_union_sdiff] at h
    simpa [IntegrableOn, μ, D, ← Measure.prod_restrict] using h
  have hRep (x : ℝ) : cuspRadialSmoothing k f (upperFromCoordinates (x, y)) = ∫ w : ℍ, G (x, w) := by
    have hZ : cuspShiftMatrix x • z = upperFromCoordinates (x, y) := by
      simpa [z] using cuspShiftMatrix_horocycle x z
    have hx : 0 < (cuspShiftMatrix x).det.val := by simp [cuspShiftMatrix, Matrix.det_fin_two]
    rw [← hZ]
    unfold cuspRadialSmoothing
    rw [← integral_smul_eq_self _ (g := cuspShiftMatrix x)]
    apply integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp [G, A, cuspRadialArgument_smul _ hx]
  simp_rw [hRep]
  rw [integral_integral_swap hInt]
  trans ∫ _ : ℍ, (0 : ℂ)
  · apply integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [G, cuspShiftMatrix_horocycle, integral_const_mul]
    have hShift : (∫ x in Ioc (0 : ℝ) T, f (upperFromCoordinates (x + w.re, w.im))) = 0 := by
      let F (u : ℝ) := f (upperFromCoordinates (u, w.im))
      change (∫ x in Ioc (0 : ℝ) T, F (x + w.re)) = 0
      rw [← intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_comp_add_right,
        zero_add, add_comm T w.re]
      exact ((hPer w.im w.im_pos).intervalIntegral_add_eq w.re 0).trans (by
        rw [zero_add, intervalIntegral.integral_of_le hT.le, hMean w.im w.im_pos])
    rw [hShift, mul_zero]
  · simp

private theorem gamma0_horocycle_periodic (N : ℕ) {f : ℍ → ℂ}
    (hf : ∀ (g : Gamma0Perm N) z, f (g • z) = f z) (g : ModularPermGroup) {y : ℝ} (hy : 0 < y) :
    Function.Periodic (fun x => f (g • upperFromCoordinates (x, y))) (N : ℝ) := by
  obtain ⟨a, rfl⟩ := modularPerm_surjective g
  intro x
  simp only [modularPerm_smul]
  have hT : ModularGroup.T ^ (N : ℤ) • upperFromCoordinates (x, y) = upperFromCoordinates (x + (N : ℝ), y) := by
    have hxy (t : ℝ) : upperFromCoordinates (t, y) = ⟨⟨t, y⟩, hy⟩ :=
      UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨t, y⟩) hy
    rw [hxy, hxy]
    apply UpperHalfPlane.ext_re_im
    · rw [ModularGroup.re_T_zpow_smul]
      simp
    · rw [ModularGroup.im_T_zpow_smul]
      rfl
  rw [← hT]
  exact gamma0_pullback_invariant_T_pow N a hf _

 
 
theorem cuspRadialSmoothing_cuspMean (N : ℕ) [NeZero N] (k : ℝ → ℂ) (f : ℍ → ℂ)
    (hk : Continuous k) (hf : Continuous f) {R : ℝ} (hR : 1 ≤ R) (hCutoff : ∀ t > R, k t = 0)
    (hAut : ∀ (g : Gamma0Perm N) z, f (g • z) = f z)
    (hMean : ∀ (g : ModularPermGroup) y, 0 < y →
      ∫ x in (-(1 / 2) : ℝ)..(-(1 / 2) + (N : ℝ)), f (g • upperFromCoordinates (x, y)) = 0)
    (g : ModularPermGroup) {y : ℝ} (hy : 0 < y) :
    ∫ x in (-(1 / 2) : ℝ)..(-(1 / 2) + (N : ℝ)),
      cuspRadialSmoothing k f (g • upperFromCoordinates (x, y)) = 0 := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  let F (w : ℍ) := f (g • w)
  have hPer (v : ℝ) (hv : 0 < v) := gamma0_horocycle_periodic N hAut g hv
  have hZero (v : ℝ) (hv : 0 < v) : (∫ x in Ioc (0 : ℝ) (N : ℝ), F (upperFromCoordinates (x, v))) = 0 := by
    rw [← intervalIntegral.integral_of_le hN.le]
    have h := (hPer v hv).intervalIntegral_add_eq 0 (-(1 / 2))
    simpa only [zero_add, F, hMean g v hv] using h
  have hSmoothed (a : Gamma0Perm N) (w : ℍ) :
      cuspRadialSmoothing k f (a • w) = cuspRadialSmoothing k f w :=
    cuspRadialSmoothing_invariant N k f hAut a w
  have hSmoothPer := gamma0_horocycle_periodic N hSmoothed g hy
  rw [hSmoothPer.intervalIntegral_add_eq (-(1 / 2)) 0, zero_add, intervalIntegral.integral_of_le hN.le]
  simp_rw [cuspRadialSmoothing_comp_modular k f g]
  exact cuspRadialSmoothing_mean_zero k F hk (hf.comp (continuous_const_smul g)) hR hCutoff hN hy hPer hZero

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspRadialTransport

-/
section
open Filter MeasureTheory
open scoped ENNReal Topology UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

 
 
theorem gamma0_lintegral_kernel_exchange (N : ℕ) (K : ℍ → ℍ → ℝ≥0∞) (F G : ℍ → ℝ≥0∞)
    (hK : Measurable (Function.uncurry K)) (hF : Measurable F) (hG : Measurable G)
    (hInvK : ∀ (g : Gamma0Perm N) z w, K (g • z) (g • w) = K z w)
    (hInvF : ∀ (g : Gamma0Perm N) w, F (g • w) = F w)
    (hInvG : ∀ (g : Gamma0Perm N) z, G (g • z) = G z) :
    (∫⁻ z in gamma0FundamentalDomain N, ∫⁻ w : ℍ, K z w * F w * G z) =
      ∫⁻ w in gamma0FundamentalDomain N, ∫⁻ z : ℍ, K z w * F w * G z := by
  let D := gamma0FundamentalDomain N
  let μ := (volume : Measure ℍ).restrict D
  let B (g : Gamma0Perm N) (z w : ℍ) := K z (g • w) * F w * G z
  have hD := gamma0_isFundamentalDomain N
  have hMeas (g : Gamma0Perm N) : Measurable (Function.uncurry (B g)) := by
    have hg : Measurable (fun w : ℍ => g • w) := (continuous_const_smul g.val).measurable
    exact ((hK.comp (measurable_fst.prodMk (hg.comp measurable_snd))).mul (hF.comp measurable_snd)).mul
      (hG.comp measurable_fst)
  have hMove (g : Gamma0Perm N) (z w : ℍ) : K z (g • w) = K (g⁻¹ • z) w := by
    simpa only [smul_inv_smul] using hInvK g (g⁻¹ • z) w
  calc
    _ = ∫⁻ z, ∑' g : Gamma0Perm N, ∫⁻ w, B g z w ∂μ ∂μ := by
      apply lintegral_congr
      intro z
      rw [hD.lintegral_eq_tsum'' (fun w : ℍ => K z w * F w * G z)]
      simp_rw [hInvF]
      rfl
    _ = ∑' g : Gamma0Perm N, ∫⁻ z, ∫⁻ w, B g z w ∂μ ∂μ :=
      lintegral_tsum fun g => ((hMeas g).lintegral_prod_right (ν := μ)).aemeasurable
    _ = ∑' g : Gamma0Perm N, ∫⁻ w, ∫⁻ z, B g z w ∂μ ∂μ :=
      tsum_congr fun g => lintegral_lintegral_swap (hMeas g).aemeasurable
    _ = ∫⁻ w, ∑' g : Gamma0Perm N, ∫⁻ z, B g z w ∂μ ∂μ :=
      (lintegral_tsum fun g => ((hMeas g).lintegral_prod_left (μ := μ)).aemeasurable).symm
    _ = _ := by
      apply lintegral_congr
      intro w
      rw [hD.lintegral_eq_tsum' (fun z : ℍ => K z w * F w * G z)]
      simp_rw [B, hMove, hInvG]
      rfl

private theorem gamma0_lintegral_kernel_preserves (N : ℕ) (K : ℍ → ℍ → ℝ≥0∞) (F : ℍ → ℝ≥0∞)
    (hK : Measurable (Function.uncurry K)) (hF : Measurable F)
    (hInvK : ∀ (g : Gamma0Perm N) z w, K (g • z) (g • w) = K z w)
    (hInv : ∀ (g : Gamma0Perm N) w, F (g • w) = F w)
    (hNorm : ∀ w : ℍ, (∫⁻ z : ℍ, K z w) = 1) :
    (∫⁻ z in gamma0FundamentalDomain N, ∫⁻ w : ℍ, K z w * F w) = ∫⁻ w in gamma0FundamentalDomain N, F w := by
  have h := gamma0_lintegral_kernel_exchange N K F (fun _ => 1) hK hF measurable_const
    hInvK hInv (fun _ _ => rfl)
  simp only [mul_one] at h
  rw [h]
  apply lintegral_congr
  intro w
  have hPair : Measurable (fun z : ℍ => (z, w)) := measurable_id.prodMk measurable_const
  have hMeas : Measurable (fun z : ℍ => K z w) := hK.comp hPair
  rw [lintegral_mul_const _ hMeas, hNorm w, one_mul]

theorem continuous_cuspRadialArgument_pair :
    Continuous (fun p : ℍ × ℍ => cuspRadialArgument p.1.re p.1.im p.2.re p.2.im) := by
  have hx : Continuous (fun p : ℍ × ℍ => p.1.re) := UpperHalfPlane.continuous_re.comp continuous_fst
  have hy : Continuous (fun p : ℍ × ℍ => p.1.im) := UpperHalfPlane.continuous_im.comp continuous_fst
  have hu : Continuous (fun p : ℍ × ℍ => p.2.re) := UpperHalfPlane.continuous_re.comp continuous_snd
  have hv : Continuous (fun p : ℍ × ℍ => p.2.im) := UpperHalfPlane.continuous_im.comp continuous_snd
  exact ((((hx.sub hu).pow 2).add (hy.pow 2)).add (hv.pow 2)).div ((continuous_const.mul hy).mul hv)
    (fun p => (mul_pos (mul_pos (by norm_num) p.1.im_pos) p.2.im_pos).ne')

 
 
theorem gamma0_lintegral_radial_preserves (N : ℕ) (k : ℝ → ℝ≥0∞) (F : ℍ → ℝ≥0∞)
    (hk : Measurable k) (hF : Measurable F) (hInv : ∀ (g : Gamma0Perm N) w, F (g • w) = F w)
    (hNorm : ∀ w : ℍ, (∫⁻ z : ℍ, k (cuspRadialArgument z.re z.im w.re w.im)) = 1) :
    (∫⁻ z in gamma0FundamentalDomain N, ∫⁻ w : ℍ, k (cuspRadialArgument z.re z.im w.re w.im) * F w) =
      ∫⁻ w in gamma0FundamentalDomain N, F w :=
  gamma0_lintegral_kernel_preserves N (fun z w => k (cuspRadialArgument z.re z.im w.re w.im)) F
    (hk.comp continuous_cuspRadialArgument_pair.measurable) hF
    (fun g z w => congrArg k (cuspRadialArgument_modular_invariant g.val z w)) hInv hNorm

private theorem integral_weighted_sq_ge {A F : ℍ → ℝ}
    (hA₀ : ∀ z, 0 ≤ A z) (hA : Integrable A) (hMass : (∫ z, A z) = 1)
    (h₁ : Integrable (fun z => A z * F z)) (h₂ : Integrable (fun z => A z * F z ^ 2)) :
    (∫ z, A z * F z) ^ 2 ≤ ∫ z, A z * F z ^ 2 := by
  let m := ∫ z : ℍ, A z * F z
  have hSub : Integrable (fun z : ℍ => A z * F z ^ 2 - 2 * m * (A z * F z)) :=
    h₂.sub (h₁.const_mul (2 * m))
  have hSubInt : (∫ z : ℍ, A z * F z ^ 2 - 2 * m * (A z * F z)) =
      (∫ z : ℍ, A z * F z ^ 2) - ∫ z : ℍ, 2 * m * (A z * F z) :=
    integral_sub h₂ (h₁.const_mul (2 * m))
  have hExpanded : (∫ z : ℍ, A z * (F z - m) ^ 2) = (∫ z, A z * F z ^ 2) - m ^ 2 := by
    calc
      _ = ∫ z : ℍ, (A z * F z ^ 2 - 2 * m * (A z * F z)) + m ^ 2 * A z := by
        apply integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        ring
      _ = _ := by
        rw [integral_add hSub (hA.const_mul (m ^ 2)), hSubInt,
          integral_const_mul, integral_const_mul, hMass]
        change (∫ z, A z * F z ^ 2) - 2 * m * m + m ^ 2 * 1 = _
        ring
  have hpos : 0 ≤ ∫ z : ℍ, A z * (F z - m) ^ 2 := integral_nonneg fun z => mul_nonneg (hA₀ z) (sq_nonneg _)
  rw [hExpanded] at hpos
  exact sub_nonneg.mp hpos

theorem integrable_weighted_radial {k : ℝ → ℝ} (hk : Continuous k) (hk₀ : ∀ t, 0 ≤ k t)
    {R : ℝ} (hR : 1 ≤ R) (hSupp : ∀ t > R, k t = 0) {F : ℍ → ℝ} (hF : Continuous F)
    (hF₀ : ∀ w, 0 ≤ F w) (z : ℍ) : Integrable (fun w => k (cuspRadialArgument z.re z.im w.re w.im) * F w) := by
  have h := integrable_cuspRadialSmoothing (fun t => (k t : ℂ)) (fun w => (F w : ℂ))
    (Complex.continuous_ofReal.comp hk) (Complex.continuous_ofReal.comp hF) hR
    (fun t ht => by rw [hSupp t ht, Complex.ofReal_zero]) z
  apply h.norm.congr
  filter_upwards with w
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hk₀ _), Real.norm_of_nonneg (hF₀ _)]

theorem cuspRadialSmoothing_realMass (k : ℝ → ℝ)
    (hMass : cuspRadialSmoothing (fun t => (k t : ℂ)) (fun _ => 1) UpperHalfPlane.I = 1) (z : ℍ) :
    (∫ w : ℍ, k (cuspRadialArgument z.re z.im w.re w.im)) = 1 := by
  let A (w : ℍ) := k (cuspRadialArgument z.re z.im w.re w.im)
  have hMass' : (∫ w : ℍ, (A w : ℂ)) = 1 := by
    simpa only [cuspRadialSmoothing, A, mul_one] using
      (cuspRadialSmoothing_mass (fun t => (k t : ℂ)) z).trans hMass
  have h : (∫ w : ℍ, (A w : ℂ)) = Complex.ofReal (∫ w : ℍ, A w) :=
    integral_ofReal (𝕜 := ℂ) (μ := volume) (f := A)
  exact Complex.ofReal_injective (h.symm.trans (hMass'.trans Complex.ofReal_one.symm))

theorem cuspRadialSmoothing_lintegral_mass (k : ℝ → ℝ) (hk : Continuous k) (hk₀ : ∀ t, 0 ≤ k t)
    {R : ℝ} (hR : 1 ≤ R) (hSupp : ∀ t > R, k t = 0)
    (hMass : cuspRadialSmoothing (fun t => (k t : ℂ)) (fun _ => 1) UpperHalfPlane.I = 1) (z : ℍ) :
    (∫⁻ w : ℍ, ENNReal.ofReal (k (cuspRadialArgument z.re z.im w.re w.im))) = 1 := by
  have hA : Integrable (fun w : ℍ => k (cuspRadialArgument z.re z.im w.re w.im)) := by
    simpa only [mul_one] using integrable_weighted_radial hk hk₀ hR hSupp (F := fun _ => 1)
      continuous_const (fun _ => zero_le_one) z
  rw [← ofReal_integral_eq_lintegral_ofReal hA (Filter.Eventually.of_forall fun _ => hk₀ _),
    cuspRadialSmoothing_realMass k hMass z, ENNReal.ofReal_one]

 
 
theorem cuspRadialSmoothing_norm_sq_le_of_integrable (k : ℝ → ℝ) (f : ℍ → ℂ) (hk : Continuous k)
    (hk₀ : ∀ t, 0 ≤ k t) {R : ℝ} (hR : 1 ≤ R) (hSupp : ∀ t > R, k t = 0)
    (hMass : cuspRadialSmoothing (fun t => (k t : ℂ)) (fun _ => 1) UpperHalfPlane.I = 1) (z : ℍ)
    (h₁ : Integrable (fun w : ℍ => k (cuspRadialArgument z.re z.im w.re w.im) * ‖f w‖))
    (h₂ : Integrable (fun w : ℍ => k (cuspRadialArgument z.re z.im w.re w.im) * ‖f w‖ ^ 2)) :
    ‖cuspRadialSmoothing (fun t => (k t : ℂ)) f z‖ ^ 2 ≤
      ∫ w : ℍ, k (cuspRadialArgument z.re z.im w.re w.im) * ‖f w‖ ^ 2 := by
  let A (w : ℍ) := k (cuspRadialArgument z.re z.im w.re w.im)
  let F (w : ℍ) := ‖f w‖
  have hA₀ (w : ℍ) : 0 ≤ A w := hk₀ _
  have hA : Integrable A := by
    simpa only [A, mul_one] using integrable_weighted_radial hk hk₀ hR hSupp (F := fun _ => 1)
      continuous_const (fun _ => zero_le_one) z
  have hMassReal : (∫ w : ℍ, A w) = 1 := cuspRadialSmoothing_realMass k hMass z
  have hNorm : ‖cuspRadialSmoothing (fun t => (k t : ℂ)) f z‖ ≤ ∫ w, A w * F w := by
    unfold cuspRadialSmoothing
    convert (norm_integral_le_integral_norm (fun w : ℍ => (A w : ℂ) * f w)) using 1
    · apply integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hA₀ w)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans (integral_weighted_sq_ge hA₀ hA hMassReal h₁ h₂)

theorem cuspRadialSmoothing_norm_sq_le (k : ℝ → ℝ) (f : ℍ → ℂ) (hk : Continuous k) (hf : Continuous f)
    (hk₀ : ∀ t, 0 ≤ k t) {R : ℝ} (hR : 1 ≤ R) (hSupp : ∀ t > R, k t = 0)
    (hMass : cuspRadialSmoothing (fun t => (k t : ℂ)) (fun _ => 1) UpperHalfPlane.I = 1) (z : ℍ) :
    ‖cuspRadialSmoothing (fun t => (k t : ℂ)) f z‖ ^ 2 ≤
      ∫ w : ℍ, k (cuspRadialArgument z.re z.im w.re w.im) * ‖f w‖ ^ 2 :=
  cuspRadialSmoothing_norm_sq_le_of_integrable k f hk hk₀ hR hSupp hMass z
    (integrable_weighted_radial hk hk₀ hR hSupp hf.norm (fun _ => norm_nonneg _) z)
    (integrable_weighted_radial hk hk₀ hR hSupp (hf.norm.pow 2) (fun _ => sq_nonneg _) z)

theorem cuspRadialSmoothing_l2_contract_of_integrable (N : ℕ) (k : ℝ → ℝ) (f : ℍ → ℂ)
    (hk : Continuous k) (hf : Measurable f) (hk₀ : ∀ t, 0 ≤ k t) {R : ℝ} (hR : 1 ≤ R)
    (hSupp : ∀ t > R, k t = 0)
    (hMass : cuspRadialSmoothing (fun t => (k t : ℂ)) (fun _ => 1) UpperHalfPlane.I = 1)
    (hAut : ∀ (g : Gamma0Perm N) z, f (g • z) = f z)
    (h₁ : ∀ z : ℍ, Integrable (fun w : ℍ => k (cuspRadialArgument z.re z.im w.re w.im) * ‖f w‖))
    (h₂ : ∀ z : ℍ, Integrable (fun w : ℍ => k (cuspRadialArgument z.re z.im w.re w.im) * ‖f w‖ ^ 2)) :
    (∫⁻ z in gamma0FundamentalDomain N, ENNReal.ofReal (‖cuspRadialSmoothing (fun t => (k t : ℂ)) f z‖ ^ 2)) ≤
      ∫⁻ w in gamma0FundamentalDomain N, ENNReal.ofReal (‖f w‖ ^ 2) := by
  let K (t : ℝ) := ENNReal.ofReal (k t)
  let F (w : ℍ) := ENNReal.ofReal (‖f w‖ ^ 2)
  have hK : Measurable K := ENNReal.measurable_ofReal.comp hk.measurable
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (hf.norm.pow_const 2)
  have hInv (g : Gamma0Perm N) w : F (g • w) = F w := by simp [F, hAut g w]
  have hNorm (w : ℍ) : (∫⁻ z : ℍ, K (cuspRadialArgument z.re z.im w.re w.im)) = 1 := by
    simp_rw [cuspRadialArgument_symm _ _ w.re w.im]
    have hA := integrable_weighted_radial hk hk₀ hR hSupp (F := fun _ => 1) continuous_const (fun _ => zero_le_one) w
    simp only [mul_one] at hA
    change (∫⁻ z : ℍ, ENNReal.ofReal (k (cuspRadialArgument w.re w.im z.re z.im))) = 1
    rw [← ofReal_integral_eq_lintegral_ofReal hA (Filter.Eventually.of_forall fun _ => hk₀ _),
      cuspRadialSmoothing_realMass k hMass w, ENNReal.ofReal_one]
  rw [← gamma0_lintegral_radial_preserves N K F hK hF hInv hNorm]
  apply lintegral_mono
  intro z
  let A (w : ℍ) := k (cuspRadialArgument z.re z.im w.re w.im)
  have hInt : Integrable (fun w : ℍ => A w * ‖f w‖ ^ 2) := h₂ z
  have hNN : ∀ᵐ w : ℍ ∂volume, 0 ≤ A w * ‖f w‖ ^ 2 :=
    Filter.Eventually.of_forall fun w => mul_nonneg (hk₀ _) (sq_nonneg _)
  have hEq : ENNReal.ofReal (∫ w : ℍ, A w * ‖f w‖ ^ 2) =
      ∫⁻ w : ℍ, K (cuspRadialArgument z.re z.im w.re w.im) * F w := by
    rw [ofReal_integral_eq_lintegral_ofReal hInt hNN]
    apply lintegral_congr
    intro w
    exact ENNReal.ofReal_mul (hk₀ _)
  exact (ENNReal.ofReal_le_ofReal (cuspRadialSmoothing_norm_sq_le_of_integrable k f hk hk₀ hR hSupp hMass z
    (h₁ z) (h₂ z))).trans_eq hEq

 
 
theorem cuspRadialSmoothing_l2_contract (N : ℕ) (k : ℝ → ℝ) (f : ℍ → ℂ) (hk : Continuous k) (hf : Continuous f)
    (hk₀ : ∀ t, 0 ≤ k t) {R : ℝ} (hR : 1 ≤ R) (hSupp : ∀ t > R, k t = 0)
    (hMass : cuspRadialSmoothing (fun t => (k t : ℂ)) (fun _ => 1) UpperHalfPlane.I = 1)
    (hAut : ∀ (g : Gamma0Perm N) z, f (g • z) = f z) :
    (∫⁻ z in gamma0FundamentalDomain N, ENNReal.ofReal (‖cuspRadialSmoothing (fun t => (k t : ℂ)) f z‖ ^ 2)) ≤
      ∫⁻ w in gamma0FundamentalDomain N, ENNReal.ofReal (‖f w‖ ^ 2) :=
  cuspRadialSmoothing_l2_contract_of_integrable N k f hk hf.measurable hk₀ hR hSupp hMass hAut
    (integrable_weighted_radial hk hk₀ hR hSupp hf.norm (fun _ => norm_nonneg _))
    (integrable_weighted_radial hk hk₀ hR hSupp (hf.norm.pow 2) (fun _ => sq_nonneg _))

  
theorem cuspRadialSmoothing_memLp (N : ℕ) (k : ℝ → ℝ) (f : ℍ → ℂ) (hk : Continuous k) (hf : Continuous f)
    (hk₀ : ∀ t, 0 ≤ k t) {R : ℝ} (hR : 1 ≤ R) (hSupp : ∀ t > R, k t = 0)
    (hMass : cuspRadialSmoothing (fun t => (k t : ℂ)) (fun _ => 1) UpperHalfPlane.I = 1)
    (hAut : ∀ (g : Gamma0Perm N) z, f (g • z) = f z)
    (hLp : MemLp f 2 ((volume : Measure ℍ).restrict (gamma0FundamentalDomain N))) :
    MemLp (cuspRadialSmoothing (fun t => (k t : ℂ)) f) 2 ((volume : Measure ℍ).restrict (gamma0FundamentalDomain N)) := by
  let S := cuspRadialSmoothing (fun t => (k t : ℂ)) f
  let μ := (volume : Measure ℍ).restrict (gamma0FundamentalDomain N)
  have hC : Continuous (fun p : ℍ × ℍ => (k (cuspRadialArgument p.1.re p.1.im p.2.re p.2.im) : ℂ) * f p.2) :=
    (Complex.continuous_ofReal.comp (hk.comp continuous_cuspRadialArgument_pair)).mul (hf.comp continuous_snd)
  have hMeas : StronglyMeasurable S := hC.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℍ))
  have h₂ := (memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp
  have hFin : (∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂μ) < ∞ :=
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun z => sq_nonneg ‖f z‖)).mp h₂.hasFiniteIntegral
  apply (memLp_two_iff_integrable_sq_norm hMeas.aestronglyMeasurable).mpr
  refine ⟨(hMeas.norm.pow 2).aestronglyMeasurable, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun z => sq_nonneg ‖S z‖)).mpr
  exact lt_of_le_of_lt (cuspRadialSmoothing_l2_contract N k f hk hf hk₀ hR hSupp hMass hAut) hFin

private theorem integral_sq_sub_tendsto_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℂ} {v : ℕ → X → ℂ} (hu : MemLp u 2 μ) (hv : ∀ j, MemLp (v j) 2 μ)
    (hPoint : ∀ x, Tendsto (fun j => v j x) atTop (𝓝 (u x)))
    (hNorm : ∀ j, (∫ x, ‖v j x‖ ^ 2 ∂μ) ≤ ∫ x, ‖u x‖ ^ 2 ∂μ) :
    Tendsto (fun j => ∫ x, ‖v j x - u x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  let M := ∫ x, ‖u x‖ ^ 2 ∂μ
  let E (j : ℕ) := ∫ x, ‖v j x - u x‖ ^ 2 ∂μ
  let A (j : ℕ) := ∫ x, ‖v j x + u x‖ ^ 2 ∂μ
  have h₀ : Integrable (fun x => ‖u x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hPlus (j : ℕ) : Integrable (fun x => ‖v j x + u x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm ((hv j).add hu).aestronglyMeasurable).mp ((hv j).add hu)
  have hMinus (j : ℕ) : Integrable (fun x => ‖v j x - u x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm ((hv j).sub hu).aestronglyMeasurable).mp ((hv j).sub hu)
  have hPar (j : ℕ) : A j + E j ≤ 4 * M := by
    have h₂ := (memLp_two_iff_integrable_sq_norm (hv j).aestronglyMeasurable).mp (hv j)
    have hIdentity (a b : ℂ) : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
        Complex.add_im, Complex.sub_re, Complex.sub_im]
      ring
    calc
      _ = ∫ x, ‖v j x + u x‖ ^ 2 + ‖v j x - u x‖ ^ 2 ∂μ := (integral_add (hPlus j) (hMinus j)).symm
      _ = ∫ x, 2 * ‖v j x‖ ^ 2 + 2 * ‖u x‖ ^ 2 ∂μ := integral_congr_ae (Eventually.of_forall fun x => hIdentity _ _)
      _ ≤ 4 * M := by
        rw [integral_add (h₂.const_mul 2) (h₀.const_mul 2), integral_const_mul, integral_const_mul]
        linarith only [hNorm j]
  have hFatou : ENNReal.ofReal (4 * M) ≤ liminf (fun j => ENNReal.ofReal (A j)) atTop := by
    let P (j : ℕ) (x : X) := ENNReal.ofReal (‖v j x + u x‖ ^ 2)
    have hLim (x : X) : Tendsto (fun j => P j x) atTop (𝓝 (ENNReal.ofReal (4 * ‖u x‖ ^ 2))) := by
      have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (((hPoint x).add_const (u x)).norm.pow 2)
      have hSq : ‖u x + u x‖ ^ 2 = 4 * ‖u x‖ ^ 2 := by
        rw [← two_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, mul_pow]
        norm_num
      simpa only [P, hSq, Function.comp_def] using h
    have hA (j : ℕ) : (∫⁻ x, P j x ∂μ) = ENNReal.ofReal (A j) :=
      (ofReal_integral_eq_lintegral_ofReal (hPlus j) (Eventually.of_forall fun x => sq_nonneg ‖v j x + u x‖)).symm
    rw [show 4 * M = (∫ x, 4 * ‖u x‖ ^ 2 ∂μ) by rw [integral_const_mul]]
    rw [ofReal_integral_eq_lintegral_ofReal (h₀.const_mul 4) (Eventually.of_forall fun x => by positivity)]
    simp_rw [← hA, ← fun x => (hLim x).liminf_eq]
    exact lintegral_liminf_le' (fun j => ENNReal.measurable_ofReal.comp_aemeasurable (hPlus j).aestronglyMeasurable.aemeasurable)
  change Tendsto E atTop (𝓝 0)
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun j => hb.trans_le ?_, ?_⟩
  · exact integral_nonneg fun _ => sq_nonneg _
  · intro ε hε
    by_contra hnot
    have hFreq : ∃ᶠ j in atTop, ε ≤ E j := by simpa only [Filter.Frequently, not_le] using hnot
    have hFreq' : ∃ᶠ j in atTop, ENNReal.ofReal (A j) ≤ ENNReal.ofReal (4 * M - ε) :=
      hFreq.mono fun j hj => ENNReal.ofReal_le_ofReal (by linarith only [hPar j, hj])
    have hUpper := liminf_le_of_frequently_le' hFreq'
    have hMpos : 0 < 4 * M := by
      obtain ⟨j, hj⟩ := hFreq.exists
      have hAj : 0 ≤ A j := integral_nonneg fun _ => sq_nonneg _
      linarith only [hε, hj, hAj, hPar j]
    have hStrict : ENNReal.ofReal (4 * M - ε) < ENNReal.ofReal (4 * M) :=
      (ENNReal.ofReal_lt_ofReal_iff hMpos).mpr (by linarith only [hε])
    exact hStrict.not_ge (hFatou.trans hUpper)

 
 
theorem cuspRadialSmoothing_l2_tendsto (N : ℕ) (k : ℕ → ℝ → ℝ) (f : ℍ → ℂ) (hf : Continuous f)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hr₀ : ∀ j, 0 ≤ r j)
    (hk : ∀ j, Continuous (k j)) (hNonneg : ∀ j t, 0 ≤ k j t)
    (hCutoff : ∀ j t, Real.cosh (r j) < t → k j t = 0)
    (hMass : ∀ j, cuspRadialSmoothing (fun t => (k j t : ℂ)) (fun _ => 1) UpperHalfPlane.I = 1)
    (hAut : ∀ (g : Gamma0Perm N) z, f (g • z) = f z)
    (hLp : MemLp f 2 ((volume : Measure ℍ).restrict (gamma0FundamentalDomain N))) :
    Tendsto (fun j => ∫ z in gamma0FundamentalDomain N,
      ‖cuspRadialSmoothing (fun t => (k j t : ℂ)) f z - f z‖ ^ 2) atTop (𝓝 0) := by
  let S (j : ℕ) := cuspRadialSmoothing (fun t => (k j t : ℂ)) f
  let μ := (volume : Measure ℍ).restrict (gamma0FundamentalDomain N)
  have hSLp (j : ℕ) : MemLp (S j) 2 μ := cuspRadialSmoothing_memLp N (k j) f (hk j) hf (hNonneg j)
    (Real.one_le_cosh _) (hCutoff j) (hMass j) hAut hLp
  have hPoint := cuspRadialSmoothing_tendsto k f hf hr hr₀ hk hNonneg hCutoff hMass
  apply integral_sq_sub_tendsto_zero hLp hSLp hPoint
  intro j
  have hContract := cuspRadialSmoothing_l2_contract N (k j) f (hk j) hf (hNonneg j)
    (Real.one_le_cosh _) (hCutoff j) (hMass j) hAut
  have hF := (memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp
  have hS := (memLp_two_iff_integrable_sq_norm (hSLp j).aestronglyMeasurable).mp (hSLp j)
  change (∫⁻ z, ENNReal.ofReal (‖S j z‖ ^ 2) ∂μ) ≤ ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂μ at hContract
  rw [← ofReal_integral_eq_lintegral_ofReal hS (Eventually.of_forall fun _ => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hF (Eventually.of_forall fun _ => sq_nonneg _)] at hContract
  by_contra! h
  have hPos : 0 < ∫ z, ‖S j z‖ ^ 2 ∂μ := (integral_nonneg fun _ => sq_nonneg _).trans_lt h
  exact ((ENNReal.ofReal_lt_ofReal_iff hPos).mpr h).not_ge hContract

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

