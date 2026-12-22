import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part042


/- Source module R14RegCoord

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14
open Set Filter R10Petersson R13Mass

open scoped Topology UpperHalfPlane
noncomputable section

 
 
structure EisensteinCoordinateEigenData (ell : ℂ) where
  value : ℝ × ℝ → ℂ
  dValue : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℂ
  dX : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℂ
  dY : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℂ
  continuous_dX : ContinuousOn dX {p | 0 < p.2}
  continuous_dY : ContinuousOn dY {p | 0 < p.2}
  hasFDerivAt_value : ∀ p : ℝ × ℝ, 0 < p.2 → HasFDerivAt value (dValue p) p
  hasFDerivAt_x : ∀ p : ℝ × ℝ, 0 < p.2 → HasFDerivAt (fun q => dValue q (1, 0)) (dX p) p
  hasFDerivAt_y : ∀ p : ℝ × ℝ, 0 < p.2 → HasFDerivAt (fun q => dValue q (0, 1)) (dY p) p
  eigen : ∀ p : ℝ × ℝ, 0 < p.2 →
    -(p.2 : ℂ) ^ 2 * (dX p (1, 0) + dY p (0, 1)) = ell * value p

namespace EisensteinCoordinateEigenData

variable {ell : ℂ}

theorem continuousOn_value (F : EisensteinCoordinateEigenData ell) :
    ContinuousOn F.value {p | 0 < p.2} :=
  continuousOn_of_forall_continuousAt fun p hp => (F.hasFDerivAt_value p hp).continuousAt

private theorem differential_from_partials (L : (ℝ × ℝ) →L[ℝ] ℂ) :
    eisensteinCoordinateDifferential (L (1, 0)) (L (0, 1)) = L := by
  apply ContinuousLinearMap.ext
  intro p
  rw [eisensteinCoordinateDifferential_apply, ← L.map_smul, ← L.map_smul, ← L.map_add]
  congr 1
  ext <;> simp

theorem continuousOn_dValue (F : EisensteinCoordinateEigenData ell) :
    ContinuousOn F.dValue {p | 0 < p.2} := by
  have hX : ContinuousOn (fun p => F.dValue p (1, 0)) {p | 0 < p.2} :=
    continuousOn_of_forall_continuousAt fun p hp => (F.hasFDerivAt_x p hp).continuousAt
  have hY : ContinuousOn (fun p => F.dValue p (0, 1)) {p | 0 < p.2} :=
    continuousOn_of_forall_continuousAt fun p hp => (F.hasFDerivAt_y p hp).continuousAt
  exact (continuous_eisensteinCoordinateDifferential.comp_continuousOn (hX.prodMk hY)).congr
    fun p _ => (differential_from_partials (F.dValue p)).symm

def zero (ell : ℂ) : EisensteinCoordinateEigenData ell where
  value := fun _ => 0
  dValue := fun _ => 0
  dX := fun _ => 0
  dY := fun _ => 0
  continuous_dX := continuousOn_const
  continuous_dY := continuousOn_const
  hasFDerivAt_value := fun p _ => hasFDerivAt_const (x := p) (0 : ℂ)
  hasFDerivAt_x := fun p _ => by simpa only [zero_apply] using
    (hasFDerivAt_const (x := p) (0 : ℂ))
  hasFDerivAt_y := fun p _ => by simpa only [zero_apply] using
    (hasFDerivAt_const (x := p) (0 : ℂ))
  eigen := fun p _ => by simp

def add (F G : EisensteinCoordinateEigenData ell) : EisensteinCoordinateEigenData ell where
  value := fun p => F.value p + G.value p
  dValue := fun p => F.dValue p + G.dValue p
  dX := fun p => F.dX p + G.dX p
  dY := fun p => F.dY p + G.dY p
  continuous_dX := F.continuous_dX.add G.continuous_dX
  continuous_dY := F.continuous_dY.add G.continuous_dY
  hasFDerivAt_value := fun p hp => (F.hasFDerivAt_value p hp).add (G.hasFDerivAt_value p hp)
  hasFDerivAt_x := fun p hp => by
    apply ((F.hasFDerivAt_x p hp).add (G.hasFDerivAt_x p hp)).congr_of_eventuallyEq
    filter_upwards with q
    rfl
  hasFDerivAt_y := fun p hp => by
    apply ((F.hasFDerivAt_y p hp).add (G.hasFDerivAt_y p hp)).congr_of_eventuallyEq
    filter_upwards with q
    rfl
  eigen := fun p hp => by
    simp only [add_apply]
    linear_combination F.eigen p hp + G.eigen p hp

def constMul (F : EisensteinCoordinateEigenData ell) (a : ℂ) : EisensteinCoordinateEigenData ell where
  value := fun p => a * F.value p
  dValue := fun p => a • F.dValue p
  dX := fun p => a • F.dX p
  dY := fun p => a • F.dY p
  continuous_dX := (continuousOn_const (c := a)).smul F.continuous_dX
  continuous_dY := (continuousOn_const (c := a)).smul F.continuous_dY
  hasFDerivAt_value := fun p hp => (F.hasFDerivAt_value p hp).const_mul a
  hasFDerivAt_x := fun p hp => by
    simpa only [smul_apply, smul_eq_mul] using (F.hasFDerivAt_x p hp).const_mul a
  hasFDerivAt_y := fun p hp => by
    simpa only [smul_apply, smul_eq_mul] using (F.hasFDerivAt_y p hp).const_mul a
  eigen := fun p hp => by
    simp only [smul_apply, smul_eq_mul]
    linear_combination a * F.eigen p hp

variable {ι : Type}

private theorem continuousOn_series_above_zero {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f : ι → (ℝ × ℝ) → E) (hc : ∀ n, ContinuousOn (f n) {p | 0 < p.2})
    (hb : ∀ a : ℝ, 0 < a → ∃ g : ι → ℝ, Summable g ∧ ∀ n p, a ≤ p.2 → ‖f n p‖ ≤ g n) :
    ContinuousOn (fun p => ∑' n, f n p) {p | 0 < p.2} := by
  apply continuousOn_of_forall_continuousAt
  intro p hp
  have hp₀ : 0 < p.2 := hp
  obtain ⟨g, hg, hb⟩ := hb (p.2 / 2) (half_pos hp₀)
  let U := {q : ℝ × ℝ | p.2 / 2 < q.2}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_snd
  have hpU : p ∈ U := by change p.2 / 2 < p.2; linarith
  have hc' : ContinuousOn (fun q => ∑' n, f n q) U :=
    continuousOn_tsum (fun n => (hc n).mono (fun _ h => (half_pos hp₀).trans h)) hg
      (fun n q h => hb n q (le_of_lt h))
  exact hc'.continuousAt (hU.mem_nhds hpU)

private theorem hasFDerivAt_series_above_zero
    (f : ι → (ℝ × ℝ) → ℂ) (df : ι → (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℂ)
    (hd : ∀ n p, 0 < p.2 → HasFDerivAt (f n) (df n p) p)
    (hb : ∀ a : ℝ, 0 < a → ∃ g : ι → ℝ, Summable g ∧ ∀ n p, a ≤ p.2 → ‖df n p‖ ≤ g n)
    {p : ℝ × ℝ} (hp : 0 < p.2) (hs : Summable (fun n => f n p)) :
    HasFDerivAt (fun q => ∑' n, f n q) (∑' n, df n p) p := by
  obtain ⟨g, hg, hb⟩ := hb (p.2 / 2) (half_pos hp)
  let U := {q : ℝ × ℝ | p.2 / 2 < q.2}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_snd
  have hConvex : Convex ℝ U :=
    convex_halfSpace_gt (ContinuousLinearMap.snd ℝ ℝ ℝ).toLinearMap.isLinear (p.2 / 2)
  have hpU : p ∈ U := by change p.2 / 2 < p.2; linarith
  exact hasFDerivAt_tsum_of_isPreconnected hg hU hConvex.isPreconnected
    (fun n q h => hd n q ((half_pos hp).trans h)) (fun n q h => hb n q h.le) hpU hs hpU

 

 
def series (F : ι → EisensteinCoordinateEigenData ell)
    (hb : ∀ a : ℝ, 0 < a → ∃ g : ι → ℝ, Summable g ∧ ∀ n p, a ≤ p.2 →
      ‖(F n).value p‖ ≤ g n ∧ ‖(F n).dValue p‖ ≤ g n ∧
        ‖(F n).dX p‖ ≤ g n ∧ ‖(F n).dY p‖ ≤ g n) :
    EisensteinCoordinateEigenData ell := by
  let V (p : ℝ × ℝ) := ∑' n, (F n).value p
  let DV (p : ℝ × ℝ) := ∑' n, (F n).dValue p
  let DX (p : ℝ × ℝ) := ∑' n, (F n).dX p
  let DY (p : ℝ × ℝ) := ∑' n, (F n).dY p
  have hbV (a : ℝ) (ha : 0 < a) : ∃ g : ι → ℝ, Summable g ∧ ∀ n p, a ≤ p.2 → ‖(F n).value p‖ ≤ g n := by
    obtain ⟨g, hg, h⟩ := hb a ha
    exact ⟨g, hg, fun n p hp => (h n p hp).1⟩
  have hbDV (a : ℝ) (ha : 0 < a) : ∃ g : ι → ℝ, Summable g ∧ ∀ n p, a ≤ p.2 → ‖(F n).dValue p‖ ≤ g n := by
    obtain ⟨g, hg, h⟩ := hb a ha
    exact ⟨g, hg, fun n p hp => (h n p hp).2.1⟩
  have hbDX (a : ℝ) (ha : 0 < a) : ∃ g : ι → ℝ, Summable g ∧ ∀ n p, a ≤ p.2 → ‖(F n).dX p‖ ≤ g n := by
    obtain ⟨g, hg, h⟩ := hb a ha
    exact ⟨g, hg, fun n p hp => (h n p hp).2.2.1⟩
  have hbDY (a : ℝ) (ha : 0 < a) : ∃ g : ι → ℝ, Summable g ∧ ∀ n p, a ≤ p.2 → ‖(F n).dY p‖ ≤ g n := by
    obtain ⟨g, hg, h⟩ := hb a ha
    exact ⟨g, hg, fun n p hp => (h n p hp).2.2.2⟩
  have hsV (p : ℝ × ℝ) (hp : 0 < p.2) : Summable fun n => (F n).value p := by
    obtain ⟨g, hg, h⟩ := hbV p.2 hp
    exact Summable.of_norm_bounded hg (fun n => h n p le_rfl)
  have hsDV (p : ℝ × ℝ) (hp : 0 < p.2) : Summable fun n => (F n).dValue p := by
    obtain ⟨g, hg, h⟩ := hbDV p.2 hp
    exact Summable.of_norm_bounded hg (fun n => h n p le_rfl)
  have hsDX (p : ℝ × ℝ) (hp : 0 < p.2) : Summable fun n => (F n).dX p := by
    obtain ⟨g, hg, h⟩ := hbDX p.2 hp
    exact Summable.of_norm_bounded hg (fun n => h n p le_rfl)
  have hsDY (p : ℝ × ℝ) (hp : 0 < p.2) : Summable fun n => (F n).dY p := by
    obtain ⟨g, hg, h⟩ := hbDY p.2 hp
    exact Summable.of_norm_bounded hg (fun n => h n p le_rfl)
  have hEval (v p : ℝ × ℝ) (hp : 0 < p.2) : DV p v = ∑' n, (F n).dValue p v :=
    (ContinuousLinearMap.apply ℝ ℂ v).map_tsum (hsDV p hp)
  refine ⟨V, DV, DX, DY, continuousOn_series_above_zero _ (fun n => (F n).continuous_dX) hbDX,
    continuousOn_series_above_zero _ (fun n => (F n).continuous_dY) hbDY, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact hasFDerivAt_series_above_zero _ _ (fun n => (F n).hasFDerivAt_value) hbDV hp (hsV p hp)
  · intro p hp
    have hd := hasFDerivAt_series_above_zero _ _ (fun n => (F n).hasFDerivAt_x) hbDX hp
      ((ContinuousLinearMap.apply ℝ ℂ (1, 0)).summable (hsDV p hp))
    apply hd.congr_of_eventuallyEq
    have hU : {q : ℝ × ℝ | 0 < q.2} ∈ 𝓝 p := (isOpen_lt continuous_const continuous_snd).mem_nhds hp
    filter_upwards [hU] with q hq
    exact hEval (1, 0) q hq
  · intro p hp
    have hd := hasFDerivAt_series_above_zero _ _ (fun n => (F n).hasFDerivAt_y) hbDY hp
      ((ContinuousLinearMap.apply ℝ ℂ (0, 1)).summable (hsDV p hp))
    apply hd.congr_of_eventuallyEq
    have hU : {q : ℝ × ℝ | 0 < q.2} ∈ 𝓝 p := (isOpen_lt continuous_const continuous_snd).mem_nhds hp
    filter_upwards [hU] with q hq
    exact hEval (0, 1) q hq
  · intro p hp
    have hX := (ContinuousLinearMap.apply ℝ ℂ (1, 0)).map_tsum (hsDX p hp)
    have hY := (ContinuousLinearMap.apply ℝ ℂ (0, 1)).map_tsum (hsDY p hp)
    change DX p (1, 0) = _ at hX
    change DY p (0, 1) = _ at hY
    rw [hX, hY]
    rw [← (((ContinuousLinearMap.apply ℝ ℂ (1, 0)).summable (hsDX p hp)).tsum_add
      ((ContinuousLinearMap.apply ℝ ℂ (0, 1)).summable (hsDY p hp))), ← tsum_mul_left]
    change (∑' n, -(p.2 : ℂ) ^ 2 * ((F n).dX p (1, 0) + (F n).dY p (0, 1))) =
      ell * (∑' n, (F n).value p)
    rw [← tsum_mul_left]
    exact tsum_congr fun n => (F n).eigen p hp
end EisensteinCoordinateEigenData

set_option maxHeartbeats 500000 in
  
def eisensteinWhittakerCoordinateData (r : ℝ) (m : ℤ) (hm : m ≠ 0) :
    EisensteinCoordinateEigenData ((1 / 4 + r ^ 2 : ℝ) : ℂ) := by
  let K : ℂ := 2 * (Real.pi : ℂ) * Complex.I * m
  let V := eisensteinUnitaryWhittakerMode r m
  let X := eisensteinWhittakerModeX r m
  let Y := eisensteinWhittakerModeY r m
  let YY := eisensteinWhittakerModeYY r m
  let DV (p : ℝ × ℝ) := eisensteinCoordinateDifferential (X p) (Y p)
  let DX (p : ℝ × ℝ) := eisensteinCoordinateDifferential (K * X p) (K * Y p)
  let DY (p : ℝ × ℝ) := eisensteinCoordinateDifferential (K * Y p) (YY p)
  have hCX : ContinuousOn X {p | 0 < p.2} :=
    continuousOn_of_forall_continuousAt fun p hp => (eisensteinWhittakerModeX_hasFDerivAt r hm hp).continuousAt
  have hCY : ContinuousOn Y {p | 0 < p.2} :=
    continuousOn_of_forall_continuousAt fun p hp => (eisensteinWhittakerModeY_hasFDerivAt r hm hp).continuousAt
  have hCV : ContinuousOn V {p | 0 < p.2} :=
    continuousOn_of_forall_continuousAt fun p hp => (eisensteinUnitaryWhittakerMode_hasFDerivAt r hm hp).continuousAt
  have hCYY : ContinuousOn YY {p | 0 < p.2} := by
    let c : ℝ := 2 * Real.pi * (m.natAbs : ℝ)
    have hcY : Continuous (fun p : ℝ × ℝ => p.2 ^ 2) := by fun_prop
    let A (p : ℝ × ℝ) := c ^ 2 - (1 / 4 + r ^ 2) / p.2 ^ 2
    have hA : ContinuousOn A {p | 0 < p.2} :=
      (continuousOn_const (c := c ^ 2)).sub ((continuousOn_const (c := (1 / 4 + r ^ 2 : ℝ))).div
        hcY.continuousOn (fun p hp => pow_ne_zero 2 (show 0 < p.2 from hp).ne'))
    change ContinuousOn (fun p => (A p : ℂ) * V p) _
    exact (Complex.continuous_ofReal.comp_continuousOn hA).mul hCV
  have hK : ContinuousOn (fun _ : ℝ × ℝ => K) {p | 0 < p.2} := continuousOn_const
  have hCDX : ContinuousOn DX {p | 0 < p.2} := by
    change ContinuousOn ((fun t : ℂ × ℂ => eisensteinCoordinateDifferential t.1 t.2) ∘
      (fun p => (K * X p, K * Y p))) _
    exact continuous_eisensteinCoordinateDifferential.comp_continuousOn ((hK.mul hCX).prodMk (hK.mul hCY))
  have hCDY : ContinuousOn DY {p | 0 < p.2} := by
    change ContinuousOn ((fun t : ℂ × ℂ => eisensteinCoordinateDifferential t.1 t.2) ∘
      (fun p => (K * Y p, YY p))) _
    exact continuous_eisensteinCoordinateDifferential.comp_continuousOn ((hK.mul hCY).prodMk hCYY)
  refine ⟨V, DV, DX, DY, hCDX, hCDY, fun _ hp => eisensteinUnitaryWhittakerMode_hasFDerivAt r hm hp, ?_, ?_, ?_⟩
  · intro p hp
    have hEq : (fun q => DV q (1, 0)) = X := by
      funext q
      simp [DV]
    rw [hEq]
    exact eisensteinWhittakerModeX_hasFDerivAt r hm hp
  · intro p hp
    have hEq : (fun q => DV q (0, 1)) = Y := by
      funext q
      simp [DV]
    rw [hEq]
    exact eisensteinWhittakerModeY_hasFDerivAt r hm hp
  · intro p hp
    simpa only [DX, DY, eisensteinCoordinateDifferential_apply, one_smul, zero_smul, zero_add, add_zero] using
      eisensteinWhittaker_partial_eigen r m hp

set_option maxHeartbeats 350000 in
 
 
theorem eisensteinWhittakerCoordinateData_bound (r : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℤ) (hm : m ≠ 0) (p : ℝ × ℝ), a ≤ p.2 →
      let c := 2 * Real.pi * (m.natAbs : ℝ)
      let g := C * (1 + c) ^ 2 * Real.exp (-(c * a / 2))
      let F := eisensteinWhittakerCoordinateData r m hm
      ‖F.value p‖ ≤ g ∧ ‖F.dValue p‖ ≤ g ∧ ‖F.dX p‖ ≤ g ∧ ‖F.dY p‖ ≤ g := by
  let Q : ℝ := (1 / 4 + r ^ 2) / a ^ 2
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  obtain ⟨B, hB, hW⟩ := maassWhittaker_heightStrip_bound r ha
  refine ⟨B * (3 + Q), by positivity, fun m hm p hp => ?_⟩
  let c := 2 * Real.pi * (m.natAbs : ℝ)
  let K : ℂ := 2 * (Real.pi : ℂ) * Complex.I * m
  let E := Real.exp (-(c * a / 2))
  let F := eisensteinWhittakerCoordinateData r m hm
  let X := eisensteinWhittakerModeX r m
  let Y := eisensteinWhittakerModeY r m
  let YY := eisensteinWhittakerModeYY r m
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hn : (1 : ℝ) ≤ (m.natAbs : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by simpa using hm)
  have hc : 1 ≤ c := by
    dsimp only [c]
    have hπ := le_mul_of_one_le_right (show 0 ≤ 2 * Real.pi by positivity) hn
    linarith [Real.pi_gt_three]
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  have hK : ‖K‖ = c := by
    have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
    simp only [K, norm_mul, Complex.norm_I, mul_one, htwo, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast, ← Int.cast_abs,
      ← Int.natCast_natAbs, Int.cast_natCast, c]
  obtain ⟨hV, hY⟩ := hW c p.2 hc hp
  have hv : ‖F.value p‖ ≤ B * E := by
    change ‖BilateralLocal.Petersson.cuspPhase m p.1 * (maassWhittaker r c p.2 : ℂ)‖ ≤ _
    simpa only [norm_mul, R10Petersson.cuspPhase_norm, one_mul, Complex.norm_real] using hV
  have hy : ‖Y p‖ ≤ B * (1 + c) * E := by
    change ‖BilateralLocal.Petersson.cuspPhase m p.1 * (maassWhittakerDeriv r c p.2 : ℂ)‖ ≤ _
    simpa only [norm_mul, R10Petersson.cuspPhase_norm, one_mul, Complex.norm_real] using hY
  have hx : ‖X p‖ ≤ c * (B * E) := by
    change ‖K * F.value p‖ ≤ _
    rw [norm_mul, hK]
    exact mul_le_mul_of_nonneg_left hv hc₀
  have hA : |c ^ 2 - (1 / 4 + r ^ 2) / p.2 ^ 2| ≤ c ^ 2 + Q := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg c), abs_of_nonneg (by positivity : 0 ≤ (1 / 4 + r ^ 2) / p.2 ^ 2)]
    exact add_le_add_right (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ ha.le hp 2)) (c ^ 2)
  have hyy : ‖YY p‖ ≤ (c ^ 2 + Q) * (B * E) := by
    change ‖((c ^ 2 - (1 / 4 + r ^ 2) / p.2 ^ 2 : ℝ) : ℂ) * F.value p‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hA hv (norm_nonneg _) (by positivity)
  have hT : 1 + c ≤ (1 + c) ^ 2 := by nlinarith
  have hsq : c ^ 2 ≤ (1 + c) ^ 2 := by nlinarith
  have h₁ : (1 : ℝ) ≤ (1 + c) ^ 2 := by linarith
  let Z := (1 + c) ^ 2 * (B * E)
  have hZ : 0 ≤ Z := by positivity
  have hv' : ‖F.value p‖ ≤ Z := hv.trans (by
    dsimp only [Z]
    exact le_mul_of_one_le_left (mul_nonneg hB hE) h₁)
  have hx' : ‖X p‖ ≤ Z := hx.trans (by
    exact mul_le_mul_of_nonneg_right (by linarith : c ≤ (1 + c) ^ 2) (mul_nonneg hB hE))
  have hy' : ‖Y p‖ ≤ Z := hy.trans (by
    rw [show B * (1 + c) * E = (1 + c) * (B * E) by ring]
    exact mul_le_mul_of_nonneg_right hT (mul_nonneg hB hE))
  have hkx : ‖K * X p‖ ≤ Z := by
    rw [norm_mul, hK]
    exact (mul_le_mul_of_nonneg_left hx hc₀).trans (by
      rw [show c * (c * (B * E)) = c ^ 2 * (B * E) by ring]
      exact mul_le_mul_of_nonneg_right hsq (mul_nonneg hB hE))
  have hky : ‖K * Y p‖ ≤ Z := by
    rw [norm_mul, hK]
    exact (mul_le_mul_of_nonneg_left hy hc₀).trans (by
      rw [show c * (B * (1 + c) * E) = (c * (1 + c)) * (B * E) by ring]
      exact mul_le_mul_of_nonneg_right (by nlinarith : c * (1 + c) ≤ (1 + c) ^ 2) (mul_nonneg hB hE))
  have hyy' : ‖YY p‖ ≤ (1 + Q) * Z := hyy.trans (by
    dsimp only [Z]
    rw [← mul_assoc (1 + Q) ((1 + c) ^ 2) (B * E)]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hB hE)
    have hq := mul_le_mul_of_nonneg_left h₁ hQ
    nlinarith only [hsq, hq])
  have HG : (3 + Q) * Z = B * (3 + Q) * (1 + c) ^ 2 * E := by dsimp only [Z]; ring
  change ‖F.value p‖ ≤ _ ∧ ‖F.dValue p‖ ≤ _ ∧ ‖F.dX p‖ ≤ _ ∧ ‖F.dY p‖ ≤ _
  rw [← HG]
  refine ⟨hv'.trans (le_mul_of_one_le_left hZ (by linarith)), ?_, ?_, ?_⟩
  · change ‖eisensteinCoordinateDifferential (X p) (Y p)‖ ≤ _
    exact (norm_eisensteinCoordinateDifferential_le _ _).trans (by nlinarith only [hx', hy', hZ, mul_nonneg hQ hZ])
  · change ‖eisensteinCoordinateDifferential (K * X p) (K * Y p)‖ ≤ _
    exact (norm_eisensteinCoordinateDifferential_le _ _).trans (by nlinarith only [hkx, hky, hZ, mul_nonneg hQ hZ])
  · change ‖eisensteinCoordinateDifferential (K * Y p) (YY p)‖ ≤ _
    exact (norm_eisensteinCoordinateDifferential_le _ _).trans (by nlinarith only [hky, hyy', hZ])
namespace EisensteinCoordinateEigenData

variable {ell : ℂ}

 
 
def congrOnPositive (F : EisensteinCoordinateEigenData ell) (f : ℝ × ℝ → ℂ)
    (h : ∀ p : ℝ × ℝ, 0 < p.2 → f p = F.value p) : EisensteinCoordinateEigenData ell where
  value := f
  dValue := F.dValue
  dX := F.dX
  dY := F.dY
  continuous_dX := F.continuous_dX
  continuous_dY := F.continuous_dY
  hasFDerivAt_value := fun p hp => by
    apply (F.hasFDerivAt_value p hp).congr_of_eventuallyEq
    have hU : {q : ℝ × ℝ | 0 < q.2} ∈ 𝓝 p := (isOpen_lt continuous_const continuous_snd).mem_nhds hp
    filter_upwards [hU] with q hq
    exact h q hq
  hasFDerivAt_x := F.hasFDerivAt_x
  hasFDerivAt_y := F.hasFDerivAt_y
  eigen := fun p hp => by rw [h p hp]; exact F.eigen p hp

private theorem affine_hasFDerivAt (a b : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => (a * q.1 + b, a * q.2))
      (a • ContinuousLinearMap.id ℝ (ℝ × ℝ)) p := by
  have hId : HasFDerivAt (fun q : ℝ × ℝ => q) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
    hasFDerivAt_id p
  have h := (hId.const_smul a).add_const (b, (0 : ℝ))
  apply h.congr_of_eventuallyEq
  filter_upwards with q
  rcases q with ⟨x, y⟩
  change (a * x + b, a * y) = (a * x + b, a * y + 0)
  rw [add_zero]

private theorem clm_comp_scalar_id (L : (ℝ × ℝ) →L[ℝ] ℂ) (a : ℝ) :
    L.comp (a • ContinuousLinearMap.id ℝ (ℝ × ℝ)) = a • L := by
  apply ContinuousLinearMap.ext
  intro q
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]

 
 
def affine (F : EisensteinCoordinateEigenData ell) (a b : ℝ) (ha : 0 < a) :
    EisensteinCoordinateEigenData ell := by
  let T (p : ℝ × ℝ) := (a * p.1 + b, a * p.2)
  let D := {p : ℝ × ℝ | 0 < p.2}
  have hT : Continuous T := by dsimp only [T]; fun_prop
  have hMap : MapsTo T D D := fun p hp => mul_pos ha hp
  have hA : ContinuousOn (fun _ : ℝ × ℝ => a ^ 2) D := continuousOn_const
  refine ⟨F.value ∘ T, (fun p => a • F.dValue (T p)), (fun p => a ^ 2 • F.dX (T p)),
    (fun p => a ^ 2 • F.dY (T p)), hA.smul (F.continuous_dX.comp hT.continuousOn hMap),
    hA.smul (F.continuous_dY.comp hT.continuousOn hMap), ?_, ?_, ?_, ?_⟩
  · intro p hp
    have h := (F.hasFDerivAt_value (T p) (hMap hp)).comp p (affine_hasFDerivAt a b p)
    rwa [clm_comp_scalar_id] at h
  · intro p hp
    have h := ((F.hasFDerivAt_x (T p) (hMap hp)).comp p (affine_hasFDerivAt a b p)).const_smul a
    rw [clm_comp_scalar_id, smul_smul, ← pow_two] at h
    apply h.congr_of_eventuallyEq
    filter_upwards with q
    rfl
  · intro p hp
    have h := ((F.hasFDerivAt_y (T p) (hMap hp)).comp p (affine_hasFDerivAt a b p)).const_smul a
    rw [clm_comp_scalar_id, smul_smul, ← pow_two] at h
    apply h.congr_of_eventuallyEq
    filter_upwards with q
    rfl
  · intro p hp
    have he := F.eigen (T p) (hMap hp)
    change -((a * p.2 : ℝ) : ℂ) ^ 2 * (F.dX (T p) (1, 0) + F.dY (T p) (0, 1)) =
      ell * F.value (T p) at he
    simp only [Function.comp_apply, smul_apply, Complex.real_smul, Complex.ofReal_pow]
    push_cast at he
    linear_combination he

theorem exists_finsetSum {ι : Type*} (s : Finset ι) (F : ι → EisensteinCoordinateEigenData ell) :
    ∃ G : EisensteinCoordinateEigenData ell, ∀ p, G.value p = ∑ i ∈ s, (F i).value p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨zero ell, fun p => (Finset.sum_empty (f := fun i => (F i).value p)).symm⟩
  | @insert i s hi ih =>
    obtain ⟨G, hG⟩ := ih
    refine ⟨(F i).add G, fun p => ?_⟩
    change (F i).value p + G.value p = _
    rw [Finset.sum_insert hi, hG]

end EisensteinCoordinateEigenData

private theorem cpow_height_hasDerivAt (z : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ z) (z * (y : ℂ) ^ (z - 1)) y := by
  by_cases hz : z = 0
  · subst z
    simpa only [Complex.cpow_zero, zero_mul] using (hasDerivAt_const (x := y) (1 : ℂ))
  · exact hasDerivAt_ofReal_cpow_const hy.ne' hz

 
 
def eisensteinPowerCoordinateData (z ell : ℂ) (hz : z * (1 - z) = ell) :
    EisensteinCoordinateEigenData ell := by
  let F (p : ℝ × ℝ) := (p.2 : ℂ) ^ z
  let D (p : ℝ × ℝ) := z * (p.2 : ℂ) ^ (z - 1)
  let D₂ (p : ℝ × ℝ) := (z * (z - 1)) * (p.2 : ℂ) ^ (z - 2)
  let A (p : ℝ × ℝ) := eisensteinCoordinateDifferential 0 (D p)
  let B (p : ℝ × ℝ) := eisensteinCoordinateDifferential 0 (D₂ p)
  have hY (w : ℂ) (p : ℝ × ℝ) (hp : 0 < p.2) :
      HasFDerivAt (fun q : ℝ × ℝ => (q.2 : ℂ) ^ w)
        (eisensteinCoordinateDifferential 0 (w * (p.2 : ℂ) ^ (w - 1))) p := by
    let t := w * (p.2 : ℂ) ^ (w - 1)
    have h := (cpow_height_hasDerivAt w hp).hasFDerivAt.comp p
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have he : (ContinuousLinearMap.toSpanSingleton ℝ t).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) =
        eisensteinCoordinateDifferential 0 t := by
      apply ContinuousLinearMap.ext
      intro q
      simp
    change HasFDerivAt _ ((ContinuousLinearMap.toSpanSingleton ℝ t).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) p at h
    rwa [he] at h
  have hC : ContinuousOn D₂ {p : ℝ × ℝ | 0 < p.2} := by
    have h : ContinuousOn (fun p : ℝ × ℝ => (p.2 : ℂ) ^ (z - 2)) {p | 0 < p.2} :=
      continuousOn_of_forall_continuousAt fun p hp => (hY (z - 2) p hp).continuousAt
    exact (continuousOn_const (c := z * (z - 1))).mul h
  have hCB : ContinuousOn B {p | 0 < p.2} := by
    change ContinuousOn ((fun w : ℂ × ℂ => eisensteinCoordinateDifferential w.1 w.2) ∘
      (fun p => (0, D₂ p))) _
    exact continuous_eisensteinCoordinateDifferential.comp_continuousOn (continuousOn_const.prodMk hC)
  refine ⟨F, A, (fun _ => 0), B, continuousOn_const, hCB, (fun p hp => hY z p hp), ?_, ?_, ?_⟩
  · intro p _
    simp only [A, eisensteinCoordinateDifferential_apply, smul_zero, zero_smul, add_zero]
    exact hasFDerivAt_const (x := p) (0 : ℂ)
  · intro p hp
    simp only [A, eisensteinCoordinateDifferential_apply, smul_zero, one_smul, zero_add]
    have h := (hY (z - 1) p hp).const_mul z
    have he : z • eisensteinCoordinateDifferential 0 ((z - 1) * (p.2 : ℂ) ^ (z - 1 - 1)) = B p := by
      have hz' : z - 1 - 1 = z - 2 := by ring
      rw [hz']
      apply ContinuousLinearMap.ext
      intro q
      simp only [B, D₂, smul_apply, smul_eq_mul, eisensteinCoordinateDifferential_apply, smul_zero,
        zero_add, Complex.real_smul]
      ring
    rw [he] at h
    exact h
  · intro p hp
    have hne : (p.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    have hPow : (p.2 : ℂ) ^ 2 * (p.2 : ℂ) ^ (z - 2) = (p.2 : ℂ) ^ z := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hne]
      congr 1
      push_cast
      ring
    simp only [B, D₂, F, zero_apply, eisensteinCoordinateDifferential_apply,
      smul_zero, one_smul, zero_add]
    rw [show -(p.2 : ℂ) ^ 2 * (z * (z - 1) * (p.2 : ℂ) ^ (z - 2)) =
      (z * (1 - z)) * ((p.2 : ℂ) ^ 2 * (p.2 : ℂ) ^ (z - 2)) by ring, hz, hPow]

open Complex

private theorem coordinateDifferential_decompose (L : (ℝ × ℝ) →L[ℝ] ℂ) :
    eisensteinCoordinateDifferential (L (1, 0)) (L (0, 1)) = L := by
  apply ContinuousLinearMap.ext
  intro p
  rw [eisensteinCoordinateDifferential_apply, ← L.map_smul, ← L.map_smul, ← L.map_add]
  congr 1
  ext <;> simp

theorem EisensteinCoordinateEigenData.contDiffOn_two {ell : ℂ}
    (D : EisensteinCoordinateEigenData ell) :
    ContDiffOn ℝ 2 D.value {p | 0 < p.2} := by
  let U : Set (ℝ × ℝ) := {p | 0 < p.2}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_snd
  have hPart (A : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℂ) (v : ℝ × ℝ)
      (hA : ContinuousOn A U)
      (hDer : ∀ p ∈ U, HasFDerivAt (fun q => D.dValue q v) (A p) p) :
      ContDiffOn ℝ 1 (fun p => D.dValue p v) U := by
    have hFd : ContinuousOn (fderiv ℝ (fun p => D.dValue p v)) U :=
      hA.congr fun p hp => (hDer p hp).fderiv
    exact (contDiffOn_succ_iff_fderiv_of_isOpen (n := (0 : WithTop ℕ∞)) hU).mpr
      ⟨fun p hp => (hDer p hp).differentiableAt.differentiableWithinAt, by norm_num,
        contDiffOn_zero.mpr hFd⟩
  have h₁ := hPart D.dX (1, 0) D.continuous_dX D.hasFDerivAt_x
  have h₂ := hPart D.dY (0, 1) D.continuous_dY D.hasFDerivAt_y
  let M := Complex.equivRealProdCLM
  have hC (a : ℂ →L[ℝ] ℝ) (v : ℝ × ℝ)
      (h : ContDiffOn ℝ 1 (fun p => D.dValue p v) U) :
      ContDiffOn ℝ 1 (fun p => ((a.comp M.symm.toContinuousLinearMap).smulRight (D.dValue p v))) U :=
    ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ)
      (a.comp M.symm.toContinuousLinearMap)).contDiff.comp_contDiffOn h
  have hD : ContDiffOn ℝ 1 (fderiv ℝ D.value) U := by
    refine ((hC Complex.reCLM (1, 0) h₁).add (hC Complex.imCLM (0, 1) h₂)).congr ?_
    intro p hp
    rw [(D.hasFDerivAt_value p hp).fderiv]
    change D.dValue p = eisensteinCoordinateDifferential (D.dValue p (1, 0)) (D.dValue p (0, 1))
    exact (coordinateDifferential_decompose _).symm
  exact (contDiffOn_succ_iff_fderiv_of_isOpen (n := (1 : WithTop ℕ∞)) hU).mpr
    ⟨fun p hp => (D.hasFDerivAt_value p hp).differentiableAt.differentiableWithinAt, by norm_num, hD⟩

private theorem upperFromCoordinates_chart (z : ℂ) :
    BilateralLocal.Petersson.upperFromCoordinates (Complex.equivRealProdCLM z) = UpperHalfPlane.ofComplex z := by
  rfl

theorem EisensteinCoordinateEigenData.chart {ell : ℂ} (D : EisensteinCoordinateEigenData ell)
    {F : ℍ → ℂ} (hF : ∀ p : ℝ × ℝ, 0 < p.2 → D.value p = F (BilateralLocal.Petersson.upperFromCoordinates p)) :
    ContDiffOn ℝ 2 (F ∘ UpperHalfPlane.ofComplex) {w | 0 < w.im} ∧
      ∀ z : ℍ, R9MS.cuspPositiveLaplacianAt F z = ell * F z := by
  let U : Set ℂ := {w | 0 < w.im}
  let M := Complex.equivRealProdCLM
  let G := F ∘ UpperHalfPlane.ofComplex
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hMap : MapsTo M U {p | 0 < p.2} := fun _ hw => hw
  have hEq (w : ℂ) (hw : w ∈ U) : D.value (M w) = G w := by
    rw [hF _ (hMap hw), upperFromCoordinates_chart]
    rfl
  constructor
  · exact (D.contDiffOn_two.comp M.contDiff.contDiffOn hMap).congr fun w hw => (hEq w hw).symm
  · have hFirst (w : ℂ) (hw : w ∈ U) : fderiv ℝ G w = (D.dValue (M w)).comp M.toContinuousLinearMap := by
      apply HasFDerivAt.fderiv
      have h := (D.hasFDerivAt_value (M w) (hMap hw)).comp w M.toContinuousLinearMap.hasFDerivAt
      exact h.congr_of_eventuallyEq ((show ∀ᶠ w' in 𝓝 w, w' ∈ U from hU.mem_nhds hw).mono
        fun w' hw' => (hEq w' hw').symm)
    have hSecond (w : ℂ) (hw : w ∈ U) (v : ℂ) (A : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℂ)
        (hA : ∀ p : ℝ × ℝ, 0 < p.2 → HasFDerivAt (fun q => D.dValue q (M v)) (A p) p) :
        fderiv ℝ (fun x => fderiv ℝ G x v) w v = A (M w) (M v) := by
      have h := (hA (M w) (hMap hw)).comp w M.toContinuousLinearMap.hasFDerivAt
      have hEq' : (fun x => fderiv ℝ G x v) =ᶠ[𝓝 w] (fun q => D.dValue q (M v)) ∘ M :=
        (show ∀ᶠ x in 𝓝 w, x ∈ U from hU.mem_nhds hw).mono fun x hx => by
          change fderiv ℝ G x v = D.dValue (M x) (M v)
          rw [hFirst x hx]
          rfl
      have hDer := h.congr_of_eventuallyEq hEq'
      exact congrArg (fun A : ℂ →L[ℝ] ℂ => A v) hDer.fderiv
    intro z
    have hz : (z : ℂ) ∈ U := z.im_pos
    have hX : M (1 : ℂ) = (1, 0) := rfl
    have hY : M I = (0, 1) := rfl
    have h₁ := hSecond z hz 1 D.dX (by simpa only [hX] using D.hasFDerivAt_x)
    have h₂ := hSecond z hz I D.dY (by simpa only [hY] using D.hasFDerivAt_y)
    have hVal : D.value (M z) = F z := by simpa [G, Function.comp_apply] using hEq z hz
    have hEin := D.eigen (M z) (hMap hz)
    unfold R9MS.cuspPositiveLaplacianAt
    change (-z.im ^ 2 : ℝ) • (fderiv ℝ (fun x => fderiv ℝ G x 1) z 1 +
      fderiv ℝ (fun x => fderiv ℝ G x I) z I) = _
    rw [h₁, h₂, hX, hY, Complex.real_smul]
    push_cast
    exact hEin.trans (congrArg (ell * ·) hVal)

end
end Goldbach.Dyadic2k.HighModulus.R14
end

/- Source module R14RegRows

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14
open Set Filter R10Petersson R13Mass

open BilateralLocal.Petersson.Window

open scoped Topology UpperHalfPlane
noncomputable section
variable {N : ℕ} [NeZero N]

def rowParam (t : ℝ) : ℂ := 1/2 + (t:ℂ)*Complex.I

def rowIndex (p : Index) : ℤ := p.1.val * p.2.val

theorem row_ne (p : Index) : rowIndex p ≠ 0 :=
  mul_ne_zero (Int.ofNat_ne_zero.mpr p.1.property.ne') p.2.property

theorem row_size (p : Index) : ((rowIndex p).natAbs:ℝ) = size p := by
  rw [rowIndex,Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul]
  simp [size]

def rowCoeff (Φ : Weight N) (t : ℝ) (p : Index) :=
  factor Φ (rowParam t) p * (Real.sqrt N:ℂ)

theorem row_coeff_bound {Φ : Weight N} {B : ℝ} (h : ∀ c d, ‖Φ c d‖ ≤ B) (t : ℝ) (p : Index) :
    ‖rowCoeff Φ t p‖ ≤ 2*B*Real.sqrt N := by
  have hc := zero_lt_one.trans_le (c_one p)
  have hm := zero_lt_one.trans_le (m_one p)
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hr : 0 < |(p.2.val:ℝ)| / ((N:ℝ)*p.1.val) := by positivity
  rw [rowCoeff,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    factor,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_cpow_eq_rpow_re_of_pos hr]
  rw [show (rowParam t-1/2).re = 0 by simp [rowParam],Real.rpow_zero,mul_one]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (coeff_bound h _ _) (by norm_num))
    (Real.sqrt_nonneg _)

abbrev rowEig (t : ℝ) : ℂ := ((1/4 + t^2:ℝ):ℂ)

def rowMode (Φ : Weight N) (t : ℝ) (p : Index) : EisensteinCoordinateEigenData (rowEig t) :=
  (eisensteinWhittakerCoordinateData t (rowIndex p) (row_ne p)).constMul (rowCoeff Φ t p)

theorem eigen_row_value (Φ : Weight N) (z : ℍ) (t : ℝ) (p : Index) :
    (rowMode Φ t p).value (z.re / N,z.im / N) = mode Φ z (rowParam t) p := by
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hf := freq_pos N p
  have ht : rowParam t - 1/2 = t * Complex.I := by unfold rowParam;ring
  have hx : 2 * Real.pi * ((rowIndex p).natAbs:ℝ) * (z.im / N) =
      2 * Real.pi * freq N p * z.im := by rw [row_size];unfold freq size;ring
  have hs : Real.sqrt N * Real.sqrt (z.im / N) = Real.sqrt z.im := by
    rw [← Real.sqrt_mul hN.le,mul_div_cancel₀ _ hN.ne']
  change rowCoeff Φ t p * (BilateralLocal.Petersson.cuspPhase (rowIndex p) (z.re/N) *
    (maassWhittaker t (2*Real.pi*(rowIndex p).natAbs) (z.im/N):ℂ)) = _
  rw [maassWhittaker,hx,mode,ht,eisensteinBesselK_imaginary t (by positivity),rowCoeff,Complex.ofReal_mul]
  have hsc := congrArg Complex.ofReal hs
  rw [Complex.ofReal_mul] at hsc
  rw [← hsc]
  change _ = _ * _ * (maassBesselKDerivative t 0 (2*Real.pi*freq N p*z.im):ℂ) *
      BilateralLocal.Petersson.cuspPhase (rowIndex p) (z.re/N)
  ring

theorem row_bound (Φ : Weight N) (t : ℝ) (a : ℝ) (ha : 0 < a) :
    ∃ g : Index → ℝ, Summable g ∧ ∀ p q, a ≤ q.2 →
      ‖(rowMode Φ t p).value q‖ ≤ g p ∧ ‖(rowMode Φ t p).dValue q‖ ≤ g p ∧
      ‖(rowMode Φ t p).dX q‖ ≤ g p ∧ ‖(rowMode Φ t p).dY q‖ ≤ g p := by
  obtain ⟨B,hB,h⟩ := weight_bound Φ
  obtain ⟨C,hC,hc⟩ := eisensteinWhittakerCoordinateData_bound t ha
  let D := 2*B*Real.sqrt N*C*(1+2*Real.pi)^2
  refine ⟨_,(power_sum 2 (mul_pos Real.pi_pos ha)).mul_left D,fun p q hq => ?_⟩
  let F := eisensteinWhittakerCoordinateData t (rowIndex p) (row_ne p)
  let c := 2*Real.pi*size p
  let H := C * (1+c)^2 * Real.exp (-(c*a/2))
  have hb : ‖rowCoeff Φ t p‖ * H ≤ D * (size p ^ 2 * Real.exp (-(Real.pi*a) * size p)) := by
    have hh := size_one p
    have ht' : c * a / 2 = Real.pi * a * size p := by unfold c;ring
    have ht'' : 0 < c := by unfold c; have := size_pos p; positivity
    have hq : 1+c ≤ (1+2*Real.pi)*size p := by unfold c;linarith
    unfold H
    rw [ht', neg_mul]
    calc
      _ ≤ (2*B*Real.sqrt N)*(C * ((1+2*Real.pi)*size p)^2 *
          Real.exp (-(Real.pi*a*size p))) := by gcongr; exact row_coeff_bound h t p
      _ = _ := by unfold D;ring
  have hu := hc (rowIndex p) (row_ne p) q hq
  dsimp only at hu
  rw [row_size] at hu
  have aux (v : ℝ) (hv : v ≤ H) := (mul_le_mul_of_nonneg_left hv (norm_nonneg (rowCoeff Φ t p))).trans hb
  simp only [rowMode,EisensteinCoordinateEigenData.constMul,norm_mul,norm_smul]
  exact ⟨aux _ hu.1,aux _ hu.2.1,aux _ hu.2.2.1,aux _ hu.2.2.2⟩

def rowSeries (Φ : Weight N) (t : ℝ) : EisensteinCoordinateEigenData (rowEig t) :=
  EisensteinCoordinateEigenData.series (rowMode Φ t) (row_bound Φ t)

theorem row_series_value (Φ : Weight N) (z : ℍ) (t : ℝ) :
    (rowSeries Φ t).value (z.re / N,z.im / N) = tail Φ z (rowParam t) :=
  tsum_congr (eigen_row_value Φ z t)

end
end Goldbach.Dyadic2k.HighModulus.R14
end

/- Source module R14RegChart

-/
set_option maxHeartbeats 1600000 in
section
namespace Goldbach.Dyadic2k.HighModulus.R14
open Set Filter R10Petersson MeasureTheory R9MS BilateralLocal.Petersson
open scoped Topology UpperHalfPlane MatrixGroups
noncomputable section
variable {N : ℕ} [NeZero N]

def rowFamily (Φ : Weight N) (b : ℝ → ℂ) (t : ℝ) (z : ℍ) :=
  b t * completed Φ z (rowParam t)

theorem row_im (t : ℝ) : (rowParam t).im = t := by simp [rowParam]

theorem row_eigen (t : ℝ) : rowParam t * (1 - rowParam t) = rowEig t := by
  unfold rowParam rowEig
  push_cast
  linear_combination - (t:ℂ)^2 * Complex.I_sq

def rowData (Φ : Weight N) (t : ℝ) : EisensteinCoordinateEigenData (rowEig t) :=
  let A := (eisensteinPowerCoordinateData (rowParam t) _ (row_eigen t)).constMul
    (inTerm Φ (rowParam t))
  let B := (eisensteinPowerCoordinateData (1-rowParam t) (rowEig t)
    (by rw [sub_sub_cancel,mul_comm,row_eigen])).constMul (outTerm Φ (rowParam t))
  let C := (rowSeries Φ t).affine ((N:ℝ)⁻¹) 0 (by exact inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N)))
  (A.add B).add C

theorem rowData_value (Φ : Weight N) (t : ℝ) (p : ℝ × ℝ) (hp : 0 < p.2) :
    (rowData Φ t).value p = completed Φ (BilateralLocal.Petersson.upperFromCoordinates p) (rowParam t) := by
  let z := BilateralLocal.Petersson.upperFromCoordinates p
  have hx : z.re = p.1 := by
    unfold z BilateralLocal.Petersson.upperFromCoordinates
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z:=⟨p.1,p.2⟩) hp]
    rfl
  have hy : z.im = p.2 := by
    unfold z BilateralLocal.Petersson.upperFromCoordinates
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z:=⟨p.1,p.2⟩) hp]
    rfl
  change inTerm Φ (rowParam t) * (p.2:ℂ)^(rowParam t) +
    outTerm Φ (rowParam t) * (p.2:ℂ)^(1-rowParam t) +
    (rowSeries Φ t).value ((N:ℝ)⁻¹*p.1 + 0,(N:ℝ)⁻¹*p.2) = completed Φ z (rowParam t)
  rw [completed,←row_series_value,hx,hy,add_zero,←div_eq_inv_mul,←div_eq_inv_mul]

theorem completed_chart (Φ : Weight N) (t : ℝ) :
    ContDiffOn ℝ 2 ((fun z => completed Φ z (rowParam t)) ∘ UpperHalfPlane.ofComplex)
        {z : ℂ | 0 < z.im} ∧
    ∀ z, R9MS.cuspPositiveLaplacianAt (fun w => completed Φ w (rowParam t)) z =
      (1/4+(t:ℂ)^2)*completed Φ z (rowParam t) := by
  have h := (rowData Φ t).chart (F:=fun w => completed Φ w (rowParam t)) (rowData_value Φ t)
  simpa only [rowEig,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_pow,Complex.ofReal_ofNat] using h

theorem completed_continuous (Φ : Weight N) (t : ℝ) :
    Continuous (fun z => completed Φ z (rowParam t)) := by
  simpa only [Function.comp_def, UpperHalfPlane.ofComplex_apply] using
    (completed_chart Φ t).1.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
      (fun z => z.im_pos)

theorem row_ambient {Φ : Weight N} (h : Even Φ) (hi : Invariant Φ) (b : ℝ → ℂ)
    {t : ℝ} (ht : 0 < t) : Ambient N t (rowFamily Φ b t) := by
  have hC := ((rowData Φ t).constMul (b t)).chart (F:=rowFamily Φ b t)
    (fun p hp => congrArg (b t * ·) (rowData_value Φ t p hp))
  refine ⟨?_,hC.1,?_⟩
  · rintro ⟨_,g,hg,rfl⟩ z
    exact hi.level h (s:=rowParam t) (by rwa [row_im]) (b t) g hg z
  · simpa only [rowEig,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_one,
      Complex.ofReal_pow,Complex.ofReal_ofNat] using hC.2

private theorem row_meas_aux {F : ℍ → ℝ → ℂ} {b : ℝ → ℂ} (hb : Measurable b)
    (hx : ∀ t, Continuous (fun z => F z t)) (ht : ∀ z, Measurable (F z)) :
    Measurable (Function.uncurry (fun t z => b t * F z t)) := by
  have hg := measurable_uncurry_of_continuous_of_measurable (u:=F) hx ht
  exact (hb.comp measurable_fst).mul (hg.comp measurable_swap)

theorem row_measurable (Φ : Weight N) {b : ℝ → ℂ} (hb : Measurable b) :
    Measurable (Function.uncurry (rowFamily Φ b)) := by
  have hm (z : ℍ) : Measurable (fun t => completed Φ z (rowParam t)) := by
    apply measurable_of_continuousOn_compl_singleton (0:ℝ)
    intro t ht
    have hne : (rowParam t).im ≠ 0 := by rw [row_im];exact ht
    have hp : Continuous rowParam := by unfold rowParam;fun_prop
    exact ((completed_analytic Φ z _ hne).continuousAt.comp hp.continuousAt).continuousWithinAt
  exact row_meas_aux (F:=fun z t => completed Φ z (rowParam t)) hb (completed_continuous Φ) hm

end
end Goldbach.Dyadic2k.HighModulus.R14
end

/- Source module R14Weight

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

def Mode (χ : DirichletCharacter ℂ N) (f : Label N → ℂ) : Prop :=
  ∀ (u : (ZMod N)ˣ) c, f (move u c) = χ u * f c

variable {χ : DirichletCharacter ℂ N} {f : Label N → ℂ}

theorem Mode.second (h : Mode χ f) (u : (ZMod N)ˣ) (x y : ZMod N) :
    weight f x (y*u) = χ u * weight f x y := by
  change extend f (scale u (x,y)) = χ u * extend f (x,y)
  rw [extend_scale]
  unfold extend
  split
  · exact h _ _
  · rw [mul_zero]

theorem Mode.first (h : Mode χ f) (u : (ZMod N)ˣ) (x y : ZMod N) :
    weight f (x*u) y = χ u * weight f x y := by
  rw [← h.second u x y]
  symm
  apply extend_eq
  rw [related_iff]
  exact ⟨u,0,by simp [mul_assoc]⟩

theorem Mode.both (h : Mode χ f) (u : (ZMod N)ˣ) (x y : ZMod N) :
    weight f (x*u) (y*u) = (χ^2) u * weight f x y := by
  rw [h.first,h.second,sq,MulChar.mul_apply,mul_assoc]

theorem Mode.axis (h : Mode χ f) (hN : Odd N) :
    Two.Axis (weight f) (χ 2) := by
  have hu : IsUnit (2:ZMod N) := by
    simpa using (ZMod.isUnit_iff_coprime 2 N).mpr hN.coprime_two_left
  refine ⟨χ.unit_norm_eq_one hu.unit,?_,?_,?_⟩
  · intro x y;rw [mul_comm];exact h.first hu.unit x y
  · intro x y;rw [mul_comm];exact h.second hu.unit x y
  intro x y
  symm
  apply extend_eq
  rw [related_iff]
  exact ⟨1,1,by simp⟩

theorem Mode.base (h : Mode χ f) (hN : Odd N) (b : ℝ → ℂ) {t : ℝ} (ht : 0 < t) :
    R8Spectrum.R8Induced N t (rowFamily (weight f) b t) := by
  have hs : 0 < (rowParam t).im := by rwa [row_im]
  have hr : (rowParam t).re = 1/2 := by simp [rowParam]
  have he := channel_of_rows (weight_inv f) (weight_even f) (h.axis hN) hs hr
    (b t) (continuous_const.mul (completed_continuous _ t))
  rw [row_im] at he
  exact he
end Cusps
end R14
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R14Incoming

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

theorem image_primitive {p : Pair N} (h : image p) : IsCoprime p.1 p.2 := by
  obtain ⟨c,g,rfl⟩ := h
  unfold row
  rw [← bottom_mul]
  exact (ModularGroup.bottom_row_coprime _).map (Int.castRingHom (ZMod N))

theorem weight_zero (f : Label N → ℂ) (g : SL(2,ℤ)) {x : ZMod N} (hx : ¬ IsUnit x) :
    translate (weight f) g 0 x = 0 := by
  simp only [translate,zero_mul,zero_add,weight]
  unfold extend
  split
  next h =>
    obtain ⟨a,b,he⟩ := image_primitive h
    exfalso
    apply hx
    let y : ZMod N := a * g⁻¹ 1 0 + b * g⁻¹ 1 1
    have hxy : x*y = 1 := by
      change a*(x*g⁻¹ 1 0)+b*(x*g⁻¹ 1 1) = 1 at he
      unfold y
      rw [← he]
      ring
    exact ⟨⟨x,y,hxy,(mul_comm _ _).trans hxy⟩,rfl⟩
  rfl

variable {χ : DirichletCharacter ℂ N} {f : Label N → ℂ}

theorem Mode.at_cusp (h : Mode χ f) (g : SL(2,ℤ)) (x : ZMod N) :
    translate (weight f) g 0 x = (χ^2) x * f (gamma0CuspAt N g) := by
  by_cases hx : IsUnit x
  · rw [← weight_cusp f g]
    obtain ⟨u,rfl⟩ := hx
    simp only [translate,zero_mul,zero_add,one_mul]
    rw [mul_comm (u:ZMod N),mul_comm (u:ZMod N)]
    exact h.both u _ _
  rw [weight_zero f g hx,MulChar.map_nonunit _ hx,zero_mul]

theorem Mode.incoming (h : Mode χ f) (g : SL(2,ℤ)) (s : ℂ) :
    inTerm (translate (weight f) g) s =
      ZMod.completedLFunction (fun x => (χ^2) x * f (gamma0CuspAt N g)) (2*s) := by
  unfold inTerm
  rw [funext (h.at_cusp g)]
end Cusps
end R14
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R14Character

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
open scoped InnerProductSpace Classical
abbrev Space (N : ℕ) := EuclideanSpace ℂ (Label N)
abbrev Char (N : ℕ) := DirichletCharacter ℂ N
variable [Fintype (Label N)]

def component (χ : Char N) : Submodule ℂ (Space N) :=
  { carrier := {v | Mode χ (fun c => v c)}
  , add_mem' := by
      intro x y hx hy u c
      simp only [PiLp.add_apply,hx u c,hy u c,mul_add]
  , zero_mem' := fun _ _ => by simp
  , smul_mem' := by
      intro a x hx u c
      simp only [PiLp.smul_apply,hx u c,smul_eq_mul]
      ring
  }

def part (χ : Char N) (v : Space N) : Space N :=
  WithLp.toLp 2 (fun c => ∑ u : (ZMod N)ˣ, χ u * v (move u⁻¹ c))

theorem part_mem (χ : Char N) (v : Space N) : part χ v ∈ component χ := by
  intro a c
  change (∑ u : (ZMod N)ˣ, χ u * v (move u⁻¹ (move a c))) =
    χ a * ∑ u : (ZMod N)ˣ, χ u * v (move u⁻¹ c)
  rw [← Equiv.sum_comp (Equiv.mulLeft a) (fun u : (ZMod N)ˣ => χ u * v (move u⁻¹ (move a c))),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp only [Equiv.coe_mulLeft,Units.val_mul,map_mul,mul_assoc,← move_mul,
    dyadicClosureGlobalMulInvRev,inv_mul_cancel, mul_one]

theorem parts_sum (v : Space N) :
    (∑ χ : Char N, part χ v) = (N.totient:ℂ) • v := by
  ext c
  simp only [WithLp.ofLp_sum,Finset.sum_apply,part,PiLp.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,DirichletCharacter.sum_characters_eq]
  rw [Finset.sum_eq_single (1:(ZMod N)ˣ)]
  · simp
  · intro u _ hu
    have hn : (u : ZMod N) ≠ 1 := fun he => hu (Units.ext he)
    simp [hn]
  · simp

theorem total : (⨆ χ : Char N, component χ) = ⊤ := by
  refine top_unique ?_
  intro v _
  let K := ⨆ χ : Char N, component χ
  have hv : (N.totient:ℂ) • v ∈ K := by
    rw [← parts_sum]
    exact K.sum_mem fun χ _ => (le_iSup component χ) (part_mem χ v)
  have hn : (N.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos _)).ne'
  simpa only [inv_smul_smul₀ hn] using K.smul_mem (N.totient:ℂ)⁻¹ hv

theorem orthogonal : OrthogonalFamily ℂ (fun χ : Char N => ↥(component χ))
    (fun χ => (component χ).subtypeₗᵢ) := by
  intro χ ψ hne x y
  have hh (u : (ZMod N)ˣ) : ⟪x.val,y.val⟫_ℂ = ψ u * conj (χ u) * ⟪x.val,y.val⟫_ℂ := by
    rw [PiLp.inner_apply,Finset.mul_sum]
    conv_lhs => rw [← Equiv.sum_comp (perm u) (fun c => ⟪x.val c,y.val c⟫_ℂ)]
    apply Finset.sum_congr rfl
    intro c _
    change ⟪x.val (move u c),y.val (move u c)⟫_ℂ = _
    rw [show x.val (move u c) = χ u * x.val c from x.property u c,
      show y.val (move u c) = ψ u * y.val c from y.property u c,
      RCLike.inner_apply,RCLike.inner_apply,map_mul]
    ring
  by_contra hz
  refine hne (MulChar.ext fun u => ?_)
  have hu : (1:ℂ) = ψ u * conj (χ u) := mul_right_cancel₀ hz ((one_mul _).trans (hh u))
  rw [← Complex.inv_eq_conj (χ.unit_norm_eq_one u),← div_eq_mul_inv] at hu
  have hn : χ u ≠ 0 := by intro h;simpa [h] using χ.unit_norm_eq_one u
  exact (one_mul _).symm.trans ((eq_div_iff hn).mp hu)

end Cusps
end R14
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R14Unitary

-/
set_option maxHeartbeats 1600000 in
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
open scoped InnerProductSpace Classical
variable [Fintype (Label N)]

theorem internal : DirectSum.IsInternal (component (N:=N)) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨orthogonal.independent,total⟩

structure Frame (N : ℕ) [NeZero N] [Fintype (Label N)] where
  basis : OrthonormalBasis (Label N) ℂ (Space N)
  χ : Label N → Char N
  eigen : ∀ i, Mode (χ i) (basis i)

theorem joint {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (A : Y → Submodule ℂ (EuclideanSpace ℂ X))
    (h : DirectSum.IsInternal A)
    (ho : OrthogonalFamily ℂ (fun i => ↥(A i)) fun i => (A i).subtypeₗᵢ) :
    ∃ (Q : OrthonormalBasis X ℂ (EuclideanSpace ℂ X)) (l : X → Y), ∀ i, Q i ∈ A (l i) := by
  let B := fun i : Y => stdOrthonormalBasis ℂ (A i)
  let H := DirectSum.IsInternal.collectedOrthonormalBasis (A:=A) ho h B
  let I := Σ i : Y, Fin (Module.finrank ℂ (A i))
  have he : Fintype.card I = Fintype.card X :=
    (Module.finrank_eq_card_basis H.toBasis).symm.trans finrank_euclideanSpace
  let e := Fintype.equivOfCardEq he
  refine ⟨H.reindex e,fun i => (e.symm i).1,fun i => ?_⟩
  rw [OrthonormalBasis.reindex_apply]
  exact h.collectedOrthonormalBasis_mem ho B (e.symm i)

theorem exists_frame : Nonempty (Frame N) := by
  obtain ⟨B,l,h⟩ := joint (X:=Label N) (Y:=Char N) component
    (internal (N:=N)) (orthogonal (N:=N))
  exact ⟨⟨B,l,h⟩⟩

namespace Frame
variable (B : Frame N)
def U (i j : Label N) : ℂ := B.basis i j

theorem rows (i j : Label N) :
    ∑ k, conj (B.U i k)*B.U j k = if i=j then 1 else 0 := by
  refine Eq.trans ?_ (orthonormal_iff_ite.mp B.basis.orthonormal i j)
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [RCLike.inner_apply,mul_comm];rfl

theorem columns (i j : Label N) :
    ∑ k, conj (B.U k i)*B.U k j = if i=j then 1 else 0 := by
  let v := fun l : Label N => EuclideanSpace.single l (1:ℂ)
  have h := B.basis.sum_inner_mul_inner (v j) (v i)
  unfold v at h
  simp only [EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right,map_one,one_mul] at h
  rw [Finset.sum_congr rfl (fun k _ => mul_comm (conj (B.U k i)) (B.U k j))]
  unfold U
  rw [h]
  simp [EuclideanSpace.single,PiLp.single_apply]
end Frame
end Cusps
end R14
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R14Denominator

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
def factor (χ : DirichletCharacter ℂ N) (s : ℂ) :=
  DirichletCharacter.completedLFunction (χ^2) (2*s)

theorem factor_ne (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1/2 ≤ s.re) (he : s ≠ 1/2) :
    factor χ s ≠ 0 := by
  have h : 2*s ≠ 1 := by
    intro hh
    exact he ((eq_div_iff (by norm_num : (2:ℂ) ≠ 0)).mpr ((mul_comm _ _).trans hh))
  apply DirichletCharacter.completedLFunction_ne_zero_of_one_le_re _ (.inr h)
  simp [Complex.mul_re]
  linarith

theorem pull_constant (F : ZMod N → ℂ) (a s : ℂ) :
    ZMod.completedLFunction (fun x => F x * a) s = ZMod.completedLFunction F s * a := by
  unfold ZMod.completedLFunction
  rw [add_mul,mul_assoc,mul_assoc _ (∑ _ : ZMod N, _) a]
  simp only [Finset.sum_mul,mul_right_comm _ a]

theorem Mode.in_term {χ : DirichletCharacter ℂ N} {f : Label N → ℂ}
    (h : Mode χ f) (g : SL(2,ℤ)) (s : ℂ) :
    inTerm (translate (weight f) g) s = factor χ s * f (gamma0CuspAt N g) := by
  rw [h.incoming,pull_constant (fun x => (χ^2) x)]
  rfl
end Cusps
end R14
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R14MellinProfile

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14Mellin

open Asymptotics Complex Filter MeasureTheory Set
open scoped FourierTransform ContDiff Topology

noncomputable section

  
def eisensteinHeightMellin (V : ℝ → ℂ) (s : ℂ) : ℂ := mellin V (-s)

theorem differentiable_eisensteinHeightMellin {V : ℝ → ℂ} (hV : Continuous V)
    {a b : ℝ} (ha : 0 < a) (hSupp : ∀ y ∉ Icc a b, V y = 0) :
    Differentiable ℂ (eisensteinHeightMellin V) := by
  have hLoc : LocallyIntegrableOn V (Ioi (0 : ℝ)) volume := hV.locallyIntegrable.locallyIntegrableOn _
  have hTop : ∀ᶠ y : ℝ in atTop, V y = 0 :=
    (eventually_gt_atTop b).mono fun y hy => hSupp y (fun h => hy.not_ge h.2)
  have hBot : ∀ᶠ y : ℝ in 𝓝[>] 0, V y = 0 := by
    have h : ∀ᶠ y : ℝ in 𝓝 0, y < a := Iio_mem_nhds ha
    exact (h.filter_mono nhdsWithin_le_nhds).mono fun y hy => hSupp y (fun h' => hy.not_ge h'.1)
  have hDiff : Differentiable ℂ (mellin V) := by
    intro s
    exact mellin_differentiableAt_of_isBigO_rpow hLoc
      (IsBigO.of_bound 0 (hTop.mono fun y hy => by simp [hy])) (lt_add_one s.re)
      (IsBigO.of_bound 0 (hBot.mono fun y hy => by simp [hy])) (sub_lt_self _ zero_lt_one)
  exact hDiff.comp differentiable_neg

theorem eisensteinHeight_mellinConvergent {V : ℝ → ℂ} (hV : Continuous V)
    {a b : ℝ} (ha : 0 < a) (hSupp : ∀ y ∉ Icc a b, V y = 0) (s : ℂ) :
    MellinConvergent V s := by
  let F (t : ℝ) : ℂ := (t : ℂ) ^ (s - 1) • V t
  have hC : ContinuousOn F (Icc a b) := by
    have hT (t : ℝ) (ht : t ∈ Icc a b) :
        F t = Complex.exp ((Real.log t : ℂ) * (s - 1)) • V t := by
      have hp := ha.trans_le ht.1
      dsimp only [F]
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'), ← Complex.ofReal_log hp.le]
    have hLog : ContinuousOn Real.log (Icc a b) :=
      fun t ht => (Real.continuousAt_log (ha.trans_le ht.1).ne').continuousWithinAt
    have hPow : ContinuousOn (fun t : ℝ => Complex.exp ((Real.log t : ℂ) * (s - 1))) (Icc a b) :=
      Complex.continuous_exp.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn hLog).mul_const _)
    exact (hPow.smul hV.continuousOn).congr hT
  have hInt : IntegrableOn F (Icc a b) volume := hC.integrableOn_compact isCompact_Icc
  have hZero : IntegrableOn F (Ioi (0 : ℝ) \ Icc a b) volume := by
    have h₀ : Integrable (fun _ : ℝ => (0 : ℂ)) (volume.restrict (Ioi (0 : ℝ) \ Icc a b)) :=
      integrable_zero _ _ _
    refine h₀.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.diff measurableSet_Icc)] with t ht
    simp [F, hSupp t ht.2]
  have hSub : Icc a b ⊆ Ioi (0 : ℝ) := fun _ ht => ha.trans_le ht.1
  change IntegrableOn F (Ioi 0) volume
  simpa only [union_sdiff_cancel hSub] using hInt.union hZero

private theorem eisensteinHeight_logProfile_hasCompactSupport {V : ℝ → ℂ}
    {a b : ℝ} (ha : 0 < a) (hSupp : ∀ y ∉ Icc a b, V y = 0) (σ : ℝ) :
    HasCompactSupport (fun x : ℝ => Real.exp (-σ * x) • V (Real.exp (-x))) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -Real.log b) (b := -Real.log a))
  intro x hx
  have hV₀ : V (Real.exp (-x)) ≠ 0 := fun h => hx (by simp [h])
  have hx' : Real.exp (-x) ∈ Icc a b := by
    by_contra hn
    exact hV₀ (hSupp _ hn)
  have hLower := Real.log_le_log ha hx'.1
  have hUpper := Real.log_le_log (Real.exp_pos (-x)) hx'.2
  rw [Real.log_exp] at hLower hUpper
  exact ⟨by linarith, by linarith⟩

theorem eisensteinHeight_mellinVerticalIntegrable {V : ℝ → ℂ} (hV : ContDiff ℝ ∞ V)
    {a b : ℝ} (ha : 0 < a) (hSupp : ∀ y ∉ Icc a b, V y = 0) (σ : ℝ) :
    VerticalIntegrable (mellin V) σ := by
  let g (x : ℝ) : ℂ := Real.exp (-σ * x) • V (Real.exp (-x))
  have hg : ContDiff ℝ ∞ g := by
    have hE : ContDiff ℝ ∞ (fun x : ℝ => Real.exp (-σ * x)) := by fun_prop
    have hP : ContDiff ℝ ∞ (fun x : ℝ => Real.exp (-x)) := by fun_prop
    exact hE.smul (hV.comp hP)
  let S := (eisensteinHeight_logProfile_hasCompactSupport ha hSupp σ).toSchwartzMap hg
  have hF : Integrable (𝓕 g) := by
    have h : Integrable (((𝓕 S : SchwartzMap ℝ ℂ) : ℝ → ℂ)) volume := (𝓕 S).integrable
    rwa [SchwartzMap.fourier_coe] at h
  have hC : (2 * Real.pi) ≠ 0 := (mul_pos (by norm_num) Real.pi_pos).ne'
  have hScale : Integrable (fun t : ℝ => 𝓕 g (t / (2 * Real.pi))) := by
    simpa only [div_eq_mul_inv] using hF.comp_mul_right' (inv_ne_zero hC)
  refine hScale.congr (Eventually.of_forall fun t => ?_)
  change 𝓕 g (t / (2 * Real.pi)) = mellin V ((σ : ℂ) + (t : ℂ) * I)
  rw [mellin_eq_fourier]
  simp [g, Complex.mul_re, Complex.mul_im]

theorem eisensteinHeightMellin_verticalIntegrable {V : ℝ → ℂ} (hV : ContDiff ℝ ∞ V)
    {a b : ℝ} (ha : 0 < a) (hSupp : ∀ y ∉ Icc a b, V y = 0) (σ : ℝ) :
    VerticalIntegrable (eisensteinHeightMellin V) σ := by
  have h := eisensteinHeight_mellinVerticalIntegrable hV ha hSupp (-σ)
  change Integrable (fun t : ℝ => mellin V (((-σ : ℝ) : ℂ) + (t : ℂ) * I)) at h
  have h' := h.comp_neg
  change Integrable (fun t : ℝ => mellin V (-((σ : ℂ) + (t : ℂ) * I)))
  refine h'.congr (Eventually.of_forall fun t => ?_)
  change mellin V (((-σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I) = mellin V (-((σ : ℂ) + (t : ℂ) * I))
  simp only [Complex.ofReal_neg, neg_mul, neg_add]

 
 
theorem eisensteinHeight_mellin_inversion {V : ℝ → ℂ} (hV : ContDiff ℝ ∞ V)
    {a b : ℝ} (ha : 0 < a) (hSupp : ∀ y ∉ Icc a b, V y = 0) (σ : ℝ)
    {y : ℝ} (hy : 0 < y) :
    V y = (1 / (2 * Real.pi)) • ∫ t : ℝ, eisensteinHeightMellin V ((σ : ℂ) + (t : ℂ) * I) *
      (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) := by
  rw [← mellinInv_mellin_eq (-σ) V hy (eisensteinHeight_mellinConvergent hV.continuous ha hSupp _)
    (eisensteinHeight_mellinVerticalIntegrable hV ha hSupp (-σ)) hV.continuous.continuousAt, mellinInv]
  congr 1
  rw [← integral_neg_eq_self (f := fun t : ℝ =>
    (y : ℂ) ^ (-(((-σ : ℝ) : ℂ) + (t : ℂ) * I)) • mellin V (((-σ : ℝ) : ℂ) + (t : ℂ) * I))]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    simp only [Complex.ofReal_neg, neg_mul, ← neg_add, neg_neg, smul_eq_mul, eisensteinHeightMellin]
    exact mul_comm _ _

end
end Goldbach.Dyadic2k.HighModulus.R14Mellin
end

/- Source module R14MellinDecay

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14Mellin

open Complex Filter MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

private theorem mellin_eq_heightIcc {V : ℝ → ℂ} {a b : ℝ} (ha : 0 < a)
    (hSupp : ∀ y ∉ Icc a b, V y = 0) (s : ℂ) :
    mellin V s = ∫ y in Icc a b, (y : ℂ) ^ (s - 1) * V y := by
  have hFull : (∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (s - 1) * V y) =
      ∫ y : ℝ, (y : ℂ) ^ (s - 1) * V y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    exact fun t ht => by simp [hSupp t (fun hp => ht (ha.trans_le hp.1))]
  have hIcc : (∫ y in Icc a b, (y : ℂ) ^ (s - 1) * V y) =
      ∫ y : ℝ, (y : ℂ) ^ (s - 1) * V y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    exact fun t ht => by simp [hSupp t ht]
  exact hFull.trans hIcc.symm

private theorem mellin_eq_heightInterval {V : ℝ → ℂ} {α β a b : ℝ} (ha : 0 < a)
    (hαa : α < a) (hβb : b ≤ β) (hαβ : α ≤ β) (hSupp : ∀ y ∉ Icc a b, V y = 0) (s : ℂ) :
    mellin V s = ∫ y in α..β, (y : ℂ) ^ (s - 1) * V y := by
  rw [mellin_eq_heightIcc ha hSupp, intervalIntegral.integral_of_le hαβ]
  have hEq (S : Set ℝ) (hSub : Icc a b ⊆ S) :
      (∫ y in S, (y : ℂ) ^ (s - 1) * V y) = ∫ y : ℝ, (y : ℂ) ^ (s - 1) * V y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
      simp [hSupp t (fun hp => ht (hSub hp))]
  exact (hEq _ subset_rfl).trans ((hEq (Ioc α β) fun _ hp => ⟨hαa.trans_le hp.1, hp.2.trans hβb⟩).symm)

private theorem continuousAt_mellin_cpow (s : ℂ) {y : ℝ} (hy : 0 < y) :
    ContinuousAt (fun t : ℝ => (t : ℂ) ^ s) y := by
  by_cases hs : s = 0
  · simpa only [hs, Complex.cpow_zero] using (continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℂ)) y)
  · exact (hasDerivAt_ofReal_cpow_const hy.ne' hs).continuousAt

theorem eisensteinHeight_deriv_support {V : ℝ → ℂ} {a b : ℝ}
    (hSupp : ∀ y ∉ Icc a b, V y = 0) (y : ℝ) (hy : y ∉ Icc a b) :
    deriv V y = 0 := by
  have h : V =ᶠ[𝓝 y] (fun _ => 0) := by
    have hNear : ∀ᶠ t in 𝓝 y, t ∉ Icc a b := (isClosed_Icc.isOpen_compl).mem_nhds hy
    exact hNear.mono fun t ht => hSupp t ht
  rw [h.deriv_eq, deriv_const]

theorem mellin_height_integration_by_parts {V : ℝ → ℂ} (hV : ContDiff ℝ ∞ V)
    {a b : ℝ} (ha : 0 < a) (hSupp : ∀ y ∉ Icc a b, V y = 0) {s : ℂ} (hs : s ≠ 0) :
    s * mellin V s = -mellin (deriv V) (s + 1) := by
  let α := a / 2
  let β := max (a + 1) (b + 1)
  have hα : 0 < α := half_pos ha
  have hαa : α < a := half_lt_self ha
  have hβb : b < β := (lt_add_one b).trans_le (le_max_right _ _)
  have hβa : a < β := (lt_add_one a).trans_le (le_max_left _ _)
  have hαβ : α ≤ β := (hαa.trans hβa).le
  have hY : ∀ y ∈ uIcc α β, 0 < y := by
    intro y hy
    rw [uIcc_of_le hαβ] at hy
    exact hα.trans_le hy.1
  have hD : ∀ y ∈ uIcc α β, HasDerivAt V (deriv V y) y :=
    fun y _ => (hV.differentiable (by simp) y).hasDerivAt
  have hP : ∀ y ∈ uIcc α β, HasDerivAt (fun t : ℝ => (t : ℂ) ^ s)
      (s * (y : ℂ) ^ (s - 1)) y := fun y hy => hasDerivAt_ofReal_cpow_const (hY y hy).ne' hs
  have hDc : Continuous (deriv V) := hV.continuous_deriv (by simp)
  have hPc : ContinuousOn (fun y : ℝ => s * (y : ℂ) ^ (s - 1)) (uIcc α β) :=
    fun y hy => ((continuousAt_mellin_cpow (s - 1) (hY y hy)).const_mul s).continuousWithinAt
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hD hP
    (hDc.intervalIntegrable α β) hPc.intervalIntegrable
  have hVα : V α = 0 := hSupp α (fun ht => hαa.not_ge ht.1)
  have hVβ : V β = 0 := hSupp β (fun ht => hβb.not_ge ht.2)
  have hComp (y : ℝ) : V y * (s * (y : ℂ) ^ (s - 1)) = s * ((y : ℂ) ^ (s - 1) * V y) := by ring
  simp_rw [hComp] at h
  rw [intervalIntegral.integral_const_mul, hVβ, hVα, zero_mul, zero_mul, sub_self, zero_sub] at h
  rw [mellin_eq_heightInterval ha hαa hβb.le hαβ hSupp,
    mellin_eq_heightInterval ha hαa hβb.le hαβ (fun y hy => eisensteinHeight_deriv_support hSupp y hy), add_sub_cancel_right]
  have h' (y : ℝ) : deriv V y * (y : ℂ) ^ s = (y : ℂ) ^ s * deriv V y := mul_comm _ _
  simp_rw [h'] at h
  exact h

private theorem eisensteinHeightMellin_bound_in_strip {V : ℝ → ℂ} (hV : Continuous V)
    {a b : ℝ} (ha : 0 < a) (hSupp : ∀ y ∉ Icc a b, V y = 0) (l u : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, l ≤ s.re → s.re ≤ u → ‖eisensteinHeightMellin V s‖ ≤ C := by
  let D : Set (ℝ × ℝ) := Icc a b ×ˢ Icc l u
  let G (p : ℝ × ℝ) := Real.exp ((-p.2 - 1) * Real.log p.1) * ‖V p.1‖
  have hD : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hLog : ContinuousOn (fun p : ℝ × ℝ => Real.log p.1) D := by
    intro p hp
    exact ((Real.continuousAt_log (ha.trans_le hp.1.1).ne').comp continuous_fst.continuousAt).continuousWithinAt
  have hC : ContinuousOn G D := by
    have ht : Continuous (fun p : ℝ × ℝ => -p.2 - 1) := by fun_prop
    exact (Real.continuous_exp.comp_continuousOn (ht.continuousOn.mul hLog)).mul
      (hV.norm.comp continuous_fst).continuousOn
  obtain ⟨B, hB⟩ := (hD.image_of_continuousOn hC).bddAbove
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  let C := max 0 B
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
  let _ := hμ
  refine ⟨μ.real univ * C, by positivity, fun s hs₁ hs₂ => ?_⟩
  let F (y : ℝ) := (y : ℂ) ^ (-s - 1) * V y
  have hInt : Integrable F μ :=
    (eisensteinHeight_mellinConvergent hV ha hSupp (-s)).mono_set
      (fun _ ht => ha.trans_le ht.1)
  have hBound (y : ℝ) (hy : y ∈ Icc a b) : ‖F y‖ ≤ C := by
    have hp : (y, s.re) ∈ D := ⟨hy, ⟨hs₁, hs₂⟩⟩
    have hG : ‖F y‖ = G (y, s.re) := by
      dsimp only [F, G]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (ha.trans_le hy.1),
        Real.rpow_def_of_pos (ha.trans_le hy.1), Complex.sub_re, Complex.neg_re, Complex.one_re, mul_comm (Real.log y)]
    rw [hG]
    exact (hB (mem_image_of_mem G hp)).trans (le_max_right 0 B)
  have hEq : eisensteinHeightMellin V s = ∫ y, F y ∂μ := mellin_eq_heightIcc ha hSupp (-s)
  rw [hEq]
  calc
    ‖∫ y, F y ∂μ‖ ≤ ∫ y, ‖F y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : ℝ, C ∂μ := integral_mono_ae hInt.norm (integrable_const _) ((ae_restrict_mem measurableSet_Icc).mono hBound)
    _ = μ.real univ * C := by rw [integral_const, smul_eq_mul]

 
 
theorem eisensteinHeightMellin_rapid_decay_in_strip {V : ℝ → ℂ} (hV : ContDiff ℝ ∞ V)
    {a b : ℝ} (ha : 0 < a) (hSupp : ∀ y ∉ Icc a b, V y = 0) (l u : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, l ≤ s.re → s.re ≤ u → 1 ≤ |s.im| →
      ‖eisensteinHeightMellin V s‖ ≤ C / |s.im| ^ n := by
  induction n generalizing V l u with
  | zero =>
    obtain ⟨C, hC, hBound⟩ := eisensteinHeightMellin_bound_in_strip hV.continuous ha hSupp l u
    exact ⟨C, hC, fun s hl hu _ => by simpa using hBound s hl hu⟩
  | succ n hInd =>
    have hDeriv : ContDiff ℝ ∞ (deriv V) := (show ContDiff ℝ (∞ + 1) V from by simpa using hV).deriv'
    obtain ⟨C, hC, hBound⟩ := hInd hDeriv (fun y hy => eisensteinHeight_deriv_support hSupp y hy) (l - 1) (u - 1)
    refine ⟨C, hC, fun s hl hu him => ?_⟩
    have hpos : 0 < |s.im| := zero_lt_one.trans_le him
    have hsn : 0 < ‖s‖ := hpos.trans_le (Complex.abs_im_le_norm s)
    have hs : s ≠ 0 := norm_pos_iff.mp hsn
    have hShift : (-s + 1) = -(s - 1) := by ring
    have hEq : s * eisensteinHeightMellin V s = eisensteinHeightMellin (deriv V) (s - 1) := by
      have h := mellin_height_integration_by_parts hV ha hSupp (s := -s) (neg_ne_zero.mpr hs)
      rw [hShift] at h
      dsimp only [eisensteinHeightMellin]
      linear_combination -h
    have hNorm : ‖eisensteinHeightMellin V s‖ = ‖eisensteinHeightMellin (deriv V) (s - 1)‖ / ‖s‖ := by
      apply (eq_div_iff hsn.ne').mpr
      simpa only [norm_mul, mul_comm] using congrArg norm hEq
    have hB := hBound (s - 1) (by simpa using sub_le_sub_right hl 1) (by simpa using sub_le_sub_right hu 1)
      (by simpa using him)
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at hB
    rw [hNorm]
    refine (div_le_div_of_nonneg_right hB hsn.le).trans ?_
    refine (div_le_div_of_nonneg_left (by positivity) hpos (Complex.abs_im_le_norm s)).trans_eq ?_
    rw [div_div, pow_succ]

end
end Goldbach.Dyadic2k.HighModulus.R14Mellin
end

/- Source module R14MellinContour

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14Mellin
open Complex Filter MeasureTheory Set
open scoped Topology ContDiff
noncomputable section

structure Pole (F : ℂ → ℂ) (R : ℂ) : Prop where
  regular : ∃ G : ℂ → ℂ, (∀ z : ℂ, 1/2 ≤ z.re → AnalyticAt ℂ G z) ∧ G 1 = R ∧
    ∀ z ≠ 1, G z = (z-1)*F z

variable {F : ℂ → ℂ} {R : ℂ} (h : Pole F R)

include h in
theorem Pole.cont (s : ℂ) (hs : 1/2 ≤ s.re) (hne : s ≠ 1) : ContinuousAt F s := by
  obtain ⟨G,hG,_,he⟩ := h.regular
  apply ((hG s hs).continuousAt.div (continuousAt_id.sub (continuousAt_const (y:=1)))
      (show s - 1 ≠ 0 from sub_ne_zero.mpr hne)).congr
  filter_upwards [eventually_ne_nhds hne] with t ht
  change G t / (t-1) = F t
  rw [he t ht,mul_div_cancel_left₀ _ (sub_ne_zero.mpr ht)]

include h in
theorem Pole.regular_part : ∃ G : ℂ → ℂ, (∀ z : ℂ, 1/2 ≤ z.re → AnalyticAt ℂ G z) ∧
    ∀ z ≠ 1, G z = F z - R / (z-1) := by
  obtain ⟨G,hG,h₁,he⟩ := h.regular
  refine ⟨dslope G 1,fun z hz => (hG z hz).dslope 1,fun z hz => ?_⟩
  rw [dslope_of_ne G hz,slope_def_field,h₁,he z hz,sub_div,mul_div_cancel_left₀ _ (sub_ne_zero.mpr hz)]

def mellinRectangleBoundary (F : ℂ → ℂ) (σ τ T : ℝ) : ℂ :=
  (∫ x in σ..τ, F ((x : ℂ) + (-T : ℝ) * I)) -
    (∫ x in σ..τ, F ((x : ℂ) + (T : ℝ) * I)) +
    I * (∫ t in -T..T, F ((τ : ℂ) + (t : ℂ) * I)) -
    I * (∫ t in -T..T, F ((σ : ℂ) + (t : ℂ) * I))

include h in
theorem Pole.rectangle {σ T : ℝ} (hσ : 1 < σ) (hT : 0 < T) :
    mellinRectangleBoundary (fun z => F z - R / (z-1)) (1/2) σ T = 0 := by
  obtain ⟨P, hF, hEq⟩ := h.regular_part
  have hRe : (1 / 2 : ℝ) ≤ σ := by linarith
  have hAnalytic : DifferentiableOn ℂ P (uIcc (1 / 2 : ℝ) σ ×ℂ uIcc (-T) T) := by
    intro s hs
    have h₁ : (1 / 2 : ℝ) ≤ s.re := (uIcc_of_le hRe ▸ hs.1).1
    exact (hF s h₁).differentiableAt.differentiableWithinAt
  have hRect : mellinRectangleBoundary P (1 / 2) σ T = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn P ⟨1 / 2, -T⟩ ⟨σ, T⟩ hAnalytic
    simpa only [mellinRectangleBoundary, smul_eq_mul] using h
  have hLower (x : ℝ) : ((x : ℂ) + (-T : ℝ) * I) ≠ 1 := by
    intro h
    have he := congrArg Complex.im h
    simp [Complex.mul_im, hT.ne'] at he
  have hUpper (x : ℝ) : ((x : ℂ) + (T : ℝ) * I) ≠ 1 := by
    intro h
    have he := congrArg Complex.im h
    simp [Complex.mul_im, hT.ne'] at he
  have hRight (t : ℝ) : ((σ : ℂ) + (t : ℂ) * I) ≠ 1 := by
    intro h
    have he := congrArg Complex.re h
    simp [Complex.mul_re] at he
    linarith
  have hLeft (t : ℝ) : (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) ≠ 1 := by
    intro h
    have he := congrArg Complex.re h
    simp [Complex.mul_re] at he
  unfold mellinRectangleBoundary at hRect ⊢
  simp_rw [hEq _ (hLower _), hEq _ (hUpper _), hEq _ (hRight _), hEq _ (hLeft _)] at hRect
  exact hRect

private theorem mellinPoleVertical (a T : ℝ) (ha : a ≠ 0) :
    (∫ t : ℝ in -T..T, ((a : ℂ) + (t : ℂ) * I)⁻¹) =
      ((2 * Real.arctan (T / a) : ℝ) : ℂ) := by
  let L (t : ℝ) : ℂ := (a : ℂ) + (t : ℂ) * I
  have hL : Continuous L := by dsimp only [L]; fun_prop
  have hN (t : ℝ) : L t ≠ 0 := fun h => ha (by simpa [L, Complex.mul_re] using congrArg Complex.re h)
  have hC := hL.inv₀ hN
  have hI : IntervalIntegrable (fun t : ℝ => (L t)⁻¹) volume (-T) T := hC.intervalIntegrable _ _
  have hSq (t : ℝ) : Complex.normSq (L t) = a ^ 2 + t ^ 2 := by
    simp [Complex.normSq_apply, L, Complex.mul_im, Complex.mul_re, pow_two]
  have hRe (t : ℝ) : ((L t)⁻¹).re = a / (a ^ 2 + t ^ 2) := by
    rw [Complex.inv_re, hSq]
    simp [L, Complex.mul_re]
  have hIm (t : ℝ) : ((L t)⁻¹).im = -(t / (a ^ 2 + t ^ 2)) := by
    rw [Complex.inv_im, hSq, neg_div]
    simp [L, Complex.mul_im]
  apply Complex.ext
  · change Complex.reCLM (∫ t in -T..T, (L t)⁻¹) = 2 * Real.arctan (T / a)
    rw [← Complex.reCLM.intervalIntegral_comp_comm hI]
    change ∫ t in -T..T, ((L t)⁻¹).re = _
    simp_rw [hRe]
    rw [integral_div_sq_add_sq, neg_div, Real.arctan_neg]
    ring
  · change Complex.imCLM (∫ t in -T..T, (L t)⁻¹) = 0
    rw [← Complex.imCLM.intervalIntegral_comp_comm hI]
    change ∫ t in -T..T, ((L t)⁻¹).im = _
    simp_rw [hIm]
    rw [intervalIntegral.integral_neg, integral_id_div_sq_add_sq ha, neg_sq, sub_self, zero_div, neg_zero]

private theorem tendsto_mellinPoleVertical_pos {a : ℝ} (ha : 0 < a) :
    Tendsto (fun T : ℝ => ∫ t : ℝ in -T..T, ((a : ℂ) + (t : ℂ) * I)⁻¹) atTop (𝓝 (Real.pi : ℂ)) := by
  simp_rw [mellinPoleVertical a _ ha.ne']
  have hTop : Tendsto (fun T : ℝ => T / a) atTop atTop := tendsto_id.atTop_div_const ha
  have h : Tendsto (fun T : ℝ => 2 * Real.arctan (T / a)) atTop (𝓝 Real.pi) := by
    have hLimit : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
    simpa only [Function.comp_def, hLimit] using
      ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hTop).const_mul 2
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp h

private theorem tendsto_mellinPoleVertical_neg {a : ℝ} (ha : a < 0) :
    Tendsto (fun T : ℝ => ∫ t : ℝ in -T..T, ((a : ℂ) + (t : ℂ) * I)⁻¹) atTop (𝓝 (-(Real.pi : ℂ))) := by
  simp_rw [mellinPoleVertical a _ ha.ne]
  have hTop : Tendsto (fun T : ℝ => T / (-a)) atTop atTop := tendsto_id.atTop_div_const (neg_pos.mpr ha)
  have hBot : Tendsto (fun T : ℝ => T / a) atTop atBot := by
    simpa only [Function.comp_def, div_neg_eq_neg_div, neg_neg] using tendsto_neg_atTop_atBot.comp hTop
  have h : Tendsto (fun T : ℝ => 2 * Real.arctan (T / a)) atTop (𝓝 (-Real.pi)) := by
    have hLimit : (2 : ℝ) * (-(Real.pi / 2)) = -Real.pi := by ring
    simpa only [Function.comp_def, hLimit] using
      ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp hBot).const_mul 2
  simpa only [Function.comp_def, Complex.ofReal_neg] using (Complex.continuous_ofReal.continuousAt.tendsto.comp h)

private theorem tendsto_mellinPoleHorizontal (a b : ℝ) (e : ℝ) (he : |e| = 1) :
    Tendsto (fun T : ℝ => ∫ x in a..b, ((x : ℂ) + ((e * T : ℝ) : ℂ) * I - 1)⁻¹) atTop (𝓝 0) := by
  let F (T x : ℝ) : ℂ := ((x : ℂ) + ((e * T : ℝ) : ℂ) * I - 1)⁻¹
  have hNorm (T : ℝ) (hT : 0 < T) (x : ℝ) : ‖F T x‖ ≤ T⁻¹ := by
    let z : ℂ := (x : ℂ) + ((e * T : ℝ) : ℂ) * I - 1
    have hIm : |z.im| = T := by simp [z, Complex.mul_im, abs_mul, he, abs_of_pos hT]
    change ‖z⁻¹‖ ≤ T⁻¹
    rw [norm_inv]
    exact inv_anti₀ hT (hIm ▸ Complex.abs_im_le_norm z)
  have hBound : ∀ᶠ T : ℝ in atTop, ‖∫ x in a..b, F T x‖ ≤ |b - a| * T⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := b) (C := T⁻¹) (fun x _ => hNorm T hT x)
    simpa only [mul_comm] using h
  exact squeeze_zero_norm' hBound (by simpa only [mul_zero] using
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul |b - a|)

 
 
theorem tendsto_mellinRectangle_simple_pole {σ : ℝ} (hσ : 1 < σ) :
    Tendsto (fun T : ℝ => mellinRectangleBoundary (fun s => (s - 1)⁻¹) (1 / 2) σ T)
      atTop (𝓝 (2 * (Real.pi : ℂ) * I)) := by
  have hTop := tendsto_mellinPoleHorizontal (1 / 2) σ 1 (by norm_num)
  have hBot := tendsto_mellinPoleHorizontal (1 / 2) σ (-1) (by norm_num)
  have hRight := tendsto_mellinPoleVertical_pos (sub_pos.mpr hσ)
  have hLeft := tendsto_mellinPoleVertical_neg (show (1 / 2 : ℝ) - 1 < 0 by norm_num)
  have h' := ((hBot.sub hTop).add (hRight.const_mul I)).sub (hLeft.const_mul I)
  have hResult : 0 - 0 + I * (Real.pi : ℂ) - I * (-(Real.pi : ℂ)) = 2 * (Real.pi : ℂ) * I := by ring
  rw [hResult] at h'
  simpa only [mellinRectangleBoundary, neg_one_mul, one_mul, Complex.ofReal_sub, Complex.ofReal_one,
    sub_add_eq_add_sub] using h'

private theorem mellinRectangleBoundary_sub_const_mul {F G : ℂ → ℂ} (R : ℂ) {σ τ T : ℝ}
    (hFb : IntervalIntegrable (fun x : ℝ => F ((x : ℂ) + (-T : ℝ) * I)) volume σ τ)
    (hFt : IntervalIntegrable (fun x : ℝ => F ((x : ℂ) + (T : ℝ) * I)) volume σ τ)
    (hFr : IntervalIntegrable (fun t : ℝ => F ((τ : ℂ) + (t : ℂ) * I)) volume (-T) T)
    (hFl : IntervalIntegrable (fun t : ℝ => F ((σ : ℂ) + (t : ℂ) * I)) volume (-T) T)
    (hGb : IntervalIntegrable (fun x : ℝ => G ((x : ℂ) + (-T : ℝ) * I)) volume σ τ)
    (hGt : IntervalIntegrable (fun x : ℝ => G ((x : ℂ) + (T : ℝ) * I)) volume σ τ)
    (hGr : IntervalIntegrable (fun t : ℝ => G ((τ : ℂ) + (t : ℂ) * I)) volume (-T) T)
    (hGl : IntervalIntegrable (fun t : ℝ => G ((σ : ℂ) + (t : ℂ) * I)) volume (-T) T) :
    mellinRectangleBoundary (fun z => F z - R * G z) σ τ T =
      mellinRectangleBoundary F σ τ T - R * mellinRectangleBoundary G σ τ T := by
  unfold mellinRectangleBoundary
  rw [intervalIntegral.integral_sub hFb (hGb.const_mul R), intervalIntegral.integral_sub hFt (hGt.const_mul R),
    intervalIntegral.integral_sub hFr (hGr.const_mul R), intervalIntegral.integral_sub hFl (hGl.const_mul R)]
  simp_rw [intervalIntegral.integral_const_mul]
  ring

private theorem mellinRectangleBoundary_edges {F : ℂ → ℂ} {σ T : ℝ} (hσ : 1 < σ) (hT : 0 < T)
    (hF : ∀ s, 1 / 2 ≤ s.re → s ≠ 1 → ContinuousAt F s) :
    (IntervalIntegrable (fun x : ℝ => F ((x : ℂ) + (-T : ℝ) * I)) volume (1 / 2) σ) ∧
    (IntervalIntegrable (fun x : ℝ => F ((x : ℂ) + (T : ℝ) * I)) volume (1 / 2) σ) ∧
    (IntervalIntegrable (fun t : ℝ => F ((σ : ℂ) + (t : ℂ) * I)) volume (-T) T) ∧
    (IntervalIntegrable (fun t : ℝ => F (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) volume (-T) T) := by
  have hHalf : (1 / 2 : ℝ) ≤ σ := by linarith
  have hH (v : ℝ) (hv : v ≠ 0) :
      IntervalIntegrable (fun x : ℝ => F ((x : ℂ) + (v : ℂ) * I)) volume (1 / 2) σ := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    rw [uIcc_of_le hHalf] at hx
    have hR : 1 / 2 ≤ (((x : ℂ) + (v : ℂ) * I)).re := by simpa [Complex.mul_re] using hx.1
    have hv' : (x : ℂ) + (v : ℂ) * I ≠ 1 := by
      intro eq
      exact hv (by simpa [Complex.mul_im] using congrArg Complex.im eq)
    have hP : Continuous (fun t : ℝ => (t : ℂ) + (v : ℂ) * I) := by fun_prop
    exact ((hF _ hR hv').comp_of_eq (hP.continuousAt (x := x)) rfl).continuousWithinAt
  have hV (x : ℝ) (hx : 1 / 2 ≤ x) (hx₁ : x ≠ 1) :
      IntervalIntegrable (fun t : ℝ => F ((x : ℂ) + (t : ℂ) * I)) volume (-T) T := by
    have h : Continuous (fun t : ℝ => F ((x : ℂ) + (t : ℂ) * I)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      have hR : 1 / 2 ≤ (((x : ℂ) + (t : ℂ) * I)).re := by simpa [Complex.mul_re] using hx
      have ht : (x : ℂ) + (t : ℂ) * I ≠ 1 := by
        intro eq
        exact hx₁ (by simpa [Complex.mul_re] using congrArg Complex.re eq)
      have hP : Continuous (fun t : ℝ => (x : ℂ) + (t : ℂ) * I) := by fun_prop
      exact (hF _ hR ht).comp_of_eq (hP.continuousAt (x := t)) rfl
    exact h.intervalIntegrable _ _
  exact ⟨hH (-T) (neg_ne_zero.mpr hT.ne'), hH T hT.ne',
    hV σ hHalf hσ.ne', hV (1 / 2) le_rfl (by norm_num)⟩

include h in
theorem Pole.boundary {σ T : ℝ} (hσ : 1 < σ) (hT : 0 < T) :
    mellinRectangleBoundary F (1 / 2) σ T =
      R * mellinRectangleBoundary (fun s => (s - 1)⁻¹) (1 / 2) σ T := by
  let G (s : ℂ) := (s - 1)⁻¹
  have hG₀ (s : ℂ) (_ : 1 / 2 ≤ s.re) (hs₁ : s ≠ 1) : ContinuousAt G s :=
    (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hs₁)
  obtain ⟨hFb, hFt, hFr, hFl⟩ := mellinRectangleBoundary_edges hσ hT h.cont
  obtain ⟨hGb, hGt, hGr, hGl⟩ := mellinRectangleBoundary_edges hσ hT hG₀
  have h := h.rectangle hσ hT
  simp only [div_eq_mul_inv] at h
  change mellinRectangleBoundary (fun s => F s - R * G s) (1 / 2) σ T = 0 at h
  rw [mellinRectangleBoundary_sub_const_mul R hFb hFt hFr hFl hGb hGt hGr hGl] at h
  exact sub_eq_zero.mp h

include h in
theorem Pole.limit {σ : ℝ} (hσ : 1 < σ) :
    Tendsto (mellinRectangleBoundary F (1 / 2) σ)
      atTop (𝓝 (R * (2 * (Real.pi : ℂ) * I))) := by
  refine ((tendsto_mellinRectangle_simple_pole hσ).const_mul _).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact (h.boundary hσ hT).symm

end
end Goldbach.Dyadic2k.HighModulus.R14Mellin
end

/- Source module R14MellinShift

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14Mellin
open Complex Filter MeasureTheory Set
open scoped Topology ContDiff
noncomputable section

def Quadratic (F : ℂ → ℂ) (σ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ σ → 1 ≤ |s.im| → ‖F s‖ ≤ C / s.im^2

def line (σ t : ℝ) : ℂ := (σ:ℂ) + (t:ℂ)*I

@[simp] theorem line_re (σ t : ℝ) : (line σ t).re = σ := by simp [line]
@[simp] theorem line_im (σ t : ℝ) : (line σ t).im = t := by simp [line]

theorem continuous_integrable_of_quadratic_decay {E : Type*} [NormedAddCommGroup E]
    {F : ℝ → E} (hF : Continuous F) {C : ℝ} (hC : 0 ≤ C)
    (hDecay : ∀ t : ℝ, 1 ≤ |t| → ‖F t‖ ≤ C / t ^ 2) : Integrable F := by
  let D := Icc (-1 : ℝ) 1
  have hL : IntegrableOn F D volume := hF.continuousOn.integrableOn_compact isCompact_Icc
  have hR : IntegrableOn F Dᶜ volume := by
    have hDom : IntegrableOn (fun t : ℝ => (2 * C) * (1 + t ^ 2)⁻¹) Dᶜ volume :=
      (integrable_inv_one_add_sq.const_mul (2 * C)).integrableOn
    refine hDom.mono' hF.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with t ht
    have ht' : 1 ≤ |t| := by
      by_contra! h
      exact ht ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩
    have hs : ‖F t‖ ≤ C / (t ^ 2) := hDecay t ht'
    have ht0 : 0 < t ^ 2 := sq_pos_of_ne_zero (abs_ne_zero.mp (zero_lt_one.trans_le ht').ne')
    have ht1 : 1 ≤ t ^ 2 := by simpa only [one_pow, sq_abs] using pow_le_pow_left₀ zero_le_one ht' 2
    refine hs.trans ?_
    have hden : 0 < 1 + t ^ 2 := by positivity
    rw [← div_eq_mul_inv]
    exact (div_le_div_iff₀ ht0 hden).mpr (by nlinarith only [mul_le_mul_of_nonneg_left ht1 hC])
  simpa [D] using hL.union hR

variable {K : ℂ → ℂ} {R : ℂ} {σ : ℝ} (hK : Pole K R) (hQ : Quadratic K σ)

include hK hQ in
theorem Pole.vertical {c : ℝ} (hc : 1/2 ≤ c) (hc' : c ≤ σ) (hc₁ : c ≠ 1) :
    Integrable (fun t => K (line c t)) := by
  obtain ⟨C,hC,hDecay⟩ := hQ
  apply continuous_integrable_of_quadratic_decay _ hC
  · intro t ht
    simpa only [line_im] using hDecay (line c t) (by simpa using hc)
      (by simpa using hc') (by simpa using ht)
  · apply continuous_iff_continuousAt.mpr
    intro t
    have hn : line c t ≠ 1 := fun h => hc₁ (by simpa using congrArg Complex.re h)
    have hl : Continuous (line c) := by unfold line; fun_prop
    exact (hK.cont _ (by simpa using hc) hn).comp (hl.continuousAt (x:=t))

include hQ in
theorem Quadratic.horizontal (hσ : 1 < σ) (e : ℝ) (he : |e| = 1) :
    Tendsto (fun T : ℝ => ∫ x : ℝ in (1/2)..σ, K (line x (e*T))) atTop (𝓝 0) := by
  obtain ⟨C, hC, hDecay⟩ := hQ
  let F (T x : ℝ) := K ((x : ℂ) + ((e * T : ℝ) : ℂ) * I)
  have hHalf : (1 / 2 : ℝ) ≤ σ := by linarith
  have hBound : ∀ᶠ T : ℝ in atTop, ‖∫ x : ℝ in (1 / 2)..σ, F T x‖ ≤ (C * |σ - 1 / 2|) * (T⁻¹) ^ 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hE : e ^ 2 = (1 : ℝ) := by rw [← sq_abs, he]; norm_num
    have hh (x : ℝ) (hx : x ∈ uIoc (1 / 2) σ) : ‖F T x‖ ≤ C / T ^ 2 := by
      have hx' : x ∈ Icc (1 / 2) σ := by simpa only [uIcc_of_le hHalf] using uIoc_subset_uIcc hx
      have hb := hDecay ((x : ℂ) + ((e * T : ℝ) : ℂ) * I)
        (by simpa [Complex.mul_re] using hx'.1) (by simpa [Complex.mul_re] using hx'.2)
        (by simpa [Complex.mul_im, abs_mul, he, abs_of_nonneg (zero_le_one.trans hT)] using hT)
      simpa [F, Complex.mul_im, mul_pow, hE] using hb
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 / 2) (b := σ) (C := C / T ^ 2) hh
    convert h using 1
    rw [div_eq_mul_inv, inv_pow]
    ring
  exact squeeze_zero_norm' hBound (by simpa only [zero_pow two_ne_zero, mul_zero] using
    ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).const_mul (C * |σ - 1 / 2|))

include hK hQ in
theorem Pole.shift (hσ : 1 < σ) :
    (1 / (2 * Real.pi)) • (∫ t, K (line σ t)) =
      R + (1 / (2 * Real.pi)) • (∫ t, K (line (1/2) t)) := by
  let P (c : ℝ) (t : ℝ) := K ((c : ℂ) + (t : ℂ) * I)
  have hIntσ : Integrable (P σ) volume := hK.vertical hQ (by linarith) le_rfl hσ.ne'
  have hInt₀ : Integrable (P (1/2)) volume := hK.vertical hQ le_rfl (by linarith) (by norm_num)
  have hLower : Tendsto (fun T : ℝ => ∫ x : ℝ in (1/2)..σ,
      K ((x:ℂ) + (-T : ℝ) * I)) atTop (𝓝 0) := by
    simpa only [line,neg_one_mul] using hQ.horizontal hσ (-1) (by norm_num)
  have hUpper : Tendsto (fun T : ℝ => ∫ x : ℝ in (1/2)..σ,
      K ((x:ℂ) + (T : ℂ) * I)) atTop (𝓝 0) := by
    simpa only [line,one_mul] using hQ.horizontal hσ 1 (by norm_num)
  have hTσ := intervalIntegral_tendsto_integral hIntσ tendsto_neg_atTop_atBot tendsto_id
  have hT₀ := intervalIntegral_tendsto_integral hInt₀ tendsto_neg_atTop_atBot tendsto_id
  have hLim : Tendsto (mellinRectangleBoundary K (1 / 2) σ) atTop
      (𝓝 (I * (∫ t, P σ t) - I * (∫ t, P (1 / 2) t))) := by
    unfold mellinRectangleBoundary
    simpa only [id_eq, P, zero_sub, neg_zero, zero_add] using
      (((hLower.sub hUpper).add (hTσ.const_mul I)).sub (hT₀.const_mul I))
  have hRes := hK.limit hσ
  have he := tendsto_nhds_unique hLim hRes
  have he' : I * ((∫ t, P σ t) - (∫ t, P (1 / 2) t)) = I * (2 * (Real.pi : ℂ) * R) := by
    change I * (∫ t, P σ t) - I * (∫ t, P (1 / 2) t) = R * (2 * (Real.pi : ℂ) * I) at he
    linear_combination he
  have hl := mul_left_cancel₀ I_ne_zero he'
  have hShift : (∫ t, P σ t) = R * (2 * (Real.pi : ℂ)) + ∫ t, P (1 / 2) t := by
    linear_combination hl
  change (1 / (2 * Real.pi)) • (∫ t, P σ t) = R + (1 / (2 * Real.pi)) • ∫ t, P (1/2) t
  rw [hShift,smul_add,Complex.real_smul]
  rw [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_mul]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

end
end Goldbach.Dyadic2k.HighModulus.R14Mellin
end

/- Source module R14MellinData

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14Mellin
open Complex Filter MeasureTheory Set
open scoped Topology ContDiff ComplexConjugate Classical
noncomputable section

abbrev M := eisensteinHeightMellin

def unit (t : ℝ) := line (1/2) t

theorem conj_unit (t : ℝ) : conj (unit t) = unit (-t) := by
  simp [unit,line,mul_neg,neg_mul,map_ofNat]

theorem sub_unit (t : ℝ) : 1 - unit t = unit (-t) := by
  simp only [unit,line,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_neg]
  push_cast
  ring

def Test (V : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ V ∧ ∃ l u : ℝ, 0 < l ∧ ∀ y ∉ Icc l u, V y = 0

variable {V W : ℝ → ℂ}

theorem Test.smooth (hV : Test V) : ContDiff ℝ ∞ V := hV.1

theorem Test.conjugate (hV : Test V) : Test (fun x => conj (V x)) := by
  obtain ⟨h,l,u,hl,he⟩ := hV
  exact ⟨Complex.conjCLE.contDiff.comp h,l,u,hl,fun y hy => by simp [he y hy]⟩

theorem Test.diff (hV : Test V) : Differentiable ℂ (M V) := by
  obtain ⟨h,l,u,hl,he⟩ := hV
  exact differentiable_eisensteinHeightMellin h.continuous hl he

theorem Test.rapid (hV : Test V) (l u : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, l ≤ s.re → s.re ≤ u → 1 ≤ |s.im| →
      ‖M V s‖ ≤ C / |s.im|^n := by
  obtain ⟨h,_,_,hl,he⟩ := hV
  exact eisensteinHeightMellin_rapid_decay_in_strip h hl he l u n

theorem Test.integrable (hV : Test V) (σ : ℝ) : Integrable (fun t => M V (line σ t)) := by
  obtain ⟨h,_,_,hl,he⟩ := hV
  exact eisensteinHeightMellin_verticalIntegrable h hl he σ

theorem Test.invert (hV : Test V) (σ : ℝ) {y : ℝ} (hy : 0 < y) :
    V y = (1 / (2*Real.pi)) • ∫ t, M V (line σ t) * (y:ℂ) ^ line σ t := by
  obtain ⟨h,_,_,hl,he⟩ := hV
  exact eisensteinHeight_mellin_inversion h hl he σ hy

theorem cpow_conjugate {y : ℝ} (hy : 0 ≤ y) (s : ℂ) :
    conj ((y:ℂ)^s) = (y:ℂ)^conj s := by
  have hp : (y:ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hy]
    exact Real.pi_pos.ne
  simpa only [Complex.conj_ofReal] using (Complex.cpow_conj (y:ℂ) s hp).symm

theorem M_conj (V : ℝ → ℂ) (s : ℂ) :
    M (fun y => conj (V y)) s = conj (M V (conj s)) := by
  unfold M eisensteinHeightMellin mellin
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  simp [cpow_conjugate (le_of_lt hy)]

def Growth (F : ℂ → ℂ) (σ : ℝ) : Prop :=
  ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ σ → 1 ≤ |s.im| →
    ‖F s‖ ≤ C * |s.im|^n

variable {ι : Type} [Fintype ι] (Φ : ι → ι → ℂ → ℂ) (R : ℂ)

def delta (a b : ι) : ℂ := if a = b then 1 else 0

structure Scattering : Prop where
  pole : ∀ a b, Pole (Φ a b) R
  growth : ∀ a b, Growth (Φ a b) 2
  reflection : ∀ a b t, Φ a b (unit (-t)) = conj (Φ b a (unit t))
  unitary : ∀ a b t, ∑ j, conj (Φ j a (unit t)) * Φ j b (unit t) = delta a b

def pairKernel (a b : ι) (V W : ℝ → ℂ) (s : ℂ) : ℂ :=
  M V s * (delta a b * M (fun y => conj (W y)) (1-s) +
    Φ a b s * M (fun y => conj (W y)) s)

def amplitude (a : ι) (V : ℝ → ℂ) (j : ι) (t : ℝ) : ℂ :=
  delta a j * M V (unit t) + conj (Φ j a (unit t)) * M V (unit (-t))

end
end Goldbach.Dyadic2k.HighModulus.R14Mellin
end

/- Source module R14MellinPair

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14Mellin
open Complex Filter MeasureTheory Set
open scoped Topology ContDiff ComplexConjugate Classical
noncomputable section

structure Regular {ι : Type} (Φ : ι → ι → ℂ → ℂ) (R : ℂ) : Prop where
  pole : ∀ a b, Pole (Φ a b) R
  growth : ∀ a b, Growth (Φ a b) 2

theorem Scattering.regular {ι : Type} [Fintype ι] {Φ : ι → ι → ℂ → ℂ} {R : ℂ}
    (h : Scattering Φ R) : Regular Φ R := ⟨h.pole,h.growth⟩

variable {ι : Type} {Φ : ι → ι → ℂ → ℂ} {R : ℂ} (h : Regular Φ R)
    (a b : ι) {V W : ℝ → ℂ} (hV : Test V) (hW : Test W)

include h hV hW in
theorem Regular.pair_pole :
    Pole (pairKernel Φ a b V W) (R * M V 1 * conj (M W 1)) := by
  obtain ⟨G,hG,h₁,he⟩ := (h.pole a b).regular
  let U := fun y => conj (W y)
  refine ⟨fun s => M V s * ((s-1) * delta a b * M U (1-s) + G s * M U s),?_,?_,?_⟩
  · intro s hs
    have hA := hW.conjugate.diff
    have hB : Differentiable ℂ (fun s => M U (1-s)) :=
      hA.comp (differentiable_const _ |>.sub differentiable_id)
    exact (hV.diff.analyticAt s).mul ((((analyticAt_id.sub analyticAt_const).mul analyticAt_const).mul
      (hB.analyticAt s)).add ((hG s hs).mul (hA.analyticAt s)))
  · simp only [h₁,sub_self,zero_mul,zero_add,U,M_conj,map_one]
    ring
  · intro s hs
    dsimp only
    rw [he s hs]
    unfold pairKernel U
    ring

include h hW in
theorem Regular.right_growth :
    Growth (fun s => delta a b * M (fun y => conj (W y)) (1-s) +
      Φ a b s * M (fun y => conj (W y)) s) 2 := by
  obtain ⟨A,n,hA,hΦ⟩ := h.growth a b
  obtain ⟨B,hB,hW'⟩ := hW.conjugate.rapid (-1) 2 0
  refine ⟨‖delta a b‖ * B + A * B,n,by positivity,fun s hs ht hu => ?_⟩
  have h₁ : ‖M (fun y => conj (W y)) (1-s)‖ ≤ B := by
    simpa using hW' (1-s) (by simp; linarith) (by simp; linarith) (by simpa using hu)
  have h₂ : ‖M (fun y => conj (W y)) s‖ ≤ B := by
    simpa using hW' s (by linarith) ht hu
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,add_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hu)))
    ((mul_le_mul (hΦ s hs ht hu) h₂ (norm_nonneg _) (by positivity)).trans_eq (by ring))

include h hV hW in
theorem Regular.pair_decay : Quadratic (pairKernel Φ a b V W) 2 := by
  obtain ⟨B, m, hB, hE⟩ := h.right_growth a b hW
  obtain ⟨C, hC, hM⟩ := hV.rapid (1/2) 2 (m+2)
  refine ⟨C * B, mul_nonneg hC hB, fun s hs₁ hs₂ hs₃ => ?_⟩
  rw [pairKernel,norm_mul]
  calc
    _ ≤ (C / |s.im| ^ (m + 2)) * (B * |s.im| ^ m) :=
      mul_le_mul (hM s hs₁ hs₂ hs₃) (hE s hs₁ hs₂ hs₃) (norm_nonneg _) (by positivity)
    _ = _ := by
      have hp : 0 < |s.im| := zero_lt_one.trans_le hs₃
      rw [pow_add,sq_abs]
      field_simp [hp.ne',abs_ne_zero.mp hp.ne']

include h hV hW in
theorem Regular.pair_shift :
    (1 / (2 * Real.pi)) • (∫ t, pairKernel Φ a b V W (line 2 t)) =
      R * M V 1 * conj (M W 1) +
        (1 / (2 * Real.pi)) • (∫ t, pairKernel Φ a b V W (unit t)) :=
  (h.pair_pole a b hV hW).shift (h.pair_decay a b hV hW) (by norm_num)

end
end Goldbach.Dyadic2k.HighModulus.R14Mellin
end

/- Source module R14MellinFold

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14Mellin
open Complex Filter MeasureTheory Set
open scoped Topology ContDiff ComplexConjugate Classical
noncomputable section

variable {ι : Type} [Fintype ι] {Φ : ι → ι → ℂ → ℂ} {R : ℂ} (h : Scattering Φ R)
    (a b : ι) {V W : ℝ → ℂ} (hV : Test V) (hW : Test W)

omit [Fintype ι] in
theorem conj_delta : conj (delta a b) = delta a b := by
  by_cases h : a = b <;> simp [delta,h]

theorem delta_eval (f : ι → ℂ) : ∑ j, delta a j * f j = f a := by
  simp [delta,ite_mul]

omit [Fintype ι] in
theorem pair_unit (Φ : ι → ι → ℂ → ℂ) (V W : ℝ → ℂ) (t : ℝ) :
    pairKernel Φ a b V W (unit t) =
      M V (unit t) * (delta a b * conj (M W (unit t)) + Φ a b (unit t) * conj (M W (unit (-t)))) := by
  simp only [pairKernel,sub_unit,M_conj,conj_unit,neg_neg]

include h in
theorem Scattering.fold (V W : ℝ → ℂ) (t : ℝ) :
    ∑ j, amplitude Φ a V j t * conj (amplitude Φ b W j t) =
      pairKernel Φ a b V W (unit t) + pairKernel Φ a b V W (unit (-t)) := by
  let x := M V (unit t)
  let y := M V (unit (-t))
  let u := conj (M W (unit t))
  let v := conj (M W (unit (-t)))
  have hj (j : ι) : amplitude Φ a V j t * conj (amplitude Φ b W j t) =
      delta a j * (delta j b * x * u + Φ j b (unit t) * x * v) +
      delta b j * (conj (Φ j a (unit t)) * y * u) +
      (conj (Φ j a (unit t)) * Φ j b (unit t)) * (y * v) := by
    have hd : delta b j = delta j b := by simp [delta,eq_comm]
    simp only [amplitude,map_add,map_mul,conj_delta,starRingEnd_self_apply,hd,x,y,u,v]
    ring
  simp_rw [hj]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,delta_eval,delta_eval,
    ← Finset.sum_mul,h.unitary,pair_unit,pair_unit,h.reflection a b t,neg_neg]
  unfold x y u v
  ring

theorem fold_integral {f : ℝ → ℂ} (hf : Integrable f) :
    (∫ t, f t) = ∫ t in Ioi (0:ℝ), (f t + f (-t)) := by
  rw [← integral_add_compl measurableSet_Ioi hf,compl_Ioi,
    integral_add hf.integrableOn hf.comp_neg.integrableOn,integral_comp_neg_Ioi,neg_zero]

include h hV hW in
theorem Scattering.parseval :
    (1 / (2 * Real.pi)) • (∫ t, pairKernel Φ a b V W (line 2 t)) =
      R * M V 1 * conj (M W 1) + (1 / (2 * Real.pi)) •
        (∫ t in Ioi (0:ℝ), ∑ j, amplitude Φ a V j t * conj (amplitude Φ b W j t)) := by
  have hi : Integrable (fun t => pairKernel Φ a b V W (unit t)) :=
    (h.regular.pair_pole a b hV hW).vertical (h.regular.pair_decay a b hV hW)
      le_rfl (by norm_num) (by norm_num)
  rw [h.regular.pair_shift a b hV hW,fold_integral hi]
  simp_rw [h.fold a b V W]

end
end Goldbach.Dyadic2k.HighModulus.R14Mellin
end

/- Source module R13MassAutomorphicMassRepresentative

-/
section
open Filter MeasureTheory Set
open scoped ENNReal Pointwise UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

def periodizeLevelMass (N : ℕ) (F : ℍ → ℂ) (z : ℍ) : ℂ :=
  ∑' g : Gamma0Perm N, (gamma0FundamentalDomain N).indicator F (g • z)

theorem periodizeLevelMass_invariant (N : ℕ) (F : ℍ → ℂ) (h : Gamma0Perm N) (z : ℍ) :
    periodizeLevelMass N F (h • z) = periodizeLevelMass N F z := by
  unfold periodizeLevelMass
  simp_rw [← mul_smul]
  exact (Equiv.mulRight h).tsum_eq
    (fun g : Gamma0Perm N => (gamma0FundamentalDomain N).indicator F (g • z))

private theorem periodizeLevelMass_measurable (N : ℕ) {F : ℍ → ℂ} (hF : Measurable F) :
    Measurable (periodizeLevelMass N F) := by
  refine Measurable.tsum (fun (g : Gamma0Perm N) => ?_)
  exact (hF.indicator (gamma0FundamentalDomain_measurable N)).comp
    (measurable_const_smul (g : ModularPermGroup))

theorem periodizeLevelMass_ae_eq (N : ℕ) (F : ℍ → ℂ) :
    periodizeLevelMass N F =ᵐ[cuspDomainMeasure N] F := by
  classical
  let D := gamma0FundamentalDomain N
  have hD := gamma0FundamentalDomain_measurable N
  have hUnique (g : Gamma0Perm N) : ∀ᵐ z ∂cuspDomainMeasure N, g ≠ 1 → g • z ∉ D := by
    by_cases hg : g = 1
    · exact Eventually.of_forall (fun _ hn => (hn hg).elim)
    have hDis := (gamma0_isFundamentalDomain N).aedisjoint
      (show g⁻¹ ≠ (1 : Gamma0Perm N) from fun h => hg (inv_eq_one.mp h))
    change (volume : Measure ℍ) (g⁻¹ • D ∩ (1 : Gamma0Perm N) • D) = 0 at hDis
    rw [one_smul] at hDis
    apply ae_iff.mpr
    have hBad : {z : ℍ | ¬(g ≠ 1 → g • z ∉ D)} = (fun z : ℍ => g • z) ⁻¹' D := by
      ext z
      simp [hg]
    rw [hBad]
    change (volume.restrict D) ((fun z : ℍ => g • z) ⁻¹' D) = 0
    have hBadMeas : MeasurableSet ((fun z : ℍ => g • z) ⁻¹' D) :=
      (measurable_const_smul (g : ModularPermGroup)) hD
    rw [Measure.restrict_apply hBadMeas]
    convert hDis using 2
    ext z
    constructor
    · rintro ⟨hz₁, hz₂⟩
      exact ⟨⟨g • z, hz₁, inv_smul_smul _ _⟩, hz₂⟩
    · rintro ⟨⟨p, hp, rfl⟩, hz₂⟩
      refine ⟨?_, hz₂⟩
      change g • (g⁻¹ • p) ∈ D
      simpa only [smul_inv_smul] using hp
  filter_upwards [ae_all_iff.mpr hUnique, ae_restrict_mem hD] with z hz hDz
  unfold periodizeLevelMass
  rw [tsum_eq_single (1 : Gamma0Perm N)]
  · rw [one_smul, indicator_of_mem hDz]
  · intro g hg
    exact indicator_of_notMem (hz g hg) _

def automorphicMassRepresentative (N : ℕ) (u : cuspDomainLp N) : ℍ → ℂ :=
  periodizeLevelMass N ((Lp.aestronglyMeasurable u).aemeasurable.mk u)

theorem automorphicMassRepresentative_invariant (N : ℕ) (u : cuspDomainLp N) (g : Gamma0Perm N) (z : ℍ) :
    automorphicMassRepresentative N u (g • z) = automorphicMassRepresentative N u z :=
  periodizeLevelMass_invariant N _ g z

theorem automorphicMassRepresentative_measurable (N : ℕ) (u : cuspDomainLp N) :
    Measurable (automorphicMassRepresentative N u) :=
  periodizeLevelMass_measurable N (Lp.aestronglyMeasurable u).aemeasurable.measurable_mk

theorem automorphicMassRepresentative_ae_eq (N : ℕ) (u : cuspDomainLp N) :
    automorphicMassRepresentative N u =ᵐ[cuspDomainMeasure N] u :=
  (periodizeLevelMass_ae_eq N _).trans (Lp.aestronglyMeasurable u).aemeasurable.ae_eq_mk.symm

theorem automorphic_local_memLp (N : ℕ) [NeZero N] {F : ℍ → ℂ} (hF : Measurable F)
    (hInv : ∀ (g : Gamma0Perm N) z, F (g • z) = F z) (hLp : MemLp F 2 (cuspDomainMeasure N))
    {K : Set ℍ} (hK : IsCompact K) : MemLp F 2 ((volume : Measure ℍ).restrict K) := by
  have hMeas := hF.aestronglyMeasurable (μ := (volume : Measure ℍ).restrict K)
  apply (memLp_two_iff_integrable_sq_norm hMeas).mpr
  refine ⟨hMeas.norm.pow 2, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).mpr
  obtain ⟨J, hJ⟩ := gamma0_compact_lintegral_le N hK
  apply (hJ (fun z => ENNReal.ofReal (‖F z‖ ^ 2)) (fun g z => by rw [hInv])).trans_lt
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top J)
    (lintegral_norm_sq_lt_top hLp)

theorem automorphicMassRepresentative_local_memLp (N : ℕ) [NeZero N] (u : cuspDomainLp N)
    {K : Set ℍ} (hK : IsCompact K) :
    MemLp (automorphicMassRepresentative N u) 2 ((volume : Measure ℍ).restrict K) :=
  automorphic_local_memLp N (automorphicMassRepresentative_measurable N u)
    (automorphicMassRepresentative_invariant N u)
    ((memLp_congr_ae (automorphicMassRepresentative_ae_eq N u)).2 (Lp.memLp u)) hK

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspAmbientRadialMass

-/
section
open Complex Filter MeasureTheory Set
open scoped ENNReal Topology UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

theorem integrable_weighted_radial_of_local {k : ℝ → ℝ} {f : ℍ → ℝ}
    (hk : Continuous k) {R : ℝ} (hR : 1 ≤ R) (hSupp : ∀ t > R, k t = 0) (z : ℍ)
    (hLoc : IntegrableOn f {w | cuspRadialArgument z.re z.im w.re w.im ≤ R} volume) :
    Integrable (fun w : ℍ => k (cuspRadialArgument z.re z.im w.re w.im) * f w) := by
  let K : Set ℍ := {w | cuspRadialArgument z.re z.im w.re w.im ≤ R}
  let A (w : ℍ) := k (cuspRadialArgument z.re z.im w.re w.im)
  have hK : IsCompact K := isCompact_cuspRadialSublevel z hR
  have hA : Continuous A := hk.comp (continuous_cuspRadialArgument_right z)
  obtain ⟨B, hB⟩ := (hK.image hA.norm).bddAbove
  have hBound : ∀ᵐ w ∂volume.restrict K, ‖A w‖ ≤ B := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with w hw
    exact hB ⟨w, hw, rfl⟩
  have hI : IntegrableOn (fun w => A w * f w) K volume := by
    change Integrable (fun w => A w * f w) (volume.restrict K)
    simpa only [mul_comm] using hLoc.bdd_mul (c := B) hA.aestronglyMeasurable hBound
  refine (hI.integrable_indicator hK.measurableSet).congr (Eventually.of_forall fun w => ?_)
  change K.indicator (fun z => A z * f z) w = A w * f w
  by_cases hw : w ∈ K
  · rw [indicator_of_mem hw]
  · rw [indicator_of_notMem hw]
    have h : A w = 0 := hSupp _ (lt_of_not_ge hw)
    rw [h, zero_mul]

theorem automorphicMassRepresentative_local_integrable (N : ℕ) [NeZero N] (u : cuspDomainLp N)
    {K : Set ℍ} (hK : IsCompact K) :
    IntegrableOn (automorphicMassRepresentative N u) K volume := by
  let _ : IsFiniteMeasure ((volume : Measure ℍ).restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact (automorphicMassRepresentative_local_memLp N u hK).integrable (by norm_num)

theorem cuspRadialSmoothing_memLp_norm_le (N : ℕ) [NeZero N] (f : ℍ → ℂ) (k : ℝ → ℝ)
    (hf : Measurable f) (hAut : ∀ (g : Gamma0Perm N) z, f (g • z) = f z)
    (hLp : MemLp f 2 (cuspDomainMeasure N))
    (hk : Continuous k) (hk₀ : ∀ t, 0 ≤ k t) {R : ℝ} (hR : 1 ≤ R) (hCut : ∀ t > R, k t = 0)
    (hMass : cuspRadialSmoothing (fun t => (k t : ℂ)) (fun _ => 1) UpperHalfPlane.I = 1) :
    let S := cuspRadialSmoothing (fun t => (k t : ℂ)) f
    ∃ hS : MemLp S 2 (cuspDomainMeasure N), ‖hS.toLp S‖ ≤ ‖hLp.toLp f‖ := by
  let S := cuspRadialSmoothing (fun t => (k t : ℂ)) f
  have hC : Measurable (fun p : ℍ × ℍ => (k (cuspRadialArgument p.1.re p.1.im p.2.re p.2.im) : ℂ) * f p.2) :=
    (Complex.continuous_ofReal.comp (hk.comp continuous_cuspRadialArgument_pair)).measurable.mul
      (hf.comp measurable_snd)
  have hMeas : StronglyMeasurable S := hC.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℍ))
  have hLocal (K : Set ℍ) (hK : IsCompact K) : IntegrableOn f K volume := by
    let _ : IsFiniteMeasure ((volume : Measure ℍ).restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    exact (automorphic_local_memLp N hf hAut hLp hK).integrable (by norm_num)
  have h₁ (z : ℍ) : Integrable (fun w : ℍ => k (cuspRadialArgument z.re z.im w.re w.im) * ‖f w‖) :=
    integrable_weighted_radial_of_local hk hR hCut z
      (hLocal _ (isCompact_cuspRadialSublevel z hR)).norm
  have h₂ (z : ℍ) : Integrable (fun w : ℍ => k (cuspRadialArgument z.re z.im w.re w.im) * ‖f w‖ ^ 2) := by
    apply integrable_weighted_radial_of_local hk hR hCut z
    exact (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1
      (automorphic_local_memLp N hf hAut hLp (isCompact_cuspRadialSublevel z hR))
  have hBound := cuspRadialSmoothing_l2_contract_of_integrable N k f hk hf hk₀ hR hCut hMass hAut h₁ h₂
  have hS : MemLp S 2 (cuspDomainMeasure N) := by
    apply (memLp_two_iff_integrable_sq_norm hMeas.aestronglyMeasurable).2
    refine ⟨(hMeas.norm.pow 2).aestronglyMeasurable, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).2
    exact hBound.trans_lt (lintegral_norm_sq_lt_top hLp)
  refine ⟨hS, (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
  rw [ofReal_lp_two_norm_sq_eq_lintegral, ofReal_lp_two_norm_sq_eq_lintegral]
  exact (lintegral_congr_ae (hS.coeFn_toLp.mono fun z hz =>
      congrArg (fun x : ℂ => ENNReal.ofReal (‖x‖ ^ 2)) hz)).le.trans
    (hBound.trans (lintegral_congr_ae (hLp.coeFn_toLp.mono fun z hz =>
      congrArg (fun x : ℂ => ENNReal.ofReal (‖x‖ ^ 2)) hz)).ge)

theorem cuspRadialSmoothing_ambient_memLp (N : ℕ) [NeZero N] (u : cuspDomainLp N) (k : ℝ → ℝ)
    (hk : Continuous k) (hk₀ : ∀ t, 0 ≤ k t) {R : ℝ} (hR : 1 ≤ R) (hCut : ∀ t > R, k t = 0)
    (hMass : cuspRadialSmoothing (fun t => (k t : ℂ)) (fun _ => 1) UpperHalfPlane.I = 1) :
    MemLp (cuspRadialSmoothing (fun t => (k t : ℂ)) (automorphicMassRepresentative N u))
      2 (cuspDomainMeasure N) := by
  obtain ⟨hS, _⟩ := cuspRadialSmoothing_memLp_norm_le N _ k (automorphicMassRepresentative_measurable N u)
    (automorphicMassRepresentative_invariant N u)
    ((memLp_congr_ae (automorphicMassRepresentative_ae_eq N u)).2 (Lp.memLp u)) hk hk₀ hR hCut hMass
  exact hS

theorem cuspRadialSmoothing_ambient_continuous (N : ℕ) [NeZero N] (u : cuspDomainLp N) (k : ℝ → ℝ)
    (hk : ContDiff ℝ 1 k) {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) :
    Continuous (cuspRadialSmoothing (fun t => (k t : ℂ)) (automorphicMassRepresentative N u)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have h := cuspRadialSmoothing_hasFDerivAt_of_local k (deriv k)
    (fun t => (hk.differentiable one_ne_zero t).hasDerivAt) (hk.continuous_deriv le_rfl) z hr hCut
    (automorphicMassRepresentative_local_integrable N u (isCompact_closedBall z (r + 1)))
  simpa only [Function.comp_def, UpperHalfPlane.ofComplex_apply] using
    h.continuousAt.comp_of_eq UpperHalfPlane.continuous_coe.continuousAt rfl

theorem cuspRadialSmoothing_sub_of_local (k : ℝ → ℝ) (hk : Continuous k) {R : ℝ} (hR : 1 ≤ R)
    (hCut : ∀ t > R, k t = 0) {f g : ℍ → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hfLoc : ∀ K : Set ℍ, IsCompact K → IntegrableOn f K volume)
    (hgLoc : ∀ K : Set ℍ, IsCompact K → IntegrableOn g K volume) :
    cuspRadialSmoothing (fun t => (k t : ℂ)) (f - g) =
      cuspRadialSmoothing (fun t => (k t : ℂ)) f - cuspRadialSmoothing (fun t => (k t : ℂ)) g := by
  funext z
  let A (w : ℍ) := k (cuspRadialArgument z.re z.im w.re w.im)
  let K : Set ℍ := {w | cuspRadialArgument z.re z.im w.re w.im ≤ R}
  have hK : IsCompact K := isCompact_cuspRadialSublevel z hR
  have hA : Continuous (fun w => (A w : ℂ)) := Complex.continuous_ofReal.comp
    (hk.comp (continuous_cuspRadialArgument_right z))
  have hI {F : ℍ → ℂ} (hF : Measurable F) (hLoc : IntegrableOn F K volume) :
      Integrable (fun w : ℍ => (A w : ℂ) * F w) := by
    have hMajor := integrable_weighted_radial_of_local hk.abs hR
      (fun t ht => by rw [hCut t ht, abs_zero]) z hLoc.norm
    refine hMajor.mono' (hA.measurable.mul hF).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  change (∫ w : ℍ, (A w : ℂ) * (f w - g w)) =
    (∫ w : ℍ, (A w : ℂ) * f w) - ∫ w : ℍ, (A w : ℂ) * g w
  simp_rw [mul_sub]
  exact integral_sub (hI hf (hfLoc K hK)) (hI hg (hgLoc K hK))

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

