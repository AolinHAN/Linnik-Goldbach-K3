import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part028


/- Source module R11OrthoChartEndpoint

-/
section
open Complex Matrix Set MeasureTheory
open UpperHalfPlane hiding I
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm Pointwise
namespace Goldbach.Dyadic2k.HighModulus.R10Petersson
open BilateralLocal.Petersson
noncomputable section

 
 
open Filter
open scoped ENNReal Topology FourierTransform
private theorem continuous_peterssonGeneralHorocycle (N : ℕ) [NeZero N] {y : ℝ} (hy : 0 < y) :
    Continuous (fun x : ℝ ↦ horocyclePoint ((N : ℝ) * x) ((N : ℝ) * y)
      (mul_pos (by exact_mod_cast NeZero.pos N) hy)) := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  change Continuous (fun x : ℝ ↦ (⟨(N : ℝ) * x, (N : ℝ) * y⟩ : ℂ))
  exact Complex.equivRealProdCLM.symm.continuous.comp ((continuous_const.mul continuous_id).prodMk continuous_const)

set_option maxHeartbeats 1000000 in
private theorem peterssonGeneralCuspMode_summable_norm (N : ℕ) [NeZero N] (a b : ℤ) {m : ℤ} (hm : 0 < m)
    {y ε : ℝ} (hy : 0 < y) (hε : ε ∈ Icc (0 : ℝ) 1) :
    Summable (fun n : ℤ ↦ ‖peterssonGeneralCuspMode N a b m n ε y‖) := by
  let B := peterssonWeightTwoContourConstant y * ((N : ℝ) * Real.sqrt m.natAbs) *
    (∑' c, peterssonGeneralCuspModeDivisorMajorant c)
  have h := (summable_int_petersson_exp_abs (mul_pos Real.pi_pos hy)).mul_left B
  exact h.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
    simpa only [B, ← neg_mul] using norm_peterssonGeneralCuspMode_le N a b hm hy hε n)

private theorem peterssonGeneralCuspFibers_periodic (N : ℕ) (a b m : ℤ) (ε y : ℝ) :
    Function.Periodic (peterssonGeneralCuspFibers N a b m ε y) 1 := by
  intro x
  unfold peterssonGeneralCuspFibers peterssonGeneralCuspFiber
  simp_rw [peterssonPeriodizedOne]

set_option maxHeartbeats 900000 in
theorem peterssonWeightTwoRegularizedChart_eq_fourier (N : ℕ) [NeZero N] (A : SL(2, ℤ))
    {m : ℤ} (hm : 0 < m) {ε y : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (hy : 0 < y) (x : ℝ) :
    let z := horocyclePoint ((N : ℝ) * x) ((N : ℝ) * y) (mul_pos (by exact_mod_cast NeZero.pos N) hy)
    (N : ℂ) * peterssonPositiveSlash 2 (peterssonSL A) (peterssonWeightTwoRegularizedSeries N m ε) z =
      (if (N : ℤ) ∣ A 1 0 then (N : ℂ) * peterssonWeightTwoRegularizedSeed ε m z else 0) +
        ∑' n : ℤ, peterssonGeneralCuspMode N (A 1 1) (A 1 0) m n ε y * cuspPhase n x := by
  intro z
  let a := A 1 1
  let b := A 1 0
  let F := peterssonGeneralCuspFibers N a b m ε y
  let C (x : ℝ) := horocyclePoint ((N : ℝ) * x) ((N : ℝ) * y) (mul_pos (by exact_mod_cast NeZero.pos N) hy)
  let U := peterssonWeightTwoRegularizedSeries N m ε
  let S := peterssonWeightTwoRegularizedSeed ε m
  have hCont (f : ℍ → ℂ) (hf : Continuous f) : Continuous (peterssonPositiveSlash 2 (peterssonSL A) f) := by
    have hDen : Continuous (fun z : ℍ ↦ UpperHalfPlane.denom (peterssonSL A) z) :=
      (continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const
    unfold peterssonPositiveSlash
    exact ((continuous_const.div hDen (UpperHalfPlane.denom_ne_zero _)).pow 2).mul
      (hf.comp (continuous_const_smul _))
  have hSeries : Continuous U := continuous_peterssonWeightTwoRegularizedSeries N hm hε.1
  have hSeed : Continuous S := by
    change Continuous (fun z : ℍ ↦ ((z.im ^ ε : ℝ) : ℂ) * peterssonHolomorphicSeed m z)
    have hR : Continuous (fun z : ℍ ↦ z.im ^ ε) := UpperHalfPlane.continuous_im.rpow_const
      (fun z ↦ Or.inl z.im_pos.ne')
    have hHol : Continuous (peterssonHolomorphicSeed m) := by
      rw [show peterssonHolomorphicSeed m = fun z : ℍ ↦ Complex.exp (2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I * (z : ℂ)) from
        funext (peterssonHolomorphicSeed_eq_exp m)]
      fun_prop
    exact (Complex.continuous_ofReal.comp hR).mul hHol
  have hC : Continuous C := continuous_peterssonGeneralHorocycle N hy
  have hEq (t : ℝ) : F t = (N : ℂ) * peterssonPositiveSlash 2 (peterssonSL A) U (C t) -
      (if (N : ℤ) ∣ b then (N : ℂ) * S (C t) else 0) := by
    rw [show (N : ℂ) * peterssonPositiveSlash 2 (peterssonSL A) U (C t) =
      (if (N : ℤ) ∣ b then (N : ℂ) * S (C t) else 0) + F t from
      peterssonWeightTwoRegularizedChart_eq_fibers N A hm hε.1 hy]
    ring
  have hFc : Continuous F := by
    have hConst : Continuous (fun t : ℝ ↦ if (N : ℤ) ∣ b then (N : ℂ) * S (C t) else 0) := by
      by_cases h : (N : ℤ) ∣ b
      · simpa only [ite_eq_left h, Function.comp_apply] using (hSeed.comp hC).const_mul (N : ℂ)
      · simp only [ite_eq_right h]; exact continuous_const
    rw [show F = _ from funext hEq]
    exact (((hCont _ hSeries).comp hC).const_mul _).sub hConst
  have hFourier := peterssonWidthOneFourier_eq hFc (peterssonGeneralCuspFibers_periodic N a b m ε y)
    (peterssonGeneralCuspMode N a b m · ε y)
    (peterssonGeneralCuspMode_summable_norm N a b hm hy ⟨hε.1.le, hε.2⟩).of_norm
    (fun n ↦ integral_peterssonGeneralCuspFibers N a b hm n hy hε) x
  rw [peterssonWeightTwoRegularizedChart_eq_fibers N A hm hε.1 hy, ← hFourier]

set_option maxHeartbeats 2600000 in
theorem peterssonWeightTwoEndpoint_chart_eq_fourier (N : ℕ) [NeZero N] (A : SL(2, ℤ)) {m : ℤ}
    (hm : 0 < m) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    let z := horocyclePoint ((N : ℝ) * x) ((N : ℝ) * y) (mul_pos (by exact_mod_cast NeZero.pos N) hy)
    (N : ℂ) * peterssonPositiveSlash 2 (peterssonSL A) (peterssonWeightTwoEndpoint (NeZero.pos N) m) z =
      (if (N : ℤ) ∣ A 1 0 then (N : ℂ) * peterssonHolomorphicSeed m z else 0) +
        ∑' n : ℤ, peterssonGeneralCuspMode N (A 1 1) (A 1 0) m n 0 y * cuspPhase n x := by
  intro z
  let S (ε : ℝ) := if (N : ℤ) ∣ A 1 0 then (N : ℂ) * peterssonWeightTwoRegularizedSeed ε m z else 0
  have hS : Tendsto S (𝓝[>] 0)
      (𝓝 (if (N : ℤ) ∣ A 1 0 then (N : ℂ) * peterssonHolomorphicSeed m z else 0)) := by
    by_cases h : (N : ℤ) ∣ A 1 0
    · have ha := (Real.continuous_const_rpow z.im_pos.ne').tendsto (0 : ℝ)
      have hb := (Complex.continuous_ofReal.tendsto (z.im ^ (0 : ℝ))).comp ha
      simpa only [S, ite_eq_left h, peterssonWeightTwoRegularizedSeed, Function.comp_def, Real.rpow_zero,
        Complex.ofReal_one, one_mul] using ((hb.mul_const (peterssonHolomorphicSeed m z)).const_mul (N : ℂ)).mono_left
          nhdsWithin_le_nhds
    · simp only [S, ite_eq_right h]; exact tendsto_const_nhds
  let Λ := peterssonWeightTwoContourConstant y * ((N : ℝ) * Real.sqrt m.natAbs) *
    (∑' c, peterssonGeneralCuspModeDivisorMajorant c)
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioc (0 : ℝ) 1 := by
    filter_upwards [Ioo_mem_nhdsGT_of_mem (show (0 : ℝ) ∈ Ico 0 1 from ⟨le_rfl, zero_lt_one⟩)] with ε hε'
    exact ⟨hε'.1, hε'.2.le⟩
  have hModes : Tendsto (fun ε ↦ ∑' n : ℤ, peterssonGeneralCuspMode N (A 1 1) (A 1 0) m n ε y * cuspPhase n x)
      (𝓝[>] 0) (𝓝 (∑' n : ℤ, peterssonGeneralCuspMode N (A 1 1) (A 1 0) m n 0 y * cuspPhase n x)) := by
    apply tendsto_tsum_of_dominated_convergence (bound := fun n : ℤ ↦ Λ * Real.exp (-(Real.pi * y) * |(n : ℝ)|))
      ((summable_int_petersson_exp_abs (mul_pos Real.pi_pos hy)).mul_left Λ)
    · intro n
      exact (tendsto_peterssonGeneralCuspMode_zero N (A 1 1) (A 1 0) hm n hy).mul_const _
    · filter_upwards [hε] with ε hε'
      intro n
      rw [norm_mul, cuspPhase_norm, mul_one]
      simpa only [Λ, ← neg_mul] using norm_peterssonGeneralCuspMode_le N (A 1 1) (A 1 0) hm hy ⟨hε'.1.le, hε'.2⟩ n
  let W := peterssonSL A
  have hL := tendsto_peterssonWeightTwoRegularizedSeries_zero (NeZero.pos N) hm (W • z)
  have hL' : Tendsto (fun ε ↦ (N : ℂ) * peterssonPositiveSlash 2 W (peterssonWeightTwoRegularizedSeries N m ε) z)
      (𝓝[>] 0) (𝓝 ((N : ℂ) * peterssonPositiveSlash 2 W (peterssonWeightTwoEndpoint (NeZero.pos N) m) z)) :=
    (hL.const_mul _).const_mul _
  refine tendsto_nhds_unique hL' ((hS.add hModes).congr' ?_)
  filter_upwards [hε] with ε hε'
  exact (peterssonWeightTwoRegularizedChart_eq_fourier N A hm hε' hy x).symm

theorem norm_peterssonGeneralCuspHolomorphicSeed (m : ℤ) (z : ℍ) :
    ‖peterssonHolomorphicSeed m z‖ = Real.exp (-(2 * Real.pi * (m : ℝ) * z.im)) := by
  rw [peterssonHolomorphicSeed_eq_exp, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem peterssonGeneralCuspContourCommonBound (N : ℕ) (m : ℤ) {a y : ℝ}
    (ha : 0 < a) (hay : a ≤ y) :
    peterssonWeightTwoContourConstant y * ((N : ℝ) * Real.sqrt m.natAbs) *
      (∑' c, peterssonGeneralCuspModeDivisorMajorant c) ≤
    peterssonWeightTwoContourConstant a * ((N : ℝ) * Real.sqrt m.natAbs) *
      (∑' c, peterssonGeneralCuspModeDivisorMajorant c) := by
  have hV : 0 ≤ ∑' c, peterssonGeneralCuspModeDivisorMajorant c :=
    tsum_nonneg (fun c ↦ by unfold peterssonGeneralCuspModeDivisorMajorant; positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (peterssonWeightTwoContourConstant_antitone ha hay) (by positivity)) hV

theorem peterssonGeneralCuspContourEnvelope_nonneg (N : ℕ) (m : ℤ) (y : ℝ) :
    0 ≤ peterssonWeightTwoContourConstant y * ((N : ℝ) * Real.sqrt m.natAbs) *
      (∑' c, peterssonGeneralCuspModeDivisorMajorant c) := by
  have hI : 0 ≤ ∫ x : ℝ, (1 + x ^ 2)⁻¹ := integral_nonneg fun _ ↦ by positivity
  have hV : 0 ≤ ∑' c, peterssonGeneralCuspModeDivisorMajorant c :=
    tsum_nonneg (fun c ↦ by unfold peterssonGeneralCuspModeDivisorMajorant; positivity)
  have hMin : 0 ≤ min 1 ((y / 2) ^ 2) := le_min zero_le_one (sq_nonneg _)
  unfold peterssonWeightTwoContourConstant
  positivity

 
 
theorem peterssonWeightTwoEndpoint_chart_zero_atImInfty (N : ℕ) [NeZero N] (A : SL(2, ℤ))
    {m : ℤ} (hm : 0 < m) :
    IsZeroAtImInfty (peterssonPositiveSlash 2 (peterssonSL A) (peterssonWeightTwoEndpoint (NeZero.pos N) m)) := by
  let G := peterssonPositiveSlash 2 (peterssonSL A) (peterssonWeightTwoEndpoint (NeZero.pos N) m)
  let B := peterssonWeightTwoContourConstant 2 * ((N : ℝ) * Real.sqrt m.natAbs) *
    (∑' c, peterssonGeneralCuspModeDivisorMajorant c)
  let E (n : ℤ) := Real.exp (-Real.pi * |(n : ℝ)|)
  let U (z : ℍ) := Real.exp (-(2 * Real.pi * (m : ℝ)) * z.im)
  let V (z : ℍ) := Real.exp (-(Real.pi / (2 * (N : ℝ))) * z.im)
  have hN : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hB : 0 ≤ B := peterssonGeneralCuspContourEnvelope_nonneg N m 2
  have hE : Summable E := summable_int_petersson_exp_abs Real.pi_pos
  have hIm : Tendsto UpperHalfPlane.im atImInfty atTop := tendsto_comap
  have hU : Tendsto U atImInfty (𝓝 0) := by
    have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    exact Real.tendsto_exp_atBot.comp (hIm.const_mul_atTop_of_neg (neg_neg_of_pos (by positivity : 0 < 2 * Real.pi * (m : ℝ))))
  have hV : Tendsto V atImInfty (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hIm.const_mul_atTop_of_neg (neg_neg_of_pos (by positivity : 0 < Real.pi / (2 * (N : ℝ)))))
  have hEv : ∀ᶠ z : ℍ in atImInfty, 2 * (N : ℝ) ≤ z.im := hIm.eventually (eventually_ge_atTop _)
  have hBig : Tendsto (fun z : ℍ ↦ (N : ℂ) * G z) atImInfty (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun z ↦ (N : ℝ) * U z + B * V z * ∑' n, E n)
    · filter_upwards [hEv] with z hz
      let x := z.re / (N : ℝ)
      let y := z.im / (N : ℝ)
      have hy : 0 < y := div_pos z.im_pos hN
      have hy₂ : (2 : ℝ) ≤ y := (le_div_iff₀ hN).2 hz
      have hZ : horocyclePoint ((N : ℝ) * x) ((N : ℝ) * y) (mul_pos hN hy) = z := by
        apply UpperHalfPlane.ext
        apply Complex.ext <;> simp [horocyclePoint, x, y, mul_div_cancel₀, hN.ne']
      have hQ := peterssonWeightTwoEndpoint_chart_eq_fourier N A hm hy x
      dsimp only at hQ
      rw [hZ] at hQ
      change ‖(N : ℂ) * G z‖ ≤ _
      rw [hQ]
      let F (n : ℤ) := peterssonGeneralCuspMode N (A 1 1) (A 1 0) m n 0 y * cuspPhase n x
      have hF (n : ℤ) : ‖F n‖ ≤ (B * V z) * E n := by
        simp only [F, norm_mul, cuspPhase_norm, mul_one]
        by_cases h : n = 0
        · subst n
          rw [peterssonGeneralCuspMode_zero_nonpositive N _ _ m le_rfl hy, norm_zero]
          positivity
        · have hn : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h
          have hA : y / 2 + |(n : ℝ)| ≤ y * |(n : ℝ)| := by
            calc
              _ ≤ (y - 1) * |(n : ℝ)| + |(n : ℝ)| := add_le_add
                ((show y / 2 ≤ y - 1 by linarith only [hy₂]).trans
                  (le_mul_of_one_le_right (by linarith only [hy₂]) hn)) le_rfl
              _ = _ := by ring
          have hVExp : V z * E n = Real.exp (-Real.pi * (y / 2 + |(n : ℝ)|)) := by
            dsimp only [V, E, y]
            rw [← Real.exp_add]
            congr 1
            ring
          refine (norm_peterssonGeneralCuspMode_le N _ _ hm hy ⟨le_rfl, zero_le_one⟩ n).trans ?_
          rw [mul_assoc B, hVExp]
          exact mul_le_mul (peterssonGeneralCuspContourCommonBound N m (by norm_num) hy₂)
            (Real.exp_le_exp.mpr (by simpa only [mul_assoc] using mul_le_mul_of_nonpos_left hA (neg_nonpos.mpr Real.pi_pos.le)))
            (Real.exp_nonneg _) hB
      have hfS := (hE.mul_left (B * V z)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hF
      have hModes : ‖∑' n, F n‖ ≤ B * V z * ∑' n, E n :=
        (norm_tsum_le_tsum_norm hfS).trans ((hfS.tsum_le_tsum hF (hE.mul_left _)).trans_eq (by rw [tsum_mul_left]))
      have hS : ‖if (N : ℤ) ∣ A 1 0 then (N : ℂ) * peterssonHolomorphicSeed m z else 0‖ ≤ (N : ℝ) * U z := by
        split
        · rw [norm_mul, Complex.norm_natCast, norm_peterssonGeneralCuspHolomorphicSeed]
          refine le_of_eq (congrArg (fun t : ℝ ↦ (N : ℝ) * Real.exp t) ?_)
          ring
        · rw [norm_zero]; exact mul_nonneg hN.le (Real.exp_nonneg _)
      exact (norm_add_le _ _).trans (add_le_add hS hModes)
    · simpa only [mul_zero, zero_mul, add_zero] using (hU.const_mul (N : ℝ)).add ((hV.const_mul B).mul_const (∑' n, E n))
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  change Tendsto G atImInfty (𝓝 0)
  simpa only [G, ← mul_assoc, inv_mul_cancel₀ hNc, one_mul, mul_zero] using hBig.const_mul (N : ℂ)⁻¹

end
end Goldbach.Dyadic2k.HighModulus.R10Petersson
end

/- Source module R11OrthoChartPairMajorant

-/
section
open Complex Matrix Set MeasureTheory
open UpperHalfPlane hiding I
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm Pointwise
namespace Goldbach.Dyadic2k.HighModulus.R10Petersson
open BilateralLocal.Petersson
noncomputable section

 
 
open Filter
open scoped ENNReal Topology FourierTransform
private theorem norm_peterssonGeneralCuspRegularizedSeed_le_one {m : ℤ} (hm : 0 < m) {ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) 1) (z : ℍ) : ‖peterssonWeightTwoRegularizedSeed ε m z‖ ≤ 1 := by
  let y := z.im
  have hy : 0 < y := z.im_pos
  have hp : y ^ ε ≤ 1 + y := by
    by_cases h : 1 ≤ y
    · exact ((Real.rpow_le_rpow_of_exponent_le h hε.2).trans_eq (Real.rpow_one y)).trans (by linarith)
    · exact (Real.rpow_le_one hy.le (le_of_not_ge h) hε.1).trans (by linarith)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hScale : (1 : ℝ) ≤ 2 * Real.pi * (m : ℝ) := by
    have ht := mul_le_mul_of_nonneg_left hm' (show 0 ≤ 2 * Real.pi by positivity)
    linarith [Real.pi_gt_three]
  have he : 1 + y ≤ Real.exp (2 * Real.pi * (m : ℝ) * y) := by
    have h := Real.add_one_le_exp y
    exact (show 1 + y ≤ Real.exp y by linarith).trans
      (Real.exp_le_exp.mpr (by nlinarith [hy.le]))
  rw [peterssonWeightTwoRegularizedSeed, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hy.le _), norm_peterssonGeneralCuspHolomorphicSeed,
    Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  exact hp.trans he

set_option maxHeartbeats 900000 in
 
 
theorem peterssonWeightTwoRegularizedSeries_chart_uniform_general {N : ℕ} (hN : 0 < N)
    {m : ℤ} (hm : 0 < m) (A : SL(2, ℤ)) {Y : ℝ} (hY : 0 < Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ z : ℍ, Y ≤ z.im →
      ‖peterssonPositiveSlash 2 (peterssonSL A) (peterssonWeightTwoRegularizedSeries N m ε) z‖ ≤ C := by
  let : NeZero N := ⟨hN.ne'⟩
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  let a := Y / (N : ℝ)
  let B := peterssonWeightTwoContourConstant a * ((N : ℝ) * Real.sqrt m.natAbs) *
    (∑' c, peterssonGeneralCuspModeDivisorMajorant c)
  let E (n : ℤ) := Real.exp (-(Real.pi * a) * |(n : ℝ)|)
  let C := ((N : ℝ) + B * ∑' n, E n) / N
  have ha : 0 < a := div_pos hY hN'
  have hB : 0 ≤ B := peterssonGeneralCuspContourEnvelope_nonneg N m a
  have hE : Summable E := summable_int_petersson_exp_abs (mul_pos Real.pi_pos ha)
  have hE₀ : 0 ≤ ∑' n, E n := tsum_nonneg (fun _ ↦ Real.exp_nonneg _)
  refine ⟨C, div_nonneg (add_nonneg hN'.le (mul_nonneg hB hE₀)) hN'.le, ?_⟩
  intro ε hε z hz
  let x := z.re / (N : ℝ)
  let y := z.im / (N : ℝ)
  have hy : 0 < y := div_pos z.im_pos hN'
  have hay : a ≤ y := div_le_div_of_nonneg_right hz hN'.le
  have hZ : horocyclePoint ((N : ℝ) * x) ((N : ℝ) * y) (mul_pos hN' hy) = z := by
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp [horocyclePoint, x, y, mul_div_cancel₀, hN'.ne']
  have hQ := peterssonWeightTwoRegularizedChart_eq_fourier N A hm hε hy x
  dsimp only at hQ
  rw [hZ] at hQ
  let F (n : ℤ) := peterssonGeneralCuspMode N (A 1 1) (A 1 0) m n ε y * cuspPhase n x
  have hF (n : ℤ) : ‖F n‖ ≤ B * E n := by
    simp only [F, norm_mul, cuspPhase_norm, mul_one]
    refine (norm_peterssonGeneralCuspMode_le N _ _ hm hy ⟨hε.1.le, hε.2⟩ n).trans ?_
    have hExp : -Real.pi * y * |(n : ℝ)| ≤ -(Real.pi * a) * |(n : ℝ)| := by
      rw [← neg_mul Real.pi a]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left hay (neg_nonpos.mpr Real.pi_pos.le)) (abs_nonneg _)
    exact mul_le_mul (peterssonGeneralCuspContourCommonBound N m ha hay) (Real.exp_le_exp.mpr
      hExp)
      (Real.exp_nonneg _) hB
  have hfS := (hE.mul_left B).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hF
  have hModes : ‖∑' n, F n‖ ≤ B * ∑' n, E n :=
    (norm_tsum_le_tsum_norm hfS).trans ((hfS.tsum_le_tsum hF (hE.mul_left B)).trans_eq (by rw [tsum_mul_left]))
  have hSeed : ‖if (N : ℤ) ∣ A 1 0 then (N : ℂ) * peterssonWeightTwoRegularizedSeed ε m z else 0‖ ≤ (N : ℝ) := by
    split
    · rw [norm_mul, Complex.norm_natCast]
      exact mul_le_of_le_one_right hN'.le (norm_peterssonGeneralCuspRegularizedSeed_le_one hm ⟨hε.1.le, hε.2⟩ z)
    · simpa only [norm_zero] using hN'.le
  have hBound : ‖(N : ℂ) * peterssonPositiveSlash 2 (peterssonSL A) (peterssonWeightTwoRegularizedSeries N m ε) z‖ ≤
      (N : ℝ) + B * ∑' n, E n := by
    rw [hQ]
    exact (norm_add_le _ _).trans (add_le_add hSeed hModes)
  rw [norm_mul, Complex.norm_natCast] at hBound
  exact (le_div_iff₀ hN').2 (by simpa only [mul_comm (N : ℝ)] using hBound)

end
end Goldbach.Dyadic2k.HighModulus.R10Petersson
end

/- Source module R11OrthoTwoCusp

-/
section
open Complex Matrix Set MeasureTheory UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm Pointwise
namespace Goldbach.Dyadic2k.HighModulus.R10Petersson
open BilateralLocal.Petersson
noncomputable section

  
open Matrix.SpecialLinearGroup OnePoint
open scoped Manifold Topology
private theorem peterssonWeightTwoEndpoint_classical_slash {N : ℕ} (hN : 0 < N) {m : ℤ} (hm : 0 < m)
    (g : CongruenceSubgroup.Gamma0 N) : peterssonWeightTwoEndpoint hN m ∣[(2 : ℤ)] mapGL ℝ g.val =
      peterssonWeightTwoEndpoint hN m := by
  rw [← peterssonSL_eq_mapGL, ← peterssonPositiveSlash_two_eq_classical _
    (peterssonSL_det g.val |>.symm ▸ zero_lt_one)]
  exact peterssonWeightTwoEndpoint_slash hN hm g

theorem peterssonWeightTwoEndpoint_zero_at_cusps_general {N : ℕ} (hN : 0 < N) {m : ℤ} (hm : 0 < m)
    {c : OnePoint ℝ} (hc : IsCusp c ((CongruenceSubgroup.Gamma0 N).map (mapGL ℝ))) :
    c.IsZeroAt (peterssonWeightTwoEndpoint hN m) 2 := by
  let : NeZero N := ⟨hN.ne'⟩
  have hcSL := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
    ((CongruenceSubgroup.Gamma0 N).map (mapGL ℝ))).mp hc
  obtain ⟨A, rfl⟩ := isCusp_SL2Z_iff'.mp hcSL
  apply (OnePoint.isZeroAt_iff rfl).mpr
  change IsZeroAtImInfty (peterssonWeightTwoEndpoint hN m ∣[(2 : ℤ)] mapGL ℝ A)
  have hA : 0 < (peterssonSL A).val.det := by rw [peterssonSL_det]; norm_num
  rw [← peterssonSL_eq_mapGL, ← peterssonPositiveSlash_two_eq_classical _ hA]
  exact peterssonWeightTwoEndpoint_chart_zero_atImInfty N A hm

 
 
def peterssonWeightTwoCuspFormGeneral {N : ℕ} (hN : 0 < N) {m : ℤ} (hm : 0 < m) :
    CuspForm ((CongruenceSubgroup.Gamma0 N).map (mapGL ℝ)) 2 where
  toFun := peterssonWeightTwoEndpoint hN m
  slash_action_eq' g hg := by
    obtain ⟨g, h, rfl⟩ := hg
    exact peterssonWeightTwoEndpoint_classical_slash hN hm ⟨g, h⟩
  holo' := peterssonWeightTwoEndpoint_mdifferentiable hN hm
  zero_at_cusps' hc := peterssonWeightTwoEndpoint_zero_at_cusps_general hN hm hc

theorem two_endpoint_profile {r s : ℕ} (hs : 0 < s) (hrs : r.Coprime s)
    (m : ℤ) (x : ℝ) :
    peterssonWeightTwoCrossCuspEndpoint hs hrs m (horocyclePoint x 1 one_pos:ℂ) =
      twoProfile hs hrs m 1 x := by
  unfold peterssonWeightTwoCrossCuspEndpoint twoProfile
  apply tsum_congr
  intro n
  refine congrArg (fun w : ℂ => w * cuspPhase n x) ?_
  change peterssonWeightTwoCrossCuspMode hs hrs m n 0 1 = _
  unfold peterssonWeightTwoCrossCuspMode twoMode
  apply tsum_congr
  intro c
  simp only [peterssonWeightTwoRegularizedKernel,Real.rpow_zero,Complex.ofReal_one,
    one_mul,peterssonWeightTwoCuspPhase_eq]
  rfl

end
end Goldbach.Dyadic2k.HighModulus.R10Petersson
end

/- Source module R11OrthoTwoLimit

-/
section
open Complex Matrix Set MeasureTheory UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm Pointwise
namespace Goldbach.Dyadic2k.HighModulus.R10Petersson
open BilateralLocal.Petersson
noncomputable section

 
 
open Filter ConjAct Matrix.SpecialLinearGroup
open scoped ENNReal Topology
local instance (N₀ : ℕ) [NeZero N₀] : Fintype (Cosets N₀) := cosetFintype N₀
set_option maxHeartbeats 1100000 in
private theorem petersson_weightTwo_cusp_weight_bounded {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, ‖f z‖ * z.im ^ 2 ≤ C := by
  obtain ⟨c, hc, hDecay⟩ := CuspFormClass.exp_decay_atImInfty' f
  obtain ⟨M, hM⟩ := Asymptotics.isBigO_iff.mp hDecay
  have hIm : Tendsto UpperHalfPlane.im atImInfty atTop := tendsto_comap
  have hExp := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 : ℝ) c hc
  have hExp₁ : ∀ᶠ z : ℍ in atImInfty, z.im ^ 2 * Real.exp (-(c * z.im)) ≤ 1 := by
    have hTerm := ((tendsto_order.mp (hExp.comp hIm)).2 1 zero_lt_one)
    filter_upwards [hTerm] with z hz
    simpa only [Function.comp_def, Real.rpow_two, neg_mul] using hz.le
  have hHigh : ∀ᶠ z : ℍ in atImInfty, ‖f z‖ * z.im ^ 2 ≤ max 0 M := by
    filter_upwards [hM, hExp₁] with z hz hz'
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)] at hz
    calc
      _ ≤ (M * Real.exp (-c * z.im)) * z.im ^ 2 := mul_le_mul_of_nonneg_right hz (sq_nonneg _)
      _ = M * (z.im ^ 2 * Real.exp (-(c * z.im))) := by rw [neg_mul]; ring
      _ ≤ (max 0 M) * (z.im ^ 2 * Real.exp (-(c * z.im))) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ _ := mul_le_of_le_one_right (le_max_left _ _) hz'
  obtain ⟨Y, hY⟩ := (atImInfty_mem {z : ℍ | ‖f z‖ * z.im ^ 2 ≤ max 0 M}).mp hHigh
  obtain ⟨A, hA⟩ := CuspFormClass.exists_bound f
  have hA' (z : ℍ) : ‖f z‖ ≤ A / z.im := by
    simpa [Real.rpow_one] using hA z
  refine ⟨max (max 0 M) ((max 0 A) * max 0 Y), (le_max_left _ _).trans (le_max_left _ _), fun z => ?_⟩
  by_cases hz : Y ≤ z.im
  · exact (hY z hz).trans (le_max_left _ _)
  · calc
      _ ≤ (A / z.im) * z.im ^ 2 := mul_le_mul_of_nonneg_right (hA' z) (sq_nonneg _)
      _ = A * z.im := by field_simp [z.im_pos.ne']
      _ ≤ (max 0 A) * max 0 Y := mul_le_mul (le_max_right _ _) ((le_of_not_ge hz).trans (le_max_right _ _))
        z.im_pos.le (le_max_left _ _)
      _ ≤ _ := le_max_right _ _

set_option maxHeartbeats 1650000 in
private theorem peterssonWeightTwoPair_uniform_on_fdo {N : ℕ} [NeZero N]
    (f : PeterssonCuspSpace N 2) {m : ℤ} (hm : 0 < m) (A : SL(2, ℤ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ z ∈ ModularGroup.fdo,
      ‖petersson 2 (peterssonWeightTwoRegularizedSeries N m ε) f (A • z)‖ ≤ C := by
  let Γ := (CongruenceSubgroup.Gamma0 N).map (mapGL ℝ)
  let fA := CuspForm.translate f (mapGL ℝ A)
  have : ((toConjAct (mapGL ℝ A)⁻¹) • Γ).IsArithmetic := by
    simpa [(show Rat.castHom ℝ = algebraMap ℚ ℝ by rfl), map_inv, map_mapGL]
      using! Subgroup.IsArithmetic.conj Γ (mapGL ℚ A)⁻¹
  obtain ⟨B, hB, hFA⟩ := petersson_weightTwo_cusp_weight_bounded fA
  obtain ⟨D, hD, hP⟩ := peterssonWeightTwoRegularizedSeries_chart_uniform_general (NeZero.pos N) hm A
    (Y := 1 / 2) (by norm_num)
  refine ⟨D * B, mul_nonneg hD hB, fun ε hε z hz => ?_⟩
  let P := peterssonWeightTwoRegularizedSeries N m ε
  have hSL : (fA : ℍ → ℂ) = (f : ℍ → ℂ) ∣[(2 : ℤ)] A := by
    rw [ModularForm.SL_slash]
    rfl
  have hPSL : (P ∣[(2 : ℤ)] A) = peterssonPositiveSlash 2 (peterssonSL A) P := by
    rw [peterssonPositiveSlash_two_eq_classical _ (peterssonSL_det A |>.symm ▸ zero_lt_one),
      peterssonSL_eq_mapGL, ModularForm.SL_slash]
    rfl
  change ‖petersson 2 P f (A • z)‖ ≤ _
  rw [← UpperHalfPlane.petersson_slash_SL, ← hSL, hPSL, petersson, norm_mul, norm_mul,
    Complex.norm_conj, zpow_ofNat, norm_pow, Complex.norm_real, Real.norm_of_nonneg z.im_pos.le, mul_assoc]
  exact mul_le_mul (hP ε hε z (petersson_half_le_im_of_mem_fdo hz)) (hFA z) (by positivity) hD

set_option maxHeartbeats 1300000 in
private theorem peterssonWeightTwoPair_uniform {N : ℕ} [NeZero N]
    (f : PeterssonCuspSpace N 2) {m : ℤ} (hm : 0 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ z ∈ peterssonClassicalDomain N,
      ‖petersson 2 (peterssonWeightTwoRegularizedSeries N m ε) f z‖ ≤ C := by
  classical
  let Q := Cosets N
  choose C hC hBound using fun q : Q => peterssonWeightTwoPair_uniform_on_fdo f hm (q.out : SL(2, ℤ))⁻¹
  refine ⟨∑ q, C q, Finset.sum_nonneg fun q _ => hC q, fun ε hε z hz => ?_⟩
  obtain ⟨q, hq⟩ := mem_iUnion.mp hz
  obtain ⟨w, hw, rfl⟩ := hq
  exact (hBound q ε hε w hw).trans (Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ q))

theorem peterssonWeightTwoRegularizedPair_unfold {N : ℕ} [NeZero N]
    (f : PeterssonCuspSpace N 2) {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (petersson 2 (peterssonWeightTwoRegularizedSeries N (m : ℤ) ε) f) (peterssonClassicalDomain N) ∧
    (∫ z in peterssonClassicalDomain N, petersson 2 (peterssonWeightTwoRegularizedSeries N (m : ℤ) ε) f z) =
      ((Real.Gamma (1 + ε) / (4 * Real.pi * (m : ℝ)) ^ (1 + ε) : ℝ) : ℂ) * peterssonInfinityCoefficient f m := by
  have h := reg_unfold (by decide : Even 2) f hm (ε:=ε)
    (by norm_num;linarith) (classical_FD N)
  rw [show ε + (↑(2:ℕ):ℝ) - 1 = 1+ε by push_cast;ring] at h
  exact h
set_option maxHeartbeats 1300000 in
 
 
theorem tendsto_peterssonWeightTwoRegularizedPair_general {N : ℕ} [NeZero N]
    (f : PeterssonCuspSpace N 2) {m : ℤ} (hm : 0 < m) :
    Tendsto (fun ε => ∫ z in peterssonClassicalDomain N,
      petersson 2 (peterssonWeightTwoRegularizedSeries N m ε) f z) (𝓝[>] (0 : ℝ))
      (𝓝 (innerCosets (peterssonWeightTwoCuspFormGeneral (NeZero.pos N) hm) f)) := by
  let : IsFiniteMeasure ((volume : Measure ℍ).restrict (peterssonClassicalDomain N)) :=
    peterssonClassicalDomain_finiteMeasure N
  obtain ⟨C, _, hC⟩ := peterssonWeightTwoPair_uniform f hm
  rw [classical_integral]
  change Tendsto (fun ε => ∫ z in peterssonClassicalDomain N,
    petersson 2 (peterssonWeightTwoRegularizedSeries N m ε) f z) _
    (𝓝 (∫ z in peterssonClassicalDomain N, petersson 2 (peterssonWeightTwoEndpoint (NeZero.pos N) m) f z))
  have hI : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT_of_mem ⟨le_rfl, zero_lt_one⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun _ : ℍ => C)
  · filter_upwards [hI] with ε hε
    exact (petersson_continuous 2 (continuous_peterssonWeightTwoRegularizedSeries _ hm hε.1)
      (ModularFormClass.continuous f)).aestronglyMeasurable
  · filter_upwards [hI] with ε hε

    have hD := classical_measurable N
    exact ae_restrict_of_forall_mem hD (hC ε ⟨hε.1, hε.2.le⟩)
  · exact integrable_const C
  · apply Eventually.of_forall
    intro z
    have hCont : Continuous (fun x : ℂ => conj x) := Complex.conjCLE.continuous
    have h := (hCont.tendsto _).comp
      (tendsto_peterssonWeightTwoRegularizedSeries_zero (NeZero.pos N) hm z)
    exact (h.mul_const (f z)).mul_const ((z.im : ℂ) ^ (2 : ℤ))

set_option maxHeartbeats 1150000 in
 
 
theorem peterssonInnerCosets_poincare_weightTwo_general {N : ℕ} [NeZero N]
    (f : PeterssonCuspSpace N 2) {m : ℕ} (hm : 0 < m) :
    innerCosets (peterssonWeightTwoCuspFormGeneral (NeZero.pos N)
      (m := (m : ℤ)) (by exact_mod_cast hm)) f =
      (peterssonCoefficientWeight 2 m : ℂ) * peterssonInfinityCoefficient f m := by
  let a := 4 * Real.pi * (m : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have hGamma : ContinuousAt Real.Gamma 1 :=
    (Real.hasDerivAt_Gamma_of_pos zero_lt_one).continuousAt
  have hAt : Tendsto (fun ε : ℝ => (1 : ℝ) + ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds.add nhdsWithin_le_nhds :
      Tendsto (fun ε : ℝ => (1 : ℝ) + ε) (𝓝[>] (0 : ℝ)) (𝓝 (1 + 0)))
  have hG := hGamma.tendsto.comp hAt
  have hA := ((Real.continuous_const_rpow ha.ne').tendsto 1).comp hAt
  rw [Real.Gamma_one] at hG
  rw [Real.rpow_one] at hA
  have hRatio := hG.div hA ha.ne'
  have hK : peterssonCoefficientWeight 2 m = 1 / a := by
    unfold peterssonCoefficientWeight a
    norm_num [Real.Gamma_one, Real.rpow_one]
  have hL := ((Complex.continuous_ofReal.tendsto (1 / a)).comp hRatio).mul_const (peterssonInfinityCoefficient f m)
  have hMate : Tendsto (fun ε => ∫ z in peterssonClassicalDomain N,
      petersson 2 (peterssonWeightTwoRegularizedSeries N (m : ℤ) ε) f z) (𝓝[>] (0 : ℝ))
      (𝓝 ((peterssonCoefficientWeight 2 m : ℂ) * peterssonInfinityCoefficient f m)) := by
    rw [hK]
    apply hL.congr'
    have hI : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT_of_mem ⟨le_rfl, zero_lt_one⟩
    filter_upwards [hI] with ε hε
    exact (peterssonWeightTwoRegularizedPair_unfold f hm hε.1).2.symm
  exact tendsto_nhds_unique (tendsto_peterssonWeightTwoRegularizedPair_general f (by exact_mod_cast hm)) hMate

end
end Goldbach.Dyadic2k.HighModulus.R10Petersson
end

/- Source module R11OrthoTrace

-/
section
open Filter MeasureTheory Set UpperHalfPlane Finset
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section
namespace R10Petersson

variable {r s : ℕ} [NeZero (r*s)] {b d : ℤ}
  (hr : (r:ℤ) ≠ 0) (hw : (r:ℤ)*1*d-(s:ℤ)*b*1 = 1)
  (hs : 0 < s) (hrs : r.Coprime s)

theorem poincare_input : PoincareInput hr hw hs hrs := by
  apply poincare_of_two
  intro m hm
  have hm' : 0 < (m:ℤ) := by exact_mod_cast hm
  have hr' : 0 < r := Nat.pos_of_ne_zero (by exact_mod_cast hr)
  have hN := Nat.mul_pos hr' hs
  let P : PeterssonCuspSpace (r*s) 2 := peterssonWeightTwoCuspFormGeneral hN hm'
  refine ⟨P,fun f => peterssonInnerCosets_poincare_weightTwo_general f hm,fun x => ?_⟩
  have hBez : (r:ℤ)*d-(s:ℤ)*b=1 := by simpa using hw
  have he : (P:ℍ → ℂ) = peterssonWeightTwoEndpoint hN m := rfl
  by_cases hr₁ : r=1
  · subst r
    have ha : 0 < (dyadicAtkinLehnerGL hr hw).det.val := by
      rw [r9_atkin_det];norm_num
    rw [positive_eq_slash _ ha,one_slash hr hw,he,ite_eq_left rfl,
      peterssonWeightTwoEndpoint,seed_one,two_endpoint_profile]
    simp only [one_mul]
  · rw [he,ite_eq_right hr₁,zero_add,
      peterssonWeightTwoEndpoint_atkinLehner (by omega) hs hrs hBez hm']
    exact two_endpoint_profile hs hrs m x

end R10Petersson
open R10Petersson
namespace R9EigenData

local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.H k₀) := p₀.fH k₀
variable {Ω : Type} [MeasurableSpace Ω] {p : R8Spectrum Ω}
    {r s : ℕ} [NeZero (r*s)] {b d : ℤ} {hr : (r:ℤ) ≠ 0}
    {hw : (r:ℤ)*1*d-(s:ℤ)*b*1 = 1}
    {ε : ℤ} {B B' : Ω → ℕ → ℂ}
    (e : R9EigenData p (r*s) (dyadicAtkinLehnerGL hr hw) ε B B')

theorem complete_petersson (he : |ε| = 1) {hs : 0 < s} {hrs : r.Coprime s}
    (hf : e.HolComplete) :
    R8Spectrum.R9Petersson (e.joint he).d ((e.joint he).right he) hs hrs :=
  e.poincare_petersson he hf (poincare_input hr hw hs hrs)

end R9EigenData
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R12OrthoFinite

-/
section
open Complex Filter Set MeasureTheory UpperHalfPlane Asymptotics
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm Pointwise
namespace Goldbach.Dyadic2k.HighModulus.R12Ortho
open BilateralLocal.Petersson R10Petersson
noncomputable section
abbrev Γ (N : ℕ) := (CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)
abbrev Q (N : ℕ) := 𝒮ℒ ⧸ ((Γ N).subgroupOf 𝒮ℒ)
variable {N k : ℕ} [NeZero N] (f : PeterssonCuspSpace N k)
 
 
theorem norm_isBigO : (ModularForm.norm 𝒮ℒ f : ℍ → ℂ) =O[atImInfty] (f : ℍ → ℂ) := by
  classical
  let := Fintype.ofFinite (Q N)
  let q : Q N := ⟦(1 : 𝒮ℒ)⟧
  have hq : SlashInvariantForm.quotientFunc f q = f := by
    rw [show q = ⟦(1 : 𝒮ℒ)⟧ from rfl, SlashInvariantForm.quotientFunc_mk]
    simp [SlashAction.slash_one]
  have hall (u : Q N) : IsBoundedAtImInfty (SlashInvariantForm.quotientFunc f u) := by
    induction u using Quotient.inductionOn with
    | h g =>
      rw [SlashInvariantForm.quotientFunc_mk]
      obtain ⟨A,hA⟩ := (show (g.val)⁻¹ ∈ 𝒮ℒ from inv_mem g.property)
      rw [← hA]
      exact ModularFormClass.bdd_at_infty_slash f A
  have hprod : (fun z => ∏ u ∈ Finset.univ.erase q, SlashInvariantForm.quotientFunc f u z)
      =O[atImInfty] fun z => ∏ _ ∈ Finset.univ.erase q, (1 : ℂ) := by
    apply IsBigO.finsetProd (g:=fun _ _ => (1:ℂ))
    intro u _
    rw [← isBigO_norm_right]
    simp only [norm_one]
    exact hall u
  rw [ModularForm.coe_norm, ← Finset.mul_prod_erase _ _ (Finset.mem_univ q),hq]
  simpa only [Finset.prod_const_one,mul_one,Finset.prod_fn,Pi.mul_def]
    using (isBigO_refl (f : ℍ → ℂ) atImInfty).mul hprod

theorem norm_order : (qExpansion 1 (f : ℍ → ℂ)).order ≤
    (qExpansion 1 (ModularForm.norm 𝒮ℒ f)).order := by
  have h := (norm_isBigO f).orderAtInfty_le
  rw [orderAtInfty_eq_qExpansion_order one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex f (one_mem_strictPeriods_Gamma0_map N))
      (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f),
    orderAtInfty_eq_qExpansion_order one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex _ one_mem_strictPeriods_SL)
      (ModularFormClass.holo _) (ModularFormClass.bdd_at_infty _)] at h
  simp only [EReal.coe_one,div_one] at h
  exact_mod_cast h

def sturmLength (N k : ℕ) := ((k:ℤ) * (Nat.card (Q N):ℤ)).toNat / 12 + 1

theorem sturm (h : ∀ i < sturmLength N k, peterssonInfinityCoefficient f i = 0) : f = 0 := by
  by_contra hf
  have hne : (f:ℍ → ℂ) ≠ 0 := fun hf' => hf (DFunLike.coe_injective hf')
  apply ModularForm.norm_ne_zero 𝒮ℒ hne
  apply ModularForm.sturm_bound_levelOne
  refine lt_of_lt_of_le ?_ ((PowerSeries.nat_le_order _ _ h).trans (norm_order f))
  exact_mod_cast Nat.lt_succ_self _

def trunc (N k : ℕ) :
    PeterssonCuspSpace N k →ₗ[ℂ] Fin (sturmLength N k) → ℂ where
  toFun f i := peterssonInfinityCoefficient f i
  map_add' f g := by
    funext i
    change PowerSeries.coeff _ (qExpansion 1 ((f:ℍ → ℂ) + (g:ℍ → ℂ))) = _
    rw [ModularForm.qExpansion_add one_pos (one_mem_strictPeriods_Gamma0_map N), map_add]
    rfl
  map_smul' c f := by
    funext i
    change PowerSeries.coeff _ (qExpansion 1 (c • (f:ℍ → ℂ))) = _
    rw [ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma0_map N), map_smul]
    rfl

theorem trunc_injective : Function.Injective (trunc N k) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro g hg
  apply sturm g
  intro i hi
  exact congrFun (LinearMap.mem_ker.mp hg) ⟨i,hi⟩

theorem finite : FiniteDimensional ℂ (PeterssonCuspSpace N k) :=
  Module.Finite.of_injective (trunc N k) trunc_injective

end
end Goldbach.Dyadic2k.HighModulus.R12Ortho
end

/- Source module R12OrthoCore

-/
section
open Filter Set MeasureTheory UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm Pointwise ENNReal
namespace Goldbach.Dyadic2k.HighModulus.R12Ortho
open BilateralLocal.Petersson R10Petersson
noncomputable section
variable {N k : ℕ} [NeZero N] (f g : PeterssonCuspSpace N k)

theorem integrable_pair :
    Integrable (petersson (k:ℤ) f g) (levelMeasure N) := by
  let : IsFiniteMeasure ((volume:Measure ℍ).restrict (peterssonClassicalDomain N)) :=
    peterssonClassicalDomain_finiteMeasure N
  obtain ⟨C,hC⟩ := CuspFormClass.petersson_bounded_left (k:ℤ) (Γ N) f g
  apply ((classical_FD N).integrableOn_iff
    (gamma0_isFundamentalDomain N) (r9_petersson_level f g)).mp
  exact (integrable_const C).mono'
    (petersson_continuous _ (ModularFormClass.continuous f)
      (ModularFormClass.continuous g)).aestronglyMeasurable (Eventually.of_forall hC)

theorem volume_open : Measure.IsOpenPosMeasure (volume : Measure ℍ) := by
  let : Measure.IsOpenPosMeasure (Measure.comap UpperHalfPlane.coe (volume : Measure ℂ)) :=
    Measure.IsOpenPosMeasure.comap volume isOpenEmbedding_coe
  have h : Measure.comap UpperHalfPlane.coe (volume : Measure ℂ) ≪ (volume : Measure ℍ) := by
    rw [UpperHalfPlane.volume_def]
    refine withDensity_absolutelyContinuous' (Measurable.aemeasurable (by fun_prop))
      (ae_of_all _ fun τ ↦ ?_)
    simp [← NNReal.coe_ne_zero, τ.im_ne_zero]
  exact h.isOpenPosMeasure

omit [NeZero N] in
private theorem pair_nonneg (z : ℍ) : 0 ≤ (petersson (k:ℤ) f f z).re := by
  rw [r8_density_eq, Complex.ofReal_re,peterssonMassDensity]
  exact mul_nonneg (sq_nonneg _) (pow_nonneg z.im_pos.le _)

theorem pair_definite (h : r10Pair f f = 0) : f = 0 := by
  have hreal : ∫ z, (petersson (k:ℤ) f f z).re ∂levelMeasure N = 0 := by
    refine (integral_re (integrable_pair f f)).trans ?_
    exact congrArg Complex.re h
  have ha : (fun z => (petersson (k:ℤ) f f z).re) =ᵐ[levelMeasure N] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (pair_nonneg f))
      (integrable_pair f f).re).mp hreal
  let F : ℍ → ℝ≥0∞ := fun z => ENNReal.ofReal (petersson (k:ℤ) f f z).re
  have hc : Continuous F := ENNReal.continuous_ofReal.comp (Complex.continuous_re.comp (petersson_continuous (k:ℤ) (ModularFormClass.continuous f)
    (ModularFormClass.continuous f)))
  have hi : ∫⁻ z, F z ∂volume = 0 := by
    rw [(gamma0_isFundamentalDomain N).lintegral_eq_tsum'']
    refine (tsum_congr ?_).trans (tsum_zero (β:=Gamma0Perm N))

    intro γ
    apply (lintegral_eq_zero_iff (hc.measurable.comp (measurable_const_smul γ))).mpr
    filter_upwards [ha] with z hz
    change ENNReal.ofReal (petersson _ _ _ (γ • z)).re = 0
    rw [r9_petersson_level,show (petersson _ _ _ z).re = 0 from hz, ENNReal.ofReal_zero]
  let : Measure.IsOpenPosMeasure (volume : Measure ℍ) := volume_open
  have hF : F = 0 := (hc.ae_eq_iff_eq volume continuous_zero).mp
    ((lintegral_eq_zero_iff hc.measurable).mp hi)
  apply DFunLike.ext
  intro z
  have hz := (ENNReal.ofReal_eq_zero.mp (show ENNReal.ofReal (petersson (k:ℤ) f f z).re = 0
    from congrFun hF z)).antisymm (pair_nonneg f z)
  rw [r8_density_eq, Complex.ofReal_re,peterssonMassDensity] at hz
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ z.im_ne_zero)))

abbrev core (N k : ℕ) [NeZero N] : InnerProductSpace.Core ℂ (PeterssonCuspSpace N k) :=
  { inner := r10Pair
  , conj_inner_symm f g := r10_pair_swap g f
  , re_inner_nonneg f := by
      change 0 ≤ RCLike.re (∫ z, petersson (k:ℤ) f f z ∂levelMeasure N)
      rw [← integral_re (integrable_pair f f)]
      exact integral_nonneg (pair_nonneg f)
  , add_left f g h := by
      unfold r10Pair
      rw [← integral_add (integrable_pair f h) (integrable_pair g h)]
      congr 1
      funext z
      simp [petersson,add_mul]
  , smul_left f g c := by
      unfold r10Pair
      rw [← integral_const_mul]
      congr 1
      funext z
      simp [petersson,mul_assoc]
  , definite := pair_definite
  }

end
end Goldbach.Dyadic2k.HighModulus.R12Ortho
end

/- Source module R12OrthoInvariant

-/
section
open Filter Set MeasureTheory UpperHalfPlane Matrix
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm Pointwise
namespace Goldbach.Dyadic2k.HighModulus.R12Ortho
open BilateralLocal.Petersson
noncomputable section
variable {N k r s : ℕ} {a b c d : ℤ}

theorem realGL_eq (γ : SL(2,ℤ)) (hg : γ.val.det ≠ 0) :
    oldform_realGL γ.val hg = Matrix.SpecialLinearGroup.mapGL ℝ γ := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rfl

theorem W_invariant (hr : (r:ℤ) ≠ 0) (had : (r : ℤ) * a * d - (s : ℤ) * b * c = 1)
    (f : PeterssonCuspSpace (r*s) k)
    (γ : SL(2,ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 (r*s)) :
    let W := dyadicAtkinLehnerGL hr had
    r9Slash k (Matrix.SpecialLinearGroup.mapGL ℝ γ) (r9Slash k W f) = r9Slash k W f := by
  have hr₀ : r ≠ 0 := by exact_mod_cast hr
  let Wm := dyadicAtkinLehnerMatrix r s a b c d
  let W := dyadicAtkinLehnerGL (by exact_mod_cast hr₀) had
  have hW : Wm.det ≠ 0 := by
    rw [det_dyadicAtkinLehnerMatrix had]
    exact_mod_cast hr₀
  have hγL : (r : ℤ) * s ∣ γ.val 1 0 := by
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ.val 1 0) (r * s)).mp
      (CongruenceSubgroup.Gamma0_mem.mp hγ)
    simpa only [Nat.cast_mul] using hh
  obtain ⟨δ, hδL, hδdet, heq⟩ := dyadicAtkinLehner_conjugate_reverse
    (by exact_mod_cast hr₀) had γ.val hγL
  have hδGamma : (⟨δ, hδdet.trans γ.property⟩ : Matrix.SpecialLinearGroup (Fin 2) ℤ) ∈
      CongruenceSubgroup.Gamma0 (r * s) := by
    apply CongruenceSubgroup.Gamma0_mem.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    exact_mod_cast hδL
  have hδ₀ : δ.det ≠ 0 := (hδdet.trans γ.property).symm ▸ one_ne_zero
  have hγ₀ : γ.val.det ≠ 0 := γ.property.symm ▸ one_ne_zero
  have hGL : W * oldform_realGL γ.val hγ₀ = oldform_realGL δ hδ₀ * W := by
    change oldform_realGL Wm hW * oldform_realGL γ.val hγ₀ =
      oldform_realGL δ hδ₀ * oldform_realGL Wm hW
    rw [← oldform_realGL_mul, ← oldform_realGL_mul]
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => (M i j : ℝ)) heq
  change r9Slash k _ (r9Slash k W f) = _
  rw [r9_slash_mul,← realGL_eq γ hγ₀,hGL,← r9_slash_mul,
    realGL_eq ⟨δ, hδdet.trans γ.property⟩ hδ₀, r9_slash_level f hδGamma]

theorem T_invariant (hN : Odd N) (f : PeterssonCuspSpace N k)
    (γ : SL(2,ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) :
    r9Slash k (Matrix.SpecialLinearGroup.mapGL ℝ γ) (r9HolSum k f) = r9HolSum k f := by
  have h : (N:ℤ) ∣ γ.val 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (γ.val 1 0) N).mp (CongruenceSubgroup.Gamma0_mem.mp hγ)
  obtain ⟨c,hc⟩ := h
  have had : ((1:ℕ):ℤ) * γ.val 0 0 * γ.val 1 1 - (N:ℤ) * γ.val 0 1 * c = 1 := by
    have hdet := γ.property
    rw [Matrix.det_fin_two,hc] at hdet
    push_cast
    linear_combination hdet
  have hA : dyadicAtkinLehnerGL (by norm_num) had = SpecialLinearGroup.mapGL ℝ γ := by
    rw [← realGL_eq γ (by rw [γ.property];decide)]
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change ((dyadicAtkinLehnerMatrix (1:ℕ) N (γ.val 0 0) (γ.val 0 1) c (γ.val 1 1)) i j : ℝ)
      = (γ.val i j:ℝ)
    fin_cases i <;> fin_cases j <;> simp [dyadicAtkinLehnerMatrix,hc]
  have hC : ∀ g : PeterssonCuspSpace (1*N) k, r9Slash k (SpecialLinearGroup.mapGL ℝ γ)
      (r9HolSum k g) = r9HolSum k (r9Slash k (SpecialLinearGroup.mapGL ℝ γ) g) := by
    intro g
    rw [← hA]
    exact r9_slash_commute odd_one hN one_ne_zero had g
  rw [one_mul] at hC
  rw [hC f,r9_slash_level f hγ]

theorem to_standard {f : ℍ → ℂ} (γ : SL(2,ℤ))
    (h : r9Slash k (SpecialLinearGroup.mapGL ℝ γ) f = f) :
    f ∣[(k:ℤ)] (SpecialLinearGroup.mapGL ℝ γ) = f := by
  simpa [r9Slash] using h
end
end Goldbach.Dyadic2k.HighModulus.R12Ortho
end

/- Source module R12OrthoOperators

-/
section
open Filter Set MeasureTheory UpperHalfPlane Matrix ConjAct
open scoped Manifold MatrixGroups UpperHalfPlane ComplexConjugate ModularForm Pointwise
namespace Goldbach.Dyadic2k.HighModulus.R12Ortho
open BilateralLocal.Petersson
noncomputable section
variable {N k r s : ℕ} {a b c d : ℤ}

theorem slash_properties [NeZero N] (f : PeterssonCuspSpace N k)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det ≠ 0) :
    MDiff (r9Slash k (oldform_realGL M hM) f) ∧
    ∀ c : OnePoint ℝ, IsCusp c (Γ N) → c.IsZeroAt (r9Slash k (oldform_realGL M hM) f) k := by
  let A := oldform_realGL M hM
  let B : GL (Fin 2) ℚ := GeneralLinearGroup.mkOfDetNeZero
      (M.map (Int.castRingHom ℚ)) (by
    change ((Int.castRingHom ℚ).mapMatrix M).det ≠ 0
    rw [← RingHom.map_det]
    change (M.det : ℚ) ≠ 0
    exact_mod_cast hM)
  have hB : GeneralLinearGroup.map (Rat.castHom ℝ) B = A := by
    apply GeneralLinearGroup.ext
    intro i j
    change (((M i j : ℤ):ℚ):ℝ) = ((M i j : ℤ):ℝ)
    norm_cast
  have : ((toConjAct A⁻¹) • Γ N).IsArithmetic := by
    simpa only [map_inv,hB] using Subgroup.IsArithmetic.conj (Γ N) B⁻¹
  let F := ((Real.sqrt |A.det.val|:ℂ)^((2:ℤ)-k)) • CuspForm.translate f A
  refine ⟨ModularFormClass.holo F, fun c hc => ?_⟩
  apply CuspFormClass.zero_at_cusps F
  exact (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mpr
    ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (Γ N)).mp hc)

theorem hecke_properties [NeZero N] (f : PeterssonCuspSpace N k) (i : Fin 3) :
    MDiff (r9Slash k (dyadicHeckeGL i) f) ∧
    ∀ c : OnePoint ℝ, IsCusp c (Γ N) → c.IsZeroAt (r9Slash k (dyadicHeckeGL i) f) k :=
  slash_properties f _ _

def Tform [NeZero N] (hN : Odd N) (f : PeterssonCuspSpace N k) :
    PeterssonCuspSpace N k where
  toFun := r9HolSum k f
  slash_action_eq' := by
    rintro A ⟨γ,hγ,rfl⟩
    exact to_standard γ (T_invariant hN f γ hγ)
  holo' := MDifferentiable.sum (t:=Finset.univ) (fun i _ => (hecke_properties f i).1)
  zero_at_cusps' := by
    intro c hc
    rw [r9HolSum,Fin.sum_univ_three]
    exact (((hecke_properties f 0).2 c hc).add ((hecke_properties f 1).2 c hc)).add
      ((hecke_properties f 2).2 c hc)

def Wform [NeZero (r*s)] (hr : (r:ℤ) ≠ 0) (hw : (r:ℤ)*a*d-(s:ℤ)*b*c=1)
    (f : PeterssonCuspSpace (r*s) k) : PeterssonCuspSpace (r*s) k where
  toFun := r9Slash k (dyadicAtkinLehnerGL hr hw) f
  slash_action_eq' := by
    rintro A ⟨γ,hγ,rfl⟩
    exact to_standard γ (W_invariant hr hw f γ hγ)
  holo' := (slash_properties f (dyadicAtkinLehnerMatrix r s a b c d)
    (by rw [det_dyadicAtkinLehnerMatrix hw];exact hr)).1
  zero_at_cusps' {x} hx := (slash_properties f (dyadicAtkinLehnerMatrix r s a b c d)
    (by rw [det_dyadicAtkinLehnerMatrix hw];exact hr)).2 x hx

theorem slash_add (k : ℕ) (A : GL (Fin 2) ℝ) (f g : ℍ → ℂ) :
    r9Slash k A (f+g) = r9Slash k A f + r9Slash k A g := by
  simp [r9Slash,smul_add]

theorem slash_smul (k : ℕ) {A : GL (Fin 2) ℝ} (hA : 0 < A.det.val)
    (u : ℂ) (f : ℍ → ℂ) : r9Slash k A (u • f) = u • r9Slash k A f := by
  simp only [r9Slash,ModularForm.smul_slash,σ,hA,↓reduceIte]
  rw [smul_comm]
  rfl

def T [NeZero N] (hN : Odd N) (k : ℕ) : Module.End ℂ (PeterssonCuspSpace N k) where
  toFun := Tform hN
  map_add' f g := by
    apply DFunLike.coe_injective
    change r9HolSum k ((f:ℍ → ℂ)+g) = r9HolSum k f + r9HolSum k g
    simp only [r9HolSum,slash_add,Finset.sum_add_distrib]
  map_smul' u f := by
    apply DFunLike.coe_injective
    change r9HolSum k (u • (f:ℍ → ℂ)) = u • r9HolSum k f
    have hp (i : Fin 3) : 0 < (dyadicHeckeGL i).det.val := by
      change 0 < ((Int.castRingHom ℝ).mapMatrix (dyadicHeckeMatrix i)).det
      rw [← RingHom.map_det,det_dyadicHeckeMatrix]
      norm_num
    simp only [r9HolSum,slash_smul k (hp _),Finset.smul_sum]

def W [NeZero (r*s)] (hr : (r:ℤ) ≠ 0) (hw : (r:ℤ)*a*d-(s:ℤ)*b*c=1)
    (k : ℕ) : Module.End ℂ (PeterssonCuspSpace (r*s) k) where
  toFun := Wform hr hw
  map_add' f g := DFunLike.coe_injective (slash_add k (dyadicAtkinLehnerGL hr hw) f g)
  map_smul' u f := by
    have hp : 0 < (dyadicAtkinLehnerGL hr hw).det.val := by
      change 0 < ((Int.castRingHom ℝ).mapMatrix (dyadicAtkinLehnerMatrix r s a b c d)).det
      rw [← RingHom.map_det,det_dyadicAtkinLehnerMatrix hw]
      change 0 < ((r:ℤ):ℝ)
      exact_mod_cast Nat.pos_of_ne_zero (by exact_mod_cast hr : r ≠ 0)
    exact DFunLike.coe_injective (slash_smul k hp u f)
end
end Goldbach.Dyadic2k.HighModulus.R12Ortho
end

/- Source module R12OrthoBasis

-/
section
open Filter Set MeasureTheory UpperHalfPlane Matrix
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm Pointwise InnerProductSpace
namespace Goldbach.Dyadic2k.HighModulus.R12Ortho
open BilateralLocal.Petersson R10Petersson
noncomputable section
variable {N k r s : ℕ} {a b c d : ℤ}

abbrev Rank (N k : ℕ) := Fin (Module.finrank ℂ (PeterssonCuspSpace N k))

structure BasisData (hr : (r:ℤ) ≠ 0) (hw : (r:ℤ)*a*d-(s:ℤ)*b*c=1) (k : ℕ) where
  F : Rank (r*s) k → PeterssonCuspSpace (r*s) k
  δ : Rank (r*s) k → ℂ
  unit : ∀ i, ‖δ i‖ = 1
  gram : R8Gram (r*s) k (fun i => (F i : ℍ → ℂ))
  span : Submodule.span ℂ (Set.range F) = ⊤
  eigen : ∀ i, ∃ t, holEigen (F i) t
  slash : ∀ i, r9Slash k (dyadicAtkinLehnerGL hr hw) (F i) = δ i • (F i:ℍ → ℂ)

variable [NeZero (r*s)] (hr : (r:ℤ) ≠ 0) (hw : (r:ℤ)*a*d-(s:ℤ)*b*c=1)

theorem basis_nonempty (hr₀ : Odd r) (hs : Odd s) (hk : 2 ≤ k) :
    Nonempty (BasisData hr hw k) := by
  let E := PeterssonCuspSpace (r*s) k
  let : InnerProductSpace.Core ℂ E := core (r*s) k
  let : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜:=ℂ)
  let : InnerProductSpace ℂ E := InnerProductSpace.ofCore _
  let : FiniteDimensional ℂ E := finite
  let p : R9HolBlock r s k E := {
    a := a, b := b, c := c, d := d, hr := hr, hw := hw
    F := LinearMap.id
    T := T (hr₀.mul hs) k
    W := W hr hw k
    gram := fun _ _ => rfl
    Tact := fun _ => rfl
    Wact := fun _ => rfl }
  obtain ⟨v,hg,he⟩ := p.basis hr₀ hs hk
  choose δ hu hd using fun i => (he i).2
  refine ⟨⟨fun i => v i,δ,hu,hg,?_,fun i => (he i).1,hd⟩⟩
  simpa only [OrthonormalBasis.coe_toBasis] using v.toBasis.span_eq

def basis (hr₀ : Odd r) (hs : Odd s) (hk : 2 ≤ k) : BasisData hr hw k :=
  Classical.choice (basis_nonempty hr hw hr₀ hs hk)

theorem BasisData.coeff_right (v : BasisData hr hw k) (i : Rank (r*s) k) :
    holCoeff (W hr hw k (v.F i)) = fun n => v.δ i * holCoeff (v.F i) n := by
  have h : W hr hw k (v.F i) = v.δ i • v.F i := DFunLike.coe_injective (v.slash i)
  rw [h,r8_hol_coeff]

theorem BasisData.petersson {hw' : (r:ℤ)*1*d-(s:ℤ)*b*1=1} {j : ℕ}
    (v : BasisData hr hw' (2*j+2)) (hs : 0 < s) (hrs : r.Coprime s)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ∑ i, conj (holCoeff (v.F i) m) * (v.δ i * holCoeff (v.F i) n) =
      (↑(2*j+1:ℕ):ℂ)*((if r=1 ∧ m=n then 1 else 0) +
        2*(Real.pi:ℂ)*(Complex.I^(2*j+2))⁻¹*r9PeterssonGeom hs hrs m n j) := by
  simpa only [r8_hol_coeff] using poincare_trace hr hw' hs hrs j v.F (fun i => v.δ i • v.F i) v.gram v.span
    (fun i => (v.slash i).symm) (poincare_input hr hw' hs hrs) m n hm hn

end
end Goldbach.Dyadic2k.HighModulus.R12Ortho
end

/- Source module R9SpecTail

-/
section
open Set MeasureTheory Filter
open scoped ComplexConjugate Topology
namespace Goldbach.Dyadic2k.HighModulus.R9MS
noncomputable section

structure Tail (t : ℝ) where
  value : ℝ → ℝ → ℂ
  dx : ℝ → ℝ → ℂ
  dy : ℝ → ℝ → ℂ
  dxx : ℝ → ℝ → ℂ
  dyy : ℝ → ℝ → ℂ
  continuous_value : ContinuousOn (Function.uncurry value) (Ici 1 ×ˢ Icc 0 1)
  continuous_dx : ContinuousOn (Function.uncurry dx) (Ici 1 ×ˢ Icc 0 1)
  continuous_dy : ContinuousOn (Function.uncurry dy) (Ici 1 ×ˢ Icc 0 1)
  continuous_dxx : ContinuousOn (Function.uncurry dxx) (Ici 1 ×ˢ Icc 0 1)
  continuous_dyy : ContinuousOn (Function.uncurry dyy) (Ici 1 ×ˢ Icc 0 1)
  hasDerivAt_dx : ∀ y ∈ Ici 1, ∀ x ∈ Icc 0 1,
    HasDerivAt (value y) (dx y x) x
  hasDerivAt_dxx : ∀ y ∈ Ici 1, ∀ x ∈ Icc 0 1,
    HasDerivAt (dx y) (dxx y x) x
  hasDerivAt_dy : ∀ y ∈ Ici 1, ∀ x ∈ Icc 0 1,
    HasDerivAt (fun t => value t x) (dy y x) y
  hasDerivAt_dyy : ∀ y ∈ Ici 1, ∀ x ∈ Icc 0 1,
    HasDerivAt (fun t => dy t x) (dyy y x) y
  periodic_value : ∀ y ∈ Ici 1, value y 1 = value y 0
  periodic_dx : ∀ y ∈ Ici 1, dx y 1 = dx y 0
  eigen : ∀ Y ∈ Ici (1:ℝ), ∀ X ∈ Icc (0:ℝ) 1,
    -(Y:ℂ)^2 * (dxx Y X + dyy Y X) = (1/4+(t:ℂ)^2) * value Y X
  mean : ∀ Y ≥ 1, (∫ X in (0:ℝ)..1, value Y X) = 0
  meanDy : ∀ Y ≥ 1, (∫ X in (0:ℝ)..1, dy Y X) = 0
  cap : ℝ
  nonneg : 0 ≤ cap
  bounded : ∀ Y ≥ 1, ∀ X ∈ Icc (0:ℝ) 1, ‖value Y X‖ ≤ cap
  decays : ∀ Y ≥ 1, ∀ X ∈ Icc (0:ℝ) 1, ‖dy Y X‖ ≤ cap / Y

variable {x y : ℝ} (F : Tail x) (G : Tail y)

def topY (n : ℕ) := Real.exp (2*Real.pi*n)

theorem topY_ge (n : ℕ) : 1 ≤ topY n := Real.one_le_exp (by positivity)

def linePair (Y : ℝ) :=
  ∫ X in (0:ℝ)..1, G.value Y X * conj (F.value Y X) / (Y:ℂ)^2

def tailPair (n : ℕ) := ∫ Y in Ioi (topY n), linePair F G Y

def tailFlux (Y : ℝ) :=
  ∫ X in (0:ℝ)..1, G.value Y X * conj (F.dy Y X) - G.dy Y X * conj (F.value Y X)

def whole (a b : ℂ) (n : ℕ) (X : ℝ) :=
  F.value (topY n) X + (Real.sqrt (topY n):ℂ) * value x a b n

def wholeDy (a b : ℂ) (n : ℕ) (X : ℝ) :=
  F.dy (topY n) X + derivEdge x a b n / (Real.sqrt (topY n):ℂ)

def fullFlux (a b c d : ℂ) (n : ℕ) :=
  ∫ X in (0:ℝ)..1, whole G c d n X * conj (wholeDy F a b n X) -
    wholeDy G c d n X * conj (whole F a b n X)

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R9SpecStrip

-/
section
open Complex MeasureTheory Set
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus.R9MS
noncomputable section

 
 
structure CuspGreenData (a b width : ℝ) where
  value : ℝ → ℝ → ℂ
  dx : ℝ → ℝ → ℂ
  dy : ℝ → ℝ → ℂ
  dxx : ℝ → ℝ → ℂ
  dyy : ℝ → ℝ → ℂ
  continuous_value : ContinuousOn (Function.uncurry value) (Icc a b ×ˢ Icc 0 width)
  continuous_dx : ContinuousOn (Function.uncurry dx) (Icc a b ×ˢ Icc 0 width)
  continuous_dy : ContinuousOn (Function.uncurry dy) (Icc a b ×ˢ Icc 0 width)
  continuous_dxx : ContinuousOn (Function.uncurry dxx) (Icc a b ×ˢ Icc 0 width)
  continuous_dyy : ContinuousOn (Function.uncurry dyy) (Icc a b ×ˢ Icc 0 width)
  hasDerivAt_dx : ∀ y ∈ Icc a b, ∀ x ∈ Icc 0 width,
    HasDerivAt (value y) (dx y x) x
  hasDerivAt_dxx : ∀ y ∈ Icc a b, ∀ x ∈ Icc 0 width,
    HasDerivAt (dx y) (dxx y x) x
  hasDerivAt_dy : ∀ y ∈ Icc a b, ∀ x ∈ Icc 0 width,
    HasDerivAt (fun t => value t x) (dy y x) y
  hasDerivAt_dyy : ∀ y ∈ Icc a b, ∀ x ∈ Icc 0 width,
    HasDerivAt (fun t => dy t x) (dyy y x) y
  periodic_value : ∀ y ∈ Icc a b, value y width = value y 0
  periodic_dx : ∀ y ∈ Icc a b, dx y width = dx y 0

  
def cuspGreenFlux {a b width : ℝ} (F G : CuspGreenData a b width) (y : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..width, F.value y x * G.dy y x - F.dy y x * G.value y x

private theorem cuspGreen_integral_swap {a b width : ℝ} (hab : a ≤ b) (hw : 0 ≤ width)
    {H : ℝ → ℝ → ℂ}
    (hH : ContinuousOn (Function.uncurry H) (Icc a b ×ˢ Icc 0 width)) :
    (∫ y in a..b, ∫ x in (0 : ℝ)..width, H y x) =
      ∫ x in (0 : ℝ)..width, ∫ y in a..b, H y x := by
  have hi : Integrable (Function.uncurry H)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (0 : ℝ) width))) := by
    rw [Measure.prod_restrict]
    exact (hH.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simpa only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hw] using
    (integral_integral_swap hi)

private theorem cuspGreen_interval_x {a b width : ℝ} (hw : 0 ≤ width)
    {H : ℝ → ℝ → ℂ} (hH : ContinuousOn (Function.uncurry H) (Icc a b ×ˢ Icc 0 width))
    {y : ℝ} (hy : y ∈ Icc a b) : IntervalIntegrable (H y) volume 0 width := by
  have hc : ContinuousOn (H y) (Icc 0 width) :=
    hH.comp (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨hy, hx⟩)
  exact hc.intervalIntegrable_of_Icc hw

private theorem cuspGreen_interval_y {a b width : ℝ} (hab : a ≤ b)
    {H : ℝ → ℝ → ℂ} (hH : ContinuousOn (Function.uncurry H) (Icc a b ×ˢ Icc 0 width))
    {x : ℝ} (hx : x ∈ Icc 0 width) : IntervalIntegrable (fun y => H y x) volume a b := by
  have hc : ContinuousOn (fun y => H y x) (Icc a b) :=
    hH.comp (continuous_id.prodMk continuous_const).continuousOn (fun y hy => ⟨hy, hx⟩)
  exact hc.intervalIntegrable_of_Icc hab

 

 
theorem cuspGreen_strip {a b width : ℝ} (ha : 0 < a) (hab : a ≤ b) (hw : 0 ≤ width)
    (F G : CuspGreenData a b width) {ell κ : ℂ}
    (hF : ∀ y ∈ Icc a b, ∀ x ∈ Icc 0 width,
      -(y : ℂ) ^ 2 * (F.dxx y x + F.dyy y x) = ell * F.value y x)
    (hG : ∀ y ∈ Icc a b, ∀ x ∈ Icc 0 width,
      -(y : ℂ) ^ 2 * (G.dxx y x + G.dyy y x) = κ * G.value y x) :
    (ell - κ) * (∫ y in a..b, ∫ x in (0 : ℝ)..width, F.value y x * G.value y x / (y : ℂ) ^ 2) =
      cuspGreenFlux F G b - cuspGreenFlux F G a := by
  let X (y x : ℝ) := F.value y x * G.dxx y x - F.dxx y x * G.value y x
  let Y (y x : ℝ) := F.value y x * G.dyy y x - F.dyy y x * G.value y x
  let B (y x : ℝ) := F.value y x * G.dy y x - F.dy y x * G.value y x
  have hX : ContinuousOn (Function.uncurry X) (Icc a b ×ˢ Icc 0 width) :=
    (F.continuous_value.mul G.continuous_dxx).sub (F.continuous_dxx.mul G.continuous_value)
  have hY : ContinuousOn (Function.uncurry Y) (Icc a b ×ˢ Icc 0 width) :=
    (F.continuous_value.mul G.continuous_dyy).sub (F.continuous_dyy.mul G.continuous_value)
  have hB : ContinuousOn (Function.uncurry B) (Icc a b ×ˢ Icc 0 width) :=
    (F.continuous_value.mul G.continuous_dy).sub (F.continuous_dy.mul G.continuous_value)
  have hpoint (y : ℝ) (hy : y ∈ Icc a b) (x : ℝ) (hx : x ∈ Icc 0 width) :
      (ell - κ) * (F.value y x * G.value y x / (y : ℂ) ^ 2) = X y x + Y y x := by
    have hy₀ : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha.trans_le hy.1).ne'
    dsimp only [X, Y]
    field_simp [hy₀]
    linear_combination -(G.value y x) * hF y hy x hx + (F.value y x) * hG y hy x hx
  have hhorizontal (y : ℝ) (hy : y ∈ Icc a b) : (∫ x in (0 : ℝ)..width, X y x) = 0 := by
    let A (x : ℝ) := F.value y x * G.dx y x - F.dx y x * G.value y x
    have hA (x : ℝ) (hx : x ∈ uIcc (0 : ℝ) width) : HasDerivAt A (X y x) x := by
      rw [uIcc_of_le hw] at hx
      convert (((F.hasDerivAt_dx y hy x hx).mul (G.hasDerivAt_dxx y hy x hx)).sub
        ((F.hasDerivAt_dxx y hy x hx).mul (G.hasDerivAt_dx y hy x hx))) using 1
      dsimp only [X]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hA (cuspGreen_interval_x hw hX hy)]
    simp only [A, F.periodic_value y hy, G.periodic_value y hy,
      F.periodic_dx y hy, G.periodic_dx y hy, sub_self]
  have hvertical (x : ℝ) (hx : x ∈ Icc 0 width) :
      (∫ y in a..b, Y y x) = B b x - B a x := by
    have hD (y : ℝ) (hy : y ∈ uIcc a b) : HasDerivAt (fun t => B t x) (Y y x) y := by
      rw [uIcc_of_le hab] at hy
      convert (((F.hasDerivAt_dy y hy x hx).mul (G.hasDerivAt_dyy y hy x hx)).sub
        ((F.hasDerivAt_dyy y hy x hx).mul (G.hasDerivAt_dy y hy x hx))) using 1
      dsimp only [Y]
      ring
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hD (cuspGreen_interval_y hab hY hx)
  calc
    _ = ∫ y in a..b, ∫ x in (0 : ℝ)..width,
        (ell - κ) * (F.value y x * G.value y x / (y : ℂ) ^ 2) := by
      simp_rw [intervalIntegral.integral_const_mul]
    _ = ∫ y in a..b, ∫ x in (0 : ℝ)..width, Y y x := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le hab] at hy
      have hEq : (∫ x in (0 : ℝ)..width, (ell - κ) *
          (F.value y x * G.value y x / (y : ℂ) ^ 2)) =
          ∫ x in (0 : ℝ)..width, X y x + Y y x :=
        intervalIntegral.integral_congr (fun x hx => hpoint y hy x (by rwa [uIcc_of_le hw] at hx))
      rw [hEq, intervalIntegral.integral_add (cuspGreen_interval_x hw hX hy)
        (cuspGreen_interval_x hw hY hy), hhorizontal y hy, zero_add]
    _ = ∫ x in (0 : ℝ)..width, ∫ y in a..b, Y y x := cuspGreen_integral_swap hab hw hY
    _ = ∫ x in (0 : ℝ)..width, B b x - B a x :=
      intervalIntegral.integral_congr (fun x hx => hvertical x (by rwa [uIcc_of_le hw] at hx))
    _ = _ := intervalIntegral.integral_sub
      (cuspGreen_interval_x hw hB (right_mem_Icc.mpr hab))
      (cuspGreen_interval_x hw hB (left_mem_Icc.mpr hab))

private theorem cuspGreen_hasDerivAt_conj {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) : HasDerivAt (fun t => conj (f t)) (conj f') x := by
  exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hf

  
def CuspGreenData.conjugate {a b width : ℝ} (F : CuspGreenData a b width) :
    CuspGreenData a b width where
  value y x := conj (F.value y x)
  dx y x := conj (F.dx y x)
  dy y x := conj (F.dy y x)
  dxx y x := conj (F.dxx y x)
  dyy y x := conj (F.dyy y x)
  continuous_value := Complex.continuous_conj.comp_continuousOn F.continuous_value
  continuous_dx := Complex.continuous_conj.comp_continuousOn F.continuous_dx
  continuous_dy := Complex.continuous_conj.comp_continuousOn F.continuous_dy
  continuous_dxx := Complex.continuous_conj.comp_continuousOn F.continuous_dxx
  continuous_dyy := Complex.continuous_conj.comp_continuousOn F.continuous_dyy
  hasDerivAt_dx y hy x hx := cuspGreen_hasDerivAt_conj (F.hasDerivAt_dx y hy x hx)
  hasDerivAt_dxx y hy x hx := cuspGreen_hasDerivAt_conj (F.hasDerivAt_dxx y hy x hx)
  hasDerivAt_dy y hy x hx := cuspGreen_hasDerivAt_conj (F.hasDerivAt_dy y hy x hx)
  hasDerivAt_dyy y hy x hx := cuspGreen_hasDerivAt_conj (F.hasDerivAt_dyy y hy x hx)
  periodic_value y hy := congrArg conj (F.periodic_value y hy)
  periodic_dx y hy := congrArg conj (F.periodic_dx y hy)

 
 
theorem cuspGreen_strip_sesquilinear {a b width : ℝ} (ha : 0 < a) (hab : a ≤ b) (hw : 0 ≤ width)
    (F G : CuspGreenData a b width) {ell κ : ℂ}
    (hF : ∀ y ∈ Icc a b, ∀ x ∈ Icc 0 width,
      -(y : ℂ) ^ 2 * (F.dxx y x + F.dyy y x) = ell * F.value y x)
    (hG : ∀ y ∈ Icc a b, ∀ x ∈ Icc 0 width,
      -(y : ℂ) ^ 2 * (G.dxx y x + G.dyy y x) = κ * G.value y x) :
    (ell - conj κ) * (∫ y in a..b, ∫ x in (0 : ℝ)..width,
      F.value y x * conj (G.value y x) / (y : ℂ) ^ 2) =
      cuspGreenFlux F G.conjugate b - cuspGreenFlux F G.conjugate a := by
  refine cuspGreen_strip ha hab hw F G.conjugate hF fun y hy x hx => ?_
  have h := congrArg (starRingEnd ℂ) (hG y hy x hx)
  simpa only [map_mul, map_neg, map_pow, map_add, Complex.conj_ofReal, CuspGreenData.conjugate] using h

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R9SpecDecay

-/
section
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus.R9MS
noncomputable section
variable {x y : ℝ} (F : Tail x) (G : Tail y)

theorem linePair_bound {Y : ℝ} (hY : 1 ≤ Y) :
    ‖linePair F G Y‖ ≤ G.cap * F.cap * Y ^ (-2:ℝ) := by
  have h₀ : 0 < Y := zero_lt_one.trans_le hY
  rw [Real.rpow_neg h₀.le,Real.rpow_two,← div_eq_mul_inv]
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := G.cap*F.cap/Y^2) ?_)
    (by norm_num)
  intro X hX
  rw [Set.uIoc_of_le zero_le_one] at hX
  have hX := Ioc_subset_Icc_self hX
  rw [norm_div,norm_mul,Complex.norm_conj,norm_pow,Complex.norm_real,Real.norm_of_nonneg h₀.le]
  exact div_le_div_of_nonneg_right (mul_le_mul (G.bounded Y hY X hX) (F.bounded Y hY X hX)
    (norm_nonneg _) G.nonneg) (sq_nonneg _)

theorem linePair_int {a : ℝ} (ha : 1 ≤ a) : IntegrableOn (linePair F G) (Ioi a) := by
  let H := fun p : ℝ × ℝ => G.value p.1 p.2 * conj (F.value p.1 p.2) / (p.1:ℂ)^2
  have he : linePair F G = fun Y => ∫ X in Ioc (0:ℝ) 1, H (Y,X) :=
    funext (fun _ => intervalIntegral.integral_of_le zero_le_one)
  have hc : ContinuousOn H (Ioi a ×ˢ Ioc (0:ℝ) 1) := by
    have hsub : Ioi a ×ˢ Ioc (0:ℝ) 1 ⊆ Ici 1 ×ˢ Icc 0 1 :=
      fun _ hp => ⟨ha.trans hp.1.le,Ioc_subset_Icc_self hp.2⟩
    exact ((G.continuous_value.mono hsub).mul
      (Complex.continuous_conj.comp_continuousOn (F.continuous_value.mono hsub))).div
      ((Complex.continuous_ofReal.comp continuous_fst).pow 2).continuousOn
      (fun p hp => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
        ((zero_lt_one.trans_le ha).trans hp.1).ne'))
  have hm : AEStronglyMeasurable H ((volume.restrict (Ioi a)).prod
      (volume.restrict (Ioc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact hc.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioc)
  have h := integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) (zero_lt_one.trans_le ha)
  refine (h.const_mul (G.cap*F.cap)).mono' ?_ ?_
  · rw [he]; exact hm.integral_prod_right'
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with Y hY
  exact linePair_bound F G (ha.trans (le_of_lt hY))

theorem tailPair_bound (n : ℕ) :
    ‖tailPair F G n‖ ≤ G.cap*F.cap/Real.exp (2*Real.pi*n) := by
  let A := topY n
  have ha : 1 ≤ A := topY_ge n
  have h₀ := zero_lt_one.trans_le ha
  have h := integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) h₀
  have he : (∫ Y in Ioi A, G.cap * F.cap * Y ^ (-2:ℝ)) = G.cap * F.cap / A := by
    rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) h₀]
    norm_num [Real.rpow_neg h₀.le,div_eq_mul_inv]
  refine le_trans (norm_integral_le_of_norm_le (h.const_mul (G.cap*F.cap)) ?_) he.le
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with Y hY
  exact linePair_bound F G (ha.trans (le_of_lt hY))

theorem tailFlux_bound {Y : ℝ} (hY : 1 ≤ Y) :
    ‖tailFlux F G Y‖ ≤ (2*G.cap*F.cap)/Y := by
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := (2*G.cap*F.cap)/Y) ?_) (by norm_num)
  intro X hX
  rw [Set.uIoc_of_le zero_le_one] at hX
  have hX := Ioc_subset_Icc_self hX
  refine le_trans (norm_sub_le _ _) ?_
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj]
  refine le_trans (add_le_add
    (mul_le_mul (G.bounded Y hY X hX) (F.decays Y hY X hX) (norm_nonneg _) G.nonneg)
    (mul_le_mul (G.decays Y hY X hX) (F.bounded Y hY X hX) (norm_nonneg _)
      (div_nonneg G.nonneg (zero_le_one.trans hY)))) ?_
  apply le_of_eq
  ring

theorem tailFlux_limit : Tendsto (tailFlux F G) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h : Tendsto (fun Y : ℝ => (2*G.cap*F.cap)/Y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  exact (eventually_ge_atTop (1:ℝ)).mono fun _ hY => tailFlux_bound F G hY

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R9SpecAnnulus

-/
section
open MeasureTheory Set Filter
open scoped ComplexConjugate Topology
namespace Goldbach.Dyadic2k.HighModulus.R9MS
noncomputable section
variable {x y : ℝ} (F : Tail x) (G : Tail y)

def Tail.restrict {a : ℝ} (ha : 1 ≤ a) (b : ℝ) : CuspGreenData a b 1 := by
  have sub : Icc a b ×ˢ Icc (0:ℝ) 1 ⊆ Ici (1:ℝ) ×ˢ Icc (0:ℝ) 1 :=
    fun _ hp => ⟨ha.trans hp.1.1,hp.2⟩
  exact {
    value := F.value
    dx := F.dx
    dy := F.dy
    dxx := F.dxx
    dyy := F.dyy
    continuous_value := F.continuous_value.mono sub
    continuous_dx := F.continuous_dx.mono sub
    continuous_dy := F.continuous_dy.mono sub
    continuous_dxx := F.continuous_dxx.mono sub
    continuous_dyy := F.continuous_dyy.mono sub
    hasDerivAt_dx := fun Y hY => F.hasDerivAt_dx Y (ha.trans hY.1)
    hasDerivAt_dy := fun Y hY => F.hasDerivAt_dy Y (ha.trans hY.1)
    hasDerivAt_dxx := fun Y hY => F.hasDerivAt_dxx Y (ha.trans hY.1)
    hasDerivAt_dyy := fun Y hY => F.hasDerivAt_dyy Y (ha.trans hY.1)
    periodic_value := fun Y hY => F.periodic_value Y (ha.trans hY.1)
    periodic_dx := fun Y hY => F.periodic_dx Y (ha.trans hY.1) }

theorem finite_annulus {a b : ℝ} (ha : 1 ≤ a) (hb : a ≤ b) :
    ((y:ℂ)^2-(x:ℂ)^2)*(∫ Y in a..b, linePair F G Y) =
      tailFlux F G b - tailFlux F G a := by
  have h := cuspGreen_strip_sesquilinear (zero_lt_one.trans_le ha) hb zero_le_one
    (G.restrict ha b) (F.restrict ha b) (ell := 1/4+(y:ℂ)^2) (κ := 1/4+(x:ℂ)^2)
    (fun Y hY => G.eigen Y (ha.trans hY.1)) (fun Y hY => F.eigen Y (ha.trans hY.1))
  rw [map_add,map_div₀,map_one,map_ofNat,map_pow,Complex.conj_ofReal,add_sub_add_left_eq_sub] at h
  exact h

theorem tail_green (n : ℕ) :
    ((y:ℂ)^2-(x:ℂ)^2)*tailPair F G n = -tailFlux F G (topY n) := by
  have h := (intervalIntegral_tendsto_integral_Ioi (topY n)
    (linePair_int F G (topY_ge n)) tendsto_id).const_mul ((y:ℂ)^2-(x:ℂ)^2)
  have h' := (tailFlux_limit F G).sub_const (tailFlux F G (topY n))
  rw [zero_sub] at h'
  apply tendsto_nhds_unique h
  apply h'.congr'
  filter_upwards [eventually_ge_atTop (topY n)] with b hb
  exact (finite_annulus F G (topY_ge n) hb).symm

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R9SpecEdge

-/
section
open MeasureTheory Set Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus.R9MS
noncomputable section

variable {x y : ℝ} (F : Tail x) (G : Tail y)

private theorem plain_pair {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (h₁ : (∫ X in (0:ℝ)..1, f X) = 0)
    (h₂ : (∫ X in (0:ℝ)..1, g X) = 0) (A B : ℂ) :
    (∫ X in (0:ℝ)..1, (f X + A)*(g X + B)) =
      (∫ X in (0:ℝ)..1, f X * g X) + A*B := by
  have hi : IntervalIntegrable (fun X => f X * g X) volume 0 1 :=
    (hf.mul hg).intervalIntegrable_of_Icc zero_le_one
  have hj := (hf.intervalIntegrable_of_Icc zero_le_one (μ := volume)).mul_const B
  have hk := (hg.intervalIntegrable_of_Icc zero_le_one (μ := volume)).const_mul A
  simp_rw [show ∀ X, (f X + A)*(g X+B) =
    f X * g X + f X * B + A * g X + A * B by intro X;ring]
  rw [intervalIntegral.integral_add ((hi.add hj).add hk) intervalIntegrable_const,
    intervalIntegral.integral_add (hi.add hj) hk,intervalIntegral.integral_add hi hj,
    intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,h₁,h₂,
    intervalIntegral.integral_const]
  simp

private theorem mean_pair {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (h₁ : (∫ X in (0:ℝ)..1, f X) = 0)
    (h₂ : (∫ X in (0:ℝ)..1, g X) = 0) (A B : ℂ) :
    (∫ X in (0:ℝ)..1, (f X + A)*conj (g X + B)) =
      (∫ X in (0:ℝ)..1, f X * conj (g X)) + A*conj B := by
  have hp : (∫ X in (0:ℝ)..1, conj (g X)) = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one,integral_conj,
      ← intervalIntegral.integral_of_le zero_le_one,h₂,map_zero]
  simp_rw [map_add]
  exact plain_pair hf (Complex.continuous_conj.comp_continuousOn hg) h₁ hp _ _

theorem Tail.cont {Y : ℝ} (hY : 1 ≤ Y) : ContinuousOn (F.value Y) (Icc 0 1) :=
  F.continuous_value.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ h => ⟨hY,h⟩)

theorem Tail.contDy {Y : ℝ} (hY : 1 ≤ Y) : ContinuousOn (F.dy Y) (Icc 0 1) :=
  F.continuous_dy.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ h => ⟨hY,h⟩)

private theorem mult_int {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) :
    IntervalIntegrable (fun X => f X * conj (g X)) volume 0 1 :=
  (hf.mul (Complex.continuous_conj.comp_continuousOn hg)).intervalIntegrable_of_Icc zero_le_one

theorem fullFlux_split (a b c d : ℂ) (n : ℕ) :
    fullFlux F G a b c d n = flux x y a b c d n + tailFlux F G (topY n) := by
  have hY := topY_ge n
  have h₁ := G.cont hY
  have h₂ := G.contDy hY
  have h₃ := F.cont hY
  have h₄ := F.contDy hY
  have h₅ : ContinuousOn (whole G c d n) (Icc 0 1) := h₁.add continuousOn_const
  have h₆ : ContinuousOn (wholeDy G c d n) (Icc 0 1) := h₂.add continuousOn_const
  have h₇ : ContinuousOn (whole F a b n) (Icc 0 1) := h₃.add continuousOn_const
  have h₈ : ContinuousOn (wholeDy F a b n) (Icc 0 1) := h₄.add continuousOn_const
  rw [fullFlux,tailFlux,intervalIntegral.integral_sub (mult_int h₅ h₈) (mult_int h₆ h₇),
    intervalIntegral.integral_sub (mult_int h₁ h₄) (mult_int h₂ h₃)]
  unfold whole wholeDy
  rw [mean_pair h₁ h₄ (G.mean _ hY) (F.meanDy _ hY),
    mean_pair h₂ h₃ (G.meanDy _ hY) (F.mean _ hY),map_div₀,map_mul,Complex.conj_ofReal]
  have hp : (Real.sqrt (topY n):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans_le hY)).ne'
  unfold flux
  field_simp
  ring

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R9SpecGreen

-/
section
open MeasureTheory Set Filter Finset
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus.R9MS
noncomputable section

theorem complete_green {ι : Type*} [Fintype ι] {x y : ℝ}
    (F : ι → Tail x) (G : ι → Tail y) (a b c d : ι → ℂ) (n : ℕ) (M : ℂ)
    (h : ((y:ℂ)^2-(x:ℂ)^2)*M = ∑ j, fullFlux (F j) (G j) (a j) (b j) (c j) (d j) n) :
    ((y:ℂ)^2-(x:ℂ)^2)*(M + ∑ j, tailPair (F j) (G j) n) =
    ∑ j, flux x y (a j) (b j) (c j) (d j) n := by
  rw [mul_add,h,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by rw [fullFlux_split,tail_green,add_neg_cancel_right]

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R9SpecAtHeight

-/
section
open Matrix MeasureTheory Set Filter
open scoped UpperHalfPlane ComplexConjugate Topology MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R9MS
open BilateralLocal.Petersson
noncomputable section

def powerEdge (x : ℝ) (a : ℂ) (Y : ℝ) :=
  a * (Y:ℂ)^((2:ℂ)⁻¹+(x:ℂ)*Complex.I)

theorem powerEdge_at (x : ℝ) (a : ℂ) (n : ℕ) :
    powerEdge x a (topY n) = (Real.sqrt (topY n):ℂ) * edge x a n := by
  have hp : 0 < topY n := zero_lt_one.trans_le (topY_ge n)
  have h₁ : ((topY n):ℂ)^(2:ℂ)⁻¹ = (Real.sqrt (topY n):ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow hp.le,Complex.ofReal_div,
      Complex.ofReal_one,Complex.ofReal_ofNat,one_div]
  have h₂ : ((topY n):ℂ)^((x:ℂ)*Complex.I) = osc n x := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
      ← Complex.ofReal_log hp.le,topY,Real.log_exp,osc]
    congr 1
    push_cast
    ring
  rw [powerEdge,Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hp.ne'),h₁,h₂,edge]
  ring

theorem powerEdge_deriv (x : ℝ) (a : ℂ) (n : ℕ) :
    HasDerivAt (powerEdge x a) (edgeD x a n / (Real.sqrt (topY n):ℂ)) (topY n) := by
  have hp : 0 < topY n := zero_lt_one.trans_le (topY_ge n)
  have ht : (2:ℂ)⁻¹+(x:ℂ)*Complex.I ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    norm_num [Complex.inv_re] at hh
  have hs : (Real.sqrt (topY n):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  have hy : (topY n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hs' : (Real.sqrt (topY n):ℂ)^2 = (topY n:ℂ) := by
    exact_mod_cast Real.sq_sqrt hp.le
  have hc := powerEdge_at x a n
  unfold powerEdge at hc
  unfold powerEdge
  convert (hasDerivAt_ofReal_cpow_const hp.ne' ht).const_mul a using 1
  rw [Complex.cpow_sub _ _ hy,Complex.cpow_one,edgeD]
  rw [show ∀ (r u v : ℂ), a * (r * (u / v)) = r*(a*u)/v by intros;ring,hc]
  conv_rhs => arg 2;rw [← hs']
  field_simp

def cuspPull (W : GL (Fin 2) ℝ) (f : ℍ → ℂ) (Y X : ℝ) :=
  f (W • upperFromCoordinates (X,Y))

def cuspSlope (W : GL (Fin 2) ℝ) (f : ℍ → ℂ) (Y X : ℝ) :=
  deriv (fun t => cuspPull W f t X) Y

def actualFlux (W : GL (Fin 2) ℝ) (f g : ℍ → ℂ) (n : ℕ) :=
  ∫ X in (0:ℝ)..1, cuspPull W g (topY n) X * conj (cuspSlope W f (topY n) X) -
    cuspSlope W g (topY n) X * conj (cuspPull W f (topY n) X)

variable {x y : ℝ} {W : GL (Fin 2) ℝ} {f g : ℍ → ℂ} {F : Tail x} {G : Tail y}
    {a b c d : ℂ}

def Tail.chart (F : Tail x) (W : GL (Fin 2) ℝ) (f : ℍ → ℂ) (a b : ℂ) : Prop :=
  ∀ Y ≥ 1, ∀ X ∈ Icc (0:ℝ) 1,
    cuspPull W f Y X = F.value Y X + (powerEdge x a Y + powerEdge (-x) b Y)

theorem Tail.chart.atTopY (h : F.chart W f a b) (n : ℕ) {X : ℝ} (hx : X ∈ Icc 0 1) :
    cuspPull W f (topY n) X = whole F a b n X := by
  rw [h _ (topY_ge _) _ hx,powerEdge_at,powerEdge_at,whole,R9MS.value,mul_add]

theorem Tail.chart.slope (h : F.chart W f a b) {n : ℕ} (hn : 1 ≤ n)
    {X : ℝ} (hx : X ∈ Icc 0 1) :
    cuspSlope W f (topY n) X = wholeDy F a b n X := by
  have hn' : 0 < n := hn
  have hY : 1 < topY n := Real.one_lt_exp_iff.mpr (by positivity)
  have hd := (F.hasDerivAt_dy _ hY.le _ hx).add
    ((powerEdge_deriv x a n).add (powerEdge_deriv (-x) b n))
  rw [cuspSlope,wholeDy,derivEdge,add_div]
  apply HasDerivAt.deriv
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hY] with Y hY'
  exact h Y (le_of_lt hY') X hx

theorem actualFlux_eq_fullFlux (h : F.chart W f a b) (h' : G.chart W g c d)
    {n : ℕ} (hn : 1 ≤ n) :
    actualFlux W f g n = fullFlux F G a b c d n := by
  apply intervalIntegral.integral_congr
  intro X hX
  rw [uIcc_of_le zero_le_one] at hX
  dsimp only
  rw [h.atTopY _ hX,h.slope hn hX,h'.atTopY _ hX,h'.slope hn hX]

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R9SpecFull

-/
section
open MeasureTheory Set Filter Finset
open scoped Topology ComplexConjugate UpperHalfPlane MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R9MS
noncomputable section

structure Full (N : ℕ) (F G : ℝ → ℍ → ℂ) (k : ℂ) (l r : ℝ) where
  ι : Type
  fi : Fintype ι
  K : ℕ → Set ℍ
  compact : ∀ n, IsCompact (K n)
  mono : Monotone K
  cover : (⋃ n, K n) = Set.univ
  W : ι → GL (Fin 2) ℝ
  a : ι → ℝ → ℂ
  b : ι → ℝ → ℂ
  c : ι → ℝ → ℂ
  d : ι → ℝ → ℂ
  ha : ∀ i, ContDiff ℝ 1 (a i)
  hb : ∀ i, ContDiff ℝ 1 (b i)
  hc : ∀ i, ContDiff ℝ 1 (c i)
  hd : ∀ i, ContDiff ℝ 1 (d i)
  incoming : let _ := fi; ∀ x ∈ Icc l r, pair a c x x = k / (2*(Real.pi:ℂ))
  R : ι → (x : ℝ) → Tail x
  S : ι → (y : ℝ) → Tail y
  left : ∀ i, ∀ x ∈ Icc l r, (R i x).chart (W i) (F x) (a i x) (b i x)
  right : ∀ i, ∀ y ∈ Icc l r, (S i y).chart (W i) (G y) (c i y) (d i y)
  cap : ℝ
  bounded : ∀ i, ∀ t ∈ Icc l r, (R i t).cap ≤ cap ∧ (S i t).cap ≤ cap
  green : let _ := fi
    ∀ᶠ n in atTop, ∀ x ∈ Icc l r, ∀ y ∈ Icc l r,
      ((y:ℂ)^2-(x:ℂ)^2)*core N F G (K n) (x,y) =
        ∑ i, actualFlux (W i) (F x) (G y) n

local instance {N₀ : ℕ} {F₀ G₀ : ℝ → ℍ → ℂ} {k₀ : ℂ} {l₀ r₀ : ℝ} (p₀ : Full N₀ F₀ G₀ k₀ l₀ r₀) : Fintype p₀.ι := p₀.fi

variable {N : ℕ} {F G : ℝ → ℍ → ℂ} {k : ℂ} {l r : ℝ}

theorem topY_limit : Tendsto topY atTop atTop :=
  Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop
    (show 0 < 2*Real.pi by positivity))

def Full.greenData (p : Full N F G k l r) : Green N F G k l r where
  ι := p.ι
  fi := p.fi
  K := p.K
  compact := p.compact
  mono := p.mono
  cover := p.cover
  a := p.a
  b := p.b
  c := p.c
  d := p.d
  ha := p.ha
  hb := p.hb
  hc := p.hc
  hd := p.hd
  incoming := p.incoming
  tail := fun n x y => ∑ i, tailPair (p.R i x) (p.S i y) n
  err := fun n => ∑ _i : p.ι, p.cap * p.cap / topY n
  vanish := by
    have h : Tendsto (fun n => p.cap*p.cap/topY n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop topY_limit
    simpa using h.const_mul (Fintype.card p.ι : ℝ)
  small := by
    filter_upwards with n
    intro x hx y hy
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    refine (tailPair_bound _ _ _).trans (div_le_div_of_nonneg_right ?_ (Real.exp_pos _).le)
    exact mul_le_mul (p.bounded i y hy).2 (p.bounded i x hx).1 (p.R i x).nonneg
      ((p.R i x).nonneg.trans (p.bounded i x hx).1)
  green := by
    filter_upwards [p.green,eventually_ge_atTop (1:ℕ)] with n hn hn'
    intro x hx y hy
    apply complete_green (fun i => p.R i x) (fun i => p.S i y)
      (fun i => p.a i x) (fun i => p.b i x) (fun i => p.c i y) (fun i => p.d i y)
    rw [hn x hx y hy]
    exact sum_congr rfl fun i _ =>
      actualFlux_eq_fullFlux (p.left i x hx) (p.right i y hy) hn'

def FullPair (N : ℕ) (F G : ℝ → ℍ → ℂ) (k : ℂ) : Prop :=
  LocalFamily F ∧ LocalFamily G ∧ ∀ u v : ℝ, 0 < u → Nonempty (Full N F G k u v)

theorem FullPair.greenPair (h : FullPair N F G k) : GreenPair N F G k :=
  ⟨h.1,h.2.1,fun u v hu => (h.2.2 u v hu).map Full.greenData⟩

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R10SpecCurve

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R9MS
open Set MeasureTheory BilateralLocal.Petersson
open scoped UpperHalfPlane ComplexConjugate Pointwise MatrixGroups Function ENNReal
noncomputable section

private theorem core_integral_swap {a b : ℝ} (hab : a ≤ b) {F : ℝ × ℝ → ℂ}
    (hF : ContinuousOn F (Icc a b ×ˢ Icc (0 : ℝ) 1)) :
    (∫ x in a..b, ∫ t in (0 : ℝ)..1, F (x, t)) = ∫ t in (0 : ℝ)..1, ∫ x in a..b, F (x, t) := by
  have hi : Integrable F ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simpa only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le zero_le_one] using
    (integral_integral_swap (f := fun x t => F (x, t)) hi)

private theorem core_integral_affine (F : ℝ → ℂ) (a b : ℝ) :
    (∫ t in (0 : ℝ)..1, (b - a) • F ((1 - t) * a + t * b)) = ∫ y in a..b, F y := by
  rw [intervalIntegral.integral_smul]
  simp_rw [show ∀ t : ℝ, (1 - t) * a + t * b = (b - a) * t + a by intro t; ring]
  rw [intervalIntegral.smul_integral_comp_mul_add]
  simp

  
def regionBelowHeight (a b Y : ℝ) (h : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (h p.1) Y}

  
structure PlanarFlux (D : Set (ℝ × ℝ)) where
  horizontal : ℝ × ℝ → ℂ
  vertical : ℝ × ℝ → ℂ
  dHorizontal : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℂ
  dVertical : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℂ
  continuous_horizontal : ContinuousOn horizontal D
  continuous_vertical : ContinuousOn vertical D
  continuous_dHorizontal : ContinuousOn dHorizontal D
  continuous_dVertical : ContinuousOn dVertical D
  hasFDerivAt_horizontal : ∀ p ∈ D, HasFDerivAt horizontal (dHorizontal p) p
  hasFDerivAt_vertical : ∀ p ∈ D, HasFDerivAt vertical (dVertical p) p

def PlanarFlux.divergence {D : Set (ℝ × ℝ)} (F : PlanarFlux D) (p : ℝ × ℝ) : ℂ :=
  F.dHorizontal p (1, 0) + F.dVertical p (0, 1)

set_option maxHeartbeats 500000 in
 
 
theorem regionBelowHeight_divergence {a b Y : ℝ} (hab : a ≤ b) {h d : ℝ → ℝ}
    (hC : ContinuousOn h (Icc a b)) (hdC : ContinuousOn d (Icc a b))
    (hh : ∀ x ∈ Icc a b, h x ≤ Y) (hd : ∀ x ∈ Icc a b, HasDerivAt h (d x) x)
    (F : PlanarFlux (regionBelowHeight a b Y h)) :
    (∫ x in a..b, ∫ y in h x..Y, F.divergence (x, y)) =
      (∫ y in h b..Y, F.horizontal (b, y)) - (∫ y in h a..Y, F.horizontal (a, y)) +
      ∫ x in a..b, F.vertical (x, Y) - (F.vertical (x, h x) - d x • F.horizontal (x, h x)) := by
  let R := Icc a b ×ˢ Icc (0 : ℝ) 1
  let W (x : ℝ) := Y - h x
  let T (p : ℝ × ℝ) := (p.1, (1 - p.2) * h p.1 + p.2 * Y)
  let P := F.horizontal
  let Q := F.vertical
  let PX (p : ℝ × ℝ) := F.dHorizontal (T p) (1, 0)
  let PY (p : ℝ × ℝ) := F.dHorizontal (T p) (0, 1)
  let QY (p : ℝ × ℝ) := F.dVertical (T p) (0, 1)
  let A (p : ℝ × ℝ) := W p.1 • P (T p)
  let B (p : ℝ × ℝ) := Q (T p) - ((1 - p.2) * d p.1) • P (T p)
  let AX (p : ℝ × ℝ) := -(d p.1) • P (T p) + W p.1 • (PX p + ((1 - p.2) * d p.1) • PY p)
  let BT (p : ℝ × ℝ) := W p.1 • QY p + d p.1 • P (T p) - ((1 - p.2) * d p.1) • (W p.1 • PY p)
  have hT : MapsTo T R (regionBelowHeight a b Y h) := by
    intro p hp
    have hpy := hp.2
    have hw := hh p.1 hp.1
    exact ⟨hp.1, by
      constructor
      · dsimp only [T]
        nlinarith only [mul_nonneg hpy.1 (sub_nonneg.mpr hw)]
      · dsimp only [T]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hpy.2) (sub_nonneg.mpr hw)]⟩
  have hs : MapsTo Prod.fst R (Icc a b) := fun _ hp => hp.1
  have cH := hC.comp continuous_fst.continuousOn hs
  have cD := hdC.comp continuous_fst.continuousOn hs
  have cU : ContinuousOn (fun p : ℝ × ℝ => 1 - p.2) R := continuousOn_const.sub continuous_snd.continuousOn
  have cW : ContinuousOn (fun p : ℝ × ℝ => W p.1) R := continuousOn_const.sub cH
  have cT : ContinuousOn T R := continuous_fst.continuousOn.prodMk
    ((cU.mul cH).add (continuous_snd.continuousOn.mul continuousOn_const))
  have cP := F.continuous_horizontal.comp cT hT
  have cQ := F.continuous_vertical.comp cT hT
  have cPX : ContinuousOn PX R := (F.continuous_dHorizontal.comp cT hT).clm_apply continuousOn_const
  have cPY : ContinuousOn PY R := (F.continuous_dHorizontal.comp cT hT).clm_apply continuousOn_const
  have cQY : ContinuousOn QY R := (F.continuous_dVertical.comp cT hT).clm_apply continuousOn_const
  have cA : ContinuousOn A R := cW.smul cP
  have cB : ContinuousOn B R := cQ.sub ((cU.mul cD).smul cP)
  have cAX : ContinuousOn AX R := (cD.neg.smul cP).add (cW.smul (cPX.add ((cU.mul cD).smul cPY)))
  have cBT : ContinuousOn BT R := ((cW.smul cQY).add (cD.smul cP)).sub ((cU.mul cD).smul (cW.smul cPY))
  have dx (x t : ℝ) (hx : x ∈ Icc a b) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun u => A (u, t)) (AX (x, t)) x := by
    have dh := hd x hx
    have dTx : HasDerivAt (fun u => T (u, t)) (1, (1 - t) * d x) x :=
      (hasDerivAt_id x).prodMk (((dh.const_mul (1 - t)).add_const (t * Y)))
    have dP := (F.hasFDerivAt_horizontal _ (hT ⟨hx, ht⟩)).comp_hasDerivAt x dTx
    have dW : HasDerivAt W (-d x) x := dh.const_sub Y
    convert dW.smul dP using 1
    · rfl
    · dsimp only [AX, PX, PY]
      rw [show ((1 : ℝ), (1 - t) * d x) = (1, 0) + ((1 - t) * d x) • ((0, 1) : ℝ × ℝ) by
        ext <;> simp, map_add, map_smul]
      exact add_comm _ _
  have dt (x t : ℝ) (hx : x ∈ Icc a b) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun u => B (x, u)) (BT (x, t)) t := by
    have dTt : HasDerivAt (fun u => T (x, u)) (0, W x) t := by
      change HasDerivAt (fun u => (x, (1 - u) * h x + u * Y)) (0, W x) t
      convert (hasDerivAt_const (x := t) x).prodMk
        ((((hasDerivAt_id t).const_sub 1).mul_const (h x)).add ((hasDerivAt_id t).mul_const Y)) using 1 <;>
        simp [W, sub_eq_add_neg, add_comm]
    have dP := (F.hasFDerivAt_horizontal _ (hT ⟨hx, ht⟩)).comp_hasDerivAt t dTt
    have dQ := (F.hasFDerivAt_vertical _ (hT ⟨hx, ht⟩)).comp_hasDerivAt t dTt
    have dD := ((hasDerivAt_id t).const_sub 1).mul_const (d x)
    convert dQ.sub (dD.smul dP) using 1
    · rfl
    · dsimp only [BT, QY, PY]
      rw [show ((0 : ℝ), W x) = W x • ((0, 1) : ℝ × ℝ) by ext <;> simp, map_smul, map_smul]
      simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one,
        Function.comp_apply, id_eq, P]
      ring
  have hSum (p : ℝ × ℝ) : AX p + BT p = W p.1 • F.divergence (T p) := by
    dsimp only [AX, BT, PlanarFlux.divergence, PX, QY]
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  have hAxSlice (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (∫ x in a..b, AX (x, t)) = A (b, t) - A (a, t) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => A (x, t)) (f' := fun x => AX (x, t))
    · intro x hx
      exact dx x t (by rwa [uIcc_of_le hab] at hx) ht
    · exact (cAX.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hx => ⟨hx, ht⟩)).intervalIntegrable_of_Icc hab
  have hBtSlice (x : ℝ) (hx : x ∈ Icc a b) :
      (∫ t in (0 : ℝ)..1, BT (x, t)) = B (x, 1) - B (x, 0) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => B (x, t)) (f' := fun t => BT (x, t))
    · intro t ht
      exact dt x t hx (by rwa [uIcc_of_le zero_le_one] at ht)
    · exact (cBT.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ ht => ⟨hx, ht⟩)).intervalIntegrable_of_Icc zero_le_one
  have hOuter (C : ℝ × ℝ → ℂ) (hc : ContinuousOn C R) :
      IntervalIntegrable (fun x => ∫ t in (0 : ℝ)..1, C (x, t)) volume a b := by
    have hi : Integrable C ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
      rw [Measure.prod_restrict]
      exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    simp only [intervalIntegral.integral_of_le zero_le_one]
    exact hi.integral_prod_left
  calc
    _ = ∫ x in a..b, ∫ t in (0 : ℝ)..1, W x • F.divergence (T (x, t)) := by
      exact intervalIntegral.integral_congr (fun x _ => (core_integral_affine
        (fun y => F.divergence (x, y)) (h x) Y).symm)
    _ = (∫ x in a..b, ∫ t in (0 : ℝ)..1, AX (x, t)) + (∫ x in a..b, ∫ t in (0 : ℝ)..1, BT (x, t)) := by
      rw [← intervalIntegral.integral_add (hOuter AX cAX) (hOuter BT cBT)]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hab] at hx
      have hi (C : ℝ × ℝ → ℂ) (hc : ContinuousOn C R) :
          IntervalIntegrable (fun t => C (x, t)) volume 0 1 :=
        (hc.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun _ ht => ⟨hx, ht⟩)).intervalIntegrable_of_Icc zero_le_one
      change (∫ t in (0 : ℝ)..1, W x • F.divergence (T (x, t))) =
        (∫ t in (0 : ℝ)..1, AX (x, t)) + ∫ t in (0 : ℝ)..1, BT (x, t)
      rw [← intervalIntegral.integral_add (hi AX cAX) (hi BT cBT)]
      exact intervalIntegral.integral_congr (fun t _ => (hSum (x, t)).symm)
    _ = (∫ t in (0 : ℝ)..1, A (b, t) - A (a, t)) + ∫ x in a..b, B (x, 1) - B (x, 0) := by
      rw [core_integral_swap hab cAX]
      congr 1
      · exact intervalIntegral.integral_congr (fun t ht => hAxSlice t (by rwa [uIcc_of_le zero_le_one] at ht))
      · exact intervalIntegral.integral_congr (fun x hx => hBtSlice x (by rwa [uIcc_of_le hab] at hx))
    _ = _ := by
      have hA (x : ℝ) (hx : x ∈ Icc a b) : IntervalIntegrable (fun t => A (x, t)) volume 0 1 :=
        (cA.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun _ ht => ⟨hx, ht⟩)).intervalIntegrable_of_Icc zero_le_one
      rw [intervalIntegral.integral_sub (hA b (right_mem_Icc.mpr hab)) (hA a (left_mem_Icc.mpr hab))]
      rw [show (∫ t in (0 : ℝ)..1, A (b, t)) = ∫ y in h b..Y, F.horizontal (b, y) from
        core_integral_affine (fun y => F.horizontal (b, y)) (h b) Y]
      rw [show (∫ t in (0 : ℝ)..1, A (a, t)) = ∫ y in h a..Y, F.horizontal (a, y) from
        core_integral_affine (fun y => F.horizontal (a, y)) (h a) Y]
      congr 1
      apply intervalIntegral.integral_congr
      intro x hx
      simp [B, T, P, Q]

def standardCoreHeight (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2)

abbrev standardCoreRegion (Y : ℝ) : Set (ℝ × ℝ) :=
  regionBelowHeight (-(1 / 2)) (1 / 2) Y standardCoreHeight

private theorem standardCore_sq_le {x : ℝ} (hx : x ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) : x ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) 2

theorem standardCoreHeight_pos {x : ℝ} (hx : x ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    0 < standardCoreHeight x := by
  exact Real.sqrt_pos.mpr (by nlinarith only [standardCore_sq_le hx])

theorem standardCoreHeight_le_one (x : ℝ) : standardCoreHeight x ≤ 1 := by
  calc
    standardCoreHeight x ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg x))
    _ = 1 := Real.sqrt_one

theorem standardCoreHeight_hasDerivAt {x : ℝ} (hx : x ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    HasDerivAt standardCoreHeight (-x / standardCoreHeight x) x := by
  have hR : 0 < 1 - x ^ 2 := by nlinarith only [standardCore_sq_le hx]
  have hBase : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-2 * x) x := by
    convert (((hasDerivAt_id x).pow 2).const_sub 1) using 1 <;> simp [id]
  have hs := hBase.sqrt hR.ne'
  change HasDerivAt (fun u => Real.sqrt (1 - u ^ 2)) (-x / Real.sqrt (1 - x ^ 2)) x
  convert hs using 1
  field_simp [Real.sqrt_ne_zero'.mpr hR]

 

 
theorem standardCoreRegion_divergence {Y : ℝ} (hY : 1 ≤ Y) (F : PlanarFlux (standardCoreRegion Y)) :
    (∫ x in (-(1 / 2) : ℝ)..(1 / 2), ∫ y in standardCoreHeight x..Y, F.divergence (x, y)) =
      (∫ y in standardCoreHeight (1 / 2)..Y, F.horizontal (1 / 2, y)) -
      (∫ y in standardCoreHeight (1 / 2)..Y, F.horizontal (-(1 / 2), y)) +
      ∫ x in (-(1 / 2) : ℝ)..(1 / 2), F.vertical (x, Y) -
        (standardCoreHeight x)⁻¹ •
          (x • F.horizontal (x, standardCoreHeight x) +
            standardCoreHeight x • F.vertical (x, standardCoreHeight x)) := by
  have hab : (-(1 / 2) : ℝ) ≤ 1 / 2 := by norm_num
  have ch : Continuous standardCoreHeight := by unfold standardCoreHeight; fun_prop
  have cd : ContinuousOn (fun x => -x / standardCoreHeight x) (Icc (-(1 / 2) : ℝ) (1 / 2)) :=
    continuous_id.neg.continuousOn.div ch.continuousOn fun _ hx => (standardCoreHeight_pos hx).ne'
  have he := regionBelowHeight_divergence (h := standardCoreHeight)
    (d := fun x => -x / standardCoreHeight x) hab ch.continuousOn cd
    (fun x _ => (standardCoreHeight_le_one x).trans hY) (fun _ hx => standardCoreHeight_hasDerivAt hx) F
  refine he.trans ?_
  have hEven : standardCoreHeight (-(1 / 2)) = standardCoreHeight (1 / 2) := by
    simp only [standardCoreHeight, neg_sq]
  rw [hEven]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hab] at hx
  have hne := (standardCoreHeight_pos hx).ne'
  dsimp only
  congr 1
  rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hne, one_smul]
  rw [show (standardCoreHeight x)⁻¹ * x = x / standardCoreHeight x by ring,
    neg_div, neg_smul, sub_neg_eq_add, add_comm]

  
def standardTruncatedCore (Y : ℝ) : Set ℍ := ModularGroup.fd ∩ UpperHalfPlane.im ⁻¹' Iic Y

theorem standardTruncatedCore_measurableSet (Y : ℝ) : MeasurableSet (standardTruncatedCore Y) :=
  ModularGroup.isClosed_fd.measurableSet.inter (UpperHalfPlane.continuous_im.measurable measurableSet_Iic)

theorem standardCoreRegion_isCompact (Y : ℝ) : IsCompact (standardCoreRegion Y) := by
  have hc : Continuous standardCoreHeight := by unfold standardCoreHeight; fun_prop
  have hClosed : IsClosed (standardCoreRegion Y) := by
    change IsClosed (Prod.fst ⁻¹' Icc (-(1 / 2) : ℝ) (1 / 2) ∩
      ({p : ℝ × ℝ | standardCoreHeight p.1 ≤ p.2} ∩ Prod.snd ⁻¹' Iic Y))
    exact (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le (hc.comp continuous_fst) continuous_snd).inter (isClosed_Iic.preimage continuous_snd))
  refine (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) Y))
    |>.of_isClosed_subset hClosed ?_
  intro p hp
  exact ⟨hp.1, (standardCoreHeight_pos hp.1).le.trans hp.2.1, hp.2.2⟩

theorem upperCoordinates_standardTruncatedCore (Y : ℝ) :
    upperCoordinates '' standardTruncatedCore Y = standardCoreRegion Y := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hRe : z.re ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := abs_le.mp hz.1.2
    refine ⟨hRe, ?_, hz.2⟩
    change standardCoreHeight z.re ≤ z.im
    rw [standardCoreHeight, Real.sqrt_le_left z.im_pos.le]
    have hzN : 1 ≤ z.re * z.re + z.im * z.im := hz.1.1
    nlinarith only [hzN]
  · intro hp
    have hs : 0 < p.2 := (standardCoreHeight_pos hp.1).trans_le hp.2.1
    let z : ℍ := ⟨⟨p.1, p.2⟩, hs⟩
    refine ⟨z, ⟨⟨?_, abs_le.mpr hp.1⟩, hp.2.2⟩, rfl⟩
    have hs := (Real.sqrt_le_left hs.le).mp hp.2.1
    change (1 : ℝ) ≤ p.1 * p.1 + p.2 * p.2
    nlinarith only [hs]

 
 
theorem standardCoreRegion_setIntegral_slices {Y : ℝ} (hY : 1 ≤ Y) (G : ℝ × ℝ → ℂ)
    (hG : IntegrableOn G (standardCoreRegion Y) volume) :
    (∫ p in standardCoreRegion Y, G p) =
      ∫ x in (-(1 / 2) : ℝ)..(1 / 2), ∫ y in standardCoreHeight x..Y, G (x, y) := by
  let D := standardCoreRegion Y
  let I : Set ℝ := Icc (-(1 / 2)) (1 / 2)
  let H := D.indicator G
  have hDm : MeasurableSet D := (standardCoreRegion_isCompact Y).measurableSet
  have hHI : Integrable H (volume : Measure (ℝ × ℝ)) := (integrable_indicator_iff hDm).2 hG
  rw [Measure.volume_eq_prod] at hHI
  have hSlice (x : ℝ) : (∫ y : ℝ, H (x, y)) =
      I.indicator (fun u => ∫ y in Icc (standardCoreHeight u) Y, G (u, y)) x := by
    classical
    by_cases hx : x ∈ I
    · rw [indicator_of_mem hx, ← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        have he : (x, y) ∈ D ↔ y ∈ Icc (standardCoreHeight x) Y := and_iff_right hx
        change H (x, y) = (Icc (standardCoreHeight x) Y).indicator (fun y => G (x, y)) y
        by_cases hy : y ∈ Icc (standardCoreHeight x) Y
        · rw [indicator_of_mem hy, show H (x, y) = G (x, y) from indicator_of_mem (he.mpr hy) _]
        · rw [indicator_of_notMem hy, show H (x, y) = 0 from indicator_of_notMem (he.not.mpr hy) _]
    · rw [indicator_of_notMem hx]
      have he (y : ℝ) : H (x, y) = 0 := indicator_of_notMem (show (x, y) ∉ D from fun hp => hx hp.1) _
      simp only [he, integral_zero]
  rw [← integral_indicator hDm, Measure.volume_eq_prod, integral_prod _ hHI]
  simp_rw [hSlice]
  rw [integral_indicator measurableSet_Icc,
    intervalIntegral.integral_of_le (by norm_num : (-(1 / 2) : ℝ) ≤ 1 / 2), integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change (∫ y in Icc (standardCoreHeight x) Y, G (x, y)) = ∫ y in standardCoreHeight x..Y, G (x, y)
    rw [intervalIntegral.integral_of_le ((standardCoreHeight_le_one x).trans hY), integral_Icc_eq_integral_Ioc]

 
 
theorem standardTruncatedCore_setIntegral_divergence {Y : ℝ} (hY : 1 ≤ Y)
    (F : PlanarFlux (standardCoreRegion Y)) :
    (∫ z in standardTruncatedCore Y, z.im ^ 2 • F.divergence (upperCoordinates z)) =
      ∫ x in (-(1 / 2) : ℝ)..(1 / 2), ∫ y in standardCoreHeight x..Y, F.divergence (x, y) := by
  have hF : ContinuousOn F.divergence (standardCoreRegion Y) :=
    (F.continuous_dHorizontal.clm_apply continuousOn_const).add
      (F.continuous_dVertical.clm_apply continuousOn_const)
  rw [hyperbolic_setIntegral_coordinates (standardTruncatedCore_measurableSet Y),
    upperCoordinates_standardTruncatedCore, ← standardCoreRegion_setIntegral_slices hY _
      (hF.integrableOn_compact (standardCoreRegion_isCompact Y))]
  apply setIntegral_congr_fun (standardCoreRegion_isCompact Y).measurableSet
  intro p hp
  have hpos : 0 < p.2 := (standardCoreHeight_pos hp.1).trans_le hp.2.1
  rw [coordinateIntegrand, upperFromCoordinates, UpperHalfPlane.ofComplex_apply_of_im_pos hpos]
  change (p.2 ^ 2)⁻¹ • (p.2 ^ 2 • F.divergence (p.1, p.2)) = F.divergence p
  rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hpos.ne'), one_smul]

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

