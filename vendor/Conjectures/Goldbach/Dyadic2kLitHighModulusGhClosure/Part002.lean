import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part001


/- Source module R5SpecGamma

-/
section
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

theorem integrableOn_peterssonMoment (j : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t ^ j * Real.exp (-(a * t))) (Ioi 0) := by
  simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (j : ℝ)) (p := 1) (b := a)
      (by have h : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith) (by norm_num) ha)

  
theorem integral_peterssonMoment (j : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi (0 : ℝ), t ^ j * Real.exp (-(a * t))) = (j.factorial : ℝ) / a ^ (j + 1) := by
  have hj : 0 < (j : ℝ) + 1 := by positivity
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hj ha
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, ← Nat.cast_succ, Real.rpow_natCast,
    div_pow, one_pow] at h
  simpa only [Real.rpow_natCast, div_eq_mul_inv, one_mul, mul_one, Nat.succ_eq_add_one,
    mul_comm] using h

set_option maxHeartbeats 1000000 in
 

 
theorem peterssonMoment_tail_half_mean (j : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi (0 : ℝ), t ^ j * Real.exp (-(a * t))) / 8 ≤
      ∫ t in Ioi (((j : ℝ) + 1) / (2 * a)), t ^ j * Real.exp (-(a * t)) := by
  let F (t : ℝ) := t ^ j * Real.exp (-(a * t))
  let μ := ((j : ℝ) + 1) / a
  let h := μ / 2
  let I₀ := Ioi (0 : ℝ)
  let I₁ := Ioi h
  let A₀ := ∫ t in I₀, F t
  let B₀ := ∫ t in I₁, F t
  let B₁ := ∫ t in I₁, t * F t
  let B₂ := ∫ t in I₁, t ^ 2 * F t
  have hμ : 0 < μ := by unfold μ; positivity
  have hh : 0 < h := half_pos hμ
  have hSub : I₁ ⊆ I₀ := fun _ ht => hh.trans ht
  have hFnonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ F t := by unfold F; positivity
  have hF : IntegrableOn F I₀ := integrableOn_peterssonMoment j ha
  have h₁ : IntegrableOn (fun t => t * F t) I₀ := by
    simpa only [F, pow_succ', mul_assoc] using integrableOn_peterssonMoment (j + 1) ha
  have h₂ : IntegrableOn (fun t => t ^ 2 * F t) I₀ := by
    simpa only [F, pow_add, mul_left_comm, mul_assoc] using integrableOn_peterssonMoment (j + 2) ha
  have hA : A₀ = (j.factorial : ℝ) / a ^ (j + 1) := integral_peterssonMoment j ha
  have hApos : 0 < A₀ := by rw [hA]; positivity
  have hA₁ : (∫ t in I₀, t * F t) = μ * A₀ := by
    simp only [F, ← mul_assoc, ← pow_succ']
    change (∫ t in Ioi (0 : ℝ), t ^ (j + 1) * Real.exp (-(a * t))) = _
    rw [integral_peterssonMoment (j + 1) ha, hA, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ, pow_succ a (j + 1)]
    dsimp only [μ]
    field_simp [ha.ne']
  have hA₂ : (∫ t in I₀, t ^ 2 * F t) = (((j : ℝ) + 2) / ((j : ℝ) + 1)) * μ ^ 2 * A₀ := by
    simp only [F, ← mul_assoc, mul_comm (_ ^ 2) (_ ^ j), ← pow_add]
    change (∫ t in Ioi (0 : ℝ), t ^ (j + 2) * Real.exp (-(a * t))) = _
    rw [integral_peterssonMoment (j + 2) ha, hA]
    dsimp only [μ]
    rw [show j + 2 = (j + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ, Nat.cast_mul, Nat.cast_succ, pow_succ a (j + 1 + 1), pow_succ a (j + 1)]
    field_simp [ha.ne', show ((j : ℝ) + 1) ≠ 0 by positivity]
    ring
  have hUpper : B₂ ≤ 2 * μ ^ 2 * A₀ := by
    have hLe : B₂ ≤ ∫ t in I₀, t ^ 2 * F t :=
      setIntegral_mono_set h₂ (ae_restrict_of_forall_mem measurableSet_Ioi
        (fun t ht => mul_nonneg (sq_nonneg _) (hFnonneg t (le_of_lt ht)))) (Eventually.of_forall hSub)
    rw [hA₂] at hLe
    refine hLe.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) hApos.le)
    apply (div_le_iff₀ (by positivity : 0 < (j : ℝ) + 1)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hFirst : h * A₀ ≤ B₁ := by
    let T : ℝ → ℝ := I₁.indicator (fun t => t * F t)
    have hT : IntegrableOn T I₀ := h₁.indicator measurableSet_Ioi
    have hBound := integral_mono_ae (h₁.sub (hF.const_mul h)) hT
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun t (ht : 0 < t) => by
        change t * F t - h * F t ≤ I₁.indicator (fun u => u * F u) t
        by_cases ht' : t ∈ I₁
        · rw [indicator_of_mem ht']
          exact sub_le_self _ (mul_nonneg hh.le (hFnonneg t ht.le))
        · rw [indicator_of_notMem ht', ← sub_mul]
          exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt ht')) (hFnonneg t ht.le)))
    have hRestrict : (∫ t in I₀, T t) = B₁ := by
      unfold T B₁
      rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr hSub]
    change (∫ t in I₀, t * F t - h * F t) ≤ ∫ t in I₀, T t at hBound
    rw [integral_sub h₁ (hF.const_mul h), integral_const_mul, hA₁, hRestrict] at hBound
    dsimp only [A₀] at *
    have hμh : μ = h + h := by unfold h; ring
    rw [hμh, add_mul, add_sub_cancel_right] at hBound
    exact hBound
  let G (t : ℝ) := Real.sqrt (F t)
  let H (t : ℝ) := t * G t
  let ν := (volume : Measure ℝ).restrict I₁
  have hG (t : ℝ) (ht : t ∈ I₁) : ‖G t‖ ^ 2 = F t := by
    change ‖Real.sqrt (F t)‖ ^ 2 = F t
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hFnonneg t (hh.trans ht).le)]
  have hH (t : ℝ) (ht : t ∈ I₁) : ‖H t‖ ^ 2 = t ^ 2 * F t := by
    unfold H
    rw [norm_mul, Real.norm_of_nonneg (hh.trans ht).le, mul_pow, hG t ht]
  have hMG : MemLp G 2 ν := by
    apply (memLp_two_iff_integrable_sq_norm (by unfold G F; fun_prop)).mpr
    have he : (fun t => ‖G t‖ ^ 2) =ᵐ[ν] F := ae_restrict_of_forall_mem measurableSet_Ioi hG
    exact (hF.mono_set hSub).congr he.symm
  have hMH : MemLp H 2 ν := by
    apply (memLp_two_iff_integrable_sq_norm (by unfold H G F; fun_prop)).mpr
    have he : (fun t => ‖H t‖ ^ 2) =ᵐ[ν] (fun t => t ^ 2 * F t) := ae_restrict_of_forall_mem measurableSet_Ioi hH
    exact (h₂.mono_set hSub).congr he.symm
  have hG₀ : ∀ᵐ t ∂ν, 0 ≤ G t := Eventually.of_forall fun _ => Real.sqrt_nonneg _
  have hH₀ : ∀ᵐ t ∂ν, 0 ≤ H t := ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
    mul_nonneg (hh.trans ht).le (Real.sqrt_nonneg _)
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hG₀ hH₀
      (by simpa using hMG) (by simpa using hMH)
  have hBG : (∫ t, G t ^ (2 : ℝ) ∂ν) = B₀ := by
    apply integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    change Real.sqrt (F t) ^ (2 : ℝ) = F t
    rw [Real.rpow_two, Real.sq_sqrt (hFnonneg t (hh.trans ht).le)]
  have hBH : (∫ t, H t ^ (2 : ℝ) ∂ν) = B₂ := by
    apply integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    change (t * Real.sqrt (F t)) ^ (2 : ℝ) = t ^ 2 * F t
    rw [Real.rpow_two, mul_pow, Real.sq_sqrt (hFnonneg t (hh.trans ht).le)]
  have hB : (∫ t, G t * H t ∂ν) = B₁ := by
    apply integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    dsimp only [H, G]
    rw [mul_left_comm, ← pow_two, Real.sq_sqrt (hFnonneg t (hh.trans ht).le)]
  rw [hB, hBG, hBH, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hc
  have hB₀ : 0 ≤ B₀ := setIntegral_nonneg measurableSet_Ioi (fun t ht => hFnonneg t (hh.trans ht).le)
  have hB₂ : 0 ≤ B₂ := setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (sq_nonneg _) (hFnonneg t (hh.trans ht).le)
  have hs : (h * A₀) ^ 2 ≤ B₀ * (2 * μ ^ 2 * A₀) := by
    have hPow := pow_le_pow_left₀ (mul_nonneg hh.le hApos.le) (hFirst.trans hc) 2
    rw [mul_pow (Real.sqrt B₀) (Real.sqrt B₂), Real.sq_sqrt hB₀, Real.sq_sqrt hB₂] at hPow
    exact hPow.trans (mul_le_mul_of_nonneg_left hUpper hB₀)
  have hr : A₀ / 8 ≤ B₀ := by
    apply le_of_mul_le_mul_left _ (mul_pos (sq_pos_of_pos hμ) hApos)
    calc
      _ = (1 / 2 : ℝ) * (h * A₀) ^ 2 := by unfold h; ring
      _ ≤ (1 / 2 : ℝ) * (B₀ * (2 * μ ^ 2 * A₀)) := mul_le_mul_of_nonneg_left hs (by norm_num)
      _ = _ := by ring
  have hCut : h = ((j : ℝ) + 1) / (2 * a) := by unfold h μ; ring
  simpa only [B₀, I₁, hCut] using hr

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R5SpecStrip

-/
section
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson

open Complex Filter MeasureTheory Set UpperHalfPlane
open scoped ENNReal MatrixGroups

noncomputable section

def peterssonMassDensity (k : ℕ) (f : ℍ → ℂ) (z : ℍ) : ℝ := ‖f z‖ ^ 2 * z.im ^ k

private theorem peterssonHighStrip_coordinates {h : ℝ} (hh : 0 < h) :
    upperCoordinates '' peterssonHighStrip h = Ico 0 1 ×ˢ Ici h := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · rintro ⟨hx, hy⟩
    exact ⟨horocyclePoint p.1 p.2 (hh.trans_le hy), ⟨hx, hy⟩, Prod.ext rfl rfl⟩

private theorem horocycle_eq_upperFromCoordinates (x y : ℝ) (hy : 0 < y) :
    horocyclePoint x y hy = upperFromCoordinates (x, y) := by
  exact (UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨x, y⟩) hy).symm

private theorem integrableOn_peterssonHorizontal {F : ℝ → ℂ} (hF : Continuous F) :
    IntegrableOn (fun x => ‖F x‖ ^ 2) (Ico 0 1) :=
  ((hF.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self

set_option maxHeartbeats 1000000 in
private theorem peterssonHighStrip_lintegral_coordinates (k : ℕ) (hk : 2 ≤ k)
    {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ} (hf : Continuous f) :
    (∫⁻ z in peterssonHighStrip h, ENNReal.ofReal (peterssonMassDensity k f z)) =
      ∫⁻ y in Ioi h, ENNReal.ofReal (y ^ (k - 2) * ∫ x in Ico 0 1,
        ‖f (upperFromCoordinates (x, y))‖ ^ 2) := by
  have hMass : Measurable (fun z => ENNReal.ofReal (peterssonMassDensity k f z)) :=
    ENNReal.measurable_ofReal.comp ((hf.norm.pow 2).mul (continuous_im.pow k)).measurable
  have hA : (Ici h : Set ℝ) =ᵐ[(volume : Measure ℝ)] Ioi h := by
    have hn : ∀ᵐ y : ℝ ∂volume, y ≠ h := by
      rw [ae_iff]
      push Not
      change (volume : Measure ℝ) {h} = 0
      exact measure_singleton h
    filter_upwards [hn] with y hy
    change (h ≤ y) ↔ (h < y)
    exact ⟨fun hle => lt_of_le_of_ne hle hy.symm, le_of_lt⟩
  rw [hyperbolic_setLIntegral_coordinates (measurableSet_peterssonHighStrip h) _ hMass,
    peterssonHighStrip_coordinates hh, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_congr_set hA]
  have hProd : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ 2)⁻¹ *
      ENNReal.ofReal (peterssonMassDensity k f (upperFromCoordinates p))) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul (hMass.comp measurable_upperFromCoordinates)
  rw [lintegral_prod_symm' _ hProd]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hy
  have hy₀ : 0 < y := hh.trans hy
  have hp : (y ^ 2)⁻¹ * y ^ k = y ^ (k - 2) := by
    conv_lhs => rw [← Nat.add_sub_of_le hk, pow_add, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hy₀.ne'), one_mul]
  have hP (x : ℝ) : (upperFromCoordinates (x, y)).im = y := by
    rw [← horocycle_eq_upperFromCoordinates x y hy₀]
    rfl
  have hE (x : ℝ) : ENNReal.ofReal (y ^ 2)⁻¹ * ENNReal.ofReal
      (peterssonMassDensity k f (upperFromCoordinates (x, y))) =
      ENNReal.ofReal (y ^ (k - 2)) * ENNReal.ofReal (‖f (upperFromCoordinates (x, y))‖ ^ 2) := by
    rw [peterssonMassDensity, hP, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (y ^ 2)⁻¹),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ y ^ (k - 2))]
    congr 1
    rw [mul_comm (‖_‖ ^ 2), ← mul_assoc, hp]
  simp_rw [hE]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hInt : IntegrableOn (fun x => ‖f (upperFromCoordinates (x, y))‖ ^ 2) (Ico 0 1) :=
    integrableOn_peterssonHorizontal (hf.comp (continuous_horocycle hy₀))
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ => sq_nonneg _),
    ENNReal.ofReal_mul (by positivity : 0 ≤ y ^ (k - 2))]

private theorem peterssonCoefficientWeight_eq_moment {k m : ℕ} (hk : 2 ≤ k) (hm : 0 < m) :
    peterssonCoefficientWeight k m =
      ∫ y in Ioi (0 : ℝ), y ^ (k - 2) * Real.exp (-(4 * Real.pi * m * y)) := by
  have hA : 0 < 4 * Real.pi * (m : ℝ) := by positivity
  have hK : (k : ℝ) - 1 = ((k - 2 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub hk]; ring
  rw [peterssonCoefficientWeight, integral_peterssonMoment _ hA, hK, Real.Gamma_nat_eq_factorial,
    ← Nat.cast_succ, Real.rpow_natCast, div_pow, one_pow, Nat.succ_eq_add_one]
  ring

private theorem peterssonHorizontal_coeff_norm_sq {N k : ℕ} [NeZero N]
    (f : PeterssonCuspSpace N k) (m : ℕ) {y : ℝ} (hy : 0 < y) :
    ‖∫ x in Ico (0 : ℝ) 1, f (upperFromCoordinates (x, y)) * cuspPhase (-(m : ℤ)) x‖ ^ 2 =
      ‖peterssonInfinityCoefficient f m‖ ^ 2 * Real.exp (-(4 * Real.pi * m * y)) := by
  have h := peterssonInfinityCoefficient_eq_integral f m hy
  simp_rw [horocycle_eq_upperFromCoordinates _ y hy] at h
  rw [h, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
    ← Real.exp_nat_mul, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
  simp only [Nat.cast_ofNat, show (2 : ℝ) * (2 * Real.pi * ↑m * y) + -(4 * Real.pi * ↑m * y) = 0 by ring,
    Real.exp_zero, mul_one]

set_option maxHeartbeats 1200000 in
 
 
theorem peterssonCoefficientSieve_highStrip {N k : ℕ} [NeZero N] (hk : 2 ≤ k)
    (f : PeterssonCuspSpace N k) (S : Finset ℕ) {h : ℝ} (hh : 0 < h)
    (hM : ∀ m ∈ S, 0 < m ∧ h ≤ ((k : ℝ) - 1) / (8 * Real.pi * m)) :
    ENNReal.ofReal ((∑ m ∈ S, peterssonCoefficientWeight k m * ‖peterssonInfinityCoefficient f m‖ ^ 2) / 8) ≤
      ∫⁻ z in peterssonHighStrip h, ENNReal.ofReal (peterssonMassDensity k f z) := by
  classical
  let A (m : ℕ) := ‖peterssonInfinityCoefficient f m‖ ^ 2
  let W (m : ℕ) (y : ℝ) := y ^ (k - 2) * Real.exp (-(4 * Real.pi * m * y))
  have hK : (k : ℝ) - 1 = ((k - 2 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub hk]; ring
  have hInt (m : ℕ) (hm : m ∈ S) : IntegrableOn (W m) (Ioi h) :=
    (integrableOn_peterssonMoment _ (show 0 < 4 * Real.pi * (m : ℝ) by have := (hM m hm).1; positivity)).mono_set
      (fun _ hy => hh.trans hy)
  have hTail (m : ℕ) (hm : m ∈ S) : peterssonCoefficientWeight k m / 8 ≤ ∫ y in Ioi h, W m y := by
    obtain ⟨hm₀, hm₁⟩ := hM m hm
    have ha : 0 < 4 * Real.pi * (m : ℝ) := by positivity
    rw [peterssonCoefficientWeight_eq_moment hk hm₀]
    refine (peterssonMoment_tail_half_mean (k - 2) ha).trans ?_
    refine setIntegral_mono_set (hInt m hm) (ae_restrict_of_forall_mem measurableSet_Ioi ?_) ?_
    · intro y hy
      have : 0 ≤ y := (hh.trans hy).le
      positivity
    · apply Eventually.of_forall
      intro y hy
      change h < y
      have hc : ((k : ℝ) - 1) / (8 * Real.pi * m) =
          (((k - 2 : ℕ) : ℝ) + 1) / (2 * (4 * Real.pi * (m : ℝ))) := by
        rw [hK, show (2 : ℝ) * (4 * Real.pi * (m : ℝ)) = 8 * Real.pi * m by ring]
      rw [hc] at hm₁
      exact hm₁.trans_lt hy
  have hIntSum : IntegrableOn (fun y => ∑ m ∈ S, A m * W m y) (Ioi h) :=
    integrable_finsetSum S fun m hm => (hInt m hm).const_mul _
  have hSum : ((∑ m ∈ S, peterssonCoefficientWeight k m * A m) / 8) ≤
      ∫ y in Ioi h, ∑ m ∈ S, A m * W m y := by
    rw [Finset.sum_div, integral_finsetSum S (fun m hm => (hInt m hm).const_mul _)]
    apply Finset.sum_le_sum
    intro m hm
    rw [integral_const_mul]
    calc
      _ = A m * (peterssonCoefficientWeight k m / 8) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hTail m hm) (sq_nonneg _)
  have hFc : Continuous (f : ℍ → ℂ) := ModularFormClass.continuous f
  rw [peterssonHighStrip_lintegral_coordinates k hk hh hFc]
  apply (ENNReal.ofReal_le_ofReal hSum).trans
  rw [ofReal_integral_eq_lintegral_ofReal hIntSum (ae_restrict_of_forall_mem measurableSet_Ioi ?_)]
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hy
    have hy₀ : 0 < y := hh.trans hy
    let castFreq : ℕ ↪ ℤ := ⟨Nat.cast, fun a b h => by exact_mod_cast h⟩
    have hB := petersson_interval_fourier_bessel (hFc.comp (continuous_horocycle hy₀)) (S.map castFreq)
    rw [Finset.sum_map] at hB
    change (∑ m ∈ S, ‖∫ x in Ico (0 : ℝ) 1, f (upperFromCoordinates (x, y)) *
      cuspPhase (-(m : ℤ)) x‖ ^ 2) ≤ _ at hB
    simp_rw [peterssonHorizontal_coeff_norm_sq f _ hy₀] at hB
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = y ^ (k - 2) * ∑ m ∈ S, A m * Real.exp (-(4 * Real.pi * m * y)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m hm => by unfold W; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity)
  · intro y hy
    have : 0 ≤ y := (hh.trans hy).le
    exact Finset.sum_nonneg fun m _ => mul_nonneg (sq_nonneg _) (by unfold W; positivity)

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R5SpecDual

-/
section
open Complex Matrix Matrix.SpecialLinearGroup MeasureTheory Set UpperHalfPlane
open scoped ComplexConjugate ENNReal InnerProductSpace MatrixGroups Pointwise
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

private theorem petersson_self_eq_density {k : ℕ} (f : ℍ → ℂ) (z : ℍ) :
    petersson (k : ℤ) f f z = (peterssonMassDensity k f z : ℂ) := by
  rw [petersson, peterssonMassDensity, mul_comm (conj _), Complex.mul_conj, ← Complex.sq_norm,
    zpow_natCast, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [Complex.ofReal_pow]

private theorem peterssonMassDensity_invariant {N k : ℕ} [NeZero N] (f : PeterssonCuspSpace N k)
    (g : Gamma0Perm N) (z : ℍ) : peterssonMassDensity k f (g • z) = peterssonMassDensity k f z := by
  obtain ⟨a, rfl⟩ := gamma0PermHom_surjective N g
  have hMem : (a.val : GL (Fin 2) ℝ) ∈ (CongruenceSubgroup.Gamma0 N).map (mapGL ℝ) :=
    ⟨a.val, a.property, rfl⟩
  have hInv := SlashInvariantFormClass.petersson_smul (f := f) (f' := f) (τ := z) hMem
  change peterssonMassDensity k f (modularPerm a.val • z) = _
  rw [modularPerm_smul, ModularGroup.sl_moeb]
  simpa only [petersson_self_eq_density, Complex.ofReal_inj] using hInv

theorem peterssonCoefficientWeight_nonneg {k m : ℕ} (hk : 2 ≤ k) (hm : 0 < m) :
    0 ≤ peterssonCoefficientWeight k m := by
  unfold peterssonCoefficientWeight
  apply mul_nonneg (Real.rpow_nonneg (by positivity) _)
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  exact (Real.Gamma_pos_of_pos (by linarith)).le

 
 
def orthogonalFamily {N k : ℕ} {ι : Type*} [Fintype ι] (B : ι → PeterssonCuspSpace N k) : Prop :=
  ∀ c : ι → ℂ,
    (∫⁻ z in gamma0FundamentalDomain N, ENNReal.ofReal
      (peterssonMassDensity k (∑ i, c i • B i : PeterssonCuspSpace N k) z)) =
    ENNReal.ofReal (∑ i, ‖c i‖ ^ 2)

def peterssonInfinityLinear {N k : ℕ} [NeZero N] (m : ℕ) :
    PeterssonCuspSpace N k →ₗ[ℂ] ℂ where
  toFun f := peterssonInfinityCoefficient f m
  map_add' f g := by
    unfold peterssonInfinityCoefficient
    rw [FunLike.coe_add, ModularForm.qExpansion_add zero_lt_one (one_mem_strictPeriods_Gamma0_map N) f g,
      map_add]
  map_smul' a f := by
    unfold peterssonInfinityCoefficient
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul zero_lt_one (one_mem_strictPeriods_Gamma0_map N) a f,
      map_smul]
    rfl

theorem peterssonCoefficientSieve {N k : ℕ} [NeZero N] (hk : 2 ≤ k) (f : PeterssonCuspSpace N k)
    (S : Finset ℕ) {h : ℝ} (hh : 0 < h)
    (hM : ∀ m ∈ S, 0 < m ∧ h ≤ ((k : ℝ) - 1) / (8 * Real.pi * m))
    {A : ℝ} (hA : 0 ≤ A)
    (hmass : (∫⁻ z in gamma0FundamentalDomain N, ENNReal.ofReal (peterssonMassDensity k f z)) =
      ENNReal.ofReal A) :
    (∑ m ∈ S, peterssonCoefficientWeight k m * ‖peterssonInfinityCoefficient f m‖ ^ 2) ≤
      (8 * (2 + 4 / ((N : ℝ) * h))) * A := by
  have hF : Continuous (peterssonMassDensity k f) :=
    ((ModularFormClass.continuous f).norm.pow 2).mul (continuous_im.pow k)
  have hInv (g : Gamma0Perm N) (z : ℍ) :
      ENNReal.ofReal (peterssonMassDensity k f (g • z)) = ENNReal.ofReal (peterssonMassDensity k f z) :=
    congrArg ENNReal.ofReal (peterssonMassDensity_invariant f g z)
  have ht := (peterssonCoefficientSieve_highStrip hk f S hh hM).trans
    (peterssonHighStrip_lintegral_le N hh (gamma0_isFundamentalDomain N)
      (ENNReal.measurable_ofReal.comp hF.measurable) hInv)
  rw [hmass, ← ENNReal.ofReal_mul (by positivity)] at ht
  have hb := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hA)).mp ht
  linarith

set_option maxHeartbeats 1500000 in
 
 
theorem petersson_weighted_largeSieve {N k : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    (hk : 2 ≤ k) (B : ι → PeterssonCuspSpace N k)
    (hB : orthogonalFamily B)
    (S : Finset ℕ) (a : ℕ → ℂ) {h : ℝ} (hh : 0 < h)
    (hM : ∀ m ∈ S, 0 < m ∧ h ≤ ((k : ℝ) - 1) / (8 * Real.pi * m)) :
    (∑ i, ‖∑ m ∈ S, a m * (Real.sqrt (peterssonCoefficientWeight k m) : ℂ) *
        peterssonInfinityCoefficient (B i) m‖ ^ 2) ≤
      (8 * (2 + 4 / ((N : ℝ) * h))) * ∑ m ∈ S, ‖a m‖ ^ 2 := by
  classical
  let C := PeterssonCuspSpace N k
  let U (m : ℕ) := Real.sqrt (peterssonCoefficientWeight k m)
  let L : C →ₗ[ℂ] ℂ := ∑ m ∈ S, (a m * (U m : ℂ)) • peterssonInfinityLinear (N := N) (k := k) m
  have hL (f : C) : L f = ∑ m ∈ S, a m * (U m : ℂ) * peterssonInfinityCoefficient f m := by
    simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro m _
    rfl
  let K := 8 * (2 + 4 / ((N : ℝ) * h))
  have hK : 0 ≤ K := by unfold K; positivity
  let f : C := ∑ i, conj (L (B i)) • B i
  let A : ℝ := ∑ i, ‖L (B i)‖ ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hf : (∫⁻ z in gamma0FundamentalDomain N, ENNReal.ofReal (peterssonMassDensity k f z)) =
      ENNReal.ofReal A := by
    simpa only [f, A, Complex.norm_conj] using hB (fun i => conj (L (B i)))
  have hBound : ‖L f‖ ^ 2 ≤ (K * ∑ m ∈ S, ‖a m‖ ^ 2) * A := by
    let V (m : ℕ) := U m * ‖peterssonInfinityCoefficient f m‖
    have hV (m : ℕ) (hm : m ∈ S) : V m ^ 2 =
        peterssonCoefficientWeight k m * ‖peterssonInfinityCoefficient f m‖ ^ 2 := by
      dsimp only [V, U]
      rw [mul_pow, Real.sq_sqrt (peterssonCoefficientWeight_nonneg hk (hM m hm).1)]
    have ht : ‖L f‖ ≤ ∑ m ∈ S, ‖a m‖ * V m := by
      rw [hL]
      apply (norm_sum_le S _).trans_eq
      apply Finset.sum_congr rfl
      intro m _
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      unfold V
      ring
    have hCs := (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq S (fun m => ‖a m‖) V)
    rw [Finset.sum_congr rfl hV] at hCs
    refine hCs.trans ?_
    rw [mul_assoc, mul_left_comm K]
    apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact peterssonCoefficientSieve hk f S hh hM hA hf
  have hLf : L f = (A : ℂ) := by
    unfold f A
    rw [map_sum, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul, mul_comm, Complex.mul_conj, ← Complex.sq_norm]
  have hFin := hBound
  rw [hLf, Complex.norm_real, Real.norm_of_nonneg hA] at hFin
  have hFinal : A ≤ K * ∑ m ∈ S, ‖a m‖ ^ 2 := by
    by_cases hZero : A = 0
    · rw [hZero]
      exact mul_nonneg hK (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · exact le_of_mul_le_mul_right (by simpa only [pow_two] using hFin) (lt_of_le_of_ne hA (Ne.symm hZero))
  simpa only [A, hL, K] using hFinal

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R5SpecWeight

-/
section
open Finset MeasureTheory
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

def holCoeff {N k : ℕ} (f : PeterssonCuspSpace N k) (m : ℕ) : ℂ :=
  (Real.sqrt ((k:ℝ)-1) : ℂ) *
    ((Real.sqrt (peterssonCoefficientWeight k m) : ℂ) * peterssonInfinityCoefficient f m)

theorem holCoeff_norm_sq {N k : ℕ} (hk : 2 ≤ k) (f : PeterssonCuspSpace N k)
    {m : ℕ} (hm : 0 < m) :
    ‖holCoeff f m‖^2 =
      (1 / (4 * Real.pi * m)) ^ ((k:ℝ) - 1) * Real.Gamma k *
        ‖peterssonInfinityCoefficient f m‖^2 := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) - 1 := by linarith
  have he := Real.Gamma_add_one hp.ne'
  rw [sub_add_cancel] at he
  simp only [holCoeff, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt hp.le, Real.sq_sqrt (peterssonCoefficientWeight_nonneg hk hm), he]
  unfold peterssonCoefficientWeight
  ring

theorem holCoeff_weight_sieve {N k : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    (hk : 2 ≤ k) (B : ι → PeterssonCuspSpace N k) (hB : orthogonalFamily B)
    {S : Finset ℕ} {X : ℝ} (hS : freqBox S X) (a : ℕ → ℂ) :
    (∑ i, ‖∑ m ∈ S, a m * holCoeff (B i) m‖ ^ 2) ≤
      (16 * ((k:ℝ)-1) + 512 * Real.pi * (X/N)) * coeffSq S a := by
  have hX : 0 < X := by linarith [hS.1]
  have hN : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : 0 < (k : ℝ) - 1 := by linarith
  let h := ((k : ℝ) - 1) / (16 * Real.pi * X)
  have hh : 0 < h := div_pos hk₀ (by positivity)
  have hM (m : ℕ) (hm : m ∈ S) : 0 < m ∧ h ≤ ((k : ℝ) - 1) / (8 * Real.pi * m) := by
    obtain ⟨hm₀, hm₁⟩ := hS.2 m hm
    have hm₂ : 0 < m := by exact_mod_cast hX.trans hm₀
    refine ⟨hm₂, div_le_div_of_nonneg_left hk₀.le (by positivity) ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hm₁ (show 0 ≤ 8 * Real.pi by positivity)]
  have hC := mul_le_mul_of_nonneg_left (petersson_weighted_largeSieve hk B hB S a hh hM) hk₀.le
  refine le_trans (le_of_eq ?_) (hC.trans_eq ?_)
  · rw [mul_sum]
    apply sum_congr rfl
    intro i _
    have he : (∑ m ∈ S, a m * holCoeff (B i) m) =
        (Real.sqrt ((k:ℝ)-1) : ℂ) * (∑ m ∈ S, a m * (Real.sqrt (peterssonCoefficientWeight k m) : ℂ) *
          peterssonInfinityCoefficient (B i) m) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro m _
      unfold holCoeff
      ring
    rw [he,norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hk₀.le]
  · unfold coeffSq h
    field_simp
    ring

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R5SpecBand

-/
section
open Finset MeasureTheory
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

theorem spectralSieve.add {μ ν : Measure Ω} {B : Ω → ℕ → ℂ} {D E T P X : ℝ}
    (h : spectralSieve μ B D T P X) (h' : spectralSieve ν B E T P X) :
    spectralSieve (μ + ν) B (D+E) T P X := by
  intro J S hS a
  obtain ⟨hi,hj⟩ := h J S hS a
  obtain ⟨hi',hj'⟩ := h' J S hS a
  refine ⟨hi.add_measure hi', fun hJ => ?_⟩
  rw [integral_add_measure ((memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi)
    ((memLp_two_iff_integrable_sq_norm hi'.aestronglyMeasurable).mp hi'),add_mul,add_mul]
  exact add_le_add (hj hJ) (hj' hJ)

namespace Petersson
variable {ι : ℕ → Type*} [∀ k, Fintype (ι k)]

def weightSet (j : ℕ) : Finset ℕ := Ico (2^(2*j)+1) (4*2^(2*j)+1)

def holBand (e : ∀ k, ι k → Ω) (j : ℕ) : Measure Ω :=
  ∑ k ∈ weightSet j, ∑ i, Measure.dirac (e k i)

variable [MeasurableSingletonClass Ω]

private theorem memLp_finite_dirac {κ : Type*} (s : Finset κ) (f : κ → Ω) (g : Ω → ℂ) :
    MemLp g 2 (∑ i ∈ s, Measure.dirac (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (memLp_dirac (by simp)).add_measure ih

theorem holBand_integral (e : ∀ k, ι k → Ω) (j : ℕ) (g : Ω → ℂ) :
    MemLp g 2 (holBand e j) ∧
      (∫ x, ‖g x‖^2 ∂holBand e j) = ∑ k ∈ weightSet j, ∑ i, ‖g (e k i)‖^2 := by
  classical
  unfold holBand
  constructor
  · generalize weightSet j = s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [sum_insert ha]
      exact (memLp_finite_dirac _ _ _).add_measure ih
  · rw [integral_finsetSum_measure (fun _ _ => integrable_finsetSum_measure.mpr
      (fun _ _ => integrable_dirac (by simp)))]
    apply sum_congr rfl
    intro k _
    rw [integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
    simp only [integral_dirac]

theorem holBand_quadratic {N : ℕ} [NeZero N] (e : ∀ k, ι k → Ω)
    {B : Ω → ℕ → ℂ} (f : ∀ k, ι k → PeterssonCuspSpace N k)
    (hF : ∀ k, 2 ≤ k → orthogonalFamily (f k))
    (hB : ∀ k, 2 ≤ k → ∀ i, B (e k i) = holCoeff (f k i))
    (j : ℕ) {J : ℝ} {S : Finset ℕ} (hS : freqBox S J) (a : ℕ → ℂ) :
    MemLp (packet B S a 0) 2 (holBand e j) ∧
    (∫ x, ‖packet B S a 0 x‖^2 ∂holBand e j) ≤
      (192 * (2^(2*j):ℝ)^2 + 1536 * Real.pi * 2^(2*j) * (J/N)) * coeffSq S a := by
  obtain ⟨hi,hj⟩ := holBand_integral e j (packet B S a 0)
  refine ⟨hi, hj.trans_le ?_⟩
  have hq := coeffSq_nonneg S a
  calc
    _ ≤ ∑ _ ∈ weightSet j, (16 * (4*(2:ℝ)^(2*j)) + 512 * Real.pi * (J/N)) * coeffSq S a := by
      apply sum_le_sum
      intro k hk
      obtain ⟨hk₀,hk₁⟩ := mem_Ico.mp hk
      have hp : 0 < (2:ℕ)^(2*j) := by positivity
      have hk₂ : 2 ≤ k := by omega
      have hk₃ : (k:ℝ)-1 ≤ 4*2^(2*j) := by
        have hk' : (k:ℝ) ≤ 4*2^(2*j) := by exact_mod_cast Nat.le_of_lt_succ hk₁
        linarith
      simp only [packet,pow_zero,one_mul,hB k hk₂]
      refine (holCoeff_weight_sieve hk₂ (f k) (hF k hk₂) hS a).trans ?_
      gcongr
    _ = _ := by
      have hc : (weightSet j).card = 3*2^(2*j) := by
        rw [weightSet,Nat.card_Ico]
        omega
      rw [sum_const,nsmul_eq_mul,hc]
      push_cast
      ring

 
 
theorem holBand_spectralSieve {N : ℕ} [NeZero N] (e : ∀ k, ι k → Ω)
    {B : Ω → ℕ → ℂ} (f : ∀ k, ι k → PeterssonCuspSpace N k)
    (hF : ∀ k, 2 ≤ k → orthogonalFamily (f k))
    (hB : ∀ k, 2 ≤ k → ∀ i, B (e k i) = holCoeff (f k i))
    {M X : ℝ} (hM : 1 ≤ M) (hX : X ≤ M*N) (j : ℕ) :
    spectralSieve (holBand e j) B (2^j * ((192 + 1536 * Real.pi)*M)) (2^(2*j)) N X := by
  intro J S hS a
  obtain ⟨hi,hq⟩ := holBand_quadratic e f hF hB j hS a
  refine ⟨hi, fun hJ => hq.trans (mul_le_mul_of_nonneg_right ?_ (coeffSq_nonneg S a))⟩
  have hN : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hJ' : J/N ≤ M := (div_le_iff₀ hN).mpr
    (hJ.trans (max_le (le_mul_of_one_le_left hN.le hM) hX))
  have ht : 1 ≤ (2:ℝ)^(2*j) := one_le_pow₀ (by norm_num)
  have ht' : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have ht₂ : (2:ℝ)^(2*j) ≤ ((2:ℝ)^(2*j))^2 := by nlinarith
  have hp := hS.1
  have hn : 0 ≤ J/N := div_nonneg (by linarith) hN.le
  have hm : 0 < M := by linarith
  calc
    _ ≤ 192 * (2^(2*j):ℝ)^2 * M + 1536 * Real.pi * ((2:ℝ)^(2*j))^2 * M := by
      apply add_le_add
      · exact le_mul_of_one_le_right (by positivity) hM
      · gcongr
    _ = 1 * ((192 + 1536 * Real.pi)*M) * ((2:ℝ)^(2*j))^2 := by ring
    _ ≤ _ := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right ht' (by positivity)) (le_add_of_nonneg_right hn)
        (sq_nonneg _) (by positivity)

end Petersson
end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal
end

/- Source module R5SpecMaass

-/
section
open Finset MeasureTheory
open scoped UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

def maassBand (e : ι → Ω) : Measure Ω := ∑ i, Measure.dirac (e i)

def whittakerTable (f : ℍ → ℂ) (ε : ℤ) (B : ℕ → ℂ) (K : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ y : ℝ, 0 < y →
    horizontal f (ε*n) y = (Real.sqrt y : ℂ) * B n * K (2 * Real.pi * n * y)

def probeCost (u δ : ℝ) : ℝ := (2/δ^2) * (2 + 16 * Real.pi / u)

theorem maassBand_spectralSieve {N : ℕ} [NeZero N] {f : ι → ℍ → ℂ}
    (hf : maassFamily N f) {B : Ω → ℕ → ℂ} (e : ι → Ω)
    {ε : ℤ} (hε : ε ≠ 0) {K : ι → ℝ → ℝ}
    (he : ∀ i, whittakerTable (f i) ε (B (e i)) (K i))
    {u δ : ℝ} (hu : 0 < u) (hδ : 0 < δ)
    (hK : ∀ i, ∀ x ∈ Set.Ioc u (2*u), δ ≤ K i x) (X : ℝ) :
    spectralSieve (maassBand e) B (probeCost u δ) 1 N X := by
  intro J S hS a
  have hJ : 0 < J := by linarith [hS.1]
  have hN : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  let m := fun n : ℕ => ε*n
  let c := fun n : ℕ => 2 * Real.pi * n
  let h := u / (4 * Real.pi * J)
  have hm : Function.Injective m := fun _ _ heq => by
    have hp := mul_left_cancel₀ hε heq
    exact_mod_cast hp
  have hn (n : ℕ) (hn : n ∈ S) : 0 < n := by exact_mod_cast hJ.trans (hS.2 n hn).1
  have hc (n : ℕ) (hn' : n ∈ S) : 0 < c n := by
    have := hn n hn'
    unfold c
    positivity
  have hh : 0 < h := by unfold h; positivity
  have hhc (n : ℕ) (hn' : n ∈ S) : h ≤ u / c n := by
    apply div_le_div_of_nonneg_left hu.le (hc n hn')
    unfold c
    nlinarith [mul_le_mul_of_nonneg_left (hS.2 n hn').2 Real.pi_pos.le]
  have hq := maass_common_interval (B := fun i => B (e i)) hf a m hm c hc hu hh hδ hhc K hK
    (fun n hn' i => he i n (hn n hn'))
  refine ⟨?_,fun _ => ?_⟩
  · unfold maassBand
    generalize (univ : Finset ι) = s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [sum_insert ha]
      exact (memLp_dirac (by simp)).add_measure ih
  · rw [maassBand, integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
    simp only [integral_dirac,packet,pow_zero,one_mul]
    refine hq.trans (mul_le_mul_of_nonneg_right ?_ (coeffSq_nonneg S a))
    have heq : 4 / ((N:ℝ) * h) = 16 * Real.pi / u * (J/N) := by
      unfold h
      field_simp
      ring
    rw [heq,probeCost,mul_assoc (2/δ^2)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [show 0 ≤ 16 * Real.pi / u by positivity,show 0 ≤ J/N by positivity]

theorem whittakerTable.ray {f : ℍ → ℂ} {ε : ℤ} {B : ℕ → ℂ} {K : ℝ → ℝ}
    (h : whittakerTable f ε B K) {x : ℝ} (hx : 0 < x) (hK : K x ≠ 0)
    {n : ℕ} (hn : 0 < n) :
    B n = BilateralLocal.ray (fun y z => f (upperFromCoordinates (z,y)))
      (x / (2*Real.pi)) ((K x:ℂ)⁻¹) ε n := by
  let y := x / (2*Real.pi) / n
  have hy : 0 < y := by unfold y; positivity
  have he : 2 * Real.pi * n * y = x := by unfold y; field_simp
  have hf := h n hn y hy
  rw [horizontal_orbit,he] at hf
  unfold BilateralLocal.ray maassVerticalCoefficient
  change B n = _ * ((Real.sqrt y : ℂ)⁻¹ * orbitFourier _ _)
  rw [hf]
  have hK' : (K x:ℂ) ≠ 0 := by exact_mod_cast hK
  field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hy).ne']

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R5SpecLogPacket

-/
section
open Finset MeasureTheory
open scoped ENNReal UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

variable {ι : Type*} [Fintype ι]

def logTransform (d : ℝ) (w : ℝ → ℂ) (K : ℝ → ℝ) : ℂ :=
  ∫ s in logBox, w s * K (d * Real.exp s)

def testedTable (d : ℝ) (w : ℝ → ℂ) (K : ι → ℝ → ℝ)
    (B : ι → ℕ → ℂ) (i : ι) (n : ℕ) : ℂ :=
  logTransform d w (K i) * B i n

set_option maxHeartbeats 600000 in
theorem logBox_one_mode {f : ι → ℍ → ℂ} (hf : ∀ i, Continuous (f i))
    {B : ι → ℕ → ℂ} {K : ι → ℝ → ℝ} {ε : ℤ}
    (he : ∀ i, whittakerTable (f i) ε (B i) (K i))
    {d h : ℝ} (hd : 0 < d) (hK : ∀ i, Continuous (fun s => K i (d * Real.exp s)))
    {w : ℝ → ℂ} (hw : Continuous w) (hw₁ : ∀ s, ‖w s‖ ≤ 1)
    (b : ι → ℂ) {n : ℕ} (hn : 0 < n) (hh : h ≤ d * Real.exp (-8) / (2*Real.pi*n)) :
    ENNReal.ofReal (‖∑ i, b i * testedTable d w K B i n‖^2) ≤
      ENNReal.ofReal 16 * ∫⁻ y in Set.Ioi h, ENNReal.ofReal
        (lineEnergy (maassPacket f b) (ε*n) y) := by
  let g := fun s => ∑ i, b i * B i n * K i (d * Real.exp s)
  have hg : Continuous g := continuous_finsetSum _
    (fun i _ => continuous_const.mul (Complex.continuous_ofReal.comp (hK i)))
  have eq : (∑ i, b i * testedTable d w K B i n) = ∫ s in logBox, w s * g s := by
    unfold g
    simp only [mul_sum]
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro i _
      unfold testedTable logTransform
      rw [← integral_mul_const, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with s
      ring
    intro i _
    exact logBox_integrable (hw.mul (continuous_const.mul
      (Complex.continuous_ofReal.comp (hK i))))
  rw [eq]
  refine (ENNReal.ofReal_le_ofReal (logBox_test hg hw₁)).trans ?_
  have hi : IntegrableOn (fun s => ‖g s‖^2) logBox := logBox_integrable (hg.norm.pow 2)
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 16),
    ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun _ => sq_nonneg _))]
  refine mul_le_mul' le_rfl (logBox_change (by positivity) hd hh ?_)
  intro s
  have hy : 0 < d * Real.exp s / (2*Real.pi*n) := by positivity
  rw [horizontal_packet hf _ _ hy]
  unfold g
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [he i n hn _ hy,mul_div_cancel₀ _ (by positivity)]
  ring

set_option maxHeartbeats 600000 in
theorem logBox_packet {N : ℕ} [NeZero N] {f : ι → ℍ → ℂ}
    (hf : maassFamily N f) {B : ι → ℕ → ℂ} {K : ι → ℝ → ℝ}
    {ε : ℤ} (hε : ε ≠ 0) (he : ∀ i, whittakerTable (f i) ε (B i) (K i))
    {d : ℝ} (hd : 0 < d) (hK : ∀ i, Continuous (fun s => K i (d * Real.exp s)))
    {w : ℝ → ℂ} (hw : Continuous w) (hw₁ : ∀ s, ‖w s‖ ≤ 1)
    (b : ι → ℂ) {J : ℝ} {S : Finset ℕ} (hS : freqBox S J) :
    (∑ n ∈ S, ‖∑ i, b i * testedTable d w K B i n‖^2) ≤
      16 * (2 + 16 * Real.pi / (d * Real.exp (-8)) * (J/N)) * ∑ i, ‖b i‖^2 := by
  have hJ : 0 < J := by linarith [hS.1]
  have hN : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  let h := d * Real.exp (-8) / (4 * Real.pi * J)
  have hh : 0 < h := by unfold h; positivity
  let F := maassPacket f b
  have hF : Continuous F :=
    continuous_finsetSum _ (fun i _ => continuous_const.mul (hf.1 i))
  have hΓ (g : Gamma0Perm N) (z : ℍ) : F (g • z) = F z := by
    unfold F maassPacket
    simp only [hf.2.1 _ g z]
  have hM := peterssonHighStrip_lintegral_le (F := fun z => ENNReal.ofReal (‖F z‖^2)) N hh
    (gamma0_isFundamentalDomain N)
    (ENNReal.measurable_ofReal.comp (hF.norm.pow 2).measurable) (fun g z => by rw [hΓ g z])
  have hmass : (∫⁻ z in gamma0FundamentalDomain N, ENNReal.ofReal (‖F z‖^2)) =
      ENNReal.ofReal (∑ i, ‖b i‖^2) := hf.2.2 b
  have hm : Function.Injective (fun n : ℕ => ε*n) := fun _ _ heq => by
    have hp := mul_left_cancel₀ hε heq
    exact_mod_cast hp
  have hq := (lineEnergy_total hF S _ hm hh).trans hM
  have hfactor : 4 / ((N:ℝ) * h) = 16 * Real.pi / (d * Real.exp (-8)) * (J/N) := by
    unfold h
    field_simp
    ring
  rw [hmass,hfactor] at hq
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 16),
    mul_assoc]
  refine le_trans ?_ (mul_le_mul' le_rfl hq)
  rw [mul_sum,ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  apply sum_le_sum
  intro n hn
  have hn' : 0 < n := by exact_mod_cast hJ.trans (hS.2 n hn).1
  refine logBox_one_mode hf.1 he hd hK hw hw₁ b hn' ?_
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left (hS.2 n hn).2 Real.pi_pos.le]

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R5SpecWhittaker

-/
section
open Filter MeasureTheory Set
open scoped Topology
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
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

open Complex
private theorem cosh_ge_tangent_slope {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.cosh a + a * (b - a) ≤ Real.cosh b := by
  let F (y : ℝ) := Real.cosh y - a * y
  have hF (y : ℝ) : HasDerivAt F (Real.sinh y - a) y := by
    convert (Real.hasDerivAt_cosh y).sub ((hasDerivAt_id y).const_mul a) using 1
    · rfl
    · simp
  have hm : MonotoneOn F (Ici a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici a)
    · exact fun x _ => (hF x).continuousAt.continuousWithinAt
    · exact fun x _ => (hF x).differentiableAt.differentiableWithinAt
    · intro x hx
      have hax : a ≤ x := interior_subset hx
      rw [(hF x).deriv]
      exact sub_nonneg.mpr (hax.trans (Real.self_le_sinh_iff.mpr (ha.trans hax)))
  have h := hm (mem_Ici.mpr (le_refl a)) (mem_Ici.mpr hab) hab
  dsimp only [F] at h
  nlinarith

private theorem cosh_mono_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.cosh a ≤ Real.cosh b :=
  (le_add_of_nonneg_right (mul_nonneg ha (sub_nonneg.mpr hab))).trans (cosh_ge_tangent_slope ha hab)

 
 
theorem maassBesselKDerivative_zero_compact_lower {T t x : ℝ} (hT : 0 ≤ T) (ht : |t| ≤ T)
    (hx : 8 * (1 + T) ^ 2 ≤ x) :
    let l := 1 / (2 * (1 + T))
    (l / 4) * Real.exp (-x * Real.cosh l) ≤ maassBesselKDerivative t 0 x := by
  let l := 1 / (2 * (1 + T))
  have hl : 0 < l := by unfold l; positivity
  have hx₀ : 0 < x := (show 0 < 8 * (1 + T) ^ 2 by positivity).trans_le hx
  let F (u : ℝ) := Real.exp (-x * Real.cosh u) * Real.cos (t * u)
  let B := Real.exp (-x * Real.cosh l)
  have hB : 0 < B := Real.exp_pos _
  have hExp : Integrable (fun u : ℝ => Real.exp (-x * Real.cosh u)) := by
    simpa only [pow_zero, one_mul] using integrable_cosh_pow_exp_neg_mul_cosh 0 hx₀
  have hF : Integrable F := by
    refine hExp.mono' (by unfold F; fun_prop) ?_
    filter_upwards with u
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)
  have hCos (u : ℝ) (hu : u ∈ Icc 0 (2 * l)) : (1 / 2 : ℝ) ≤ Real.cos (t * u) := by
    have hL : T * (2 * l) ≤ 1 := by
      dsimp only [l]
      calc
        _ = T / (1 + T) := by field_simp [show 1 + T ≠ 0 by positivity]
        _ ≤ _ := (div_le_one (by positivity)).mpr (by linarith)
    have habs : |t * u| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hu.1]
      exact (mul_le_mul ht hu.2 hu.1 hT).trans hL
    have hSq : (t * u) ^ 2 ≤ 1 := by
      rw [← sq_abs (t * u)]
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    exact (show (1 / 2 : ℝ) ≤ 1 - (t * u) ^ 2 / 2 by linarith).trans Real.one_sub_sq_div_two_le_cos
  have hFirst : (l / 2) * B ≤ ∫ u in Ioc (0 : ℝ) l, F u := by
    have hI : IntegrableOn (fun _ : ℝ => (1 / 2 : ℝ) * B) (Ioc 0 l) :=
      continuous_const.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
    have hComp (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) l) : (1 / 2 : ℝ) * B ≤ F u := by
      have hCos' := hCos u ⟨hu.1.le, hu.2.trans (by linarith)⟩
      have hB' : B ≤ Real.exp (-x * Real.cosh u) := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (cosh_mono_nonneg hu.1.le hu.2) (by linarith))
      exact (mul_le_mul hCos' hB' hB.le (by linarith)).trans_eq (mul_comm _ _)
    refine le_trans ?_ (setIntegral_mono_on hI hF.integrableOn measurableSet_Ioc hComp)
    rw [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hl.le]
    exact le_of_eq (by ring)
  have hMiddle : 0 ≤ ∫ u in Ioc l (2 * l), F u := by
    apply setIntegral_nonneg measurableSet_Ioc
    intro u hu
    have hCos' := hCos u ⟨hl.le.trans hu.1.le, hu.2⟩
    exact mul_nonneg (Real.exp_nonneg _) (by linarith)
  let p := x * (2 * l)
  let M (u : ℝ) := B * Real.exp (p * (2 * l)) * Real.exp (-p * u)
  have hp : 0 < p := by unfold p; positivity
  have hM : IntegrableOn M (Ioi (2 * l)) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hp) (2 * l)).const_mul _
  have hMP (u : ℝ) : M u = B * Real.exp (-p * (u - 2 * l)) := by
    dsimp only [M]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hMI : (∫ u in Ioi (2 * l), M u) = B / p := by
    dsimp only [M]
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hp), neg_div_neg_eq,
      show -p * (2 * l) = -(p * (2 * l)) by ring, mul_assoc, ← mul_div_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_div, div_eq_mul_inv]
  have hTail : -(B / p) ≤ ∫ u in Ioi (2 * l), F u := by
    rw [← hMI, ← integral_neg]
    refine setIntegral_mono_on hM.neg hF.integrableOn measurableSet_Ioi (fun u hu => ?_)
    have hu' : 2 * l < u := hu
    have hCosh : Real.cosh l + (2 * l) * (u - 2 * l) ≤ Real.cosh u := by
      have h₀ := cosh_mono_nonneg hl.le (show l ≤ 2 * l by linarith)
      exact (add_le_add h₀ le_rfl).trans (cosh_ge_tangent_slope (by positivity) hu'.le)
    have hE : Real.exp (-x * Real.cosh u) ≤ M u := by
      rw [hMP, show B = Real.exp (-x * Real.cosh l) from rfl, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonpos_left hCosh (neg_nonpos.mpr hx₀.le)
      dsimp only [p]
      nlinarith only [hh]
    change -M u ≤ F u
    refine (neg_le_neg hE).trans ?_
    dsimp only [F]
    simpa only [mul_neg_one] using
      mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (t * u)) (Real.exp_nonneg (-x * Real.cosh u))
  have hU : Ioc (0 : ℝ) (2 * l) ∪ Ioi (2 * l) = Ioi 0 := by
    ext u
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (h | h)
      · exact h.1
      · linarith
    · intro h
      exact (le_or_gt u (2 * l)).elim (fun hu => Or.inl ⟨h, hu⟩) Or.inr
  have hU' : Ioc (0 : ℝ) l ∪ Ioc l (2 * l) = Ioc 0 (2 * l) := by
    ext u
    simp only [mem_union, mem_Ioc]
    constructor
    · rintro (h | h)
      · exact ⟨h.1, by linarith [h.2]⟩
      · exact ⟨hl.trans h.1, h.2⟩
    · intro h
      exact (le_or_gt u l).elim (fun hu => Or.inl ⟨h.1, hu⟩) (fun hu => Or.inr ⟨hu, h.2⟩)
  have hDisj₁ : Disjoint (Ioc (0 : ℝ) (2 * l)) (Ioi (2 * l)) :=
    Set.disjoint_left.mpr (fun _ h₁ h₂ => (not_lt_of_ge h₁.2) h₂)
  have hDisj₂ : Disjoint (Ioc (0 : ℝ) l) (Ioc l (2 * l)) :=
    Set.disjoint_left.mpr (fun _ h₁ h₂ => (not_lt_of_ge h₁.2) h₂.1)
  have hpL : B / p ≤ (l / 4) * B := by
    have hxL : 2 ≤ x * l ^ 2 := by
      have h := mul_le_mul_of_nonneg_right hx (sq_nonneg l)
      have he : (8 * (1 + T) ^ 2) * l ^ 2 = 2 := by
        dsimp only [l]
        field_simp [show 1 + T ≠ 0 by positivity]
        ring
      rwa [he] at h
    apply (div_le_iff₀ hp).mpr
    calc
      _ ≤ (x * l ^ 2 / 2) * B := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (show 1 ≤ x * l ^ 2 / 2 by linarith) hB.le
      _ = _ := by dsimp only [p]; ring
  dsimp only
  unfold maassBesselKDerivative
  simp only [pow_zero, one_mul]
  change (l / 4) * B ≤ ∫ u in Ioi (0 : ℝ), F u
  rw [← hU, setIntegral_union hDisj₁ measurableSet_Ioi hF.integrableOn hF.integrableOn,
    ← hU', setIntegral_union hDisj₂ measurableSet_Ioc hF.integrableOn hF.integrableOn]
  linarith

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R5SpecLow

-/
section
open Finset MeasureTheory
open scoped UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

def exceptionalK (σ x : ℝ) : ℝ :=
  Real.sqrt (Real.cos (Real.pi*σ)) * realOrderBesselKDerivative σ 0 x

def ordinaryK (t x : ℝ) : ℝ :=
  Real.sqrt (Real.cosh (Real.pi*t)) * maassBesselKDerivative t 0 x

def exceptionalMinimum : ℝ := Real.exp (-(Real.exp 1))/4

theorem exceptionalMinimum_pos : 0 < exceptionalMinimum := by
  unfold exceptionalMinimum
  positivity

theorem exceptionalK_lower {σ : ℝ} (hσ : 0 ≤ σ) (hl : σ ≤ 1/3) {x : ℝ}
    (hx : x ∈ Set.Ioc (1/2:ℝ) (2*(1/2))) : exceptionalMinimum ≤ exceptionalK σ x := by
  have hcos : 1/2 ≤ Real.cos (Real.pi*σ) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      (by linarith [mul_le_mul_of_nonneg_left hl Real.pi_pos.le])
  have hs : 1/2 ≤ Real.sqrt (Real.cos (Real.pi*σ)) := by
    have h := Real.sq_sqrt (by linarith : 0 ≤ Real.cos (Real.pi*σ))
    nlinarith [Real.sqrt_nonneg (Real.cos (Real.pi*σ))]
  have hx₀ : 0 < x := by linarith [hx.1]
  have hx₁ : x ≤ 1 := by linarith [hx.2]
  have hk := realOrderBesselK_lower_rpow hσ (by linarith) le_rfl hx₀ hx₁
  have hp := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx₀ hx₁ (neg_nonpos.mpr hσ)
  have hc := (le_mul_of_one_le_right (by positivity) hp).trans hk
  rw [one_mul] at hc
  unfold exceptionalK exceptionalMinimum
  refine le_trans (le_of_eq ?_) (mul_le_mul hs hc (by positivity) (Real.sqrt_nonneg _))
  ring

def compactStart (D : ℝ) := 8 * (1+D)^2

def compactMinimum (D : ℝ) :=
  let l := 1 / (2 * (1+D))
  (l/4) * Real.exp (-(2*compactStart D)*Real.cosh l)

theorem compactStart_pos {D : ℝ} (hD : 0 ≤ D) : 0 < compactStart D := by
  unfold compactStart
  positivity

theorem compactMinimum_pos {D : ℝ} (hD : 0 ≤ D) : 0 < compactMinimum D := by
  dsimp [compactMinimum]
  positivity

theorem ordinaryK_lower {D t : ℝ} (hD : 0 ≤ D) (ht : |t| ≤ D) {x : ℝ}
    (hx : x ∈ Set.Ioc (compactStart D) (2 * compactStart D)) :
    compactMinimum D ≤ ordinaryK t x := by
  have hk := maassBesselKDerivative_zero_compact_lower hD ht hx.1.le
  have hc : compactMinimum D ≤ maassBesselKDerivative t 0 x := by
    refine le_trans ?_ hk
    dsimp only [compactMinimum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hx.2) (Real.cosh_pos _).le)
  have hs := Real.sqrt_le_sqrt (Real.one_le_cosh (Real.pi*t))
  rw [Real.sqrt_one] at hs
  exact hc.trans (le_mul_of_one_le_left ((compactMinimum_pos hD).le.trans hc) hs)

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

theorem exceptional_spectralSieve {N : ℕ} [NeZero N] {f : ι → ℍ → ℂ}
    (hf : maassFamily N f) {B : Ω → ℕ → ℂ} (e : ι → Ω)
    {ε : ℤ} (hε : ε ≠ 0) {σ : ι → ℝ}
    (hs : ∀ i, 0 ≤ σ i ∧ σ i ≤ 1/3)
    (he : ∀ i, whittakerTable (f i) ε (B (e i)) (exceptionalK (σ i))) (X : ℝ) :
    spectralSieve (maassBand e) B (probeCost (1/2) exceptionalMinimum) 1 N X :=
  maassBand_spectralSieve hf e hε he (by norm_num) exceptionalMinimum_pos
    (fun i _ hx => exceptionalK_lower (hs i).1 (hs i).2 hx) X

theorem compact_spectralSieve {N : ℕ} [NeZero N] {f : ι → ℍ → ℂ}
    (hf : maassFamily N f) {B : Ω → ℕ → ℂ} (e : ι → Ω)
    {ε : ℤ} (hε : ε ≠ 0) {t : ι → ℝ} {D : ℝ} (hD : 0 ≤ D) (ht : ∀ i, |t i| ≤ D)
    (he : ∀ i, whittakerTable (f i) ε (B (e i)) (ordinaryK (t i))) (X : ℝ) :
    spectralSieve (maassBand e) B (probeCost (compactStart D) (compactMinimum D)) 1 N X :=
  maassBand_spectralSieve hf e hε he (compactStart_pos hD) (compactMinimum_pos hD)
    (fun i _ hx => ordinaryK_lower hD (ht i) hx) X

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R5SpecContour

-/
section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
noncomputable section

theorem integral_horizontal_strip_eq (f : ℂ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hf : DifferentiableOn ℂ f {z : ℂ | z.im ∈ Icc 0 A})
    (hint₀ : Integrable (fun x : ℝ => f x))
    (hintA : Integrable (fun x : ℝ => f ((x : ℂ) + (A : ℂ) * I))) (g : ℝ → ℝ)
    (hbound : ∀ x y : ℝ, y ∈ Icc 0 A → ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ g x)
    (hpos : Tendsto g atTop (𝓝 0)) (hneg : Tendsto g atBot (𝓝 0)) :
    (∫ x : ℝ, f x) = ∫ x : ℝ, f ((x : ℂ) + (A : ℂ) * I) := by
  let V (x : ℝ) := ∫ y : ℝ in (0 : ℝ)..A, f ((x : ℂ) + (y : ℂ) * I)
  have hV (x : ℝ) : ‖V x‖ ≤ A * g x := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := A) (C := g x)
      (f := fun y : ℝ => f ((x : ℂ) + (y : ℂ) * I))
      (fun y hy => hbound x y (by simpa only [uIcc_of_le hA] using uIoc_subset_uIcc hy))
    simpa [V, abs_of_nonneg hA, mul_comm] using h
  have hVpos : Tendsto V atTop (𝓝 0) :=
    squeeze_zero_norm (fun x => hV x) (by simpa using hpos.const_mul A)
  have hVneg : Tendsto (fun x : ℝ => V (-x)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun x => hV (-x)) (by simpa using (hneg.comp tendsto_neg_atTop_atBot).const_mul A)
  let line₀ (R : ℝ) := ∫ x : ℝ in -R..R, f x
  let lineA (R : ℝ) := ∫ x : ℝ in -R..R, f ((x : ℂ) + (A : ℂ) * I)
  have hrect (R : ℝ) : line₀ R - lineA R + I * V R - I * V (-R) = 0 := by
    have hr := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨-R, 0⟩ ⟨R, A⟩
      (hf.mono fun z hz => by
        change z.im ∈ Icc 0 A
        have him : z.im ∈ uIcc 0 A := hz.2
        simpa only [uIcc_of_le hA] using him)
    simpa [line₀, lineA, V, smul_eq_mul] using hr
  have hlim₀ := intervalIntegral_tendsto_integral hint₀ tendsto_neg_atTop_atBot tendsto_id
  have hlimA := intervalIntegral_tendsto_integral hintA tendsto_neg_atTop_atBot tendsto_id
  have hlim : Tendsto (fun R : ℝ => line₀ R - lineA R + I * V R - I * V (-R)) atTop
      (𝓝 ((∫ x : ℝ, f x) - (∫ x : ℝ, f ((x : ℂ) + (A : ℂ) * I)))) := by
    simpa only [line₀, lineA, id_eq, mul_zero, add_zero, sub_zero] using
      (((hlim₀.sub hlimA).add (hVpos.const_mul I)).sub (hVneg.const_mul I))
  have hlim' : Tendsto (fun R : ℝ => line₀ R - lineA R + I * V R - I * V (-R)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr (fun R => (hrect R).symm)
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim hlim')

theorem norm_Gamma_one_add_im_sq {t : ℝ} (ht : 0 < t) :
    ‖Gamma (1 + (t : ℂ) * I)‖ ^ 2 = (Real.pi * t) / Real.sinh (Real.pi * t) := by
  have hpt : 0 < Real.pi * t := mul_pos Real.pi_pos ht
  have hs : (↑(Real.sinh (Real.pi * t)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sinh_pos_iff.mpr hpt).ne'
  let u := (t : ℂ) * I
  have hu : u ≠ 0 := mul_ne_zero (by exact_mod_cast ht.ne') I_ne_zero
  have hconj : starRingEnd ℂ (1 + u) = 1 - u := by simp [u, sub_eq_add_neg]
  apply ofReal_injective
  push_cast
  calc
    _ = Gamma (1 + u) * starRingEnd ℂ (Gamma (1 + u)) := (RCLike.mul_conj _).symm
    _ = u * (↑Real.pi / sin (↑Real.pi * u)) := by
      rw [← Gamma_conj, hconj, add_comm (1 : ℂ), Gamma_add_one _ hu, mul_assoc, Gamma_mul_Gamma_one_sub]
    _ = _ := by
      rw [show ↑Real.pi * u = ((Real.pi * t : ℝ) : ℂ) * I by simp [u, mul_assoc],
        sin_mul_I, ← ofReal_sinh]
      dsimp [u]
      field_simp [hs, I_ne_zero]
      rw [mul_comm (t : ℂ) (Real.pi : ℂ), ← ofReal_mul Real.pi t, ← ofReal_sinh (Real.pi * t)]
      field_simp [hs]

  
def eisensteinBesselK (z : ℂ) (x : ℝ) : ℂ :=
  (1 / 2 : ℂ) * ∫ u : ℝ, Complex.exp (z * (u : ℂ) - (x * Real.cosh u : ℝ))
theorem eisensteinBesselK_neg_order (z : ℂ) (x : ℝ) : eisensteinBesselK (-z) x = eisensteinBesselK z x := by
  let F (u : ℝ) := Complex.exp (z * (u : ℂ) - (x * Real.cosh u : ℝ))
  have hF (u : ℝ) : Complex.exp ((-z) * (u : ℂ) - (x * Real.cosh u : ℝ)) = F (-u) := by
    simp [F, neg_mul, mul_neg]
  have hM : MeasurePreserving (fun u : ℝ => -u) volume volume := ⟨measurable_neg, Measure.map_neg_eq_self _⟩
  have hEmb : MeasurableEmbedding (fun u : ℝ => -u) := (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  unfold eisensteinBesselK
  simp_rw [hF]
  exact congrArg ((1 / 2 : ℂ) * ·) (hM.integral_comp hEmb F)

 
 
theorem eisensteinBesselK_imaginary (r : ℝ) {x : ℝ} (hx : 0 < x) :
    eisensteinBesselK ((r : ℂ) * I) x = (maassBesselKDerivative r 0 x : ℂ) := by
  let g (u : ℝ) := Complex.exp ((r : ℂ) * I * (u : ℂ) - (x * Real.cosh u : ℝ))
  have hNorm (u : ℝ) : ‖g u‖ = Real.exp (-x * Real.cosh u) := by
    simp [g, Complex.norm_exp, Complex.mul_re, Complex.mul_im, Complex.sub_re, neg_mul]
  have hExp : Integrable (fun u : ℝ => Real.exp (-x * Real.cosh u)) := by
    simpa using integrable_cosh_pow_exp_neg_mul_cosh 0 hx
  have hgMeas : Measurable g := by unfold g; fun_prop
  have hg : Integrable g := by
    refine hExp.mono' hgMeas.aestronglyMeasurable ?_
    filter_upwards with u using (hNorm u).le
  have hgneg : Integrable (fun u : ℝ => g (-u)) := by
    refine hExp.mono' (hgMeas.comp measurable_neg).aestronglyMeasurable ?_
    filter_upwards with u
    rw [hNorm, Real.cosh_neg]
  have hReflect : (∫ u in Iic (0 : ℝ), g u) = ∫ u in Ioi (0 : ℝ), g (-u) := by
    simp
  have hForm (u : ℝ) : g u = (Real.exp (-x * Real.cosh u) : ℂ) *
      (Complex.cos ((r * u : ℝ) : ℂ) + Complex.sin ((r * u : ℝ) : ℂ) * I) := by
    dsimp only [g]
    rw [show (r : ℂ) * I * (u : ℂ) - (x * Real.cosh u : ℝ) =
      ((-x * Real.cosh u : ℝ) : ℂ) + ((r * u : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp]
  have hPair (u : ℝ) : g u + g (-u) = (2 : ℂ) *
      ((Real.exp (-x * Real.cosh u) * Real.cos (r * u) : ℝ) : ℂ) := by
    rw [hForm, hForm, Real.cosh_neg, mul_neg, Complex.ofReal_neg, Complex.cos_neg,
      Complex.sin_neg]
    push_cast
    ring
  change (1 / 2 : ℂ) * (∫ u, g u) = _
  rw [← integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hg, compl_Ioi, hReflect,
    ← integral_add hg.integrableOn hgneg.integrableOn]
  simp_rw [hPair, integral_const_mul]
  let f (u : ℝ) : ℝ := Real.exp (-x * Real.cosh u) * Real.cos (r * u)
  change (1 / 2 : ℂ) * (2 * ∫ u : ℝ in Ioi 0, (f u : ℂ)) = _
  have hReal : (∫ u : ℝ in Ioi 0, (f u : ℂ)) = Complex.ofReal (∫ u : ℝ in Ioi 0, f u) :=
    integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioi (0 : ℝ))) (f := f)
  rw [hReal]
  simp only [maassBesselKDerivative, pow_zero, one_mul, neg_mul, f]
  ring
  
def ordinaryPoincareTransform (t : ℝ) (F : ℝ → ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), F u * eisensteinBesselK ((t : ℂ) * I) u / (u : ℂ)

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
end

/- Source module R5SpecSmall

-/
section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
noncomputable section

private def kEdge (a : ℝ) (w : ℂ) : ℂ := Complex.exp (-(a : ℂ) * Complex.exp w)

private def kEdgeDensity (a : ℝ) (w : ℂ) : ℂ := (a : ℂ) * Complex.exp w * kEdge a w

private def kEdgeSum (a : ℝ) (w : ℂ) : ℂ := kEdge a w + kEdge a (-w) - 1

  
def kBesselSmallRemainder (a : ℝ) (w : ℂ) : ℂ := (kEdge a w - 1) * (kEdge a (-w) - 1)

private def kFourierPhase (t : ℝ) (w : ℂ) : ℂ := Complex.exp ((t : ℂ) * I * w)

private def horizontal (u θ : ℝ) : ℂ := (u : ℂ) + (θ : ℂ) * I

private theorem horizontal_neg (u θ : ℝ) : -(horizontal u θ) = horizontal (-u) (-θ) := by
  unfold horizontal
  push_cast
  ring

private theorem horizontal_zero (u : ℝ) : horizontal u 0 = (u : ℂ) := by simp [horizontal]

private theorem norm_kFourierPhase_horizontal (t u θ : ℝ) :
    ‖kFourierPhase t (horizontal u θ)‖ = Real.exp (-t * θ) := by
  rw [kFourierPhase, Complex.norm_exp]
  simp [horizontal, Complex.mul_re, Complex.mul_im]

private theorem re_exp_horizontal (u θ : ℝ) :
    (Complex.exp (horizontal u θ)).re = Real.exp u * Real.cos θ := by
  rw [horizontal, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero]

private theorem norm_kEdge_horizontal (a u θ : ℝ) :
    ‖kEdge a (horizontal u θ)‖ = Real.exp (-a * Real.exp u * Real.cos θ) := by
  rw [kEdge, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
    Complex.ofReal_im, neg_zero, zero_mul, sub_zero, re_exp_horizontal]
  ring_nf

  
theorem norm_cexp_sub_one_of_re_nonpos {z : ℂ} (hz : z.re ≤ 0) :
    ‖Complex.exp z - 1‖ ≤ ‖z‖ := by
  let F (u : ℝ) := Complex.exp ((u : ℂ) * z)
  let F' (u : ℝ) := F u * z
  have hD (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt F (F' u) (Icc 0 1) u := by
    have h := ((hasDerivAt_id (u : ℂ)).mul_const z).cexp.comp_ofReal
    simpa only [id_eq, one_mul, F, F'] using h.hasDerivWithinAt
  have hB (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) : ‖F' u‖ ≤ ‖z‖ := by
    have hE : ‖F u‖ ≤ 1 := by
      dsimp only [F]
      rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hu.1 hz)
    dsimp only [F']
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hE
  simpa [F] using norm_image_sub_le_of_norm_deriv_le_segment' hD hB 1 (by norm_num : (1 : ℝ) ∈ Icc 0 1)

private theorem norm_kEdge_sub_one_le {a θ : ℝ} (ha : 0 ≤ a) (hθ : 0 ≤ Real.cos θ) (u : ℝ) :
    ‖kEdge a (horizontal u θ) - 1‖ ≤ a * Real.exp u := by
  have hz : (-(a : ℂ) * Complex.exp (horizontal u θ)).re ≤ 0 := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
      neg_zero, zero_mul, sub_zero, re_exp_horizontal]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (by positivity)
  refine (norm_cexp_sub_one_of_re_nonpos hz).trans_eq ?_
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha, Complex.norm_exp]
  simp [horizontal, Complex.mul_re]

private theorem norm_kEdge_sub_one_le_two {a θ : ℝ} (ha : 0 ≤ a) (hθ : 0 ≤ Real.cos θ) (u : ℝ) :
    ‖kEdge a (horizontal u θ) - 1‖ ≤ 2 := by
  have h := Real.exp_le_one_iff.mpr (show -a * Real.exp u * Real.cos θ ≤ 0 by
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha)
      (Real.exp_nonneg _)) hθ)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_kEdge_horizontal, norm_one]
  linarith

private theorem norm_kBesselSmallRemainder_horizontal {a θ : ℝ}
    (ha : 0 ≤ a) (hθ : 0 ≤ Real.cos θ) (u : ℝ) :
    ‖kBesselSmallRemainder a (horizontal u θ)‖ ≤ (2 * a) * Real.exp (-|u|) := by
  have hθ' : 0 ≤ Real.cos (-θ) := by rwa [Real.cos_neg]
  rw [kBesselSmallRemainder, horizontal_neg, norm_mul]
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu, mul_assoc]
    exact mul_le_mul (norm_kEdge_sub_one_le_two ha hθ u) (norm_kEdge_sub_one_le ha hθ' (-u))
      (norm_nonneg _) (by norm_num)
  · rw [abs_of_neg (lt_of_not_ge hu), neg_neg]
    refine (mul_le_mul (norm_kEdge_sub_one_le ha hθ u) (norm_kEdge_sub_one_le_two ha hθ' (-u))
      (norm_nonneg _) (by positivity)).trans_eq (by ring)

private theorem integrable_exp_neg_abs : Integrable (fun u : ℝ => Real.exp (-|u|)) := by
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

private theorem integrable_kRemainder_phase {a θ : ℝ} (ha : 0 ≤ a) (hθ : 0 ≤ Real.cos θ) (t : ℝ) :
    Integrable (fun u : ℝ => kBesselSmallRemainder a (horizontal u θ) * kFourierPhase t (horizontal u θ)) := by
  apply ((integrable_exp_neg_abs.const_mul (2 * a)).mul_const (Real.exp (-t * θ))).mono'
  · unfold kBesselSmallRemainder kEdge kFourierPhase horizontal
    fun_prop
  · filter_upwards with u
    rw [norm_mul, norm_kFourierPhase_horizontal]
    exact mul_le_mul_of_nonneg_right (norm_kBesselSmallRemainder_horizontal ha hθ u) (Real.exp_nonneg _)

private theorem hasDerivAt_kEdge (a : ℝ) (w : ℂ) :
    HasDerivAt (kEdge a) (-kEdgeDensity a w) w := by
  convert ((Complex.hasDerivAt_exp w).const_mul (-(a : ℂ))).cexp using 1
  · rfl
  · unfold kEdgeDensity kEdge
    ring

private theorem hasDerivAt_kEdgeSum (a : ℝ) (w : ℂ) :
    HasDerivAt (kEdgeSum a) (-kEdgeDensity a w + kEdgeDensity a (-w)) w := by
  have h := (hasDerivAt_kEdge a (-w)).comp w ((hasDerivAt_id w).neg)
  convert ((hasDerivAt_kEdge a w).add h).sub_const 1 using 1
  · rfl
  · simp

private theorem hasDerivAt_kFourierPhase (t : ℝ) (w : ℂ) :
    HasDerivAt (kFourierPhase t) (kFourierPhase t w * ((t : ℂ) * I)) w := by
  exact (by simpa only [id_eq, mul_one] using ((hasDerivAt_id w).const_mul ((t : ℂ) * I)).cexp :
    HasDerivAt (fun z => Complex.exp ((t : ℂ) * I * z)) _ w)

private theorem integral_eq_zero_of_hasDerivAt_tendsto_zero {F H : ℝ → ℂ}
    (hF : ∀ u, HasDerivAt F (H u) u) (hH : Integrable H)
    (htop : Tendsto F atTop (𝓝 0)) (hbot : Tendsto F atBot (𝓝 0)) :
    (∫ u, H u) = 0 := by
  have hi := intervalIntegral_tendsto_integral hH tendsto_neg_atTop_atBot
    (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
  have he (u : ℝ) : (∫ v in -u..u, H v) = F u - F (-u) := by
    have he' : deriv F = H := funext fun v => (hF v).deriv
    rw [← he']
    exact intervalIntegral.integral_deriv_eq_sub (fun v _ => (hF v).differentiableAt)
      (by rw [he']; exact hH.intervalIntegrable)
  have hf := htop.sub (hbot.comp tendsto_neg_atTop_atBot)
  have hf' : Tendsto (fun u : ℝ => ∫ v in -u..u, H v) atTop (𝓝 0) := by
    simpa only [he, Function.comp_def, sub_zero] using hf
  exact tendsto_nhds_unique hi hf'

set_option maxHeartbeats 600000 in
private theorem kEdgeDensity_fourier {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Integrable (fun u : ℝ => kEdgeDensity a (u : ℂ) * kFourierPhase t (u : ℂ)) ∧
      (∫ u : ℝ, kEdgeDensity a (u : ℂ) * kFourierPhase t (u : ℂ)) =
        (a : ℂ) ^ (-((t : ℂ) * I)) * Complex.Gamma ((t : ℂ) * I + 1) := by
  let w : ℂ := (t : ℂ) * I
  let f (v : ℝ) : ℂ := (v : ℂ) ^ w * Complex.exp (-(a : ℂ) * (v : ℂ))
  have hw : w.re = 0 := by simp [w, Complex.mul_re]
  have hFI : IntegrableOn f (Ioi 0) := by
    have hM := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (p := 1) (b := a)
      (by norm_num) (by norm_num) ha
    simp only [Real.rpow_zero, Real.rpow_one, one_mul] at hM
    refine hM.mono' ?_ ?_
    · unfold f
      fun_prop
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with u hu
      have hu₀ : 0 < u := hu
      dsimp only [f]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu₀, hw, Real.rpow_zero, one_mul, Complex.norm_exp]
      simp [Complex.mul_re]
  have hSub (u : ℝ) : kEdgeDensity a (u : ℂ) * kFourierPhase t (u : ℂ) =
      (a : ℂ) * (Real.exp u • f (Real.exp u)) := by
    have he : ((Real.exp u : ℝ) : ℂ) ^ w = Complex.exp (w * (u : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
        ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, mul_comm]
    dsimp only [f, kEdgeDensity, kEdge, kFourierPhase]
    rw [Complex.real_smul, he, Complex.ofReal_exp]
    change _ = (a : ℂ) * (Complex.exp (u : ℂ) * (Complex.exp (w * (u : ℂ)) *
      Complex.exp (-(a : ℂ) * Complex.exp (u : ℂ))))
    dsimp only [w]
    ring
  refine ⟨?_, ?_⟩
  · simp_rw [hSub]
    exact ((integrable_comp_exp f).mpr hFI).const_mul (a : ℂ)
  · simp_rw [hSub, integral_const_mul, integral_comp_exp]
    have hi := integral_cpow_mul_exp_neg_mul_Ioi (a := w + 1)
      (by rw [Complex.add_re, hw, Complex.one_re, zero_add]; norm_num) ha
    rw [add_sub_cancel_right] at hi
    change (a : ℂ) * (∫ v in Ioi (0 : ℝ), f v) = (a : ℂ) ^ (-w) * Complex.Gamma (w + 1)
    simp only [f, neg_mul]
    rw [hi]
    rw [one_div, Complex.inv_cpow_ofReal_nonneg ha.le, ← Complex.cpow_neg]
    rw [show -(w + 1) = -w + -1 by ring,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ha.ne'), Complex.cpow_neg_one]
    field_simp [Complex.ofReal_ne_zero.mpr ha.ne']

private theorem measurePreserving_real_neg : MeasurePreserving (fun u : ℝ => -u) volume volume :=
  ⟨measurable_neg, Measure.map_neg_eq_self _⟩

private theorem measurableEmbedding_real_neg : MeasurableEmbedding (fun u : ℝ => -u) :=
  (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding

private theorem integrable_real_reflection {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (fun u : ℝ => f (-u)) :=
  (measurePreserving_real_neg.integrable_comp_emb measurableEmbedding_real_neg).mpr hf

private theorem integral_real_reflection (f : ℝ → ℂ) :
    (∫ u : ℝ, f (-u)) = ∫ u : ℝ, f u :=
  measurePreserving_real_neg.integral_comp measurableEmbedding_real_neg f

private theorem kEdgeDensity_fourier_reflected {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Integrable (fun u : ℝ => kEdgeDensity a (-(u : ℂ)) * kFourierPhase t (u : ℂ)) ∧
      (∫ u : ℝ, kEdgeDensity a (-(u : ℂ)) * kFourierPhase t (u : ℂ)) =
        (a : ℂ) ^ ((t : ℂ) * I) * Complex.Gamma (-((t : ℂ) * I) + 1) := by
  let f (u : ℝ) := kEdgeDensity a (u : ℂ) * kFourierPhase (-t) (u : ℂ)
  have hf (u : ℝ) : kEdgeDensity a (-(u : ℂ)) * kFourierPhase t (u : ℂ) = f (-u) := by
    simp [f, kFourierPhase]
  have h := kEdgeDensity_fourier ha (-t)
  have hI : Integrable f := h.1
  have he : (fun u : ℝ => kEdgeDensity a (-(u : ℂ)) * kFourierPhase t (u : ℂ)) =
      fun u : ℝ => f (-u) := funext hf
  rw [he]
  refine ⟨integrable_real_reflection hI, ?_⟩
  exact (integral_real_reflection f).trans
    (by simpa only [f, Complex.ofReal_neg, neg_mul, neg_neg] using h.2)

private theorem kEdge_product {a : ℝ} (u : ℝ) :
    kEdge a (u : ℂ) * kEdge a (-(u : ℂ)) = (Real.exp (-(2 * a) * Real.cosh u) : ℂ) := by
  simp only [kEdge, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Real.cosh_eq]
  congr 1
  rw [← Real.exp_add]
  congr 1
  ring

private theorem kEdge_sum_add_remainder (a : ℝ) (w : ℂ) :
    kEdgeSum a w + kBesselSmallRemainder a w = kEdge a w * kEdge a (-w) := by
  unfold kEdgeSum kBesselSmallRemainder
  ring

private theorem integrable_kEdgeSum_fourier {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Integrable (fun u : ℝ => kEdgeSum a (u : ℂ) * kFourierPhase t (u : ℂ)) := by
  have hG : Integrable (fun u : ℝ => Real.exp (-(2 * a) * Real.cosh u)) := by
    simpa only [pow_zero, one_mul] using integrable_cosh_pow_exp_neg_mul_cosh 0 (by positivity : 0 < 2 * a)
  have hA : Integrable (fun u : ℝ => (kEdge a (u : ℂ) * kEdge a (-(u : ℂ))) * kFourierPhase t (u : ℂ)) := by
    refine hG.mono' (by unfold kEdge kFourierPhase; fun_prop) ?_
    filter_upwards with u
    have hp : ‖kFourierPhase t (u : ℂ)‖ = 1 := by
      rw [← horizontal_zero u, norm_kFourierPhase_horizontal, mul_zero, Real.exp_zero]
    rw [norm_mul, kEdge_product, hp, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.exp_nonneg _)]
  have hR := integrable_kRemainder_phase (θ := 0) ha.le (by simp) t
  simp only [horizontal_zero] at hR
  convert hA.sub hR using 1
  funext u
  simp only [Pi.sub_apply]
  rw [← kEdge_sum_add_remainder]
  ring

private theorem tendsto_kEdgeSum_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun u : ℝ => kEdgeSum a (u : ℂ)) atTop (𝓝 0) := by
  have hA : Tendsto (fun u : ℝ => Real.exp (-a * Real.exp u)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos ha)).mpr Real.tendsto_exp_atTop)
  have hExp : Tendsto (fun u : ℝ => Real.exp (-u)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hAt : ContinuousAt (fun u : ℝ => Real.exp (-a * u)) 0 := by fun_prop
  have hB0 := hAt.tendsto.comp hExp
  have hB : Tendsto (fun u : ℝ => Real.exp (-a * Real.exp (-u))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, mul_zero, Real.exp_zero] using hB0
  have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp hA).add
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hB)
  simpa [kEdgeSum, kEdge, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    Function.comp_def] using h.sub tendsto_const_nhds (b := (1 : ℂ))

private theorem kEdgeSum_fourier {a t : ℝ} (ha : 0 < a) (ht : t ≠ 0) :
    (∫ u : ℝ, kEdgeSum a (u : ℂ) * kFourierPhase t (u : ℂ)) =
      (a : ℂ) ^ (-((t : ℂ) * I)) * Complex.Gamma ((t : ℂ) * I) +
        (a : ℂ) ^ ((t : ℂ) * I) * Complex.Gamma (-((t : ℂ) * I)) := by
  let w : ℂ := (t : ℂ) * I
  let F (u : ℝ) := kEdgeSum a (u : ℂ) * kFourierPhase t (u : ℂ)
  let H (u : ℝ) := -(kEdgeDensity a (u : ℂ) * kFourierPhase t (u : ℂ)) +
    kEdgeDensity a (-(u : ℂ)) * kFourierPhase t (u : ℂ) + w * F u
  have hnz : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
  have hF (u : ℝ) : HasDerivAt F (H u) u := by
    have hD := ((hasDerivAt_kEdgeSum a (u : ℂ)).mul (hasDerivAt_kFourierPhase t (u : ℂ))).comp_ofReal
    convert hD using 1
    dsimp only [H, F, w]
    ring
  have h₁ := kEdgeDensity_fourier ha t
  have h₂ := kEdgeDensity_fourier_reflected ha t
  have h₃ := integrable_kEdgeSum_fourier ha t
  have hH : Integrable H := (h₁.1.neg.add h₂.1).add (h₃.const_mul w)
  have htend (l : Filter ℝ)
      (h : Tendsto (fun u : ℝ => kEdgeSum a (u : ℂ)) l (𝓝 0)) : Tendsto F l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hnorm : Tendsto (fun u : ℝ => ‖kEdgeSum a (u : ℂ)‖) l (𝓝 0) := by
      simpa only [norm_zero] using h.norm
    apply hnorm.congr'
    filter_upwards with u
    have hp : ‖kFourierPhase t (u : ℂ)‖ = 1 := by
      rw [← horizontal_zero u, norm_kFourierPhase_horizontal, mul_zero, Real.exp_zero]
    simp only [F, norm_mul, hp, mul_one]
  have htop := tendsto_kEdgeSum_zero ha
  have hbot : Tendsto (fun u : ℝ => kEdgeSum a (u : ℂ)) atBot (𝓝 0) := by
    refine (htop.comp tendsto_neg_atBot_atTop).congr' ?_
    filter_upwards with u
    simp only [Function.comp_def, kEdgeSum, Complex.ofReal_neg, neg_neg]
    ring
  have hInt := integral_eq_zero_of_hasDerivAt_tendsto_zero hF hH (htend atTop htop) (htend atBot hbot)
  have hI₁ : Integrable (fun u : ℝ => -(kEdgeDensity a (u : ℂ) * kFourierPhase t (u : ℂ))) := h₁.1.neg
  have hI₂ : Integrable (fun u : ℝ => -(kEdgeDensity a (u : ℂ) * kFourierPhase t (u : ℂ)) +
      kEdgeDensity a (-(u : ℂ)) * kFourierPhase t (u : ℂ)) := hI₁.add h₂.1
  have hI₃ : Integrable (fun u => w * F u) := h₃.const_mul w
  dsimp only [H] at hInt
  rw [integral_add hI₂ hI₃, integral_add hI₁ h₂.1, integral_neg, integral_const_mul, h₁.2, h₂.2] at hInt
  change -((a : ℂ) ^ (-w) * Gamma (w + 1)) + (a : ℂ) ^ w * Gamma (-w + 1) + w * (∫ u, F u) = 0 at hInt
  rw [Gamma_add_one w hnz, Gamma_add_one (-w) (neg_ne_zero.mpr hnz)] at hInt
  change (∫ u, F u) = (a : ℂ) ^ (-w) * Gamma w + (a : ℂ) ^ w * Gamma (-w)
  apply mul_left_cancel₀ hnz
  linear_combination hInt

 
 
theorem eisensteinBesselK_imaginary_eq_gamma_pair_add_remainder {a t : ℝ} (ha : 0 < a) (ht : t ≠ 0) :
    eisensteinBesselK ((t : ℂ) * I) (2 * a) =
      (1 / 2 : ℂ) * ((a : ℂ) ^ (-((t : ℂ) * I)) * Gamma ((t : ℂ) * I) +
        (a : ℂ) ^ ((t : ℂ) * I) * Gamma (-((t : ℂ) * I))) +
      (1 / 2 : ℂ) * ∫ u : ℝ, kBesselSmallRemainder a (u : ℂ) * kFourierPhase t (u : ℂ) := by
  have hR := integrable_kRemainder_phase (θ := 0) ha.le (by simp) t
  simp only [horizontal_zero] at hR
  have h (u : ℝ) : Complex.exp ((t : ℂ) * I * (u : ℂ) - (2 * a * Real.cosh u : ℝ)) =
      kEdgeSum a (u : ℂ) * kFourierPhase t (u : ℂ) +
        kBesselSmallRemainder a (u : ℂ) * kFourierPhase t (u : ℂ) := by
    rw [← add_mul, kEdge_sum_add_remainder, kEdge_product, kFourierPhase, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold eisensteinBesselK
  simp_rw [h]
  rw [integral_add (integrable_kEdgeSum_fourier ha t) hR, kEdgeSum_fourier ha ht]
  ring

private def kBesselSmallRemainderDerivative (a : ℝ) (w : ℂ) : ℂ :=
  -kEdgeDensity a w * (kEdge a (-w) - 1) +
    (kEdge a w - 1) * kEdgeDensity a (-w)

private theorem hasDerivAt_kBesselSmallRemainder (a : ℝ) (w : ℂ) :
    HasDerivAt (kBesselSmallRemainder a) (kBesselSmallRemainderDerivative a w) w := by
  have hNeg := (hasDerivAt_kEdge a (-w)).comp w ((hasDerivAt_id w).neg)
  convert ((hasDerivAt_kEdge a w).sub_const 1).mul (hNeg.sub_const 1) using 1
  · rfl
  · simp [kBesselSmallRemainderDerivative, mul_comm]

private theorem norm_kEdgeDensity_horizontal {a : ℝ} (ha : 0 ≤ a) (u θ : ℝ) :
    ‖kEdgeDensity a (horizontal u θ)‖ = a * Real.exp u * Real.exp (-a * Real.exp u * Real.cos θ) := by
  rw [kEdgeDensity, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ha, Complex.norm_exp, norm_kEdge_horizontal]
  simp [horizontal, Complex.mul_re]

private theorem exp_neg_mul_exp_le_inv_sqrt_exp {b : ℝ} (hb : 0 < b) (u : ℝ) :
    Real.exp (-b * Real.exp u) ≤ (Real.sqrt b)⁻¹ * Real.exp (-u / 2) := by
  have hb' : 0 < b * Real.exp u := by positivity
  have h := Real.log_le_sub_one_of_pos hb'
  calc
    _ ≤ Real.exp (-(Real.log (b * Real.exp u)) / 2) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by
      rw [Real.log_mul hb.ne' (Real.exp_pos u).ne', Real.log_exp,
        show -(Real.log b + u) / 2 = -(Real.log b / 2) + -u / 2 by ring, Real.exp_add, Real.exp_neg,
        Real.sqrt_eq_rpow, Real.rpow_def_of_pos hb]
      rw [div_eq_mul_inv]
      norm_num

private theorem norm_kRemainderDerivative_horizontal_of_nonneg {a θ u : ℝ}
    (ha : 0 < a) (hθ : 0 < Real.cos θ) (hu : 0 ≤ u) :
    ‖kBesselSmallRemainderDerivative a (horizontal u θ)‖ ≤
      (a ^ 2 / Real.sqrt (a * Real.cos θ) + 2 * a) * Real.exp (-u / 2) := by
  have hθ' : 0 ≤ Real.cos (-θ) := by rw [Real.cos_neg]; exact hθ.le
  have hb : 0 < a * Real.cos θ := mul_pos ha hθ
  have h₁ : ‖(-kEdgeDensity a (horizontal u θ)) * (kEdge a (horizontal (-u) (-θ)) - 1)‖ ≤
      (a ^ 2 / Real.sqrt (a * Real.cos θ)) * Real.exp (-u / 2) := by
    rw [norm_mul, norm_neg, norm_kEdgeDensity_horizontal ha.le]
    calc
      _ ≤ a * Real.exp u * Real.exp (-a * Real.exp u * Real.cos θ) * (a * Real.exp (-u)) :=
        mul_le_mul_of_nonneg_left (norm_kEdge_sub_one_le ha.le hθ' (-u)) (by positivity)
      _ = a ^ 2 * Real.exp (-(a * Real.cos θ) * Real.exp u) := by
        rw [show -a * Real.exp u * Real.cos θ = -(a * Real.cos θ) * Real.exp u by ring, Real.exp_neg]
        field_simp
      _ ≤ _ := by
        rw [div_eq_mul_inv, mul_assoc]
        exact mul_le_mul_of_nonneg_left (exp_neg_mul_exp_le_inv_sqrt_exp hb u) (sq_nonneg _)
  have h₂ : ‖(kEdge a (horizontal u θ) - 1) * kEdgeDensity a (horizontal (-u) (-θ))‖ ≤
      (2 * a) * Real.exp (-u / 2) := by
    have he : Real.exp (-a * Real.exp (-u) * Real.cos (-θ)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_nonneg _)) hθ'
    rw [norm_mul, norm_kEdgeDensity_horizontal ha.le]
    calc
      _ ≤ (2 : ℝ) * (a * Real.exp (-u) * 1) := mul_le_mul (norm_kEdge_sub_one_le_two ha.le hθ.le u)
        (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity) (by norm_num)
      _ ≤ _ := by
        rw [mul_one, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  rw [kBesselSmallRemainderDerivative, horizontal_neg]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

private theorem norm_kRemainderDerivative_horizontal {a θ : ℝ}
    (ha : 0 < a) (hθ : 0 < Real.cos θ) (u : ℝ) :
    ‖kBesselSmallRemainderDerivative a (horizontal u θ)‖ ≤
      (a ^ 2 / Real.sqrt (a * Real.cos θ) + 2 * a) * Real.exp (-|u| / 2) := by
  by_cases hu : 0 ≤ u
  · simpa only [abs_of_nonneg hu] using norm_kRemainderDerivative_horizontal_of_nonneg ha hθ hu
  · have hNeg : kBesselSmallRemainderDerivative a (-horizontal u θ) =
        - kBesselSmallRemainderDerivative a (horizontal u θ) := by
      simp only [kBesselSmallRemainderDerivative, neg_neg]
      ring
    have h' := norm_kRemainderDerivative_horizontal_of_nonneg (θ := -θ) ha
      (by rwa [Real.cos_neg]) (by linarith : 0 ≤ -u)
    rw [← horizontal_neg, hNeg, norm_neg, Real.cos_neg] at h'
    simpa only [abs_of_neg (lt_of_not_ge hu)] using h'

private theorem tendsto_exp_neg_abs {l : Filter ℝ}
    (hl : Tendsto (fun u : ℝ => |u|) l atTop) :
    Tendsto (fun u : ℝ => Real.exp (-|u|)) l (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hl)

private theorem kRemainder_contour_shift {a t θ : ℝ} (ha : 0 < a) (ht : 0 ≤ t)
    (hθ : 0 ≤ θ) (hθ' : θ < Real.pi / 2) :
    (∫ u : ℝ, kBesselSmallRemainder a (u : ℂ) * kFourierPhase t (u : ℂ)) =
      ∫ u : ℝ, kBesselSmallRemainder a (horizontal u θ) * kFourierPhase t (horizontal u θ) := by
  let F (z : ℂ) := kBesselSmallRemainder a z * kFourierPhase t z
  let G (u : ℝ) := (2 * a) * Real.exp (-|u|)
  have hF : Differentiable ℂ F := by
    unfold F
    exact fun z => ((hasDerivAt_kBesselSmallRemainder a z).mul (hasDerivAt_kFourierPhase t z)).differentiableAt
  have hvCos (v : ℝ) (hv : v ∈ Icc 0 θ) : 0 ≤ Real.cos v :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hv.1, Real.pi_pos], hv.2.trans hθ'.le⟩
  have hMaj (u v : ℝ) (hv : v ∈ Icc (0 : ℝ) θ) : ‖F (horizontal u v)‖ ≤ G u := by
    unfold F
    rw [norm_mul, norm_kFourierPhase_horizontal]
    refine (mul_le_mul_of_nonneg_right (norm_kBesselSmallRemainder_horizontal ha.le (hvCos v hv) u)
      (Real.exp_nonneg _)).trans ?_
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hv.1))
  have hBase := integrable_kRemainder_phase (θ := 0) ha.le (by simp) t
  have hLine := integrable_kRemainder_phase ha.le (hvCos θ ⟨hθ, le_rfl⟩) t
  have hlim {l : Filter ℝ} (hl : Tendsto (fun u : ℝ => |u|) l atTop) : Tendsto G l (𝓝 0) := by
    simpa only [G, mul_zero] using (tendsto_exp_neg_abs hl).const_mul (2 * a)
  exact integral_horizontal_strip_eq F hθ hF.differentiableOn
    (by simpa only [F, horizontal_zero] using hBase) hLine G hMaj
    (hlim tendsto_abs_atTop_atTop) (hlim tendsto_abs_atBot_atTop)

private theorem integrable_exp_half_neg_abs : Integrable (fun u : ℝ => Real.exp (-|u| / 2)) := by
  have h := integrable_exp_neg_abs.comp_mul_left' (show (1 / 2 : ℝ) ≠ 0 by norm_num)
  convert h using 1
  funext u
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1
  ring

set_option maxHeartbeats 800000 in
private theorem norm_kRemainder_shifted_integral_le_of_derivative_bound {a t θ A : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hθ : 0 < Real.cos θ) {g : ℝ → ℝ} (hg : Integrable g)
    (hDg : ∀ u : ℝ, ‖kBesselSmallRemainderDerivative a (horizontal u θ)‖ ≤ A * g u) :
    ‖∫ u : ℝ, kBesselSmallRemainder a (horizontal u θ) * kFourierPhase t (horizontal u θ)‖ ≤
      (∫ u : ℝ, g u) * Real.exp (-t * θ) * A / t := by
  let w : ℂ := (t : ℂ) * I
  let F (u : ℝ) := kBesselSmallRemainder a (horizontal u θ) * kFourierPhase t (horizontal u θ)
  let D (u : ℝ) := kBesselSmallRemainderDerivative a (horizontal u θ) * kFourierPhase t (horizontal u θ)
  let B (u : ℝ) := (A * Real.exp (-t * θ)) * g u
  have hB : Integrable B := hg.const_mul _
  have hPoint (u : ℝ) : ‖D u‖ ≤ B u := by
    dsimp only [D, B]
    rw [norm_mul, norm_kFourierPhase_horizontal]
    exact (mul_le_mul_of_nonneg_right (hDg u)
      (Real.exp_nonneg _)).trans_eq (by ring)
  have hD : Integrable D := hB.mono' (by
    unfold D kBesselSmallRemainderDerivative kEdgeDensity kEdge kFourierPhase horizontal
    fun_prop) (Eventually.of_forall hPoint)
  have hF : Integrable F := integrable_kRemainder_phase ha.le hθ.le t
  have hder (u : ℝ) : HasDerivAt F (D u + w * F u) u := by
    let P (z : ℂ) := kBesselSmallRemainder a z * kFourierPhase t z
    have hP (z : ℂ) : HasDerivAt P
        (kBesselSmallRemainderDerivative a z * kFourierPhase t z + w * P z) z := by
      convert (hasDerivAt_kBesselSmallRemainder a z).mul (hasDerivAt_kFourierPhase t z) using 1
      dsimp only [w, P]
      ring
    have hh : HasDerivAt (fun z : ℂ => z + (θ : ℂ) * I) 1 (u : ℂ) :=
      (hasDerivAt_id (u : ℂ)).add_const _
    have hd := ((hP (horizontal u θ)).comp (u : ℂ) hh).comp_ofReal
    convert hd using 1
    · rfl
    · dsimp only [P, F, D, horizontal]
      ring
  have hlim {l : Filter ℝ} (hl : Tendsto (fun u : ℝ => |u|) l atTop) : Tendsto F l (𝓝 0) := by
    apply squeeze_zero_norm (a := fun u => (2 * a * Real.exp (-t * θ)) * Real.exp (-|u|))
    · intro u
      dsimp only [F]
      rw [norm_mul, norm_kFourierPhase_horizontal]
      exact (mul_le_mul_of_nonneg_right (norm_kBesselSmallRemainder_horizontal ha.le hθ.le u)
        (Real.exp_nonneg _)).trans_eq (by ring)
    · simpa only [mul_zero] using (tendsto_exp_neg_abs hl).const_mul (2 * a * Real.exp (-t * θ))
  have h := integral_eq_zero_of_hasDerivAt_tendsto_zero hder
    (hD.add (hF.const_mul w)) (hlim tendsto_abs_atTop_atTop) (hlim tendsto_abs_atBot_atTop)
  rw [integral_add hD (hF.const_mul w), integral_const_mul] at h
  have he : w * (∫ u, F u) = -(∫ u, D u) := by linear_combination h
  have hnorm := congrArg norm he
  rw [norm_mul, norm_neg, show ‖w‖ = t by simp [w, abs_of_pos ht, Complex.norm_real, Real.norm_eq_abs]] at hnorm
  have hInt : ‖∫ u, D u‖ ≤ (∫ u : ℝ, g u) * Real.exp (-t * θ) * A := by
    calc
      _ ≤ ∫ u, ‖D u‖ := norm_integral_le_integral_norm D
      _ ≤ ∫ u, B u := integral_mono hD.norm hB hPoint
      _ = _ := by simp only [B, integral_const_mul]; ring
  apply (le_div_iff₀ ht).mpr
  rw [mul_comm, hnorm]
  exact hInt

private theorem norm_kRemainder_shifted_integral_le {a t θ : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hθ : 0 < Real.cos θ) :
    ‖∫ u : ℝ, kBesselSmallRemainder a (horizontal u θ) * kFourierPhase t (horizontal u θ)‖ ≤
      (∫ u : ℝ, Real.exp (-|u| / 2)) * Real.exp (-t * θ) *
        (a ^ 2 / Real.sqrt (a * Real.cos θ) + 2 * a) / t :=
  norm_kRemainder_shifted_integral_le_of_derivative_bound ha ht hθ integrable_exp_half_neg_abs
    (norm_kRemainderDerivative_horizontal ha hθ)

  
def kBesselGammaPair (t a : ℝ) : ℂ :=
  (1 / 2 : ℂ) * ((a : ℂ) ^ (-((t : ℂ) * I)) * Gamma ((t : ℂ) * I) +
    (a : ℂ) ^ ((t : ℂ) * I) * Gamma (-((t : ℂ) * I)))

theorem norm_Gamma_imaginary_sq {t : ℝ} (ht : 0 < t) :
    ‖Gamma ((t : ℂ) * I)‖ ^ 2 = Real.pi / (t * Real.sinh (Real.pi * t)) := by
  have h := norm_Gamma_one_add_im_sq ht
  have hnz := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') Complex.I_ne_zero
  have hS : 0 < Real.sinh (Real.pi * t) := Real.sinh_pos_iff.mpr (by positivity)
  rw [add_comm 1, Gamma_add_one _ hnz, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ht] at h
  apply (eq_div_iff (mul_pos ht hS).ne').mpr
  have he := (eq_div_iff hS.ne').mp h
  apply mul_left_cancel₀ ht.ne'
  linear_combination he

set_option maxHeartbeats 450000 in
  
theorem kBesselGammaEnvelope_le_norm_Gamma {t : ℝ} (ht : 0 < t) :
    Real.exp (-(Real.pi * t) / 2) / Real.sqrt t ≤ ‖Gamma ((t : ℂ) * I)‖ := by
  apply nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
  have hp : 0 < Real.pi * t := by positivity
  have hS := Real.sinh_pos_iff.mpr hp
  have he : Real.exp (-(Real.pi * t)) * Real.sinh (Real.pi * t) ≤ Real.pi := by
    have hS' : Real.sinh (Real.pi * t) ≤ Real.exp (Real.pi * t) := by
      rw [Real.sinh_eq]
      linarith [Real.exp_nonneg (Real.pi * t), Real.exp_nonneg (-(Real.pi * t))]
    calc
      _ ≤ Real.exp (-(Real.pi * t)) * Real.exp (Real.pi * t) :=
        mul_le_mul_of_nonneg_left hS' (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ ≤ _ := by linarith [Real.pi_gt_three]
  have hSq :
      (Real.exp (-(Real.pi * t) / 2) / Real.sqrt t) ^ 2 ≤ ‖Gamma ((t : ℂ) * I)‖ ^ 2 := by
    have hExp : Real.exp (-(Real.pi * t) / 2) ^ 2 = Real.exp (-(Real.pi * t)) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [div_pow, Real.sq_sqrt ht.le, hExp, norm_Gamma_imaginary_sq ht]
    apply (div_le_div_iff₀ ht (mul_pos ht hS)).mpr
    calc
      _ = t * (Real.exp (-(Real.pi * t)) * Real.sinh (Real.pi * t)) := mul_left_comm _ _ _
      _ ≤ Real.pi * t := (mul_le_mul_of_nonneg_left he ht.le).trans_eq (mul_comm _ _)
  simpa only [pow_two] using hSq

private theorem exists_kBesselSmallGammaPair_relative_error_nonneg :
    ∃ C : ℝ, 0 < C ∧ ∀ (t a : ℝ), 1 ≤ t → 0 < a → a ≤ 1 →
      ‖eisensteinBesselK ((t : ℂ) * I) (2 * a) - kBesselGammaPair t a‖ ≤
        C * a * (Real.exp (-(Real.pi * t) / 2) / Real.sqrt t) := by
  let L : ℝ := ∫ u : ℝ, Real.exp (-|u| / 2)
  have hL : 0 ≤ L := integral_nonneg (fun _ => Real.exp_nonneg _)
  refine ⟨2 * (L + 1) * Real.exp 1, by positivity, fun t a ht ha ha₁ => ?_⟩
  let d := 1 / (1 + t)
  let θ := Real.pi / 2 - Real.arctan d
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hd : 0 < d := by dsimp only [d]; positivity
  have hd₁ : d ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hθ : 0 ≤ θ := sub_nonneg.mpr (Real.arctan_lt_pi_div_two d).le
  have hθ' : θ < Real.pi / 2 := by
    have h := Real.arctan_strictMono hd
    rw [Real.arctan_zero] at h
    dsimp only [θ]
    linarith
  have hCos : d / 2 ≤ Real.cos θ := by
    have hSqrt : Real.sqrt (1 + d ^ 2) ≤ 2 := by
      have hSq : d ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hd.le hd₁ 2
      have hRoot := Real.sq_sqrt (show 0 ≤ 1 + d ^ 2 by positivity)
      nlinarith only [hSq, hRoot, Real.sqrt_nonneg (1 + d ^ 2)]
    dsimp only [θ]
    rw [Real.cos_pi_div_two_sub, Real.sin_arctan]
    exact div_le_div_of_nonneg_left hd.le (by positivity) hSqrt
  have hCos₀ : 0 < Real.cos θ := (half_pos hd).trans_le hCos
  have hWeight : Real.exp (-t * θ) ≤ Real.exp 1 * Real.exp (-(Real.pi * t) / 2) := by
    have htd : t * d ≤ 1 := by
      dsimp only [d]
      rw [mul_one_div]
      exact (div_le_one (by positivity)).mpr (by linarith)
    have hArc := mul_le_mul_of_nonneg_left (Real.arctan_le_self hd.le) ht₀.le
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp only [θ]
    nlinarith only [hArc, htd]
  have hCosT : 1 ≤ 4 * t * Real.cos θ := by
    have h := mul_le_mul_of_nonneg_left hCos (show 0 ≤ 4 * t by positivity)
    have h' : 1 ≤ 4 * t * (d / 2) := by
      calc
        _ ≤ (2 * t) / (1 + t) := (le_div_iff₀ (by positivity)).mpr (by linarith)
        _ = _ := by dsimp only [d]; ring
    exact h'.trans h
  have hRoot : a ≤ (2 * Real.sqrt t) * Real.sqrt (a * Real.cos θ) := by
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    have hSq : a ^ 2 ≤ ((2 * Real.sqrt t) * Real.sqrt (a * Real.cos θ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt ht₀.le, Real.sq_sqrt (by positivity)]
      calc
        _ ≤ a * (4 * t * Real.cos θ) := by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_left (ha₁.trans hCosT) ha.le
        _ = _ := by ring
    simpa only [pow_two] using hSq
  have hSize : a ^ 2 / Real.sqrt (a * Real.cos θ) + 2 * a ≤ 4 * a * Real.sqrt t := by
    have h₁ : a ^ 2 / Real.sqrt (a * Real.cos θ) ≤ 2 * a * Real.sqrt t := by
      apply (div_le_iff₀ (by positivity)).mpr
      calc
        _ = a * a := by ring
        _ ≤ a * ((2 * Real.sqrt t) * Real.sqrt (a * Real.cos θ)) :=
          mul_le_mul_of_nonneg_left hRoot ha.le
        _ = _ := by ring
    have h₂ : 2 * a ≤ 2 * a * Real.sqrt t := le_mul_of_one_le_right (by positivity)
      (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ht)
    linarith
  rw [eisensteinBesselK_imaginary_eq_gamma_pair_add_remainder ha ht₀.ne']
  change ‖kBesselGammaPair t a + (1 / 2 : ℂ) *
    (∫ u : ℝ, kBesselSmallRemainder a (u : ℂ) * kFourierPhase t (u : ℂ)) - kBesselGammaPair t a‖ ≤ _
  rw [add_sub_cancel_left, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num,
    kRemainder_contour_shift ha ht₀.le hθ hθ']
  calc
    _ ≤ (1 / 2 : ℝ) * (L * Real.exp (-t * θ) *
        (a ^ 2 / Real.sqrt (a * Real.cos θ) + 2 * a) / t) :=
      mul_le_mul_of_nonneg_left (norm_kRemainder_shifted_integral_le ha ht₀ hCos₀) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ((L + 1) * (Real.exp 1 * Real.exp (-(Real.pi * t) / 2)) *
        (4 * a * Real.sqrt t) / t) := by
      gcongr
      exact le_add_of_nonneg_right (by norm_num)
    _ = _ := by
      have hp := (Real.sqrt_pos_of_pos ht₀).ne'
      have hRatio : Real.sqrt t / t = 1 / Real.sqrt t := by
        apply (div_eq_div_iff ht₀.ne' hp).mpr
        simpa only [one_mul, pow_two] using Real.sq_sqrt ht₀.le
      calc
        _ = (2 * (L + 1) * Real.exp 1 * a * Real.exp (-(Real.pi * t) / 2)) *
            (Real.sqrt t / t) := by ring
        _ = _ := by rw [hRatio]; ring

private theorem kBesselGammaPair_neg (t a : ℝ) : kBesselGammaPair (-t) a = kBesselGammaPair t a := by
  simp only [kBesselGammaPair, Complex.ofReal_neg, neg_mul, neg_neg]
  ring

 

 
theorem exists_kBesselSmallGammaPair_relative_error :
    ∃ C : ℝ, 0 < C ∧ ∀ (t a : ℝ), 1 ≤ |t| → 0 < a → a ≤ 1 →
      ‖eisensteinBesselK ((t : ℂ) * I) (2 * a) - kBesselGammaPair t a‖ ≤
        C * a * (Real.exp (-(Real.pi * |t|) / 2) / Real.sqrt |t|) := by
  obtain ⟨C, hC, h⟩ := exists_kBesselSmallGammaPair_relative_error_nonneg
  refine ⟨C, hC, fun t a ht ha ha₁ => ?_⟩
  rcases le_or_gt 0 t with ht₀ | ht₀
  · simpa only [abs_of_nonneg ht₀] using h t a (by simpa only [abs_of_nonneg ht₀] using ht) ha ha₁
  · have h' := h (-t) a (by simpa only [abs_of_neg ht₀] using ht) ha ha₁
    rw [kBesselGammaPair_neg, Complex.ofReal_neg, neg_mul, eisensteinBesselK_neg_order] at h'
    simpa only [abs_of_neg ht₀] using h'

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
end

