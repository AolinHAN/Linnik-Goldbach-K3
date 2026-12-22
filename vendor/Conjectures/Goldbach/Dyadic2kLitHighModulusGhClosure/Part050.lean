import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part049


/- Source module R15LocalMode

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Mass
open Complex Filter MeasureTheory Set UpperHalfPlane BilateralLocal
open scoped ComplexConjugate InnerProductSpace Topology
noncomputable section

variable {N : ℕ} {f : ℍ → ℂ} {ell u s : ℝ}

private theorem r15_orbit_zero [NeZero N] (hf : R7Cusp N f ell u s)
    {y : ℝ} (hy : 0 < y) :
    orbitFourier (fun x => f (upperFromCoordinates (x, y))) 0 = 0 := by
  let F (x : ℝ) := f (upperFromCoordinates (x,y))
  have hPer : Function.Periodic F 1 := gamma0_unit_periodic N hf.inv hy
  have hCont : Continuous F := hf.cont.comp (continuous_horocycle hy)
  have hPeriod := hPer.intervalIntegral_add_zsmul_eq (N : ℤ) 0
    (fun u v => hCont.intervalIntegrable u v)
  have hMean : (∫ x in (0:ℝ)..(N : ℝ), F x) = 0 := by
    rw [intervalIntegral.integral_of_le (by positivity), ← integral_Ico_eq_integral_Ioc]
    have h := hf.cusp 1 y hy
    simp only [one_smul] at h
    exact h
  rw [show (N : ℤ) • (1 : ℝ) = (N : ℝ) by simp [zsmul_eq_mul],zero_add,zero_add,
    hMean,zsmul_eq_mul,Int.cast_natCast] at hPeriod
  have hNℂ : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have hZero : (∫ x in (0 : ℝ)..1, F x) = 0 := (mul_eq_zero.mp hPeriod.symm).resolve_left hNℂ
  rw [orbitFourier_eq_integral_mul_star_fourier]
  simpa using hZero

private theorem r15_orbit_nonzero [NeZero N] (hf : R7Cusp N f ell u s) :
    ∃ (m : ℤ) (y : ℝ), m ≠ 0 ∧ 0 < y ∧
      orbitFourier (fun x => f (upperFromCoordinates (x, y))) m ≠ 0 := by
  by_contra! h
  apply hf.nonzero
  funext z
  let F (x : ℝ) := f (upperFromCoordinates (x, z.im))
  have hC : Continuous F := hf.cont.comp (continuous_horocycle z.im_pos)
  have hP : Function.Periodic F 1 := gamma0_unit_periodic N hf.inv z.im_pos
  have hMode (m : ℤ) : orbitFourier F m = 0 := by
    by_cases hm : m = 0
    · subst m
      exact r15_orbit_zero hf z.im_pos
    · exact h m z.im hm z.im_pos
  have hEq := Petersson.eq_zero_of_all_orbitFourier_eq_zero hC hP hMode z.re
  have hz : upperFromCoordinates (z.re, z.im) = z :=
    UpperHalfPlane.ofComplex_apply_of_im_pos z.im_pos
  rwa [show F z.re = f (upperFromCoordinates (z.re, z.im)) from rfl, hz] at hEq

theorem r15_vertical_eq {y : ℝ} (hy : 0 < y) (m : ℤ) :
    BilateralLocal.maassVerticalCoefficient (r7Line f) y m =
      (Real.sqrt y : ℂ)⁻¹ * orbitFourier (fun x => f (upperFromCoordinates (x, y))) m := by
  unfold BilateralLocal.maassVerticalCoefficient
  have hPt (x : ℝ) : r7Line f y x = f (upperFromCoordinates (x, y)) := by
    rw [r7Line,ite_eq_left hy]
    rfl
  change _ * (BilateralLocal.orbitFourier _ _) = _
  rw [show r7Line f y = fun x => f (upperFromCoordinates (x, y)) from funext hPt]
  rfl

theorem r15_nonzero_odd [NeZero N] (hf : R7Cusp N f ell u s) :
    ∃ (m : ℤ) (y : ℝ), Odd m ∧ 0 < y ∧
      BilateralLocal.maassVerticalCoefficient (r7Line f) y m ≠ 0 := by
  obtain ⟨m, t, hm, ht, hM⟩ := r15_orbit_nonzero hf
  obtain ⟨k, d, hd, hkd⟩ := exists_odd_mul_two_pow_of_int_ne_zero hm
  let y := (2 : ℝ) ^ k * t
  have hy : 0 < y := by dsimp only [y]; positivity
  refine ⟨d, y, hd, hy, fun h => ?_⟩
  have hRay := signedDyadicCoefficient_hecke_pow (r7Line f) ell
    (r7_line_cont hf.cont) (r7_line_per hf.inv) hf.eigen hy hd k
  have hY : y / (2 : ℝ) ^ k = t := by dsimp only [y]; field_simp
  rw [hY, ← hkd, h, mul_zero, r15_vertical_eq ht] at hRay
  exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 ht).ne')) hM hRay

private theorem continuousOn_conj_dyadicVertical {f : ℍ → ℂ} (hf : Continuous f) (m : ℤ) :
    ContinuousOn (fun y => conj (BilateralLocal.maassVerticalCoefficient (r7Line f) y m)) (Ioi (0 : ℝ)) := by
  have hW : Continuous (fun y : ℝ => (Real.sqrt y : ℂ)) := Complex.continuous_ofReal.comp Real.continuous_sqrt
  have hn (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) : (Real.sqrt y : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hy).ne'
  refine ((hW.continuousOn.inv₀ hn).mul (continuousOn_conj_orbitFourier_height hf m)).congr ?_
  intro y hy
  simp only [r15_vertical_eq hy, map_mul, map_inv₀, Complex.conj_ofReal]
  rfl

theorem exists_nonzero_dyadicVertical_probe {f : ℍ → ℂ} (hf : Continuous f) {m : ℤ}
    {y : ℝ} (hy : 0 < y) (h : BilateralLocal.maassVerticalCoefficient (r7Line f) y m ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε < y / 2 ∧
      kuzHeightObserve y ε (fun t => conj (BilateralLocal.maassVerticalCoefficient (r7Line f) t m)) ≠ 0 := by
  let A (t : ℝ) := conj (BilateralLocal.maassVerticalCoefficient (r7Line f) t m)
  have hA : A y ≠ 0 := by
    intro hZ
    apply h
    simpa only [A, conj_conj, map_zero] using congrArg conj hZ
  have hLim : Tendsto (fun ε => kuzHeightObserve y ε A) (𝓝[>] (0 : ℝ)) (𝓝 (A y)) :=
    tendsto_kuzHeightMollifier_integral_pos hy (continuousOn_conj_dyadicVertical hf m)
  have hN : Ioo (0 : ℝ) (y / 2) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT_of_mem ⟨le_rfl, half_pos hy⟩
  obtain ⟨ε, hε, hNon⟩ := ((show ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 (y / 2) from hN).and
    (hLim.eventually (eventually_ne_nhds hA))).exists
  exact ⟨ε, hε.1, hε.2, hNon⟩

def dyadicPoincareProbe (b ε : ℝ) (t : ℝ) : ℂ :=
  (t * Real.sqrt t : ℝ) • kuzHeightMollifier b ε t

theorem continuous_dyadicPoincareProbe (b ε : ℝ) : Continuous (dyadicPoincareProbe b ε) :=
  (continuous_id.mul Real.continuous_sqrt).smul (continuous_kuzHeightMollifier b ε)

theorem dyadicPoincareProbe_support {b ε : ℝ} (hε : 0 < ε) (hSmall : ε < b / 2) :
    ∀ t ∉ Icc (b / 2) (2 * b), dyadicPoincareProbe b ε t = 0 := by
  intro t ht
  have hT : t ∉ Icc (b - ε) (b + ε) := by
    intro he
    exact ht ⟨by linarith [he.1], by linarith [he.2]⟩
  rw [dyadicPoincareProbe, kuzHeightMollifier_support b hε hT, smul_zero]

theorem r15_dyadic_scale (hf : R7Cusp N f ell u s)
    {m : ℤ} (hm : Odd m) (k : ℕ) {y : ℝ} (hy : 0 < y) :
    orbitFourier (fun x => f (upperFromCoordinates (x, y))) ((2 : ℤ) ^ k * m) =
      (Real.sqrt y : ℂ) * ((heckePrimePower ell k : ℂ) *
        BilateralLocal.maassVerticalCoefficient (r7Line f) ((2 : ℝ) ^ k * y) m) := by
  have hY : 0 < (2 : ℝ) ^ k * y := by positivity
  have h := signedDyadicCoefficient_hecke_pow (r7Line f) ell (r7_line_cont hf.cont)
    (r7_line_per hf.inv) hf.eigen hY hm k
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num)), r15_vertical_eq hy] at h
  refine (mul_left_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hy).ne')) ?_)
  rw [h, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hy).ne'), one_mul]

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R15LocalMaass

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Mass
open Complex Filter MeasureTheory Set UpperHalfPlane BilateralLocal
open scoped ComplexConjugate InnerProductSpace Topology
noncomputable section

variable {N : ℕ} [NeZero N] {f : ℍ → ℂ} {ell u s : ℝ}

private theorem r15_pair (hf : R7Cusp N f ell u s) (m : ℤ) {V : ℝ → ℂ}
    (hV : Continuous V) {a b : ℝ} (ha : 0 < a) (hSupp : ∀ y ∉ Icc a b, V y = 0) :
    let P := (memLp_cuspPoincareSeries N m hV ha hSupp).toLp (cuspPoincareSeries N m V)
    ⟪((show MemLp f 2 (cuspDomainMeasure N) from hf.mass).toLp f : cuspDomainLp N), P⟫_ℂ = ∫ y in Ioi (0 : ℝ), (y ^ 2)⁻¹ •
      (V y * star (orbitFourier (fun x => f (upperFromCoordinates (x, y))) m)) := by
  let hP := memLp_cuspPoincareSeries N m hV ha hSupp
  let P := hP.toLp (cuspPoincareSeries N m V)
  change ⟪((show MemLp f 2 (cuspDomainMeasure N) from hf.mass).toLp f : cuspDomainLp N), P⟫_ℂ = _
  calc
    _ = ∫ z in gamma0FundamentalDomain N, cuspPoincareSeries N m V z * star (f z) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hP.coeFn_toLp, (show MemLp f 2 (cuspDomainMeasure N) from hf.mass).coeFn_toLp] with z hz hfz
      rw [RCLike.inner_apply]
      change P z * star (((show MemLp f 2 (cuspDomainMeasure N) from hf.mass).toLp f : cuspDomainLp N) z) = _
      rw [hz, hfz]
    _ = _ := cuspPoincareSeries_pair_fourier N m V f hf.inv
      (cuspPoincareSeed_mul_star_integrable m hV hf.cont ha hSupp)

set_option maxHeartbeats 1200000 in
private theorem r15_probe (hf : R7Cusp N f ell u s)
    {m : ℤ} (hm : Odd m) (k : ℕ) {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) (hSmall : ε < b / 2) :
    ⟪((show MemLp f 2 (cuspDomainMeasure N) from hf.mass).toLp f : cuspDomainLp N), fixedModePoincareLp N ((2 : ℤ) ^ k * m) (2 ^ k) (by positivity)
      (continuous_dyadicPoincareProbe b ε) (half_pos hb) (dyadicPoincareProbe_support hε hSmall)⟫_ℂ =
      (heckePrimePower ell k : ℂ) *
        kuzHeightObserve b ε (fun t => conj (BilateralLocal.maassVerticalCoefficient (r7Line f) t m)) := by
  let n : ℕ := 2 ^ k
  let q := (2 : ℝ) ^ k
  have hn : 0 < n := by dsimp only [n]; positivity
  have hq : 0 < q := by dsimp only [q]; positivity
  let V := fixedModeProfile n (dyadicPoincareProbe b ε)
  have hV := continuous_fixedModeProfile n (continuous_dyadicPoincareProbe b ε)
  have hVs := fixedModeProfile_support hn (dyadicPoincareProbe_support hε hSmall)
  let A (t : ℝ) := kuzHeightMollifier b ε t *
    conj (BilateralLocal.maassVerticalCoefficient (r7Line f) t m)
  have hPair := r15_pair hf ((2 : ℤ) ^ k * m) hV (div_pos (half_pos hb) (by exact_mod_cast hn)) hVs
  change ⟪((show MemLp f 2 (cuspDomainMeasure N) from hf.mass).toLp f : cuspDomainLp N), fixedModePoincareLp N ((2 : ℤ) ^ k * m) n hn
    (continuous_dyadicPoincareProbe b ε) (half_pos hb) (dyadicPoincareProbe_support hε hSmall)⟫_ℂ = _
  dsimp only [fixedModePoincareLp]
  rw [hPair]
  have hPt (y : ℝ) (hy : 0 < y) :
      (y ^ 2)⁻¹ • (V y * conj (orbitFourier (fun x => f (upperFromCoordinates (x, y))) ((2 : ℤ) ^ k * m))) =
        (heckePrimePower ell k : ℂ) * (q • A (q * y)) := by
    have hScale : (y ^ 2)⁻¹ * ((Real.sqrt q)⁻¹ * ((q * y) * Real.sqrt (q * y))) * Real.sqrt y = q := by
      rw [Real.sqrt_mul hq.le]
      calc
        _ = q / y * (Real.sqrt y ^ 2) := by field_simp [hy.ne', (Real.sqrt_pos.2 hq).ne']
        _ = _ := by rw [Real.sq_sqrt hy.le, div_mul_cancel₀ _ hy.ne']
    have hScaleC := congrArg (fun t : ℝ => (t : ℂ)) hScale
    push_cast at hScaleC
    simp only [r15_dyadic_scale hf hm k hy, map_mul, Complex.conj_ofReal, V,
      fixedModeProfile, dyadicPoincareProbe, n, Nat.cast_pow, Nat.cast_ofNat, ← show q = (2 : ℝ) ^ k from rfl,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul, A]
    linear_combination ((heckePrimePower ell k : ℂ) * A (q * y)) * hScaleC
  change (∫ y in Ioi (0 : ℝ), (y ^ 2)⁻¹ • (V y *
    conj (orbitFourier (fun x => f (upperFromCoordinates (x, y))) ((2 : ℤ) ^ k * m)))) = _
  rw [setIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))) (fun y hy => hPt y hy), integral_const_mul,
    integral_smul, integral_comp_mul_left_Ioi A 0 hq, mul_zero, smul_smul, mul_inv_cancel₀ hq.ne', one_smul]
  rfl

private theorem r15_power_sq (hf : R7Cusp N f ell u s)
    (J : ℕ) (hJ : 0 < J) :
    ∃ C : ℝ, ∀ k : ℕ, |heckePrimePower ell k| ^ 2 ≤ C * (((2 : ℝ) ^ (1 / 4 + 1 / (J : ℝ))) ^ 2) ^ k := by
  obtain ⟨m, b, hm, hb, hB⟩ := r15_nonzero_odd hf
  obtain ⟨ε, hε, hSmall, hC⟩ := exists_nonzero_dyadicVertical_probe hf.cont hb hB
  let A := kuzHeightObserve b ε (fun t => conj (BilateralLocal.maassVerticalCoefficient (r7Line f) t m))
  have hA : 0 < ‖A‖ := norm_pos_iff.mpr hC
  have hM : m ≠ 0 := by obtain ⟨d, hd⟩ := hm; omega
  let δ := 1 / (J : ℝ)
  let V := dyadicPoincareProbe b ε
  have hV : Continuous V := continuous_dyadicPoincareProbe b ε
  have hVs := dyadicPoincareProbe_support hε hSmall
  obtain ⟨D, _, hD⟩ := exists_norm_sq_fixedModePoincareLp_rpow_le J hJ hV
    (half_pos hb) (by linarith) hVs
  let C := ‖((show MemLp f 2 (cuspDomainMeasure N) from hf.mass).toLp f : cuspDomainLp N)‖ ^ 2 * D * (m.natAbs : ℝ) ^ δ / ‖A‖ ^ 2
  let R := (2 : ℝ) ^ (1 / 4 + δ)
  refine ⟨C, fun k => ?_⟩
  let n : ℕ := 2 ^ k
  let m' := (2 : ℤ) ^ k * m
  have hn : 0 < n := by dsimp only [n]; positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : m' ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hM
  let P := fixedModePoincareLp N m' n hn hV (half_pos hb) hVs
  have hPair : ⟪((show MemLp f 2 (cuspDomainMeasure N) from hf.mass).toLp f : cuspDomainLp N), P⟫_ℂ = (heckePrimePower ell k : ℂ) * A :=
    r15_probe hf hm k hb hε hSmall
  have hLow := norm_inner_le_norm (𝕜 := ℂ) ((show MemLp f 2 (cuspDomainMeasure N) from hf.mass).toLp f : cuspDomainLp N) P
  rw [hPair, norm_mul, Complex.norm_real, Real.norm_eq_abs] at hLow
  have hSq := pow_le_pow_left₀ (by positivity : 0 ≤ |heckePrimePower ell k| * ‖A‖) hLow 2
  rw [mul_pow, mul_pow] at hSq
  have hU := mul_le_mul_of_nonneg_left (hD N m' hm' n hn) (sq_nonneg ‖((show MemLp f 2 (cuspDomainMeasure N) from hf.mass).toLp f : cuspDomainLp N)‖)
  have hAbs : m'.natAbs = n * m.natAbs := by dsimp only [m', n]; simp [Int.natAbs_mul, Int.natAbs_pow]
  have hExp : (n : ℝ) ^ (1 / 2 + δ + δ) = (R ^ 2) ^ k := by
    have h2 : 0 ≤ (2 : ℝ) := by norm_num
    have hpow : (n : ℝ) = (2 : ℝ) ^ (k : ℝ) := by
      rw [Real.rpow_natCast]
      dsimp only [n]
      norm_num
    calc
      _ = (2 : ℝ) ^ ((k : ℝ) * (1 / 2 + δ + δ)) := by rw [hpow, Real.rpow_mul h2]
      _ = ((R ^ (2 : ℝ)) ^ (k : ℝ)) := by
        dsimp only [R]
        rw [← Real.rpow_mul h2, ← Real.rpow_mul h2]
        congr 1
        ring
      _ = _ := by rw [Real.rpow_natCast, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hFreq : (n : ℝ) ^ (1 / 2 + δ) * (m'.natAbs : ℝ) ^ δ =
      (R ^ 2) ^ k * (m.natAbs : ℝ) ^ δ := by
    rw [hAbs, Nat.cast_mul, Real.mul_rpow hn'.le (by positivity), ← mul_assoc,
      ← Real.rpow_add hn', hExp]
  change ‖((show MemLp f 2 (cuspDomainMeasure N) from hf.mass).toLp f : cuspDomainLp N)‖ ^ 2 * ‖P‖ ^ 2 ≤
    ‖((show MemLp f 2 (cuspDomainMeasure N) from hf.mass).toLp f : cuspDomainLp N)‖ ^ 2 * (D * ((n : ℝ) ^ (1 / 2 + δ) * (m'.natAbs : ℝ) ^ δ)) at hU
  rw [hFreq] at hU
  apply (mul_le_mul_iff_of_pos_right (pow_pos hA 2)).mp
  change |heckePrimePower ell k| ^ 2 * ‖A‖ ^ 2 ≤ (C * (R ^ 2) ^ k) * ‖A‖ ^ 2
  refine (hSq.trans hU).trans_eq ?_
  dsimp only [C]
  field_simp [hA.ne']

theorem r15_finite_quarter (hf : R7Cusp N f ell u s) :
    |ell| ≤ (2 : ℝ) ^ (1 / 4 : ℝ) + ((2 : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
  let R (j : ℕ) : ℝ := (2 : ℝ) ^ (1 / 4 + 1 / (j : ℝ))
  let r : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ)
  have hInv : Tendsto (fun j : ℕ => (j : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hExp : Tendsto (fun j : ℕ => (1 / 4 : ℝ) + 1 / (j : ℝ)) atTop (𝓝 (1 / 4 : ℝ)) := by
    simpa only [one_div, add_zero] using hInv.const_add (1 / 4 : ℝ)
  have hLim : Tendsto R atTop (𝓝 r) :=
    (Real.continuous_const_rpow (a := (2 : ℝ)) (by norm_num)).continuousAt.tendsto.comp hExp
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  apply ge_of_tendsto (hLim.add (hLim.inv₀ hr.ne'))
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with j hj
  obtain ⟨C, hC⟩ := r15_power_sq hf j hj
  exact abs_le_of_heckePrimePower_sq_bound (Real.one_le_rpow (by norm_num) (by positivity)) hC

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R15Local

-/
section
open scoped UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson

namespace R15

theorem maass_quarter {N : ℕ} (hN : Odd N) {f : ℍ → ℂ} {t u s : ℝ}
    (h : R7Cusp N f t u s) : |t| ≤ r7Radius (1/4) := by
  let : NeZero N := ⟨hN.pos.ne'⟩
  exact R13Mass.r15_finite_quarter h

theorem quarter_tempered : 2 ≤ r7Radius (1/4) := by
  unfold r7Radius
  have hp : 0 < (2:ℝ)^(1/4:ℝ) := by positivity
  rw [← mul_le_mul_iff_right₀ hp,mul_add,mul_inv_cancel₀ hp.ne']
  nlinarith [sq_nonneg ((2:ℝ)^(1/4:ℝ)-1)]

theorem kernel_nonzero {u s : ℝ} (hs : 0 ≤ s) (hu : s < 1/2) :
    ∃ x > 0, r7K u s x ≠ 0 := by
  unfold r7K
  split
  · exact r7_ordinary_witness u
  have hc : 0 < Real.cos (Real.pi*s) := Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [Real.pi_pos],by nlinarith [Real.pi_pos]⟩
  have hk := realOrderBesselK_lower_rpow hs (by linarith) le_rfl one_pos le_rfl
  refine ⟨1,one_pos,(mul_pos (Real.sqrt_pos.mpr hc) (lt_of_lt_of_le ?_ hk)).ne'⟩
  positivity

end R15

theorem R7Mode.out_quarter {N : ℕ} (hn : Odd N) {B : ℕ → ℂ} {t s : ℝ}
    (hm : R7Mode N B t s) :
    |t| ≤ r7Radius (1/4) ∧
      ∀ n, Odd n → ∀ j : ℕ, B (2^j*n) = (heckePrimePower t j : ℂ) * B n := by
  cases hm with
  | hol hk f hz t he => exact ⟨R15.hol_quarter hn hk hz he, fun _ ho => holCoeff_shift hk ho f t he⟩
  | maass f t u s hc ε hε B hB =>
    exact ⟨R15.maass_quarter hn hc,fun n ho =>
      r7_whit_shift hc.cont hc.inv hc.eigen hB hε (R15.kernel_nonzero hc.range.1 hc.range.2) ho⟩
  | eis B t ht hB => exact ⟨ht.trans R15.quarter_tempered,hB⟩

end Goldbach.Dyadic2k.HighModulus
end

/- Source module R15Boxes

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

def R15BoxInput (A : ℝ) (L k : ℕ) : Prop :=
  let H : ℕ := 2^k
  ∀ (N C e ρ σ z : ℕ), 0 < N → N ≤ H → 0 < C → C ≤ H^3 →
    (e = 1 ∨ Nat.Prime e) → (e:ℝ) ≤ 4*(r6BoxU H)^4 →
    Odd e → Odd ρ → Odd σ → ρ.Coprime σ → ρ.Coprime e → σ.Coprime e →
    (z = 1 ∨ z = e) → 0 < z → Odd (ρ*(z*σ)) → ρ.Coprime (z*σ) →
    ((ρ*(z*σ):ℕ):ℝ)^2 ≤ 2^k/4 →
    ∀ t τ : ℤ, (t = 1 ∨ t = -1) → (τ = 1 ∨ τ = -1) →
    ∀ U V : ℝ, U < (2:ℝ)^k → V < (2:ℝ)^k →
    U ≤ r6DispY N e C (r6BoxU H) σ →
    U ≤ r6ProjWidth H * (ρ*σ:ℕ) → V ≤ r6ProjWidth H * (ρ*σ:ℕ) →
    (H:ℝ)*U*V/((σ:ℝ)^2*(C:ℝ)^2*ρ) ≤ (H:ℝ)^(13/1000000:ℝ) →
    ∀ S T : Finset ℕ, freqBox S U → freqBox T V →
      R6ProjectedPacket k ρ σ e z N C t τ U V (1/4)
        (r6BoxEnvelope A L (xScale ρ σ k C U V) (dualScale τ e σ C N U)) S T

def R15ProjectedInput (k : ℕ) : Prop :=
  let H : ℕ := 2^k
  ∀ (N C e ρ σ z : ℕ), 0 < N → N ≤ H → 0 < C → C ≤ H^3 →
    (e = 1 ∨ Nat.Prime e) → (e:ℝ) ≤ 4*(r6BoxU H)^4 →
    Odd e → Odd ρ → Odd σ → ρ.Coprime σ → ρ.Coprime e → σ.Coprime e →
    (z = 1 ∨ z = e) → 0 < z → Odd (ρ*(z*σ)) → ρ.Coprime (z*σ) →
    ((ρ*(z*σ):ℕ):ℝ)^2 ≤ 2^k/4 →
    ∀ t τ : ℤ, (t = 1 ∨ t = -1) → (τ = 1 ∨ τ = -1) →
    ∀ U V : ℝ, U < (2:ℝ)^k → V < (2:ℝ)^k →
    U ≤ r6DispY N e C (r6BoxU H) σ →
    U ≤ r6ProjWidth H * (ρ*σ:ℕ) → V ≤ r6ProjWidth H * (ρ*σ:ℕ) →
    (H:ℝ)*U*V/((σ:ℝ)^2*(C:ℝ)^2*ρ) ≤ (H:ℝ)^(13/1000000:ℝ) →
    ∀ S T : Finset ℕ, freqBox S U → freqBox T V →
      R6ProjectedPacket k ρ σ e z N C t τ U V (1/4) (r6EnvelopeLimit H) S T

theorem R7Mode.arch_nn {N : ℕ} {B : ℕ → ℂ} {t s : ℝ} (h : R7Mode N B t s) : 0 ≤ s := by
  cases h with
  | hol => exact le_rfl
  | maass _ _ _ _ hc => exact hc.range.1
  | eis => exact le_rfl

def R15Kuznetsov (A : ℝ) (L : ℕ) : Prop :=
  ∀ r s : ℕ, Odd r → Odd s → r.Coprime s →
    ∀ ε : ℤ, |ε| = 1 → ∀ [NeZero (r*s)], ∃ p : R7Resolution r s ε A L, ∀ i, p.a i ≤ 1/4

theorem r15_unconditional_trace : ∃ A : ℝ, 0 ≤ A ∧ R15Kuznetsov A 1 := by
  obtain ⟨B,hB,hb⟩ := r7_bessel_bounds
  obtain ⟨A,hA,ha⟩ := r7_kernel_apply hB hb
  refine ⟨A,zero_le_one.trans hA,?_⟩
  intro r s hr hs hc ε he h0
  obtain ⟨p,hp⟩ := r15_classical_quarter r s hr hs hc ε he
  exact ⟨p.convert (hr.mul hs) ha,hp⟩

set_option maxHeartbeats 1200000 in
theorem r15_all_boxes {A : ℝ} {L : ℕ} (hA : 0 ≤ A) (hk : R15Kuznetsov A L) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k : ℕ, R15BoxInput D L k := by
  obtain ⟨C₀,hC₀,hφ⟩ := r6_box_profile_uniform 4 4
  obtain ⟨D,hD,hb⟩ := r7_kernel_envelope_of_profile hC₀ hφ L hA
  refine ⟨D,hD,?_⟩
  intro k N C e ρ σ z hn hN hc hC he he' ho hρ hσ hr hr' hs hz hz' hodd hcop hlevel
    t τ ht hτ U V hU hV hu hur hvr hX S T hS hT
  let X := xScale ρ σ k C U V
  let Y := dualScale τ e σ C N U
  have hx : 0 < X := xScale_pos hρ.pos hσ.pos k (by positivity) hS.pos hT.pos
  have ha : |τ*t| = 1 := by rcases ht with rfl|rfl <;> rcases hτ with rfl|rfl <;> norm_num
  have : NeZero (ρ*(z*σ)) := ⟨hodd.pos.ne'⟩
  obtain ⟨p,hp⟩ := hk ρ (z*σ) hρ (hodd.of_dvd_nat (dvd_mul_left _ _)) hcop _ ha
  let _ := p.mΩ
  let _ := p.mS
  obtain ⟨W,hw,hi,hw',hB⟩ := hb X Y hx
  have h₁ := fun i => (p.modeL i).out_quarter hodd
  have h₂ := fun i => (p.modeR i).out_quarter hodd
  have hεL := p.left.sign
  have hεR := p.right.sign
  refine ⟨p.Ω,p.mΩ,p.mS,p.μd,p.μc,p.ν,p.B,p.B',p.t,p.a,p.u,p.εL,p.εR,
    fun ξ i => r7Transform X Y (p.K i) ξ,W,fun i => (h₁ i).2,fun i => (h₂ i).2,
    p.discL,p.discR,p.cut,p.bands,by intro hz₁;simp [hz₁] at hεL,by intro hz₂;simp [hz₂] at hεR,⟨p.left.analysis⟩,⟨p.right.analysis⟩,
    fun i => ⟨(p.modeL i).arch_nn, hp i⟩,fun i => (h₁ i).1,fun ξ => (r7_trace_profile p hρ.pos hx Y ξ).1,
    hw,hi,?_,?_,hw'⟩
  · intro ξ j
    rw [r7_bessel_eq k hρ.pos hσ.pos hz' hc hS.pos hT.pos]
    filter_upwards [p.kernel j X hx] with i hi
    exact hB j (p.a i) (p.K i) hi ξ
  · intro ξ m hm n hnt
    exact (r7_trace_profile p hρ.pos hx Y ξ).2 m (2^k*n) (Nat.pos_of_ne_zero (hS.ne_zero hm))
      (Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero (hT.ne_zero hnt)))

theorem r15_projected_of_box {A : ℝ} {L : ℕ} (hA : 0 ≤ A)
    (h : ∀ᶠ k : ℕ in atTop, R15BoxInput A L k) :
    ∀ᶠ k : ℕ in atTop, R15ProjectedInput k := by
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [h,ht.eventually (r6_box_envelope hA L)] with k hk hlimit
  intro N C e ρ σ z hn hN hc hC he he' ho hρ hσ hr hr' hs hz hz' hodd hcop hlevel
    t τ ht hτ U V hU hV hu hur hvr hb S T hS hT
  refine (hk N C e ρ σ z hn hN hc hC he he' ho hρ hσ hr hr' hs hz hz' hodd hcop hlevel
    t τ ht hτ U V hU hV hu hur hvr hb S T hS hT).mono ?_
  exact hlimit C _ _ hC (xScale_pos hρ.pos hσ.pos k (by positivity) hS.pos hT.pos)
    (r6_box_x_lower hρ.pos hσ.pos hz' hc hlevel hS.1 hT.1)
    (r6_box_x_upper hS.pos hT.pos hb) (r6_box_dual_bound k hn ho.pos hσ.pos hc hτ hS.pos hu)

theorem r15_projected : ∀ᶠ k : ℕ in atTop, R15ProjectedInput k := by
  obtain ⟨A,hA,h⟩ := r15_unconditional_trace
  obtain ⟨D,hD,hb⟩ := r15_all_boxes hA h
  exact r15_projected_of_box hD (Eventually.of_forall hb)
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R16FarBox

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal
noncomputable section

def r16BoxL (H R C : ℕ) : ℝ := (H:ℝ)^(1/10000:ℝ)*((C:ℝ)^2/(R:ℝ)^2)^(1/4:ℝ)

theorem r16_box_l_nonneg (H R C : ℕ) : 0 ≤ r16BoxL H R C := by
  unfold r16BoxL
  positivity

section
variable {H R C ρ σ U V P D' u : ℝ}

theorem r16_box_price (hH : 0 < H) (hR : 0 < R) (hc : 0 < C)
    (hρ : R^2 ≤ ρ) (hσ : 0 < σ) (hu : 20000 ≤ u) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hz : H*U*V/(σ^2*C^2*ρ) ≤ u^13) :
    (4 * max (H*U*V/(ρ*σ)^2) (C^2/ρ))^(1/4:ℝ) ≤ u^4*(C^2/R^2)^(1/4:ℝ) := by
  have hu₁ : 1 ≤ u := by linarith
  have hu₀ := zero_lt_one.trans_le hu₁
  have hρ₀ := (sq_pos_of_pos hR).trans_le hρ
  have hmax : max (H*U*V/(ρ*σ)^2) (C^2/ρ) ≤ u^13*(C^2/ρ) := by
    refine max_le ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hu₁))
    calc
      _ = (H*U*V/(σ^2*C^2*ρ))*(C^2/ρ) := by field_simp
      _ ≤ _ := by gcongr
  have hm : 4 * max (H*U*V/(ρ*σ)^2) (C^2/ρ) ≤ u^14*(C^2/R^2) := calc
    _ ≤ 4 * (u^13*(C^2/ρ)) := by gcongr
    _ ≤ u * (u^13*(C^2/R^2)) := by gcongr; linarith
    _ = _ := by ring
  refine (Real.rpow_le_rpow (by positivity) hm (by norm_num : 0 ≤ (1/4:ℝ))).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul hu₀.le]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (Real.rpow_le_rpow_of_exponent_le hu₁
    (by norm_num : (↑(14:ℕ):ℝ)*(1/4) ≤ (↑(4:ℕ):ℝ))).trans_eq (Real.rpow_natCast _ _)

theorem r16_box_factor (k : ℕ) (hk : (2:ℝ)^k = H) (hH : 0 < H)
    (hR : 0 < R) (hc : 0 < C) (hρ : R^2 ≤ ρ) (hσ : 0 < σ)
    (hu : 20000 ≤ u) (hpoly : r6BoxPoly k ≤ u)
    (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hz : H*U*V/(σ^2*C^2*ρ) ≤ u^13)
    (h₁ : U ≤ u^12*(ρ*σ)) (h₂ : V ≤ u^12*(ρ*σ))
    (hd : D' ≤ u^50) :
    D' * r6SpecFactor k (ρ*σ) ρ C U V (1/4) ≤ u^100*(C^2/R^2)^(1/4:ℝ) := by
  have hu₁ : 1 ≤ u := by linarith
  have hu₀ := zero_lt_one.trans_le hu₁
  have hρ₀ := (sq_pos_of_pos hR).trans_le hρ
  have hprice := r16_box_price hH hR hc hρ hσ hu hU hV hz
  have hleft := r6_box_sqrt hu (by positivity) h₁
  have hright := r6_box_sqrt hu (by positivity) h₂
  have hpoly₀ : 0 ≤ r6BoxPoly k := by unfold r6BoxPoly; positivity
  change D' * (r6BoxPoly k * (4 * max (2^k*U*V/(ρ*σ)^2) (C^2/ρ))^(1/4:ℝ) *
    (Real.sqrt (1 + max (ρ*σ) U / (ρ*σ)) * Real.sqrt (1 + max (ρ*σ) V / (ρ*σ)))) ≤ _
  rw [hk]
  calc
    _ ≤ u^50 * (u * (u^4*(C^2/R^2)^(1/4:ℝ)) * (u^7 * u^7)) := by
      exact mul_le_mul hd (mul_le_mul (mul_le_mul hpoly hprice (by positivity)
        (by positivity)) (mul_le_mul hleft hright (by positivity) (by positivity))
        (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = u^69*(C^2/R^2)^(1/4:ℝ) := by ring
    _ ≤ _ := by gcongr; decide

end
set_option maxHeartbeats 700000 in
theorem r16_box_all (P : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2:ℕ)^k
    ∀ (M N Q D R : ℕ) (A₀ A : ℕ → ℝ), R4Physical H P M N A₀ A →
    R4Scale H (r4X H N) Q D R → ∀ e ∈ r4Aux H N,
    ∀ C ∈ r5Centers (N*r5WSize (r5DispShort H N) R), ∀ ρ σ : ℕ, R^2 ≤ ρ → 0 < σ →
    ∀ U V : ℝ, 0 ≤ U → 0 ≤ V → U ≤ r6DispY N e C ((H:ℝ)^(1/1000000:ℝ)) σ →
    V ≤ ((4*r6DispF N Q D (r4ZeroE H N)*r6DispB M Q D R ((H:ℝ)^(1/1000000:ℝ))*
      r5WSize (r5DispShort H N) R*σ:ℕ):ℝ) →
    (U ≤ (H:ℝ)^(12/1000000:ℝ) * ((ρ*σ:ℕ):ℝ) ∧ V ≤ (H:ℝ)^(12/1000000:ℝ) * ((ρ*σ:ℕ):ℝ)) ∧
    (H:ℝ)*U*V / ((σ:ℝ)^2*(C:ℝ)^2*ρ) ≤ (H:ℝ)^(13/1000000:ℝ) ∧
    ∀ D' : ℝ, D' ≤ (H:ℝ)^(1/20000:ℝ) →
      D' * r6SpecFactor k ((ρ*σ:ℕ):ℝ) ρ C U V (1/4) ≤ r16BoxL H R C := by
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hu : Tendsto r6BoxU atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/1000000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually r6_disp_ranges,ht.eventually (r6_box_mn_large P),
    ht.eventually_gt_atTop 1,(hu.comp ht).eventually_ge_atTop 20000,r6_box_poly_large]
    with k hr hmn hH hu' hpoly H M N Q D R A₀ A hp hs e he C hc ρ σ hρ hσ U V hU₀ hV₀ hU hV
  change 1 < H at hH
  change 20000 ≤ r6BoxU H at hu'
  have hH' : 1 < (H:ℝ) := by exact_mod_cast hH
  have hH₀ := zero_lt_one.trans hH'
  have hu₁ : 1 ≤ r6BoxU H := by linarith
  have h := hr P M N Q D R A₀ A hp hs (r6BoxU H) (zero_lt_one.trans_le hu₁)
    (Real.rpow_le_rpow_of_exponent_le hH'.le (by norm_num))
  have he₀ := r4_zero_e_pos (zero_lt_one.trans hH) N
  have he₁ : 1 ≤ (r4ZeroE H N : ℝ) := by exact_mod_cast he₀
  have he₂ : (e:ℝ) ≤ 2*r4ZeroE H N := by exact_mod_cast (r4_zero_aux_mem he).2
  have hfb := r6_box_fb hH' hu₁ (hmn M N A₀ A hp) hp hs he₀ h.qde
  let K := r5WSize (r5DispShort H N) R
  have hK : 0 < K := r5_wsize_pos _ hs.rpos
  have hn : 0 < N := by have := hp.short; omega
  have hR := hs.rpos
  have hρ₀ : 0 < ρ := (pow_pos hR 2).trans_le hρ
  have hρ' : (R:ℝ)^2 ≤ ρ := by exact_mod_cast hρ
  have hKR : (K:ℝ) ≤ ρ := by
    exact_mod_cast (r6_T_size (r5DispShort H N) hs.rpos).1.trans
      ((Nat.le_self_pow (by decide : 2 ≠ 0) R).trans hρ)
  obtain ⟨hc₀,hc₁,hc₂⟩ := r5_centers_range h.nlarge hc
  have hc₃ : (N:ℝ)*K ≤ 4*C := by
    change N*K/2 ≤ C at hc₁
    exact_mod_cast (show N*K ≤ 4*C by omega)
  have hc₄ : (C:ℝ) ≤ 3*((N:ℝ)*K) := by exact_mod_cast hc₂
  simp only [r6DispY,Nat.cast_mul,Nat.cast_ofNat] at hU hV
  have hz := r6_box_zsq hH₀ (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) hu' (by positivity) hV₀ hU hV he₂ hρ' hc₃ hfb
  have h₁ := r6_box_left (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) hu' (by positivity) hU he₂ (r6_box_E H N hu₁) hc₄ hKR
  have h₂ := r6_box_right hH₀ (by positivity) (by positivity) (by positivity)
    hu' he₁ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hV hρ' hfb (r6_box_NK hH' hp hs)
  rw [Nat.cast_mul,← r6_box_pow12,← r6_box_pow13,← r6_box_pow50]
  refine ⟨⟨h₁,h₂⟩,hz,?_⟩
  intro D' hd
  rw [r16BoxL,← r6_box_pow100]
  exact r16_box_factor k (by unfold H; norm_cast) hH₀ (by positivity) (by positivity)
    hρ' (by positivity) hu' hpoly hU₀ hV₀ hz h₁ h₂ hd

theorem r16_input_packet {k N C e ρ σ z : ℕ} {U V : ℝ} {t τ : ℤ} {S T : Finset ℕ}
    (h : R15ProjectedInput k) (hm : 1 ≤ r6ProjWidth (2^k))
    (hn : 0 < N) (hN : N ≤ 2^k) (hc : 0 < C) (hC : C ≤ (2^k)^3)
    (he : e = 1 ∨ Nat.Prime e) (he' : (e:ℝ) ≤ 4*(r6BoxU (2^k))^4)
    (ho : Odd e) (hρ : Odd ρ) (hσ : Odd σ) (hr : ρ.Coprime σ) (hr' : ρ.Coprime e)
    (hs : σ.Coprime e) (hz : z = 1 ∨ z = e) (hz' : 0 < z)
    (hodd : Odd (ρ*(z*σ))) (hcop : ρ.Coprime (z*σ))
    (hlevel : ((ρ*(z*σ):ℕ):ℝ)^2 ≤ 2^k/4)
    (ht : t = 1 ∨ t = -1) (hτ : τ = 1 ∨ τ = -1)
    (hU : U < (2:ℝ)^k) (hV : V < (2:ℝ)^k)
    (hu : U ≤ r6DispY N e C (r6BoxU (2^k)) σ)
    (hur : U ≤ r6ProjWidth (2^k) * (ρ*σ:ℕ)) (hvr : V ≤ r6ProjWidth (2^k) * (ρ*σ:ℕ))
    (hb : ((2^k:ℕ):ℝ)*U*V/((σ:ℝ)^2*(C:ℝ)^2*ρ) ≤ ((2^k:ℕ):ℝ)^(13/1000000:ℝ))
    (hS : freqBox S U) (hT : freqBox T V) :
    R6SpectralPacket k ρ σ e z N C t τ U V (1/4) (r6SpectralFee (2^k)) S T := by
  exact r6_packet_of_projected hodd.pos hm (r6_proj_width_reindex hz' hur)
    (r6_proj_width_reindex hz' hvr)
    (h N C e ρ σ z hn hN hc hC he he' ho hρ hσ hr hr' hs hz hz' hodd hcop hlevel
      t τ ht hτ U V hU hV hu hur hvr hb S T hS hT)

set_option maxHeartbeats 1200000 in
theorem r16_local_from_projected (P : ℕ) :
    ∀ᶠ k : ℕ in atTop,
    let H : ℕ := 2^k
    ∀ (M N Q D R : ℕ) (A₀ A : ℕ → ℝ),
      R4Physical H P M N A₀ A → R4Scale H (r4X H N) Q D R →
      R15ProjectedInput k →
      R6LocalBoxes k M N Q D R (r6BoxU H) (fun _ C => r16BoxL H R C) := by
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [r16_box_all P, ht.eventually r6_disp_ranges, ht.eventually r6_spectral_fee,
    ht.eventually (r4_E_large.eventually_ge_atTop 2), ht.eventually_ge_atTop 3]
    with k hbox hrange hfee hE hh H M N Q D R A₀ A hp hs hi
  change 3 ≤ H at hh
  have hH : (1:ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have hu₀ : 1 ≤ r6BoxU H := Real.one_le_rpow hH (by norm_num)
  have h := hrange P M N Q D R A₀ A hp hs (r6BoxU H) (zero_lt_one.trans_le hu₀)
    (Real.rpow_le_rpow_of_exponent_le hH (by norm_num))
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  have hN : N ≤ H := (Nat.le_mul_of_pos_left N (hn.trans_le hp.order)).trans hp.upper
  have hR : R ≤ H := (Nat.le_mul_of_pos_left R (by decide : 0 < 2)).trans h.rmax
  have hb := hbox M N Q D R A₀ A hp hs
  refine r6_boxes_of_spectral (E := fun _ _ _ _ _ _ => r6SpectralFee H)
    (θ := 1/4) hE hs.rpos hn h (by norm_num) ?_ ?_
  · intro e he C hc ρ hρ σ hσ U V hu hv _ _ hU hV
    have hσ' := (r5_wsize_pos _ hs.rpos).trans_le (mem_Icc.mp hσ).1
    exact (hb e he C hc ρ σ (mem_Icc.mp hρ).1 hσ' U V hu.le hv.le hU hV).2.2 _ hfee.2
  · intro e he ho C hc hc' ρ hρ σ hσ ho₁ ho₂ hcop hρe hσe z hz hz' hodd hcop' hlev
      t τ htt hτ U V hU hV hu hv S T hS hT
    have hu' : 0 ≤ U := (by norm_num : (0:ℝ) ≤ 1/2).trans hS.1
    have hv' : 0 ≤ V := (by norm_num : (0:ℝ) ≤ 1/2).trans hT.1
    obtain ⟨⟨hur,hvr⟩,hzsq,_⟩ := hb e he C hc ρ σ (mem_Icc.mp hρ).1 ho₂.pos U V hu' hv' hu hv
    have hC : C ≤ H^3 :=
      (r5_centers_range h.nlarge hc).2.2.trans ((Nat.mul_le_mul hh
        (Nat.mul_le_mul hN ((r6_T_size _ hs.rpos).1.trans hR))).trans_eq (by ring))
    have he' : (e:ℝ) ≤ 4*(r6BoxU H)^4 := by
      have h₁ : (e:ℝ) ≤ 2*r4ZeroE H N := by exact_mod_cast (r4_zero_aux_mem he).2
      linarith only [h₁,r6_box_E H N hu₀]
    exact r16_input_packet hi hfee.1 hn hN hc' hC (r6_aux_prime he) he' ho ho₁ ho₂ hcop hρe
      hσe hz hz' hodd hcop' hlev htt hτ hU hV hu hur hvr hzsq hS hT

theorem r16_good_projected (P T : ℕ) :
    ∀ᶠ k : ℕ in atTop,
    let H : ℕ := 2^k
    ∀ (J M N Q D R : ℕ) (A₀ A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ),
      R4Physical H P M N A₀ A → R4Scale H (r4X H N) Q D R → R4Lambda J D R H ell →
      R15ProjectedInput k →
      r5GoodCost H M N Q D R A ell ≤
        r6DispCost H M N Q D R J k T (r6BoxU H) (fun _ C => r16BoxL H R C) := by
  filter_upwards [r16_local_from_projected P,
    r6_good_main T (η := 1/1000000) (by norm_num) (by norm_num)]
    with k hloc h H J M N Q D R A₀ A ell hp hs hv hi
  exact h J P M N Q D R A₀ A ell hp hs hv (fun _ C => r16BoxL H R C)
    (fun _ _ => r16_box_l_nonneg _ _ _) (hloc M N Q D R A₀ A hp hs hi)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R16FarPay

-/
set_option maxHeartbeats 900000 in
set_option maxRecDepth 4000 in
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def R6Axis.quarter (x : R6Axis) := 1/10000 + 2*(x.n+x.w-x.r)/4+2*r6ι
def R6Axis.cheap (x : R6Axis) : Prop :=
  x.n+x.r-x.a+x.y/2+x.r+x.t+x.quarter+x.f/2+x.b+x.r+x.t+50*r6ι ≤ x.z-1600*r6ι

set_option maxHeartbeats 1000000 in
theorem R6Axis.cheap_of_far (x : R6Axis)
    (hf : 401/1000 ≤ x.n ∧ x.n < 4399/10000 ∨ 481/1000 ≤ x.n) : x.cheap := by
  have hq := x.q1
  have hr := x.r1
  have hd := x.d1
  rcases x.cut with ⟨h,hw,ht,ha,hu⟩|⟨h,hw,ht,ha,hu⟩
  · rw [hbSplit,ite_eq_left h] at hq hr
    simp only [cheap,quarter,f,b,y,z,r6ι,r6η] at *
    rcases hf with h|h <;> linarith
  · rw [hbSplit,ite_eq_right (not_lt.mpr h)] at hq hr
    simp only [cheap,quarter,f,b,y,z,r6ι,r6η] at *
    rcases hf with h'|h' <;> linarith
variable {H M N Q D R F B K T e C k J : ℕ} {s : Bool} {x : R6Axis}
  [hh : R6Large H]

theorem r16_fit_box (h : R6Fit H M N Q D R s x) (hc : C ≤ 3*(N*r5WSize s R)) :
    R6Up H (r16BoxL H R C) x.quarter := by
  have hR : (H:ℝ)^(x.r*2) ≤ (R:ℝ)^2 := by
    rw [mul_two,Real.rpow_add r6_pos,h.r,sq]
  have hv := (r6_exact H (1/10000)).times
    ((((r6_fit_C h hc).power 2).over hR).realPower (by norm_num : (0:ℝ) ≤ 1/4))
  exact hv.raise (by unfold R6Axis.quarter r6ι;norm_num;linarith)
theorem r16_cost_off (hx : x.cheap) (hk : H = 2^k) (hl : R6Slow H k J) (h : R6Fit H M N Q D R s x)
    (hf : R6Up H F x.f) (hb : R6Up H B x.b)
    (he : e ∈ r4Aux H N) (hc : C ≤ 3*(N*r5WSize s R)) :
    R6Up H (r6OffCost F B R (r5WSize (!s) R) (r5WSize s R) e k
      (r6DispM N e C (r5WSize (!s) R) ((H:ℝ)^r6η)) N (1/(H:ℝ)^2) (2*r16BoxL H R C))
      (x.z-1598*r6ι) := by
  have hR := r6_from_eq h.r
  have hT := r6_from_eq h.t
  have hN := r6_from_eq h.n
  have hW := r6_from_eq h.w
  have hE := (r6_fit_e h he).1
  have hX := r6_real_height hf hb hR hT hW
  have hY : R6Up H (2^k:ℕ) 1 := by rw [← hk];exact ⟨by positivity,by simp⟩
  have hτ := hl.tau (2^k*r3Height B F R (r5WSize (!s) R) (r5WSize s R))
    (by rw [Nat.cast_mul];exact (hY.times hX).raise (by norm_num))
  have hc₆ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 64) le_rfl
  have h₁ := ((((hc₆.times hf).times (hb.power 2)).times (hR.power 2)).times (hT.power 2)).times
    (((((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times (hN.times hl.integral)).over hE).times hτ)
  have h₂ := h₁.raise (b := x.z-1600*r6ι) (by norm_num;linarith only [x.zero,r6_ιpos])
  have h₃ := r6_energy hl hf hb h.r h.t hW
  have h₄ := (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times (r16_fit_box h hc)).times (r6_fit_M' h he hc).root
  have h₅ := hl.index.of_le (by positivity : (0:ℝ) ≤ k+1) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have h₆ := ((((hN.times (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times hR)).over hE).times
    ((((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times (h₅.power 2)).times h₄)).times ((((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num))).times hR).times hT)).times h₃
  have h₇ := h₆.raise (b := x.z-1600*r6ι) (by norm_num;unfold R6Axis.cheap at hx;linarith only [hx,r6_ιpos])
  have h₈ : R6Up H (1/(H:ℝ)^2) (0-2) :=
    (r6_unit H).over (by norm_num : (H:ℝ)^(2:ℝ) ≤ (H:ℝ)^2)
  have h₉ := h₈.plus h₇ (by unfold r6ι;linarith [x.z0]) le_rfl
  exact (h₂.plus h₉ (by linarith only [r6_ιpos]) le_rfl).raise (by linarith)

theorem r16_cost_geo (hx : x.cheap) (hk : H = 2^k) (hl : R6Slow H k J) (h : R6Fit H M N Q D R s x)
    (hf : R6Up H F x.f) (hb : R6Up H B x.b)
    (he : e ∈ r4Aux H N) (hc : C ≤ 3*(N*r5WSize s R)) :
    R6Up H (r6GeoCost s N R e F B C k
      (r6DispM N e C (r5WSize (!s) R) ((H:ℝ)^r6η)) (1/(H:ℝ)^2) (2*r16BoxL H R C))
      (x.z-1596*r6ι) := by
  have hR := r6_from_eq h.r
  have hT := r6_from_eq h.t
  have hN := r6_from_eq h.n
  have hE := (r6_fit_e h he).1
  have hX := (hb.times (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times hR)).times (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times hT)
  have hτ := hl.tau (B * (2*R) * (2*r5WSize (!s) R))
    (by push_cast; exact hX.raise (by unfold r6ι;linarith [x.b2,x.r2,x.wt,x.w0]))
  have h₁ := (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times (r6_fit_C h hc)).plus (r6_unit H) le_rfl
    (by linarith [x.w0,x.nr.1,r6_ιpos])
  have h₃ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
  have h₄ := ((h₃.times hN).over hE).of_le (Nat.cast_nonneg (α := ℝ) ((3*N)/e))
    (by refine Nat.cast_div_le.trans ?_;push_cast;exact le_rfl)
  have h₅ := h₄.plus (r6_unit H) le_rfl (by linarith [x.n1,r6_ιpos])
  have h₆ := h₁.times h₅
  have h₇ : R6Up H (((2*C+1)*((3*N)/e+1):ℕ):ℝ) (x.n+x.w+x.n-x.a+5*r6ι) := by
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
    exact h₆.raise (by linarith)
  have h₈ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 8) (by norm_num)
  have h₉ := (((((h₈.times hf).times hb).times hR).times hT).times (hτ.power 2)).times h₇
  have h₁₀ := ((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times (r16_cost_off hx hk hl h hf hb he hc)
  exact (h₉.plus h₁₀ (by norm_num;linarith only [x.diag,r6_ιpos]) le_rfl).raise (by linarith)
theorem r16_cost_square (hx : x.cheap) (hk : H = 2^k) (hl : R6Slow H k J) (h : R6Fit H M N Q D R s x)
    (hf : R6Up H F x.f) (hb : R6Up H B x.b)
    (hn : 20 ≤ N*r5WSize s R) (he : e ∈ r4Aux H N) :
    R6Up H (r5SquareBound s H N R e (fun C =>
      r6GeoCost s N R e F B C k
      (r6DispM N e C (r5WSize (!s) R) ((H:ℝ)^r6η)) (1/(H:ℝ)^2) (2*r16BoxL H R C)))
      (x.z-1591*r6ι) := by
  unfold r5SquareBound
  rw [show x.z-1591*r6ι = r6ι+(4*r6ι+(x.z-1596*r6ι)) by ring]
  exact r6_sum_up (r6_centers _) fun C hc => (r6_color_cost hk hl h e).times
    (r16_cost_geo hx hk hl h hf hb he (r5_centers_range hn hc).2.2)
theorem r16_cost_total (hx : x.cheap) (hk : H = 2^k) (hl : R6Slow H k J)
    (h : R6Fit H M N Q D R (r5DispShort H N) x)
    (hg : R6DispRanges H M N Q D R (r6BoxU H)) :
    R6Up H (r6DispCost H M N Q D R J k 2 (r6BoxU H) (fun _ C => r16BoxL H R C))
      (x.v-740*r6ι) := by
  have hD := (r6_from_eq h.d).of_le (Nat.cast_nonneg (α := ℝ) (r4Ds H D).card)
    (Nat.cast_le.mpr ((card_filter_le _ _).trans (r6_band_card D)))
  have hE := (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times h.e').of_le (Nat.cast_nonneg (α := ℝ) (r4Aux H N).card)
    (by exact_mod_cast r5_bad_aux_card H N)
  have hf := r6_fit_F h hg
  have hb := r6_fit_B h
  unfold r6DispCost
  dsimp only
  apply R6Up.raise (a := x.d+((r6ι+(x.a+r6ι))+(x.v-x.d-x.a-750*r6ι)))
  · exact r6_sum_up hD fun d hd => r6_sum_up hE fun e he =>
      r6_cost_phys hl h hf hd (r16_cost_square hx hk hl h hf hb hg.nlarge he)
  · linarith only [r6_ιpos]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R16Middle

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

  
def R6Axis.middle (x : R6Axis) : Prop :=
  (x.n < 401/1000 ∨ (4399/10000 ≤ x.n ∧ x.n < 481/1000)) ∧ ¬x.cheap

theorem R6Axis.middle_of_not_cheap (x : R6Axis) (h : ¬x.cheap) : x.middle := by
  refine ⟨?_,h⟩
  have hf := mt x.cheap_of_far h
  push Not at hf
  by_cases h' : x.n < 401/1000
  · exact Or.inl h'
  exact Or.inr ⟨hf.1 (not_lt.mp h'),hf.2⟩

def R16Middle : Prop := ∀ J P : ℕ, ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
  ∀ [R6Large H], R6Slow H k J → ∀ (M N Q D R : ℕ) (A₀ A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ),
    R4Physical H P M N A₀ A → R4Scale H (r4X H N) Q D R → R4Lambda J D R H ell →
    R6DispRanges H M N Q D R (r6BoxU H) →
    ∀ x : R6Axis, R6Fit H M N Q D R (r5DispShort H N) x → x.middle →
      r5GoodCost H M N Q D R A ell ≤ (H:ℝ)^(x.v-740*r6ι)

theorem frozen_of_middle (h : R16Middle) : Frozen := by
  apply frozen_of_good_pairs
  intro J P a
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [ht.eventually r6_large,ht.eventually r6_disp_ranges,r6_slow J,
    hu.eventually (abl_eventually_logPower_mul_le_rpow P (C := 4) (by norm_num) r6_ιpos),
    hu.eventually (abl_eventually_logPower_mul_le_rpow a (C := 1) one_pos r6_ιpos),
    h J P,r16_good_projected P 2,r15_projected]
    with k hh' hr hl hP ha hm hi hq H M N A₀ A hp Q D R hs ell hv
  have : R6Large H := hh'
  obtain ⟨x,hx⟩ := r6_fit hp hs hP
  have hg := hr P M N Q D R A₀ A hp hs (r6BoxU H)
    (Real.rpow_pos_of_pos r6_pos _) (r6_mono (by norm_num : (1/1000000:ℝ) ≤ 1/1000))
  apply le_trans _ (r6_cost_pay hx (by simpa only [Function.comp_apply,one_mul] using ha))
  by_cases hc : x.cheap
  · exact (hi J M N Q D R A₀ A ell hp hs hv hq).trans (r16_cost_total hc rfl hl hx hg).le
  exact hm hl M N Q D R A₀ A ell hp hs hv hg x hx (x.middle_of_not_cheap hc)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R15SpecPacket

-/
section
open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

variable {ι : Type} [Fintype ι] {N : ℕ} [NeZero N] {ε : ℤ} {F : ℝ → ℂ}

def seed (N : ℕ) (ε : ℤ) (F : ℝ → ℂ) (n : ℕ) :=
  cuspPoincareSeries N (ε*n) (scaledPoincareProfile (2*Real.pi*n) F)

def cost (N : ℕ) (ε : ℤ) (F : ℝ → ℂ) (S : Finset ℕ) (c : ℕ → ℂ) :=
  ∫ z, ‖∑ n ∈ S, c n * seed N ε F n z‖^2 ∂levelMeasure N

def transform (F : ℝ → ℂ) (K : ℝ → ℝ) :=
  ∫ u in Ioi (0:ℝ), F u * (K u : ℂ) / (u : ℂ)

theorem seed_memLp {a b : ℝ} (hF : Continuous F) (ha : 0 < a)
    (hs : ∀ u ∉ Icc a b, F u = 0) {n : ℕ} (hn : 0 < n) :
    MemLp (seed N ε F n) 2 (levelMeasure N) := by
  have hm : 0 < 2*Real.pi*n := by positivity
  exact cuspPoincare_memLp N _ (scale_continuous _ hF) (div_pos ha hm) (scale_support hm hs)

omit [NeZero N] in
theorem packet_mass {S : Finset ℕ} {P : ℕ → Lp ℂ 2 (levelMeasure N)}
    (hP : ∀ n ∈ S, (P n : ℍ → ℂ) =ᵐ[levelMeasure N] seed N ε F n) (c : ℕ → ℂ) :
    ‖∑ n ∈ S, c n • P n‖^2 = cost N ε F S c := by
  let L := ∑ n ∈ S, c n • P n
  rw [← real_inner_self_eq_norm_sq L,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [l2_finite_packet hP c] with z hz
  rw [real_inner_self_eq_norm_sq]
  exact congrArg (fun x : ℂ => ‖x‖^2) hz

omit [NeZero N] in
theorem packet_vector {f : ι → ℍ → ℂ} (hf : maassFamily N f) (c : ι → ℂ) :
    ∃ U : Lp ℂ 2 (levelMeasure N), (U : ℍ → ℂ) =ᵐ[levelMeasure N] maassPacket f c ∧
      ‖U‖^2 = ∑ i, ‖c i‖^2 := by
  have hc : Continuous (maassPacket f c) :=
    continuous_finsetSum _ (fun i _ => continuous_const.mul (hf.1 i))
  have h : MemLp (maassPacket f c) 2 (levelMeasure N) := by
    apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    refine ⟨(hc.norm.pow 2).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    exact (hf.2.2 c).trans_lt ENNReal.ofReal_lt_top
  let U := h.toLp _
  refine ⟨U,h.coeFn_toLp,?_⟩
  apply (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)).mp
  rw [l2_norm_lintegral,← hf.2.2 c]
  refine lintegral_congr_ae ?_
  filter_upwards [h.coeFn_toLp] with z hz
  rw [show U z = _ from hz]

theorem one_transform {f : ℍ → ℂ} {B : ℕ → ℂ} {K : ℝ → ℝ}
    (hc : Continuous f) (he : whittakerTable f ε B K)
    {a b : ℝ} (hF : Continuous F) (ha : 0 < a)
    (hs : ∀ u ∉ Icc a b, F u = 0) {n : ℕ} (hn : 0 < n) :
    (∫ z, cutSeed (ε*n) (scaledPoincareProfile (2*Real.pi*n) F) z * conj (f z)) =
      conj (B n) * transform F K := by
  have hm : 0 < 2*Real.pi*n := by positivity
  rw [cutSeed_coeff _ (scale_continuous _ hF) (div_pos ha hm) (scale_support hm hs) hc,
    transform,← scaledPoincareProfile_pair_whittaker hm F (fun u => (K u:ℂ)),← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  rw [he n hn y hy,map_mul,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,
    Complex.real_smul,Complex.real_smul]
  ring

theorem packet_transform {f : ι → ℍ → ℂ} {B : ι → ℕ → ℂ} {K : ι → ℝ → ℝ}
    (hf : maassFamily N f) (he : ∀ i, whittakerTable (f i) ε (B i) (K i))
    {a b : ℝ} (hF : Continuous F) (ha : 0 < a)
    (hs : ∀ u ∉ Icc a b, F u = 0) {n : ℕ} (hn : 0 < n)
    (c : ι → ℂ) {U P : Lp ℂ 2 (levelMeasure N)}
    (hu : (U : ℍ → ℂ) =ᵐ[levelMeasure N] maassPacket f c)
    (hp : (P : ℍ → ℂ) =ᵐ[levelMeasure N] seed N ε F n) :
    ⟪U,P⟫_ℂ = ∑ i, conj (c i) * (conj (B i n) * transform F (K i)) := by
  have hm : 0 < 2*Real.pi*n := by positivity
  have hi : atLevel N (maassPacket f c) := by
    intro g hg z
    apply sum_congr rfl
    intro i _
    exact congrArg (c i * ·) (hf.2.1 i (gamma0PermHom N ⟨g,hg⟩) z)
  have hc : Continuous (maassPacket f c) :=
    continuous_finsetSum _ (fun i _ => continuous_const.mul (hf.1 i))
  have h0 := scale_continuous (2*Real.pi*n) hF
  have h1 := div_pos ha hm
  have h2 := scale_support hm hs
  rw [cutSeed_l2_pair h1 h2 hi (cutSeed_int (ε*n) h0 h1 h2 hc) hu hp]
  simp only [maassPacket,map_sum,map_mul,mul_sum]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun i _ => ?_
    simp_rw [mul_left_comm _ (conj (c i)),integral_const_mul,one_transform (hf.1 i) (he i) hF ha hs hn]
  · intro i _
    simp_rw [mul_left_comm _ (conj (c i))]
    exact (cutSeed_int _ h0 h1 h2 (hf.1 i)).const_mul _

theorem maass_packet {f : ι → ℍ → ℂ} {B : ι → ℕ → ℂ} {K : ι → ℝ → ℝ}
    (hf : maassFamily N f) (he : ∀ i, whittakerTable (f i) ε (B i) (K i))
    {a b : ℝ} (hF : Continuous F) (ha : 0 < a)
    (hs : ∀ u ∉ Icc a b, F u = 0)
    {S : Finset ℕ} (hS : ∀ n ∈ S, 0 < n) (c : ℕ → ℂ) :
    (∑ i, ‖amplitude B S c i * transform F (K i)‖^2) ≤ cost N ε F S (fun n => conj (c n)) := by
  classical
  let P (n : ℕ) : Lp ℂ 2 (levelMeasure N) := if h : n ∈ S then
    (seed_memLp (N:=N) (ε:=ε) hF ha hs (hS n h)).toLp _ else 0
  have hp (n : ℕ) (h : n ∈ S) : (P n : ℍ → ℂ) =ᵐ[levelMeasure N] seed N ε F n := by
    rw [show P n = _ from dite_eq_left h]
    exact MemLp.coeFn_toLp _
  let d i := conj (amplitude B S c i) * transform F (K i)
  let L := ∑ n ∈ S, conj (c n) • P n
  obtain ⟨U,hu,hU⟩ := packet_vector hf d
  have hU' : (∑ i, ‖amplitude B S c i * transform F (K i)‖^2) = ‖U‖^2 := by
    simp only [hU,d,norm_mul,Complex.norm_conj]
  have hprod : ⟪U,L⟫_ℂ = ((‖U‖^2 : ℝ) : ℂ) := by
    rw [hU,Complex.ofReal_sum]
    unfold L
    rw [inner_sum]
    calc
      _ = ∑ n ∈ S, ∑ i, conj (c n) *
          (conj (d i) * (conj (B i n) * transform F (K i))) := by
        refine sum_congr rfl fun n hn => ?_
        rw [inner_smul_right,packet_transform hf he hF ha hs (hS n hn) d hu (hp n hn),mul_sum]
      _ = _ := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [Complex.sq_norm,← Complex.mul_conj]
        conv_rhs => lhs; unfold d amplitude; rw [map_sum,sum_mul]
        rw [sum_mul]
        simp_rw [map_mul]
        exact sum_congr rfl fun n _ => by ring
  rw [hU',← packet_mass hp]
  have hh := norm_inner_le_norm (𝕜 := ℂ) U L
  rw [hprod,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at hh
  have hh' : ‖U‖ ≤ ‖L‖ := by nlinarith [norm_nonneg L]
  exact pow_le_pow_left₀ (norm_nonneg _) hh' 2

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

/- Source module R15SpecSmooth

-/
section
open Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

open scoped ContDiff Topology
open Complex

def cutoff : ContDiffBump (0 : ℝ) := ⟨8-1/256,8,by norm_num,by norm_num⟩
def hat (s : ℝ) := cutoff s * (1-s^2/64)
def profile (T d x : ℝ) : ℂ :=
  if 0 < x then (hat (Real.log (x/d)) : ℂ) * spectralPhase T (Real.log (x/d)) else 0

theorem hat_smooth : ContDiff ℝ ∞ hat :=
  cutoff.contDiff.mul (by fun_prop)

theorem hat_zero {s : ℝ} (hs : s ∉ Icc (-8:ℝ) 8) : hat s = 0 := by
  have h : 8 ≤ |s| := le_of_not_gt fun h => hs (abs_le.mp h.le)
  rw [hat,cutoff.zero_of_le_dist (by rw [dist_zero_right,Real.norm_eq_abs]; exact h),zero_mul]

theorem hat_close {s : ℝ} (hs : s ∈ Icc (-8:ℝ) 8) :
    0 ≤ hat s ∧ hat s ≤ logHat s ∧ logHat s - hat s ≤ 1/256 := by
  have hl : 0 ≤ 1-s^2/64 := by nlinarith [hs.1,hs.2]
  rw [logHat,max_eq_right hl,hat]
  refine ⟨mul_nonneg cutoff.nonneg hl,mul_le_of_le_one_left hl cutoff.le_one,?_⟩
  by_cases h : |s| ≤ 8-1/256
  · rw [cutoff.one_of_mem_closedBall (by rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]; exact h)]
    linarith
  · have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8-1/256) (not_le.mp h).le 2
    rw [sq_abs] at ht
    linarith [mul_nonneg (cutoff.nonneg (x:=s)) hl]

theorem profile_eq (T : ℝ) {d : ℝ} (hd : 0 < d) (s : ℝ) :
    profile T d (d*Real.exp s) = (hat s : ℂ)*spectralPhase T s := by
  rw [profile,ite_eq_left (by positivity),mul_comm d,mul_div_cancel_right₀ _ hd.ne',Real.log_exp]

theorem profile_support (T : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ x ∉ Icc (d*Real.exp (-8)) (d*Real.exp 8), profile T d x = 0 := by
  intro x hx
  by_cases h : 0 < x
  · have hx' : Real.log (x/d) ∉ Icc (-8:ℝ) 8 := by
      intro he
      have he₁ := Real.exp_le_exp.mpr he.1
      have he₂ := Real.exp_le_exp.mpr he.2
      rw [Real.exp_log (div_pos h hd)] at he₁ he₂
      exact hx ⟨by rw [mul_comm];exact (le_div_iff₀ hd).mp he₁,
        by rw [mul_comm];exact (div_le_iff₀ hd).mp he₂⟩
    rw [profile,ite_eq_left h,hat_zero hx',Complex.ofReal_zero,zero_mul]
  · simp [profile,h]

theorem profile_smooth (T : ℝ) {d : ℝ} (hd : 0 < d) : ContDiff ℝ ∞ (profile T d) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : 0 < x
  · have hl : ContDiffAt ℝ ∞ (fun x : ℝ => Real.log (x/d)) x :=
      (Real.contDiffAt_log.mpr (div_pos hx hd).ne').comp x (contDiffAt_id.div_const d)
    have hp : ContDiff ℝ ∞ (fun s : ℝ => (hat s : ℂ)*spectralPhase T s) :=
      (Complex.ofRealCLM.contDiff.comp hat_smooth).mul ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp)
    apply (hp.contDiffAt.comp x hl).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [profile,hy]
  · have hh : x < d * Real.exp (-8) :=
      lt_of_le_of_lt (not_lt.mp hx) (by positivity)
    apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hh] with y hy
    exact profile_support T hd y (fun h => (not_lt_of_ge h.1) hy)

theorem integral_log_height_change {center : ℝ} (hc : 0 < center) (F : ℝ → ℂ) :
    (∫ x in Ioi (0 : ℝ), F x / (x : ℂ)) = ∫ s : ℝ, F (center * Real.exp s) := by
  let G (s : ℝ) := center * Real.exp s
  let f (x : ℝ) := F x / (x : ℂ)
  have hG (s : ℝ) : 0 < G s := by unfold G; positivity
  have hD (s : ℝ) : HasDerivAt G (G s) s := (Real.hasDerivAt_exp s).const_mul center
  have hMono : MonotoneOn G univ := fun _ _ _ _ huv =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr huv) hc.le
  have hImage : G '' univ = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨s, _, rfl⟩
      exact hG s
    · intro hx
      refine ⟨Real.log (x / center), mem_univ _, ?_⟩
      dsimp only [G]
      rw [Real.exp_log (div_pos (show 0 < x from hx) hc), mul_comm, div_mul_cancel₀ _ hc.ne']
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ
    (fun s _ => (hD s).hasDerivWithinAt) hMono f
  rw [hImage, setIntegral_univ] at h
  change (∫ x in Ioi (0 : ℝ), f x) = _
  rw [h]
  apply integral_congr_ae
  filter_upwards with s
  dsimp only [f]
  rw [Complex.real_smul, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hG s).ne')]

theorem integral_eq_log_box {f : ℝ → ℂ} (hf : ∀ s ∉ Icc (-8 : ℝ) 8, f s = 0) :
    (∫ s : ℝ, f s) = ∫ s in (-8 : ℝ)..8, f s := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf, intervalIntegral.integral_of_le (by norm_num),
    integral_Icc_eq_integral_Ioc]

theorem transform_profile (T : ℝ) {d : ℝ} (hd : 0 < d) (K : ℝ → ℝ) :
    transform (profile T d) K = ∫ s in logBox, (hat s : ℂ)*spectralPhase T s*(K (d*Real.exp s):ℂ) := by
  unfold transform
  rw [integral_log_height_change hd]
  simp_rw [profile_eq T hd]
  rw [integral_eq_log_box,intervalIntegral.integral_of_le (by norm_num)]
  · rfl
  · intro s hs
    simp [hat_zero hs]

theorem transform_ordinary (F : ℝ → ℂ) (t : ℝ) :
    transform F (ordinaryK t) = (Real.sqrt (Real.cosh (Real.pi*t)) : ℂ) * ordinaryPoincareTransform t F := by
  rw [transform,ordinaryPoincareTransform,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [ordinaryK,Complex.ofReal_mul,eisensteinBesselK_imaginary t hx]
  ring

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

/- Source module R15SeedBasic

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal.Petersson
noncomputable section

def peak (D θ : ℝ) : ℝ := (max 1 (D*|θ-(round θ:ℝ)|))⁻¹

theorem peak_pos (D θ : ℝ) : 0 < peak D θ :=
  inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

theorem peak_le_one (D θ : ℝ) : peak D θ ≤ 1 :=
  inv_le_one_of_one_le₀ (le_max_left _ _)

structure SeedRegular (w : ℝ → ℂ) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  support : ∀ x : ℝ, 2 < |x| → w x = 0
  bound : ∀ x : ℝ, ‖w x‖ ≤ K
  lip : ∀ x y : ℝ, ‖w y - w x‖ ≤ K*|y-x|
  variation : ∃ V : ℝ → ℝ, Monotone V ∧ (∀ x, 0 ≤ V x ∧ V x ≤ K) ∧
    ∀ x y a : ℝ, x ≤ y → 0 ≤ a → ‖(w (y+a) - w y) - (w (x+a) - w x)‖ ≤
      a*(V (y+a)-V x)

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R15SeedVariation

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal.Petersson
noncomputable section

theorem seed_phase_add (m n : ℤ) (θ : ℝ) :
    cuspPhase (m+n) θ = cuspPhase m θ * cuspPhase n θ := by
  unfold cuspPhase
  rw [← Complex.exp_add,Int.cast_add]
  congr 1
  ring

theorem seed_phase_norm (m : ℤ) (θ : ℝ) : ‖cuspPhase m θ‖ = 1 := by
  rw [cuspPhase,Complex.norm_exp]
  simp

theorem seed_phase_lower (θ : ℝ) : |θ-(round θ:ℝ)| ≤ ‖cuspPhase 1 θ - 1‖ := by
  let t := θ-(round θ:ℝ)
  have he : cuspPhase 1 θ = Complex.exp (Complex.I * ((2*Real.pi*t:ℝ):ℂ)) := by
    rw [cuspPhase]
    have ht : 2 * (Real.pi:ℂ) * Complex.I * ((1:ℤ):ℂ) * (θ:ℂ) =
        Complex.I * ((2*Real.pi*t:ℝ):ℂ) + (round θ:ℂ)*(2*Real.pi*Complex.I) := by
      dsimp [t]
      push_cast
      ring
    rw [ht,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  have hp := Real.pi_pos
  have hπ : |Real.pi*t| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos hp]
    linarith [mul_le_mul_of_nonneg_left (abs_sub_round θ) hp.le]
  have hl := Real.mul_abs_le_abs_sin hπ
  rw [abs_mul,abs_of_pos hp,← mul_assoc,div_mul_cancel₀ _ hp.ne'] at hl
  rw [he,Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2),show 2*Real.pi*t/2=Real.pi*t by ring]
  change |t| ≤ _
  linarith [abs_nonneg t]

theorem seed_upper {E : Type*} [AddCommMonoid E] (f : ℤ → E) {a b : ℤ} (hab : a ≤ b) :
    ∑ h ∈ Icc a b, f h = (∑ h ∈ Ico a b, f h) + f b := by
  have he : Icc a b = insert b (Ico a b) := by ext x; simp only [mem_Icc,mem_insert,mem_Ico];omega
  rw [he,sum_insert (by simp), add_comm]

theorem seed_telescope {E : Type*} [AddCommGroup E] (f : ℤ → E) {a b : ℤ} (hab : a ≤ b) :
    ∑ h ∈ Ico a b, (f (h+1) - f h) = f b - f a := by
  have he : Icc a b = insert a (Ico (a+1) (b+1)) := by
    ext x; simp only [mem_Icc,mem_insert,mem_Ico];omega
  have ht := seed_upper f hab
  rw [he,sum_insert (by simp)] at ht
  rw [sum_sub_distrib,sum_Ico_add']
  exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm,add_left_comm,add_assoc] using ht)

private theorem seed_summation (f : ℤ → ℂ) {a b : ℤ} (hab : a ≤ b) (θ : ℝ) :
    (cuspPhase 1 θ - 1) * (∑ h ∈ Icc a b, cuspPhase h θ * f h) =
      cuspPhase (b+1) θ * f b - cuspPhase a θ * f a -
        ∑ h ∈ Ico a b, cuspPhase (h+1) θ * (f (h+1) - f h) := by
  have he (h : ℤ) : cuspPhase (h+1) θ * f (h+1) - cuspPhase h θ * f h =
      (cuspPhase 1 θ - 1)*(cuspPhase h θ * f h) +
      cuspPhase (h+1) θ * (f (h+1) - f h) := by
    rw [seed_phase_add]
    ring
  have ht := seed_telescope (fun h => cuspPhase h θ * f h) hab
  simp only [he,sum_add_distrib,← mul_sum] at ht
  rw [seed_upper _ hab]
  rw [seed_phase_add b]
  linear_combination ht

  
theorem seed_osc (f : ℤ → ℂ) (a b : ℤ) (θ : ℝ) {D L : ℝ} (hD : 0 ≤ D)
    (hm : ∑ i ∈ Icc a b, ‖f i‖ ≤ L)
    (hv : D * (‖f b‖ + ‖f a‖ + ∑ i ∈ Ico a b, ‖f (i+1) - f i‖) ≤ L) :
    ‖∑ h ∈ Icc a b, cuspPhase h θ * f h‖ ≤ L * peak D θ := by
  let S := ∑ h ∈ Icc a b, cuspPhase h θ * f h
  have hS : ‖S‖ ≤ L := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [norm_mul,seed_phase_norm,one_mul] using hm
  have hL := (norm_nonneg S).trans hS
  rcases le_or_gt (D*|θ-(round θ:ℝ)|) 1 with h|h
  · rw [peak,max_eq_left h,inv_one,mul_one]
    exact hS
  by_cases hab : a ≤ b
  · rw [peak,max_eq_right h.le,← div_eq_mul_inv,le_div_iff₀ (by linarith)]
    change ‖S‖ * _ ≤ L
    rw [mul_left_comm, mul_comm ‖S‖]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (seed_phase_lower θ)
      (norm_nonneg S)) hD).trans ?_
    rw [← norm_mul,show (cuspPhase 1 θ-1)*S = _ from seed_summation f hab θ]
    refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (norm_sub_le _ _) (norm_sum_le _ _))) hD).trans ?_
    simpa only [norm_mul,seed_phase_norm,one_mul] using hv
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hab),sum_empty,norm_zero]
    exact mul_nonneg hL (peak_pos _ _).le

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R15SeedSingle

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal.Petersson
noncomputable section

variable {D p r K : ℝ} {w : ℝ → ℂ}

theorem seed_sparse (S : Finset ℤ) (f : ℤ → ℂ) {T L : ℝ}
    (ht : 0 ≤ T) (hl : 0 ≤ L) (hf : ∀ i, ‖f i‖ ≤ L)
    (hw : ∀ i j, f i ≠ 0 → f j ≠ 0 → (j:ℝ)-i+1 ≤ T) :
    ∑ i ∈ S, ‖f i‖ ≤ T * L := by
  classical
  let A := S.filter fun i => f i ≠ 0
  have he : ∑ i ∈ S, ‖f i‖ = ∑ i ∈ A, ‖f i‖ := by
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi h
    have hi' : f i = 0 := not_not.mp (fun h' => h (mem_filter.mpr ⟨hi,h'⟩))
    simp [hi']
  have hc : (A.card:ℝ) ≤ T := by
    rcases A.eq_empty_or_nonempty with h|h
    · simpa only [h,card_empty,Nat.cast_zero] using ht
    let a := A.min' h
    let b := A.max' h
    have ha : a ∈ A := min'_mem A h
    have hb : b ∈ A := max'_mem A h
    have hab : a ≤ b := min'_le A b hb
    have hi : A ⊆ Icc a b := fun i hh => mem_Icc.mpr ⟨min'_le A i hh,le_max' A i hh⟩
    have hcard : ((Icc a b).card:ℝ) = b+1-(a:ℝ) := by
      exact_mod_cast Int.card_Icc_of_le a b (show a ≤ b+1 by omega)
    refine le_trans (by exact_mod_cast card_le_card hi : (A.card:ℝ) ≤ (Icc a b).card) ?_
    rw [hcard]
    linarith [hw a b (mem_filter.mp ha).2 (mem_filter.mp hb).2]
  rw [he]
  refine (sum_le_sum (s:=A) (g:=fun _ => L) (fun i _ => hf i)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc hl

theorem seed_spacing (hp : 1 ≤ D*p) (hp₀ : 0 < p) (x : ℝ)
    {i j : ℤ} {a b : ℝ} (ha : -2-a*p ≤ p*i+x) (hb : p*j+x ≤ 2+b*p) :
    (j:ℝ)-i+1 ≤ 4*D+a+b+1 := by
  apply (mul_le_mul_iff_right₀ hp₀).mp
  nlinarith only [hp,ha,hb]

theorem SeedRegular.ne (hw : SeedRegular w K) {x : ℝ} (hx : w x ≠ 0) : |x| ≤ 2 :=
  le_of_not_gt fun h => hx (hw.support x h)

theorem seed_affine (hw : SeedRegular w K) (hD : 1 ≤ D)
    (hp : 1 ≤ D*p) (hu : D*p ≤ 4) (x θ : ℝ) (a b : ℤ) :
    ‖∑ h ∈ Icc a b, cuspPhase h θ * w (p*h+x)‖ ≤ 30*K*D * peak D θ := by
  have hK := hw.nonneg
  have h₀ := zero_lt_one.trans_le hD
  have hp₀ : 0 < p := pos_of_mul_pos_right (zero_lt_one.trans_le hp) h₀.le
  let f (i : ℤ) := w (p*i+x)
  have hf (i : ℤ) (h : f i ≠ 0) : -2 ≤ p*i+x ∧ p*i+x ≤ 2 := abs_le.mp (hw.ne h)
  refine seed_osc f a b θ h₀.le ?_ ?_
  · refine (seed_sparse _ f (T:=5*D) (by positivity) hK (fun _ => hw.bound _) ?_).trans ?_
    · intro i j hi hj
      have h := seed_spacing hp hp₀ x (a:=0) (b:=0) (i:=i) (j:=j)
        (by simpa using (hf i hi).1) (by simpa using (hf j hj).2)
      linarith
    · nlinarith [mul_nonneg hK h₀.le]
  · have hΔ (i : ℤ) : ‖f (i+1) - f i‖ ≤ K*p := by
      have h := hw.lip (p*i+x) (p*((i+1:ℤ):ℝ)+x)
      rw [show p*((i+1:ℤ):ℝ)+x-(p*i+x) = p by push_cast;ring,abs_of_pos hp₀] at h
      exact h
    have hΔ₁ : ∑ i ∈ Ico a b, ‖f (i+1) - f i‖ ≤ 6*D*(K*p) := by
      refine seed_sparse _ _ (by positivity) (by positivity) hΔ ?_
      have hseg (i : ℤ) (hi : f (i+1) - f i ≠ 0) : -2-1*p ≤ p*i+x ∧ p*i+x ≤ 2+0*p := by
        by_cases hh : f i = 0
        · have h := hf (i+1) (by simpa [hh] using hi)
          push_cast at h
          constructor <;> linarith [h.1,h.2]
        · constructor <;> linarith [(hf i hh).1,(hf i hh).2]
      intro i j hi hj
      linarith [seed_spacing hp hp₀ x (hseg i hi).1 (hseg j hj).2]
    have hu' : 6*D*(K*p) ≤ 24*K := by nlinarith [mul_le_mul_of_nonneg_left hu hK]
    have htot : ‖f b‖+‖f a‖+(∑ i ∈ Ico a b, ‖f (i+1)-f i‖) ≤ 30*K := by
      have hb : ‖f b‖ ≤ K := hw.bound _
      have ha : ‖f a‖ ≤ K := hw.bound _
      linarith
    exact (mul_le_mul_of_nonneg_left htot h₀.le).trans_eq (mul_comm _ _)

theorem seed_shift (hw : SeedRegular w K) (hD : 1 ≤ D)
    {u : ℝ} (hu : u ∈ Set.Icc (1:ℝ) 4) (c θ : ℝ) (a b : ℤ) :
    ‖∑ h ∈ Icc a b, cuspPhase h θ * w ((u*h-c)/D)‖ ≤ 30*K*D * peak D θ := by
  have hp : D*(u/D) = u := mul_div_cancel₀ _ (by linarith : D ≠ 0)
  have h := seed_affine hw hD (p:=u/D) (hp.symm ▸ hu.1) (hp.symm ▸ hu.2) (-c/D) θ a b
  simp_rw [show ∀ i : ℤ, u/D*i+ -c/D=(u*i-c)/D from fun i => by ring] at h
  exact h

theorem seed_single (hw : SeedRegular w K) (hD : 1 ≤ D) (θ : ℝ) (a b : ℤ) :
    ‖∑ h ∈ Icc a b, cuspPhase h θ * w (h/D)‖ ≤ 30*K*D * peak D θ := by
  simpa only [one_mul,sub_zero] using seed_shift hw hD (u:=1) ⟨le_rfl,by norm_num⟩ 0 θ a b

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R15SeedMixed

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal.Petersson
noncomputable section
variable {D p q K : ℝ} {w : ℝ → ℂ}

theorem seed_five (V : ℤ → ℝ) (hV : ∀ i, 0 ≤ V i ∧ V i ≤ K)
    (a b : ℤ) : ∑ i ∈ Ico a b, (V (i+5) - V i) ≤ 5*K := by
  by_cases hab : a ≤ b
  · let U (i : ℤ) := V i + V (i+1) + V (i+2) + V (i+3) + V (i+4)
    have hu (i) : 0 ≤ U i ∧ U i ≤ 5*K := by
      unfold U
      constructor <;> linarith [(hV i).1,(hV i).2,(hV (i+1)).1,(hV (i+1)).2,
        (hV (i+2)).1,(hV (i+2)).2,(hV (i+3)).1,(hV (i+3)).2,(hV (i+4)).1,(hV (i+4)).2]
    have he (i) : V (i+5)-V i = U (i+1)-U i := by
      unfold U
      simp only [add_assoc]
      norm_num
      ring
    simp_rw [he]
    rw [seed_telescope U hab]
    linarith [(hu a).1,(hu b).2]
  · rw [Ico_eq_empty_of_le (le_of_not_ge hab),sum_empty]
    linarith [(hV a).1,(hV a).2]

theorem seed_mixed_variation (hw : SeedRegular w K) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hqp : q ≤ 4*p) (x : ℝ) (a b : ℤ) :
    let g (i : ℤ) := w (p*i+x+q) - w (p*i+x)
    ∑ i ∈ Ico a b, ‖g (i+1) - g i‖ ≤ q*(5*K) := by
  intro g
  obtain ⟨V,hV,hK,hvar⟩ := hw.variation
  let T (i : ℤ) := V (p*i+x)
  have ht := seed_five T (fun i => hK _) a b
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht hq)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have hl : p*i+x ≤ p*((i+1:ℤ):ℝ)+x := by push_cast;linarith
  refine (hvar _ _ _ hl hq).trans (mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl) hq)
  unfold T
  apply hV
  push_cast
  linarith

theorem seed_difference (hw : SeedRegular w K) (hD : 1 ≤ D)
    (hp : 1 ≤ D*p) (hq : 0 ≤ q) (hv : D*q ≤ 4) (x θ : ℝ) (a b : ℤ) :
    ‖∑ h ∈ Icc a b, cuspPhase h θ * (w (p*h+x+q)-w (p*h+x))‖ ≤
      50*K * peak D θ := by
  have hK := hw.nonneg
  have h₀ := zero_lt_one.trans_le hD
  have hp₀ : 0 < p := pos_of_mul_pos_right (zero_lt_one.trans_le hp) h₀.le
  have hqp : q ≤ 4*p := (mul_le_mul_iff_right₀ h₀).mp (by nlinarith only [hp,hv])
  let g (i : ℤ) := w (p*i+x+q)-w (p*i+x)
  have hg (i : ℤ) : ‖g i‖ ≤ K*q := by
    have h := hw.lip (p*i+x) (p*i+x+q)
    rw [add_sub_cancel_left,abs_of_nonneg hq] at h
    exact h
  refine seed_osc g a b θ h₀.le ?_ ?_
  · refine (seed_sparse _ _ (T:=9*D) (by positivity) (by positivity) hg ?_).trans ?_
    · have hseg (i : ℤ) (hi : g i ≠ 0) : -2-4*p ≤ p*i+x ∧ p*i+x ≤ 2+0*p := by
        by_cases h : w (p*i+x) = 0
        · have h₁ := abs_le.mp (hw.ne (show w (p*i+x+q) ≠ 0 by simpa [g,h] using hi))
          constructor <;> linarith [h₁.1,h₁.2]
        · constructor <;> linarith [(abs_le.mp (hw.ne h)).1,(abs_le.mp (hw.ne h)).2]
      intro i j hi hj
      linarith [seed_spacing hp hp₀ x (hseg i hi).1 (hseg j hj).2]
    · nlinarith only [mul_le_mul_of_nonneg_left hv hK,hK]
  · have hΔ : ∑ i ∈ Ico a b, ‖g (i+1) - g i‖ ≤ q*(5*K) :=
      seed_mixed_variation hw hp₀.le hq hqp x a b
    refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hg b) (hg a)) hΔ) h₀.le).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left hv hK,hK]

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R15SeedBound

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal.Petersson
noncomputable section

theorem seed_outer {B D L : ℝ} (hD : 1 ≤ D) (hB : D ≤ B) (hL : 0 ≤ L)
    {c d : ℤ} (hJ : ((Icc c d).card:ℝ) ≤ 5*B)
    (f : ℤ → ℂ) (hf : ∀ k, ‖f k‖ ≤ L*D) (hg : ∀ k : ℤ, ‖f (k+1)-f k‖ ≤ L)
    (φ : ℝ) : ‖∑ k ∈ Icc c d, cuspPhase k φ * f k‖ ≤ 10*L*B*D*peak D φ := by
  have hD₀ := zero_lt_one.trans_le hD
  have hB₀ := hD₀.trans_le hB
  refine seed_osc f c d φ hD₀.le ?_ ?_
  · refine (sum_le_sum (s:=Icc c d) (g:=fun _ => L*D) (fun i _ => hf i)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hJ (by positivity : 0 ≤ L*D)).trans ?_
    nlinarith only [show 0 ≤ L*B*D by positivity]
  · have hc : ((Ico c d).card:ℝ) ≤ 5*B := by
      have h := card_le_card (Ico_subset_Icc_self (a:=c) (b:=d))
      exact (Nat.cast_le.mpr h).trans hJ
    have hΔ : ∑ k ∈ Ico c d, ‖f (k+1)-f k‖ ≤ 5*B*L := by
      refine (sum_le_sum (s:=Ico c d) (g:=fun _ => L) (fun i _ => hg i)).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc hL
    have h₁ := mul_le_mul_of_nonneg_left hB hL
    rw [mul_comm D]
    apply mul_le_mul_of_nonneg_right _ hD₀.le
    nlinarith [hf c,hf d,mul_nonneg hL hB₀.le]

theorem seed_bound {w : ℝ → ℂ} {K D B u v : ℝ} (hw : SeedRegular w K)
    (hD : 1 ≤ D) (hB : D ≤ B)
    (hu : u ∈ Set.Icc (1:ℝ) 4) (hv : v ∈ Set.Icc (1:ℝ) 4)
    (θ φ : ℝ) {a b c d : ℤ} (_hI : ((Icc a b).card:ℝ) ≤ 3*B)
    (hJ : ((Icc c d).card:ℝ) ≤ 3*B) :
    ‖∑ h ∈ Icc a b, ∑ k ∈ Icc c d, cuspPhase h θ * cuspPhase k φ *
      w ((u*h-v*k)/D)‖ ≤ 1000*K*B*D * peak D θ * peak D φ := by
  have hK := hw.nonneg
  have hD₀ := zero_lt_one.trans_le hD
  have hθ := peak_pos D θ
  let f (k : ℤ) := ∑ h ∈ Icc a b, cuspPhase h θ * w ((u*h-v*k)/D)
  let L := 100*K*peak D θ
  have hL : 0 ≤ L := by unfold L; positivity
  have he : (∑ h ∈ Icc a b, ∑ k ∈ Icc c d, cuspPhase h θ * cuspPhase k φ *
      w ((u*h-v*k)/D)) = ∑ k ∈ Icc c d, cuspPhase k φ * f k := by
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    unfold f
    rw [mul_sum]
    exact sum_congr rfl (fun h _ => by ring)
  rw [he]
  have hf (k : ℤ) : ‖f k‖ ≤ L*D := by
    refine (seed_shift hw hD hu (v*k) θ a b).trans ?_
    unfold L
    nlinarith only [show 0 ≤ K*D*peak D θ by positivity]
  have hg (k : ℤ) : ‖f (k+1)-f k‖ ≤ L := by
    rw [norm_sub_rev]
    let x := -(v*((k+1:ℤ):ℝ))/D
    have huD : D*(u/D) = u := mul_div_cancel₀ _ hD₀.ne'
    have hvD : D*(v/D) = v := mul_div_cancel₀ _ hD₀.ne'
    have h := seed_difference hw hD (p:=u/D) (q:=v/D)
      (by rw [huD];exact hu.1) (div_nonneg (zero_le_one.trans hv.1) hD₀.le)
      (by rw [hvD]; exact hv.2) x θ a b
    have h₁ (i : ℤ) : u/D*i+x+v/D=(u*i-v*k)/D := by unfold x;push_cast;ring
    have h₂ (i : ℤ) : u/D*i+x=(u*i-v*((k+1:ℤ):ℝ))/D := by unfold x;ring
    simp_rw [h₁,h₂,mul_sub,sum_sub_distrib] at h
    refine h.trans ?_
    unfold L
    nlinarith only [show 0 ≤ K*peak D θ by positivity]
  refine (seed_outer hD hB hL (c:=c) (d:=d) (by linarith) f hf hg φ).trans_eq ?_
  unfold L
  ring

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R15SeedSquare

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal.Petersson
noncomputable section

def seedDiff (f : ℤ → ℂ) (i : ℤ) := f (i+1)-f i

theorem seed_diff_shift (f : ℤ → ℂ) {a b : ℤ} (hab : a ≤ b)
    (ha : f a = 0) (hb : f (b+1) = 0) (θ : ℝ) :
    (cuspPhase 1 θ - 1) * (∑ i ∈ Icc a b, cuspPhase i θ * f i) =
      -cuspPhase 1 θ * (∑ i ∈ Icc a b, cuspPhase i θ * seedDiff f i) := by
  have he (i : ℤ) : cuspPhase (i+1) θ * f (i+1) - cuspPhase i θ * f i =
      (cuspPhase 1 θ - 1)*(cuspPhase i θ * f i) +
      cuspPhase 1 θ * (cuspPhase i θ * seedDiff f i) := by
    rw [seed_phase_add,seedDiff]
    ring
  have ht := seed_telescope (fun h => cuspPhase h θ * f h) (show a ≤ b+1 by omega)
  rw [show Ico a (b+1) = Icc a b by ext i;simp <;> omega] at ht
  simp only [he,sum_add_distrib,← mul_sum,ha,hb,mul_zero,sub_zero] at ht
  linear_combination ht

  
theorem seed_osc_sq (f : ℤ → ℂ) {a b : ℤ} (hab : a ≤ b)
    (hs : ∀ i ∉ Icc a b, f i = 0) (θ : ℝ) {D L : ℝ} (hD : 0 ≤ D)
    (hm : ∑ i ∈ Icc a b, ‖f i‖ ≤ L)
    (hv : D^2 * (∑ i ∈ Icc (a-2) b, ‖seedDiff (seedDiff f) i‖) ≤ L) :
    ‖∑ h ∈ Icc a b, cuspPhase h θ * f h‖ ≤ L * peak D θ ^ 2 := by
  let S (g : ℤ → ℂ) := ∑ h ∈ Icc (a-2) b, cuspPhase h θ * g h
  have hS : ‖∑ h ∈ Icc a b, cuspPhase h θ * f h‖ ≤ L := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [norm_mul,seed_phase_norm,one_mul] using hm
  rcases le_or_gt (D*|θ-(round θ:ℝ)|) 1 with h|h
  · rw [peak,max_eq_left h,inv_one,one_pow,mul_one]
    exact hS
  have he : (∑ h ∈ Icc a b, cuspPhase h θ * f h) = S f := by
    apply sum_subset (show Icc a b ⊆ Icc (a-2) b from by intro i; simp; omega)
    intro i _ hi
    rw [hs i hi,mul_zero]
  have hd (i : ℤ) (hi : i=a-2 ∨ i=b+1) : seedDiff f i = 0 := by
    have h₁ : i+1 ∉ Icc a b := by simp <;> omega
    have h₂ : i ∉ Icc a b := by simp <;> omega
    rw [seedDiff,hs _ h₁,hs _ h₂,sub_zero]
  have hab' : a-2 ≤ b := by omega
  have hx : (cuspPhase 1 θ-1)^2 * S f =
      (-cuspPhase 1 θ)^2 * S (seedDiff (seedDiff f)) := by
    have h₁ := seed_diff_shift f hab' (hs _ (by simp <;> omega)) (hs _ (by simp)) θ
    have h₂ := seed_diff_shift (seedDiff f) hab' (hd _ (.inl rfl)) (hd _ (.inr rfl)) θ
    unfold S
    linear_combination (cuspPhase 1 θ-1)*h₁ + (-cuspPhase 1 θ)*h₂
  have hnorm := congrArg norm hx
  simp only [norm_mul,norm_pow,norm_neg,seed_phase_norm,one_pow,one_mul] at hnorm
  rw [he,peak,max_eq_right h.le,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  rw [mul_pow,mul_left_comm,mul_comm ‖S f‖]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (seed_phase_lower θ) 2) (norm_nonneg (S f))) (sq_nonneg D)).trans ?_
  rw [hnorm]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (sq_nonneg D)).trans ?_
  simpa only [norm_mul,seed_phase_norm,one_mul] using hv

theorem seed_single_sq {w : ℝ → ℂ} {K D : ℝ} (hw : SeedRegular w K)
    (hD : 1 ≤ D) (θ : ℝ) {a b : ℤ} (ha : (a:ℝ) ≤ -2*D) (hb : 2*D ≤ (b:ℝ)) :
    ‖∑ h ∈ Icc a b, cuspPhase h θ * w (h/D)‖ ≤ 30*K*D * peak D θ ^2 := by
  have hK := hw.nonneg
  have hD₀ := zero_lt_one.trans_le hD
  have hab : a ≤ b := by exact_mod_cast (show (a:ℝ) ≤ b from by linarith)
  let f (i : ℤ) := w (i/D)
  have ht (i : ℤ) (hi : f i ≠ 0) : -2*D ≤ (i:ℝ) ∧ (i:ℝ) ≤ 2*D := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hw.ne hi)
    exact ⟨(le_div_iff₀ hD₀).mp h₁,(div_le_iff₀ hD₀).mp h₂⟩
  refine seed_osc_sq f hab ?_ θ hD₀.le ?_ ?_
  · intro i hi
    by_contra hf
    have h := ht i hf
    exact hi (mem_Icc.mpr ⟨by exact_mod_cast ha.trans h.1,by exact_mod_cast h.2.trans hb⟩)
  · refine (seed_sparse _ f (T:=5*D) (by positivity) hK (fun _ => hw.bound _) ?_).trans ?_
    · intro i j hi hj
      linarith [(ht i hi).1,(ht j hj).2]
    · nlinarith only [mul_nonneg hK hD₀.le]
  · have h₁ : 0 ≤ 1/D := by positivity
    have h := seed_mixed_variation hw h₁ h₁ (by linarith) 0 (a-2) (b+1)
    have he (i : ℤ) : w (1/D*i+0+1/D)-w (1/D*i+0) = seedDiff f i := by
      unfold seedDiff f
      push_cast
      rw [show 1/D*i+0+1/D=((i:ℝ)+1)/D by ring,show 1/D*i+0=(i:ℝ)/D by ring]
    simp only [he,show Ico (a-2) (b+1) = Icc (a-2) b by ext i;simp <;> omega] at h
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg D)).trans ?_
    rw [show D^2*(1/D*(5*K)) = 5*K*D by field_simp]
    nlinarith only [mul_nonneg hK hD₀.le]

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R15SeedBump

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15
noncomputable section

structure SeedCtrl (n : ℕ) (w : ℝ → ℂ) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  smooth : ContDiff ℝ n w
  bound : ∀ j : ℕ, j ≤ n → ∀ x, ‖iteratedDeriv j w x‖ ≤ K

structure SeedBump (n : ℕ) (w : ℝ → ℂ) (K : ℝ) : Prop extends SeedCtrl n w K where
  support : ∀ x : ℝ, 2 < |x| → w x = 0

variable {n m : ℕ} {w : ℝ → ℂ} {K : ℝ}

theorem SeedCtrl.value (hw : SeedCtrl n w K) (x : ℝ) : ‖w x‖ ≤ K := by
  simpa only [iteratedDeriv_zero] using hw.bound 0 (Nat.zero_le _) x

theorem SeedCtrl.mono (hw : SeedCtrl n w K) (h : m ≤ n) : SeedCtrl m w K :=
  ⟨hw.nonneg, hw.smooth.of_le (Nat.cast_le.mpr h),fun j hj => hw.bound j (hj.trans h)⟩

theorem SeedCtrl.change (hw : SeedCtrl n w K) (h : m < n) (x y : ℝ) :
    ‖iteratedDeriv m w y - iteratedDeriv m w x‖ ≤ K*|y-x| := by
  have hd := hw.smooth.differentiable_iteratedDeriv m (Nat.cast_lt.mpr h)
  have hb (u : ℝ) : ‖deriv (iteratedDeriv m w) u‖ ≤ K := by
    rw [← iteratedDeriv_succ]
    exact hw.bound (m+1) h u
  rw [← Real.norm_eq_abs]
  exact (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun u _ => hd u) (fun u _ => hb u) (Set.mem_univ x) (Set.mem_univ y)

theorem SeedCtrl.diff (hw : SeedCtrl (n+1) w K) {p : ℝ} (hp : 0 ≤ p) :
    SeedCtrl n (fun x => w (x+p)-w x) (K*p) := by
  have hc := (hw.mono (Nat.le_succ n)).smooth
  have hg : ContDiff ℝ n (fun x => w (x+p)) :=
    hc.comp (contDiff_id.add contDiff_const)
  refine ⟨mul_nonneg hw.nonneg hp,hg.sub hc,fun j hj x => ?_⟩
  rw [iteratedDeriv_fun_sub ((hg.of_le (Nat.cast_le.mpr hj)).contDiffAt) ((hc.of_le (Nat.cast_le.mpr hj)).contDiffAt),
    iteratedDeriv_comp_add_const]
  simpa only [add_sub_cancel_left,abs_of_nonneg hp] using hw.change (Nat.lt_succ_of_le hj) x (x+p)

theorem SeedCtrl.lip (hw : SeedCtrl n w K) (h : 0 < n) (x y : ℝ) :
    ‖w y - w x‖ ≤ K*|y-x| := by
  simpa only [iteratedDeriv_zero] using hw.change h x y

theorem SeedCtrl.grid (hw : SeedCtrl 2 w K) {p : ℝ} (hp : 0 ≤ p) (x : ℝ) :
    let f (i : ℤ) := w (p*i+x)
    ∀ i, ‖f i‖ ≤ K ∧ ‖seedDiff f i‖ ≤ K*p ∧ ‖seedDiff (seedDiff f) i‖ ≤ K*p*p := by
  intro f i
  have h := hw.diff hp
  have h' := h.diff hp
  have hg (j : ℤ) : seedDiff f j = w (p*j+x+p) - w (p*j+x) := by
    unfold seedDiff f
    rw [show p*((j+1:ℤ):ℝ)+x = p*j+x+p by push_cast;ring]
  refine ⟨hw.value _,by rw [hg];exact h.value _,?_⟩
  rw [seedDiff,hg,hg,show p*((i+1:ℤ):ℝ)+x = p*i+x+p by push_cast;ring]
  exact h'.value _

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R15SeedRow

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal.Petersson
noncomputable section

variable {A K r p D B : ℝ}

theorem seed_product (f g : ℤ → ℂ)
    (hf : ∀ i, ‖f i‖ ≤ A ∧ ‖seedDiff f i‖ ≤ A*r ∧ ‖seedDiff (seedDiff f) i‖ ≤ A*r*r)
    (hg : ∀ i, ‖g i‖ ≤ K ∧ ‖seedDiff g i‖ ≤ K*p ∧ ‖seedDiff (seedDiff g) i‖ ≤ K*p*p)
    (i : ℤ) : ‖seedDiff (seedDiff (fun j => f j*g j)) i‖ ≤ A*K*(p+r)^2 := by
  have h (a b : ℂ) (x y : ℝ) (ha : ‖a‖ ≤ x) (hb : ‖b‖ ≤ y) : ‖a*b‖ ≤ x*y := by
    rw [norm_mul]
    exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)
  have e : seedDiff (seedDiff (fun j => f j*g j)) i =
      seedDiff (seedDiff f) i*g (i+1+1) + (2:ℂ)*(seedDiff f i*seedDiff g (i+1)) +
      f i * seedDiff (seedDiff g) i := by
    unfold seedDiff
    ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  refine (add_le_add (add_le_add
    (h _ _ _ _ (hf i).2.2 (hg _).1)
    (h _ _ 2 _ (by norm_num) (h _ _ _ _ (hf i).2.1 (hg _).2.1)))
    (h _ _ _ _ (hf i).1 (hg i).2.2)).trans_eq ?_
  ring

theorem seed_row_sq {w χ : ℝ → ℂ} (hw : SeedCtrl 2 w K)
    (hs : ∀ x : ℝ, 6 < |x| → w x = 0) (hχ : SeedBump 2 χ A)
    (hD : 1 ≤ D) (hB : D ≤ B) (hp : 1 ≤ D*p) (hu : D*p ≤ 4)
    (x θ : ℝ) {a b : ℤ} (ha : (a:ℝ) ≤ -2*B) (hb : 2*B ≤ (b:ℝ)) :
    ‖∑ i ∈ Icc a b, cuspPhase i θ * (χ (i/B) * w (p*i+x))‖ ≤
      500*A*K*D * peak D θ ^ 2 := by
  have hD₀ := zero_lt_one.trans_le hD
  have hB₀ := hD₀.trans_le hB
  have hp₀ : 0 < p := pos_of_mul_pos_right (zero_lt_one.trans_le hp) hD₀.le
  have hab : a ≤ b := by exact_mod_cast (show (a:ℝ) ≤ b from by linarith)
  have hA := hχ.nonneg
  have hK := hw.nonneg
  let f (i : ℤ) := χ (i/B) * w (p*i+x)
  have hx (i : ℤ) (hi : f i ≠ 0) : -6 ≤ p*i+x ∧ p*i+x ≤ 6 := by
    apply abs_le.mp
    exact le_of_not_gt (fun h => hi (by simp [f,hs _ h]))
  have hχg := hχ.toSeedCtrl.grid (show 0 ≤ 1/B by positivity) 0
  simp only [add_zero,show ∀ i : ℤ, (1:ℝ)/B*i=i/B from fun i => by ring] at hχg
  have hd : D*(p+1/B) ≤ 5 := by
    rw [mul_add,← mul_div_assoc,mul_one]
    linarith [(div_le_one hB₀).mpr hB]
  refine seed_osc_sq f hab ?_ θ hD₀.le ?_ ?_
  · intro i hi
    have ho : 2 < |(i:ℝ)/B| := by
      by_contra! he
      obtain ⟨h₁,h₂⟩ := abs_le.mp he
      have h₁' := ha.trans ((le_div_iff₀ hB₀).mp h₁)
      have h₂' := ((div_le_iff₀ hB₀).mp h₂).trans hb
      exact hi (mem_Icc.mpr ⟨by exact_mod_cast h₁',by exact_mod_cast h₂'⟩)
    simp [f,hχ.support _ ho]
  · have h₁ (i : ℤ) : ‖f i‖ ≤ A*K := by
      unfold f
      rw [norm_mul]
      exact mul_le_mul (hχ.value _) (hw.value _) (norm_nonneg _) hA
    refine (seed_sparse _ f (T:=13*D) (by positivity) (by positivity) h₁ ?_).trans ?_
    · intro i j hi hj
      apply (mul_le_mul_iff_right₀ hp₀).mp
      nlinarith only [(hx i hi).1,(hx j hj).2,hp,mul_le_mul_of_nonneg_right hD hp₀.le]
    · nlinarith only [show 0 ≤ A*K*D by positivity]
  · have h₂ : ∑ i ∈ Icc (a-2) b, ‖seedDiff (seedDiff f) i‖ ≤ 15*D*(A*K*(p+1/B)^2) := by
      have ht : ∀ i, ‖seedDiff (seedDiff f) i‖ ≤ A*K*(p+1/B)^2 :=
        seed_product _ _ hχg (hw.grid hp₀.le x)
      refine seed_sparse _ _ (by positivity) (by positivity) ht ?_
      have hseg (i : ℤ) (hi : seedDiff (seedDiff f) i ≠ 0) :
          -6-2*p ≤ p*i+x ∧ p*i+x ≤ 6 := by
        by_cases h₁ : f i = 0
        · by_cases h₂ : f (i+1) = 0
          · have h := hx (i+1+1) (by intro h; apply hi; simp [seedDiff,h₁,h₂,h])
            push_cast at h
            constructor <;> linarith [h.1,h.2]
          · have h := hx (i+1) h₂
            push_cast at h
            constructor <;> linarith [h.1,h.2]
        · constructor <;> linarith [(hx i h₁).1,(hx i h₁).2]
      intro i j hi hj
      apply (mul_le_mul_iff_right₀ hp₀).mp
      nlinarith only [(hseg i hi).1,(hseg j hj).2,hp,mul_le_mul_of_nonneg_right hD hp₀.le]
    refine (mul_le_mul_of_nonneg_left h₂ (sq_nonneg D)).trans ?_
    have hsq := pow_le_pow_left₀ (by positivity) hd 2
    nlinarith only [mul_le_mul_of_nonneg_right hsq (show 0 ≤ A*K*D by positivity),
      show 0 ≤ A*K*D by positivity]

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R15SeedSmooth

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal.Petersson
noncomputable section
variable {D B K A C u v : ℝ} {w χ ψ : ℝ → ℂ} {a b c d : ℤ}

private theorem seed_bound_sq_aux (hw : SeedBump 3 w K) (hχ : SeedBump 2 χ A)
    (hC : 0 ≤ C) (hψ : ∀ x, ‖ψ x‖ ≤ C) (hψ' : ∀ x y, ‖ψ y - ψ x‖ ≤ C*|y-x|)
    (hD : 1 ≤ D) (hB : D ≤ B)
    (hu : u ∈ Set.Icc (1:ℝ) 4) (hv : v ∈ Set.Icc (1:ℝ) 4)
    (θ φ : ℝ) (ha : (a:ℝ) ≤ -2*B) (hb : 2*B ≤ (b:ℝ))
    (hJ : ((Icc c d).card:ℝ) ≤ 5*B) :
    ‖∑ h ∈ Icc a b, ∑ k ∈ Icc c d, cuspPhase h θ * cuspPhase k φ *
      χ (h/B) * ψ (k/B) * w ((u*h-v*k)/D)‖ ≤
      1000000*A*C*K*B*D * peak D θ ^2 * peak D φ := by
  have hD₀ := zero_lt_one.trans_le hD
  have hB₀ := hD₀.trans_le hB
  have hK := hw.nonneg
  have hA := hχ.nonneg
  have hθ := peak_pos D θ
  let p := u/D
  let q := v/D
  have hp : D*p = u := mul_div_cancel₀ _ hD₀.ne'
  have hq : D*q = v := mul_div_cancel₀ _ hD₀.ne'
  have hp₁ : 1 ≤ D*p := hp.symm ▸ hu.1
  have hp₂ : D*p ≤ 4 := hp.symm ▸ hu.2
  have hq₁ : 0 ≤ q := div_nonneg (zero_le_one.trans hv.1) hD₀.le
  have hq₂ : D*q ≤ 4 := hq.symm ▸ hv.2
  have hq₄ : q ≤ 4 := by nlinarith
  let f (k : ℤ) := ∑ h ∈ Icc a b, cuspPhase h θ *
    (χ (h/B) * w (p*h+ -(q*k)))
  have he : (∑ h ∈ Icc a b, ∑ k ∈ Icc c d, cuspPhase h θ * cuspPhase k φ *
      χ (h/B) * ψ (k/B) * w ((u*h-v*k)/D)) =
      ∑ k ∈ Icc c d, cuspPhase k φ * (ψ (k/B)*f k) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    unfold f
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro h _
    rw [show p*h+ -(q*k)=(u*h-v*k)/D by unfold p q;ring]
    ring
  rw [he]
  let T := 500*A*K*peak D θ ^2
  have hT : 0 ≤ T := by unfold T; positivity
  have hf (k : ℤ) : ‖f k‖ ≤ T*D := by
    refine (seed_row_sq (hw.mono (show 2 ≤ 3 by decide))
      (fun x h => hw.support _ (by linarith)) hχ hD hB hp₁ hp₂ (-(q*k)) θ ha hb).trans_eq ?_
    unfold T
    ring
  have hg (k : ℤ) : ‖f (k+1) - f k‖ ≤ 4*T := by
    let X := -(q*((k+1:ℤ):ℝ))
    have hs (x : ℝ) (h : 6 < |x|) : w (x+q)-w x = 0 := by
      have h' : 2 < |x+q| := by
        have hl := abs_sub_abs_le_abs_sub x (x+q)
        rw [show x-(x+q) = -q by ring,abs_neg,abs_of_nonneg hq₁] at hl
        linarith
      rw [hw.support _ h',hw.support _ (by linarith),sub_zero]
    have h := seed_row_sq (hw.toSeedCtrl.diff hq₁) hs hχ hD hB hp₁ hp₂ X θ ha hb
    have h₁ (i : ℤ) : p*i+X+q=p*i+ -(q*k) := by unfold X;push_cast;ring
    simp_rw [h₁,mul_sub,sum_sub_distrib] at h
    rw [norm_sub_rev]
    refine h.trans ?_
    unfold T
    nlinarith only [mul_le_mul_of_nonneg_right hq₂ (show 0 ≤ A*K*peak D θ^2 by positivity)]
  let L := 200*C*T
  have hL : 0 ≤ L := by unfold L; positivity
  have hm (k : ℤ) : ‖ψ (k/B)*f k‖ ≤ L*D := by
    rw [norm_mul]
    refine (mul_le_mul (hψ _) (hf k) (norm_nonneg _) hC).trans ?_
    unfold L
    nlinarith only [show 0 ≤ C*T*D by positivity]
  have hv' (k : ℤ) : ‖ψ (((k+1:ℤ):ℝ)/B)*f (k+1) - ψ (k/B)*f k‖ ≤ L := by
    have hψ₁ : ‖ψ (((k+1:ℤ):ℝ)/B)-ψ (k/B)‖ ≤ C*(1/B) := by
      refine (hψ' _ _).trans_eq ?_
      rw [show ((k+1:ℤ):ℝ)/B-k/B=1/B by push_cast;ring,abs_of_pos (by positivity)]
    rw [show ψ (((k+1:ℤ):ℝ)/B)*f (k+1) - ψ (k/B)*f k =
      ψ (((k+1:ℤ):ℝ)/B)*(f (k+1)-f k) + (ψ (((k+1:ℤ):ℝ)/B)-ψ (k/B))*f k by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    refine (add_le_add (mul_le_mul (hψ _) (hg k) (norm_nonneg _) hC)
      (mul_le_mul hψ₁ (hf k) (norm_nonneg _) (by positivity))).trans ?_
    unfold L
    have h₁ : D*(1/B) ≤ 1 := by rw [← mul_div_assoc,mul_one];exact (div_le_one hB₀).mpr hB
    nlinarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ C*T by positivity),
      show 0 ≤ C*T by positivity]
  refine (seed_outer hD hB hL hJ (fun k => ψ (k/B)*f k) hm hv' φ).trans_eq ?_
  unfold L T
  ring

theorem seed_bound_sq (hw : SeedBump 3 w K) (hχ : SeedBump 2 χ A)
    (hψ : SeedBump 2 ψ C) (hD : 1 ≤ D) (hB : D ≤ B)
    (hu : u ∈ Set.Icc (1:ℝ) 4) (hv : v ∈ Set.Icc (1:ℝ) 4)
    (θ φ : ℝ) (ha : (a:ℝ) ≤ -2*B) (hb : 2*B ≤ (b:ℝ))
    (hJ : ((Icc c d).card:ℝ) ≤ 5*B) :
    ‖∑ h ∈ Icc a b, ∑ k ∈ Icc c d, cuspPhase h θ * cuspPhase k φ *
      χ (h/B) * ψ (k/B) * w ((u*h-v*k)/D)‖ ≤
      1000000*A*C*K*B*D * peak D θ ^2 * peak D φ :=
  seed_bound_sq_aux hw hχ hψ.nonneg hψ.value (hψ.lip (by decide)) hD hB hu hv θ φ ha hb hJ

theorem seed_bound_sq_one (hw : SeedBump 3 w K) (hχ : SeedBump 2 χ A)
    (hD : 1 ≤ D) (hB : D ≤ B)
    (hu : u ∈ Set.Icc (1:ℝ) 4) (hv : v ∈ Set.Icc (1:ℝ) 4)
    (θ φ : ℝ) (ha : (a:ℝ) ≤ -2*B) (hb : 2*B ≤ (b:ℝ))
    (hJ : ((Icc c d).card:ℝ) ≤ 5*B) :
    ‖∑ h ∈ Icc a b, ∑ k ∈ Icc c d, cuspPhase h θ * cuspPhase k φ *
      χ (h/B) * w ((u*h-v*k)/D)‖ ≤
      1000000*A*K*B*D * peak D θ ^2 * peak D φ := by
  simpa only [mul_one] using seed_bound_sq_aux hw hχ (ψ:=fun _ => 1) zero_le_one
    (by simp) (by intro x y; simp [abs_nonneg]) hD hB hu hv θ φ ha hb hJ

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R15SeedJet

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15
open Set Filter BilateralLocal.Petersson.Window
open scoped ContDiff Topology
noncomputable section

def seedNearZero : ContDiffBump (0:ℝ) := ⟨1/8,1/4,by norm_num,by norm_num⟩
def seedLog (x : ℝ) := Real.log (x^2 + seedNearZero x)/2

theorem seedLog_smooth : ContDiff ℝ ∞ seedLog := by
  have h : ContDiff ℝ ∞ (fun x : ℝ => x^2 + seedNearZero x) :=
    (contDiff_id.pow 2).add seedNearZero.contDiff
  have hp (x : ℝ) : 0 < x^2 + seedNearZero x := by
    by_cases hx : x = 0
    · subst x
      rw [seedNearZero.one_of_mem_closedBall (by simp [seedNearZero.rIn_pos.le])]
      norm_num
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) seedNearZero.nonneg
  exact (h.log fun x => (hp x).ne').div_const 2

theorem seedLog_eq {x : ℝ} (hx : 1/2 ≤ x) : seedLog x = Real.log x := by
  have h : seedNearZero.rOut ≤ dist x 0 := by
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < x)]
    change 1/4 ≤ x
    linarith
  rw [seedLog,seedNearZero.zero_of_le_dist h,add_zero,Real.log_pow]
  push_cast
  ring

abbrev SeedParam := (ℝ × ℝ × ℝ) × ℝ
def seedJet (χ : ℝ → ℂ) : ℕ → SeedParam → ℂ
  | 0,p => χ p.2 * (R15Spec.hat (p.1.1 + seedLog p.2):ℂ)
  | n+1,p => (p.1.2.1:ℂ) * fderiv ℝ (seedJet χ n) p (0,1) +
      seedJet χ n p * (p.1.2.2:ℂ) * Complex.I * ((deriv seedLog p.2:ℝ):ℂ)

variable {χ : ℝ → ℂ}

theorem seedJet_smooth (hc : ContDiff ℝ ∞ χ) (n : ℕ) :
    ContDiff ℝ ∞ (seedJet χ n) := by
  induction n with
  | zero =>
    have hr : ContDiff ℝ ∞ (fun p : SeedParam => p.1.1) := by fun_prop
    have hχ : ContDiff ℝ ∞ (fun p : SeedParam => χ p.2) := hc.comp contDiff_snd
    exact hχ.mul (Complex.ofRealCLM.contDiff.comp
      (R15Spec.hat_smooth.comp (hr.add (seedLog_smooth.comp contDiff_snd))))
  | succ n ih =>
    have hd : ContDiff ℝ ∞ (deriv seedLog) :=
      (seedLog_smooth.fderiv_right (by simp)).clm_apply contDiff_const
    have hd' : ContDiff ℝ ∞ (fun p : SeedParam => fderiv ℝ (seedJet χ n) p (0,1)) :=
      (ih.fderiv_right (by simp)).clm_apply contDiff_const
    have hr : ContDiff ℝ ∞ (fun p : SeedParam => p.1.2.1) := by fun_prop
    have hz : ContDiff ℝ ∞ (fun p : SeedParam => p.1.2.2) := by fun_prop
    exact ((Complex.ofRealCLM.contDiff.comp hr).mul hd').add
      (((ih.mul (Complex.ofRealCLM.contDiff.comp hz)).mul (contDiff_const (c:=Complex.I))).mul
        (Complex.ofRealCLM.contDiff.comp (hd.comp contDiff_snd)))

theorem seedJet_hasDeriv (hc : ContDiff ℝ ∞ χ) (n : ℕ) (p : ℝ × ℝ × ℝ) (x : ℝ) :
    HasDerivAt (fun y => seedJet χ n (p,y)) (fderiv ℝ (seedJet χ n) (p,x) (0,1)) x := by
  have h : HasDerivAt (fun y : ℝ => (p,y)) (0,1) x :=
    (hasDerivAt_const x p).prodMk (hasDerivAt_id' x)
  exact ((seedJet_smooth hc n).differentiable (by simp) (p,x)).hasFDerivAt.comp_hasDerivAt x h

def seedOsc (u ξ T x : ℝ) := spectralPhase T u * spectralPhase (ξ+T) (seedLog x)

theorem norm_seedOsc (u ξ T x : ℝ) : ‖seedOsc u ξ T x‖ = 1 := by
  simp [seedOsc,norm_spectralPhase]

theorem seedOsc_smooth (u ξ T : ℝ) : ContDiff ℝ ∞ (seedOsc u ξ T) :=
  contDiff_const.mul ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp seedLog_smooth)).cexp)

theorem seedOsc_hasDeriv (u ξ T x : ℝ) : HasDerivAt (seedOsc u ξ T)
    (seedOsc u ξ T x * ((ξ+T:ℝ):ℂ) * Complex.I * ((deriv seedLog x:ℝ):ℂ)) x := by
  have h : HasDerivAt (fun y : ℝ => (seedLog y:ℂ)) ((deriv seedLog x:ℝ):ℂ) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
      (seedLog_smooth.differentiable (by simp) x).hasDerivAt
  convert ((h.const_mul (((ξ+T:ℝ):ℂ)*Complex.I)).cexp.const_mul (spectralPhase T u)) using 1 <;> first | rfl | unfold seedOsc spectralPhase <;> ring

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R15SeedJetScale

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15
open Set Filter BilateralLocal.Petersson.Window
open scoped ContDiff Topology
noncomputable section

variable {χ : ℝ → ℂ}

private theorem jet_scale_algebra (R A B J Z L : ℂ) (n : ℕ) (hR : R ≠ 0) :
    R^n * (A*B + J*(B*Z*Complex.I*L)) =
      R^(n+1) * ((R⁻¹*A + J*(Z/R)*Complex.I*L)*B) := by
  field_simp
  ring

theorem seedJet_iter (hc : ContDiff ℝ ∞ χ) (u ξ T : ℝ) {R : ℝ} (hR : 0 < R)
    (n : ℕ) :
    let p := (u,R⁻¹,(ξ+T)/R)
    iteratedDeriv n (fun y => seedJet χ 0 (p,y) * seedOsc u ξ T y) =
      fun y => (R:ℂ)^n * (seedJet χ n (p,y) * seedOsc u ξ T y) := by
  intro p
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext x
    refine (((seedJet_hasDeriv hc n p x).mul (seedOsc_hasDeriv u ξ T x)).const_mul ((R:ℂ)^n)).deriv.trans ?_
    rw [seedJet]
    unfold p
    simp only [Complex.ofReal_inv,Complex.ofReal_div]
    exact jet_scale_algebra _ _ _ _ _ _ _ (Complex.ofReal_ne_zero.mpr hR.ne')

theorem seedJet_eq (hs : ∀ x ∉ Icc (1/2:ℝ) 2, χ x = 0)
    {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (ξ T r z : ℝ) :
    (fun x => χ x * spectralPhase ξ (Real.log x) * R15Spec.profile T d (d*a*x)) =
      fun x => seedJet χ 0 ((Real.log a,r,z),x) * seedOsc (Real.log a) ξ T x := by
  funext x
  by_cases hx : x ∈ Icc (1/2:ℝ) 2
  · have hx' : 0 < x := by linarith [hx.1]
    have he : d*a*x/d = a*x := by field_simp
    rw [R15Spec.profile,ite_eq_left (by positivity),he,Real.log_mul ha.ne' hx'.ne',seedJet,seedOsc]
    simp only [seedLog_eq hx.1]
    have hp : spectralPhase ξ (Real.log x) * spectralPhase T (Real.log a + Real.log x) =
        spectralPhase T (Real.log a) * spectralPhase (ξ+T) (Real.log x) := by
      unfold spectralPhase
      rw [← Complex.exp_add,← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← hp]
    ring
  · simp [seedJet,hs x hx]

theorem seedJet_uniform (hc : ContDiff ℝ ∞ χ) (a₀ a₁ : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n ≤ 3, ∀ p ∈
       ((Icc (Real.log a₀) (Real.log a₁) ×ˢ Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1) ×ˢ Icc (1/2:ℝ) 2),
       ‖seedJet χ n p‖ ≤ C := by
  let S := ((Icc (Real.log a₀) (Real.log a₁) ×ˢ Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1) ×ˢ Icc (1/2:ℝ) 2)
  have hS : IsCompact S := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod isCompact_Icc
  have h (n : ℕ) := hS.exists_bound_of_continuousOn (seedJet_smooth hc n).continuous.continuousOn
  choose L hL using h
  refine ⟨1+|L 0|+|L 1|+|L 2|+|L 3|,by linarith [abs_nonneg (L 0),abs_nonneg (L 1),abs_nonneg (L 2),abs_nonneg (L 3)],?_⟩
  intro n hn p hp
  apply ((hL n p hp).trans (le_abs_self (L n))).trans
  interval_cases n <;> linarith [abs_nonneg (L 0),abs_nonneg (L 1),abs_nonneg (L 2),abs_nonneg (L 3)]

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R15SeedProfile

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15
open Set Filter BilateralLocal.Petersson.Window
open scoped ContDiff Topology
noncomputable section

theorem seed_profile {χ : ℝ → ℂ} (hc : ContDiff ℝ ∞ χ)
    (hs : ∀ x ∉ Icc (1/2:ℝ) 2, χ x = 0) {a₀ a₁ : ℝ} (h₀ : 0 < a₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a d : ℝ}, a ∈ Icc a₀ a₁ → 0 < d → ∀ ξ T : ℝ,
      SeedBump 3 (fun x => χ x * spectralPhase ξ (Real.log x) * R15Spec.profile T d (d*a*x))
        (C*(1+|ξ|+|T|)^3) := by
  obtain ⟨C,hC,hjet⟩ := seedJet_uniform hc a₀ a₁
  refine ⟨C,hC,?_⟩
  intro a d ha hd ξ T
  let R := 1+|ξ|+|T|
  let p := (Real.log a,R⁻¹,(ξ+T)/R)
  have hR : 1 ≤ R := by unfold R;linarith [abs_nonneg ξ,abs_nonneg T]
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have ha' : 0 < a := h₀.trans_le ha.1
  have hp : p ∈ Icc (Real.log a₀) (Real.log a₁) ×ˢ Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1 := by
    refine ⟨⟨Real.log_le_log h₀ ha.1,Real.log_le_log ha' ha.2⟩,
      ⟨by linarith [inv_pos.mpr hR'],inv_le_one_of_one_le₀ hR⟩,?_⟩
    apply abs_le.mp
    rw [abs_div,abs_of_pos hR']
    exact (div_le_one hR').mpr ((abs_add_le ξ T).trans (by unfold R;linarith))
  let w := fun x => χ x * spectralPhase ξ (Real.log x) * R15Spec.profile T d (d*a*x)
  have hz (x : ℝ) (hx : x ∉ Icc (1/2:ℝ) 2) : w x = 0 := by simp [w,hs x hx]
  have he : w = fun x => seedJet χ 0 (p,x) * seedOsc (Real.log a) ξ T x :=
    seedJet_eq hs ha' hd ξ T _ _
  have ht : 0 ≤ C*R^3 := mul_nonneg (zero_le_one.trans hC) (by positivity)
  refine ⟨⟨ht,?_,?_⟩,?_⟩
  · change ContDiff ℝ _ w
    rw [he]
    have hJ : ContDiff ℝ ∞ (fun x => seedJet χ 0 (p,x)) :=
      (seedJet_smooth hc 0).comp (contDiff_const.prodMk contDiff_id)
    exact (hJ.mul (seedOsc_smooth _ _ _)).of_le (by simp)
  · intro n hn x
    change ‖iteratedDeriv n w x‖ ≤ C*R^3
    by_cases hx : x ∈ Icc (1/2:ℝ) 2
    · rw [he,seedJet_iter hc (Real.log a) ξ T hR' n]
      rw [norm_mul,norm_mul,norm_seedOsc,mul_one,norm_pow,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos hR',mul_comm]
      exact mul_le_mul (hjet n hn (p,x) ⟨hp,hx⟩) (pow_le_pow_right₀ hR hn)
        (by positivity) (zero_le_one.trans hC)
    · have hloc : w =ᶠ[𝓝 x] 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
        exact hz y hy
      rw [hloc.iteratedDeriv_eq n,iteratedDeriv_const_zero,norm_zero]
      exact ht
  · intro x hx
    apply hz
    exact fun h => (not_le.mpr hx) (abs_le.mpr ⟨by linarith [h.1],h.2⟩)

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R15SeedPiece

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15
open Set
noncomputable section
variable {w : ℝ → ℂ} {K x y a : ℝ}

private theorem seed_interior (hc : Continuous w) (hxy : x ≤ y)
    (hd : ∀ z ∈ Ioo x y, DifferentiableAt ℝ w z ∧ ‖deriv w z‖ ≤ K) :
    ‖w y - w x‖ ≤ K*(y-x) := by
  rcases hxy.eq_or_lt with rfl|hxy'
  · simp
  let A := Ioo x y
  let S : Set (ℝ × ℝ) := {p | ‖w p.2 - w p.1‖ ≤ K*‖p.2-p.1‖}
  have hs : IsClosed S := isClosed_le
    (((hc.comp continuous_snd).sub (hc.comp continuous_fst)).norm)
    (continuous_const.mul (continuous_snd.sub continuous_fst).norm)
  have hsub : A ×ˢ A ⊆ S := fun p hp =>
    (convex_Ioo x y).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (hd z hz).1) (fun z hz => (hd z hz).2) hp.1 hp.2
  have hp : (x,y) ∈ closure (A ×ˢ A) := by
    rw [closure_prod_eq,closure_Ioo hxy'.ne]
    exact ⟨⟨le_rfl,hxy⟩,⟨hxy,le_rfl⟩⟩
  have h : ‖w y - w x‖ ≤ K*‖y-x‖ := closure_minimal hsub hs hp
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hxy)] using h

theorem seed_piecewise_lip (hc : Continuous w) (S : Finset ℝ) (hxy : x ≤ y)
    (hd : ∀ z ∈ Ioo x y, z ∉ S → DifferentiableAt ℝ w z ∧ ‖deriv w z‖ ≤ K) :
    ‖w y - w x‖ ≤ K*(y-x) := by
  classical
  induction S using Finset.induction_on generalizing x y with
  | empty => exact seed_interior hc hxy fun z hz => hd z hz (by simp)
  | @insert b S _ ih =>
    by_cases hb : b ∈ Ioo x y
    · have h₁ := ih (x:=x) (y:=b) hb.1.le (fun z hz h =>
        hd z ⟨hz.1,hz.2.trans hb.2⟩ (by simp [hz.2.ne,h]))
      have h₂ := ih (x:=b) (y:=y) hb.2.le (fun z hz h =>
        hd z ⟨hb.1.trans hz.1,hz.2⟩ (by simp [hz.1.ne',h]))
      rw [show w y-w x=(w y-w b)+(w b-w x) by ring]
      exact (norm_add_le _ _).trans (by linarith)
    · apply ih hxy
      intro z hz h
      exact hd z hz (by simp [h,show z ≠ b by rintro rfl;exact hb hz])

set_option maxHeartbeats 1200000 in
theorem seed_piecewise_mixed (hc : Continuous w) (hxy : x ≤ y) (ha : 0 ≤ a)
    (hd : ∀ z ∈ Ioo x (y+a), DifferentiableAt ℝ w z ∧
      DifferentiableAt ℝ (deriv w) z ∧ ‖deriv (deriv w) z‖ ≤ K) :
    ‖(w (y+a)-w y)-(w (x+a)-w x)‖ ≤ K*a*(y-x) := by
  let g (z : ℝ) := w (z+a)-w z
  have hg : Continuous g := (hc.comp (continuous_id.add continuous_const)).sub hc
  apply seed_interior hg hxy
  intro z hz
  have h₁ : z ∈ Ioo x (y+a) := ⟨hz.1,by linarith [hz.2]⟩
  have h₂ : z+a ∈ Ioo x (y+a) := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hb := (convex_Ioo x (y+a)).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hd t ht).2.1) (fun t ht => (hd t ht).2.2) h₁ h₂
  have hdg : HasDerivAt g (deriv w (z+a)-deriv w z) z :=
    ((hd _ h₂).1.hasDerivAt.comp_add_const z a).sub (hd _ h₁).1.hasDerivAt
  refine ⟨hdg.differentiableAt, ?_⟩
  rw [hdg.deriv]
  simpa only [add_sub_cancel_left,Real.norm_eq_abs,abs_of_nonneg ha] using hb

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R15SeedRegular

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15
open Set
noncomputable section
variable {w : ℝ → ℂ} {K : ℝ}

private def cornerCount (S : Finset ℝ) (x : ℝ) : ℝ := (S.filter (· ≤ x)).card

private theorem cornerCount_mono (S : Finset ℝ) : Monotone (cornerCount S) := by
  intro x y h
  unfold cornerCount
  exact Nat.cast_le.mpr (Finset.card_le_card (Finset.monotone_filter_right S (fun _ _ hx => hx.trans h)))

private theorem cornerCount_step (S : Finset ℝ) {x y z : ℝ} (hz : z ∈ S)
    (hx : x < z) (hy : z ≤ y) : cornerCount S x + 1 ≤ cornerCount S y := by
  have h : insert z (S.filter (· ≤ x)) ⊆ (S.filter (· ≤ y)) := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact Finset.mem_filter.mpr ⟨hz,hy⟩
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,
      (Finset.mem_filter.mp hi).2.trans (hx.le.trans hy)⟩
  have hh := Finset.card_le_card h
  rw [Finset.card_insert_of_notMem (by simp [not_le.mpr hx])] at hh
  unfold cornerCount
  exact_mod_cast hh

private def clipSeed (x : ℝ) := min 4 (max (-4) x)
private theorem clipSeed_mono : Monotone clipSeed :=
  fun _ _ h => min_le_min le_rfl (max_le_max le_rfl h)

set_option maxHeartbeats 1000000 in
theorem seed_regular_of_pieces (S : Finset ℝ) (hK : 0 ≤ K) (hc : Continuous w)
    (hs : ∀ x : ℝ, 2 < |x| → w x = 0) (hb : ∀ x, ‖w x‖ ≤ K)
    (hd : ∀ z ∉ S, DifferentiableAt ℝ w z ∧ ‖deriv w z‖ ≤ K ∧
      DifferentiableAt ℝ (deriv w) z ∧ ‖deriv (deriv w) z‖ ≤ K) :
    SeedRegular w ((8+2*S.card)*K) := by
  let V (x : ℝ) := (clipSeed x + 4 + 2*cornerCount S x)*K
  have hV : Monotone V := by
    intro x y h
    exact mul_le_mul_of_nonneg_right (add_le_add (add_le_add_left (clipSeed_mono h) _)
      (mul_le_mul_of_nonneg_left (cornerCount_mono S h) (by norm_num))) hK
  have hp : K ≤ (8+2*S.card)*K := le_mul_of_one_le_left hK (by
    linarith [show (0:ℝ) ≤ S.card by positivity])
  have hl (x y : ℝ) (hxy : x ≤ y) : ‖w y - w x‖ ≤ K*(y-x) :=
    seed_piecewise_lip hc S hxy (fun z _ h => ⟨(hd z h).1,(hd z h).2.1⟩)
  refine ⟨hK.trans hp,hs,fun x => (hb x).trans hp,?_,V,hV,?_,?_⟩
  · intro x y
    apply le_trans _ (mul_le_mul_of_nonneg_right hp (abs_nonneg _))
    rcases le_total x y with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact hl _ _ h
    rw [norm_sub_rev,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact hl _ _ h
  · intro x
    have h₁ : -4 ≤ clipSeed x := le_min (by norm_num) (le_max_left _ _)
    have h₂ : clipSeed x ≤ 4 := min_le_left _ _
    have h₃ : 0 ≤ cornerCount S x := by unfold cornerCount;positivity
    have h₄ : cornerCount S x ≤ S.card :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
    exact ⟨mul_nonneg (by linarith) hK,mul_le_mul_of_nonneg_right (by linarith) hK⟩
  intro x y a hxy ha
  have hxy' : x ≤ y+a := by linarith
  have h₀ : 0 ≤ a*(V (y+a)-V x) := mul_nonneg ha (sub_nonneg.mpr (hV hxy'))
  have hcount := cornerCount_mono S hxy'
  have hclip := clipSeed_mono hxy'
  have hlarge (h : 2 ≤ clipSeed (y+a)-clipSeed x + 2*(cornerCount S (y+a)-cornerCount S x)) :
      ‖(w (y+a)-w y)-(w (x+a)-w x)‖ ≤ a*(V (y+a)-V x) := by
    refine (norm_sub_le _ _).trans ((add_le_add (hl y (y+a) (by linarith))
      (hl x (x+a) (by linarith))).trans ?_)
    unfold V
    nlinarith only [mul_le_mul_of_nonneg_right h (mul_nonneg ha hK)]
  by_cases h₁ : y+a < -2
  · have h (z : ℝ) (hz : z ≤ y+a) : w z = 0 := hs z (by linarith [neg_le_abs z])
    simpa only [h (y+a) le_rfl,h y (by linarith),h (x+a) (by linarith),h x hxy',
      sub_zero,norm_zero] using h₀
  by_cases h₂ : 2 < x
  · have h (z : ℝ) (hz : x ≤ z) : w z = 0 := hs z (by linarith [le_abs_self z])
    simpa only [h (y+a) hxy',h y hxy,h (x+a) (by linarith),h x le_rfl,
      sub_zero,norm_zero] using h₀
  by_cases h₃ : x < -4
  · have hc : -2 ≤ clipSeed (y+a) := le_min (by norm_num) (le_max_of_le_right (by linarith))
    have hd : clipSeed x ≤ -4 := min_le_of_right_le (max_le le_rfl h₃.le)
    exact hlarge (by linarith)
  by_cases h₄ : 4 < y+a
  · have hc : clipSeed x ≤ 2 := min_le_of_right_le (max_le (by norm_num) (not_lt.mp h₂))
    have hd : 4 ≤ clipSeed (y+a) := le_min le_rfl (le_max_of_le_right h₄.le)
    exact hlarge (by linarith)
  by_cases h₅ : ∃ z ∈ Ioo x (y+a), z ∈ S
  · obtain ⟨z,hz,hz'⟩ := h₅
    exact hlarge (by linarith [cornerCount_step S hz' hz.1 hz.2.le])
  have hx : clipSeed x = x :=
    (congrArg (min 4) (max_eq_right (not_lt.mp h₃))).trans (min_eq_right (by linarith))
  have hy : clipSeed (y+a) = y+a :=
    (congrArg (min 4) (max_eq_right (by linarith : -4 ≤ y+a))).trans (min_eq_right (not_lt.mp h₄))
  have he (z : ℝ) (hz : z ∈ Ioo x (y+a)) := hd z (fun h => h₅ ⟨z,hz,h⟩)
  refine (seed_piecewise_mixed hc hxy ha (K:=K) (fun z hz =>
    ⟨(he z hz).1,(he z hz).2.2⟩)).trans ?_
  unfold V
  rw [hy,hx]
  nlinarith only [mul_le_mul_of_nonneg_right hcount (mul_nonneg ha hK),
    mul_nonneg (sq_nonneg a) hK]

theorem SeedBump.regular (hw : SeedBump 3 w K) : SeedRegular w (8*K) := by
  have h := seed_regular_of_pieces ∅ hw.nonneg hw.smooth.continuous hw.support hw.value
  have h₁ := hw.smooth.differentiable_iteratedDeriv 1 (by norm_num)
  have h₂ (z : ℝ) := hw.bound 1 (by decide) z
  have h₃ (z : ℝ) := hw.bound 2 (by decide) z
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,show (2:ℕ) = 1+1 by decide] at h₁ h₂ h₃
  simpa using h (fun z _ => ⟨hw.smooth.differentiable (by norm_num) z,h₂ z,h₁ z,h₃ z⟩)

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R15SeedGlobal

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15
open Set Filter BilateralLocal.Petersson.Window
open scoped ContDiff Topology
noncomputable section

theorem seed_profile_global {χ : ℝ → ℂ} (hc : ContDiff ℝ ∞ χ)
    (hs : ∀ x ∉ Icc (1/2:ℝ) 2, χ x = 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {d : ℝ}, 0 < d → ∀ a ξ T : ℝ,
      SeedBump 3 (fun x => χ x * spectralPhase ξ (Real.log x) * R15Spec.profile T d (d*a*x))
        (C*(1+|ξ|+|T|)^3) := by
  obtain ⟨C,hC,h⟩ := seed_profile (a₀:=Real.exp (-8)/2) (a₁:=2*Real.exp 8) hc hs (by positivity)
  refine ⟨C,hC,?_⟩
  intro d hd a ξ T
  by_cases ha : a ∈ Icc (Real.exp (-8)/2) (2*Real.exp 8)
  · exact h ha hd _ _
  have he : (fun x => χ x * spectralPhase ξ (Real.log x) * R15Spec.profile T d (d*a*x)) = 0 := by
    funext x
    by_cases hx : x ∈ Icc (1/2:ℝ) 2
    · have hzero : d*a*x ∉ Icc (d*Real.exp (-8)) (d*Real.exp 8) := by
        intro hp
        have h₁ := (mul_le_mul_iff_right₀ hd).mp ((mul_assoc d a x) ▸ hp.1 :
          d*Real.exp (-8) ≤ d*(a*x))
        have h₂ := (mul_le_mul_iff_right₀ hd).mp ((mul_assoc d a x) ▸ hp.2 :
          d*(a*x) ≤ d*Real.exp 8)
        have ha' : 0 ≤ a := nonneg_of_mul_nonneg_left
          ((Real.exp_pos _).le.trans h₁) (by linarith [hx.1])
        exact ha ⟨by nlinarith [hx.2],by nlinarith [hx.1]⟩
      simp [R15Spec.profile_support T hd _ hzero]
    simp [hs x hx]
  rw [he]
  have ht : 0 ≤ C*(1+|ξ|+|T|)^3 := by positivity
  exact ⟨⟨ht,contDiff_const,fun j _ x => by rw [iteratedDeriv_const_zero,norm_zero];exact ht⟩,
    fun _ _ => rfl⟩

theorem seed_bump_of_compact {χ : ℝ → ℂ} (hc : ContDiff ℝ ∞ χ)
    (hs : ∀ x : ℝ, 2 < |x| → χ x = 0) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ SeedBump n χ C := by
  have h (j : ℕ) := (isCompact_Icc (a:=(-2:ℝ)) (b:=2)).exists_bound_of_continuousOn
    (hc.continuous_iteratedDeriv j (by simp)).continuousOn
  choose L hL using h
  let C := 1+∑ j ∈ Finset.range (n+1), |L j|
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  refine ⟨C,hC,⟨zero_le_one.trans hC,hc.of_le (by simp),?_⟩,hs⟩
  intro j hj x
  by_cases hx : |x| ≤ 2
  · refine ((hL j x (abs_le.mp hx)).trans (le_abs_self _)).trans ?_
    exact (Finset.single_le_sum (f:=fun i => |L i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_add_of_nonneg_left zero_le_one)
  have he : χ =ᶠ[𝓝 x] 0 := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds (not_le.mp hx))] with y hy
    exact hs y hy
  rw [he.iteratedDeriv_eq j,iteratedDeriv_const_zero,norm_zero]
  exact zero_le_one.trans hC

theorem peak_neg (D θ : ℝ) : peak D (-θ) = peak D θ := by
  have h (x : ℝ) : |-x-(round (-x):ℝ)| ≤ |x-(round x:ℝ)| := by
    refine (round_le _ (-round x)).trans_eq ?_
    rw [Int.cast_neg,neg_sub_neg,abs_sub_comm]
  have he := h (-θ)
  rw [neg_neg] at he
  rw [peak,peak,le_antisymm (h θ) he]

end
end Goldbach.Dyadic2k.HighModulus.R15
end

