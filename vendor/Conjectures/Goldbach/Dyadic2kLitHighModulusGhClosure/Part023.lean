import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part022


/- Source module DivisorDirichletSeries

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Complex ArithmeticFunction
open scoped ArithmeticFunction

theorem summable_divisorCard_div_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun q : ℕ => (q.divisors.card : ℝ) / (q : ℝ) ^ s) := by
  let Z : ArithmeticFunction ℂ := (ArithmeticFunction.zeta : ArithmeticFunction ℕ)
  have hζ : LSeriesSummable (Z : ℕ → ℂ) (s : ℂ) := LSeriesSummable_zeta_iff.mpr (by simpa using hs)
  have hC := LSeriesSummable_mul hζ hζ
  change Summable (LSeries.term ((Z * Z : ArithmeticFunction ℂ) : ℕ → ℂ) (s : ℂ)) at hC
  apply hC.norm.congr
  intro n
  by_cases hn : n = 0
  · subst n
    simp [LSeries.term]
  have hN (d : ℕ) (hd : d ∈ n.divisors) : d ≠ 0 := by
    rintro rfl
    exact hn (Nat.zero_dvd.mp (Nat.dvd_of_mem_divisors hd))
  have hDiv : (Z * Z : ArithmeticFunction ℂ) n = (n.divisors.card : ℂ) := by
    rw [show (Z * Z : ArithmeticFunction ℂ) n = (Z * (ArithmeticFunction.zeta : ArithmeticFunction ℕ)) n from rfl,
      coe_mul_zeta_apply]
    calc
      _ = ∑ d ∈ n.divisors, (1 : ℂ) := by
        apply Finset.sum_congr rfl
        intro d hd
        simp [Z, zeta_apply_ne (hN d hd)]
      _ = _ := by simp
  rw [LSeries.term_of_ne_zero hn, hDiv, norm_div, Complex.norm_natCast]
  have hnP : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnP, Complex.ofReal_re]

end Goldbach.Dyadic2k.HighModulus
end

/- Source module KuznetsovWeilSummability

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Complex

noncomputable section

def kuzWeilSeriesTerm (s : ℕ) (hs : 0 < s) (m : (j : ℕ) → ZMod (s * (j + 1)))
    (n : ℤ) (A : ℝ) (W : ℝ → ℂ) (j : ℕ) : ℂ :=
  let q := s * (j + 1)
  letI : NeZero q := ⟨Nat.ne_of_gt (Nat.mul_pos hs (Nat.succ_pos j))⟩
  kloostermanSum q (m j) (n : ZMod q) / (q : ℂ) * W (A / (q : ℝ))

theorem sqrt_div_sq_eq_inv_rpow {q : ℝ} (hq : 0 < q) :
    Real.sqrt q / (q * q) = (q ^ (3 / 2 : ℝ))⁻¹ := by
  have hPow : q ^ (3 / 2 : ℝ) * q ^ (1 / 2 : ℝ) = q ^ 2 := by
    rw [← Real.rpow_add hq, show (3 / 2 : ℝ) + 1 / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  rw [Real.sqrt_eq_rpow, ← pow_two, ← hPow]
  field_simp [(Real.rpow_pos_of_pos hq (1 / 2)).ne', (Real.rpow_pos_of_pos hq (3 / 2)).ne']

 
 
theorem summable_kuzWeilSeriesTerm (s : ℕ) (hs : 0 < s) (m : (j : ℕ) → ZMod (s * (j + 1)))
    {n : ℤ} (hn : n ≠ 0) {A C : ℝ} (hA : 0 < A) (_hC : 0 ≤ C)
    {W : ℝ → ℂ} (hW : ∀ x > 0, ‖W x‖ ≤ C * x) : Summable (kuzWeilSeriesTerm s hs m n A W) := by
  have hMap : Function.Injective (fun j : ℕ => s * (j + 1)) := by
    intro i j h
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hs h)
  have hS := ((summable_divisorCard_div_rpow (s := 3 / 2) (by norm_num)).comp_injective hMap).mul_left
    (Real.sqrt (n.natAbs : ℝ) * C * A)
  apply hS.of_norm_bounded
  intro j
  let q := s * (j + 1)
  have hq : 0 < q := Nat.mul_pos hs (Nat.succ_pos j)
  let _ : NeZero q := ⟨hq.ne'⟩
  have hQ : 0 < (q : ℝ) := by exact_mod_cast hq
  have hG : q.gcd ((m j).val.gcd n.natAbs) ≤ n.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  have hWeil : ‖kloostermanSum q (m j) (n : ZMod q)‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt n.natAbs * Real.sqrt q :=
    (norm_kloostermanSum_le_weil q (m j) n).trans (by gcongr)
  change ‖kloostermanSum q (m j) (n : ZMod q) / (q : ℂ) * W (A / (q : ℝ))‖ ≤
    Real.sqrt (n.natAbs : ℝ) * C * A * ((q.divisors.card : ℝ) / (q : ℝ) ^ (3 / 2 : ℝ))
  rw [norm_mul, norm_div, Complex.norm_natCast]
  calc
    _ ≤ ((q.divisors.card : ℝ) * Real.sqrt n.natAbs * Real.sqrt q / q) * (C * (A / (q : ℝ))) :=
      mul_le_mul (div_le_div_of_nonneg_right hWeil hQ.le) (hW _ (div_pos hA hQ)) (norm_nonneg _)
        (by positivity)
    _ = Real.sqrt (n.natAbs : ℝ) * C * A * q.divisors.card * (Real.sqrt q / ((q : ℝ) * q)) := by ring
    _ = _ := by rw [sqrt_div_sq_eq_inv_rpow hQ, div_eq_mul_inv]; ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9DiskWeil

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Complex Filter MeasureTheory Set
noncomputable section
abbrev CrossCuspModulus (r : ℕ) := {c : ℕ // 0 < c ∧ r.Coprime c}

def crossCuspHeightArithmetic {r s : ℕ} (hs : 0 < s) (hrs : r.Coprime s) (m n : ℤ)
    (c : CrossCuspModulus r) : ℂ :=
  letI : NeZero (s * c.val) := ⟨(Nat.mul_pos hs c.property.1).ne'⟩
  kloostermanSum (s * c.val)
    ((↑(ZMod.unitOfCoprime r (hrs.mul_right c.property.2))⁻¹ : ZMod (s * c.val)) * n) m

theorem summable_crossCuspHeightArithmetic_norm_div_sq {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r.Coprime s) {m : ℤ} (hm : m ≠ 0) (n : ℤ) :
    Summable (fun c : CrossCuspModulus r => ‖crossCuspHeightArithmetic hs hrs m n c‖ /
      (Real.sqrt r * (s * c.val : ℕ)) ^ 2) := by
  have hInjective : Function.Injective (fun c : CrossCuspModulus r => s * c.val) :=
    fun _ _ h => Subtype.ext (Nat.eq_of_mul_eq_mul_left hs h)
  have hS := ((summable_divisorCard_div_rpow (s := 3 / 2) (by norm_num)).comp_injective hInjective).mul_left
    (Real.sqrt (m.natAbs : ℝ) / (r : ℝ))
  refine hS.of_nonneg_of_le (fun _ => by positivity) (fun c => ?_)
  let q : ℕ := s * c.val
  have hq : 0 < q := Nat.mul_pos hs c.property.1
  let : NeZero q := ⟨hq.ne'⟩
  let a : ZMod q := (↑(ZMod.unitOfCoprime r (hrs.mul_right c.property.2))⁻¹ : ZMod q) * n
  have hG : q.gcd (a.val.gcd m.natAbs) ≤ m.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hm) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  have hWeil : ‖crossCuspHeightArithmetic hs hrs m n c‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt m.natAbs * Real.sqrt q :=
    (norm_kloostermanSum_le_weil q a m).trans (by gcongr)
  have hQ : 0 < (q : ℝ) := by exact_mod_cast hq
  have hR : 0 < (r : ℝ) := by exact_mod_cast hr
  change _ / (Real.sqrt r * (q : ℝ)) ^ 2 ≤ Real.sqrt m.natAbs / (r : ℝ) *
    ((q.divisors.card : ℝ) / (q : ℝ) ^ (3 / 2 : ℝ))
  rw [mul_pow, Real.sq_sqrt hR.le]
  refine (div_le_div_of_nonneg_right hWeil (by positivity)).trans_eq ?_
  rw [show (q : ℝ) ^ 2 = (q : ℝ) * (q : ℝ) from pow_two _]
  have hEq := sqrt_div_sq_eq_inv_rpow hQ
  rw [div_eq_mul_inv, mul_inv] at hEq
  rw [div_eq_mul_inv (3 : ℝ) 2] at hEq
  simp only [div_eq_mul_inv, mul_inv]
  linear_combination ((q.divisors.card : ℝ) * Real.sqrt m.natAbs * (r : ℝ)⁻¹) * hEq

def kuzHolomorphicDiskTerm (g : ℝ → ℂ) (a b v : ℝ) (j : ℕ) : ℂ :=
  (((2 * j + 1 : ℕ) : ℂ) * besselJ (2 * j + 1 : ℕ) (v : ℂ)) *
    ∫ x in Icc a b, g x * besselJ (2 * j + 1 : ℕ) (x : ℂ)

private theorem exists_norm_kuzHolomorphicDiskTerm_le {g : ℝ → ℂ} (hg : Continuous g)
    {a b : ℝ} (ha : 0 < a) (V : ℝ) :
    ∃ C : ℕ → ℝ, Summable C ∧ (∀ j, 0 ≤ C j) ∧
      ∀ j v, 0 < v → v ≤ V → ‖kuzHolomorphicDiskTerm g a b v j‖ ≤ v * C j := by
  let T := max 1 (max (V / 2) (b / 2))
  have hT : 1 ≤ T := le_max_left _ _
  let A := Real.exp (T ^ 2)
  let M := ∫ x in Icc a b, ‖g x‖
  have hM : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  let C (j : ℕ) := (2 * T ^ 2) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ) * (A * A * M)
  have hInj : Function.Injective (fun j : ℕ => 2 * j + 1) := by
    intro i j h
    dsimp only at h
    omega
  refine ⟨C, ((Real.summable_pow_div_factorial (2 * T ^ 2)).comp_injective hInj).mul_right _,
    fun _ => by dsimp only [C]; positivity, ?_⟩
  intro j v hv hvV
  let n := 2 * j + 1
  have hN : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hF : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hExp (x : ℝ) (hx : 0 < x) (hXt : x / 2 ≤ T) : Real.exp ((x / 2) ^ 2) ≤ A :=
    Real.exp_le_exp.mpr (pow_le_pow_left₀ (div_nonneg hx.le (by norm_num)) hXt _)
  have hJ (x : ℝ) (hx : 0 < x) (hXt : x / 2 ≤ T) :
      ‖besselJ (n : ℂ) (x : ℂ)‖ ≤ T ^ n * A := by
    refine (norm_besselJ_nat_le_factorial n hx).trans ((div_le_div_of_nonneg_right ?_ (by positivity)).trans
      (div_le_self (by positivity) hF))
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hXt _) (hExp x hx hXt)
      (by positivity) (by positivity)
  have hVT : v / 2 ≤ T := (div_le_div_of_nonneg_right hvV (by norm_num : 0 ≤ (2 : ℝ))).trans
    ((le_max_left _ _).trans (le_max_right _ _))
  have hvPow : (v / 2) ^ n ≤ v * T ^ n := by
    dsimp only [n]
    rw [pow_succ, pow_succ]
    calc
      _ ≤ T ^ (2 * j) * (v * T) := mul_le_mul (pow_le_pow_left₀ (by positivity) hVT _)
        (show v / 2 ≤ v * T from (div_le_self hv.le (by norm_num)).trans (le_mul_of_one_le_right hv.le hT))
        (by positivity) (by positivity)
      _ = _ := by ring
  have hvJ : ‖besselJ (n : ℂ) (v : ℂ)‖ ≤ v * (T ^ n * A / n.factorial) := by
    refine (norm_besselJ_nat_le_factorial n hv).trans ?_
    simp only [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      _ ≤ (v * T ^ n) * A := mul_le_mul hvPow (hExp v hv hVT) (by positivity) (by positivity)
      _ = _ := by ring
  have hI : ‖∫ x in Icc a b, g x * besselJ (n : ℂ) (x : ℂ)‖ ≤ (T ^ n * A) * M := by
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le ((hg.continuousOn.integrableOn_compact isCompact_Icc).norm.const_mul
      (T ^ n * A))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [norm_mul, mul_comm (T ^ n * A)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact hJ x (ha.trans_le hx.1) ((div_le_div_of_nonneg_right hx.2 (by norm_num : 0 ≤ (2 : ℝ))).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  change ‖(n : ℂ) * besselJ (n : ℂ) (v : ℂ) *
    (∫ x in Icc a b, g x * besselJ (n : ℂ) (x : ℂ))‖ ≤ _
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  calc
    _ ≤ ((2 ^ n) * (v * (T ^ n * A / n.factorial))) * ((T ^ n * A) * M) :=
      mul_le_mul (mul_le_mul hN hvJ (norm_nonneg _) (by positivity)) hI (norm_nonneg _) (by positivity)
    _ = v * C j := by
      change _ = v * ((2 * T ^ 2) ^ n / (n.factorial : ℝ) * (A * A * M))
      rw [mul_pow, pow_two T, mul_pow]
      ring

theorem summable_norm_kuzCrossCusp_holomorphicDisk {r s : ℕ} (hr : 0 < r)
    (hs : 0 < s) (hrs : r.Coprime s) {m n : ℤ} (hm : m ≠ 0) {X : ℝ} (hX : 0 < X)
    {g : ℝ → ℂ} (hg : Continuous g) {a b : ℝ} (ha : 0 < a) :
    let q (c : CrossCuspModulus r) := Real.sqrt r * (s * c.val : ℕ)
    let v (c : CrossCuspModulus r) := 4 * Real.pi * (X / q c)
    Summable (fun p : CrossCuspModulus r × ℕ =>
      ‖crossCuspHeightArithmetic hs hrs m n p.1 / (q p.1 : ℂ) *
        kuzHolomorphicDiskTerm g a b (v p.1) p.2‖) := by
  let q (c : CrossCuspModulus r) : ℝ := Real.sqrt r * (s * c.val : ℕ)
  let L := Real.sqrt r * (s : ℝ)
  have hL : 0 < L := mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hr)) (by exact_mod_cast hs)
  have hqL (c : CrossCuspModulus r) : L ≤ q c := by
    have hc : 1 ≤ (c.val : ℝ) := by exact_mod_cast c.property.1
    rw [show q c = L * (c.val : ℝ) by dsimp only [q, L]; push_cast; ring]
    exact (mul_one L).symm.trans_le (mul_le_mul_of_nonneg_left hc hL.le)
  have hq (c : CrossCuspModulus r) : 0 < q c := hL.trans_le (hqL c)
  let V := 4 * Real.pi * (X / L)
  obtain ⟨D, hD, hD₀, hDb⟩ := exists_norm_kuzHolomorphicDiskTerm_le hg ha V
  let B (c : CrossCuspModulus r) : ℝ := ‖crossCuspHeightArithmetic hs hrs m n c‖ / q c ^ 2
  have hB : Summable B := summable_crossCuspHeightArithmetic_norm_div_sq hr hs hrs hm n
  have hB₀ (c : CrossCuspModulus r) : 0 ≤ B c := by dsimp only [B]; positivity
  have hDb' (j : ℕ) : 0 ≤ (4 * Real.pi * X) * D j :=
    mul_nonneg (by positivity) (hD₀ j)
  refine (hB.mul_of_nonneg (hD.mul_left (4 * Real.pi * X)) hB₀ hDb').of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun p => ?_)
  let v := 4 * Real.pi * (X / q p.1)
  have hvV : v ≤ V := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hX.le hL (hqL p.1)) (by positivity)
  change ‖crossCuspHeightArithmetic hs hrs m n p.1 / (q p.1 : ℂ) *
    kuzHolomorphicDiskTerm g a b v p.2‖ ≤ B p.1 * ((4 * Real.pi * X) * D p.2)
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (hq p.1).le]
  refine (mul_le_mul_of_nonneg_left (hDb p.2 v (mul_pos (by positivity) (div_pos hX (hq _))) hvV)
    (by positivity)).trans_eq ?_
  dsimp only [B, v]
  field_simp [(hq p.1).ne']

theorem tsum_crossCusp_holomorphicDisk_comm {r s : ℕ} (hr : 0 < r)
    (hs : 0 < s) (hrs : r.Coprime s) {m n : ℤ} (hm : m ≠ 0) {X : ℝ} (hX : 0 < X)
    {g : ℝ → ℂ} (hg : Continuous g) {a b : ℝ} (ha : 0 < a) :
    let q (c : CrossCuspModulus r) := Real.sqrt r * (s * c.val : ℕ)
    let v (c : CrossCuspModulus r) := 4 * Real.pi * (X / q c)
    (∑' c : CrossCuspModulus r, ∑' j : ℕ, crossCuspHeightArithmetic hs hrs m n c / (q c : ℂ) *
      kuzHolomorphicDiskTerm g a b (v c) j) =
      ∑' j : ℕ, ∑' c : CrossCuspModulus r, crossCuspHeightArithmetic hs hrs m n c / (q c : ℂ) *
        kuzHolomorphicDiskTerm g a b (v c) j := by
  exact (summable_norm_kuzCrossCusp_holomorphicDisk hr hs hrs (n := n) hm hX hg (b := b) ha).of_norm.tsum_comm.symm

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8WaveKernel

-/
section
open MeasureTheory Set
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section
namespace R8Spectrum

variable {Ω : Type} [MeasurableSpace Ω] (p : R8Spectrum Ω)

theorem order_meas : Measurable p.order :=
  (Complex.continuous_ofReal.measurable.comp p.mu).add
    ((Complex.continuous_ofReal.measurable.comp p.ma).mul measurable_const)

set_option maxHeartbeats 500000 in
theorem K_meas (ε : ℤ) : Measurable (Function.uncurry (p.K ε)) := by
  have hw : Measurable (fun z : Ω × ℝ => p.w z.1) := p.mw.comp measurable_fst
  have ho : Measurable (fun z : Ω × ℝ => p.order z.1) := p.order_meas.comp measurable_fst
  have hh : Measurable (fun z : ℕ × ℝ => r7HolKernel z.1 z.2) := by
    apply measurable_from_prod_countable_right
    intro k
    exact measurable_const.mul (r7_measurable_hol k measurable_id)
  unfold Function.uncurry K
  apply Measurable.ite (measurableSet_eq_fun hw measurable_const)
  · by_cases he : ε = 1
    · simp only [he,↓reduceIte,r7WaveKernel]
      exact measurable_const.mul (r7_measurable_J ho measurable_snd)
    · simp only [he,↓reduceIte,r7WaveKernel]
      exact measurable_const.mul (r7_measurable_K ho measurable_snd)
  · by_cases he : ε = 1
    · simp only [he,↓reduceIte]
      simpa only [Function.comp_def] using hh.comp (hw.prodMk (measurable_snd (α := Ω) (β := ℝ)))
    · simp only [he,↓reduceIte]
      exact measurable_const

theorem K_meas_exp (ε : ℤ) :
    Measurable (fun q : Ω × ℝ => p.K ε q.1 (Real.exp q.2)) :=
  by
    have hp : Measurable (fun q : Ω × ℝ => (q.1,Real.exp q.2)) := by fun_prop
    simpa only [Function.comp_def,Function.uncurry] using (p.K_meas ε).comp hp

theorem K_hol (ε : ℤ) {j k : ℕ} (hk : k ∈ weightSet j) (i : p.H k) :
    R7BesselBand j (p.a (p.hol k i)) (p.K ε (p.hol k i)) := by
  have hk' : 2 ≤ k := by
    have h₀ := (Finset.mem_Ico.mp hk).1
    have h₁ : 1 ≤ (2:ℕ)^(2*j) := one_le_pow₀ (by decide)
    omega
  obtain ⟨hw,ha⟩ := p.holData k hk' i
  have hn : k ≠ 0 := by omega
  rw [ha]
  unfold K
  by_cases he : ε = 1
  · simpa only [he,hw,hn,↓reduceIte] using r7_hol_band hk
  · simpa only [K,he,hw,hn,↓reduceIte] using R7BesselBand.zero (j := j) 0

theorem K_ord (ε : ℤ) {j : ℕ} {i : Ω} (hw : p.w i = 0) (ha : p.a i = 0)
    (hu : p.u i ∈ r7SpectralWindow j) :
    R7BesselBand j (p.a i) (p.K ε i) := by
  obtain ⟨hl,hu'⟩ := r7_window_band hu
  unfold K
  by_cases he : ε = 1
  · simpa only [he,hw,order,ha,Complex.ofReal_zero,zero_mul,add_zero,↓reduceIte]
      using r7_wave_band (R7BesselBand.ordinaryJ _ hl hu')
  · simpa only [K,he,hw,order,ha,Complex.ofReal_zero,zero_mul,add_zero,↓reduceIte]
      using r7_wave_band (R7BesselBand.ordinaryK _ hl hu')

theorem K_exc (ε : ℤ) (h : ∀ i, p.a i ≤ 1/9) (i : p.E) :
    R7BesselBand 0 (p.a (p.exc i)) (p.K ε (p.exc i)) := by
  obtain ⟨hw,hu,hl⟩ := p.excData i
  have hh := (h (p.exc i)).trans (by norm_num : (1:ℝ)/9 ≤ 1/4)
  unfold K
  by_cases he : ε = 1
  · simpa only [he,hw,order,hu,Complex.ofReal_zero,zero_add,↓reduceIte]
      using r7_wave_band (R7BesselBand.exceptionalJ _ hl hh rfl)
  · simpa only [K,he,hw,order,hu,Complex.ofReal_zero,zero_add,↓reduceIte]
      using r7_wave_band (R7BesselBand.exceptionalK _ hl hh rfl)

end R8Spectrum
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8WaveDiscrete

-/
section
open MeasureTheory Set
open scoped UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section
namespace R8Spectrum

variable {Ω : Type} [MeasurableSpace Ω] {p : R8Spectrum Ω}
  {N : ℕ} {ε : ℤ} {B : Ω → ℕ → ℂ}

local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.H k₀) := p₀.fH k₀
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) : Fintype p₀.E := p₀.fE
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.shell k₀) := p₀.shellFintype k₀

theorem ord_range (p : R8Spectrum Ω) (j : ℕ) (i : p.shell j) :
    |p.u (p.ord i)| ≤ 4*(2:ℝ)^(2*j) := i.property.2.le

theorem exc_range (p : R8Spectrum Ω) (h : ∀ i, p.a i ≤ 1/9) (i : p.E) :
    0 ≤ p.a (p.exc i) ∧ p.a (p.exc i) ≤ 1/3 :=
  ⟨(p.excData i).2.2,(h _).trans (by norm_num)⟩

theorem Expansion.discrete (d : p.Expansion N ε B) (he : ε ≠ 0)
    (h : ∀ i, p.a i ≤ 1/9) (j : ℕ) :
    discreteBand N j B (p.μd j) := by
  unfold μd
  split
  · exact .mk p.hol (fun i : p.shell j => p.ord i) p.exc d.F
      (fun i => d.f i) d.g d.holOrtho (d.ordOrtho _) d.excOrtho
      (fun i => p.u (p.ord i)) (fun i => p.a (p.exc i))
      (p.ord_range j) (p.exc_range h) ε he d.holTable (fun i => d.ordTable i) d.excTable
  · let e : Empty → Ω := Empty.elim
    let g : Empty → ℍ → ℂ := Empty.elim
    have hg : maassFamily N g := by
      refine ⟨fun i => i.elim,fun i => i.elim,fun c => ?_⟩
      simp [maassPacket]
    have hzero : maassBand e = 0 := by simp [maassBand]
    have hD : discreteBand N j B
        (holBand p.hol j + maassBand (fun i : p.shell j => p.ord i) + maassBand e) :=
      .mk p.hol (fun i : p.shell j => p.ord i) e d.F
        (fun i => d.f i) g d.holOrtho (d.ordOrtho _) hg
        (fun i => p.u (p.ord i)) (fun _ => 0) (p.ord_range j) (fun i => i.elim)
        ε he d.holTable (fun i => d.ordTable i) (fun i => i.elim)
    rwa [hzero] at hD

end R8Spectrum
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8WaveAE

-/
section
open MeasureTheory Set
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section
namespace R8Spectrum

variable {Ω : Type} [MeasurableSpace Ω] (p : R8Spectrum Ω)

local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.H k₀) := p₀.fH k₀
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) : Fintype p₀.E := p₀.fE
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.shell k₀) := p₀.shellFintype k₀

theorem kernel_wave (ε : ℤ) (j : ℕ) :
    ∀ᵐ i ∂p.μc j, R7BesselBand j (p.a i) (p.K ε i) := by
  unfold μc
  filter_upwards [r7_wave_cut_mem p.ν p.mu j,
    ae_mono (r7_wave_cut_le p.ν p.u j) p.waveData] with i hi hw
  exact p.K_ord ε hw.1 hw.2 hi

theorem kernel_disc [MeasurableSingletonClass Ω] (ε : ℤ) (h : ∀ i, p.a i ≤ 1/9) (j : ℕ) :
    ∀ᵐ i ∂p.μd j, R7BesselBand j (p.a i) (p.K ε i) := by
  unfold μd
  rw [ae_add_measure_iff,ae_add_measure_iff]
  refine ⟨⟨?_,?_⟩,?_⟩
  · unfold holBand
    refine ae_finsetSum_measure_iff.mpr (fun k hk =>
      ae_finsetSum_measure_iff.mpr (fun i _ => ?_))
    rw [ae_dirac_eq]
    exact Filter.eventually_pure.mpr (p.K_hol ε hk i)
  · unfold maassBand
    refine ae_finsetSum_measure_iff.mpr (fun i _ => ?_)
    rw [ae_dirac_eq]
    exact Filter.eventually_pure.mpr (p.K_ord ε (p.ordData i).1 (p.ordData i).2 i.property)
  · by_cases hj : j = 0
    · subst j
      rw [if_pos rfl]
      unfold maassBand
      refine ae_finsetSum_measure_iff.mpr (fun i _ => ?_)
      rw [ae_dirac_eq]
      exact Filter.eventually_pure.mpr (p.K_exc ε h i)
    · simp [hj]

theorem kernel [MeasurableSingletonClass Ω] (ε : ℤ) (h : ∀ i, p.a i ≤ 1/9) (j : ℕ) :
    ∀ᵐ i ∂(p.μd j + p.μc j), R7BesselBand j (p.a i) (p.K ε i) :=
  ae_add_measure_iff.mpr ⟨p.kernel_disc ε h j,p.kernel_wave ε j⟩

end R8Spectrum
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8WaveClassical

-/
section
open MeasureTheory Set
open scoped ComplexConjugate ContDiff
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section
namespace R8Spectrum

variable {Ω : Type} [MeasurableSpace Ω] (p : R8Spectrum Ω)
  {r s : ℕ} [NeZero (r*s)] {ε εL εR εD εD' : ℤ}
  {B B' : Ω → ℕ → ℂ} {t : Ω → ℝ}

def Formula (r s : ℕ) (ε : ℤ) (B B' : Ω → ℕ → ℂ) : Prop :=
  ∀ X : ℝ, 0 < X → ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ →
    Function.support φ ⊆ Set.Icc (-8:ℝ) 8 →
    ∀ m n : ℕ, 0 < m → 0 < n →
      BilateralLocal.geom r s ε (fun w => φ (Real.log (w/X))) m n =
        ∫ i, r7SpectralIntegral X φ (p.K ε i) * (conj (B i m)*B' i n) ∂p.mass

theorem parameter_bound (hn : Odd (r*s)) (hl : R7Local)
    (hm : ∀ i, R7ModePair (r*s) (B i) (B' i) (t i) (p.a i)) (i : Ω) :
    p.a i ≤ 1/9 :=
  (((R7ModePair.split hn (hm i)).1.out hn hl).1).2

def classical [MeasurableSingletonClass Ω] (hn : Odd (r*s)) (hl : R7Local)
    (hm : ∀ i, R7ModePair (r*s) (B i) (B' i) (t i) (p.a i))
    (dL : p.Expansion (r*s) εD B) (dR : p.Expansion (r*s) εD' B')
    (hD : εD ≠ 0) (hD' : εD' ≠ 0)
    (wL : R7Synthesis (r*s) εL p.ν p.u B) (wR : R7Synthesis (r*s) εR p.ν p.u B')
    (hf : p.Formula r s ε B B') : R7Classical r s ε := by
  have ha := p.parameter_bound hn hl hm
  refine ⟨Ω,inferInstance,inferInstance,p.μd,p.μc,p.ν,B,B',t,p.a,p.u,εL,εR,p.K ε,hm,
    dL.discrete hD ha,dR.discrete hD' ha,r7_wave_cut_le p.ν p.u,
    r7_wave_cut_upper p.ν p.mu,wL,wR,p.K_meas_exp ε,p.kernel ε ha,?_⟩
  intro _ X hx φ hφ hs m n hm' hn'
  rw [p.total]
  exact hf X hx φ hφ hs m n hm' hn'

end R8Spectrum
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8WaveRho

-/
section
open MeasureTheory Set
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section

def r8HolBessel (k : ℕ) (x : ℝ) : ℂ :=
  4*Complex.I^k*Complex.besselJ (↑(k-1:ℕ):ℂ) x

def r8WaveBessel (ε : ℤ) (t : ℂ) : ℝ → ℂ :=
  if ε = 1 then r7BesselJ t else r7BesselK t

def r8RhoTerm (T : (ℝ → ℂ) → ℂ) (ε : ℤ) (m n : ℕ) (t : ℂ)
    (h : ℝ) (L R : ℕ → ℂ) : ℂ :=
  T (r8WaveBessel ε t) * ((Real.sqrt ((m:ℝ)*n):ℂ) / (h:ℂ) * (conj (L m)*R n))

namespace R8Spectrum

variable {Ω : Type} [MeasurableSpace Ω] {p : R8Spectrum Ω}
  {N : ℕ} {εD εD' : ℤ} {B B' : Ω → ℕ → ℂ}

local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.H k₀) := p₀.fH k₀
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) : Fintype p₀.E := p₀.fE

def holTerm (dL : p.Expansion N εD B) (dR : p.Expansion N εD' B')
    (T : (ℝ → ℂ) → ℂ) (m n k : ℕ) (i : p.H k) : ℂ :=
  T (r8HolBessel k) * ((Real.Gamma k:ℂ) * (Real.sqrt ((m:ℝ)*n):ℂ) *
    (conj (r7HolRho (dL.F k i) m)*r7HolRho (dR.F k i) n))

def regularTerm (p : R8Spectrum Ω) (B B' : Ω → ℕ → ℂ)
    (T : (ℝ → ℂ) → ℂ) (ε : ℤ) (m n : ℕ) (i : Ω) : ℂ :=
  let h := Real.cosh (Real.pi * p.u i)
  r8RhoTerm T ε m n (p.u i) h (r7WaveRho h (B i)) (r7WaveRho h (B' i))

def exceptionalTerm (p : R8Spectrum Ω) (B B' : Ω → ℕ → ℂ)
    (T : (ℝ → ℂ) → ℂ) (ε : ℤ) (m n : ℕ) (i : Ω) : ℂ :=
  let h := Real.cos (Real.pi * p.a i)
  r8RhoTerm T ε m n ((p.a i:ℂ)*Complex.I) h (r7WaveRho h (B i)) (r7WaveRho h (B' i))

def series (dL : p.Expansion N εD B) (dR : p.Expansion N εD' B')
    (T : (ℝ → ℂ) → ℂ) (ε : ℤ) (m n : ℕ) : ℂ :=
  (if ε = 1 then
    ∑' k : {k : ℕ | 2 ≤ k}, ∑ i, holTerm dL dR T m n k i
   else 0) +
  (∑' i : p.I, p.regularTerm B B' T ε m n (p.ord i)) +
  (∑ i : p.E, p.exceptionalTerm B B' T ε m n (p.exc i)) +
  (∫ i, p.regularTerm B B' T ε m n i ∂p.ν)

end R8Spectrum
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9Even

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set Complex
def r9J (g : ℝ → ℂ) (a b : ℝ) (k : ℕ) :=
  ∫ x in Icc a b, g x * besselJ (k:ℂ) (x:ℂ)

def r9Even (g : ℝ → ℂ) (a b : ℝ) (j : ℕ) :=
  I^(2*j) * r9J (fun x => g x * (x:ℂ)/2) a b (2*j)

variable {a b : ℝ} {g : ℝ → ℂ}
theorem r9_J_summable (hg : Continuous g) (ha : 0 < a) (hab : a ≤ b) :
    Summable (r9J g a b) := by
  let M := ∫ x in Icc a b, ‖g x‖
  have hs := ((Real.summable_pow_div_factorial (b / 2)).mul_right (Real.exp ((b/2)^2))).mul_right M
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hs
  intro n
  have hi : IntegrableOn g (Icc a b) volume := hg.continuousOn.integrableOn_compact (isCompact_Icc (a:=a) (b:=b))
  unfold r9J
  unfold M
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.norm.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [norm_mul,mul_comm]
  have hx' := ha.trans_le hx.1
  refine mul_le_mul_of_nonneg_right ((norm_besselJ_nat_le_factorial n hx').trans ?_) (norm_nonneg _)
  rw [div_mul_eq_mul_div]
  have hb := ha.trans_le hab
  gcongr <;> exact hx.2

theorem r9_even_summable (hg : Continuous g) (ha : 0 < a) (hab : a ≤ b) :
    Summable (r9Even g a b) := by
  have h := r9_J_summable (g:=fun x => g x * (x:ℂ)/2) (by fun_prop) ha hab
  have hi : Function.Injective (fun j : ℕ => 2*j) := by
    intro j l he
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he
  apply Summable.of_norm
  simpa only [r9Even,norm_mul,norm_pow,Complex.norm_I,one_pow,one_mul,Function.comp_def] using
    (h.comp_injective hi).norm

theorem r9_even_sub (hg : Continuous g) (a b : ℝ) (j : ℕ) :
    r9Even g a b (j+1) - r9Even g a b j =
      I^(2*j+2) * ((↑(2*j+1:ℕ):ℂ) * r9J g a b (2*j+1)) := by
  have hi (n : ℕ) : IntegrableOn (fun x : ℝ => g x * (x:ℂ)/2 * besselJ n x) (Icc a b) :=
    ((show Continuous (fun x : ℝ => g x * (x:ℂ)/2) by fun_prop).mul
     ((continuous_besselJ_nat_argument n).comp continuous_ofReal)).continuousOn.integrableOn_compact
     isCompact_Icc
  unfold r9Even r9J
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_sub ((hi _).const_mul _) ((hi _).const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  rw [show 2*(j+1)=2*j+2 by omega,pow_add,I_sq]
  have he := Complex.two_mul_self_mul_besselJ (↑(2*j+1:ℕ):ℂ) x
  rw [show (↑(2*j+1:ℕ):ℂ)-1 = ↑(2*j:ℕ) by push_cast;ring,
      show (↑(2*j+1:ℕ):ℂ)+1 = ↑(2*j+2:ℕ) by push_cast;ring] at he
  linear_combination (I^(2*j)*g x/2)*he

theorem r9_diagonal_sum (hg : Continuous g) (ha : 0 < a) (hab : a ≤ b) :
    ∑' j : ℕ, I^(2*j+2) * ((↑(2*j+1:ℕ):ℂ) * r9J g a b (2*j+1)) =
      -r9J (fun x => g x * (x:ℂ)/2) a b 0 := by
  have h := r9_even_summable hg ha hab
  simp_rw [← r9_even_sub hg]
  rw [((summable_nat_add_iff 1).mpr h).tsum_sub h, h.tsum_eq_zero_add]
  simp [r9Even]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9Radial

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Complex Set
variable {r s m n : ℕ} (hs : 0 < s) (hrs : r.Coprime s)
    {a b : ℝ} {g : ℝ → ℂ}

def r9Modulus (s : ℕ) (c : CrossCuspModulus r) := Real.sqrt r * (s*c.val:ℕ)

def r9Arg (s m n : ℕ) (c : CrossCuspModulus r) :=
  4*Real.pi*(Real.sqrt ((m:ℝ)*n)/r9Modulus s c)

def r9Arith (m n : ℕ) (c : CrossCuspModulus r) :=
  crossCuspHeightArithmetic hs hrs m n c / (r9Modulus s c:ℂ)

def r9Disk (g : ℝ → ℂ) (a b v : ℝ) :=
  ∫ x in Icc a b, g x * (((x:ℂ)*(v:ℂ)/4) *
    ∫ t in (0:ℝ)..1, r9J0 (x*Real.sqrt t)*r9J0 (v*Real.sqrt t))

def r9Correction (g : ℝ → ℂ) (a b : ℝ) (m n : ℕ) :=
  ∑' c : CrossCuspModulus r, r9Arith hs hrs m n c * r9Disk g a b (r9Arg s m n c)

def r9PeterssonGeom (m n j : ℕ) :=
  ∑' c : CrossCuspModulus r, r9Arith hs hrs m n c *
    besselJ (↑(2*j+1:ℕ):ℂ) (r9Arg s m n c:ℂ)

def r9Off (g : ℝ → ℂ) (a b : ℝ) (m n j : ℕ) :=
  r9PeterssonGeom hs hrs m n j * (↑(2*j+1:ℕ):ℂ) * r9J g a b (2*j+1)

theorem r9_off_eq (g : ℝ → ℂ) (a b : ℝ) (m n j : ℕ) :
    r9Off hs hrs g a b m n j =
      ∑' c : CrossCuspModulus r, r9Arith hs hrs m n c *
        kuzHolomorphicDiskTerm g a b (r9Arg s m n c) j := by
  unfold r9Off r9PeterssonGeom r9J
  rw [← tsum_mul_right,← tsum_mul_right]
  apply tsum_congr
  intro c
  unfold kuzHolomorphicDiskTerm
  ring

theorem r9_off_disk (hr : 0 < r) (hg : Continuous g) (ha : 0 < a)
    (hm : 0 < m) (hn : 0 < n) :
    Summable (r9Off hs hrs g a b m n) ∧
    (∑' j, r9Off hs hrs g a b m n j) = r9Correction hs hrs g a b m n := by
  have hX : 0 < Real.sqrt ((m:ℝ)*n) := by positivity
  have hm' : (m:ℤ) ≠ 0 := by positivity
  have hi := (summable_norm_kuzCrossCusp_holomorphicDisk hr hs hrs (n:=n)
    hm' hX hg (b:=b) ha).of_norm
  constructor
  · simp_rw [funext (r9_off_eq hs hrs g a b m n)]
    exact hi.prod_symm.prod
  simp_rw [r9_off_eq]
  rw [show (∑' j : ℕ, ∑' c : CrossCuspModulus r, r9Arith hs hrs m n c *
      kuzHolomorphicDiskTerm g a b (r9Arg s m n c) j) =
      ∑' c : CrossCuspModulus r, ∑' j : ℕ, r9Arith hs hrs m n c *
        kuzHolomorphicDiskTerm g a b (r9Arg s m n c) j from
      (tsum_crossCusp_holomorphicDisk_comm hr hs hrs (n:=n) hm' hX hg ha).symm]
  apply tsum_congr
  intro c
  rw [tsum_mul_left]
  have hv : 0 < r9Arg s m n c := by
    have hc := c.property.1
    unfold r9Arg r9Modulus
    positivity
  exact congrArg (r9Arith hs hrs m n c * ·)
    (integral_r9J0_disk_eq_besselJOddCoefficients hg ha hv).symm

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9Petersson

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Complex Set
namespace R8Spectrum
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.H k₀) := p₀.fH k₀
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) : Fintype p₀.E := p₀.fE
variable {Ω : Type} [MeasurableSpace Ω] {p : R8Spectrum Ω}
  {r s : ℕ} {εD εD' : ℤ} {B B' : Ω → ℕ → ℂ} 
  (dL : p.Expansion (r*s) εD B) (dR : p.Expansion (r*s) εD' B')
  (hs : 0 < s) (hrs : r.Coprime s)

def R9Petersson : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → ∀ j : ℕ,
    let k := 2*j+2
    ∑ i, conj (holCoeff (dL.F k i) m) * holCoeff (dR.F k i) n =
      (↑(2*j+1:ℕ):ℂ)*((if r=1 ∧ m=n then 1 else 0) +
        2*(Real.pi:ℂ)*(Complex.I^k)⁻¹*r9PeterssonGeom hs hrs m n j)

end R8Spectrum

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8SpecFlip

-/
section
open Finset MeasureTheory
open scoped ComplexConjugate UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section

variable {N q : ℕ} {χ : DirichletCharacter ℂ q} {f : ℍ → ℂ} {t : ℝ}

namespace BilateralLocal.Petersson

theorem cpow_imag_flip (t : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    conj ((y:ℂ)^((t:ℂ)*Complex.I)) = (y:ℂ)^(((-t:ℝ):ℂ)*Complex.I) := by
  have hp : (y:ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hy]
    exact Real.pi_pos.ne
  have h := Complex.cpow_conj (y:ℂ) ((t:ℂ)*Complex.I) hp
  rw [Complex.conj_ofReal,map_mul,Complex.conj_I,Complex.conj_ofReal,mul_neg] at h
  rw [h.symm,Complex.ofReal_neg,neg_mul]

theorem twistedPower_flip [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :
    conj (twistedPower χ t n) = twistedPower χ⁻¹ (-t) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hp := cpow_imag_flip t (show (0:ℝ) ≤ n from Nat.cast_nonneg n)
  rw [Complex.ofReal_natCast] at hp
  have hc : conj (χ (n : ZMod q)) = χ⁻¹ (n : ZMod q) := MulChar.star_apply' _ _
  rw [twistedPower_apply,twistedPower_apply,powerI_pos t hn,powerI_pos (-t) hn,map_mul,hp,hc]

theorem twistedDivisor_flip [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :
    conj (twistedDivisor χ t n) = twistedDivisor χ t n := by
  calc
    _ = twistedDivisor χ⁻¹ (-t) n := by
      simp only [twistedDivisor,ArithmeticFunction.mul_apply,map_sum,map_mul,twistedPower_flip]
    _ = _ := by rw [twistedDivisor_dual]

theorem twistedOld_flip [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    (N : ℕ) (w : ℕ → ℤ → ℂ) (m : ℤ) :
    conj (twistedOld χ t N w (-m)) = twistedOld χ t N (fun d s => conj (w d (-s))) m := by
  simp only [twistedOld,twistedDilate,map_sum,map_mul,Int.sign_neg,Int.natAbs_neg]
  apply sum_congr rfl
  intro d _
  by_cases h : d ∣ m.natAbs <;> simp [h,twistedDivisor_flip]

theorem characterBasisMember.flip [NeZero N] (hf : characterBasisMember N χ t f) :
    characterBasisMember N χ t (fun z => conj (f z)) := by
  have : NeZero q := ⟨fun he => by
    have hd := hf.conductor
    rw [he,zero_pow (by decide : 2 ≠ 0),zero_dvd_iff] at hd
    exact NeZero.ne N hd⟩
  refine ⟨hf.conductor,Complex.continuous_conj.comp hf.cont,
    fun γ hγ z => congrArg _ (hf.level γ hγ z),?_,?_,?_⟩
  · obtain ⟨w,hw⟩ := hf.modes
    have he := R8Sampling.raw_flip hw
    simp_rw [twistedOld_flip] at he
    exact ⟨_,he⟩
  · intro hq y hy
    rw [R8Sampling.horizontal_flip,neg_zero,hf.ramified_mean hq _ hy,map_zero]
  intro hq
  obtain ⟨a,b,he⟩ := hf.unramified_mean hq
  refine ⟨conj b,conj a,?_⟩
  intro y hy
  rw [R8Sampling.horizontal_flip,neg_zero,he _ hy,map_mul,Complex.conj_ofReal,map_add,map_mul,
    map_mul,cpow_imag_flip t hy.le,cpow_imag_flip (-t) hy.le,neg_neg,add_comm]

theorem exactChart.flip {A : ℤ → ℂ} (ha : exactChart N f A t) :
    exactChart N (fun z => conj (f z)) (fun m => conj (A (-m))) t := by
  obtain ⟨r,s,a,b,c,d,hr,hw,hL,he⟩ := ha
  exact ⟨r,s,a,b,c,d,hr,hw,hL,R8Sampling.raw_flip he⟩

end BilateralLocal.Petersson

theorem R7ModePair.waveRaw [NeZero N] (hf : characterBasisMember N χ t f)
    {A A' : ℤ → ℂ} (h₁ : exactChart N f A t) (h₂ : exactChart N f A' t)
    {ε τ : ℤ} (hε : |ε| = 1) (hτ : |τ| = 1) :
    R7ModePair N (fun n => A (ε*n) / (Real.sqrt (Real.cosh (Real.pi*t)):ℂ))
      (fun n => A' (τ*n) / (Real.sqrt (Real.cosh (Real.pi*t)):ℂ)) (twistedEigen χ t) 0 := by
  have h := R7ModePair.wave χ t _ hf.flip _ _ h₁.flip h₂.flip (-ε) (-τ)
    ((abs_neg ε).trans hε) ((abs_neg τ).trans hτ)
  simpa only [neg_mul,neg_neg,starRingEnd_self_apply] using h

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8Channels

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

namespace R8Spectrum
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.H k₀) := p₀.fH k₀
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) : Fintype p₀.E := p₀.fE
variable {Ω : Type} [MeasurableSpace Ω] {p : R8Spectrum Ω}
  {N : ℕ} [NeZero N] {ε : ℤ} {B B' : Ω → ℕ → ℂ}

variable {r s : ℕ} [NeZero (r*s)]

 
 
def R8Raised (N : ℕ) (u : ℝ) (f : ℍ → ℂ) : Prop :=
  ∃ (q : ℕ) (χ : DirichletCharacter ℂ q) (F : ℍ → ℂ) (w : ℕ → ℂ) (hN : 0 < N),
    q^2 ∣ N ∧ inducedForm χ u F ∧ (∀ d, w d ≠ 0 → d*q^2 ∣ N) ∧ f = raisedFunction hN F w

 
 
def R8Induced (N : ℕ) (u : ℝ) (f : ℍ → ℂ) : Prop :=
  R8Raised N u f ∨ ∃ ell : ℝ, |ell| ≤ 2 ∧ levelEigen N f ell

omit [NeZero N] in
theorem R8Induced.regular {u : ℝ} {f : ℍ → ℂ} (h : R8Induced N u f) :
    Continuous f ∧ atLevel N f := by
  rcases h with ⟨q,χ,G,w,hN,hq,hG,hw,rfl⟩|⟨_,_,he⟩
  · exact ⟨(hG.raised hN hq hw).cont,(hG.raised hN hq hw).level⟩
  · exact ⟨he.cont,he.level⟩

def r8Unbar (A : ℤ → ℂ) (ε : ℤ) (u : ℝ) (n : ℕ) :=
  A (ε*n) / (Real.sqrt (Real.cosh (Real.pi*u)):ℂ)

structure Induction (p : R8Spectrum Ω) (r s : ℕ) (ε : ℤ) (B B' : Ω → ℕ → ℂ)
    (F : Ω → ℍ → ℂ) (A : Ω → ℤ → ℂ) where
  hr : (r:ℤ) ≠ 0
  b : ℤ
  d : ℤ
  hw : (r:ℤ)*1*d - (s:ℤ)*b*1 = 1
  W : Set Ω
  support : ∀ᵐ i ∂p.ν, i ∈ W
  cover : ∀ i : Ω, (∃ k, 2 ≤ k ∧ ∃ j, i = p.hol k j) ∨
    (∃ j, i = p.ord j) ∨ (∃ j, i = p.exc j) ∨ i ∈ W
  ord : ∀ i ∈ W, p.a i = 0
  base : ∀ i ∈ W, R8Induced (r*s) (p.u i) (F i)
  A' : Ω → ℤ → ℂ
  right : ∀ i, rawExpansion (fun z => F i (dyadicAtkinLehnerGL hr hw • z)) (A' i) (p.u i)
  table : ∀ i ∈ W, B i = r8Unbar (A i) 1 (p.u i) ∧ B' i = r8Unbar (A' i) ε (p.u i)

variable {F : Ω → ℍ → ℂ} {A : Ω → ℤ → ℂ}

theorem Induction.modes (w : p.Induction r s ε B B' F A) (he : |ε| = 1)
    (j : p.Joint (r*s) ε B B') (hF : ∀ i, rawExpansion (F i) (A i) (p.u i)) :
    ∃ t : Ω → ℝ, ∀ i, R7ModePair (r*s) (B i) (B' i) (t i) (p.a i) := by
  refine Classical.axiomOfChoice (β:=fun _ : Ω => ℝ)
    (r:=fun i t => R7ModePair (r*s) (B i) (B' i) t (p.a i)) ?_
  intro i
  rcases w.cover i with ⟨k,hk,v,rfl⟩|⟨v,rfl⟩|⟨v,rfl⟩|hi
  · exact j.hol_modes he hk v
  · exact j.ord_modes he v
  · exact j.exc_modes he v
  rcases w.base i hi with hbase | ⟨ell,hl,hL⟩
  case inr =>
    rw [w.ord i hi,(w.table i hi).1,(w.table i hi).2]
    refine ⟨ell,.bounded _ _ ell hl ?_ ?_⟩
    · intro _ n ho j
      unfold r8Unbar
      rw [hL.raw (hF i) (show |(1:ℤ)| = 1 by norm_num) ho,mul_div_assoc]
    · intro hN n ho j
      have hh := hL.atkin (hN.of_dvd_nat (dvd_mul_right r s))
        (hN.of_dvd_nat (dvd_mul_left s r)) rfl w.hw (h₀:=w.hr)
      unfold r8Unbar
      rw [hh.raw (w.right i) he ho,mul_div_assoc]
  obtain ⟨q,χ,G,w₀,hN,hq,hG,hw₀,hg⟩ := hbase
  have hfg : characterBasisMember (r*s) χ (p.u i) (F i) := hg.symm ▸ hG.raised hN hq hw₀
  have hc : exactChart (r*s) (F i) (w.A' i) (p.u i) :=
    ⟨r,s,1,w.b,1,w.d,w.hr,w.hw,rfl,w.right i⟩
  rw [w.ord i hi,(w.table i hi).1,(w.table i hi).2]
  exact ⟨_,R7ModePair.waveRaw hfg (exactChart.infinity _ (hF i)) hc (by norm_num) he⟩

omit [NeZero (r*s)] in
theorem Induction.normL (w : p.Induction r s ε B B' F A) (n : ℕ) :
    (fun i => channelCoeff A 1 p.u i n) =ᵐ[p.ν] fun i => conj (B i n) := by
  filter_upwards [w.support] with i hi
  rw [(w.table i hi).1,r8Unbar,map_div₀,Complex.conj_ofReal]
  rfl

omit [NeZero (r*s)] in
theorem Induction.normR (w : p.Induction r s ε B B' F A) (n : ℕ) :
    (fun i => channelCoeff w.A' ε p.u i n) =ᵐ[p.ν] fun i => conj (B' i n) := by
  filter_upwards [w.support] with i hi
  rw [(w.table i hi).2,r8Unbar,map_div₀,Complex.conj_ofReal]
  rfl

end R8Spectrum

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8Indicators

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open scoped InnerProductSpace ENNReal
open Set

structure R8Cover {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) where
  D : ℕ → Set Ω
  cover : ∀ᵐ i ∂ν, ∃ j, i ∈ D j
  meas : ∀ j, MeasurableSet (D j)
  fin : ∀ j, ν (D j) ≠ ∞

namespace R8Cover
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} (c : R8Cover ν)

structure Slice where
  S : Set Ω
  j : ℕ
  sub : S ⊆ c.D j
  ms : MeasurableSet S

variable {c}
theorem Slice.fin (v : c.Slice) : ν v.S ≠ ∞ :=
  ne_top_of_le_ne_top (c.fin v.j) (measure_mono v.sub)

def Slice.vec (v : c.Slice) : Lp ℂ 2 ν := indicatorConstLp 2 v.ms v.fin (1:ℂ)

theorem Slice.inner (v w : c.Slice) :
    ⟪v.vec,w.vec⟫_ℂ = (ν.real (v.S ∩ w.S) : ℂ) := by
  rw [vec,vec,L2.inner_indicatorConstLp_indicatorConstLp v.ms w.ms v.fin w.fin]
  simp [Complex.real_smul]

theorem separates (U : Lp ℂ 2 ν) (h : ∀ v : c.Slice, ⟪v.vec,U⟫_ℂ = 0) : U = 0 := by
  have hl (j : ℕ) : (U : Ω → ℂ) =ᵐ[ν.restrict (c.D j)] (fun _ => 0) := by
    have hU : Integrable (U : Ω → ℂ) (ν.restrict (c.D j)) :=
      integrableOn_Lp_of_measure_ne_top U (by norm_num) (c.fin j)
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hU (integrable_zero _ _ _)
    intro T hT _
    simp only [Measure.restrict_restrict hT,Pi.zero_apply,integral_zero]
    let v : c.Slice := ⟨T ∩ c.D j,j,inter_subset_right,hT.inter (c.meas j)⟩
    exact (L2.inner_indicatorConstLp_one v.ms v.fin U).symm.trans (h v)
  have hh : ∀ᵐ i ∂ν, ∀ j, i ∈ c.D j → U i = 0 :=
    ae_all_iff.mpr fun j => (ae_restrict_iff' (c.meas j)).mp (hl j)
  apply Lp.ext
  filter_upwards [c.cover,hh,Lp.coeFn_zero ℂ 2 ν] with i hi he h0
  obtain ⟨j,hj⟩ := hi
  exact (he _ hj).trans h0.symm

end R8Cover

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8GramExt

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open scoped InnerProductSpace ENNReal

variable {ι E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ G] [CompleteSpace E] [CompleteSpace G]

omit [CompleteSpace E] [CompleteSpace G] in
theorem r8_gram_norm {x : ι → E} {y : ι → G}
    (hg : ∀ i j, ⟪y i, y j⟫_ℂ = ⟪x i, x j⟫_ℂ) (c : ι →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ y c‖ = ‖Finsupp.linearCombination ℂ x c‖ := by
  have he : ⟪Finsupp.linearCombination ℂ y c,Finsupp.linearCombination ℂ y c⟫_ℂ =
      ⟪Finsupp.linearCombination ℂ x c,Finsupp.linearCombination ℂ x c⟫_ℂ := by
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,
      inner_smul_left,inner_smul_right,hg]
  rw [norm_eq_sqrt_re_inner (𝕜:=ℂ),norm_eq_sqrt_re_inner (𝕜:=ℂ) (Finsupp.linearCombination ℂ x c),he]

theorem r8_gram_extension {x : ι → E} {y : ι → G}
    (hsep : ∀ v : E, (∀ i, ⟪x i,v⟫_ℂ = 0) → v = 0)
    (hg : ∀ i j, ⟪y i, y j⟫_ℂ = ⟪x i, x j⟫_ℂ) :
    ∃ J : E →ₗᵢ[ℂ] G, ∀ i, J (x i) = y i := by
  let e := Finsupp.linearCombination ℂ x
  let g := Finsupp.linearCombination ℂ y
  let P : Submodule ℂ E := (LinearMap.range e).topologicalClosure
  have : CompleteSpace P := (LinearMap.range e).isClosed_topologicalClosure.completeSpace_coe
  have ht : P = ⊤ := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    apply eq_bot_iff.mpr
    intro v hv
    change v = 0
    apply hsep v
    intro i
    apply (Submodule.mem_orthogonal P v).mp hv
    apply (LinearMap.range e).le_topologicalClosure
    exact ⟨Finsupp.single i 1,by simp [e]⟩
  have hd : DenseRange e := by
    intro v
    change v ∈ P
    rw [ht]
    trivial
  refine ⟨g.extendOfIsometry hd (r8_gram_norm hg),?_⟩
  intro i
  simpa only [e,g,Finsupp.linearCombination_single,one_smul] using
    g.extendOfIsometry_eq hd (r8_gram_norm hg) (Finsupp.single i 1)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8PacketGram

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open scoped InnerProductSpace ENNReal
namespace R8Cover
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N : ℕ}
  {c : R8Cover ν} {F : Ω → ℍ → ℂ}

def Slice.wave (F : Ω → ℍ → ℂ) (v : c.Slice) (z : ℍ) :=
  ∫ i in v.S, F i z ∂ν

def Gram (c : R8Cover ν) (N : ℕ) (F : Ω → ℍ → ℂ) : Prop :=
  ∀ v w : c.Slice, (∫ z, w.wave F z * conj (v.wave F z) ∂levelMeasure N) =
    (ν.real (v.S ∩ w.S) : ℂ)

theorem Slice.measurable (h : Measurable (Function.uncurry F)) (v : c.Slice) :
    Measurable (v.wave F) := by
  let _ : IsFiniteMeasure (ν.restrict v.S) := ⟨by simp [v.fin.lt_top]⟩
  exact (h.stronglyMeasurable.integral_prod_left' (μ:=ν.restrict v.S)).measurable

theorem Gram.memLp (hg : c.Gram N F) (h : Measurable (Function.uncurry F)) (v : c.Slice) :
    MemLp (v.wave F) 2 (levelMeasure N) := by
  by_cases hz : ν v.S = 0
  · have he : v.wave F = 0 := by
      funext z
      simp [Slice.wave,Measure.restrict_eq_zero.mpr hz]
    rw [he]
    exact MemLp.zero
  have hi : Integrable (fun z => v.wave F z * conj (v.wave F z)) (levelMeasure N) := by
    by_contra hn
    have hh := hg v v
    rw [integral_undef hn,Set.inter_self] at hh
    exact (Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos hz v.fin).ne') hh.symm
  apply (memLp_two_iff_integrable_sq_norm (v.measurable h).aestronglyMeasurable).mpr
  simpa only [norm_mul,Complex.norm_conj,← pow_two] using hi.norm

theorem Gram.isometry (hg : c.Gram N F) (h : Measurable (Function.uncurry F)) :
    ∃ J : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 (levelMeasure N), ∀ v : c.Slice,
      (J v.vec : ℍ → ℂ) =ᵐ[levelMeasure N] v.wave F := by
  let Y : c.Slice → Lp ℂ 2 (levelMeasure N) := fun v => (hg.memLp h v).toLp _
  have hy (v : c.Slice) : (Y v : ℍ → ℂ) =ᵐ[levelMeasure N] v.wave F :=
    (hg.memLp h v).coeFn_toLp
  have hG (v w : c.Slice) : ⟪Y v,Y w⟫_ℂ = ⟪v.vec,w.vec⟫_ℂ := by
    rw [L2.inner_def,v.inner,← hg v w]
    apply integral_congr_ae
    filter_upwards [hy v,hy w] with z h₁ h₂
    rw [RCLike.inner_apply,h₁,h₂]
  obtain ⟨J,hJ⟩ := r8_gram_extension (separates (c:=c)) hG
  exact ⟨J,fun v => by rw [hJ v]; exact hy v⟩

end R8Cover

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8Incoming

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

namespace R8Spectrum
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.H k₀) := p₀.fH k₀
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) : Fintype p₀.E := p₀.fE
variable {Ω : Type} [MeasurableSpace Ω] {p : R8Spectrum Ω}
  {N : ℕ} [NeZero N] {ε : ℤ} {B B' : Ω → ℕ → ℂ}

variable {r s : ℕ} [NeZero (r*s)]

structure Incoming (p : R8Spectrum Ω) (r s : ℕ) (ε : ℤ) (B B' : Ω → ℕ → ℂ) where
  F : Ω → ℍ → ℂ
  A : Ω → ℤ → ℂ
  joint : Measurable (Function.uncurry F)
  cont : ∀ i, Continuous (F i)
  inv : ∀ i, atLevel (r*s) (F i)
  modes : ∀ i, rawExpansion (F i) (A i) (p.u i)
  c : R8Cover p.ν
  bounded : ∀ j, ∀ K : Set ℍ, IsCompact K → ∃ C : ℝ, ∀ i ∈ c.D j, ∀ z ∈ K, ‖F i z‖ ≤ C
  channels : p.Induction r s ε B B' F A

theorem Incoming.sample (a : p.Incoming r s ε B B') (h : a.c.Gram (r*s) a.F) :
    ∃ P : R8Sampling (r*s) 1 p.ν p.u (fun i n => conj (B i n)), P.F = a.F := by
  obtain ⟨J,hJ⟩ := h.isometry a.joint
  have he : |(1:ℤ)| = 1 := by norm_num
  refine ⟨⟨J,a.A,he,fun n hn => (R8Sampling.measurable_coeff he p.mu a.joint a.modes n hn
    ).aestronglyMeasurable,fun n _ => a.channels.normL n,a.F,a.joint,a.cont,a.inv,a.modes,
    a.c.D,a.c.cover,a.c.meas,a.c.fin,a.bounded,?_⟩,rfl⟩
  intro j S hs hm hν
  exact hJ ⟨S,j,hs,hm⟩

theorem Incoming.synthesis (a : p.Incoming r s ε B B') (he : |ε| = 1)
    (h : a.c.Gram (r*s) a.F) :
    Nonempty (R7Synthesis (r*s) (-1) p.ν p.u B) ∧
    Nonempty (R7Synthesis (r*s) (-ε) p.ν p.u B') := by
  obtain ⟨P,hP⟩ := a.sample h
  let w := a.channels
  have hm : ∀ i, rawExpansion (fun z => P.F i (dyadicAtkinLehnerGL w.hr w.hw • z))
      (w.A' i) (p.u i) := by rw [hP]; exact w.right
  let Q : R8Sampling (r*s) ε p.ν p.u (fun i n => conj (B' i n)) :=
    P.atkin w.hr w.hw he p.mu hm (fun n _ => w.normR n)
  have h₁ : (fun i n => conj (conj (B i n))) = B := by simp
  have h₂ : (fun i n => conj (conj (B' i n))) = B' := by simp
  have l := P.flip.synthesis
  have l' := Q.flip.synthesis
  rw [h₁] at l
  rw [h₂] at l'
  exact ⟨⟨l⟩,⟨l'⟩⟩

end R8Spectrum

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R7KernelApply

-/
section
open Complex
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r7_kernel_exceptional {K : ℝ → ℂ} {X B : ℝ} (hx : 0 < X) (hb : 0 ≤ B)
    (h : ∀ u ∈ Set.Icc (-8:ℝ) 8, ‖K (X*Real.exp u)‖ ≤ B) :
    R7LogKernel 0 X B (fun u => K (X*Real.exp u)) :=
  .inl ⟨by decide, fun u hu => (h u hu).trans
    (le_mul_of_one_le_right hb (one_le_pow₀ (by linarith)))⟩

theorem r7_kernel_apply {C : ℝ} (hC : 1 ≤ C)
    (hb : ∀ X : ℝ, 0 < X → ∀ u ∈ Set.Icc (-8:ℝ) 8,
      (∀ (j : ℕ) (t : ℝ), |t| ≤ 4*(2:ℝ)^(2*j) →
        ‖r7BesselJ (t:ℂ) (X*Real.exp u)‖ ≤ C*(1+|Real.log X|)^1*((j:ℝ)+1) ∧
        ‖r7BesselK (t:ℂ) (X*Real.exp u)‖ ≤ C*(1+|Real.log X|)^1*((j:ℝ)+1)) ∧
      (∀ σ : ℝ, 0 ≤ σ → σ ≤ 1/4 →
        ‖r7BesselJ ((σ:ℂ)*I) (X*Real.exp u)‖ ≤ C*(1+|Real.log X|)^1 *
          (max 1 ((4*Real.pi/X)^2))^σ ∧
        ‖r7BesselK ((σ:ℂ)*I) (X*Real.exp u)‖ ≤ C*(1+|Real.log X|)^1 *
          (max 1 ((4*Real.pi/X)^2))^σ)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (j : ℕ) (a : ℝ) (K : ℝ → ℂ), R7BesselBand j a K →
      ∀ X : ℝ, 0 < X →
        R7LogKernel j X (A*(1+|Real.log X|)^1 * (max 1 ((4*Real.pi/X)^2))^a)
          (fun u => K (X*Real.exp u)) := by
  let A := max C (4*Real.pi)
  have hc : C ≤ A := le_max_left _ _
  have hp : 4*Real.pi ≤ A := le_max_right _ _
  have ha := hC.trans hc
  refine ⟨A,ha,?_⟩
  intro j a K h X hx
  have ha' : C*(1+|Real.log X|)^1 ≤ A*(1+|Real.log X|)^1 := by gcongr
  induction h with
  | hol k hk =>
    rw [Real.rpow_zero,mul_one]
    exact r7_kernel_hol hk (hp.trans
      (le_mul_of_one_le_right (by positivity) (by simp))) hx
  | ordinaryJ t hl hu =>
    rw [Real.rpow_zero,mul_one]
    refine r7_kernel_ordinary (ε := 1) (by simp) hl hx (by positivity)
      (fun ht => r7_radial_positive (Complex.ofReal_ne_zero.mpr ht)) ?_
    exact fun u hv => ((hb X hx u hv).1 _ _ hu).1.trans
      (mul_le_mul_of_nonneg_right ha' (by positivity))
  | ordinaryK t hl hu =>
    rw [Real.rpow_zero,mul_one]
    refine r7_kernel_ordinary (ε := -1) (by simp) hl hx (by positivity)
      (fun _ => (r7_radial_K_twice t).const_mul _) ?_
    exact fun u hv => ((hb X hx u hv).1 _ _ hu).2.trans
      (mul_le_mul_of_nonneg_right ha' (by positivity))
  | exceptionalJ σ hl hu hj =>
    subst j
    refine r7_kernel_exceptional hx (by positivity) ?_
    exact fun u hv => ((hb X hx u hv).2 _ hl hu).1.trans
      (mul_le_mul_of_nonneg_right ha' (by positivity))
  | exceptionalK σ hl hu hj =>
    subst j
    refine r7_kernel_exceptional hx (by positivity) ?_
    exact fun u hv => ((hb X hx u hv).2 _ hl hu).2.trans
      (mul_le_mul_of_nonneg_right ha' (by positivity))
  | zero a => exact r7_kernel_zero j X (by positivity)
  | scale h c hc ih => exact ih.scale c hc
  | conj h ih => exact ih.conj

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R7KernelEnd

-/
section
open MeasureTheory
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r7_kernel_envelope
    (L : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ A' : ℝ, 0 ≤ A' ∧ ∀ X Y : ℝ, 0 < X → ∃ W : ℂ → ℝ,
    (∀ ξ,0 ≤ W ξ) ∧ Integrable W volume ∧ (∫ ξ,W ξ) ≤ r6BoxEnvelope A' L X Y ∧
    ∀ (j : ℕ) (s : ℝ) (kernel : ℝ → ℂ),
    R7LogKernel j X (A*(1+|Real.log X|)^L * (max 1 ((4*Real.pi/X)^2))^s)
      (fun u => kernel (X*Real.exp u)) →
    ∀ ξ, ‖r7Transform X Y kernel ξ‖ ≤ W ξ / ((2:ℝ)^j)^6 * (max 1 ((4*Real.pi/X)^2))^s := by
  obtain ⟨C,hC,hb⟩ := r6_box_profile_uniform 4 4
  exact r7_kernel_envelope_of_profile hC hb L hA

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R7BesselLog

-/
section
open Complex Filter MeasureTheory Set
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson.Window
noncomputable section

variable {X u t σ : ℝ} {j : ℕ}

theorem r7_bessel_log_half (hx : 0 < X) (hu : u ∈ Icc (-8:ℝ) 8) :
    |Real.log (X*Real.exp u/2)| ≤ |Real.log X|+9 := by
  rw [Real.log_div (by positivity) (by norm_num),Real.log_mul hx.ne' (by positivity),Real.log_exp]
  have h₁ := abs_le.mp (le_rfl : |Real.log X| ≤ |Real.log X|)
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have h₃ := Real.log_nonneg (by norm_num : (1:ℝ)≤2)
  exact abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩

theorem r7_bessel_log_extra (ht : |t| ≤ 4*(2:ℝ)^(2*j)) :
    Real.log (2*(1+|t|)) ≤ 9+2*j := by
  have hpow : 1 ≤ (2:ℝ)^(2*j) := one_le_pow₀ (by norm_num)
  calc
    _ ≤ Real.log (10*(2:ℝ)^(2*j)) := Real.log_le_log (by positivity) (by linarith)
    _ = Real.log 10 + 2*j*Real.log 2 := by
      rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
      push_cast
      rfl
    _ ≤ _ := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)
      nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),Nat.cast_nonneg (α := ℝ) j]

theorem r7_bessel_log_ordinary (hx : 0 < X) (hu : u ∈ Icc (-8:ℝ) 8)
    (ht : |t| ≤ 4*(2:ℝ)^(2*j)) :
    1+kuznetsovKLogHeight (X*Real.exp u/(2*(1+|t|))) ≤
      20 * (1+|Real.log X|) * ((j:ℝ)+1) := by
  have h₁ := (abs_le.mp (r7_bessel_log_half hx hu)).1
  have h₂ := r7_bessel_log_extra ht
  have h₃ : Real.log (2/(X*Real.exp u/(2*(1+|t|)))) =
      -Real.log (X*Real.exp u/2) + Real.log (2*(1+|t|)) := by
    rw [Real.log_div (by norm_num) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by norm_num)]
    ring
  unfold kuznetsovKLogHeight
  rw [h₃]
  have hh : 0 ≤ |Real.log X| * (j:ℝ) := by positivity
  have hn := Nat.cast_nonneg (α := ℝ) j
  rcases max_choice 0 (-Real.log (X*Real.exp u/2)+Real.log (2*(1+|t|))) with h|h <;>
    rw [h] <;> nlinarith [abs_nonneg (Real.log X)]

theorem r7_bessel_log_exc (hx : 0 < X) (hu : u ∈ Icc (-8:ℝ) 8) :
    1+kuznetsovKLogHeight (X*Real.exp u) ≤ 10*(1+|Real.log X|) := by
  have h₁ := (abs_le.mp (r7_bessel_log_half hx hu)).1
  unfold kuznetsovKLogHeight
  rw [show 2/(X*Real.exp u) = (X*Real.exp u/2)⁻¹ by ring,Real.log_inv]
  rcases max_choice 0 (-Real.log (X*Real.exp u/2)) with h|h <;>
    rw [h] <;> linarith [abs_nonneg (Real.log X)]

theorem r7_bessel_exp_exc (hx : 0 < X) (hu : u ∈ Icc (-8:ℝ) 8)
    (hs : 0 ≤ σ) (hs' : σ ≤ 1/4) :
    Real.exp (2*σ*kuznetsovKLogHeight (X*Real.exp u)+1/2) ≤
      Real.exp 5 * (max 1 ((4*Real.pi/X)^2))^σ := by
  let W := max 1 ((4*Real.pi/X)^2)
  have h₁ : 1 ≤ W := le_max_left _ _
  have h₂ : (4*Real.pi/X)^2 ≤ W := le_max_right _ _
  have hw := zero_lt_one.trans_le h₁
  have hl := Real.log_nonneg h₁
  have hlog : 2*Real.log (2/X) ≤ Real.log W := calc
    _ ≤ 2*Real.log (4*Real.pi/X) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) hx.le)
    _ = Real.log ((4*Real.pi/X)^2) := by rw [Real.log_pow]; norm_num
    _ ≤ _ := Real.log_le_log (by positivity) h₂
  have hbase : 2*kuznetsovKLogHeight (X*Real.exp u) ≤ 16 + Real.log W := by
    unfold kuznetsovKLogHeight
    rw [show 2/(X*Real.exp u) = (2/X)/Real.exp u by ring,Real.log_div (by positivity) (by positivity),Real.log_exp]
    rcases max_choice 0 (Real.log (2/X)-u) with h|h <;> rw [h] <;> linarith [hu.1]
  rw [Real.rpow_def_of_pos hw,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hbase hs])

theorem r7_bessel_pow_exc (hx : 0 < X) (hu : u ∈ Icc (-8:ℝ) 8)
    (hs : 0 ≤ σ) (hs' : σ ≤ 1/4) :
    (X*Real.exp u/2)^(-(2*σ)) ≤ Real.exp 5 * (max 1 ((4*Real.pi/X)^2))^σ := by
  refine le_trans ?_ (r7_bessel_exp_exc hx hu hs hs')
  rw [Real.rpow_def_of_pos (by positivity)]
  apply Real.exp_le_exp.mpr
  have h : -Real.log (X*Real.exp u/2) ≤ kuznetsovKLogHeight (X*Real.exp u) := by
    rw [← Real.log_inv,inv_div]
    exact le_max_right _ _
  nlinarith [mul_le_mul_of_nonneg_left h hs]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R7BesselJLarge

-/
section
open Complex Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def radialOscillatoryEnergy (a : ℝ) (y : ℝ → ℂ) (x : ℝ) : ℝ :=
  ‖y x‖ ^ 2 + x ^ 2 * ‖deriv y x‖ ^ 2 / (x ^ 2 + a)

private theorem hasDerivAt_sq_norm_complex {y : ℝ → ℂ} {x : ℝ} {y' : ℂ}
    (h : HasDerivAt y y' x) :
    HasDerivAt (fun z => ‖y z‖ ^ 2)
      (2 * ((y x).re * y'.re + (y x).im * y'.im)) x := by
  have hr : HasDerivAt (fun z => (y z).re) y'.re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
  have hi : HasDerivAt (fun z => (y z).im) y'.im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h
  convert (hr.mul hr).add (hi.mul hi) using 1
  · funext z
    simp only [Complex.sq_norm, Complex.normSq_apply, Pi.add_apply, Pi.mul_apply]
  · ring

theorem hasDerivAt_radialOscillatoryEnergy {a x : ℝ} {y : ℝ → ℂ}
    (_hx : 0 < x) (ha : 0 < x^2+a) (h₁ : DifferentiableAt ℝ y x)
    (h₂ : DifferentiableAt ℝ (deriv y) x)
    (hODE : (x : ℂ) ^ 2 * deriv (deriv y) x + (x : ℂ) * deriv y x +
      ((x : ℂ) ^ 2 + (a : ℂ)) * y x = 0) :
    HasDerivAt (radialOscillatoryEnergy a y)
      (-(2 * x ^ 3 * ‖deriv y x‖ ^ 2) / (x ^ 2 + a) ^ 2) x := by
  let u := y x
  let v := deriv y x
  let w := deriv (deriv y) x
  let d := x ^ 2 + a
  have hd : 0 < d := ha
  have hODE' : (x : ℂ) ^ 2 * w + (x : ℂ) * v + (d : ℂ) * u = 0 := by
    simpa only [d, Complex.ofReal_add, Complex.ofReal_pow] using hODE
  have hr : x ^ 2 * w.re + x * v.re + d * u.re = 0 := by
    simpa [← Complex.ofReal_pow, Complex.mul_re] using congrArg Complex.re hODE'
  have hi : x ^ 2 * w.im + x * v.im + d * u.im = 0 := by
    simpa [← Complex.ofReal_pow, Complex.mul_im] using congrArg Complex.im hODE'
  have h₀ := hasDerivAt_sq_norm_complex h₁.hasDerivAt
  have h₁' := hasDerivAt_sq_norm_complex h₂.hasDerivAt
  have hSq : HasDerivAt (fun z : ℝ => z ^ 2) (2 * x) x := by
    convert (hasDerivAt_id x).pow 2 using 1
    · rfl
    · simp
  have hD := (hSq.mul h₁').div (hSq.add_const a) hd.ne'
  convert h₀.add hD using 1
  · funext z
    rfl
  · change -(2 * x ^ 3 * ‖v‖ ^ 2) / d ^ 2 =
      2 * (u.re * v.re + u.im * v.im) +
        ((2 * x * ‖v‖ ^ 2 + x ^ 2 * (2 * (v.re * w.re + v.im * w.im))) * d -
          x ^ 2 * ‖v‖ ^ 2 * (2 * x)) / d ^ 2
    rw [Complex.sq_norm, Complex.normSq_apply]
    field_simp [hd.ne']
    linear_combination -(d * v.re) * hr - (d * v.im) * hi

private theorem radialOscillatoryEnergy_antitone {a : ℝ} {y : ℝ → ℂ} (ha : 0 ≤ a)
    (h₁ : ∀ x > 0, DifferentiableAt ℝ y x)
    (h₂ : ∀ x > 0, DifferentiableAt ℝ (deriv y) x)
    (hODE : ∀ (x : ℝ), 0 < x → (x : ℂ) ^ 2 * deriv (deriv y) x + (x : ℂ) * deriv y x +
      ((x : ℂ) ^ 2 + (a : ℂ)) * y x = 0) :
    AntitoneOn (radialOscillatoryEnergy a y) (Ioi (0 : ℝ)) := by
  have hDer (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) := hasDerivAt_radialOscillatoryEnergy hx (add_pos_of_pos_of_nonneg (sq_pos_of_pos hx) ha)
    (h₁ x hx) (h₂ x hx) (hODE x hx)
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · exact fun x hx => (hDer x hx).continuousAt.continuousWithinAt
  · rw [isOpen_Ioi.interior_eq]
    exact fun x hx => (hDer x hx).differentiableAt.differentiableWithinAt
  · rw [isOpen_Ioi.interior_eq]
    intro x hx
    rw [(hDer x hx).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by have : 0 < x := hx; positivity)) (sq_nonneg _)

private def positiveJRegularOrder (t : ℝ) : ℂ := 2 * I * (t : ℂ)

private def positiveJRegularFactor (t : ℝ) : ℂ :=
  2 * (Real.pi : ℂ) * I / Complex.sinh ((Real.pi : ℂ) * (t : ℂ))

private theorem positiveJRegularKernel_eq {t : ℝ} (ht : t ≠ 0) :
    kuznetsovPositiveJKernel (t : ℂ) = fun x : ℝ =>
      positiveJRegularFactor t *
        (besselJ (positiveJRegularOrder t) x - besselJ (-positiveJRegularOrder t) x) := by
  funext x
  simp only [kuznetsovPositiveJKernel, ite_eq_right (Complex.ofReal_ne_zero.mpr ht),
    positiveJRegularFactor, positiveJRegularOrder]

private theorem analyticAt_J_real_argument (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    AnalyticAt ℝ (fun z : ℝ => besselJ ν (z : ℂ)) x :=
  ((Complex.analyticAt_besselJ ν (Complex.mem_slitPlane_iff.mpr (Or.inl hx))).restrictScalars).comp
    (Complex.ofRealCLM.analyticAt x)

private theorem analyticAt_positiveJRegularKernel {t x : ℝ} (ht : t ≠ 0) (hx : 0 < x) :
    AnalyticAt ℝ (kuznetsovPositiveJKernel (t : ℂ)) x := by
  rw [positiveJRegularKernel_eq ht]
  exact analyticAt_const.mul ((analyticAt_J_real_argument _ hx).sub (analyticAt_J_real_argument _ hx))

private theorem positiveJRegularKernel_ode {t x : ℝ} (ht : t ≠ 0) (hx : 0 < x) :
    let y := kuznetsovPositiveJKernel (t : ℂ)
    (x : ℂ) ^ 2 * deriv (deriv y) x + (x : ℂ) * deriv y x +
      ((x : ℂ) ^ 2 + ((4 * t ^ 2 : ℝ) : ℂ)) * y x = 0 := by
  dsimp only
  let ν := positiveJRegularOrder t
  let P := positiveJRegularFactor t
  let J (w : ℂ) (z : ℝ) := besselJ w (z : ℂ)
  let F (z : ℝ) := P * (J ν z - J (-ν) z)
  have hF : kuznetsovPositiveJKernel (t : ℂ) = F := positiveJRegularKernel_eq ht
  have hd (z : ℝ) (hz : 0 < z) : deriv F z = P * (deriv (J ν) z - deriv (J (-ν)) z) :=
    ((((analyticAt_J_real_argument ν hz).differentiableAt.hasDerivAt).sub
      (analyticAt_J_real_argument (-ν) hz).differentiableAt.hasDerivAt).const_mul P).deriv
  have he : deriv F =ᶠ[𝓝 x] fun z => P * (deriv (J ν) z - deriv (J (-ν)) z) := by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    exact hd z hz
  have hdd : deriv (deriv F) x = P * (deriv (deriv (J ν)) x - deriv (deriv (J (-ν))) x) :=
    (((((analyticAt_J_real_argument ν hx).deriv.differentiableAt.hasDerivAt).sub
      (analyticAt_J_real_argument (-ν) hx).deriv.differentiableAt.hasDerivAt).const_mul P).congr_of_eventuallyEq he).deriv
  have hν : -(ν ^ 2) = ((4 * t ^ 2 : ℝ) : ℂ) := by
    calc
      _ = -(I ^ 2 * (4 * (t : ℂ) ^ 2)) := by dsimp only [ν, positiveJRegularOrder]; ring
      _ = _ := by rw [Complex.I_sq, neg_one_mul, neg_neg]; push_cast; ring
  have hJ (w : ℂ) : (x : ℂ) ^ 2 * deriv (deriv (J w)) x + (x : ℂ) * deriv (J w) x +
        ((x : ℂ) ^ 2 - w ^ 2) * J w x = 0 := besselJ_positive_argument_equation w hx
  have hJPos := hJ ν
  have hJNeg := hJ (-ν)
  rw [neg_sq] at hJNeg
  rw [hF, hd x hx, hdd, ← hν]
  change _ + ((x : ℂ) ^ 2 + -(ν ^ 2)) * (P * (J ν x - J (-ν) x)) = 0
  linear_combination P * hJPos - P * hJNeg

private def positiveJDerivativeNumeratorAtOne (t : ℝ) : ℂ :=
  let ν := positiveJRegularOrder t
  ν * besselJ ν 1 - besselJ (ν + 1) 1 - ((-ν) * besselJ (-ν) 1 - besselJ (-ν + 1) 1)

private theorem analyticAt_positiveJDerivativeNumeratorAtOne (t : ℝ) :
    AnalyticAt ℝ positiveJDerivativeNumeratorAtOne t := by
  have hν : AnalyticAt ℝ positiveJRegularOrder t :=
    analyticAt_const.mul (Complex.ofRealCLM.analyticAt t)
  have hJ (f : ℝ → ℂ) (hf : AnalyticAt ℝ f t) (hre : -1 < (f t).re) :
      AnalyticAt ℝ (fun u => besselJ (f u) 1) t := by
    have hj : AnalyticAt ℝ (fun w : ℂ => besselJ w 1) (f t) :=
      (analyticAt_besselJ_order (x := 1) (by norm_num) hre).restrictScalars
    exact hj.comp hf
  have h₁ : (positiveJRegularOrder t).re = 0 := by
    simp [positiveJRegularOrder, Complex.mul_re, Complex.mul_im]
  have hJ₁ := hJ positiveJRegularOrder hν (by rw [h₁]; norm_num)
  have hJ₂ := hJ (fun u => positiveJRegularOrder u + 1) (hν.add analyticAt_const)
    (by simp [h₁])
  have hJ₃ := hJ (fun u => -positiveJRegularOrder u) hν.neg (by simp [h₁])
  have hJ₄ := hJ (fun u => -positiveJRegularOrder u + 1) (hν.neg.add analyticAt_const)
    (by simp [h₁])
  exact ((hν.mul hJ₁).sub hJ₂).sub ((hν.neg.mul hJ₃).sub hJ₄)

private theorem deriv_positiveJRegularKernel_at_one {t : ℝ} (ht : t ≠ 0) :
    deriv (kuznetsovPositiveJKernel (t : ℂ)) 1 =
      positiveJRegularFactor t * positiveJDerivativeNumeratorAtOne t := by
  rw [positiveJRegularKernel_eq ht]
  have h (ν : ℂ) : HasDerivAt (fun x : ℝ => besselJ ν (x : ℂ))
      (ν * besselJ ν 1 - besselJ (ν + 1) 1) 1 := by
    simpa only [Complex.ofReal_one, div_one] using
      (hasDerivAt_besselJ_positive_argument ν (x := 1) zero_lt_one)
  exact (((h (positiveJRegularOrder t)).sub (h (-positiveJRegularOrder t))).const_mul
    (positiveJRegularFactor t)).deriv

private theorem norm_positiveJRegularFactor (t : ℝ) :
    ‖positiveJRegularFactor t‖ = 2 * Real.pi / Real.sinh (Real.pi * |t|) := by
  have h : ‖Complex.sinh ((Real.pi : ℂ) * (t : ℂ))‖ = Real.sinh (Real.pi * |t|) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sinh, Complex.norm_real, Real.norm_eq_abs,
      Real.abs_sinh, abs_mul, abs_of_nonneg Real.pi_pos.le]
  rw [positiveJRegularFactor, norm_div, h]
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg Real.pi_pos.le, norm_I, mul_one]

private theorem exists_positiveJDerivativeNumeratorAtOne_small_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ, |t| ≤ 1 → ‖positiveJDerivativeNumeratorAtOne t‖ ≤ A * |t| := by
  let G := positiveJDerivativeNumeratorAtOne
  have hg : ∀ t, AnalyticAt ℝ G t := analyticAt_positiveJDerivativeNumeratorAtOne
  have hc : Continuous (fun t => ‖deriv G t‖) :=
    (continuous_iff_continuousAt.mpr (fun t => (hg t).deriv.continuousAt)).norm
  obtain ⟨A₀, hA₀⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image hc).bddAbove
  let A := max 1 A₀
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have hB (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) : ‖deriv G u‖ ≤ A :=
    (hA₀ (mem_image_of_mem _ (Ico_subset_Icc_self hu))).trans (le_max_right _ _)
  have hG₀ : G 0 = 0 := by simp [G, positiveJDerivativeNumeratorAtOne, positiveJRegularOrder]
  have hGNeg (t : ℝ) : G (-t) = -(G t) := by
    have ht : positiveJRegularOrder (-t) = -positiveJRegularOrder t := by
      simp [positiveJRegularOrder]
    dsimp only [G, positiveJDerivativeNumeratorAtOne]
    rw [ht, neg_neg]
    ring
  have hPos (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : ‖G u‖ ≤ A * u := by
    have hD (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt G (deriv G v) (Icc 0 1) v :=
      (hg v).differentiableAt.hasDerivAt.hasDerivWithinAt
    simpa only [hG₀, sub_zero] using norm_image_sub_le_of_norm_deriv_le_segment' hD hB u hu
  refine ⟨A, hA, fun t ht => ?_⟩
  have h := hPos |t| ⟨abs_nonneg t, ht⟩
  change ‖G t‖ ≤ A * |t|
  rcases le_or_gt 0 t with h₀ | h₀
  · simpa only [abs_of_nonneg h₀] using h
  · rwa [abs_of_neg h₀, hGNeg, norm_neg, ← abs_of_neg h₀] at h

private theorem norm_positiveJDerivativeNumeratorAtOne_bound (t : ℝ) :
    ‖positiveJDerivativeNumeratorAtOne t‖ ≤
      2 * (2 * |t| + 1) * Real.exp (Real.pi * |t| + 1 / 4) := by
  let ν := positiveJRegularOrder t
  let A := Real.exp (Real.pi * |t| + 1 / 4)
  have hν (sgn : ℝ) (hs : |sgn| = 1) :
      ‖besselJ (positiveJRegularOrder (sgn * t)) 1‖ ≤ A ∧
        ‖besselJ (positiveJRegularOrder (sgn * t) + 1) 1‖ ≤ A := by
    let u : ℝ := 2 * (sgn * t)
    have hEq : positiveJRegularOrder (sgn * t) = (u : ℂ) * I := by
      dsimp only [positiveJRegularOrder, u]
      push_cast
      ring
    have hExp : Real.pi * |u| / 2 + (1 / 2 : ℝ) ^ 2 = Real.pi * |t| + 1 / 4 := by
      dsimp only [u]
      rw [abs_mul, abs_mul, hs, one_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    have h₀ := norm_besselJ_nat_add_im_le 0 u (x := 1) zero_lt_one
    have h₁ := norm_besselJ_nat_add_im_le 1 u (x := 1) zero_lt_one
    rw [hExp] at h₀ h₁
    rw [hEq, add_comm ((u : ℂ) * I)]
    refine ⟨by simpa only [Nat.cast_zero, zero_add, pow_zero, one_mul, Complex.ofReal_one, A] using h₀, ?_⟩
    exact (by simpa only [Nat.cast_one, pow_one, Complex.ofReal_one, A] using h₁ :
      ‖besselJ (1 + (u : ℂ) * I) 1‖ ≤ (1 / 2) * A).trans
      (mul_le_of_le_one_left (Real.exp_nonneg _) (by norm_num))
  have hνNeg : positiveJRegularOrder (-1 * t) = -ν := by
    dsimp only [ν, positiveJRegularOrder]
    push_cast
    ring
  have hPos := hν 1 (by norm_num)
  have hNeg := hν (-1) (by norm_num)
  rw [one_mul] at hPos
  rw [hνNeg] at hNeg
  have hn : ‖ν‖ = 2 * |t| := by
    simp [ν, positiveJRegularOrder, Complex.norm_real, Real.norm_eq_abs]
  have hMain (w : ℂ) (hw : ‖w‖ = 2 * |t|) (h₀ : ‖besselJ w 1‖ ≤ A)
      (h₁ : ‖besselJ (w + 1) 1‖ ≤ A) :
      ‖w * besselJ w 1 - besselJ (w + 1) 1‖ ≤ (2 * |t| + 1) * A := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, hw, add_mul, one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h₀ (by positivity)) h₁
  exact (norm_sub_le _ _).trans ((add_le_add (hMain ν hn hPos.1 hPos.2)
    (hMain (-ν) (by rwa [norm_neg]) hNeg.1 hNeg.2)).trans_eq (by dsimp only [A]; ring))

private theorem exists_positiveJRegularKernel_initial_derivative_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, t ≠ 0 →
      ‖deriv (kuznetsovPositiveJKernel (t : ℂ)) 1‖ ≤ C * (2 * |t| + 1) := by
  obtain ⟨A, hA, hSmall⟩ := exists_positiveJDerivativeNumeratorAtOne_small_bound
  let C := 2 * A + 16 * Real.pi * Real.exp (1 / 4)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, fun t ht => ?_⟩
  let p := Real.pi * |t|
  have hp : 0 < p := mul_pos Real.pi_pos (abs_pos.mpr ht)
  rw [deriv_positiveJRegularKernel_at_one ht, norm_mul, norm_positiveJRegularFactor]
  change (2 * Real.pi / Real.sinh p) * ‖positiveJDerivativeNumeratorAtOne t‖ ≤ _
  by_cases h : |t| ≤ 1
  · have hS : p ≤ Real.sinh p := Real.self_le_sinh_iff.mpr hp.le
    calc
      _ ≤ (2 * Real.pi / p) * (A * |t|) := mul_le_mul
        (div_le_div_of_nonneg_left (by positivity) hp hS) (hSmall t h) (norm_nonneg _) (by positivity)
      _ = 2 * A := by dsimp only [p]; field_simp [Real.pi_ne_zero, (abs_pos.mpr ht).ne']
      _ ≤ C := le_add_of_nonneg_right (by positivity)
      _ ≤ _ := le_mul_of_one_le_right hC.le (by linarith [abs_nonneg t])
  · have hp₁ : 1 ≤ p := by
      have hPi := mul_le_mul_of_nonneg_left (show 1 ≤ |t| by linarith [lt_of_not_ge h]) Real.pi_pos.le
      dsimp only [p]
      linarith [Real.pi_gt_three]
    have hS : Real.exp p / 4 ≤ Real.sinh p := by
      have he : 2 ≤ Real.exp p := (show 2 ≤ p + 1 by linarith).trans (Real.add_one_le_exp p)
      have h₀ : Real.exp (-p) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [Real.sinh_eq]
      linarith
    calc
      _ ≤ (2 * Real.pi / (Real.exp p / 4)) * (2 * (2 * |t| + 1) * Real.exp (p + 1 / 4)) :=
        mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) hS)
          (norm_positiveJDerivativeNumeratorAtOne_bound t) (norm_nonneg _) (by positivity)
      _ = (16 * Real.pi * Real.exp (1 / 4)) * (2 * |t| + 1) := by
        rw [Real.exp_add]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

 
 
theorem exists_kuznetsovPositiveJKernel_regular_large_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ t x : ℝ, 1 / 2 ≤ x →
      ‖kuznetsovPositiveJKernel (t : ℂ) x‖ ≤ C := by
  obtain ⟨A, hA, hSmall⟩ := exists_kuznetsovPositiveJKernel_regular_small_bound
  obtain ⟨B, hB, hDer⟩ := exists_positiveJRegularKernel_initial_derivative_bound
  let A₀ := A * (4 + |Real.log (1 / 4)|)
  let C := A₀ + 2 * B
  have hA₀ : 0 < A₀ := by dsimp only [A₀]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hBdd (t x : ℝ) (hx : 1 / 2 ≤ x) (hx' : x ≤ 1) :
      ‖kuznetsovPositiveJKernel (t : ℂ) x‖ ≤ A₀ := by
    have hx₀ : 0 < x := by linarith
    refine (hSmall t x hx₀ hx').trans ?_
    apply mul_le_mul_of_nonneg_left _ hA.le
    refine add_le_add le_rfl ?_
    rw [abs_of_nonpos (Real.log_nonpos (by positivity) (by linarith)),
      abs_of_nonpos (Real.log_nonpos (by norm_num) (by norm_num)), neg_le_neg_iff]
    exact Real.log_le_log (by norm_num) (by linarith)
  have hNZ (t x : ℝ) (ht : t ≠ 0) (hx : 1 ≤ x) :
      ‖kuznetsovPositiveJKernel (t : ℂ) x‖ ≤ C := by
    let y := kuznetsovPositiveJKernel (t : ℂ)
    let a := 4 * t ^ 2
    have ha : 0 ≤ a := by dsimp only [a]; positivity
    have h₁ (v : ℝ) (hv : 0 < v) : DifferentiableAt ℝ y v :=
      (analyticAt_positiveJRegularKernel ht hv).differentiableAt
    have h₂ (v : ℝ) (hv : 0 < v) : DifferentiableAt ℝ (deriv y) v :=
      (analyticAt_positiveJRegularKernel ht hv).deriv.differentiableAt
    have hOne : (1 : ℝ) ∈ Ioi (0 : ℝ) := by simp
    have hX : x ∈ Ioi (0 : ℝ) := show (0 : ℝ) < x from zero_lt_one.trans_le hx
    have hE := radialOscillatoryEnergy_antitone ha h₁ h₂
      (fun _ hv => positiveJRegularKernel_ode ht hv) hOne hX hx
    have hD : ‖deriv y 1‖ ≤ B * (2 * |t| + 1) := hDer t ht
    have hPow : (2 * |t| + 1) ^ 2 ≤ 2 * (1 + a) := by
      dsimp only [a]
      nlinarith [sq_nonneg (2 * |t| - 1), sq_abs t]
    have hfrac : ‖deriv y 1‖ ^ 2 / (1 + a) ≤ 2 * B ^ 2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      calc
        _ ≤ (B * (2 * |t| + 1)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hD 2
        _ = B ^ 2 * (2 * |t| + 1) ^ 2 := by ring
        _ ≤ B ^ 2 * (2 * (1 + a)) := mul_le_mul_of_nonneg_left hPow (sq_nonneg B)
        _ = _ := by ring
    have h₀ : ‖y 1‖ ≤ A₀ := hBdd t 1 (by norm_num) le_rfl
    have hxSq : ‖y x‖ ^ 2 ≤ C ^ 2 := calc
      ‖y x‖ ^ 2 ≤ radialOscillatoryEnergy a y x := le_add_of_nonneg_right (by positivity)
      _ ≤ radialOscillatoryEnergy a y 1 := hE
      _ = ‖y 1‖ ^ 2 + ‖deriv y 1‖ ^ 2 / (1 + a) := by simp [radialOscillatoryEnergy]
      _ ≤ A₀ ^ 2 + 2 * B ^ 2 := add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₀ 2) hfrac
      _ ≤ C ^ 2 := by dsimp only [C]; nlinarith [mul_nonneg hA₀.le hB.le, sq_nonneg B]
    apply nonneg_le_nonneg_of_sq_le_sq hC.le
    simpa only [pow_two] using hxSq
  refine ⟨C, hC, fun t x hx => ?_⟩
  by_cases hx' : x ≤ 1
  · exact (hBdd t x hx hx').trans (le_add_of_nonneg_right (by positivity))
  by_cases ht : t = 0
  · subst t
    simp only [Complex.ofReal_zero]
    let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
    have hε (j : ℕ) : ε j ≠ 0 := by dsimp only [ε]; positivity
    have hε₀ : Tendsto (fun j => (ε j : ℂ)) atTop (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, Eventually.of_forall (fun j => Complex.ofReal_ne_zero.mpr (hε j))⟩
      simpa only [Complex.ofReal_zero, ε, Function.comp_def] using
        (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
    exact le_of_tendsto ((tendsto_kuznetsovPositiveJKernel_zero (by linarith : 0 < x)).comp hε₀).norm
      (Eventually.of_forall (fun j => hNZ (ε j) x (hε j) (le_of_not_ge hx')))
  · exact hNZ t x ht (le_of_not_ge hx')

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R7BesselJExc

-/
section
open Complex Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

private def positiveJExcOrder (t : ℝ) : ℂ := -2 * (t : ℂ)

private def positiveJExcFactor (t : ℝ) : ℂ :=
  2 * (Real.pi : ℂ) * I / Complex.sinh ((Real.pi : ℂ) * ((t : ℂ)*I))

private theorem positiveJExcKernel_eq {t : ℝ} (ht : t ≠ 0) :
    kuznetsovPositiveJKernel ((t : ℂ)*I) = fun x : ℝ =>
      positiveJExcFactor t *
        (besselJ (positiveJExcOrder t) x - besselJ (-positiveJExcOrder t) x) := by
  funext x
  have h : (t : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
  have heq : 2*I*((t:ℂ)*I) = -2*(t:ℂ) := by
    rw [show 2*Complex.I*((t:ℂ)*Complex.I) = 2*(t:ℂ)*Complex.I^2 by ring,Complex.I_sq]; ring
  simp only [kuznetsovPositiveJKernel, ite_eq_right h, heq, positiveJExcFactor, positiveJExcOrder]

private theorem analyticAt_J_exc_argument (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    AnalyticAt ℝ (fun z : ℝ => besselJ ν (z : ℂ)) x :=
  ((Complex.analyticAt_besselJ ν (Complex.mem_slitPlane_iff.mpr (Or.inl hx))).restrictScalars).comp
    (Complex.ofRealCLM.analyticAt x)

private theorem analyticAt_positiveJExcKernel {t x : ℝ} (ht : t ≠ 0) (hx : 0 < x) :
    AnalyticAt ℝ (kuznetsovPositiveJKernel ((t : ℂ)*I)) x := by
  rw [positiveJExcKernel_eq ht]
  exact analyticAt_const.mul ((analyticAt_J_exc_argument _ hx).sub (analyticAt_J_exc_argument _ hx))

private theorem positiveJExcKernel_ode {t x : ℝ} (ht : t ≠ 0) (hx : 0 < x) :
    let y := kuznetsovPositiveJKernel ((t : ℂ)*I)
    (x : ℂ) ^ 2 * deriv (deriv y) x + (x : ℂ) * deriv y x +
      ((x : ℂ) ^ 2 + ((-4 * t ^ 2 : ℝ) : ℂ)) * y x = 0 := by
  dsimp only
  let ν := positiveJExcOrder t
  let P := positiveJExcFactor t
  let J (w : ℂ) (z : ℝ) := besselJ w (z : ℂ)
  let F (z : ℝ) := P * (J ν z - J (-ν) z)
  have hF : kuznetsovPositiveJKernel ((t : ℂ)*I) = F := positiveJExcKernel_eq ht
  have hd (z : ℝ) (hz : 0 < z) : deriv F z = P * (deriv (J ν) z - deriv (J (-ν)) z) :=
    ((((analyticAt_J_exc_argument ν hz).differentiableAt.hasDerivAt).sub
      (analyticAt_J_exc_argument (-ν) hz).differentiableAt.hasDerivAt).const_mul P).deriv
  have he : deriv F =ᶠ[𝓝 x] fun z => P * (deriv (J ν) z - deriv (J (-ν)) z) := by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    exact hd z hz
  have hdd : deriv (deriv F) x = P * (deriv (deriv (J ν)) x - deriv (deriv (J (-ν))) x) :=
    (((((analyticAt_J_exc_argument ν hx).deriv.differentiableAt.hasDerivAt).sub
      (analyticAt_J_exc_argument (-ν) hx).deriv.differentiableAt.hasDerivAt).const_mul P).congr_of_eventuallyEq he).deriv
  have hν : -(ν ^ 2) = ((-4 * t ^ 2 : ℝ) : ℂ) := by
    dsimp only [ν,positiveJExcOrder]
    push_cast
    ring
  have hJ (w : ℂ) : (x : ℂ) ^ 2 * deriv (deriv (J w)) x + (x : ℂ) * deriv (J w) x +
        ((x : ℂ) ^ 2 - w ^ 2) * J w x = 0 := besselJ_positive_argument_equation w hx
  have hJPos := hJ ν
  have hJNeg := hJ (-ν)
  rw [neg_sq] at hJNeg
  rw [hF, hd x hx, hdd, ← hν]
  change _ + ((x : ℂ) ^ 2 + -(ν ^ 2)) * (P * (J ν x - J (-ν) x)) = 0
  linear_combination P * hJPos - P * hJNeg

private def positiveJExcDerivativeNumeratorAtOne (t : ℝ) : ℂ :=
  let ν := positiveJExcOrder t
  ν * besselJ ν 1 - besselJ (ν + 1) 1 - ((-ν) * besselJ (-ν) 1 - besselJ (-ν + 1) 1)

private theorem analyticAt_positiveJExcDerivativeNumeratorAtOne (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/4)) :
    AnalyticAt ℝ positiveJExcDerivativeNumeratorAtOne t := by
  have hν : AnalyticAt ℝ positiveJExcOrder t :=
    analyticAt_const.mul (Complex.ofRealCLM.analyticAt t)
  have hJ (f : ℝ → ℂ) (hf : AnalyticAt ℝ f t) (hre : -1 < (f t).re) :
      AnalyticAt ℝ (fun u => besselJ (f u) 1) t := by
    have hj : AnalyticAt ℝ (fun w : ℂ => besselJ w 1) (f t) :=
      (analyticAt_besselJ_order (x := 1) (by norm_num) hre).restrictScalars
    exact hj.comp hf
  have h₁ : (positiveJExcOrder t).re = -2*t := by simp [positiveJExcOrder]
  have hJ₁ := hJ positiveJExcOrder hν (by rw [h₁]; linarith [ht.2])
  have hJ₂ := hJ (fun u => positiveJExcOrder u + 1) (hν.add analyticAt_const)
    (by simp only [Complex.add_re,h₁,Complex.one_re]; linarith [ht.2])
  have hJ₃ := hJ (fun u => -positiveJExcOrder u) hν.neg
    (by simp only [Complex.neg_re,h₁]; linarith [ht.1])
  have hJ₄ := hJ (fun u => -positiveJExcOrder u + 1) (hν.neg.add analyticAt_const)
    (by simp only [Complex.add_re,Complex.neg_re,h₁,Complex.one_re]; linarith [ht.1])
  exact ((hν.mul hJ₁).sub hJ₂).sub ((hν.neg.mul hJ₃).sub hJ₄)

private theorem deriv_positiveJExcKernel_at_one {t : ℝ} (ht : t ≠ 0) :
    deriv (kuznetsovPositiveJKernel ((t : ℂ)*I)) 1 =
      positiveJExcFactor t * positiveJExcDerivativeNumeratorAtOne t := by
  rw [positiveJExcKernel_eq ht]
  have h (ν : ℂ) : HasDerivAt (fun x : ℝ => besselJ ν (x : ℂ))
      (ν * besselJ ν 1 - besselJ (ν + 1) 1) 1 := by
    simpa only [Complex.ofReal_one, div_one] using
      (hasDerivAt_besselJ_positive_argument ν (x := 1) zero_lt_one)
  exact (((h (positiveJExcOrder t)).sub (h (-positiveJExcOrder t))).const_mul
    (positiveJExcFactor t)).deriv

theorem r7_j_exc_deriv :
    ∃ B : ℝ, 0 < B ∧ ∀ σ : ℝ, 0 < σ → σ ≤ 1/4 →
      ‖deriv (kuznetsovPositiveJKernel ((σ:ℂ)*I)) 1‖ ≤ B := by
  let G := positiveJExcDerivativeNumeratorAtOne
  have hg : ∀ t ∈ Icc (0:ℝ) (1/4), AnalyticAt ℝ G t := analyticAt_positiveJExcDerivativeNumeratorAtOne
  have hc : ContinuousOn (fun t => ‖deriv G t‖) (Icc (0:ℝ) (1/4)) :=
    fun t ht => (hg t ht).deriv.continuousAt.norm.continuousWithinAt
  obtain ⟨A₀,hA₀⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  let A := max 1 A₀
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have hB (u : ℝ) (hu : u ∈ Ico (0 : ℝ) (1/4)) : ‖deriv G u‖ ≤ A :=
    (hA₀ (mem_image_of_mem _ (Ico_subset_Icc_self hu))).trans (le_max_right _ _)
  have hG₀ : G 0 = 0 := by simp [G,positiveJExcDerivativeNumeratorAtOne,positiveJExcOrder]
  refine ⟨Real.pi*A,by positivity,?_⟩
  intro σ hσ hσ'
  have hD (v : ℝ) (hv : v ∈ Icc (0 : ℝ) (1/4)) : HasDerivWithinAt G (deriv G v) (Icc 0 (1/4)) v :=
    (hg v hv).differentiableAt.hasDerivAt.hasDerivWithinAt
  have hb : ‖G σ‖ ≤ A*σ := by
    simpa only [hG₀,sub_zero] using norm_image_sub_le_of_norm_deriv_le_segment' hD hB σ ⟨hσ.le,hσ'⟩
  have hSin : 2*σ ≤ Real.sin (Real.pi * σ) := by
    have h := Real.le_sin_mul (show 0 ≤ 2*σ by positivity) (by linarith)
    convert h using 2
    ring
  have hS : ‖Complex.sinh ((Real.pi : ℂ) * ((σ : ℂ) * I))‖ = Real.sin (Real.pi * σ) := by
    rw [← mul_assoc, Complex.sinh_mul_I, norm_mul, norm_I, mul_one, ← Complex.ofReal_mul,
      ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ((by positivity : 0 ≤ 2*σ).trans hSin)]
  rw [deriv_positiveJExcKernel_at_one hσ.ne',positiveJExcFactor,norm_mul,norm_div,hS]
  simp only [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg Real.pi_pos.le,norm_I,mul_one]
  exact (mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) hSin)
    hb (norm_nonneg _) (by positivity)).trans_eq (by field_simp)

theorem r7_j_exc_data {t x : ℝ} (ht : t ≠ 0) (hx : 0 < x) :
    let y := kuznetsovPositiveJKernel ((t : ℂ)*I)
    DifferentiableAt ℝ y x ∧ DifferentiableAt ℝ (deriv y) x ∧
    (x : ℂ)^2 * deriv (deriv y) x + (x : ℂ) * deriv y x +
      ((x : ℂ)^2 + ((-4*t^2 : ℝ) : ℂ)) * y x = 0 :=
  ⟨(analyticAt_positiveJExcKernel ht hx).differentiableAt,
    (analyticAt_positiveJExcKernel ht hx).deriv.differentiableAt,positiveJExcKernel_ode ht hx⟩

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R7BesselJExcLarge

-/
section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r7_j_exc_energy {σ : ℝ} (hs : 0 < σ) (hs' : σ ≤ 1/4) :
    AntitoneOn (radialOscillatoryEnergy (-4*σ^2) (kuznetsovPositiveJKernel ((σ:ℂ)*I)))
      (Ici (1:ℝ)) := by
  let y := kuznetsovPositiveJKernel ((σ:ℂ)*I)
  let a := -4*σ^2
  have hD (x : ℝ) (hx : x ∈ Ici (1:ℝ)) :
      HasDerivAt (radialOscillatoryEnergy a y)
        (-(2*x^3*‖deriv y x‖^2)/(x^2+a)^2) x := by
    have hx' := zero_lt_one.trans_le (mem_Ici.mp hx)
    have h : 0 < x^2+a := by dsimp [a]; nlinarith [mem_Ici.mp hx]
    obtain ⟨h₁,h₂,h₃⟩ := r7_j_exc_data hs.ne' hx'
    exact hasDerivAt_radialOscillatoryEnergy hx' h h₁ h₂ h₃
  apply antitoneOn_of_deriv_nonpos (convex_Ici 1)
  · exact fun x hx => (hD x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hD x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : 1 ≤ x := interior_subset hx
    have hx₀ := zero_lt_one.trans_le hx'
    rw [(hD x hx').deriv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)

theorem r7_j_exc_at_one :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1/4 →
      ‖kuznetsovPositiveJKernel ((σ:ℂ)*I) 1‖ ≤ C := by
  obtain ⟨A,hA,h⟩ := exists_kuznetsovPositiveJKernel_exceptional_small_bound
  refine ⟨A*(4+|Real.log (1/2)|)*2,by positivity,?_⟩
  intro σ hs hs'
  refine (h σ hs hs' 1 zero_lt_one le_rfl).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ (1/2:ℝ)^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (by linarith)
    _ = _ := by norm_num

theorem r7_j_exc_large :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1/4 → ∀ x : ℝ, 1 ≤ x →
      ‖kuznetsovPositiveJKernel ((σ:ℂ)*I) x‖ ≤ C := by
  obtain ⟨A,hA,h⟩ := r7_j_exc_at_one
  obtain ⟨B,hB,hb⟩ := r7_j_exc_deriv
  obtain ⟨D,hD,hd⟩ := exists_kuznetsovPositiveJKernel_regular_large_bound
  refine ⟨max D (A+2*B),hD.trans_le (le_max_left _ _),?_⟩
  intro σ hs hs' x hx
  rcases hs.eq_or_lt with hz|hs₀
  · subst σ
    simpa using (hd 0 x (by linarith)).trans (le_max_left D (A+2*B))
  let y := kuznetsovPositiveJKernel ((σ:ℂ)*I)
  let a := -4*σ^2
  have h₀ : 3/4 ≤ 1+a := by dsimp [a]; nlinarith
  have h₁ : 0 < 1+a := by linarith
  have h₂ : 0 < x^2+a := by nlinarith
  have hfrac : ‖deriv y 1‖^2/(1+a) ≤ 2*B^2 := by
    rw [div_le_iff₀ h₁]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hb σ hs₀ hs') 2).trans
      (by nlinarith [mul_le_mul_of_nonneg_right h₀ (sq_nonneg B)])
  have hsq : ‖y x‖^2 ≤ (A+2*B)^2 := calc
    _ ≤ radialOscillatoryEnergy a y x := le_add_of_nonneg_right (by positivity)
    _ ≤ radialOscillatoryEnergy a y 1 := r7_j_exc_energy hs₀ hs' (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
    _ = ‖y 1‖^2 + ‖deriv y 1‖^2/(1+a) := by simp [radialOscillatoryEnergy]
    _ ≤ A^2+2*B^2 := add_le_add (pow_le_pow_left₀ (norm_nonneg _) (h σ hs hs') 2) hfrac
    _ ≤ _ := by nlinarith
  refine le_trans ?_ (le_max_right _ _)
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [pow_two] using hsq)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R7BesselJ

-/
section
open Complex Filter MeasureTheory Set
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson.Window
noncomputable section

theorem r7_bessel_j_ordinary :
    ∃ A : ℝ, 0 < A ∧ ∀ X : ℝ, 0 < X → ∀ u ∈ Icc (-8:ℝ) 8, ∀ t : ℝ,
      ‖r7BesselJ (t:ℂ) (X*Real.exp u)‖ ≤ A*(1+|Real.log X|) := by
  obtain ⟨C,hC,hc⟩ := exists_kuznetsovPositiveJKernel_regular_small_bound
  obtain ⟨D,hD,hd⟩ := exists_kuznetsovPositiveJKernel_regular_large_bound
  refine ⟨max (C*13) D,hD.trans_le (le_max_right _ _),?_⟩
  intro X hx u hu t
  by_cases h : X*Real.exp u ≤ 1
  · calc
      _ ≤ C*(4+|Real.log (X*Real.exp u/2)|) := hc t _ (by positivity) h
      _ ≤ C*(13*(1+|Real.log X|)) := mul_le_mul_of_nonneg_left
        (by linarith [r7_bessel_log_half hx hu,abs_nonneg (Real.log X)]) hC.le
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · exact (hd t _ (by linarith)).trans ((le_max_right _ _).trans
      (le_mul_of_one_le_right (by positivity) (by simp)))

theorem r7_bessel_j_exc :
    ∃ A : ℝ, 0 < A ∧ ∀ X : ℝ, 0 < X → ∀ u ∈ Icc (-8:ℝ) 8,
      ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1/4 →
      ‖r7BesselJ ((σ:ℂ)*I) (X*Real.exp u)‖ ≤
        A*(1+|Real.log X|)*(max 1 ((4*Real.pi/X)^2))^σ := by
  obtain ⟨C,hC,hc⟩ := exists_kuznetsovPositiveJKernel_exceptional_small_bound
  obtain ⟨D,hD,hd⟩ := r7_j_exc_large
  refine ⟨max (C*13*Real.exp 5) D,hD.trans_le (le_max_right _ _),?_⟩
  intro X hx u hu σ hs hs'
  by_cases h : X*Real.exp u ≤ 1
  · calc
      _ ≤ C*(4+|Real.log (X*Real.exp u/2)|)*(X*Real.exp u/2)^(-(2*σ)) :=
        hc σ hs hs' _ (by positivity) h
      _ ≤ C*(13*(1+|Real.log X|))*(Real.exp 5*(max 1 ((4*Real.pi/X)^2))^σ) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (by linarith [r7_bessel_log_half hx hu,abs_nonneg (Real.log X)]) hC.le)
          (r7_bessel_pow_exc hx hu hs hs') (by positivity) (by positivity)
      _ = C*13*Real.exp 5*(1+|Real.log X|)*(max 1 ((4*Real.pi/X)^2))^σ := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · exact (hd σ hs hs' _ (le_of_not_ge h)).trans
      ((le_max_right _ _).trans ((le_mul_of_one_le_right (by positivity)
        (by simp : 1 ≤ 1+|Real.log X|)).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (le_max_left _ _) hs))))

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R7BesselK

-/
section
open Complex Filter MeasureTheory Set
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson.Window
noncomputable section

variable {X u t σ : ℝ} {j : ℕ}

theorem r7_bessel_k_ordinary (hx : 0 < X) (hu : u ∈ Icc (-8:ℝ) 8)
    (ht : |t| ≤ 4*(2:ℝ)^(2*j)) :
    ‖r7BesselK (t:ℂ) (X*Real.exp u)‖ ≤
      (320*Real.exp 2*Real.exp (1/2))*(1+|Real.log X|)*((j:ℝ)+1) := by
  let x := X*Real.exp u
  let w := x / (2*(1+|t|))
  have hl : 1+kuznetsovKLogHeight w ≤ 20*(1+|Real.log X|)*((j:ℝ)+1) :=
    r7_bessel_log_ordinary hx hu ht
  have h₀ : 0 ≤ kuznetsovKLogHeight w := le_max_left _ _
  have he : Real.exp (-max 0 (w-2)) ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (le_max_left _ _))
  have hk : kuznetsovExceptionalKMajorant 0 w ≤
      2 * (20*(1+|Real.log X|)*((j:ℝ)+1)) * Real.exp (1/2) := by
    rw [kuznetsovExceptionalKMajorant,zero_mul,zero_add]
    exact (mul_le_of_le_one_right (by positivity) he).trans (by gcongr)
  rw [r7BesselK,norm_mul,norm_mul,Complex.norm_ofNat,← Complex.ofReal_mul,
    ← Complex.ofReal_cosh,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.cosh_pos _),mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    ((norm_regularKBessel_mul_cosh_le (t := t) (x := x) (by unfold x; positivity)).trans
      (mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le)) (by norm_num : (0:ℝ) ≤ 8)).trans_eq ?_
  ring

theorem r7_bessel_k_exc (hx : 0 < X) (hu : u ∈ Icc (-8:ℝ) 8)
    (hs : 0 ≤ σ) (hs' : σ ≤ 1/4) :
    ‖r7BesselK ((σ:ℂ)*I) (X*Real.exp u)‖ ≤
      (160*Real.exp 5)*(1+|Real.log X|)*(max 1 ((4*Real.pi/X)^2))^σ := by
  have hc : ‖Complex.cosh ((Real.pi:ℂ)*((σ:ℂ)*I))‖ ≤ 1 := by
    rw [← mul_assoc,Complex.cosh_mul_I,← Complex.ofReal_mul,← Complex.ofReal_cos,
      Complex.norm_real,Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hz : |(2*I*((σ:ℂ)*I)).re| ≤ 2*σ := by
    simp [Complex.mul_re,Complex.mul_im,abs_of_nonneg hs]
  have hb := norm_eisensteinBesselK_le_logHeight (x := X*Real.exp u) (by positivity)
    (by positivity) hz (by linarith)
  have hl := r7_bessel_log_exc hx hu
  have he := r7_bessel_exp_exc hx hu hs hs'
  rw [r7BesselK,norm_mul,norm_mul,Complex.norm_ofNat]
  have h₀ : 0 ≤ kuznetsovKLogHeight (X*Real.exp u) := le_max_left _ _
  calc
    _ ≤ 8*1*(2*(1+kuznetsovKLogHeight (X*Real.exp u))*
        Real.exp (2*σ*kuznetsovKLogHeight (X*Real.exp u)+1/2)) := by gcongr
    _ ≤ 8*1*(2*(10*(1+|Real.log X|))*
        (Real.exp 5*(max 1 ((4*Real.pi/X)^2))^σ)) := by gcongr
    _ = _ := by ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R7BesselProof

-/
section
open Complex Filter MeasureTheory Set
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson.Window
noncomputable section

theorem r7_bessel_bounds :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ X : ℝ, 0 < X → ∀ u ∈ Icc (-8:ℝ) 8,
      (∀ (j : ℕ) (t : ℝ), |t| ≤ 4*(2:ℝ)^(2*j) →
        ‖r7BesselJ (t:ℂ) (X*Real.exp u)‖ ≤ A*(1+|Real.log X|)^1*((j:ℝ)+1) ∧
        ‖r7BesselK (t:ℂ) (X*Real.exp u)‖ ≤ A*(1+|Real.log X|)^1*((j:ℝ)+1)) ∧
      (∀ σ : ℝ, 0 ≤ σ → σ ≤ 1/4 →
        ‖r7BesselJ ((σ:ℂ)*I) (X*Real.exp u)‖ ≤ A*(1+|Real.log X|)^1 *
          (max 1 ((4*Real.pi/X)^2))^σ ∧
        ‖r7BesselK ((σ:ℂ)*I) (X*Real.exp u)‖ ≤ A*(1+|Real.log X|)^1 *
          (max 1 ((4*Real.pi/X)^2))^σ) := by
  obtain ⟨C,hC,hc⟩ := r7_bessel_j_ordinary
  obtain ⟨D,hD,hd⟩ := r7_bessel_j_exc
  let B := 320*Real.exp 2*Real.exp (1/2)
  let E := 160*Real.exp 5
  let A := 1+C+D+B+E
  have hb : 0 < B := by unfold B; positivity
  have he : 0 < E := by unfold E; positivity
  have h₁ : 1 ≤ A := by unfold A; linarith
  have h₂ : C ≤ A := by unfold A; linarith
  have h₃ : D ≤ A := by unfold A; linarith
  have h₄ : 320*Real.exp 2*Real.exp (1/2) ≤ A := by change B ≤ A; unfold A; linarith
  have h₅ : 160*Real.exp 5 ≤ A := by change E ≤ A; unfold A; linarith
  refine ⟨A,h₁,?_⟩
  intro X hx u hu
  simp only [pow_one]
  constructor
  · intro j t ht
    refine ⟨(hc X hx u hu t).trans ?_,(r7_bessel_k_ordinary hx hu ht).trans ?_⟩
    · exact (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) (by simp))
    · gcongr
  · intro σ hs hs'
    exact ⟨(hd X hx u hu σ hs hs').trans (by gcongr),
      (r7_bessel_k_exc hx hu hs hs').trans (by gcongr)⟩

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R7KernelProof

-/
section
open MeasureTheory
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r7_kernel_bands :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (j : ℕ) (a : ℝ) (K : ℝ → ℂ), R7BesselBand j a K →
      ∀ X : ℝ, 0 < X →
        R7LogKernel j X (A*(1+|Real.log X|)^1 * (max 1 ((4*Real.pi/X)^2))^a)
          (fun u => K (X*Real.exp u)) := by
  obtain ⟨C,hC,h⟩ := r7_bessel_bounds
  exact r7_kernel_apply hC h

theorem r7_bessel_envelope :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ X Y : ℝ, 0 < X → ∃ W : ℂ → ℝ,
    (∀ ξ,0 ≤ W ξ) ∧ Integrable W volume ∧ (∫ ξ,W ξ) ≤ r6BoxEnvelope A 1 X Y ∧
    ∀ (j : ℕ) (a : ℝ) (K : ℝ → ℂ), R7BesselBand j a K →
    ∀ ξ, ‖r7Transform X Y K ξ‖ ≤ W ξ / ((2:ℝ)^j)^6 * (max 1 ((4*Real.pi/X)^2))^a := by
  obtain ⟨A,hA,h⟩ := r7_kernel_bands
  obtain ⟨D,hD,hb⟩ := r7_kernel_envelope 1 (zero_le_one.trans hA)
  refine ⟨D,hD,fun X Y hx => ?_⟩
  obtain ⟨W,hw,hi,he,hb⟩ := hb X Y hx
  exact ⟨W,hw,hi,he,fun j a K hk => hb j a K (h j a K hk X hx)⟩

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8WaveBound

-/
section
open MeasureTheory Set
open scoped ComplexConjugate ContDiff
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

variable {φ : ℝ → ℂ} {X : ℝ}

theorem r8_four_derivatives (hφ : ContDiff ℝ ∞ φ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (-8:ℝ) 8, ∀ n : ℕ, n ≤ k →
      ‖iteratedDeriv n φ u‖ ≤ C := by
  have h (n : ℕ) := (isCompact_Icc (a := (-8:ℝ)) (b := 8)).exists_bound_of_continuousOn
    (hφ.continuous_iteratedDeriv n (by simp)).continuousOn
  induction k with
  | zero =>
    obtain ⟨C,hC⟩ := h 0
    exact ⟨max 0 C,le_max_left _ _,fun u hu n hn => by
      rw [Nat.eq_zero_of_le_zero hn]
      exact (hC u hu).trans (le_max_right _ _)⟩
  | succ k ih =>
    obtain ⟨C,hC,ha⟩ := ih
    obtain ⟨D,hD⟩ := h (k+1)
    refine ⟨max C D,hC.trans (le_max_left _ _),fun u hu n hn => ?_⟩
    rcases (show n ≤ k ∨ n = k+1 by omega) with hl|rfl
    · exact (ha u hu n hl).trans (le_max_left _ _)
    · exact (hD u hu).trans (le_max_right _ _)

theorem r8_spectral_decay (hx : 0 < X) (hφ : ContDiff ℝ ∞ φ)
    (hs : Function.support φ ⊆ Icc (-8:ℝ) 8) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ (j : ℕ) (a : ℝ) (K : ℝ → ℂ), R7BesselBand j a K →
      a ≤ 1/9 → ‖r7SpectralIntegral X φ K‖ ≤ W / ((2:ℝ)^j)^6 := by
  obtain ⟨C,hC,hb⟩ := r8_four_derivatives hφ 4
  obtain ⟨A,hA,ha⟩ := r7_kernel_bands
  let Z := max 1 ((4*Real.pi/X)^2)
  have hZ : 1 ≤ Z := le_max_left _ _
  have hconst : 0 ≤ r7KernelConstant := (by norm_num : (0:ℝ) ≤ 1024).trans r7_kernel_constant
  refine ⟨r7KernelConstant*C*(A*(1+|Real.log X|)^1*Z^(1/9:ℝ))*(1+X)^4,by positivity,?_⟩
  intro j a K hk hθ
  unfold r7SpectralIntegral
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · apply (r7_kernel_decay hx.le hC (by positivity) hφ hs hb (ha j a K hk X hx)).trans
    have ht := Real.rpow_le_rpow_of_exponent_le hZ hθ
    gcongr
  · intro u hu
    have h : φ u = 0 := not_ne_iff.mp (fun he => hu (hs he))
    rw [h,zero_mul]

namespace R8Spectrum
variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {p : R8Spectrum Ω}
  {N : ℕ} [NeZero N] {ε εD : ℤ} {B : Ω → ℕ → ℂ}

theorem sieve (ha : ∀ i, p.a i ≤ 1/9) (d : p.Expansion N εD B)
    (hd : εD ≠ 0) (w : R7Synthesis N ε p.ν p.u B)
    {M Y : ℝ} (hM : 1 ≤ M) (hY : Y ≤ M*N) (j : ℕ) :
    spectralSieve (p.μd j + p.μc j) B (2^j * (discreteCost M + continuousCore*(1+M)))
      (2^(2*j)) N Y := by
  rw [mul_add]
  have he : ε ≠ 0 := by intro h; simpa [h] using w.sign
  exact ((d.discrete hd ha j).sieve hM hY).add
    ((w.analysis.cut (r7_wave_cut_le p.ν p.u j)).sieve he
      (r7_wave_cut_upper p.ν p.mu j) hM hY)

end R8Spectrum
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8WaveQuadratic

-/
section
open MeasureTheory
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {B B' : Ω → ℕ → ℂ}
    {m n j : ℕ} {P D Y : ℝ}

theorem r8_singleton_l2 (hD : 0 ≤ D) (hp : 0 < P) (hm : 0 < m) (hy : (m:ℝ) ≤ Y)
    (h : spectralSieve μ B (2^j*D) (2^(2*j)) P Y) :
    MemLp (fun i => B i m) 2 μ ∧
    (∫ i, ‖B i m‖^2 ∂μ) ≤ D*(1+Y/P)*((2:ℝ)^j)^5 := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hY : 0 ≤ Y := by linarith
  have hf : freqBox {m} (m/2:ℝ) := by
    refine ⟨by linarith,?_⟩
    intro n hn
    rw [Finset.mem_singleton.mp hn]
    constructor <;> linarith
  obtain ⟨hi,hb⟩ := h _ _ hf (fun _ => 1)
  specialize hb ((show (m:ℝ)/2 ≤ Y by linarith).trans (le_max_right _ _))
  simp only [packet,coeffSq,Finset.sum_singleton,one_mul,pow_zero,norm_one,one_pow,mul_one] at hb
  unfold packet at hi
  simp only [Finset.sum_singleton,one_mul,pow_zero] at hi
  refine ⟨hi,hb.trans ?_⟩
  have h1 : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have he : (2:ℝ)^(2*j) = ((2:ℝ)^j)^2 := by rw [Nat.mul_comm,pow_mul]
  rw [he]
  have hr : (m:ℝ)/2 / P ≤ (Y/P)*((2:ℝ)^j)^4 :=
    (div_le_div_of_nonneg_right (by linarith : (m:ℝ)/2 ≤ Y) hp.le).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1))
  calc
    _ ≤ (2:ℝ)^j*D*((((2:ℝ)^j)^2)^2 + (Y/P)*((2:ℝ)^j)^4) := by gcongr
    _ = _ := by ring

theorem r8_pair_l1 {W : ℝ} (hW : 0 ≤ W) (hD : 0 ≤ D) (hp : 0 < P)
    (hm : 0 < m) (hn : 0 < n) (hy : (m:ℝ) ≤ Y) (hy' : (n:ℝ) ≤ Y)
    (h : spectralSieve μ B (2^j*D) (2^(2*j)) P Y)
    (h' : spectralSieve μ B' (2^j*D) (2^(2*j)) P Y)
    {K : Ω → ℂ} (hK : AEStronglyMeasurable K μ)
    (hk : ∀ᵐ i ∂μ, ‖K i‖ ≤ W / ((2:ℝ)^j)^6) :
    let F i := K i * (conj (B i m) * B' i n)
    Integrable F μ ∧ (∫ i, ‖F i‖ ∂μ) ≤ (2*W*D*(1+Y/P)) * (1/2)^j := by
  intro F
  obtain ⟨h₁,hb₁⟩ := r8_singleton_l2 hD hp hm hy h
  obtain ⟨h₂,hb₂⟩ := r8_singleton_l2 hD hp hn hy' h'
  have hi₁ := (memLp_two_iff_integrable_sq_norm h₁.aestronglyMeasurable).mp h₁
  have hi₂ := (memLp_two_iff_integrable_sq_norm h₂.aestronglyMeasurable).mp h₂
  let C := W / ((2:ℝ)^j)^6
  have hc : 0 ≤ C := by unfold C; positivity
  have hmF : AEStronglyMeasurable F μ := hK.mul
    ((Complex.continuous_conj.comp_aestronglyMeasurable h₁.aestronglyMeasurable).mul
      h₂.aestronglyMeasurable)
  have hf : ∀ᵐ i ∂μ, ‖F i‖ ≤ C * (‖B i m‖^2 + ‖B' i n‖^2) := by
    filter_upwards [hk] with i hi
    unfold F
    rw [norm_mul,norm_mul,Complex.norm_conj]
    exact mul_le_mul hi (by nlinarith [sq_nonneg (‖B i m‖-‖B' i n‖)]) (by positivity) hc
  have hi := (hi₁.add hi₂).const_mul C
  have hint : Integrable F μ := hi.mono' hmF hf
  refine ⟨hint,(integral_mono_ae hint.norm hi hf).trans ?_⟩
  simp only [integral_const_mul,Pi.add_apply,integral_add hi₁ hi₂]
  refine (mul_le_mul_of_nonneg_left (add_le_add hb₁ hb₂) hc).trans_eq ?_
  unfold C
  rw [div_pow,one_pow]
  field_simp
  ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8WaveTerm

-/
section
open MeasureTheory Set
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section
namespace R8Spectrum

variable {Ω : Type} [MeasurableSpace Ω] (p : R8Spectrum Ω)
  {N m n : ℕ} {εD εD' : ℤ} {B B' : Ω → ℕ → ℂ} {X : ℝ} {φ : ℝ → ℂ}
  {T : (ℝ → ℂ) → ℂ}

def term (B B' : Ω → ℕ → ℂ) (ε : ℤ) (X : ℝ) (φ : ℝ → ℂ) (m n : ℕ) (i : Ω) : ℂ :=
  r7SpectralIntegral X φ (p.K ε i) * (conj (B i m)*B' i n)

theorem term_hol (dL : p.Expansion N εD B) (dR : p.Expansion N εD' B')
    (ε : ℤ) (hm : 0 < m) (hn : 0 < n) (hT : ∀ K, T K = r7SpectralIntegral X φ K)
    (k : ℕ) (hk : 2 ≤ k) (i : p.H k) :
    p.term B B' ε X φ m n (p.hol k i) =
      if ε = 1 then holTerm dL dR T m n k i else 0 := by
  obtain ⟨hw,_⟩ := p.holData k hk i
  have hn' : k ≠ 0 := by omega
  unfold term
  rw [dL.holTable k hk i,dR.holTable k hk i]
  by_cases he : ε = 1
  · have h : p.K ε (p.hol k i) = r7HolKernel k := by funext x; simp [K,hw,hn',he]
    rw [h,r7_hol_factor hk hm hn,if_pos he,holTerm,hT]
    rfl
  · have h : p.K ε (p.hol k i) = fun _ => 0 := by funext x; simp [K,hw,hn',he]
    simp [h,he,r7SpectralIntegral]

theorem term_regular (B B' : Ω → ℕ → ℂ) (ε : ℤ) (hm : 0 < m) (hn : 0 < n)
    (hT : ∀ K, T K = r7SpectralIntegral X φ K) {i : Ω} (hw : p.w i = 0) (ha : p.a i = 0) :
    p.term B B' ε X φ m n i = p.regularTerm B B' T ε m n i := by
  have h : p.K ε i = r7WaveKernel (r8WaveBessel ε (p.u i)) := by
    funext x
    simp [K,hw,order,ha,r8WaveBessel]
  unfold term regularTerm r8RhoTerm
  rw [h,r7_wave_factor hm hn (hp := Real.cosh_pos (Real.pi*p.u i))]
  simp only [hT]

theorem term_exceptional (B B' : Ω → ℕ → ℂ) (ε : ℤ) (hm : 0 < m) (hn : 0 < n)
    (hT : ∀ K, T K = r7SpectralIntegral X φ K) (ha : ∀ i, p.a i ≤ 1/9) (i : p.E) :
    p.term B B' ε X φ m n (p.exc i) = p.exceptionalTerm B B' T ε m n (p.exc i) := by
  obtain ⟨hw,hu,hl⟩ := p.excData i
  have h : p.K ε (p.exc i) =
      r7WaveKernel (r8WaveBessel ε ((p.a (p.exc i):ℂ)*Complex.I)) := by
    funext x
    simp [K,hw,order,hu,r8WaveBessel]
  have hp : 0 < Real.cos (Real.pi*p.a (p.exc i)) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos],by nlinarith [Real.pi_pos,ha (p.exc i)]⟩
  unfold term exceptionalTerm r8RhoTerm
  rw [h,r7_wave_factor hm hn (hp := hp)]
  simp only [hT]

end R8Spectrum
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8WaveAbsolute

-/
section
open MeasureTheory Set
open scoped ComplexConjugate ContDiff
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section
namespace R8Spectrum

variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (p : R8Spectrum Ω)
  {N : ℕ} [NeZero N] {εL εR εD εD' : ℤ} {B B' : Ω → ℕ → ℂ}

theorem absolute (ha : ∀ i, p.a i ≤ 1/9)
    (dL : p.Expansion N εD B) (dR : p.Expansion N εD' B')
    (hD : εD ≠ 0) (hD' : εD' ≠ 0)
    (wL : R7Synthesis N εL p.ν p.u B) (wR : R7Synthesis N εR p.ν p.u B')
    (ε : ℤ) {X : ℝ} (hx : 0 < X) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : Function.support φ ⊆ Icc (-8:ℝ) 8) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Integrable (p.term B B' ε X φ m n) p.mass := by
  obtain ⟨W,hW,hb⟩ := r8_spectral_decay hx hφ hs
  let M := (m:ℝ) + n
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmM : (m:ℝ) ≤ M := by dsimp [M]; simp
  have hnM : (n:ℝ) ≤ M := by dsimp [M]; simp
  have hM : 1 ≤ M := hm'.trans hmM
  have hp : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hY : M ≤ M*N := le_mul_of_one_le_right (by positivity) hp
  let D := discreteCost M + continuousCore*(1+M)
  have h₀ := discreteCost_pos hM
  have h₁ := continuousCore_pos
  have hδ : 0 ≤ D := by unfold D; positivity
  have hK := r7_spectral_integral_measurable (p.K_meas ε) hφ.continuous.measurable X
  rw [← p.total]
  refine (integral_norm_dyadic (Q := 2*W*D*(1+M/N)) ?_).1
  intro j
  refine r8_pair_l1 hW hδ (zero_lt_one.trans_le hp) hm hn hmM hnM
    (sieve ha dL hD wL hM hY j) (sieve ha dR hD' wR hM hY j) hK.aestronglyMeasurable ?_
  exact (p.kernel ε ha j).mono (fun i hi => hb j _ _ hi (ha i))

end R8Spectrum
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8WaveExpand

-/
section
open MeasureTheory Set
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section
namespace R8Spectrum

variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (p : R8Spectrum Ω)
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.H k₀) := p₀.fH k₀
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) : Fintype p₀.E := p₀.fE

theorem integral_count {F : Type*} [Fintype F] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] (f : Ω → G) (e : F → Ω) :
    (∫ i, f i ∂maassBand e) = ∑ j, f (e j) := by
  unfold maassBand
  rw [integral_finsetSum_measure (fun j _ => integrable_dirac (by simp))]
  simp only [integral_dirac]

theorem mass_integral {f : Ω → ℂ} (h : Integrable f p.mass) :
    (∫ i, f i ∂p.mass) =
      (∑' k : {k : ℕ | 2 ≤ k}, ∑ i, f (p.hol k i)) +
      (∑' i, f (p.ord i)) + (∑ i, f (p.exc i)) + (∫ i, f i ∂p.ν) := by
  obtain ⟨h₀,hc⟩ := integrable_add_measure.mp h
  obtain ⟨h₁,he⟩ := integrable_add_measure.mp h₀
  obtain ⟨hh,ho⟩ := integrable_add_measure.mp h₁
  unfold mass
  rw [integral_add_measure h₀ hc,integral_add_measure h₁ he,integral_add_measure hh ho,
    integral_sum_measure hh,integral_sum_measure ho]
  simp only [integral_count,integral_dirac]

theorem mass_summable {f : Ω → ℂ} (h : Integrable f p.mass) :
    Summable (fun k : {k : ℕ | 2 ≤ k} => ∑ i, ‖f (p.hol k i)‖) ∧
    Summable (fun i => ‖f (p.ord i)‖) ∧ Integrable f p.ν := by
  obtain ⟨h₀,hc⟩ := integrable_add_measure.mp h
  obtain ⟨h₁,_⟩ := integrable_add_measure.mp h₀
  obtain ⟨hh,ho⟩ := integrable_add_measure.mp h₁
  have hhh := hh.summable_integral
  have hoo := ho.summable_integral
  simp only [integral_count,integral_dirac] at hhh hoo
  exact ⟨hhh,hoo,hc⟩

end R8Spectrum
end
end Goldbach.Dyadic2k.HighModulus
end

