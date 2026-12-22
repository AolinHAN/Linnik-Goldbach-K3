import Mathlib
import Conjectures.Goldbach.RoughFifthMass

section

/-!
A positive polynomial minorant for the lower linear sieve integral.
The expansion is made about the right endpoint. It uses only nonnegative
terms on the entire closed interval, including the endpoints.

The normalization follows the S₁ statement in
Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.
-/

noncomputable section

namespace WangSieve.Certificate

open Finset MeasureTheory

/-- Truncation of the positive expansion of -log (1-x). -/
def logSum (K : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ range K, x ^ (n+1) / ((n : ℝ)+1)

/-- Approximation to log ((1-r*y)/(1-r)). -/
def firstPoly (K : ℕ) (r y : ℝ) : ℝ :=
  ∑ n ∈ range K, r ^ (n+1) / ((n : ℝ)+1) * (1 - y ^ (n+1))

/-- Coefficients of -log (1-u*y) / (1-v*y). -/
def secondCoeff (u v : ℝ) : ℕ → ℝ
  | 0 => 0
  | m+1 => v * secondCoeff u v m + u ^ (m+1) / ((m : ℝ)+1)

def secondPoly (M : ℕ) (u v y : ℝ) : ℝ :=
  ∑ m ∈ range M, secondCoeff u v (m+1) * y ^ (m+1)

/-- Exact integral of the product of the two polynomials on [0,1]. -/
def polyMoment (K M : ℕ) (r u v : ℝ) : ℝ :=
  ∑ m ∈ range M, secondCoeff u v (m+1) *
    ∑ n ∈ range K, r ^ (n+1) / (((m+2 : ℕ) : ℝ) * ((m+n+3 : ℕ) : ℝ))

theorem logSum_le (K : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    logSum K x ≤ -Real.log (1-x) := by
  apply sum_le_hasSum _ _ (Real.hasSum_pow_div_log_of_abs_lt_one
    (show |x| < 1 by rwa [abs_of_nonneg hx]))
  intro i _
  positivity

theorem firstPoly_nonneg (K : ℕ) {r y : ℝ} (hr : 0 ≤ r) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    0 ≤ firstPoly K r y := by
  apply sum_nonneg
  intro n _
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one₀ hy hy'))

theorem firstPoly_le (K : ℕ) {r y : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) :
    firstPoly K r y ≤ Real.log (1-r*y) - Real.log (1-r) := by
  have hry : r*y < 1 := (mul_le_of_le_one_right hr hy').trans_lt hr'
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one
    (show |r| < 1 by rwa [abs_of_nonneg hr])).sub
    (Real.hasSum_pow_div_log_of_abs_lt_one
      (show |r*y| < 1 by rwa [abs_of_nonneg (mul_nonneg hr hy)]))
  have h' : HasSum (fun n : ℕ => r ^ (n+1) / ((n : ℝ)+1) * (1 - y ^ (n+1)))
      (Real.log (1-r*y) - Real.log (1-r)) := by
    rw [show Real.log (1-r*y) - Real.log (1-r) =
      -Real.log (1-r) - -Real.log (1-r*y) by ring]
    convert h using 1
    ext n
    simp only [mul_pow]
    ring
  apply sum_le_hasSum _ _ h'
  intro n _
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one₀ hy hy'))

theorem secondCoeff_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (m : ℕ) :
    0 ≤ secondCoeff u v m := by
  induction m with
  | zero => simp [secondCoeff]
  | succ m ih => rw [secondCoeff]; positivity

theorem secondPoly_nonneg (M : ℕ) {u v y : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hy : 0 ≤ y) :
    0 ≤ secondPoly M u v y := by
  apply sum_nonneg
  intro m _
  exact mul_nonneg (secondCoeff_nonneg hu hv _) (by positivity)

theorem secondPoly_identity (M : ℕ) (u v y : ℝ) :
    (1-v*y) * secondPoly M u v y =
      logSum M (u*y) - v * secondCoeff u v M * y ^ (M+1) := by
  induction M with
  | zero => simp [secondPoly, logSum, secondCoeff]
  | succ M ih =>
    unfold secondPoly logSum at *
    rw [sum_range_succ, sum_range_succ, mul_add, ih, secondCoeff, mul_pow,
      pow_succ y (M+1)]
    ring

theorem secondPoly_le (M : ℕ) {u v y : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (hv : 0 ≤ v) (hv' : v < 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    secondPoly M u v y ≤ -Real.log (1-u*y) / (1-v*y) := by
  have hvy : v*y < 1 := (mul_le_of_le_one_right hv hy').trans_lt hv'
  have huy : u*y < 1 := (mul_le_of_le_one_right hu hy').trans_lt hu'
  rw [le_div_iff₀ (sub_pos.mpr hvy), mul_comm, secondPoly_identity]
  have hc := secondCoeff_nonneg hu hv M
  exact (sub_le_self _ (by positivity)).trans (logSum_le M (mul_nonneg hu hy) huy)

private theorem unit_pow (n : ℕ) :
    (∫ y in (0:ℝ)..1, y ^ n) = 1 / ((n : ℝ)+1) := by
  rw [integral_pow]
  simp

private theorem moment_entry (r : ℝ) (m n : ℕ) :
    (∫ y in (0:ℝ)..1, r ^ (n+1) / ((n : ℝ)+1) * (1 - y ^ (n+1)) * y ^ (m+1)) =
      r ^ (n+1) / (((m+2 : ℕ) : ℝ) * ((m+n+3 : ℕ) : ℝ)) := by
  have h : ∀ y : ℝ, r ^ (n+1) / ((n : ℝ)+1) * (1 - y ^ (n+1)) * y ^ (m+1) =
      r ^ (n+1) / ((n : ℝ)+1) * (y ^ (m+1) - y ^ (m+n+2)) := by
    intro y
    rw [mul_assoc, sub_mul, one_mul, ← pow_add, show n+1+(m+1) = m+n+2 by omega]
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _ : IntervalIntegrable (fun y : ℝ => y ^ (m+1)) volume 0 1)
      (Continuous.intervalIntegrable (by fun_prop) _ _ : IntervalIntegrable (fun y : ℝ => y ^ (m+n+2)) volume 0 1),
    unit_pow, unit_pow]
  push_cast
  field_simp
  ring

private theorem first_moment (K : ℕ) (r : ℝ) (m : ℕ) :
    (∫ y in (0:ℝ)..1, firstPoly K r y * y ^ (m+1)) =
      ∑ n ∈ range K, r ^ (n+1) / (((m+2 : ℕ) : ℝ) * ((m+n+3 : ℕ) : ℝ)) := by
  unfold firstPoly
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · exact sum_congr rfl (fun n _ => moment_entry r m n)
  · intro n _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem polyMoment_eq (K M : ℕ) (r u v : ℝ) :
    polyMoment K M r u v =
      ∫ y in (0:ℝ)..1, firstPoly K r y * secondPoly M u v y := by
  unfold secondPoly polyMoment
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro m _
    rw [← Finset.mul_sum, ← first_moment, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    ring
  · intro m _
    unfold firstPoly
    exact Continuous.intervalIntegrable (by fun_prop) _ _

end WangSieve.Certificate

end
end

section

/-!
Pointwise and integral estimates for the second nonzero term of the
Rosser lower sieve function. The positivity estimates hold on [0,T]
and only a lower bound, with the remaining positive terms discarded,
will be used above s = 6.
-/

noncomputable section
namespace WangSieve.Certificate
open Finset MeasureTheory

def density (t : ℝ) := Real.log (1 + t) / (2 + t)

def integrand (T t : ℝ) := density t * (Real.log (3 + T) - Real.log (3 + t))

def profile (T : ℝ) : ℝ :=
  Real.log (3 + T) + ∫ t in (0 : ℝ)..T, integrand T t

def approx (K M J : ℕ) (T : ℝ) : ℝ :=
  logSum J ((2+T)/(3+T)) +
    T/(2+T) * polyMoment K M (T/(1+T)) (T/(3+T)) (T/(2+T))

theorem logSum_le_log (J : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    logSum J ((2+T)/(3+T)) ≤ Real.log (3+T) := by
  have he : (2+T)/(3+T) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h := logSum_le J (by positivity) he
  rwa [show 1-(2+T)/(3+T) = (3+T)⁻¹ by field_simp; ring, Real.log_inv, neg_neg] at h

private theorem firstPoly_minorant (K : ℕ) {T y : ℝ} (hT : 0 ≤ T)
    (hy : 0 ≤ y) (hy' : y ≤ 1) :
    firstPoly K (T/(1+T)) y ≤ Real.log (1 + (T-T*y)) := by
  have ht : 0 ≤ T - T*y := sub_nonneg.mpr (mul_le_of_le_one_right hT hy')
  have he : T/(1+T) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h := firstPoly_le K (by positivity) he hy hy'
  have he₁ : 1 - T/(1+T)*y = (1+(T-T*y))/(1+T) := by field_simp; ring
  have he₂ : 1 - T/(1+T) = (1+T)⁻¹ := by field_simp; ring
  rw [he₁, he₂, Real.log_div (by positivity) (by positivity), Real.log_inv] at h
  linarith only [h]

private theorem secondPoly_minorant (M : ℕ) {T y : ℝ} (hT : 0 ≤ T)
    (hy : 0 ≤ y) (hy' : y ≤ 1) :
    secondPoly M (T/(3+T)) (T/(2+T)) y ≤
      (2+T) * (Real.log (3+T) - Real.log (3+(T-T*y))) / (2+(T-T*y)) := by
  have ht : 0 ≤ T - T*y := sub_nonneg.mpr (mul_le_of_le_one_right hT hy')
  have he : T/(3+T) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have he' : T/(2+T) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h := secondPoly_le M (by positivity) he (by positivity) he' hy hy'
  have he₁ : 1 - T/(3+T)*y = (3+(T-T*y))/(3+T) := by field_simp; ring
  have he₂ : 1 - T/(2+T)*y = (2+(T-T*y))/(2+T) := by field_simp; ring
  rw [he₁, he₂, Real.log_div (by positivity) (by positivity)] at h
  refine h.trans_eq ?_
  field_simp
  ring

theorem poly_minorant (K M : ℕ) {T y : ℝ} (hT : 0 ≤ T)
    (hy : 0 ≤ y) (hy' : y ≤ 1) :
    T/(2+T) * (firstPoly K (T/(1+T)) y * secondPoly M (T/(3+T)) (T/(2+T)) y) ≤
      T * integrand T (T-T*y) := by
  have ht : 0 ≤ T - T*y := sub_nonneg.mpr (mul_le_of_le_one_right hT hy')
  have h := mul_le_mul (firstPoly_minorant K hT hy hy')
    (secondPoly_minorant M hT hy hy')
    (secondPoly_nonneg M (by positivity) (by positivity) hy)
    (Real.log_nonneg (by linarith))
  refine (mul_le_mul_of_nonneg_left h (show 0 ≤ T/(2+T) by positivity)).trans_eq ?_
  unfold integrand density
  field_simp

theorem density_continuousAt {t : ℝ} (ht : 0 ≤ t) : ContinuousAt density t := by
  unfold density
  exact (ContinuousAt.log (show ContinuousAt (fun t : ℝ => 1+t) t by fun_prop)
    (by positivity)).div (show ContinuousAt (fun t : ℝ => 2+t) t by fun_prop) (by positivity)

theorem integrand_continuousAt (T : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousAt (integrand T) t := by
  unfold integrand
  exact (density_continuousAt ht).mul (continuousAt_const.sub
    (ContinuousAt.log (by fun_prop) (by positivity)))

theorem profile_minorant (K M J : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    approx K M J T ≤ profile T := by
  unfold approx profile
  refine add_le_add (logSum_le_log J hT) ?_
  rw [polyMoment_eq, ← intervalIntegral.integral_const_mul]
  have hp : IntervalIntegrable (fun y : ℝ => T/(2+T) *
      (firstPoly K (T/(1+T)) y * secondPoly M (T/(3+T)) (T/(2+T)) y)) volume 0 1 := by
    unfold firstPoly secondPoly
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hi : IntervalIntegrable (fun y : ℝ => T * integrand T (T-T*y)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    intro y hy
    have ht : 0 ≤ T - T*y := sub_nonneg.mpr (mul_le_of_le_one_right hT hy.2)
    have hf : ContinuousAt (fun y : ℝ => T-T*y) y := by fun_prop
    have hg : ContinuousAt (integrand T) ((fun y : ℝ => T-T*y) y) := integrand_continuousAt T ht
    have hcomp := hg.comp (f := fun y : ℝ => T-T*y) hf
    exact (continuousAt_const.mul hcomp).continuousWithinAt
  refine (intervalIntegral.integral_mono_on zero_le_one hp hi
    (fun _ hy => poly_minorant K M hT hy.1 hy.2)).trans_eq ?_
  rw [intervalIntegral.integral_const_mul, ← smul_eq_mul,
    intervalIntegral.smul_integral_comp_sub_mul]
  simp

end WangSieve.Certificate

end
end

section

/-!
A primitive for the continuous lower-sieve integral.
The integration by parts argument follows the method used by logtrusoul in
Dyadic2kLitRiNarrowStripSieve/RI/NumericalMargin.lean (Apache-2.0).
Here the endpoint is arbitrary and the potential has only one logarithm.
-/

noncomputable section
namespace WangSieve.Certificate
open Finset MeasureTheory

def primitive (t : ℝ) := ∫ x in (0 : ℝ)..t, density x

def baseKernel (t : ℝ) := 1 / (3+t)

theorem density_integrable {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable density volume 0 T :=
  ContinuousOn.intervalIntegrable_of_Icc hT (fun _ ht =>
    (density_continuousAt ht.1).continuousWithinAt)

theorem primitive_deriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt primitive (density t) t := by
  have hd : Measurable density := by unfold density; fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (density_integrable ht)
    hd.stronglyMeasurable.stronglyMeasurableAtFilter (density_continuousAt ht)

theorem primitive_continuousOn {T : ℝ} :
    ContinuousOn primitive (Set.Icc 0 T) :=
  fun _ ht => (primitive_deriv ht.1).continuousAt.continuousWithinAt

theorem baseKernel_continuousOn {T : ℝ} :
    ContinuousOn baseKernel (Set.Icc 0 T) := by
  unfold baseKernel
  exact continuousOn_const.div (continuous_const.add continuous_id).continuousOn
    (fun t ht => (show (0:ℝ) < 3+t by linarith [ht.1]).ne')

theorem baseKernel_integrable {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable baseKernel volume 0 T :=
  ContinuousOn.intervalIntegrable_of_Icc hT baseKernel_continuousOn

private theorem log_deriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun x : ℝ => Real.log (3+x)) (baseKernel t) t := by
  simpa [baseKernel] using (((hasDerivAt_const t (3:ℝ)).add (hasDerivAt_id t)).log
    (show (3:ℝ)+t ≠ 0 by positivity))

theorem baseKernel_integral {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0:ℝ)..T, baseKernel t) = Real.log (3 + T) - Real.log 3 := by
  have hderiv : ∀ t ∈ Set.uIcc (0:ℝ) T,
      HasDerivAt (fun x : ℝ => Real.log (3+x)) (baseKernel t) t := by
    rw [Set.uIcc_of_le hT]
    exact fun _ ht => log_deriv ht.1
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (baseKernel_integrable hT)

theorem kernel_integrable {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t => (1 + primitive t) * baseKernel t) volume 0 T :=
  ContinuousOn.intervalIntegrable_of_Icc hT
    ((continuousOn_const.add primitive_continuousOn).mul baseKernel_continuousOn)

theorem primitive_integral {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0:ℝ)..T, primitive t * baseKernel t) =
      ∫ t in (0:ℝ)..T, integrand T t := by
  let q := fun t : ℝ => Real.log (3+t) - Real.log (3+T)
  have hu : ∀ t ∈ Set.uIcc (0:ℝ) T, HasDerivAt primitive (density t) t := by
    rw [Set.uIcc_of_le hT]
    exact fun _ ht => primitive_deriv ht.1
  have hv : ∀ t ∈ Set.uIcc (0:ℝ) T, HasDerivAt q (baseKernel t) t := by
    rw [Set.uIcc_of_le hT]
    exact fun _ ht => (log_deriv ht.1).sub_const _
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (density_integrable hT) (baseKernel_integrable hT)
  rw [show q T = 0 by simp [q], show primitive 0 = 0 by simp [primitive],
      mul_zero, zero_mul, sub_zero, zero_sub, ← intervalIntegral.integral_neg] at h
  rw [h]
  apply intervalIntegral.integral_congr
  intro t _
  unfold integrand q
  ring

theorem profile_as_integral {T : ℝ} (hT : 0 ≤ T) :
    profile T = Real.log 3 + ∫ t in (0:ℝ)..T, (1 + primitive t) * baseKernel t := by
  have hi : IntervalIntegrable (fun t => primitive t * baseKernel t) volume 0 T :=
    ContinuousOn.intervalIntegrable_of_Icc hT (primitive_continuousOn.mul baseKernel_continuousOn)
  simp_rw [add_mul, one_mul]
  rw [intervalIntegral.integral_add (baseKernel_integrable hT) hi,
    primitive_integral hT, baseKernel_integral hT, profile]
  ring

end WangSieve.Certificate

end
end

section

/-!
Directed rational rounding for the Rosser lower profile.
All divisions in the finite certificate round down, and all products
have nonnegative factors. The two integer equalities are kernel checked.
-/

namespace WangSieve.Certificate
open Finset

private def scale : ℕ := 10^12

private def floorPower (x y k d : ℕ) : ℕ :=
  scale * x^k / (y^k * d)

private def floorCoeff : ℕ → ℕ
  | 0 => 0
  | m+1 => 207 * floorCoeff m / 407 + floorPower 207 507 (m+1) (m+1)

private def accum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => accum f k + f k

private def lowerLog : ℕ := accum (fun n => floorPower 407 507 (n+1) (n+1)) 72

private def lowerMoment : ℕ := accum (fun m =>
  floorCoeff (m+1) *
    accum (fun n => floorPower 207 307 (n+1) ((m+2)*(m+n+3))) 32) 22

private theorem lowerLog_eval : lowerLog = 1623340810419 := by decide +kernel

set_option maxHeartbeats 1200000 in
private theorem lowerMoment_eval : lowerMoment = 158362506898092611529343 := by
  decide +kernel

private theorem cast_accum (f : ℕ → ℕ) (n : ℕ) :
    (accum f n : ℝ) = ∑ i ∈ range n, (f i : ℝ) := by
  induction n with
  | zero => simp [accum]
  | succ n ih => rw [accum, Nat.cast_add, ih, Finset.sum_range_succ]

private theorem cast_floor (x y : ℕ) (hy : 0 < y) :
    ((x / y : ℕ) : ℝ) ≤ (x : ℝ) / y := by
  rw [le_div_iff₀ (by exact_mod_cast hy : (0:ℝ) < y)]
  exact_mod_cast Nat.div_mul_le_self x y

private theorem cast_power (x y k d : ℕ) (hy : 0 < y) (hd : 0 < d) :
    (floorPower x y k d : ℝ) ≤ (scale : ℝ) * (((x : ℝ) / y)^k / d) := by
  refine (cast_floor (scale * x^k) (y^k * d) (by positivity)).trans_eq ?_
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, div_pow]
  field_simp

private theorem cast_coeff (m : ℕ) :
    (floorCoeff m : ℝ) ≤ (scale : ℝ) * secondCoeff (207/507) (207/407) m := by
  induction m with
  | zero => simp [floorCoeff, secondCoeff]
  | succ m ih =>
    rw [floorCoeff, Nat.cast_add, secondCoeff, mul_add]
    apply add_le_add
    · refine (cast_floor (207 * floorCoeff m) 407 (by decide)).trans ?_
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 207)) (by norm_num : (0:ℝ) ≤ 407)).trans_eq ?_
      ring
    · simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
        cast_power 207 507 (m+1) (m+1) (by decide) (by omega)

private theorem cast_lowerLog : (lowerLog : ℝ) ≤ (scale : ℝ) * logSum 72 (407/507) := by
  rw [lowerLog, cast_accum, logSum, Finset.mul_sum]
  apply sum_le_sum
  intro n _
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
    cast_power 407 507 (n+1) (n+1) (by decide) (by omega)

private theorem cast_lowerMoment :
    (lowerMoment : ℝ) ≤ (scale : ℝ)^2 * polyMoment 32 22 (207/307) (207/507) (207/407) := by
  rw [lowerMoment, cast_accum, polyMoment, Finset.mul_sum]
  apply sum_le_sum
  intro m _
  rw [Nat.cast_mul, sq, mul_mul_mul_comm (scale:ℝ) (scale:ℝ)]
  refine mul_le_mul (cast_coeff (m+1)) ?_ (Nat.cast_nonneg _) ?_
  · rw [cast_accum, Finset.mul_sum]
    apply sum_le_sum
    intro n _
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      cast_power 207 307 (n+1) ((m+2)*(m+n+3)) (by decide) (by positivity)
  · exact mul_nonneg (Nat.cast_nonneg _) (secondCoeff_nonneg (by norm_num) (by norm_num) _)

private theorem integer_margin {L M : ℝ}
    (hL : ((1623340810419:ℕ):ℝ) ≤ ((10^12:ℕ) : ℝ) * L)
    (hM : ((158362506898092611529343:ℕ) : ℝ) ≤ ((10^12:ℕ):ℝ)^2 * M) :
    (124758111 / 10000000 : ℝ) <
      4 / ((9/100) * (607/100)) * (L + 207/407 * M) := by
  push_cast at hL hM
  linarith only [hL, hM]

set_option maxRecDepth 2048 in
/-- The truncated polynomial already clears the requested endpoint by
more than 1.44 ⋅ 10⁻⁵ after normalization. -/
theorem approx_margin :
    (124758111 / 10000000 : ℝ) <
      4 / ((9/100) * (607/100)) * approx 32 22 72 (207/100) := by
  have hL := cast_lowerLog
  have hM := cast_lowerMoment
  rw [lowerLog_eval, scale] at hL
  rw [lowerMoment_eval, scale] at hM
  unfold approx
  rw [show (2+(207:ℝ)/100)/(3+207/100) = 407/507 by norm_num,
      show ((207:ℝ)/100)/(2+207/100) = 207/407 by norm_num,
      show ((207:ℝ)/100)/(1+207/100) = 207/307 by norm_num,
      show ((207:ℝ)/100)/(3+207/100) = 207/507 by norm_num]
  exact @integer_margin (logSum 72 (407/507))
    (polyMoment 32 22 (207/307) (207/507) (207/407)) hL hM

theorem profile_margin :
    (124758111 / 10000000 : ℝ) <
      4 / ((9/100) * (607/100)) * profile (207/100) :=
  approx_margin.trans_le (mul_le_mul_of_nonneg_left
    (profile_minorant 32 22 72 (by norm_num : (0:ℝ) ≤ 207/100)) (by norm_num))

end WangSieve.Certificate

end

section

/-!
A lower bound for the linear sieve beyond the second interval.
The hypotheses are the nonnegative tails and weighted difference identities
in RoughFifthMass.lean, together with the two initial values. No formula for
the second interval is extrapolated past its endpoint.
-/

noncomputable section
namespace WangSieve.Certificate
open MeasureTheory

/-- Data of the continuous sieve tails. -/
structure DelayData (A : ℝ) (tm tp : ℝ → ℝ) : Prop where
  amp : 0 ≤ A
  minus_nonneg : ∀ x, 2 ≤ x → 0 ≤ tm x
  plus_nonneg : ∀ x, 1 < x → 0 ≤ tp x
  minus_diff : ∀ ⦃x y⦄, 2 ≤ x → x ≤ y →
    y * tm y - x * tm x = -(∫ t in x..y, tp (t-1))
  plus_diff : ∀ ⦃x y⦄, 3 ≤ x → x ≤ y →
    y * tp y - x * tp x = -(∫ t in x..y, tm (t-1))
  minus_first : ∀ x, 2 ≤ x → x ≤ 4 → x * (1-tm x) = A * Real.log (x-1)
  plus_three : 3 * tp 3 = A - 3

namespace DelayData

variable {A : ℝ} {tm tp : ℝ → ℝ} (h : DelayData A tm tp)
include h

theorem minus_antitone {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) : tm y ≤ tm x := by
  have hi : 0 ≤ ∫ t in x..y, tp (t-1) := by
    rw [intervalIntegral.integral_of_le hxy]
    exact setIntegral_nonneg measurableSet_Ioc (fun t ht =>
      h.plus_nonneg _ (by linarith only [ht.1, hx]))
  have hm : x * tm y ≤ y * tm y := mul_le_mul_of_nonneg_right hxy
    (h.minus_nonneg y (hx.trans hxy))
  apply le_of_mul_le_mul_left _ (show 0 < x by linarith)
  linarith only [hm, h.minus_diff hx hxy, hi]

theorem plus_antitone {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) : tp y ≤ tp x := by
  have hi : 0 ≤ ∫ t in x..y, tm (t-1) :=
    intervalIntegral.integral_nonneg hxy (fun t ht =>
      h.minus_nonneg _ (by linarith only [ht.1, hx]))
  have hm : x * tp y ≤ y * tp y := mul_le_mul_of_nonneg_right hxy
    (h.plus_nonneg y (by linarith))
  apply le_of_mul_le_mul_left _ (show 0 < x by linarith)
  linarith only [hm, h.plus_diff hx hxy, hi]

theorem minus_integrable {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun x => tm (2+x)) volume 0 T := by
  apply AntitoneOn.intervalIntegrable
  rw [Set.uIcc_of_le hT]
  intro x hx y _ hxy
  exact h.minus_antitone (by linarith only [hx.1]) (by linarith only [hxy])

theorem plus_integrable {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun x => tp (3+x)) volume 0 T := by
  apply AntitoneOn.intervalIntegrable
  rw [Set.uIcc_of_le hT]
  intro x hx y _ hxy
  exact h.plus_antitone (by linarith only [hx.1]) (by linarith only [hxy])

theorem upper_eq {T : ℝ} (hT : 0 ≤ T) :
    (3+T) * (1+tp (3+T)) = A + ∫ x in (0:ℝ)..T, 1 - tm (2+x) := by
  have hshift := intervalIntegral.integral_comp_add_left (a := 0) (b := T)
    (fun t : ℝ => tm (t-1)) 3
  simp only [add_zero, show ∀ x : ℝ, 3+x-1 = 2+x by intro x; ring] at hshift
  have hd := h.plus_diff (x := 3) (y := 3+T) le_rfl (by linarith)
  rw [← hshift] at hd
  rw [intervalIntegral.integral_sub intervalIntegrable_const (h.minus_integrable hT),
      intervalIntegral.integral_const, smul_eq_mul]
  linarith only [hd, h.plus_three]

theorem lower_eq {T : ℝ} (hT : 0 ≤ T) :
    (4+T) * (1-tm (4+T)) = A * Real.log 3 + ∫ x in (0:ℝ)..T, 1 + tp (3+x) := by
  have hshift := intervalIntegral.integral_comp_add_left (a := 0) (b := T)
    (fun t : ℝ => tp (t-1)) 4
  simp only [add_zero, show ∀ x : ℝ, 4+x-1 = 3+x by intro x; ring] at hshift
  have hd := h.minus_diff (x := 4) (y := 4+T) (by norm_num) (by linarith)
  have h4 := h.minus_first 4 (by norm_num) le_rfl
  rw [show (4:ℝ)-1 = 3 by norm_num] at h4
  rw [← hshift] at hd
  rw [intervalIntegral.integral_add intervalIntegrable_const (h.plus_integrable hT),
      intervalIntegral.integral_const, smul_eq_mul]
  linarith only [hd, h4]

theorem first_upper_bound {t : ℝ} (ht : 0 ≤ t) :
    A * baseKernel t ≤ 1 + tp (3+t) := by
  have h2 := h.minus_first 2 le_rfl (by norm_num)
  norm_num at h2
  have hi : 0 ≤ ∫ x in (0:ℝ)..t, 1 - tm (2+x) := by
    apply intervalIntegral.integral_nonneg ht
    intro x hx
    have hm := h.minus_antitone (x := 2) (y := 2+x) le_rfl (by linarith [hx.1])
    linarith only [hm, h2]
  rw [baseKernel, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), mul_comm, h.upper_eq ht]
  exact le_add_of_nonneg_right hi

theorem density_bound {t : ℝ} (ht : 0 ≤ t) :
    A * density t ≤ 1 - tm (2+t) := by
  rw [density, ← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm (1-tm _)]
  by_cases h2 : t ≤ 2
  · rw [h.minus_first _ (by linarith) (by linarith), show 2+t-1=1+t by ring]
  · have h' : 0 ≤ t-2 := by linarith
    have hi := intervalIntegral.integral_mono_on h'
      ((baseKernel_integrable h').const_mul A)
      (intervalIntegrable_const.add (h.plus_integrable h'))
      (fun _ hx => h.first_upper_bound hx.1)
    rw [intervalIntegral.integral_const_mul, baseKernel_integral h',
      show 3+(t-2) = 1+t by ring] at hi
    have hm := h.lower_eq h'
    rw [show 4+(t-2) = 2+t by ring] at hm
    linarith only [hi, hm]

theorem kernel_bound {t : ℝ} (ht : 0 ≤ t) :
    A * ((1 + primitive t) * baseKernel t) ≤ 1 + tp (3+t) := by
  have hi := intervalIntegral.integral_mono_on ht ((density_integrable ht).const_mul A)
    (intervalIntegrable_const.sub (h.minus_integrable ht)) (fun _ hx => h.density_bound hx.1)
  rw [intervalIntegral.integral_const_mul] at hi
  rw [← mul_assoc, baseKernel, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity),
    mul_comm (1+tp _), h.upper_eq ht, primitive]
  linarith only [hi]

/-- Keeping the first two positive contributions gives a lower bound
on the full half-line, without an upper restriction on T. -/
theorem lower_profile {T : ℝ} (hT : 0 ≤ T) :
    A * profile T ≤ (4+T) * (1-tm (4+T)) := by
  have hi := intervalIntegral.integral_mono_on hT ((kernel_integrable hT).const_mul A)
    (intervalIntegrable_const.add (h.plus_integrable hT)) (fun _ hx => h.kernel_bound hx.1)
  rw [intervalIntegral.integral_const_mul] at hi
  rw [profile_as_integral hT, h.lower_eq hT, mul_add]
  exact add_le_add le_rfl hi

theorem normalized_lower {γ : ℝ} (hA : A = 2 * Real.exp γ) :
    (124758111 / 10000000 : ℝ) <
      (2 * Real.exp (-γ) / (9/100)) * (1-tm (607/100)) := by
  have hh := h.lower_profile (by norm_num : (0:ℝ) ≤ 207/100)
  rw [show (4:ℝ)+207/100 = 607/100 by norm_num, hA] at hh
  refine profile_margin.trans_le ?_
  rw [Real.exp_neg]
  have he := Real.exp_pos γ
  field_simp
  linarith only [hh]

end DelayData
end WangSieve.Certificate

end
end

section

/-!
Bridge to the nonnegative Suzuki layers in RoughFifthMass.lean.
That development credits subfish-zhou/goldbach-lean, revision
9d4c3a4010d42aedd9e7231bf94386019cfffccc (Apache License 2.0).
-/

noncomputable section
namespace WangSieve

open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem suzuki_delay :
    Certificate.DelayData suzukiLowerSieveAmplitude
      suzukiProposition118SourceTMinus suzukiProposition118SourceTPlus := by
  have hc := jr1965Section13HatSourceContract
  have hp : ∀ x, 1 < x → 0 ≤ suzukiProposition118SourceTPlus x :=
    fun _ hx => tsum_nonneg (suzukiLayer_one_two_odd_nonneg hx)
  have hb := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub hc
    (s := 3) (by norm_num) le_rfl
  refine ⟨?_, ?_, hp, ?_, ?_, ?_, hb⟩
  · linarith only [hb, hp 3 (by norm_num)]
  · exact fun _ hx => tsum_nonneg (suzukiLayer_one_two_even_nonneg hx)
  · exact fun _ _ hx hxy => suzukiProposition118SourceTMinus_weighted_sub hc hx hxy
  · exact fun _ _ hx hxy => suzukiProposition118SourceTPlus_weighted_sub hc hx hxy
  · intro x hx hx'
    rw [one_sub_suzukiProposition118SourceTMinus_eq_lowerSieveFactorFirstInterval hc hx hx',
      suzukiLowerSieveFactorFirstInterval_eq_log hx hx']
    field_simp [show x ≠ 0 by linarith]

theorem suzuki_lower_margin
    (hA : suzukiLowerSieveAmplitude = 2 * Real.exp Real.eulerMascheroniConstant) :
    (124758111 / 10000000 : ℝ) <
      (2 * Real.exp (-Real.eulerMascheroniConstant) / (9/100)) *
        suzukiContinuousLowerFactor (607/100) :=
  suzuki_delay.normalized_lower hA

end WangSieve

end
end
