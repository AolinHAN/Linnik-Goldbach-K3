import K3.Sieve.LinearSieve
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Range
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.NormNum

/-! # A lower bound for the gain from the second allocation -/

section
/-! Exact lower sum for (A.21). Each cell is rounded down in
units of 10⁻¹². The kernel evaluates a sum of 24384 cells. -/
namespace K3.Pair.Cubes

def polyNat (p d : ℕ) :=
  p*p*(234*d^5+p*(748*d^4+p*(956*d^3+p*(1080*d^2+p*(1180*d+1278*p)))))

def top (i j : ℕ) := 4600*j - (624128-65*i)
def bottom (i j : ℕ) := 4600*j - (624128+1150*i)

def term (i j : ℕ) :=
  let d := 4600*j
  let v := polyNat (top i j) d - polyNat (bottom i j) d
  (1000000000000*230*5000*j*512*v) / (243*4999*(j+1)^2*(511-j)*(512-i)*1000*d^7)

def cell (i j : ℕ) :=
  if 0 < i ∧ 128 ≤ j ∧ i < j then term i j else 0

def rowSum (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => rowSum i j + cell i j

def subtotal : ℕ → ℕ
  | 0 => 0
  | i+1 => subtotal i + rowSum i 256

set_option maxRecDepth 8192 in
set_option maxHeartbeats 64000000 in
theorem subtotal_exact : subtotal 256 = 28002170077 := by decide +kernel

end K3.Pair.Cubes
end

/-! A polynomial minorant for the integral of H(4)-H, keeping
the first six terms of the logarithm series. All coefficients
of the polynomial are terminating decimals. -/
noncomputable section
open Filter Finset MeasureTheory
open scoped Interval
namespace K3.Pair.Cubes

def W (x : ℝ) :=
  0.234*x^2 + 0.748*x^3 + 0.956*x^4 + 1.080*x^5 + 1.180*x^6 + 1.278*x^7

def W' (x : ℝ) :=
  0.468*x + 2.244*x^2 + 3.824*x^3 + 5.400*x^4 + 7.080*x^5 + 8.946*x^6

theorem W_derivative (x : ℝ) : HasDerivAt W (W' x) x := by
  have h (r : ℝ) (k : ℕ) := ((hasDerivAt_id' x).fun_pow k).const_mul r
  unfold W W'
  convert (((((h 0.234 2).fun_add (h 0.748 3)).fun_add (h 0.956 4)).fun_add
    (h 1.080 5)).fun_add (h 1.180 6)).fun_add (h 1.278 7) using 1
  norm_num
  ring

theorem W'_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ W' x := by unfold W';positivity

theorem W_mono {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) : W x ≤ W y := by
  unfold W
  gcongr

theorem log_six {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    t + t^2/2 + t^3/3 + t^4/4 + t^5/5 + t^6/6 ≤ -Real.log (1-t) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg ht] : |t| < 1)
  have he : (∑ n ∈ range 6, t^(n+1)/((n:ℝ)+1)) ≤ -Real.log (1-t) := by
    apply ge_of_tendsto h
    filter_upwards [eventually_ge_atTop (range 6)] with s hs
    exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
  norm_num [sum_range_succ] at he
  exact he

theorem W_log {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    (1-x)*W' x/2 ≤ -Real.log (1-4*x/3) - x*Real.log 3 := by
  have h := log_six (show 0 ≤ 4*x/3 by positivity) (by linarith)
  have h1 : Real.log 3 ≤ 1.099 := by linarith only [Real.log_three_lt_d9]
  rw [W']
  linarith only [h,mul_le_mul_of_nonneg_left h1 hx,hx,
    pow_nonneg hx 2,pow_nonneg hx 3,pow_nonneg hx 4,pow_nonneg hx 5,pow_nonneg hx 6,
    pow_nonneg hx 7]

def deficit (r : ℝ) := capped 4 - capped r

theorem clip_eq {r : ℝ} (ha : 2 ≤ r) (hb : r ≤ 4) : clip r = r :=
  (congrArg (min (4:ℝ)) (max_eq_right ha)).trans (min_eq_right hb)

theorem deficit_W {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    W' x ≤ 4 * deficit (4*(1-x)) := by
  have h4 : 2 ≤ 4*(1-x) := by linarith
  have h5 : 4*(1-x) ≤ 4 := by linarith
  have hp : 0 < 1-x := by linarith
  rw [deficit,capped,capped,clip_eq (by norm_num) le_rfl,clip_eq h4 h5,H0,H0,
    show (4:ℝ)-1=3 by norm_num,show 4*(1-x)-1=3*(1-4*x/3) by ring,
    Real.log_mul (by norm_num) (by linarith)]
  apply le_of_mul_le_mul_left _ hp
  have he : (1-x)*(4*(2*Real.log 3/4 - 2*(Real.log 3+Real.log (1-4*x/3))/(4*(1-x)))) =
      2*(-Real.log (1-4*x/3)-x*Real.log 3) := by
    field_simp
    ring
  rw [he]
  linarith only [W_log hx hx']

theorem deficit_cont (P : LinearProfile) : Continuous deficit := by
  have he : deficit = fun r => capped 4 - P.f (clip r) :=
    funext fun r => by rw [deficit,capped_eq P r]
  rw [he]
  exact continuous_const.sub (P.contf.comp (by unfold clip;fun_prop))

theorem deficit_nonneg (P : LinearProfile) (x : ℝ) : 0 ≤ deficit x := by
  rw [deficit,capped_eq P,capped_eq P,clip_eq (by norm_num) le_rfl]
  exact sub_nonneg.mpr (P.increasing (min_le_left _ _))

theorem deficit_anti (P : LinearProfile) : Antitone deficit := by
  intro x y h
  rw [deficit,deficit,capped_eq P y,capped_eq P x]
  exact sub_le_sub_left (P.increasing (min_le_min le_rfl (max_le_max le_rfl h))) _

end K3.Pair.Cubes
end

/-! Integrating the clipped deficit. The two endpoints may lie
on either side of 4. -/
noncomputable section
open MeasureTheory Filter
open scoped Interval
namespace K3.Pair.Cubes

def arg (r : ℝ) := max 0 (1-r/4)

theorem arg_anti : Antitone arg := by
  intro x y h
  exact max_le_max le_rfl (by linarith)

theorem arg_pos (r : ℝ) : 0 ≤ arg r := le_max_left _ _

theorem arg_le {r : ℝ} (h : 2 ≤ r) : arg r ≤ 1/2 :=
  max_le (by norm_num) (by linarith)

theorem deficit_zero {x : ℝ} (hx : 4 ≤ x) : deficit x = 0 := by
  have he : clip x = 4 := min_eq_left (hx.trans (le_max_right _ _))
  rw [deficit,capped,capped,he,clip_eq (by norm_num) le_rfl,sub_self]

theorem interval_zero {x y : ℝ} (hx : 4 ≤ x) (hy : 4 ≤ y) :
    (∫ r in x..y, deficit r) = 0 := by
  have h : Set.EqOn deficit (fun _ => 0) [[x,y]] :=
    fun r hr => deficit_zero ((le_min hx hy).trans hr.1)
  rw [intervalIntegral.integral_congr h]
  simp

theorem deficit_inside (P : LinearProfile) {x y : ℝ} (hx : 2 ≤ x) (h : x ≤ y) (hy : y ≤ 4) :
    W (1-x/4) - W (1-y/4) ≤ ∫ r in x..y, deficit r := by
  let f (r : ℝ) := W' (1-r/4)/4
  have hf : Continuous f := by unfold f W';fun_prop
  have hi : (∫ r in x..y, f r) = -W (1-y/4) - -W (1-x/4) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun r => -W (1-r/4)) _
      (hf.intervalIntegrable _ _)
    intro r _
    have hd := (((hasDerivAt_id' r).div_const 4).const_sub 1)
    have ht := ((W_derivative _).comp r hd).fun_neg
    convert ht using 1
    · rfl
    · unfold f
      ring
  have hu := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) h (hf.intervalIntegrable _ _)
    ((deficit_cont P).intervalIntegrable _ _) (fun r hr => (div_le_iff₀
      (by norm_num : (0:ℝ)<4)).mpr ((deficit_W (x:=1-r/4)
        (by linarith only [hr.2,hy]) (by linarith only [hr.1,hx])).trans_eq
          (by rw [show 4*(1-(1-r/4))=r by ring,mul_comm])))
  rw [hi] at hu
  linarith only [hu]

theorem deficit_integral (P : LinearProfile) {x y : ℝ} (hx : 2 ≤ x) (h : x ≤ y) :
    W (arg x) - W (arg y) ≤ ∫ r in x..y, deficit r := by
  rcases le_total 4 x with h1|h1
  · rw [interval_zero h1 (h1.trans h),arg,arg,max_eq_left (by linarith : 1-x/4≤0),
      max_eq_left (by linarith : 1-y/4≤0),sub_self]
  rw [arg,max_eq_right (by linarith : 0 ≤ 1-x/4)]
  rcases le_total y 4 with h2|h2
  · rw [arg,max_eq_right (by linarith : 0 ≤ 1-y/4)]
    exact deficit_inside P hx h h2
  · have ht := (deficit_cont P).intervalIntegrable (μ:=MeasureTheory.volume)
    rw [← intervalIntegral.integral_add_adjacent_intervals (ht x 4) (ht 4 y),
      interval_zero le_rfl h2,add_zero,arg,max_eq_left (by linarith : 1-y/4≤0)]
    simpa only [show 1-(4:ℝ)/4=0 by norm_num] using deficit_inside P hx h1 le_rfl

def J (r : ℝ) := ∫ t in r..4, deficit t

theorem J_cont (P : LinearProfile) : Continuous J := by
  have he : J = fun r => -(∫ t in (4:ℝ)..r, deficit t) := by
    funext r
    exact intervalIntegral.integral_symm _ _
  rw [he]
  exact (intervalIntegral.continuous_primitive
    ((deficit_cont P).intervalIntegrable (μ:=MeasureTheory.volume)) 4).neg

theorem J_sub (P : LinearProfile) (x y : ℝ) :
    J x - J y = ∫ r in x..y, deficit r := by
  have h := (deficit_cont P).intervalIntegrable (μ:=MeasureTheory.volume)
  rw [J,J,← intervalIntegral.integral_add_adjacent_intervals (h x y) (h y 4),
    add_sub_cancel_right]

theorem J_anti (P : LinearProfile) : Antitone J := by
  intro x y h
  rw [← sub_nonneg,J_sub P]
  exact intervalIntegral.integral_nonneg h fun r _ => deficit_nonneg P r

theorem J_zero {x : ℝ} (hx : 4 ≤ x) : J x = 0 := interval_zero hx le_rfl

end K3.Pair.Cubes
end

/-! For (A.21) put y = 1 - t/s, z = v/s and w = 1/s.
The w-integral can be evaluated exactly. The change of slope at
the peak determines the exact coefficient in the gain. -/
noncomputable section
open MeasureTheory
open scoped Interval
namespace K3.Pair.Cubes

def pivot : ℝ := 25600/4999
def entryW (y : ℝ) := pivot - 128000*y/114977
def low (y : ℝ) := 53/50 - 13*y/230
def high (y : ℝ) := 53/50 + y

def oldArg (y z w : ℝ) := (0.9998*w-3+y)/(2*z)
def newArg (y z w : ℝ) := min ((0.9998*w-3+2*y)/(2*z)) ((0.94902890625*w-3.8+y)/z)

def spike (y z : ℝ) :=
  ∫ w in entryW y..7.01, capped (newArg y z w) - capped (oldArg y z w)

theorem old_eq (y z w : ℝ) : oldArg y z w = w/(2*z/0.9998) + ((y-3)/(2*z)) := by
  unfold oldArg
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem lower_piece {w z : ℝ} (hz : 0 < z) (hw : w ≤ pivot) (y : ℝ) :
    newArg y z w = w/(z/0.94902890625) + (y-3.8)/z := by
  have hs : (0.94902890625*w-3.8+y)/z ≤ (0.9998*w-3+2*y)/(2*z) := by
    apply (div_le_div_iff₀ hz (by positivity)).mpr
    unfold pivot at hw
    nlinarith only [mul_nonneg (sub_nonneg.mpr hw) hz.le]
  rw [newArg,min_eq_right hs]
  field_simp
  ring

theorem upper_piece {w z : ℝ} (hz : 0 < z) (hw : pivot ≤ w) (y : ℝ) :
    newArg y z w = w/(2*z/0.9998) + (2*y-3)/(2*z) := by
  have hs : (0.9998*w-3+2*y)/(2*z) ≤ (0.94902890625*w-3.8+y)/z := by
    apply (div_le_div_iff₀ (by positivity) hz).mpr
    unfold pivot at hw
    nlinarith only [mul_nonneg (sub_nonneg.mpr hw) hz.le]
  rw [newArg,min_eq_left hs]
  field_simp
  ring

theorem deficit_affine (P : LinearProfile) {a b c : ℝ} (d : ℝ) (hc : 0 < c) :
    (∫ w in a..b, deficit (w/c + d)) = c*(J (a/c + d)-J (b/c + d)) := by
  rw [intervalIntegral.integral_comp_div_add _ hc.ne',J_sub P,smul_eq_mul]

theorem old_integral (P : LinearProfile) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 < z)
    (hz' : z ≤ 1/2) :
    (∫ w in entryW y..7.01, deficit (oldArg y z w)) = 2*z/0.9998*J (low y/z) := by
  simp only [old_eq]
  rw [deficit_affine P _ (by positivity : 0 < 2*z/0.9998)]
  have h : 4 ≤ 7.01/(2*z/0.9998)+(y-3)/(2*z) := by
    field_simp
    linarith
  have he : entryW y/(2*z/0.9998)+(y-3)/(2*z) = low y/z := by
    rw [entryW,pivot,low];field_simp;ring
  rw [J_zero h,he,sub_zero]

theorem new_integral (P : LinearProfile) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 < z)
    (hz' : z ≤ 1/2) :
    (∫ w in entryW y..7.01, deficit (newArg y z w)) =
      (z/0.94902890625) * (J (low y/z)-J (high y/z)) + 2*z/0.9998*J (high y/z) := by
  have hu : entryW y ≤ pivot := sub_le_self _ (by positivity)
  have hv : pivot ≤ 7.01 := by norm_num [pivot]
  have hc : Continuous (fun w => deficit (newArg y z w)) :=
    (deficit_cont P).comp (by unfold newArg;fun_prop)
  have he : (∫ w in entryW y..pivot, deficit (newArg y z w)) =
      ∫ w in entryW y..pivot, deficit (w/(z/0.94902890625)+(y-3.8)/z) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hu]
    exact fun w hw => congrArg _ (lower_piece hz hw.2 y)
  have hf : (∫ w in pivot..7.01, deficit (newArg y z w)) =
      ∫ w in pivot..7.01, deficit (w/(2*z/0.9998)+(2*y-3)/(2*z)) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hv]
    exact fun w hw => congrArg _ (upper_piece hz hw.1 y)
  have h1 : entryW y/(z/0.94902890625)+(y-3.8)/z = low y/z := by
    rw [entryW,pivot,low];field_simp;ring
  have h2 : pivot/(z/0.94902890625)+(y-3.8)/z = high y/z := by
    rw [pivot,high];field_simp;ring
  have h3 : pivot/(2*z/0.9998)+(2*y-3)/(2*z) = high y/z := by
    rw [pivot,high];field_simp;ring
  have h4 : 4 ≤ 7.01/(2*z/0.9998)+(2*y-3)/(2*z) := by
    field_simp
    linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ pivot)
    (hc.intervalIntegrable pivot _),he,hf,deficit_affine P _ (by positivity : 0 < z/0.94902890625),
    deficit_affine P _ (by positivity : 0 < 2*z/0.9998),h1,h2,h3,J_zero h4,sub_zero]

theorem spike_eq (P : LinearProfile) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 < z) (hz' : z ≤ 1/2) :
    spike y z = (230/(243*0.9998))*z*(J (low y/z)-J (high y/z)) := by
  have hc : Continuous (fun w => deficit (newArg y z w)) :=
    (deficit_cont P).comp (by unfold newArg;fun_prop)
  have hd : Continuous (fun w => deficit (oldArg y z w)) :=
    (deficit_cont P).comp (by unfold oldArg;fun_prop)
  have he (w : ℝ) : capped (newArg y z w) - capped (oldArg y z w) =
      deficit (oldArg y z w)-deficit (newArg y z w) := by unfold deficit;ring
  simp only [spike,he]
  rw [intervalIntegral.integral_sub (hd.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    old_integral P hy hz hz',new_integral P hy hz hz']
  ring

end K3.Pair.Cubes
end

/-! A lower sum in the remaining two coordinates. The numerator
is increasing in y and z. The denominator is decreasing in y
and increasing in z on the rectangle in use. -/
noncomputable section
open MeasureTheory Filter
open scoped Interval
namespace K3.Pair.Cubes

def startR (y : ℝ) := max 1 (low y)

def minor (y z : ℝ) :=
  230/(243*0.9998)*z*(W (arg (startR y/z))-W (arg (high y/z)))

def factors (y z : ℝ) := (1-y)*z^2*(1-z)

def density (y z : ℝ) := spike y z / factors y z

variable (P : LinearProfile) {x y u z v : ℝ}

theorem start_le_high (hy : 0 ≤ y) : startR y ≤ high y := by
  rw [startR,low,high]
  exact max_le (by linarith) (by linarith)

theorem minor_nonneg (hy : 0 ≤ y) (hz : 0 < z) : 0 ≤ minor y z := by
  apply mul_nonneg (by positivity)
  exact sub_nonneg.mpr (W_mono (arg_pos _) (arg_anti
    (div_le_div_of_nonneg_right (start_le_high hy) hz.le)))

include P in
theorem minor_le (hy : 0 ≤ y) (hz : 0 < z) (hz' : z ≤ 1/2) :
    minor y z ≤ spike y z := by
  have hs : 2 ≤ startR y/z := (le_div_iff₀ hz).mpr
    ((show 2*z ≤ 1 by linarith).trans (le_max_left _ _))
  have ht := deficit_integral P hs (div_le_div_of_nonneg_right (start_le_high hy) hz.le)
  rw [← J_sub P] at ht
  rw [minor,spike_eq P hy hz hz']
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact ht.trans (sub_le_sub (J_anti P (div_le_div_of_nonneg_right
    (le_max_right _ _) hz.le)) le_rfl)

include P in
theorem spike_integral (hy : 0 ≤ y) (hz : 0 < z) (hz' : z ≤ 1/2) :
    spike y z = (230/(243*0.9998)) * ∫ r in low y..high y, deficit (r/z) := by
  rw [spike_eq P hy hz hz',J_sub P,intervalIntegral.integral_comp_div _ hz.ne',
    smul_eq_mul,mul_assoc]

include P in
theorem spike_mono (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1/2) (hu : 0 < u)
    (huz : u ≤ z) (hz : z ≤ 1/2) : spike x u ≤ spike y z := by
  have hp := hu.trans_le huz
  have h1 : low y ≤ low x := by rw [low,low];linarith
  have h2 : high x ≤ high y := by rw [high,high];linarith
  have h3 : low x ≤ high x := (le_max_right _ _).trans (start_le_high hx)
  have h4 : 0 ≤ low x := by rw [low];linarith
  rw [spike_integral P hx hu (huz.trans hz),spike_integral P (hx.trans hxy) hp hz]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hf (w : ℝ) : Continuous (fun r => deficit (r/w)) :=
    (deficit_cont P).comp (continuous_id.div_const _)
  apply le_trans _ (intervalIntegral.integral_mono_interval h1 h3 h2
    (Eventually.of_forall (fun r => deficit_nonneg P (r/z)))
    ((hf z).intervalIntegrable _ _))
  exact intervalIntegral.integral_mono_on h3 ((hf u).intervalIntegrable _ _)
    ((hf z).intervalIntegrable _ _) fun r hr =>
      deficit_anti P (div_le_div_of_nonneg_left (h4.trans hr.1) hu huz)

theorem factors_pos (hy : y ≤ 1/2) (hz : 0 < z) (hz' : z ≤ 1/2) : 0 < factors y z :=
  mul_pos (mul_pos (by linarith) (by positivity)) (by linarith)

theorem factors_mono (hxy : x ≤ y) (hy : y ≤ 1/2) (hz : 0 < z)
    (hzv : z ≤ v) (hv : v ≤ 1/2) : factors y z ≤ factors x v := by
  have h : z*(1-z) ≤ v*(1-v) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hzv) (show 0 ≤ 1-z-v by linarith)]
  have ht := mul_le_mul hzv h (mul_nonneg hz.le (show 0 ≤ 1-z by linarith)) (hz.le.trans hzv)
  have hs := mul_le_mul (show 1-y ≤ 1-x by linarith only [hxy]) ht
    (mul_nonneg hz.le (mul_nonneg hz.le (by linarith))) (by linarith)
  unfold factors
  linarith only [hs]

include P in
theorem rectangle_point (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1/2)
    (hu : 0 < u) (huz : u ≤ z) (hzv : z ≤ v) (hv : v ≤ 1/2) :
    minor x u / factors x v ≤ density y z := by
  have hp := hu.trans_le huz
  have hz := hzv.trans hv
  have h := (minor_le P hx hu (huz.trans hz)).trans (spike_mono P hx hxy hy hu huz hz)
  exact (div_le_div_of_nonneg_left (minor_nonneg hx hu) (factors_pos hy hp hz)
    (factors_mono hxy hy hp hzv hv)).trans
      (div_le_div_of_nonneg_right h (factors_pos hy hp hz).le)

end K3.Pair.Cubes
end

/-! Uniform integrability and the lower rectangle inequality for
the two-dimensional sum in Appendix A. -/
noncomputable section
open MeasureTheory Filter
open scoped Interval
namespace K3.Pair.Cubes

def clampY (y : ℝ) := min (1/2) (max 0 y)
def clampZ (z : ℝ) := min (1/2) (max (1/4) z)
def regular (y z : ℝ) :=
  (230/(243*0.9998))*clampZ z*(J (low (clampY y)/clampZ z)-J (high (clampY y)/clampZ z)) /
    factors (clampY y) (clampZ z)

def rect (x y u v : ℝ) := ∫ r in x..y, ∫ s in u..v, density r s

variable (P : LinearProfile) {x y u v : ℝ}

theorem clampZ_pos (z : ℝ) : 0 < clampZ z :=
  lt_min (by norm_num) (lt_max_of_lt_left (by norm_num))

include P in
theorem regular_cont : Continuous (Function.uncurry regular) := by
  have hx : Continuous (fun p : ℝ × ℝ => clampY p.1) := by unfold clampY;fun_prop
  have hz : Continuous (fun p : ℝ × ℝ => clampZ p.2) := by unfold clampZ;fun_prop
  have hn (p : ℝ × ℝ) : clampZ p.2 ≠ 0 := (clampZ_pos _).ne'
  have h1 := (J_cont P).comp (Continuous.div
    (show Continuous (fun p : ℝ × ℝ => low (clampY p.1)) by unfold low;fun_prop) hz hn)
  have h2 := (J_cont P).comp (Continuous.div
    (show Continuous (fun p : ℝ × ℝ => high (clampY p.1)) by unfold high;fun_prop) hz hn)
  have h3 : Continuous (fun p : ℝ × ℝ => factors (clampY p.1) (clampZ p.2)) := by
    unfold factors
    fun_prop
  exact ((continuous_const.mul hz).mul (h1.sub h2)).div h3 (fun _ =>
    (factors_pos (min_le_left _ _) (clampZ_pos _) (min_le_left _ _)).ne')

include P in
theorem regular_eq (hx : 0 ≤ x) (hx' : x ≤ 1/2) (hu : 1/4 ≤ u) (hu' : u ≤ 1/2) :
    regular x u = density x u := by
  have he : clampY x=x := by rw [clampY,max_eq_right hx,min_eq_right hx']
  have hf : clampZ u=u := by rw [clampZ,max_eq_right hu,min_eq_right hu']
  rw [regular,he,hf,density,spike_eq P hx (by linarith) hu']

theorem lower_constant {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (h : ∀ t ∈ Set.Icc a b, C ≤ f t) : (b-a)*C ≤ ∫ t in a..b, f t := by
  have ht := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume)
    (f:=fun _ => C) hab (continuous_const.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _) h
  rwa [intervalIntegral.integral_const,smul_eq_mul] at ht

set_option maxHeartbeats 900000 in
include P in
theorem rectangle (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1/2)
    (hu : 1/4 ≤ u) (huv : u ≤ v) (hv : v ≤ 1/2) :
    (y-x)*((v-u)*(minor x u / factors x v)) ≤ rect x y u v := by
  have ht : rect x y u v = ∫ r in x..y, ∫ s in u..v, regular r s := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hxy]
    intro r hr
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le huv]
    exact fun s hs => (regular_eq P (hx.trans hr.1) (hr.2.trans hy)
      (hu.trans hs.1) (hs.2.trans hv)).symm
  rw [ht]
  have hc : Continuous (fun r => ∫ s in u..v, regular r s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ:=MeasureTheory.volume) (regular_cont P) u v
  apply lower_constant hxy hc
  intro r hr
  have hz : Continuous (regular r) := (regular_cont P).uncurry_left r
  apply lower_constant huv hz
  intro s hs
  rw [regular_eq P (hx.trans hr.1) (hr.2.trans hy) (hu.trans hs.1) (hs.2.trans hv)]
  exact rectangle_point P hx hr.1 (hr.2.trans hy) (by linarith) hs.1 hs.2 hv

end K3.Pair.Cubes
end

/-! Clearing the denominators of W and the mesh factors. The
subtractions of exponents above the support are natural-number
subtractions, hence implement the positive part. -/
noncomputable section
open Finset
namespace K3.Pair.Cubes

def grid (i : ℕ) := (i:ℝ)/512

structure Valid (i j : ℕ) : Prop where
  i0 : 0 < i
  i1 : i < 256
  j0 : 128 ≤ j
  j1 : j < 256
  order : i < j

variable {i j : ℕ}

theorem Valid.bounds (h : Valid i j) :
    0 ≤ grid i ∧ grid i ≤ grid (i+1) ∧ grid (i+1) ≤ 1/2 ∧
    1/4 ≤ grid j ∧ grid j ≤ grid (j+1) ∧ grid (j+1) ≤ 1/2 := by
  have ha : (↑(i+1:ℕ):ℝ) ≤ 256 := by exact_mod_cast h.i1
  have hb : (128:ℝ) ≤ j := by exact_mod_cast h.j0
  have hc : (j:ℝ) < 256 := by exact_mod_cast h.j1
  have hd : (↑(j+1:ℕ):ℝ) ≤ 256 := by exact_mod_cast h.j1
  unfold grid
  push_cast at *
  refine ⟨by positivity,?_,?_,?_,?_,?_⟩ <;> linarith

theorem grid_diff (i : ℕ) : grid (i+1)-grid i = 1/512 := by
  rw [grid,grid,Nat.cast_succ]
  ring

theorem poly_scale (p d : ℕ) (hd : 0 < d) :
    (polyNat p d:ℝ) = 1000*(d:ℝ)^7*W ((p:ℝ)/d) := by
  unfold polyNat W
  push_cast
  field_simp
  ring

theorem arg_grid {d b : ℕ} (hd : 0 < d) :
    (↑(d-b):ℝ)/d = max 0 (1-(b:ℝ)/d) := by
  have hp : 0 < (d:ℝ) := by positivity
  rcases le_total b d with h|h
  · rw [Nat.cast_sub h,max_eq_right (sub_nonneg.mpr ((div_le_one hp).mpr
      (Nat.cast_le.mpr h))),sub_div,div_self hp.ne']
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div,max_eq_left (sub_nonpos.mpr
      ((one_le_div hp).mpr (Nat.cast_le.mpr h)))]

theorem top_scale (h : Valid i j) :
    (top i j:ℝ)/↑(4600*j:ℕ) = arg (startR (grid i)/grid j) := by
  have hj : 0 < j := lt_of_lt_of_le (by decide) h.j0
  have hi : 65*i ≤ 624128 := by have := h.i1;omega
  have ht : 1 ≤ low (grid i) := by
    rw [low]; linarith only [h.bounds.2.1,h.bounds.2.2.1]
  rw [top,arg_grid (by positivity),arg,startR,max_eq_right ht,low,grid,grid,Nat.cast_sub hi]
  push_cast
  congr 2
  field_simp
  ring

theorem bottom_scale (h : Valid i j) :
    (bottom i j:ℝ)/↑(4600*j:ℕ) = arg (high (grid i)/grid j) := by
  have hj : 0 < j := lt_of_lt_of_le (by decide) h.j0
  rw [bottom,arg_grid (by positivity),arg,high,grid,grid]
  push_cast
  congr 2
  field_simp
  ring

def scaled (i j : ℕ) := 1000*(↑(4600*j:ℕ):ℝ)^7*
    (W (arg (startR (grid i)/grid j)) - W (arg (high (grid i)/grid j)))

theorem diff_scale (h : Valid i j) :
    ((↑(polyNat (top i j) (4600*j) - polyNat (bottom i j) (4600*j)):ℝ)) = scaled i j := by
  have hj : 0 < j := lt_of_lt_of_le (by decide) h.j0
  have hd : 0 < 4600*j := by positivity
  have hv : 0 < grid j := by unfold grid;positivity
  have ht : (polyNat (bottom i j) (4600*j):ℝ) ≤ polyNat (top i j) (4600*j) := by
    rw [poly_scale _ _ hd,poly_scale _ _ hd,top_scale h,bottom_scale h]
    exact mul_le_mul_of_nonneg_left (W_mono (arg_pos _) (arg_anti
      (div_le_div_of_nonneg_right (start_le_high h.bounds.1) hv.le))) (by positivity)
  rw [Nat.cast_sub (Nat.cast_le.mp ht),poly_scale _ _ hd,poly_scale _ _ hd,top_scale h,
    bottom_scale h,scaled,mul_sub]

end K3.Pair.Cubes
end

/-! The lower bound for the second choice of level in Appendix A.
The arithmetic in subtotal_exact is performed by the kernel. -/
noncomputable section
open Finset
namespace K3.Pair.Cubes

def contribution (i j : ℕ) :=
  if 0 < i ∧ 128 ≤ j ∧ i < j then rect (grid i) (grid (i+1)) (grid j) (grid (j+1)) else 0

def gain := ∑ i ∈ range 256, ∑ j ∈ range 256, contribution i j

variable {i j : ℕ}

theorem floor_div (a b : ℕ) (hb : 0 < b) :
    ((↑(a/b):ℝ)) ≤ (a:ℝ)/b := by
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self _ _

theorem term_bound (h : Valid i j) :
    (term i j:ℝ)/1000000000000 ≤
      (1/512)*((1/512)*(minor (grid i) (grid j) / factors (grid i) (grid (j+1)))) := by
  have h1 := h.i1
  have h2 := h.j0
  have h3 := h.j1
  have hj : 0 < j := by omega
  have hp : 0 < 511-j := by omega
  have hq : 0 < 512-i := by omega
  have h4 : (j:ℝ) < 511 := by exact_mod_cast (show j<511 by omega)
  have h5 : (i:ℝ) < 512 := by exact_mod_cast (show i<512 by omega)
  unfold term
  apply (div_le_div_of_nonneg_right (floor_div _ _ (by positivity)) (by norm_num :
    (0:ℝ) ≤ 1000000000000)).trans
  apply le_of_eq
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,diff_scale h,Nat.cast_one,
    Nat.cast_sub (by omega : j ≤ 511),Nat.cast_sub (by omega : i ≤ 512)]
  unfold scaled minor factors grid
  push_cast
  have h6 : (511:ℝ)-j ≠ 0 := by linarith
  have h7 : (512:ℝ)-i ≠ 0 := by linarith
  rw [show 1-((j:ℝ)+1)/512=(511-j)/512 by ring,show 1-(i:ℝ)/512=(512-i)/512 by ring]
  field_simp [h6,h7]
  ring

theorem cell_bound (P : LinearProfile) (hi : i < 256) (hj : j < 256) :
    (cell i j:ℝ)/1000000000000 ≤ contribution i j := by
  rw [cell,contribution]
  split
  next ht =>
    have h : Valid i j := ⟨ht.1,hi,ht.2.1,hj,ht.2.2⟩
    obtain ⟨hx,hxy,hy,hu,huv,hv⟩ := h.bounds
    have he := rectangle P hx hxy hy hu huv hv
    rw [grid_diff,grid_diff] at he
    exact (term_bound h).trans he
  next => simp

theorem rows_exact (i j : ℕ) : ∑ k ∈ range j, (cell i k:ℝ) = (rowSum i j:ℝ) := by
  induction j with
  | zero => simp [rowSum]
  | succ j ih => rw [sum_range_succ,ih,rowSum,Nat.cast_add]

theorem sum_exact (m : ℕ) : ∑ i ∈ range m, (rowSum i 256:ℝ) = (subtotal m:ℝ) := by
  induction m with
  | zero => simp [subtotal]
  | succ m ih => rw [sum_range_succ,ih,subtotal,Nat.cast_add]

theorem gain_lower (P : LinearProfile) : 0.028002170077 ≤ gain := by
  have he := sum_le_sum (s:=range 256) fun i hi => sum_le_sum (s:=range 256)
    fun j hj => cell_bound P (mem_range.mp hi) (mem_range.mp hj)
  simp only [← sum_div,rows_exact,sum_exact,subtotal_exact] at he
  exact le_trans (by norm_num : (0.028002170077:ℝ) ≤ (↑(28002170077:ℕ):ℝ)/1000000000000) he

end K3.Pair.Cubes
end

/-! Relation of the transformed rectangles to the ordered prime
exponents of (A.13). Their interiors are disjoint. The factors
of w in the Jacobian and the denominator cancel. -/
noncomputable section
open Finset
namespace K3.Pair.Cubes

def T (y w : ℝ) := (1-y)/w
def U (z w : ℝ) := (1-z)/w
def V (z w : ℝ) := z/w

structure Region (y z w : ℝ) : Prop where
  ylo : 1/512 ≤ y
  yhi : y ≤ 1/2
  zlo : 1/4 ≤ z
  zhi : z < 1/2
  diag : y < z
  wlo : entryW y ≤ w
  whi : w ≤ 7.01

variable {i j : ℕ} {y z w : ℝ}

theorem Valid.region (h : Valid i j) (hy : y ∈ Set.Ioo (grid i) (grid (i+1)))
    (hz : z ∈ Set.Ioo (grid j) (grid (j+1))) (hw : w ∈ Set.Icc (entryW y) 7.01) :
    Region y z w := by
  have h1 : (1:ℝ) ≤ i := by exact_mod_cast h.i0
  have h2 : (↑(i+1:ℕ):ℝ) ≤ 256 := by exact_mod_cast h.i1
  have h3 : (↑(i+1:ℕ):ℝ) ≤ j := by exact_mod_cast h.order
  obtain ⟨_,_,_,h4,_,h5⟩ := h.bounds
  refine ⟨?_,?_,h4.trans hz.1.le,hz.2.trans_le h5,?_,hw.1,hw.2⟩
  · exact (div_le_div_of_nonneg_right h1 (by norm_num : (0:ℝ) ≤ 512)).trans hy.1.le
  · exact hy.2.le.trans ((div_le_div_of_nonneg_right h2
      (by norm_num : (0:ℝ) ≤ 512)).trans (by norm_num))
  · exact hy.2.trans_le ((div_le_div_of_nonneg_right h3
      (by norm_num : (0:ℝ) ≤ 512)).trans hz.1.le)

theorem Region.wpos (h : Region y z w) : 0 < w := by
  have hw := h.wlo
  unfold entryW pivot at hw
  linarith only [h.yhi,hw]

theorem Region.zpos (h : Region y z w) : 0 < z := by linarith only [h.zlo]

theorem UV (_hw : 0 < w) (z : ℝ) : U z w + V z w = 1/w := by
  unfold U V;rw [← add_div,sub_add_cancel]

theorem Region.upper (h : Region y z w) : T y w < endPoint := by
  have hw := h.wlo
  unfold entryW pivot at hw
  rw [T,div_lt_iff₀ h.wpos,endPoint]
  linarith only [hw,h.ylo]

theorem Region.box (h : Region y z w) : Box (T y w) (U z w) (V z w) := by
  refine ⟨div_pos h.zpos h.wpos,div_lt_div_of_pos_right ?_ h.wpos,
    div_lt_div_of_pos_right ?_ h.wpos,h.upper⟩
  · linarith only [h.zhi]
  · linarith only [h.diag]

theorem Region.ranges (h : Region y z w) :
    0.14 < U z w + V z w ∧ U z w + V z w < 0.2191 ∧ 0.035 < V z w := by
  have hw := h.wlo
  unfold entryW pivot at hw
  rw [UV h.wpos,lt_div_iff₀ h.wpos,div_lt_iff₀ h.wpos,V,lt_div_iff₀ h.wpos]
  refine ⟨?_,?_,?_⟩ <;> linarith only [h.zlo,h.whi,h.yhi,hw]

theorem Region.available (h : Region y z w) :
    eligible (T y w) (U z w) (V z w) := ⟨h.upper,h.ranges⟩

theorem Region.base_arg (h : Region y z w) :
    (cutLevel (T y w)-T y w-U z w-V z w)/V z w = oldArg y z w := by
  have hw := h.wpos
  have hz := h.zpos
  rw [first_formula h.upper,T,U,V,oldArg]
  field_simp
  ring

theorem Region.alt_arg (h : Region y z w) :
    (cutLevel (U z w+V z w)-T y w-U z w-V z w)/V z w = newArg y z w := by
  have hw := h.wpos
  have hz := h.zpos
  have hv : 0 < V z w := h.box.bottom
  rw [UV hw,cutLevel,← min_sub_sub_right,← min_sub_sub_right,← min_sub_sub_right,
    ← min_div_div_right hv.le,newArg]
  congr 1 <;> unfold T U V <;> field_simp <;> ring

theorem Region.order (h : Region y z w) : oldArg y z w ≤ newArg y z w := by
  have hz := h.zpos
  have hw := h.wlo
  unfold entryW pivot at hw
  rw [newArg,oldArg,le_min_iff]
  constructor
  · exact div_le_div_of_nonneg_right (by linarith only [h.ylo]) (by positivity)
  · rw [div_le_div_iff₀ (by positivity) hz]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hw) hz.le]

theorem Region.gain (P : LinearProfile) (h : Region y z w)
    :
    capped (newArg y z w)-capped (oldArg y z w) ≤
      P.f ((level (T y w) (U z w) (V z w)-T y w-U z w-V z w)/V z w) -
      P.f ((cutLevel (T y w)-T y w-U z w-V z w)/V z w) := by
  apply (clipped_gain P h.order).trans
  rw [← h.base_arg,← h.alt_arg,level,ite_eq_left h.available]
  gcongr
  apply P.increasing
  exact div_le_div_of_nonneg_right (by gcongr;exact le_max_right _ _) h.box.bottom.le

theorem Region.jacobian (h : Region y z w) :
    1/w^4 / (T y w*U z w*V z w^2) = 1/factors y z := by
  unfold T U V factors
  have hw := h.wpos
  field_simp

end K3.Pair.Cubes
end
