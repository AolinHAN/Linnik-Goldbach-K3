import AnalyticNumberTheory.SieveMethods.LinearSieveMonotonicity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The linear sieve functions and the first allocation -/

/-! The numerical lower bound for exp(-γ) used in (A.20). The
correction 1/(2n+1) allows us to stop the harmonic sum at 128. -/
noncomputable section
open Filter
open scoped Topology
namespace K3.Pair

def corrected (n : ℕ) := (harmonic n:ℝ) - Real.log n - 1/(2*n+1:ℝ)

theorem corrected_step {n : ℕ} (hn : 0 < n) : corrected (n+1) ≤ corrected n := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have he := Real.lt_log_one_add_of_pos (show 0 < 1/(n:ℝ) by positivity)
  have hs : (1:ℝ) + 1/(n:ℝ) = ((n:ℝ)+1)/n := by field_simp
  have ht : 2*(1/(n:ℝ))/(1/n+2) = 2/(2*(n:ℝ)+1) := by field_simp;ring
  rw [ht,hs,Real.log_div (by positivity) hp.ne'] at he
  have h : ((n:ℝ)+1)⁻¹ + 1/(2*n+1:ℝ) - 1/(2*((n:ℝ)+1)+1) ≤ 2/(2*n+1:ℝ) := by
    field_simp
    linarith
  simp only [corrected,harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,
    Rat.cast_one,Nat.cast_succ]
  linarith only [h,he]

theorem euler_corrected : Real.eulerMascheroniConstant ≤ corrected 128 := by
  have hu : Tendsto (fun n : ℕ => (2:ℝ)*n+1) atTop atTop :=
    tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) (fun n => by linarith [Nat.cast_nonneg (α:=ℝ) n])
      tendsto_natCast_atTop_atTop
  have hv : Tendsto corrected atTop (𝓝 Real.eulerMascheroniConstant) := by
    unfold corrected
    simpa only [sub_zero] using Real.tendsto_harmonic_sub_log.sub
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hu)
  apply le_of_tendsto hv
  filter_upwards [eventually_ge_atTop 128] with n hn
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (corrected_step (by omega)).trans ih

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem harmonic_128 : (harmonic 128:ℝ) ≤ 5.4331471 := by norm_num

theorem euler_upper : Real.eulerMascheroniConstant < 0.57723 := by
  have ht : Real.log 128 = 7*Real.log 2 := by
    rw [show (128:ℝ) = 2^7 by norm_num,Real.log_pow];norm_num
  apply euler_corrected.trans_lt
  rw [corrected]
  have h : (↑(128:ℕ):ℝ) = 128 := by norm_num
  rw [h,ht]
  linarith only [harmonic_128,Real.log_two_gt_d9]

def eulerFactor := Real.exp (-Real.eulerMascheroniConstant)

theorem euler_lower : 0.56145 < eulerFactor := by
  have h : (1.1229:ℝ) < Real.exp 0.115917 := by
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 6)
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
    norm_num
  have ht : (0.115917:ℝ) < Real.log 2 + -Real.eulerMascheroniConstant := by
    linarith only [euler_upper,Real.log_two_gt_d9]
  have hu := h.trans (Real.exp_lt_exp.mpr ht)
  rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)] at hu
  unfold eulerFactor
  linarith only [hu]

end K3.Pair
end

section
/-! The exponents in (A.1) and (A.13). Every numerical comparison
below is between rationals. The two choices of the distinguished
factor give different inequalities for the two greedy insertions. -/
namespace K3.Pair

noncomputable section
def endPoint : ℝ := 0.1952734375
def cutLevel (l : ℝ) := min ((0.9998+l)/2) (0.94902890625-1.8*l)
def eligible (t u v : ℝ) : Prop :=
  t < endPoint ∧ 0.14 < u+v ∧ u+v < 0.2191 ∧ 0.035 < v

open scoped Classical in
def level (t u v : ℝ) :=
  if eligible t u v then max (cutLevel t) (cutLevel (u+v)) else cutLevel t

theorem break_left {l : ℝ} (hl : l ≤ endPoint) : cutLevel l = (0.9998+l)/2 := by
  unfold endPoint at hl
  exact min_eq_left (by linarith)

theorem level_first (l : ℝ) : 2*cutLevel l-l ≤ 0.9998 := by
  linarith only [show cutLevel l ≤ (0.9998+l)/2 from min_le_left _ _]

theorem level_second (l : ℝ) : cutLevel l+1.8*l ≤ 0.94902890625 := by
  linarith only [show cutLevel l ≤ 0.94902890625-1.8*l from min_le_right _ _]

theorem level_max (l : ℝ) : cutLevel l ≤ 0.59753671875 := by
  linarith only [level_first l,level_second l]

structure Box (t u v : ℝ) : Prop where
  bottom : 0 < v
  order1 : v < u
  order2 : u < t
  top : t < endPoint

theorem first_formula {t : ℝ} (ht : t < endPoint) : cutLevel t = (0.9998+t)/2 :=
  break_left ht.le

theorem case_one {t u v : ℝ} (h : Box t u v)
    (hf : 2*v < cutLevel t-t-u-v) :
    0.40 < cutLevel t-t ∧ 2*u < cutLevel t-t ∧ 2*v < cutLevel t-t-u := by
  have ht := h.top
  rw [first_formula ht] at hf ⊢
  unfold endPoint at ht
  refine ⟨?_,?_,?_⟩ <;> linarith only [ht,h.order2,h.bottom,hf]

theorem case_two {t u v : ℝ} (h : Box t u v) (he : eligible t u v)
    (hf : cutLevel t < cutLevel (u+v)) :
    0.335 < cutLevel (u+v)-(u+v) ∧ 2*t < cutLevel (u+v)-(u+v) := by
  rw [first_formula h.top] at hf
  constructor
  · rw [lt_sub_iff_add_lt,cutLevel,lt_min_iff]
    constructor <;> linarith only [he.2.2.1]
  · have hx : cutLevel (u+v) ≤ 0.94902890625-1.8*(u+v) := min_le_right _ _
    linarith only [hf,show t < 0.1952734375 from he.1,hx]

theorem choose_level {t u v : ℝ} (h : Box t u v)
    (hf : 2*v < level t u v-t-u-v) :
    (level t u v = cutLevel t ∧ 0.40 < cutLevel t-t ∧
      2*u < cutLevel t-t ∧ 2*v < cutLevel t-t-u) ∨
    (level t u v = cutLevel (u+v) ∧ 0.335 < cutLevel (u+v)-(u+v) ∧
      2*t < cutLevel (u+v)-(u+v)) := by
  by_cases hb : level t u v = cutLevel t
  · exact Or.inl ⟨hb,case_one h (hb ▸ hf)⟩
  unfold level at hb ⊢
  split
  next he =>
    have h' : cutLevel t < cutLevel (u+v) :=
      lt_of_not_ge fun hn => hb ((ite_eq_left he).trans (max_eq_left hn))
    exact Or.inr ⟨max_eq_right h'.le,case_two h he h'⟩
  next he => exact (hb (ite_eq_right he)).elim

end
end K3.Pair
end

/-! The normalization in this file includes exp(-γ) in both
linear sieve functions. In particular s F(s)=2 up to s=3.
All integrations below have a positive lower endpoint. -/
noncomputable section
open MeasureTheory
open scoped Interval
namespace K3.Pair

structure LinearProfile where
  F : ℝ → ℝ
  f : ℝ → ℝ
  contF : Continuous F
  contf : Continuous f
  upper : ∀ x : ℝ, 1 < x → eulerFactor ≤ F x
  lower : ∀ x : ℝ, f x ≤ eulerFactor
  increasing : Monotone f
  firstF : ∀ x : ℝ, 1 ≤ x → x ≤ 3 → x*F x=2
  firstf : ∀ x : ℝ, x ≤ 2 → f x=0
  dF : ∀ x : ℝ, 1 < x → HasDerivAt (fun r => r*F r) (f (x-1)) x
  df : ∀ x : ℝ, 2 < x → HasDerivAt (fun r => r*f r) (F (x-1)) x

namespace LinearProfile

variable (P : LinearProfile)

def gapF (x : ℝ) := P.F x-eulerFactor
def gapf (x : ℝ) := eulerFactor-P.f x

theorem gapF_cont : Continuous P.gapF := P.contF.sub continuous_const
theorem gapf_cont : Continuous P.gapf := continuous_const.sub P.contf

theorem derivative_F (x : ℝ) (hx : 1 < x) :
    HasDerivAt (fun r => r * P.gapF r) (-P.gapf (x-1)) x := by
  simp only [gapF,gapf,mul_sub,neg_sub]
  simpa only [one_mul] using (P.dF _ hx).fun_sub ((hasDerivAt_id' x).mul_const eulerFactor)

theorem derivative_f (x : ℝ) (hx : 2 < x) :
    HasDerivAt (fun r => r * P.gapf r) (-P.gapF (x-1)) x := by
  simp only [gapF,gapf,mul_sub,neg_sub]
  simpa only [one_mul] using ((hasDerivAt_id' x).mul_const eulerFactor).fun_sub (P.df _ hx)

end LinearProfile

theorem param_fraction {x : ℝ} (hx : 0 < x) (A c : ℝ) :
    HasDerivAt (fun r => A/r+c) (-(A/x^2)) x := by
  have h : HasDerivAt (fun r => A/r) ((0*x-A*1)/x^2) x :=
    (hasDerivAt_const x A).div (hasDerivAt_id' x) hx.ne'
  simpa only [zero_mul,zero_sub,mul_one,neg_div] using h.add_const c

theorem transformed_primitive {K G : ℝ → ℝ} (hg : Continuous G) {a b A c : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hA : 0 < A)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt K (-G (A/x+c-1)) (A/x+c)) :
    (∫ x in a..b, G (A/x+c-1)/x^2) = K (A/b+c)/A - K (A/a+c)/A := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x => K (A/x+c)/A) ?_ ?_
  · rw [Set.uIcc_of_le hab]
    intro x hx
    have hp := ha.trans_le hx.1
    have h := ((hd x hx).comp x (param_fraction hp A c)).div_const A
    convert h using 1
    · rfl
    · field_simp
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    have hne (x : ℝ) (hx : x ∈ Set.Icc a b) : x ≠ 0 := (ha.trans_le hx.1).ne'
    exact (hg.comp_continuousOn (((continuousOn_const.div continuousOn_id hne).add
      continuousOn_const).sub continuousOn_const)).div (continuousOn_id.pow 2)
        (fun x hx => pow_ne_zero _ (hne x hx))

theorem transformed_le {F G : ℝ → ℝ} (hg : Continuous G) {a b A r : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hA : 0 < A) (hb : r < A/b)
    (hf : ∀ x : ℝ, r < x → 0 ≤ F x)
    (hd : ∀ x : ℝ, r < x → HasDerivAt (fun y => y*F y) (-G (x-1)) x) :
    (∫ x in a..b, G (A/x-1)/x^2) ≤ F (A/b)/b := by
  have hp := ha.trans_le hab
  have ht (x : ℝ) (hx : x ∈ Set.Icc a b) : r < A/x :=
    hb.trans_le (div_le_div_of_nonneg_left hA.le (ha.trans_le hx.1) hx.2)
  have he := transformed_primitive (K:=fun y => y*F y) (c:=0) hg ha hab hA
    (fun x hx => by rw [add_zero];exact hd _ (ht x hx))
  simp only [add_zero] at he
  rw [he]
  have hu := hf _ (ht a ⟨le_rfl,hab⟩)
  apply (sub_le_self _ (div_nonneg (mul_nonneg (by positivity) hu) hA.le)).trans
  exact le_of_eq (by field_simp)

end K3.Pair
end

/-! Integrability for the successive integrations in (A.18).
All denominators on the domain are at least the lower limit a.
We extend the integrands continuously before varying an endpoint. -/
noncomputable section
open MeasureTheory
open scoped Interval
namespace K3.Pair

def balance (t : ℝ) := (0.9998-t)/2

def inside (g : ℝ → ℝ) (a t u : ℝ) :=
  ∫ v in a..u, g ((balance t-u)/v-1) / v^2

def middle (g : ℝ → ℝ) (a t : ℝ) :=
  ∫ u in a..t, inside g a t u / u

def outer (g : ℝ → ℝ) (a : ℝ) :=
  ∫ t in a..endPoint, middle g a t / t

def safer (g : ℝ → ℝ) (a : ℝ) (p : ℝ × ℝ) (v : ℝ) :=
  g ((balance p.1-p.2)/max a v-1) / (max a v)^2

def safeInside (g : ℝ → ℝ) (a t u : ℝ) := ∫ v in a..u, safer g a (t,u) v

def safeMiddle (g : ℝ → ℝ) (a t : ℝ) :=
  ∫ u in a..t, safeInside g a t u / max a u

variable {a b : ℝ} {g : ℝ → ℝ}

theorem safer_cont (ha : 0 < a) (hg : Continuous g) :
    Continuous (Function.uncurry (safer g a)) := by
  have he (x : (ℝ × ℝ) × ℝ) : max a x.2 ≠ 0 := (ha.trans_le (le_max_left _ _)).ne'
  unfold Function.uncurry safer balance
  apply Continuous.div _ (by fun_prop) (fun x => pow_ne_zero _ (he x))
  apply hg.comp
  exact (Continuous.div (by fun_prop) (by fun_prop) he).sub continuous_const

theorem safeInside_cont (ha : 0 < a) (hg : Continuous g) :
    Continuous (Function.uncurry (safeInside g a)) := by
  have he := intervalIntegral.continuous_parametric_primitive_of_continuous
    (a₀:=a) (μ:=MeasureTheory.volume) (safer_cont ha hg)
  have hh := he.comp (show Continuous (fun p : ℝ × ℝ => (p,p.2)) by fun_prop)
  unfold Function.uncurry safeInside
  simpa only [Function.comp_def] using hh

theorem safeMiddle_cont (ha : 0 < a) (hg : Continuous g) :
    Continuous (safeMiddle g a) := by
  let f (t u : ℝ) := safeInside g a t u / max a u
  have hc : Continuous (Function.uncurry f) := (safeInside_cont ha hg).div
    (show Continuous (fun p : ℝ × ℝ => max a p.2) by fun_prop)
    (fun _ => (ha.trans_le (le_max_left _ _)).ne')
  have he := intervalIntegral.continuous_parametric_primitive_of_continuous
    (a₀:=a) (μ:=MeasureTheory.volume) hc
  have ht := he.comp (show Continuous (fun t : ℝ => (t,t)) by fun_prop)
  unfold safeMiddle
  simpa only [Function.comp_def,f] using ht

theorem inside_eq {t u : ℝ} (h : a ≤ u) :
    inside g a t u = safeInside g a t u := by
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le h]
  exact fun v hv => by rw [safer,max_eq_right hv.1]

theorem middle_eq {t : ℝ} (h : a ≤ t) : middle g a t = safeMiddle g a t := by
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le h]
  exact fun u hu => by dsimp;rw [inside_eq hu.1,max_eq_right hu.1]

theorem inside_cont (ha : 0 < a) (hg : Continuous g) (hab : a ≤ b) (t : ℝ) :
    ContinuousOn (fun u => inside g a t u/u) [[a,b]] := by
  rw [Set.uIcc_of_le hab]
  have h : Continuous (fun u => safeInside g a t u) := by
    simpa only [Function.uncurry, Function.comp_def] using
      (safeInside_cont ha hg).comp (show Continuous (fun u : ℝ => (t,u)) by fun_prop)
  apply (h.continuousOn.div continuousOn_id (fun _ (hx : _ ∈ Set.Icc a b) => (ha.trans_le hx.1).ne')).congr
  exact fun x hx => by rw [inside_eq hx.1];rfl

theorem middle_cont (ha : 0 < a) (hg : Continuous g) (hab : a ≤ b) :
    ContinuousOn (fun t => middle g a t/t) [[a,b]] := by
  rw [Set.uIcc_of_le hab]
  apply ((safeMiddle_cont ha hg).continuousOn.div continuousOn_id
    (fun _ (hx : _ ∈ Set.Icc a b) => (ha.trans_le hx.1).ne')).congr
  exact fun x hx => by rw [middle_eq hx.1];rfl

theorem quotient_cont (ha : 0 < a) (hg : Continuous g) (hab : a ≤ b) (A c : ℝ) :
    ContinuousOn (fun x => g (A/x+c)/x^2) [[a,b]] := by
  rw [Set.uIcc_of_le hab]
  have hne (x : ℝ) (hx : x ∈ Set.Icc a b) : x ≠ 0 := (ha.trans_le hx.1).ne'
  exact (hg.comp_continuousOn ((continuousOn_const.div continuousOn_id hne).add
    continuousOn_const)).div (continuousOn_id.pow 2) (fun x hx => pow_ne_zero _ (hne x hx))

end K3.Pair
end

/-! Estimate the baseline defect before the lower endpoint goes
to zero. Each discarded boundary term has a known sign. -/
noncomputable section
open MeasureTheory
open scoped Interval
namespace K3.Pair

def startValue := (0.9998+endPoint)/(2*endPoint)

theorem start_exact : startValue = 3+3/50 := by norm_num [startValue,endPoint]

theorem ratio_room {t : ℝ} (ht : 0 < t) (ht' : t ≤ endPoint) : 2 < balance t / t := by
  rw [lt_div_iff₀ ht,balance]
  unfold endPoint at ht'
  linarith

theorem balance_pos {t : ℝ} (ht : t ≤ endPoint) : 0 < balance t := by
  unfold endPoint at ht
  unfold balance
  linarith

variable (P : LinearProfile) {a t u : ℝ}

theorem inside_defect (ha : 0 < a) (hu : a ≤ u) (hut : u ≤ t) (ht : t ≤ endPoint) :
    inside P.gapf a t u ≤ P.gapF (balance t/u-1)/u := by
  have hp := ha.trans_le hu
  have h1 := (ratio_room (hp.trans_le hut) ht).trans_le
    (div_le_div_of_nonneg_left (balance_pos ht).le hp hut)
  have h2 : 1 < (balance t-u)/u := by rw [sub_div,div_self hp.ne'];linarith
  have h3 : 0 < balance t-u := (div_pos_iff_of_pos_right hp).mp (zero_lt_one.trans h2)
  have he := transformed_le (F:=P.gapF) P.gapf_cont ha hu h3 h2
    (fun _ h => sub_nonneg.mpr (P.upper _ h)) P.derivative_F
  rw [sub_div,div_self hp.ne'] at he
  exact he

theorem middle_defect (ha : 0 < a) (hat : a ≤ t) (ht : t ≤ endPoint) :
    middle P.gapf a t ≤ P.gapf (balance t/t)/t := by
  have h1 := transformed_le (F:=P.gapf) P.gapF_cont ha hat (balance_pos ht)
    (ratio_room (ha.trans_le hat) ht) (fun _ _ => sub_nonneg.mpr (P.lower _)) P.derivative_f
  apply le_trans _ h1
  have hc := quotient_cont ha P.gapF_cont hat (balance t) (-1)
  simp only [← sub_eq_add_neg] at hc
  apply intervalIntegral.integral_mono_on hat (inside_cont ha P.gapf_cont hat t).intervalIntegrable
    hc.intervalIntegrable
  intro u hu
  rw [sq,← div_div]
  exact div_le_div_of_nonneg_right (inside_defect P ha hu.1 hu.2 ht) (ha.le.trans hu.1)

theorem outer_defect (ha : 0 < a) (ha' : a ≤ endPoint) :
    outer P.gapf a ≤ (2/0.9998) * (startValue * P.gapF startValue) := by
  have hd (x : ℝ) (hx : x ∈ Set.Icc a endPoint) : 1 < (0.9998/2:ℝ)/x+1/2 := by
    have ht := ratio_room (ha.trans_le hx.1) hx.2
    have h : balance x / x = (0.9998/2:ℝ)/x-1/2 := by
      have hp := ha.trans_le hx.1
      rw [balance];field_simp
    linarith
  have he := transformed_primitive (K:=fun r => r*P.gapF r) (A:=0.9998/2) (c:=1/2)
    P.gapf_cont ha ha' (by norm_num) (fun x hx => P.derivative_F _ (hd x hx))
  have hs : (0.9998/2:ℝ)/endPoint+1/2 = startValue := by norm_num [startValue,endPoint]
  rw [hs] at he
  have hz : 0 ≤ ((0.9998/2:ℝ)/a+1/2)*P.gapF ((0.9998/2)/a+1/2)/(0.9998/2) := by
    apply div_nonneg _ (by norm_num)
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (P.upper _ (hd a ⟨le_rfl,ha'⟩)))
  apply le_trans _ ((le_of_eq he).trans ((sub_le_self _ hz).trans_eq (by ring)))
  have hc := quotient_cont ha P.gapf_cont ha' (0.9998/2) (1/2-1)
  simp only [sub_eq_add_neg,← add_assoc] at hc ⊢
  apply intervalIntegral.integral_mono_on ha'
    (middle_cont ha P.gapf_cont ha').intervalIntegrable hc.intervalIntegrable
  intro t ht
  have hp := ha.trans_le ht.1
  have ht' : (0.9998/2:ℝ)/t+1/2+ -1 = balance t/t := by
    rw [balance];field_simp;ring
  rw [ht',sq,← div_div]
  exact div_le_div_of_nonneg_right (middle_defect P ha ht.1 ht.2) hp.le

end K3.Pair
end

/-! The explicit lower function for 2 ≤ x ≤ 4 and an upper
bound at the point (1+c)/(2c). -/
noncomputable section
open MeasureTheory
open scoped Interval
namespace K3.Pair

def H0 (s : ℝ) := 2*Real.log (s-1)/s
def clip (s : ℝ) := min 4 (max 2 s)
def capped (s : ℝ) := H0 (clip s)

variable (P : LinearProfile)

theorem f_formula {x : ℝ} (hx : 2 ≤ x) (hx' : x ≤ 4) : P.f x = H0 x := by
  have hcont : ContinuousOn (fun s => 2/(s-1)) [[2,x]] := by
    rw [Set.uIcc_of_le hx]
    exact continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      (fun s hs => by change s-1 ≠ 0;linarith only [hs.1])
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f:=fun s => s*P.f s)
    hx (continuous_id.mul P.contf).continuousOn (f':=fun s => 2/(s-1))
    (fun s hs => by
      have h : P.F (s-1) = 2/(s-1) := (eq_div_iff (by linarith only [hs.1] : s-1≠0)).mpr
        (by rw [mul_comm];exact P.firstF _ (by linarith only [hs.1]) (by linarith only [hs.2,hx']))
      rw [← h]
      exact P.df _ hs.1) hcont.intervalIntegrable
  have hg : (∫ s in (2:ℝ)..x, 2/(s-1)) =
      2*Real.log (x-1) - 2*Real.log (2-1) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun s => 2*Real.log (s-1)) ?_
      hcont.intervalIntegrable
    rw [Set.uIcc_of_le hx]
    intro s hs
    have h : s-1 ≠ 0 := by linarith only [hs.1]
    simpa only [mul_one_div] using (((hasDerivAt_id' s).sub_const (1:ℝ)).log h).const_mul 2
  rw [hg,P.firstf _ le_rfl,mul_zero,sub_zero] at hf
  rw [H0,eq_div_iff (by linarith : x ≠ 0),mul_comm]
  simpa [show (2:ℝ)-1=1 by norm_num] using hf.symm

theorem capped_eq (x : ℝ) : capped x = P.f (clip x) := by
  have h1 : 2 ≤ clip x := le_min (by norm_num) (le_max_left _ _)
  exact (f_formula P h1 (min_le_left _ _)).symm

theorem clipped_gain {x y : ℝ} (h : x ≤ y) :
    capped y-capped x ≤ P.f y-P.f x := by
  rw [capped_eq P,capped_eq P]
  rcases le_total x 4 with h1|h1
  · have ht : P.f x ≤ P.f (clip x) := P.increasing (le_min h1 (le_max_right _ _))
    have hu : P.f (clip y) ≤ P.f y := by
      rcases le_total 2 y with h2|h2
      · exact P.increasing ((min_le_right _ _).trans_eq (max_eq_right h2))
      · rw [P.firstf y h2,P.firstf (clip y) ((min_le_right _ _).trans_eq (max_eq_left h2))]
    linarith only [ht,hu]
  · have ht (t : ℝ) (ht : 4 ≤ t) : clip t = 4 :=
      min_eq_left (ht.trans (le_max_right _ _))
    rw [ht x h1,ht y (h1.trans h),sub_self]
    exact sub_nonneg.mpr (P.increasing h)

theorem upper_base_bound :
    startValue * P.F startValue ≤ 2 + (3/50)^2/2 := by
  have h1 : 3 ≤ startValue := by rw [start_exact];norm_num
  have h2 : startValue ≤ 4 := by rw [start_exact];norm_num
  have h : (∫ r in (3:ℝ)..startValue, P.f (r-1)) =
      startValue*P.F startValue - 3*P.F 3 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun r => r*P.F r)
    · rw [Set.uIcc_of_le h1]
      exact fun r hr => P.dF r (by linarith only [hr.1])
    · exact (P.contf.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
  have hs : (∫ r in (3:ℝ)..startValue, r-3) =
      (startValue-3)^2/2 - (3-3)^2/2 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun r => (r-3)^2/2)
    · intro r _
      convert (((hasDerivAt_id' r).sub_const (3:ℝ)).pow 2).div_const 2 using 1
      norm_num
    · exact (continuous_id.sub continuous_const).intervalIntegrable _ _
  have hle (r : ℝ) (hr : r ∈ Set.Icc 3 startValue) : P.f (r-1) ≤ r-3 := by
    rw [f_formula P (by linarith only [hr.1]) (by linarith only [hr.2,h2]),H0,
      div_le_iff₀ (by linarith only [hr.1] : 0 < r-1)]
    have ht := Real.log_le_sub_one_of_pos (show 0 < r-1-1 by linarith only [hr.1])
    nlinarith only [ht,sq_nonneg (r-3)]
  have hu := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume)
    (f:=fun r => P.f (r-1)) (g:=fun r => r-3) h1
    ((P.contf.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)
    ((continuous_id.sub continuous_const).intervalIntegrable _ _) hle
  rw [h,hs,P.firstF 3 (by norm_num) le_rfl] at hu
  linarith only [hu,show (startValue-3)^2 = (3/50)^2 by rw [start_exact];ring]

def baselineCap := (4+(3/50:ℝ)^2-0.56145)/0.9998

theorem baseline_cap {a : ℝ} (ha : 0 < a) (ha' : a ≤ endPoint) :
    eulerFactor/endPoint + outer P.gapf a ≤ baselineCap := by
  have h := outer_defect P ha ha'
  rw [LinearProfile.gapF] at h
  have he : eulerFactor/endPoint - (2/0.9998)*startValue*eulerFactor = -eulerFactor/0.9998 := by
    rw [startValue,endPoint]
    ring
  unfold baselineCap
  have u := upper_base_bound P
  have l := euler_lower
  norm_num at h he u l ⊢
  linarith only [he,h,u,l]

end K3.Pair
end

/-! Evaluation of the integral with all four sieve functions
replaced by one. The identity holds for each lower cutoff. -/
noncomputable section
open MeasureTheory
open scoped Interval
namespace K3.Pair

def roughHead (a : ℝ) :=
  eulerFactor/a * (1 - Real.log (endPoint/a) + Real.log (endPoint/a)^2/2)

def primitive (a t : ℝ) :=
  eulerFactor/a * (1 - Real.log (t/a) + Real.log (t/a)^2/2) - eulerFactor/t

def secondPrimitive (a t : ℝ) :=
  eulerFactor/a * (Real.log (t/a)-1) + eulerFactor/t

def flat (_ : ℝ) := eulerFactor

variable {a t u : ℝ}

theorem inside_flat (ha : 0 < a) (hu : a ≤ u) (t : ℝ) :
    inside flat a t u = eulerFactor/a - eulerFactor/u := by
  have h : (∫ v in a..u, eulerFactor/v^2) = -(eulerFactor/u) - -(eulerFactor/a) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun r => -(eulerFactor/r)) ?_ ?_
    · rw [Set.uIcc_of_le hu]
      intro x hx
      simpa using (param_fraction (ha.trans_le hx.1) eulerFactor 0).fun_neg
    · exact (quotient_cont ha (show Continuous flat from continuous_const) hu 0 0).intervalIntegrable
  exact h.trans (by ring)

theorem deriv_log_ratio (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (fun x => Real.log (x/a)) (1/t) t := by
  have h := ((hasDerivAt_id' t).div_const a).log (div_pos ht ha).ne'
  convert h using 1
  field_simp

theorem deriv_secondPrimitive (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (secondPrimitive a) ((eulerFactor/a - eulerFactor/t)/t) t := by
  have h1 := ((deriv_log_ratio ha ht).sub_const 1).const_mul (eulerFactor/a)
  have h2 : HasDerivAt (fun x => eulerFactor/x) (-(eulerFactor/t^2)) t := by
    simpa only [add_zero] using param_fraction ht eulerFactor 0
  unfold secondPrimitive
  convert h1.fun_add h2 using 1
  field_simp
  ring

theorem middle_flat (ha : 0 < a) (ht : a ≤ t) : middle flat a t = secondPrimitive a t := by
  have he : secondPrimitive a a = 0 := by rw [secondPrimitive,div_self ha.ne',Real.log_one];ring
  have h : middle flat a t = secondPrimitive a t - secondPrimitive a a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_
      (inside_cont ha (show Continuous flat from continuous_const) ht t).intervalIntegrable
    rw [Set.uIcc_of_le ht]
    intro x hx
    rw [inside_flat ha hx.1]
    exact deriv_secondPrimitive ha (ha.trans_le hx.1)
  rw [h,he,sub_zero]

theorem deriv_primitive (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (primitive a) (secondPrimitive a t/t) t := by
  have hl := deriv_log_ratio ha ht
  have h1 := ((hl.const_sub 1).fun_add ((hl.pow 2).div_const 2)).const_mul (eulerFactor/a)
  have h2 : HasDerivAt (fun x => eulerFactor/x) (-(eulerFactor/t^2)) t := by
    simpa only [add_zero] using param_fraction ht eulerFactor 0
  unfold primitive
  convert h1.fun_sub h2 using 1
  rw [secondPrimitive]
  norm_num
  field_simp
  ring

theorem outer_flat (ha : 0 < a) (ht : a ≤ endPoint) :
    outer flat a = roughHead a - eulerFactor/endPoint := by
  have he : primitive a a = 0 := by rw [primitive,div_self ha.ne',Real.log_one];ring
  have h : outer flat a = primitive a endPoint - primitive a a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_
      (middle_cont ha (show Continuous flat from continuous_const) ht).intervalIntegrable
    rw [Set.uIcc_of_le ht]
    intro x hx
    rw [middle_flat ha hx.1]
    exact deriv_primitive ha (ha.trans_le hx.1)
  rw [h,he,sub_zero]
  rfl

end K3.Pair
end

/-! The cancellation leading to (A.18) is exact at any positive cutoff.
The resulting upper bound needs no interchange of improper
integrals at zero. -/
noncomputable section
open MeasureTheory
open scoped Interval
namespace K3.Pair

variable (P : LinearProfile) {a t u : ℝ}

theorem inside_sub (ha : 0 < a) (hu : a ≤ u) (t : ℝ) :
    inside P.gapf a t u = inside flat a t u - inside P.f a t u := by
  have hf := quotient_cont ha P.contf hu (balance t-u) (-1)
  have hg := quotient_cont ha (show Continuous flat from continuous_const) hu (balance t-u) (-1)
  simp only [← sub_eq_add_neg] at hf hg
  unfold inside LinearProfile.gapf
  simp only [sub_div eulerFactor]
  exact intervalIntegral.integral_sub hg.intervalIntegrable hf.intervalIntegrable

theorem middle_sub (ha : 0 < a) (ht : a ≤ t) :
    middle P.gapf a t = middle flat a t - middle P.f a t := by
  have hf := (inside_cont ha P.contf ht t).intervalIntegrable (μ:=MeasureTheory.volume)
  have hg := (inside_cont ha (show Continuous flat from continuous_const) ht t).intervalIntegrable
    (μ:=MeasureTheory.volume)
  rw [middle,middle,middle,← intervalIntegral.integral_sub hg hf]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le ht]
  exact fun u hu => by dsimp;rw [inside_sub P ha hu.1,sub_div]

theorem outer_sub (ha : 0 < a) (ht : a ≤ endPoint) :
    outer P.gapf a = outer flat a - outer P.f a := by
  have hf := (middle_cont ha P.contf ht).intervalIntegrable (μ:=MeasureTheory.volume)
  have hg := (middle_cont ha (show Continuous flat from continuous_const) ht).intervalIntegrable
    (μ:=MeasureTheory.volume)
  rw [outer,outer,outer,← intervalIntegral.integral_sub hg hf]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le ht]
  exact fun t ht => by dsimp;rw [middle_sub P ha ht.1,sub_div]

theorem baseline (ha : 0 < a) (ht : a ≤ endPoint) :
    roughHead a - outer P.f a ≤ baselineCap := by
  have h := baseline_cap P ha ht
  rw [outer_sub P ha ht,outer_flat ha ht] at h
  linarith only [h]

theorem pair_constant : baselineCap - 0.028 < 3.415 := by norm_num [baselineCap]

end K3.Pair
end

/-! A quantitative consequence of the differential equations in
(7.2). No limit at infinity is required as an assumption. -/
noncomputable section
namespace K3.Pair.LinearProfile

variable (P : LinearProfile)

def combinedGap (s : ℝ) := s*P.gapF s + s*P.gapf s

theorem gap_nonneg {s : ℝ} (hs : 1 < s) : 0 ≤ P.combinedGap s := by
  have hp := zero_lt_one.trans hs
  exact add_nonneg (mul_nonneg hp.le (sub_nonneg.mpr (P.upper _ hs)))
    (mul_nonneg hp.le (sub_nonneg.mpr (P.lower _)))

theorem gap_cont : Continuous P.combinedGap :=
  (continuous_id.mul P.gapF_cont).add (continuous_id.mul P.gapf_cont)

theorem gap_deriv {s : ℝ} (hs : 2 < s) : HasDerivAt P.combinedGap
    (-(P.gapf (s-1) + P.gapF (s-1))) s := by
  rw [neg_add]
  exact (P.derivative_F s (by linarith)).fun_add (P.derivative_f s hs)

theorem gap_decreasing : AntitoneOn P.combinedGap (Set.Ici 2) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    P.gap_cont.continuousOn (f':=fun s => -(P.gapf (s-1) + P.gapF (s-1)))
  · rw [interior_Ici]
    exact fun s hs => (P.gap_deriv hs).hasDerivWithinAt
  · rw [interior_Ici]
    intro s hs
    have h : 2 < s := hs
    exact neg_nonpos.mpr (add_nonneg (sub_nonneg.mpr (P.lower _))
      (sub_nonneg.mpr (P.upper _ (by linarith))))

theorem gap_fast : AntitoneOn (fun s => s*P.combinedGap s) (Set.Ici 3) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (continuous_id.mul P.gap_cont).continuousOn
    (f':=fun s => 1*P.combinedGap s + s* -(P.gapf (s-1) + P.gapF (s-1)))
  · rw [interior_Ici]
    intro s hs
    have h : 3 < s := hs
    exact ((hasDerivAt_id' s).fun_mul (P.gap_deriv (by linarith))).hasDerivWithinAt
  · rw [interior_Ici]
    intro s hs
    have h : 3 < s := hs
    have hl := P.gap_decreasing (show s-1 ∈ Set.Ici (2:ℝ) from by
      rw [Set.mem_Ici];linarith) (show s ∈ Set.Ici (2:ℝ) from by rw [Set.mem_Ici];linarith)
      (sub_le_self _ one_pos.le)
    have ht : 0 ≤ P.gapf (s-1) + P.gapF (s-1) :=
      add_nonneg (sub_nonneg.mpr (P.lower _)) (sub_nonneg.mpr (P.upper _ (by linarith)))
    unfold combinedGap at hl ⊢
    linarith only [hl,ht]

theorem gap_three : 3 * P.combinedGap 3 = 6 - 6*Real.log 2 := by
  rw [combinedGap,gapF,gapf,f_formula P (by norm_num) (by norm_num),H0,
    show (3:ℝ)-1=2 by norm_num]
  linarith only [P.firstF 3 (by norm_num) le_rfl]

theorem gap_estimate {s : ℝ} (hs : 3 ≤ s) :
    P.F s ≤ eulerFactor + 2/s^2 ∧ eulerFactor - 2/s^2 ≤ P.f s := by
  have hp : 0 < s := by linarith
  have ht := P.gap_fast (show (3:ℝ) ∈ Set.Ici 3 by simp) (show s ∈ Set.Ici 3 from hs) hs
  have hu : s*P.combinedGap s ≤ 2 := ht.trans (by
    dsimp;rw [P.gap_three];linarith only [Real.log_two_gt_d9])
  rw [combinedGap,gapF,gapf] at hu
  have h1 := mul_le_mul_of_nonneg_left (P.upper s (by linarith)) (sq_nonneg s)
  have h2 := mul_le_mul_of_nonneg_left (P.lower s) (sq_nonneg s)
  constructor
  · rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    linarith only [h2,hu]
  · rw [sub_le_comm,le_div_iff₀ (by positivity)]
    linarith only [h1,hu]

end K3.Pair.LinearProfile
end

/-! The ordinary linear sieve, with exp(-γ) absorbed in both functions.
Values below 1 are fixed by constant extension. -/
noncomputable section
open Filter AnalyticNumberTheory.SieveMethods
open scoped Topology
namespace K3.Pair

def profile (up : Bool) (s : ℝ) : ℝ :=
  eulerFactor * linearSieveFunction up (max 1 s)

theorem profile_cont (up : Bool) : Continuous (profile up) :=
  continuous_const.mul ((continuousOn_linearSieveFunction up).comp_continuous
    (continuous_const.max continuous_id) (fun _ => Set.mem_Ici.mpr (le_max_left ..)))

theorem profile_eq {s : ℝ} (up : Bool) (hs : 1 ≤ s) :
    profile up s = eulerFactor * linearSieveFunction up s := by
  rw [profile,max_eq_right hs]

theorem profile_upper (s : ℝ) : eulerFactor ≤ profile true s :=
  le_mul_of_one_le_right (Real.exp_pos _).le (linearSieve_bracket_one (le_max_left ..)).2.le

theorem profile_lower (s : ℝ) : profile false s ≤ eulerFactor :=
  mul_le_of_le_one_right (Real.exp_pos _).le (linearSieve_bracket_one (le_max_left ..)).1.le

theorem profile_zero {s : ℝ} (hs : s ≤ 2) : profile false s = 0 := by
  have h := (linearSieve_initial ⟨le_max_left 1 s,max_le (by norm_num) hs⟩).2
  rw [profile,← linearSieveLower,h,mul_zero]

theorem profile_two {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 3) :
    s * profile true s = 2 := by
  have hp : 0 < s := by linarith
  rw [profile_eq _ h1,← linearSieveUpper,linearSieveUpper_eq_of_le_three ⟨h1,h2⟩,
    eulerFactor,Real.exp_neg]
  field_simp

theorem profile_increasing : Monotone (profile false) := by
  intro a b hab
  by_cases ha : a ≤ 2
  · rw [profile_zero ha]
    exact mul_nonneg (Real.exp_pos _).le
      (linearSieveFunction_nonneg false (zero_le_one.trans (le_max_left ..)))
  have h2 : 2 ≤ a := (not_le.mp ha).le
  rw [profile_eq false (by linarith : 1 ≤ a),profile_eq false (by linarith : 1 ≤ b)]
  exact mul_le_mul_of_nonneg_left
    (strictMonoOn_linearSieveLower.monotoneOn h2 (h2.trans hab) hab) (Real.exp_pos _).le

theorem profile_derivative (up : Bool) {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun t => t * profile up t) (profile (!up) (s-1)) s := by
  rw [profile_eq _ (by linarith : 1 ≤ s-1)]
  apply ((hasDerivAt_mul_linearSieveFunction up hs).const_mul eulerFactor).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds (show 1 < s by linarith)] with x hx
  rw [profile_eq _ hx.le]
  ring

theorem profile_derivative_upper (s : ℝ) (hs : 1 < s) :
    HasDerivAt (fun t => t * profile true t) (profile false (s-1)) s := by
  by_cases h : 2 < s
  · exact profile_derivative true h
  rw [profile_zero (by linarith : s-1 ≤ 2)]
  apply (hasDerivAt_const s (2:ℝ)).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hs,eventually_lt_nhds (by linarith : s < 3)] with x hx hx'
  exact profile_two hx.le hx'.le

def canonical : LinearProfile where
  F := profile true
  f := profile false
  contF := profile_cont true
  contf := profile_cont false
  upper s _ := profile_upper s
  lower := profile_lower
  increasing := profile_increasing
  firstF _ h h' := profile_two h h'
  firstf _ h := profile_zero h
  dF := profile_derivative_upper
  df _ h := profile_derivative false h

end K3.Pair
end
