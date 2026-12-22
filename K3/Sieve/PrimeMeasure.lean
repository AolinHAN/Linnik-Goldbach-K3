import K3.FactorialWeights
import K3.Sieve.LinearSieve
import K3.Sieve.Rosser
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Uniform quadrature against the prime measure -/

/-! The prime measures on [0,1] in Appendix A.6. The convention
log p < x also applies when exp x is a prime. -/
noncomputable section
open Finset Filter K3.Rosser
open scoped Topology
namespace K3.Pair.Limit

def index (x : ℝ) := ⌈Real.exp x⌉₊ - 1
def points (x : ℝ) := (Nat.primesLE (index x)).erase 2
def wt (p : ℕ) := primeRate p * Real.log p
def mass (x : ℝ) := ∑ p ∈ points x, wt p

theorem mem {x : ℝ} {p : ℕ} :
    p ∈ points x ↔ 2 < p ∧ p.Prime ∧ Real.log p < x := by
  rw [points,mem_erase,Nat.mem_primesLE,index]
  constructor
  · rintro ⟨hne,hle,hp⟩
    have hp' := hp.two_le
    have h : p < ⌈Real.exp x⌉₊ := by omega
    exact ⟨by omega,hp,(Real.log_lt_iff_lt_exp (by positivity)).mpr (Nat.lt_ceil.mp h)⟩
  · rintro ⟨h2,hp,h⟩
    have ht := Nat.lt_ceil.mpr ((Real.log_lt_iff_lt_exp (by positivity : (0:ℝ)<p)).mp h)
    exact ⟨by omega,by omega,hp⟩

theorem points_mono : Monotone points :=
  fun _ _ h _ hp => mem.mpr ⟨(mem.mp hp).1,(mem.mp hp).2.1,(mem.mp hp).2.2.trans_le h⟩

theorem points_empty {x : ℝ} (h : x ≤ Real.log 3) : points x = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
  have h3 : 3 ≤ p := (mem.mp hp).1
  exact ((mem.mp hp).2.2.trans_le h).not_ge (Real.log_le_log (by norm_num) (by exact_mod_cast h3))

theorem points_zero : points 0 = ∅ :=
  points_empty (Real.log_nonneg (by norm_num))

theorem index_pos {x : ℝ} (hx : 0 < x) : 0 < index x := by
  have h := Nat.lt_ceil.mpr (by simpa using (Real.one_lt_exp_iff.mpr hx) :
    ((1:ℕ):ℝ) < Real.exp x)
  unfold index
  omega

theorem index_log {x : ℝ} (hx : 0 < x) :
    Real.log (index x) < x ∧ x ≤ Real.log (index x) + 1 := by
  have hn := index_pos hx
  have h1 : (1:ℝ) ≤ index x := by exact_mod_cast hn
  have ht : (index x:ℝ) < Real.exp x := Nat.lt_ceil.mp (by unfold index at *; omega)
  have hv : Real.exp x ≤ (index x:ℝ)+1 := by
    have he : ⌈Real.exp x⌉₊ = index x + 1 := by unfold index at *;omega
    simpa only [he,Nat.cast_add,Nat.cast_one] using Nat.le_ceil (Real.exp x)
  refine ⟨(Real.log_lt_iff_lt_exp (by positivity)).mpr ht,?_⟩
  have hm := Real.log_le_log (Real.exp_pos x) (show Real.exp x ≤ 2 * index x by linarith)
  rw [Real.log_exp,Real.log_mul (by norm_num) (by positivity)] at hm
  linarith [Real.log_two_lt_d9]

theorem wt_nonneg {x : ℝ} {p : ℕ} (hp : p ∈ points x) : 0 ≤ wt p :=
  mul_nonneg (primeRate_bounds (mem.mp hp).1).1 (Real.log_natCast_nonneg _)

theorem mass_error {x : ℝ} (hx : 0 ≤ x) : |mass x - x| ≤ 4 := by
  rcases hx.eq_or_lt with h|h
  · subst x; simp [mass,points_zero]
  have hn := index_pos h
  have hb : logPrimeSum (index x) = ∑ p ∈ Nat.primesLE (index x), wt p :=
    sum_congr rfl (fun p _ => by unfold wt primeRate;ring)
  have hc : 0 ≤ logPrimeSum (index x) - mass x ∧
      logPrimeSum (index x) - mass x ≤ 1 := by
    rw [hb,mass,points]
    by_cases hp : 2 ∈ Nat.primesLE (index x)
    · rw [← sum_erase_add _ _ hp,add_sub_cancel_left]
      norm_num [wt,primeRate]
      exact ⟨Real.log_nonneg (by norm_num), Real.log_two_lt_d9.le.trans (by norm_num)⟩
    rw [erase_eq_of_notMem hp]
    simp
  rw [abs_le]
  constructor <;> linarith only [hc.1,hc.2,logPrime_upper hn,logPrime_lower hn,
    (index_log h).1,(index_log h).2]

end K3.Pair.Limit
end

/-! Uniform weak convergence against a compact family of kernels. -/
noncomputable section
open Finset Filter MeasureTheory
open scoped Topology
namespace K3.Pair.Limit

def nodes (x b : ℝ) (f : ℝ → ℝ) :=
  ∑ p ∈ points (b*x), wt p * f (Real.log p / x)

def discrepancy (x : ℝ) (f : ℝ → ℝ) (b : ℝ) :=
  nodes x b f - x * ∫ t in (0:ℝ)..b, f t

theorem cell {x a b δ M : ℝ} {f : ℝ → ℝ}
    (hx : 0 < x) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hf : ContinuousOn f (Set.Icc 0 1)) (hM : |f a| ≤ M)
    (hδ : 0 < δ) (h : ∀ t ∈ Set.Icc a b, |f t-f a| ≤ δ) :
    |discrepancy x f b - discrepancy x f a| ≤
      2*δ*x*(b-a)+8*(M+δ) := by
  have hs := points_mono (mul_le_mul_of_nonneg_right hab hx.le)
  have ht : |mass (b*x) - mass (a*x) - x*(b-a)| ≤ 8 := by
    have h1 := abs_le.mp (mass_error (mul_nonneg (ha.trans hab) hx.le))
    have h2 := abs_le.mp (mass_error (mul_nonneg ha hx.le))
    rw [abs_le]
    constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]
  have h1 : |nodes x b f - nodes x a f - (mass (b*x)-mass (a*x))*f a| ≤
      (mass (b*x)-mass (a*x))*δ := by
    rw [nodes,nodes,mass,mass,← sum_sdiff_eq_sub hs,← sum_sdiff_eq_sub hs,
      sum_mul,← sum_sub_distrib,sum_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hp',hpa⟩ := mem_sdiff.mp hp
    have hn := wt_nonneg hp'
    obtain ⟨h2,h3,h4⟩ := mem.mp hp'
    have hb' : Real.log p / x ∈ Set.Icc a b :=
      ⟨(le_div_iff₀ hx).mpr (le_of_not_gt fun he => hpa (mem.mpr ⟨h2,h3,he⟩)),
       (div_le_iff₀ hx).mpr h4.le⟩
    rw [← mul_sub,abs_mul,abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left (h _ hb') hn
  have h2 : |(mass (b*x) - mass (a*x) - x*(b-a))*f a| ≤ 8*M := by
    rw [abs_mul]
    exact mul_le_mul ht hM (abs_nonneg _) (by norm_num)
  have hfi {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) (h1 : t ≤ 1) :
      IntervalIntegrable f volume s t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hst]
    exact hf.mono (Set.Icc_subset_Icc h0 h1)
  have h3 : |(∫ t in a..b, f t)-(b-a)*f a| ≤ δ*(b-a) := by
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=a) (b:=b) (f:=fun t => f t - f a) (C:=δ) (by
        rw [Set.uIoc_of_le hab]
        exact fun t ht => by rw [Real.norm_eq_abs];exact h t ⟨ht.1.le,ht.2⟩)
    rwa [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab),
      intervalIntegral.integral_sub (hfi ha hab hb) intervalIntegrable_const,
      intervalIntegral.integral_const,smul_eq_mul] at hi
  have h4 := mul_le_mul_of_nonneg_left h3 hx.le
  have h5 := mul_le_mul_of_nonneg_right (abs_le.mp ht).2 hδ.le
  have h6 := intervalIntegral.integral_add_adjacent_intervals
    (hfi le_rfl ha (hab.trans hb)) (hfi ha hab hb)
  rw [discrepancy,discrepancy,← h6,abs_le]
  have h4' := abs_le.mp (show |x*((∫ t in a..b, f t)-(b-a)*f a)| ≤ x*(δ*(b-a)) by
    rw [abs_mul,abs_of_pos hx];exact h4)
  constructor <;> linarith only [(abs_le.mp h1).1,(abs_le.mp h1).2,
    (abs_le.mp h2).1,(abs_le.mp h2).2,h4'.1,h4'.2,h5]

end K3.Pair.Limit

namespace K3.Pair.Limit

theorem partition_bound {x δ M : ℝ} {f : ℝ → ℝ} {n : ℕ}
    (hx : 0 < x) (hn : 0 < (n:ℝ)) (hδ : 0 < δ)
    (hf : ContinuousOn f (Set.Icc 0 1)) (hM : ∀ a ∈ Set.Icc (0:ℝ) 1, |f a| ≤ M)
    (h : ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1,
      |t-a| ≤ 1/(n:ℝ) → |f t-f a| ≤ δ) :
    |discrepancy x f 1| ≤ 2*δ*x+n*(8*(M+δ)) := by
  have aux (j : ℕ) (hj : j ≤ n) :
      |discrepancy x f (j/n)| ≤ 2*δ*x*(j/n)+j*(8*(M+δ)) := by
    induction j with
    | zero => simp [discrepancy,nodes,points_zero]
    | succ j ih =>
      let a := (j:ℝ)/n
      let b := ((j+1:ℕ):ℝ)/n
      have ha : 0 ≤ a := by unfold a;positivity
      have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast j.le_succ) hn.le
      have hb : b ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast hj)
      have haa := (show a ∈ Set.Icc (0:ℝ) 1 from ⟨ha,hab.trans hb⟩)
      have hh := cell hx ha hab hb hf (hM a haa) hδ (fun t ht =>
        h a haa t ⟨ha.trans ht.1,ht.2.trans hb⟩ (by
          rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
          exact (sub_le_sub_right ht.2 a).trans_eq (by unfold b a;push_cast;ring)))
      have hi : |discrepancy x f a| ≤ 2*δ*x*a+j*(8*(M+δ)) := ih (by omega)
      have ht : |discrepancy x f b| ≤
          |discrepancy x f b-discrepancy x f a|+|discrepancy x f a| :=
        (abs_sub_le (discrepancy x f b) (discrepancy x f a) 0) |>.trans_eq' (by simp) |>.trans_eq (by simp)
      apply ht.trans
      apply (add_le_add hh hi).trans
      unfold b a
      push_cast
      exact le_of_eq (by ring)
  simpa only [div_self hn.ne',mul_one] using aux n le_rfl

def rect (b : ℝ) := Set.Icc (0:ℝ) b ×ˢ Set.Icc (0:ℝ) 1

def mean (x : ℝ) (f : ℝ → ℝ) := nodes x 1 f / x

theorem quadrature {B : ℝ} {F : ℝ × ℝ → ℝ}
    (hf : ContinuousOn F (rect B)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ u ∈ Set.Icc (0:ℝ) B,
      |mean x (fun t => F (u,t)) - ∫ t in (0:ℝ)..1, F (u,t)| ≤ ε := by
  have hc : IsCompact (rect B) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hf
  let δ := ε/4
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨a,ha,ht⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hf) δ hδ
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt ha
  let k := n+1
  have hk : 0 < (k:ℝ) := by unfold k; positivity
  have ha' : 1/(k:ℝ)<a := by simpa [k] using hn
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop ((k:ℝ)*(8*(M+δ))/(ε/2))]
    with x hx hlarge
  intro u hu
  have hv := partition_bound (f:=fun t => F (u,t)) hx hk hδ
    (hf.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hu,ht⟩))
    (fun t ht => by simpa only [Real.norm_eq_abs] using hM (u,t) ⟨hu,ht⟩)
    (fun s hs t h1 h2 => by
      have hd : dist (u,t) (u,s) < a := by
        rw [Prod.dist_eq]
        exact max_lt (by simpa using ha) (by simpa [Real.dist_eq] using h2.trans_lt ha')
      exact le_of_lt (by simpa only [Real.dist_eq] using ht (u,t) ⟨hu,h1⟩ (u,s) ⟨hu,hs⟩ hd))
  change |nodes x 1 _/x - _| ≤ _
  rw [div_sub' hx.ne',abs_div,abs_of_pos hx,div_le_iff₀ hx]
  rw [discrepancy] at hv
  have hs := (div_le_iff₀ (half_pos he)).mp hlarge
  unfold δ at hv hs
  linarith only [hv,hs]

end K3.Pair.Limit
end

/-! One normalization for both prime recursions. At u = 0 a cubic
factor is removed before taking limits. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace K3.Pair.Limit

def domain (b : Bool) : ℝ := if b then 1 else 1/2
def core (b : Bool) : ℝ := if b then 1/3 else 1/2
def coeff (b : Bool) : ℝ := if b then 27 else 23

def factor (b : Bool) (u : ℝ) : ℝ :=
  if b then 27/(max 1 (3*u))^3 else 23

def gauge (b : Bool) (u : ℝ) := u^3 * factor b u
def child (u t : ℝ) := u*t/(1-u*t)

def kernel (R : Bool → ℝ → ℝ) (b : Bool) (z : ℝ × ℝ) :=
  let u := z.1
  let t := z.2
  t^2 * R (!b) (child u t) / (coeff b*(1-u*t)^4)

theorem core_pos (b : Bool) : 0 < core b := by cases b <;> norm_num [core]
theorem core_half (b : Bool) : core b ≤ 1/2 := by cases b <;> norm_num [core]
theorem core_dom (b : Bool) : core b ≤ domain b := by cases b <;> norm_num [core,domain]
theorem domain_one (b : Bool) : domain b ≤ 1 := by cases b <;> norm_num [domain]
theorem coeff_pos (b : Bool) : 0 < coeff b := by cases b <;> norm_num [coeff]

theorem factor_pos (b : Bool) (u : ℝ) : 0 < factor b u := by
  have h : (0:ℝ) < max 1 (3*u) := zero_lt_one.trans_le (le_max_left ..)
  unfold factor
  split <;> positivity

theorem gauge_pos (b : Bool) {u : ℝ} (hu : 0 < u) :
    0 < gauge b u := mul_pos (by positivity) (factor_pos ..)

theorem factor_core {b : Bool} {u : ℝ} (h : u ≤ core b) : factor b u = coeff b := by
  cases b
  · rfl
  · change u ≤ 1/3 at h
    norm_num [factor,coeff,max_eq_left (show 3*u ≤ 1 by linarith)]

theorem gauge_one {u : ℝ} (h : 1/3 ≤ u) : gauge true u = 1 := by
  have hu : 0 < u := by linarith
  rw [gauge,factor,ite_eq_left rfl,max_eq_right (show 1 ≤ 3*u by linarith)]
  field_simp
  ring

theorem denom {b : Bool} {u t : ℝ} (hu : u ∈ Set.Icc 0 (core b))
    (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 < 1-u*t := by
  have hx := mul_le_of_le_one_right hu.1 ht.2
  linarith only [hx,hu.2,core_half b]

theorem child_mem {b : Bool} {u t : ℝ} (hu : u ∈ Set.Icc 0 (core b))
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    child u t ∈ Set.Icc 0 (domain (!b)) := by
  refine ⟨div_nonneg (mul_nonneg hu.1 ht.1) (denom hu ht).le,(div_le_iff₀ (denom hu ht)).mpr ?_⟩
  have hx := (mul_le_of_le_one_right hu.1 ht.2).trans hu.2
  cases b <;> norm_num [core,domain] at hx ⊢ <;> linarith

theorem kernel_cont {R : Bool → ℝ → ℝ} (hR : ∀ b, ContinuousOn (R b) (Set.Icc 0 (domain b)))
    (b : Bool) : ContinuousOn (kernel R b) (rect (core b)) := by
  have hd (z : ℝ × ℝ) (hz : z ∈ rect (core b)) : 0 < 1-z.1*z.2 := denom hz.1 hz.2
  have hc : ContinuousOn (fun z : ℝ × ℝ => child z.1 z.2) (rect (core b)) :=
    (continuousOn_fst.mul continuousOn_snd).div
      (continuousOn_const.sub (continuousOn_fst.mul continuousOn_snd)) (fun z h => (hd z h).ne')
  have hh := (hR (!b)).comp hc (fun _ h => child_mem h.1 h.2)
  exact ((continuousOn_snd.pow 2).mul hh).div
    (continuousOn_const.mul ((continuousOn_const.sub (continuousOn_fst.mul continuousOn_snd)).pow 4))
    (fun z h => mul_ne_zero (coeff_pos b).ne' (pow_ne_zero _ (hd z h).ne'))

theorem factor_cont (b : Bool) : ContinuousOn (factor b) (Set.Icc 0 (domain b)) := by
  cases b with
  | false => exact continuousOn_const
  | true =>
    have hd : Continuous (fun u : ℝ => max 1 (3*u)) :=
      continuous_const.max (continuous_const.mul continuous_id')
    have hn (x : ℝ) : (max 1 (3*x))^3 ≠ 0 :=
      pow_ne_zero _ (zero_lt_one.trans_le (le_max_left ..)).ne'
    exact (continuous_const.div (hd.pow 3) hn).continuousOn

theorem kernel_fact (R : Bool → ℝ → ℝ) {b : Bool} {u t : ℝ}
    (hu : u ∈ Set.Icc 0 (core b)) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    gauge b u * (t*kernel R b (u,t)) =
      child u t ^ 3 * R (!b) (child u t) / (1-u*t) := by
  have hc := coeff_pos b
  have hd := denom hu ht
  rw [gauge,factor_core hu.2]
  simp only [kernel,child]
  field_simp

end K3.Pair.Limit
end

/-! A contraction for the upper and lower recursions. The two
estimates use the same primitive t³/(3(1-ut)³). -/
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace K3.Pair.Limit

variable {u v : ℝ} {b : Bool}

theorem slice_cont {R : Bool → ℝ → ℝ} (hR : ∀ b, ContinuousOn (R b) (Set.Icc 0 (domain b)))
    (hu : u ∈ Set.Icc 0 (core b)) :
    ContinuousOn (fun t => kernel R b (u,t)) (Set.Icc (0:ℝ) 1) :=
  (kernel_cont hR b).comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hu,ht⟩)

theorem slice_integrable (hu : u ∈ Set.Icc 0 (core b)) {a c : ℝ}
    (ha : 0 ≤ a) (hh : a ≤ c) (hc : c ≤ 1) :
    IntervalIntegrable (fun t => kernel factor b (u,t)) volume a c := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hh]
  exact (slice_cont factor_cont hu).mono (Set.Icc_subset_Icc ha hc)

theorem cubic_integral (hu : u ∈ Set.Icc 0 (core b)) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ t ∈ Set.Icc 0 v, factor (!b) (child u t) = coeff (!b)) :
    (∫ t in (0:ℝ)..v, kernel factor b (u,t)) =
      coeff (!b)/coeff b * ((v/(1-u*v))^3/3) := by
  let G := fun t : ℝ => coeff (!b)/coeff b * ((t/(1-u*t))^3/3)
  have h0 : G 0 = 0 := by simp [G]
  rw [← show G v - G 0 = coeff (!b)/coeff b * ((v/(1-u*v))^3/3) by rw [h0,sub_zero]]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (slice_integrable hu le_rfl hv.1 hv.2)
  rw [Set.uIcc_of_le hv.1]
  intro t ht
  have ht' := denom hu (show t ∈ Set.Icc (0:ℝ) 1 from ⟨ht.1,ht.2.trans hv.2⟩)
  have hd : HasDerivAt (fun x : ℝ => x/(1-u*x)) (1/(1-u*t)^2) t := by
    convert (hasDerivAt_id' t).div (((hasDerivAt_id' t).const_mul u).const_sub 1) ht'.ne' using 1
    ring
  convert (((hd.pow 3).div_const 3).const_mul (coeff (!b)/coeff b)) using 1
  simp only [kernel,h t ht]
  have hc := coeff_pos b
  push_cast
  field_simp

theorem cubic_upper (hu : u ∈ Set.Icc 0 (core true)) :
    (∫ t in (0:ℝ)..1, kernel factor true (u,t)) ≤ 0.98 := by
  rw [cubic_integral hu ⟨zero_le_one,le_rfl⟩ (fun _ _ => rfl)]
  norm_num [coeff]
  have h1 : 2/3 ≤ 1-u := by linarith [show u ≤ 1/3 from hu.2]
  have h2 : (1-u)⁻¹ ≤ 3/2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-u)]
    linarith
  have h3 := pow_le_pow_left₀ (inv_nonneg.mpr (by linarith : 0 ≤ 1-u)) h2 3
  rw [inv_pow] at h3
  linarith only [h3]

theorem first_part (hu : u ∈ Set.Icc 0 (core false)) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (h : u*v ≤ 1/4) :
    (∫ t in (0:ℝ)..v, kernel factor false (u,t)) = 9/23 * (v/(1-u*v))^3 := by
  rw [cubic_integral hu hv]
  · norm_num [coeff]
    ring
  intro t ht
  apply factor_core
  rw [child,div_le_iff₀ (denom hu ⟨ht.1,ht.2.trans hv.2⟩)]
  have ht' := (mul_le_mul_of_nonneg_left ht.2 hu.1).trans h
  norm_num [core]
  linarith

end K3.Pair.Limit

namespace K3.Pair.Limit

variable {u v : ℝ}

theorem after_split (hu : u ∈ Set.Icc 0 (core false)) (h : 1/4 ≤ u)
    {t : ℝ} (ht : t ∈ Set.Icc (1/(4*u)) 1) :
    kernel factor false (u,t) ≤ 16/(69*u^2) := by
  have hp : 0 < u := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
  have hm : 1 ≤ 4*u*t := (div_le_iff₀ (by positivity : 0 < 4*u)).mp ht.1 |>.trans_eq (mul_comm ..)
  have hhalf : u*t ≤ 1/2 := (mul_le_of_le_one_right hu.1 ht.2).trans hu.2
  have hd : 0 < 1-u*t := by linarith
  have hc : 1 ≤ 3*child u t := by
    rw [child,← mul_div_assoc,le_div_iff₀ hd];linarith
  have hb : 3 ≤ 16*u*(t*(1-u*t)) := by
    nlinarith only [mul_nonneg (show 0 ≤ u*t-1/4 by linarith) (show 0 ≤ 3/4-u*t by linarith)]
  have he : kernel factor false (u,t) = 1/(23*u^3*t*(1-u*t)) := by
    simp only [kernel,Bool.not_false,factor,ite_true,coeff,Bool.false_eq_true,ite_false]
    rw [max_eq_right hc, child]
    field_simp
    norm_num
  rw [he,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg u)]

theorem split_max (hu : 0 < u) : (16*u/3-1)/(23*u^3) ≤ 0.98 := by
  rw [div_le_iff₀ (by positivity)]
  have h := mul_nonneg (sq_nonneg (32*u-9)) (show 0 ≤ 16*u+9 by linarith)
  linarith only [h,show 0 < u^3 by positivity]

theorem cubic_lower (hu : u ∈ Set.Icc 0 (core false)) :
    (∫ t in (0:ℝ)..1, kernel factor false (u,t)) ≤ 0.98 := by
  rcases le_total u (1/4) with h|h
  · rw [first_part hu ⟨zero_le_one,le_rfl⟩ (by simpa using h),mul_one]
    have hd : 0 < 1-u := by linarith
    have hl : 1/(1-u) ≤ 4/3 := (div_le_iff₀ hd).mpr (by linarith)
    linarith only [pow_le_pow_left₀ (by positivity) hl 3]
  have hp : 0 < u := by linarith
  let v := 1/(4*u)
  have hv : v ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by unfold v;positivity,(div_le_iff₀ (by positivity : 0 < 4*u)).mpr (by linarith)⟩
  have h1 := slice_integrable hu le_rfl hv.1 hv.2
  have h2 := slice_integrable hu hv.1 hv.2 le_rfl
  have hm := intervalIntegral.integral_mono_on hv.2 h2 intervalIntegrable_const
    (fun _ ht => after_split hu h ht)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hm
  have he : u*v = 1/4 := by unfold v;field_simp
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,first_part hu hv he.le,he]
  apply (add_le_add_right hm _).trans
  apply le_trans _ (split_max hp)
  exact le_of_eq (by unfold v; field_simp; ring)

theorem kernel_mean_le {b : Bool} (hu : u ∈ Set.Icc 0 (core b)) :
    (∫ t in (0:ℝ)..1, kernel factor b (u,t)) ≤ 0.98 := by
  cases b
  · exact cubic_lower hu
  · exact cubic_upper hu

theorem discrete_contraction (b : Bool) :
    ∀ᶠ x : ℝ in atTop, ∀ u ∈ Set.Icc 0 (core b),
      mean x (fun t => kernel factor b (u,t)) ≤ 0.99 := by
  filter_upwards [quadrature (kernel_cont factor_cont b) (by norm_num : (0:ℝ)<0.01)] with x hx
  intro u hu
  linarith only [(abs_le.mp (hx u hu)).2,kernel_mean_le hu]

end K3.Pair.Limit
end

/-! The kernel for the continuous recursion is regular at both axes.
The factorial decay is used only to take out a cubic factor at zero. -/
noncomputable section
open Filter MeasureTheory AnalyticNumberTheory.SieveMethods
open scoped Topology
namespace K3.Pair.Limit

def gap (b : Bool) (s : ℝ) :=
  if b then canonical.gapF s else canonical.gapf s

def shape (b : Bool) (u : ℝ) := (u⁻¹)^4 * gap b u⁻¹

def ideal (b : Bool) (u : ℝ) := u^3 * shape b u

theorem gap_cont (b : Bool) : Continuous (gap b) := by
  cases b
  · exact canonical.gapf_cont
  · exact canonical.gapF_cont

theorem gap_abs (b : Bool) {s : ℝ} (hs : 1 ≤ s) :
    |gap b s| = eulerFactor * |linearSieveFunction b s-1| := by
  cases b <;> simp only [gap,canonical,LinearProfile.gapF,LinearProfile.gapf,ite_true,
    Bool.false_eq_true,ite_false,profile_eq _ hs]
  · rw [abs_sub_comm,← mul_sub_one,abs_mul,abs_of_pos (show 0 < eulerFactor from Real.exp_pos _)]
  · rw [← mul_sub_one,abs_mul,abs_of_pos (show 0 < eulerFactor from Real.exp_pos _)]

theorem ideal_formula (b : Bool) (u : ℝ) : ideal b u = u⁻¹ * gap b u⁻¹ := by
  by_cases hu : u = 0
  · simp [hu,ideal]
  rw [ideal,shape]
  field_simp

theorem gap_small (b : Bool) :
    Tendsto (fun s : ℝ => s^4*gap b s) atTop (𝓝 0) := by
  let k := fun s : ℝ => ⌊s-1⌋₊
  have hk : Tendsto k atTop atTop :=
    tendsto_nat_floor_atTop.comp (show Tendsto (fun s : ℝ => s-1) atTop atTop by
      refine tendsto_atTop.2 fun x => ?_
      filter_upwards [eventually_ge_atTop (x+1)] with s hs
      linarith)
  have ht := ((tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1:ℝ)<2)).comp hk).const_mul
    (54 * Real.exp 2)
  rw [mul_zero] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_ge_atTop (2:ℝ)] with s hs
  have hs0 : 0 < s := by linarith
  have hk1 : (1:ℝ) ≤ k s := by
    exact_mod_cast (show 1 ≤ k s from Nat.floor_pos.mpr (by linarith : (1:ℝ) ≤ s-1))
  have hk2 : (k s:ℝ)+1 ≤ s := by linarith [show (k s:ℝ) ≤ s-1 from Nat.floor_le (by linarith)]
  have hk3 : s ≤ 3*(k s:ℝ) := by
    have h : s-1 < (k s:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hv := linearSieve_factorial_error b (k s) hk2
  have he : 0 < eulerFactor := Real.exp_pos _
  have hx := Real.pow_div_factorial_le_exp 2 (by norm_num) (k s)
  have hc : 0 < ((k s).factorial:ℝ) := by positivity
  simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos hs0 4),gap_abs b (by linarith : 1 ≤ s),Function.comp_apply]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv he.le) (pow_nonneg hs0.le 4)).trans
  rw [eulerFactor,Real.exp_neg]
  field_simp
  have h1 := mul_le_mul (pow_le_pow_left₀ hs0.le hk3 3) ((div_le_iff₀ hc).mp hx)
    (by positivity) (by positivity)
  linarith only [h1]

end K3.Pair.Limit

namespace K3.Pair.Limit

theorem shape_zero (b : Bool) : shape b 0 = 0 := by simp [shape]

theorem shape_cont (b : Bool) : ContinuousOn (shape b) (Set.Icc 0 (domain b)) := by
  intro x hx
  by_cases h : x = 0
  · subst x
    apply ContinuousWithinAt.mono _ Set.Icc_subset_Ici_self
    apply continuousWithinAt_Ioi_iff_Ici.mp
    unfold ContinuousWithinAt
    rw [shape_zero]
    exact (gap_small b).comp tendsto_inv_nhdsGT_zero
  have hi : ContinuousAt (fun t : ℝ => t⁻¹) x := continuousAt_id.inv₀ h
  exact ((hi.pow 4).mul ((gap_cont b).continuousAt.comp hi)).continuousWithinAt

theorem ideal_cont (b : Bool) : ContinuousOn (ideal b) (Set.Icc 0 (domain b)) :=
  (continuousOn_id.pow 3).mul (shape_cont b)

theorem gap_deriv (b : Bool) {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun t => t * gap b t) (-gap (!b) (s-1)) s := by
  cases b
  · exact canonical.derivative_f s hs
  · exact canonical.derivative_F s (by linarith)

theorem child_inverse {u t : ℝ} (hu : 0 < u) (ht : 0 < t) :
    (child u t)⁻¹ = (u*t)⁻¹-1 := by
  rw [child,inv_div]
  field_simp

theorem ideal_deriv {b : Bool} {u t : ℝ} (hu : 0 < u) (hu' : u ≤ core b)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => ideal b (u*x)) (gauge b u * kernel shape b (u,t)) t := by
  have ht0 := ht.1
  have htu : 0 < u*t := by positivity
  have hl := mul_lt_of_lt_one_right hu ht.2
  have hs : 2 < (u*t)⁻¹ := by
    rw [← one_div, lt_div_iff₀ htu]
    linarith only [hl,hu',core_half b]
  have hf := (gap_deriv b hs).comp t (((hasDerivAt_id' t).const_mul u).inv htu.ne')
  have he : gauge b u * (t*kernel shape b (u,t)) =
      ideal (!b) (child u t)/(1-u*t) :=
    kernel_fact shape (b:=b) ⟨hu.le,hu'⟩ ⟨ht.1.le,ht.2.le⟩
  have hd := denom (b:=b) ⟨hu.le,hu'⟩ (show t ∈ Set.Icc (0:ℝ) 1 from ⟨ht.1.le,ht.2.le⟩)
  have hk : gauge b u * kernel shape b (u,t) =
      -gap (!b) ((u*t)⁻¹-1) * (-(u*1)/(u*t)^2) := by
    rw [ideal_formula,child_inverse hu ht0] at he
    rw [show gauge b u * kernel shape b (u,t) =
      gauge b u * (t*kernel shape b (u,t))/t by field_simp,he]
    field_simp
  rw [hk]
  simpa only [Function.comp_def,Pi.inv_apply,ideal_formula] using! hf

set_option maxHeartbeats 1300000 in
theorem ideal_integral {b : Bool} {u : ℝ} (hu : 0 < u) (hu' : u ≤ core b) :
    gauge b u * (∫ t in (0:ℝ)..1, kernel shape b (u,t)) = ideal b u := by
  have h0 : u ∈ Set.Icc 0 (core b) := ⟨hu.le,hu'⟩
  have hc : ContinuousOn (fun x : ℝ => ideal b (u*x)) (Set.Icc 0 1) := by
    apply (ideal_cont b).comp (continuousOn_const.mul continuousOn_id)
    exact fun t ht => ⟨mul_nonneg hu.le ht.1,
      (mul_le_of_le_one_right hu.le ht.2).trans (hu'.trans (core_dom _))⟩
  have hv : IntervalIntegrable (fun t => gauge b u * kernel shape b (u,t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.mul (slice_cont (b:=b) (R:=shape) shape_cont h0)
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc
      (fun _ ht => ideal_deriv hu hu' ht) hv]
  simp [ideal]

end K3.Pair.Limit
end
