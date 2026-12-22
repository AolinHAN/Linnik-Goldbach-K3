import K3.Quadrature.Compositions
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Dirichlet integrals and exactness of the simplex rules -/

/-! The beta integral for integer exponents, by parts. -/
noncomputable section
open MeasureTheory Finset
namespace K3.Gram.Grid


theorem beta_step (r : ℝ) (j k : ℕ) :
    ((j:ℝ)+1) * (∫ x in (0:ℝ)..r, x^j*(r-x)^(k+1)) =
      ((k:ℝ)+1) * (∫ x in (0:ℝ)..r, x^(j+1)*(r-x)^k) := by
  have hu (x : ℝ) : HasDerivAt (fun t => t^(j+1)) (((j:ℝ)+1)*x^j) x := by
    simpa using hasDerivAt_pow (j+1) x
  have hv (x : ℝ) : HasDerivAt (fun t => (r-t)^(k+1)) (-((k:ℝ)+1)*(r-x)^k) x := by
    rw [neg_mul]
    simpa [Pi.pow_def] using ((hasDerivAt_id' x).const_sub r).pow (k+1)
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a:=0) (b:=r)
    (fun x _ => hu x) (fun x _ => hv x)
    ((by fun_prop : Continuous (fun x : ℝ => ((j:ℝ)+1)*x^j)).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun x : ℝ => -((k:ℝ)+1)*(r-x)^k)).intervalIntegrable _ _)
  simp only [sub_self,zero_pow (Nat.succ_ne_zero _),mul_zero,zero_mul,sub_zero,zero_sub,
    mul_assoc,mul_left_comm (_ ^ (j+1)) (-((k:ℝ)+1)),intervalIntegral.integral_const_mul] at he
  linarith only [he]

theorem beta_nat (r : ℝ) (j k : ℕ) :
    (∫ x in (0:ℝ)..r, x^j*(r-x)^k) =
      r^(j+k+1)*j.factorial*k.factorial/(j+k+1).factorial := by
  induction k generalizing j with
  | zero =>
    simp only [pow_zero,mul_one,integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,
      Nat.add_zero,Nat.factorial_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_one,Nat.cast_add]
    have := Nat.factorial_pos j
    field_simp
  | succ k ih =>
    have he := beta_step r j k
    rw [ih,show j+1+k=j+(k+1) by omega,Nat.factorial_succ j,Nat.cast_mul,Nat.cast_add,
      Nat.cast_one] at he
    rw [Nat.factorial_succ k,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    apply mul_left_cancel₀ (show (j:ℝ)+1 ≠ 0 by positivity)
    rw [he]
    ring

end K3.Gram.Grid
end

/-! Open simplices. Strict inequalities allow us to fix every
integer part without conventions for common faces. -/
noncomputable section
open MeasureTheory Finset
namespace K3.Gram.Grid


abbrev Space (n : ℕ) := Fin n → ℝ

def room (n : ℕ) (r : ℝ) : Set (Space n) := {x | (∀ j, 0 < x j) ∧ ∑ j, x j < r}
def simplex (n : ℕ) := room n 1
def bary {n : ℕ} (x : Space n) : Space (n+1) := Fin.cons (1-∑ j, x j) x

variable {n : ℕ} {r : ℝ} {x : Space n}

theorem room_open (n : ℕ) (r : ℝ) : IsOpen (room n r) := by
  have h : {x : Space n | ∀ j, 0 < x j} =
      ⋂ j, {x : Space n | 0 < x j} := by ext;simp
  refine IsOpen.inter (s:={x : Space n | ∀ j, 0 < x j}) (t:={x : Space n | ∑ j, x j < r}) ?_ ?_
  · rw [h]
    exact isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (continuous_apply _)
  · exact isOpen_lt (by fun_prop : Continuous (fun x : Space n => ∑ j, x j)) continuous_const

theorem room_le (n : ℕ) (r : ℝ) : room n r ⊆ Set.Icc 0 (fun _ => r) := by
  intro x h
  refine ⟨fun j => (h.1 j).le,fun j => ?_⟩
  exact (single_le_sum (f:=x) (fun i _ => (h.1 i).le) (mem_univ j)).trans h.2.le

theorem room_int {f : Space n → ℝ} (hf : Continuous f) (r : ℝ) :
    IntegrableOn f (room n r) := hf.integrableOn_Icc.mono_set (room_le n r)

theorem cons_room (a : ℝ) (x : Space n) (r : ℝ) :
    Fin.cons a x ∈ room (n+1) r ↔ a ∈ Set.Ioo 0 r ∧ x ∈ room n (r-a) := by
  simp only [room,Set.mem_ofPred_eq,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,
    Fin.sum_univ_succ,Set.mem_Ioo]
  constructor
  · rintro ⟨⟨ha,hx⟩,he⟩
    have hu := sum_nonneg (s:=univ) (fun i _ => (hx i).le)
    exact ⟨⟨ha,by linarith⟩,hx,by linarith⟩
  · rintro ⟨⟨ha,_⟩,hx,he⟩
    exact ⟨⟨ha,hx⟩,by linarith⟩

theorem room_integral {f : Space (n+1) → ℝ} (hf : Continuous f) (r : ℝ) :
    ∫ z in room (n+1) r, f z =
      ∫ a in Set.Ioo 0 r, ∫ x in room n (r-a), f (Fin.cons a x) := by
  rw [← integral_indicator (room_open _ _).measurableSet,
    peel_integral ((room_int hf r).integrable_indicator (room_open _ _).measurableSet),
    ← integral_indicator measurableSet_Ioo]
  congr 1
  funext a
  by_cases ha : a ∈ Set.Ioo (0:ℝ) r
  · rw [Set.indicator_of_mem ha,← integral_indicator (room_open _ _).measurableSet]
    congr 1
    funext y
    by_cases hy : y ∈ room n (r-a)
    · rw [Set.indicator_of_mem ((cons_room a y r).mpr ⟨ha,hy⟩),Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem (fun h => hy ((cons_room a y r).mp h).2),
        Set.indicator_of_notMem hy]
  · rw [Set.indicator_of_notMem ha]
    refine (integral_congr_ae (g:=fun _ => (0:ℝ)) (Filter.Eventually.of_forall ?_)).trans (integral_zero _ _)
    intro y
    exact Set.indicator_of_notMem (fun h => ha ((cons_room a y r).mp h).1) _

theorem bary_sum (x : Space n) : ∑ j, bary x j = 1 := by
  rw [Fin.sum_univ_succ]
  simp only [bary,Fin.cons_succ,Fin.cons_zero,sub_add_cancel]

theorem bary_pos (hx : x ∈ simplex n) : ∀ j, 0 < bary x j := by
  simp only [bary,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
  exact ⟨sub_pos.mpr hx.2,hx.1⟩

theorem cont_bary (j : Fin (n+1)) : Continuous (fun x : Space n => bary x j) := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [bary,Fin.cons_zero];fun_prop
  · simp only [bary,Fin.cons_succ];fun_prop

end K3.Gram.Grid
end

/-! The Dirichlet integral with nonnegative integer exponents. -/
noncomputable section
open MeasureTheory Finset
namespace K3.Gram.Grid


variable {n : ℕ} {r : ℝ}

theorem room_moment (hr : 0 < r) (d : ℕ) (b : Tuple n) :
    (∫ x in room n r, (r-∑ j, x j)^d * ∏ j, x j ^ b j) =
      r^(n+d+∑ j, b j)*d.factorial*(∏ j, (b j).factorial:ℕ) /
        (n+d+∑ j, b j).factorial := by
  induction n generalizing r with
  | zero =>
    have hs : room 0 r = Set.univ := by ext;simp [room,Finset.univ_eq_empty,hr]
    rw [hs,setIntegral_univ,volume_pi,Measure.pi_of_empty _ (default : Fin 0 → ℝ),integral_dirac]
    simp [Finset.univ_eq_empty,mul_div_cancel_right₀ _ (show (d.factorial:ℝ) ≠ 0 by positivity)]
  | succ n ih =>
    let e := fun j : Fin n => b j.succ
    let k := n+d+∑ j, e j
    have he (a : ℝ) (ha : a ∈ Set.Ioo 0 r) :
        (∫ x in room n (r-a), (r-∑ j, Fin.cons a x j)^d * ∏ j, (Fin.cons a x j) ^ b j) =
          (a^(b 0)*(r-a)^k) * (d.factorial*(∏ j, (e j).factorial:ℕ) / (k.factorial:ℝ)) := by
      simp only [Fin.sum_univ_succ,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
        ← sub_sub,mul_left_comm (_^d) (a^_),integral_const_mul]
      rw [ih (sub_pos.mpr ha.2) e]
      dsimp only [k]
      ring
    rw [room_integral (by fun_prop),setIntegral_congr_fun measurableSet_Ioo he,integral_mul_const,
      setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le hr.le,beta_nat,
      Fin.sum_univ_succ,Fin.prod_univ_succ]
    change _ = r^(n+1+d+(b 0+∑ j, e j))*d.factorial*
      ((b 0).factorial*∏ j, (e j).factorial:ℕ) /
      (n+1+d+(b 0+∑ j, e j)).factorial
    rw [show n+1+d+(b 0+∑ j, e j)=b 0+k+1 by dsimp [k];omega,Nat.cast_mul]
    have := Nat.factorial_pos k
    have := Nat.factorial_pos (b 0+k+1)
    field_simp

def monomial (b : Tuple (n+1)) (y : Space (n+1)) := ∏ j, y j^b j

theorem simplex_moment (b : Tuple (n+1)) :
    (∫ x in simplex n, monomial b (bary x)) =
      ((∏ j, (b j).factorial:ℕ):ℝ)/(n+∑ j, b j).factorial := by
  simp only [monomial,Fin.prod_univ_succ,Fin.sum_univ_succ,bary,Fin.cons_zero,Fin.cons_succ,
    simplex,← add_assoc]
  rw [room_moment (by norm_num) (b 0) (fun j => b j.succ),one_pow,one_mul,Nat.cast_mul]

theorem simplex_volume (n : ℕ) : volume.real (simplex n) = 1/(n.factorial:ℝ) := by
  simpa [monomial,setIntegral_const] using simplex_moment (n:=n) (fun _ => 0)

end K3.Gram.Grid
end

section
/-! Scale all barycentric coordinates by 840. For a monomial
the moment comparison then uses only integers. -/
open Finset
namespace K3.Gram.Grid

def scaled (n k j : ℕ) := numerator n k j * (840 / denom n k)

def testMoment {n : ℕ} (b : Tuple (n+1)) :=
  let d := ∑ i, b i
  decide (d ≤ 5 →
    (∑ k ∈ range (length n), weight n k * ↑(∏ i : Fin (n+1), scaled n k i ^ b i)) *
      (n+d).factorial =
      (denominator n : ℤ)*840^d*n.factorial*(∏ i, (b i).factorial:ℕ))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem moments_low :
    (∀ a b : Fin 6, testMoment (n:=1) ![a.val,b.val] = true) ∧
    (∀ a b c : Fin 6, testMoment (n:=2) ![a.val,b.val,c.val] = true) ∧
    (∀ a b c d : Fin 6, testMoment (n:=3) ![a.val,b.val,c.val,d.val] = true) := by
  decide +kernel

theorem weight_budget {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 3) :
    (∑ k ∈ range (length n), |weight n k|) ≤ 6*(denominator n:ℤ) := by
  interval_cases n <;> decide +kernel

theorem rule_ok {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 3) :
    ∀ k : Fin (length n), 0 < denom n k ∧ (840 / denom n k)*denom n k = 840 ∧
      ∑ i : Fin (n+1), scaled n k i = 840 := by
  interval_cases n <;> decide +kernel

end K3.Gram.Grid
end

noncomputable section
open MeasureTheory Finset
namespace K3.Gram.Grid


def Dim (n : ℕ) := 1 ≤ n ∧ n ≤ 3

def lambda (n k : ℕ) : Space (n+1) := fun j => (scaled n k j:ℝ)/840
def quadrature (n : ℕ) (f : Space (n+1) → ℝ) :=
  (∑ k ∈ range (length n), (weight n k:ℝ)*f (lambda n k))/(denominator n:ℝ)
def average (n : ℕ) (f : Space (n+1) → ℝ) :=
  (n.factorial:ℝ) * ∫ x in simplex n, f (bary x)

variable {n k : ℕ}

theorem den_pos (n : ℕ) : 0 < (denominator n:ℝ) := by
  unfold denominator;split_ifs <;> norm_num

theorem lambda_sum (hn : Dim n) (hk : k < length n) : ∑ j, lambda n k j = 1 := by
  rw [show (∑ j, lambda n k j) = ((∑ j : Fin (n+1), scaled n k j:ℕ):ℝ)/840 by
    simp only [lambda,← sum_div,Nat.cast_sum],
    (rule_ok hn.1 hn.2 ⟨k,hk⟩).2.2]
  norm_num

theorem test_low {b : Tuple (n+1)} (hn : Dim n) (hb : ∑ i, b i ≤ 5) : testMoment b = true := by
  have H (i : Fin (n+1)) : b i < 6 := by
    exact lt_of_le_of_lt (single_le_sum (f:=b) (fun _ _ => Nat.zero_le _) (mem_univ i))
      (Nat.lt_succ_of_le hb)
  rcases hn with ⟨hl,hr⟩
  interval_cases n
  · rw [show b = ![b 0,b 1] by ext j;fin_cases j <;> rfl]
    exact moments_low.1 ⟨_,H _⟩ ⟨_,H _⟩
  · rw [show b = ![b 0,b 1,b 2] by ext j;fin_cases j <;> rfl]
    exact moments_low.2.1 ⟨_,H _⟩ ⟨_,H _⟩ ⟨_,H _⟩
  · rw [show b = ![b 0,b 1,b 2,b 3] by ext j;fin_cases j <;> rfl]
    exact moments_low.2.2 ⟨_,H _⟩ ⟨_,H _⟩ ⟨_,H _⟩ ⟨_,H _⟩

theorem exact_monomial {b : Tuple (n+1)} (hn : Dim n) (hb : ∑ i, b i ≤ 5) :
    average n (monomial b) = quadrature n (monomial b) := by
  have he := (of_decide_eq_true (test_low hn hb)) hb
  have ht := congrArg (Int.cast (R:=ℝ)) he
  push_cast at ht
  rw [average,simplex_moment,quadrature]
  simp only [monomial,lambda,div_pow,prod_div_distrib,Nat.cast_prod,prod_pow_eq_pow_sum,
    ← mul_div_assoc,← sum_div]
  have := den_pos n
  have := Nat.factorial_pos (n+∑ i, b i)
  field_simp
  linarith only [ht]

end K3.Gram.Grid
end

/-! A degree filtration on functions of the barycentric
coordinates. Only addition, multiplication and constants are needed. -/
noncomputable section
open MeasureTheory Finset
namespace K3.Gram.Grid


abbrev Expr (n : ℕ) := Space (n+1) → ℝ

inductive Degree (n : ℕ) : ℕ → Expr n → Prop where
  | mono {d} (b : Tuple (n+1)) (h : ∑ j, b j ≤ d) : Degree n d (monomial b)
  | scale {d f} (c : ℝ) (hf : Degree n d f) : Degree n d (fun x => c*f x)
  | add {d f g} (hf : Degree n d f) (hg : Degree n d g) : Degree n d (fun x => f x + g x)

variable {n d e : ℕ} {f g : Expr n}

theorem Degree.cont (hf : Degree n d f) : Continuous f := by
  induction hf with
  | mono b h => unfold monomial;fun_prop
  | scale c _ ih => exact continuous_const.mul ih
  | add _ _ ih ih' => exact ih.add ih'

theorem Degree.const (c : ℝ) : Degree n d (fun _ => c) := by
  simpa [monomial] using
    scale c (mono (n:=n) (d:=d) (fun _ => 0) (by simp))

theorem Degree.coord (j : Fin (n+1)) : Degree n 1 (fun x => x j) := by
  have h : monomial (n:=n) (fun i => if j=i then 1 else 0) = fun x => x j := by
    funext x
    rw [monomial,prod_eq_single j]
    · simp
    · intro i _ hi;simp [Ne.symm hi]
    · simp
  rw [← h]
  exact mono _ (by simp)

theorem Degree.mul (hf : Degree n d f) (hg : Degree n e g) :
    Degree n (d+e) (fun x => f x*g x) := by
  induction hf with
  | scale c _ ih => simpa only [mul_assoc] using scale c ih
  | add _ _ ih ih' => simpa only [add_mul] using add ih ih'
  | mono b hb =>
    induction hg with
    | scale c _ ih => simpa only [mul_left_comm (monomial b _) c] using scale c ih
    | add _ _ ih ih' => simpa only [mul_add] using add ih ih'
    | mono a ha =>
      have t := Nat.add_le_add hb ha
      rw [← sum_add_distrib] at t
      have h := mono (n:=n) (fun j => b j+a j) t
      unfold monomial at h ⊢
      simpa only [pow_add,prod_mul_distrib] using h

theorem Degree.power (hf : Degree n 1 f) (k : ℕ) : Degree n k (fun x => f x^k) := by
  induction k with
  | zero => simpa only [pow_zero] using (const (n:=n) (d:=0) 1)
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem Degree.sum {ι : Type*} {v : Finset ι} {F : ι → Expr n}
    (h : ∀ i ∈ v, Degree n d (F i)) : Degree n d (fun x => ∑ i ∈ v, F i x) := by
  classical
  induction v using Finset.induction_on with
  | empty => simpa only [sum_empty] using (const (n:=n) (d:=d) 0)
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem Degree.prod {ι : Type*} (v : Finset ι) {F : ι → Expr n} {k : ι → ℕ}
    (h : ∀ i, Degree n (k i) (F i)) :
    Degree n (∑ i ∈ v, k i) (fun x => ∏ i ∈ v, F i x) := by
  classical
  induction v using Finset.induction_on with
  | empty => simp only [prod_empty,sum_empty];exact const 1
  | @insert a s ha ih =>
    simp only [sum_insert ha,prod_insert ha]
    exact (h a).mul ih

end K3.Gram.Grid
end

/-! Degree five is exact. The norm of the rule is at most six,
so the same uniform error at the nodes and in the interior
costs a factor of at most seven. -/
noncomputable section
open MeasureTheory Finset
namespace K3.Gram.Grid


def observe (n : ℕ) (v : ℕ → ℝ) :=
  (∑ k ∈ range (length n), (weight n k:ℝ)*v k)/(denominator n:ℝ)

variable {n d : ℕ} {f : Expr n} {C : ℝ}

theorem simplex_finite (n : ℕ) : volume (simplex n) < ⊤ :=
  (measure_mono (room_le _ _)).trans_lt measure_Icc_lt_top

theorem Degree.int (hf : Degree n d f) :
    IntegrableOn (fun x => f (bary x)) (simplex n) :=
  room_int (hf.cont.comp (continuous_pi cont_bary)) _

theorem Degree.exact_rule (hn : Dim n) (hf : Degree n d f) (hd : d ≤ 5) :
    average n f = quadrature n f := by
  induction hf with
  | mono b hb => exact exact_monomial hn (hb.trans hd)
  | scale c _ ih =>
    rw [average,quadrature] at ih ⊢
    simp only [integral_const_mul,mul_left_comm (weight _ _:ℝ) c,← mul_sum,mul_div_assoc c,
      mul_left_comm (n.factorial:ℝ) c,ih]
  | add hf hg ih ih' =>
    rw [average,quadrature] at ih ih' ⊢
    simp only [integral_add hf.int hg.int,mul_add,sum_add_distrib,add_div,ih,ih']

theorem average_error {g : Expr n} (hg : IntegrableOn (fun x => g (bary x)) (simplex n))
    (hf : Degree n d f) (h : ∀ x ∈ simplex n, |g (bary x) - f (bary x)| ≤ C) :
    |average n g - average n f| ≤ C := by
  rw [average,average,← mul_sub,← integral_sub hg hf.int,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have he := norm_setIntegral_le_of_norm_le_const (f:=fun x => g (bary x)-f (bary x))
    (C:=C) (simplex_finite n) (by simpa only [Real.norm_eq_abs] using h)
  rw [Real.norm_eq_abs,simplex_volume] at he
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n.factorial)).trans ?_
  have := Nat.factorial_pos n
  exact le_of_eq (by field_simp)

theorem observe_error {g : ℕ → ℝ} (hn : Dim n) (hc : 0 ≤ C)
    (h : ∀ k < length n, |f (lambda n k) - g k| ≤ C) :
    |quadrature n f - observe n g| ≤ 6*C := by
  rw [quadrature,observe,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos (den_pos n),
    div_le_iff₀ (den_pos n)]
  apply (abs_sum_le_sum_abs _ _).trans
  have he : (∑ k ∈ range (length n), |(weight n k:ℝ)|) ≤ 6*denominator n := by
    exact_mod_cast weight_budget hn.1 hn.2
  rw [mul_right_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right he hc)
  rw [sum_mul]
  exact sum_le_sum fun k hk => by
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (h k (mem_range.mp hk)) (abs_nonneg _)

end K3.Gram.Grid
end
