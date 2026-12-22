import K3.Quadrature.Gram
import K3.LargeValues.PressureCertificate
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Eval

/-! # The two delayed densities on each cell -/

/-! Each grid cell is scaled to [0,1]. At the delay threshold
the right-hand value is used. -/
noncomputable section
open MeasureTheory Filter
open scoped Interval
namespace K3.Gram.Grid

def point (i : ℕ) (u : ℝ) := ((i:ℝ)+u)/800
def threshold (p : ℕ) := (p:ℝ)/800

def primitive (f : ℝ → ℝ) (x : ℝ) := ∫ y in (0:ℝ)..x, f y

variable {i p : ℕ} {t a u x : ℝ} {f : ℝ → ℝ}

theorem t_pos (hp : 0 < p) : 0 < threshold p := by unfold threshold;positivity

theorem point_nonneg (i : ℕ) (hu : 0 ≤ u) : 0 ≤ point i u := by
  unfold point;positivity

theorem point_lt {j : ℕ} (h : i < j) (hu : u < 1) : point i u < threshold j := by
  unfold point threshold
  rw [div_lt_div_iff_of_pos_right (by norm_num)]
  linarith only [hu,show (i:ℝ)+1 ≤ j by exact_mod_cast h]

theorem point_above (h : p ≤ i) (hu : 0 ≤ u) : threshold p ≤ point i u := by
  unfold point threshold
  rw [div_le_div_iff_of_pos_right (by norm_num)]
  exact (Nat.cast_le.mpr h).trans (le_add_of_nonneg_right hu)

theorem point_below (h : i < 800) (hu : u ≤ 1) : point i u ≤ 1 := by
  rw [point,div_le_one (by norm_num)]
  linarith only [hu,show (i:ℝ)+1 ≤ 800 by exact_mod_cast h]

theorem adj (i : ℕ) : point (i+1) 0 = point i 1 := by simp [point]

theorem past_eq (ht : 0 < t) (hx : x ∈ Set.Icc t 1) (f : ℝ → ℝ) :
    past t f x = primitive f (x-t) := by
  have h0 := sub_nonneg.mpr hx.1
  have h1 : x-t ≤ 1 := by linarith only [hx.2,ht]
  have he : (fun y => f y * flat t (x-y)) = (Set.Icc (x-1) (x-t)).indicator f := by
    funext y
    have ha : t ≤ x-y ∧ x-y ≤ 1 ↔ x-1 ≤ y ∧ y ≤ x-t := by
      constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith
    simp only [flat,Set.indicator,Set.mem_Icc,ha,mul_ite,mul_one,mul_zero]
  have hs : Set.Icc (0:ℝ) 1 ∩ Set.Icc (x-1) (x-t) = Set.Icc 0 (x-t) := by
    ext y
    simp only [Set.mem_inter_iff,Set.mem_Icc]
    exact ⟨fun h => ⟨h.1.1,h.2.2⟩,
      fun h => ⟨⟨h.1,h.2.trans h1⟩,by linarith only [hx.2,h.1],h.2⟩⟩
  rw [past,unit,he,setIntegral_indicator measurableSet_Icc,hs,primitive,
    intervalIntegral.integral_of_le h0,integral_Icc_eq_integral_Ioc]

theorem cell_eq (hf : DDE (threshold p) a f) (hp : 0 < p) (hi : p ≤ i)
    (h : i < 800) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (i+u)*f (point i u) = a*(800+800*primitive f (point (i-p) u)) := by
  have hx : point i u ∈ Set.Icc (threshold p) 1 := ⟨point_above hi hu.1,point_below h hu.2⟩
  have h1 := hf.on (t_pos hp) hx
  have h2 : point i u - threshold p = point (i-p) u := by
    unfold point threshold
    rw [Nat.cast_sub hi]
    ring
  rw [past_eq (t_pos hp) hx,h2] at h1
  have he : (i:ℝ)+u = 800*point i u := by rw [point];ring
  rw [he,mul_assoc,h1]
  ring

end K3.Gram.Grid
end

/-! An error in the delay integral of at most (i-p+u)E and a
residual of at most pE give a pointwise error at most E. -/
noncomputable section
open MeasureTheory Filter
open scoped Interval
namespace K3.Gram.Grid

variable {i p : ℕ} {a u E : ℝ} {f : ℝ → ℝ}
  {A : ℕ → ℝ → ℝ} {F : ℕ → ℝ}

structure Model (p : ℕ) (a E : ℝ) (A : ℕ → ℝ → ℝ) (F : ℕ → ℝ) : Prop where
  cont : ∀ i, Continuous (A i)
  low : ∀ i < p, A i = 0
  initial : F 0 = 0
  next : ∀ i < 800, F (i+1) = F i + primitive (A i) 1
  residual : ∀ i < 800, p ≤ i → ∀ u ∈ Set.Icc (0:ℝ) 1,
    |(i+u)*A i u - a*(800+F (i-p)+primitive (A (i-p)) u)| ≤ p*E

theorem interval_nice (h : Nice f) (a b : ℝ) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  have : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
    isFiniteMeasure_restrict.mpr
      (lt_of_le_of_lt (measure_mono (Set.Ioc_subset_Icc_self)) isCompact_Icc.measure_lt_top).ne
  exact h.integrable _

theorem cell_integral (hf : Nice f) (i : ℕ) (u : ℝ) :
    800*primitive f (point i u) =
      800*primitive f (point i 0) + primitive (fun x => f (point i x)) u := by
  have he (x : ℝ) : point i x = (i:ℝ)/800 + x/800 := add_div _ _ _
  unfold primitive
  simp only [he]
  rw [intervalIntegral.integral_comp_add_div f (by norm_num : (800:ℝ) ≠ 0) (i/800),
    smul_eq_mul,← mul_add,intervalIntegral.integral_add_adjacent_intervals
      (interval_nice hf _ _) (interval_nice hf _ _)]

theorem first_cells (hf : DDE (threshold p) a f) (hm : Model p a E A F)
    (hi' : i < 800) (hi : i < p) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    800*primitive f (point i u) = F i + primitive (A i) u := by
  have hv : point i u ≤ threshold p := by
    rw [point,threshold,div_le_div_iff_of_pos_right (by norm_num)]
    linarith only [hu.2,show (i:ℝ)+1 ≤ p by exact_mod_cast hi]
  have hz : primitive f (point i u) = 0 := by
    rw [primitive,intervalIntegral.integral_of_le (point_nonneg _ hu.1),integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_zero_of_forall_eq_zero fun _ h =>
      hf.off (fun h' => (h.2.trans_le hv).not_ge h'.1)
  have h0 : F i = 0 := by
    clear hv hz
    induction i with
    | zero => exact hm.initial
    | succ j ih =>
      rw [hm.next j (by omega),ih (by omega) (by omega),hm.low j (by omega)]
      simp [primitive]
  rw [hz,h0,hm.low i hi]
  simp [primitive]

theorem model_step (hf : DDE (threshold p) a f) (hm : Model p a E A F) (hs : |a| = 1)
    (hp : 0 < p) (hi : i < 800) (ht : p ≤ i) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hprev : |800*primitive f (point (i-p) u) - (F (i-p)+primitive (A (i-p)) u)| ≤
      ((i-p:ℕ)+u)*E) :
    |f (point i u) - A i u| ≤ E := by
  have hi' : 0 < i := hp.trans_le ht
  have h0 : 0 < (i:ℝ)+u := add_pos_of_pos_of_nonneg (by positivity) hu.1
  have hx := (hm.residual i hi ht u hu)
  apply le_of_mul_le_mul_left _ h0
  have he : (i+u)*(f (point i u)-A i u) =
      a*(800*primitive f (point (i-p) u) - (F (i-p)+primitive (A (i-p)) u)) -
      ((i+u)*A i u - a*(800+F (i-p)+primitive (A (i-p)) u)) := by
    rw [mul_sub,cell_eq hf hp ht hi hu]
    ring
  rw [← abs_of_pos h0,← abs_mul,he,abs_of_pos h0]
  apply (abs_sub _ _).trans
  rw [abs_mul,hs,one_mul]
  apply (add_le_add hprev hx).trans_eq
  rw [Nat.cast_sub ht]
  ring

end K3.Gram.Grid
end

noncomputable section
open MeasureTheory Filter
open scoped Interval
namespace K3.Gram.Grid

variable {i p : ℕ} {a u E : ℝ} {f : ℝ → ℝ}
  {A : ℕ → ℝ → ℝ} {F : ℕ → ℝ}

theorem nice_cell (hf : Nice f) (i : ℕ) : Nice (fun x => f (point i x)) :=
  hf.comp (by unfold point;fun_prop)

theorem primitive_error (hf : Nice f) (ha : Continuous (A i))
    (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hz : ∀ x ∈ Set.Icc (0:ℝ) 1, |f (point i x) - A i x| ≤ E) :
    |primitive (fun x => f (point i x)) u - primitive (A i) u| ≤ u*E := by
  unfold primitive
  rw [← intervalIntegral.integral_sub (interval_nice (nice_cell hf i) _ _) (ha.intervalIntegrable _ _),
    ← Real.norm_eq_abs]
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C:=E) ?_)
  · rw [sub_zero,abs_of_nonneg hu.1,mul_comm]
  · intro x hx
    rw [Set.uIoc_of_le hu.1] at hx
    rw [Real.norm_eq_abs]
    exact hz x ⟨hx.1.le,hx.2.trans hu.2⟩

theorem accumulated (hf : DDE (threshold p) a f) (hm : Model p a E A F) (hs : |a| = 1)
    (hp : 0 < p) (he : 0 ≤ E) (hi : i < 800) (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    |800*primitive f (point i u) - (F i + primitive (A i) u)| ≤ ((i:ℝ)+u)*E := by
  induction i using Nat.strong_induction_on generalizing u with
  | ind i ih =>
    rcases lt_or_ge i p with h|h
    · rw [first_cells hf hm hi h hu,sub_self,abs_zero]
      exact mul_nonneg (add_nonneg (Nat.cast_nonneg _) hu.1) he
    have hz (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : |f (point i x)-A i x| ≤ E :=
      model_step hf hm hs hp hi h hx (ih (i-p) (by omega) (by omega) x hx)
    have he0 : |800*primitive f (point i 0) - F i| ≤ i*E := by
      obtain _|j := i
      · omega
      have ht := ih j (by omega) (by omega) 1 ⟨zero_le_one,le_rfl⟩
      rwa [adj,hm.next j (by omega),Nat.cast_succ]
    rw [cell_integral hf.nice i u,add_sub_add_comm,add_mul]
    exact (abs_add_le _ _).trans
      (add_le_add he0 (primitive_error hf.nice (hm.cont i) hu hz))

theorem Model.approx (hm : Model p a E A F) (hf : DDE (threshold p) a f) (hs : |a| = 1)
    (hp : 0 < p) (he : 0 ≤ E) (hi : i < 800) (hl : p ≤ i)
    (hu : u ∈ Set.Icc (0:ℝ) 1) : |f (point i u)-A i u| ≤ E :=
  model_step hf hm hs hp hi hl hu (accumulated hf hm hs hp he (by omega) u hu)

end K3.Gram.Grid
end

section
/-! Degree-five polynomials in 2u-1. The common denominator 120
clears the powers in the antiderivative as well as the factor 2. -/
open Finset MeasureTheory
namespace K3.Gram.Grid

def B : ℕ := 2^56
noncomputable def E : ℝ := 1/2^29

theorem b_pos : 0 < (B:ℝ) := by norm_num [B]
theorem e_pos : 0 < E := by norm_num [E]

abbrev Coeff := ℕ → ℤ

def addI (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => addI f n + f n

theorem addI_eq (f : ℕ → ℤ) (n : ℕ) : addI f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [addI]
  | succ n ih => rw [addI,ih,sum_range_succ]

def anti (c : Coeff) (k : ℕ) : ℤ := (↑(60/(k+1):ℕ):ℤ)*c k
def midArea (c : Coeff) := addI (fun k => anti c k * (-1)^k) 6
def area (c : Coeff) := midArea c + addI (anti c) 6

noncomputable section
def polynomial (c : Coeff) (u : ℝ) :=
  ∑ k ∈ range 6, ((c k:ℝ)/B)*(2*u-1)^k

def sum6 (c : Coeff) (w : ℝ) := ∑ k ∈ range 6, (c k:ℝ)*w^k

theorem polynomial_cont (c : Coeff) : Continuous (polynomial c) := by
  unfold polynomial;fun_prop

theorem polynomial_eq (c : Coeff) (u : ℝ) :
    polynomial c u = sum6 c (2*u-1)/B := by
  rw [polynomial,sum6,sum_div]
  exact sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _

theorem anti_cast (c : Coeff) {k : ℕ} (hk : k < 6) :
    (anti c k:ℝ) = (60/((k:ℝ)+1))*(c k:ℝ) := by
  have hd : (k+1) ∣ 60 := by interval_cases k <;> decide
  rw [anti,Int.cast_mul,Int.cast_natCast,Nat.cast_div_charZero hd,Nat.cast_add,
    Nat.cast_one,Nat.cast_ofNat]

theorem primitive_polynomial (c : Coeff) (u : ℝ) :
    120*B*primitive (polynomial c) u =
      (midArea c:ℝ) + (2*u-1)*sum6 (anti c) (2*u-1) := by
  have hb := b_pos
  have hc (k : ℕ) (_ : k ∈ range 6) :
      IntervalIntegrable (fun x : ℝ => ((c k:ℝ)/B)*(2*x-1)^k) volume 0 u :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  simp only [primitive,polynomial]
  rw [intervalIntegral.integral_finsetSum hc,mul_sum,midArea,addI_eq,Int.cast_sum,
    sum6,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_sub
    (fun x : ℝ => x^k) (by norm_num : (2:ℝ) ≠ 0),smul_eq_mul,integral_pow,
    Int.cast_mul,anti_cast c (mem_range.mp hk),Int.cast_pow,Int.cast_neg,Int.cast_one,
    mul_zero,zero_sub,pow_succ,pow_succ]
  have : 0 < (k:ℝ)+1 := by positivity
  field_simp
  ring

theorem area_eq (c : Coeff) : (area c:ℝ) = 120*B*primitive (polynomial c) 1 := by
  rw [primitive_polynomial]
  norm_num [sum6,area,addI_eq]

end
end K3.Gram.Grid
end

section
/-! The coefficient residual is checked through degree six,
even though the model itself has degree five. -/
open Finset
namespace K3.Gram.Grid

def mainCoeff (i : ℕ) (c : Coeff) (k : ℕ) := (120*(i:ℤ)+60)*c k
def lowerCoeff (s : ℤ) (c v : Coeff) (k : ℕ) := 60*c k-s*anti v k
def force (s r : ℤ) (v : Coeff) := s*(120*800*(B:ℤ)+r+midArea v)
def residual (i : ℕ) (s r : ℤ) (c v : Coeff) (k : ℕ) :=
  (if k < 6 then mainCoeff i c k else 0) +
    (if k = 0 then -force s r v else lowerCoeff s c v (k-1))

def errorI (i : ℕ) (s r : ℤ) (c v : Coeff) :=
  addI (fun k => |residual i s r c v k|) 7

def resOK (p i : ℕ) (s r : ℤ) (c v : Coeff) :=
  decide (errorI i s r c v * 2^29 ≤ 120*(p:ℤ)*B)

noncomputable section

theorem sum_main (i : ℕ) (c : Coeff) (y : ℝ) :
    sum6 (mainCoeff i c) y = (120*(i:ℝ)+60)*sum6 c y := by
  simp only [sum6,mainCoeff,Int.cast_mul,Int.cast_add,Int.cast_ofNat,Int.cast_natCast,
    mul_sum,mul_assoc]

theorem sum_lower (s : ℤ) (c v : Coeff) (y : ℝ) :
    sum6 (lowerCoeff s c v) y = 60*sum6 c y - s*sum6 (anti v) y := by
  simp only [sum6,lowerCoeff,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,sub_mul,sum_sub_distrib,
    mul_sum,mul_assoc]

theorem residual_sum (i : ℕ) (s r : ℤ) (c v : Coeff) (y : ℝ) :
    (∑ k ∈ range 7, (residual i s r c v k:ℝ)*y^k) =
      sum6 (mainCoeff i c) y + (y*sum6 (lowerCoeff s c v) y-force s r v) := by
  simp only [residual,Int.cast_add,add_mul,sum_add_distrib]
  congr 1
  · rw [sum_range_succ _ 6,ite_eq_right (lt_irrefl _),Int.cast_zero,zero_mul,add_zero]
    exact sum_congr rfl fun _ h => by rw [ite_eq_left (mem_range.mp h)]
  · rw [sum_range_succ' _ 6,sum6,mul_sum,ite_eq_left rfl,Int.cast_neg,pow_zero,
      mul_one,sub_eq_add_neg]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [ite_eq_right (Nat.succ_ne_zero k),Nat.add_sub_cancel,pow_succ]
    ring

theorem residual_identity (i : ℕ) (s r : ℤ) (c v : Coeff) (u : ℝ) :
    (∑ k ∈ range 7, (residual i s r c v k:ℝ)*(2*u-1)^k) =
      120*B*((i+u)*polynomial c u - s*(800+(r:ℝ)/(120*B)+primitive (polynomial v) u)) := by
  have hb := b_pos
  have hx := primitive_polynomial v u
  rw [residual_sum,sum_main,sum_lower,polynomial_eq,force]
  push_cast
  field_simp
  linear_combination s * hx

theorem residual_bound {p i : ℕ} {s r : ℤ} {c v : Coeff} (h : resOK p i s r c v = true)
    {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    |(i+u)*polynomial c u - s*(800+(r:ℝ)/(120*B)+primitive (polynomial v) u)| ≤ p*E := by
  have ht : errorI i s r c v * 2^29 ≤ 120*(p:ℤ)*B := of_decide_eq_true h
  have h1 := Int.cast_le (R:=ℝ) |>.mpr ht
  push_cast at h1
  have hv : (errorI i s r c v:ℝ) ≤ 120*B*(p*E) := by
    rw [E]
    linarith only [h1]
  have hb : 0 < 120*(B:ℝ) := mul_pos (by norm_num) b_pos
  apply le_of_mul_le_mul_left _ hb
  conv_lhs => lhs;rw [← abs_of_pos hb]
  rw [← abs_mul,← residual_identity]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ hv
  rw [errorI,addI_eq,Int.cast_sum]
  refine sum_le_sum fun k _ => ?_
  rw [abs_mul,abs_pow,Int.cast_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _)
    (by rw [abs_le];constructor <;> linarith only [hu.1,hu.2]))

end
end K3.Gram.Grid
end

section
/-! Six columns of signed coefficients, followed by the running
integral. Each row occupies one field in each column. -/
open Finset
namespace K3.Gram.Grid

abbrev Chart := List ℕ

def radix : ℕ := 2^160
def field (v i : ℕ) := (v >>> (160*i)) % radix
def word (v : Chart) (k : ℕ) := v[k]?.getD 0
def coeff (v : Chart) (i k : ℕ) := (field (word v k) i:ℤ)-2^62
def prefixI (v : Chart) (i : ℕ) := (field (word v 6) i:ℤ)-2^95
def smallOK (p i : ℕ) (c : Coeff) := Mask.Exact.allBelow (fun k => decide
  (|c k| * p*(2*(p:ℤ))^k ≤ 800*(B:ℤ) ∧ (p ≤ i ∨ c k = 0))) 6

def rowOK (p : ℕ) (s : ℤ) (v : Chart) (i : ℕ) :=
  let c := coeff v i
  smallOK p i c &&
    decide (addI (fun k => |c (k+1)|) 5 ≤ s*c 0 ∧
      prefixI v (i+1) = prefixI v i + area c) &&
    (i < p || resOK p i s (prefixI v (i-p)) c (coeff v (i-p)))

def check (p : ℕ) (s : ℤ) (v : Chart) :=
  (prefixI v 0 == 0) && Mask.Exact.allBelow (rowOK p s v) 800

variable {p i k : ℕ} {s : ℤ} {v : Chart}

structure Verified (p : ℕ) (s : ℤ) (v : Chart) : Prop where
  min : 60 ≤ p
  max : p ≤ 266
  sign : |s| = 1
  initial : prefixI v 0 = 0
  small : ∀ i < 800, ∀ k < 6, |coeff v i k| * p*(2*(p:ℤ))^k ≤ 800*(B:ℤ)
  cutoff : ∀ i < 800, i < p → ∀ k < 6, coeff v i k = 0
  positive : ∀ i < 800, addI (fun k => |coeff v i (k+1)|) 5 ≤ s*coeff v i 0
  next : ∀ i < 800, prefixI v (i+1) = prefixI v i + area (coeff v i)
  residual : ∀ i < 800, p ≤ i → resOK p i s (prefixI v (i-p)) (coeff v i) (coeff v (i-p)) = true

theorem checked (hp : 60 ≤ p) (hp' : p ≤ 266) (hs : |s| = 1) (h : check p s v = true) :
    Verified p s v := by
  rw [check,Bool.and_eq_true,beq_iff_eq] at h
  have he (i : ℕ) (hi : i < 800) := Mask.Exact.all_ok h.2 hi
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at he
  refine ⟨hp,hp',hs,h.1,?_,?_,fun i hi => (he i hi).1.2.1,fun i hi => (he i hi).1.2.2,?_⟩
  · intro i hi k hk
    exact (of_decide_eq_true (Mask.Exact.all_ok (he i hi).1.1 hk)).1
  · intro i hi ht k hk
    exact (of_decide_eq_true (Mask.Exact.all_ok (he i hi).1.1 hk)).2.resolve_left ht.not_ge
  · intro i hi ht
    exact (he i hi).2.resolve_left ht.not_gt

noncomputable def running (v : Chart) (i : ℕ) := (prefixI v i:ℝ)/(120*B)

theorem Verified.model (h : Verified p s v) :
    Model p s E (fun i => polynomial (coeff v i)) (running v) := by
  refine ⟨fun _ => polynomial_cont _,?_,?_,?_,?_⟩
  · intro i hi
    have hu := h.max
    funext x
    exact sum_eq_zero fun k hk => by rw [h.cutoff i (by omega) hi k (mem_range.mp hk),
      Int.cast_zero,zero_div,zero_mul]
  · simp [running,h.initial]
  · intro i hi
    rw [running,h.next i hi,Int.cast_add,area_eq,add_div,running]
    rw [mul_div_cancel_left₀ _ (by have := b_pos; positivity)]
  · intro i hi ht u hu
    exact residual_bound (h.residual i hi ht) hu

theorem Verified.approx (h : Verified p s v) (hi : i < 800) (hl : p ≤ i)
    {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    |density (threshold p) s (point i u) - polynomial (coeff v i) u| ≤ E := by
  have ht : 0.075 ≤ threshold p := by
    rw [threshold,le_div_iff₀ (by norm_num)]
    linarith only [show (60:ℝ) ≤ p by exact_mod_cast h.min]
  exact h.model.approx (density_dde ht _) (by exact_mod_cast h.sign)
    (lt_of_lt_of_le (by decide) h.min) e_pos.le hi hl hu

end K3.Gram.Grid
end

section
/-! Search by successive cancellation in the residual. Only the
verified integer bounds, not the recurrence used here, matter for
the proof. -/
namespace K3.Gram.Grid

abbrev Row := Array ℤ × ℤ

def rnd (n d : ℤ) := (n+d/2)/d

def suggest (j : ℕ) (s : ℤ) (past : Row) : Array ℤ := Id.run do
  let v := fun k : ℕ => past.1[k]?.getD 0
  let d := 120*(j:ℤ)+60
  let mut b := rnd (force s past.2 v) d
  let mut a := #[b]
  for k in [0:5] do
    b := rnd (s*anti v k - 60*b) d
    a := a.push b
  return a

def proposed (p : ℕ) (s : ℤ) : Chart := Id.run do
  let mut rows : Array Row := #[]
  let mut r := (0:ℤ)
  for i in [0:800] do
    let a := if i < p then #[] else suggest i s (rows[i-p]?.getD (#[],0))
    rows := rows.push (a,r)
    r := r + area (fun k => a[k]?.getD 0)
  let all := rows.push (#[],r)
  let row := fun i : ℕ => all[i]?.getD (#[],0)
  return ((List.range 6).map (fun k => Mask.Exact.compress 800 160
    (fun i => ((row i).1[k]?.getD 0 + (2:ℤ)^62).toNat))) ++
    [Mask.Exact.compress 801 160 (fun i => ((row i).2+(2:ℤ)^95).toNat)]

end K3.Gram.Grid
end

section
/-! The two arrays at each threshold are generated at elaboration
time. This keeps the source independent of any binary data files. -/
namespace K3.Gram.Grid

def cutoff (i : ℕ) := 60 + 2*i

set_option maxHeartbeats 100000000
set_option maxRecDepth 30000

private noncomputable def archive : List (Chart × Chart) :=
  eval% (List.range 104).map (fun i => (proposed (cutoff i) 1,proposed (cutoff i) (-1)))

noncomputable def charts (i : ℕ) := archive[i]?.getD ([],[])

def Both (i : ℕ) :=
  Verified (cutoff i) 1 (charts i).1 ∧ Verified (cutoff i) (-1) (charts i).2

theorem validate {i : ℕ} (hi : i < 104) (h1 : check (cutoff i) 1 (charts i).1 = true)
    (h2 : check (cutoff i) (-1) (charts i).2 = true) : Both i := by
  have hp : 60 ≤ cutoff i := by unfold cutoff;omega
  have ht : cutoff i ≤ 266 := by unfold cutoff;omega
  exact ⟨checked hp ht (by norm_num) h1,checked hp ht (by norm_num) h2⟩

def Stock (l r : ℕ) := ∀ i, l ≤ i → i < r → Both i

theorem at_row {i : ℕ} (h : Both i) : Stock i (i+1) := by
  intro j hj hj'
  rwa [show j=i by omega]

theorem combine {i j k : ℕ} (h : Stock i j) (g : Stock j k) : Stock i k := by
  intro l hi hk
  rcases lt_or_ge l j with hl|hl
  · exact h l hi hl
  · exact g l hl hk

end K3.Gram.Grid
end
