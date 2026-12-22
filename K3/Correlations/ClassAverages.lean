import K3.Counting.Distinct
import Mathlib.Algebra.Ring.Periodic

/-! # Reduction to correlations in residue classes -/

/-! The exact identities behind the use of averaging over the exponents.
All shifts are implemented by extending the sequences by zero at negative arguments. -/
noncomputable section
open Finset
namespace K3

def exAvg (L : ℕ) (f : ℕ → ℝ) := (∑ j ∈ Icc 1 L, f j) / (L : ℝ)
def exPair (L : ℕ) (f : ℕ → ℕ → ℝ) := exAvg L fun j => exAvg L (f j)

theorem exAvg_mono {L : ℕ} {f g : ℕ → ℝ} (h : ∀ i ∈ Icc 1 L, f i ≤ g i) :
    exAvg L f ≤ exAvg L g := div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

theorem exPair_mono {L : ℕ} {f g : ℕ → ℕ → ℝ}
    (h : ∀ i ∈ Icc 1 L, ∀ j ∈ Icc 1 L, f i j ≤ g i j) :
    exPair L f ≤ exPair L g := exAvg_mono fun i hi => exAvg_mono (h i hi)

theorem exAvg_const (L : ℕ) (c : ℝ) (hL : 0 < L) : exAvg L (fun _ => c) = c := by
  simp only [exAvg, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  field_simp

theorem exPair_const (L : ℕ) (c : ℝ) (hL : 0 < L) : exPair L (fun _ _ => c) = c := by
  simp only [exPair, exAvg_const L c hL]

theorem exAvg_add (L : ℕ) (f g : ℕ → ℝ) :
    exAvg L (fun j => f j + g j) = exAvg L f + exAvg L g := by
  rw [exAvg, sum_add_distrib, add_div]; rfl

theorem exAvg_sub (L : ℕ) (f g : ℕ → ℝ) :
    exAvg L (fun j => f j - g j) = exAvg L f - exAvg L g := by
  rw [exAvg, sum_sub_distrib, sub_div]; rfl

theorem exAvg_mul (L : ℕ) (f : ℕ → ℝ) (c : ℝ) :
    exAvg L (fun j => c * f j) = c * exAvg L f := by
  rw [exAvg, ← mul_sum, mul_div_assoc]; rfl

theorem exPair_add (L : ℕ) (f g : ℕ → ℕ → ℝ) :
    exPair L (fun i j => f i j + g i j) = exPair L f + exPair L g := by
  simp only [exPair, exAvg_add]

theorem exPair_sub (L : ℕ) (f g : ℕ → ℕ → ℝ) :
    exPair L (fun i j => f i j - g i j) = exPair L f - exPair L g := by
  simp only [exPair, exAvg_sub]

theorem exPair_mul (L : ℕ) (f : ℕ → ℕ → ℝ) (c : ℝ) :
    exPair L (fun i j => c * f i j) = c * exPair L f := by
  simp only [exPair, exAvg_mul]

theorem exPair_diag (L : ℕ) (f : ℕ → ℝ) :
    exPair L (fun i j => if i=j then f i else 0) = exAvg L f / L := by
  unfold exPair exAvg
  rw [← sum_div]
  apply congrArg (fun y : ℝ => y / L / L)
  refine sum_congr rfl fun i hi => ?_
  exact sum_ite_eq_of_mem (Icc 1 L) i (fun _ => f i) hi

theorem exPair_split (L : ℕ) (f : ℕ → ℕ → ℝ) :
    exPair L f = exPair L (fun i j => if i=j then 0 else f i j) +
                    exAvg L (fun i => f i i) / L := by
  rw [← exPair_diag, ← exPair_add]
  congr 1
  funext i j
  by_cases h : i=j
  · subst j; simp
  · simp [h]

theorem exPair_abs_error (L : ℕ) (f g : ℕ → ℕ → ℝ) (δ : ℝ)
    (hL : 0 < L) (h : ∀ i ∈ Icc 1 L, ∀ j ∈ Icc 1 L, |f i j - g i j| ≤ δ) :
    |exPair L f - exPair L g| ≤ δ := by
  rw [← exPair_sub, abs_le]
  exact ⟨(exPair_const L (-δ) hL).symm.le.trans (exPair_mono fun i hi j hj =>
             (abs_le.mp (h i hi j hj)).1),
         (exPair_mono fun i hi j hj => (abs_le.mp (h i hi j hj)).2).trans
             (exPair_const L δ hL).le⟩

def tr (a : ℕ → ℝ) (h m : ℕ) := if h ≤ m then a (m-h) else 0

theorem conv_D (a : ℕ → ℝ) (L n : ℕ) :
    conv a (D L) n = exAvg L (fun j => tr a (2^j) n) := by
  have he (x : ℕ) : (powCount L x : ℝ) = ∑ j ∈ Icc 1 L, if 2^j=x then (1:ℝ) else 0 := by
    rw [sum_boole]
    rfl
  unfold conv D exAvg
  simp_rw [he, ← mul_div_assoc, ← sum_div, mul_sum]
  rw [sum_comm]
  refine congrArg (fun y : ℝ => y / L) (sum_congr rfl fun j _ => ?_)
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range, Nat.lt_succ_iff, tr]

def term (q : ℕ) (a : ℕ → ℝ) (i n : ℕ) := weight q n * tr a (2^i) n

theorem shifted_avg (N L q : ℕ) (a : ℕ → ℝ) (n : ℕ) :
    shifted N L q a n = exAvg L (fun j => term q a j n) := by
  rw [shifted, conv_D]
  exact (exAvg_mul _ _ _).symm

theorem exPair_product (L : ℕ) (f g : ℕ → ℝ) :
    exAvg L f * exAvg L g = exPair L (fun i j => f i * g j) := by
  simp only [exAvg, exPair, ← sum_div, ← mul_sum, ← sum_mul]
  ring

theorem exPair_sum {ι : Type*} (L : ℕ) (s : Finset ι) (f : ι → ℕ → ℕ → ℝ) :
    ∑ k ∈ s, exPair L (f k) = exPair L (fun i j => ∑ k ∈ s, f k i j) := by
  unfold exPair exAvg
  simp_rw [← sum_div]
  rw [sum_comm]
  refine congrArg (fun v : ℝ => v / L / L) (sum_congr rfl fun i _ => ?_)
  exact sum_comm

theorem exPair_div (L : ℕ) (f : ℕ → ℕ → ℝ) (c : ℝ) :
    exPair L f / c = exPair L (fun i j => f i j / c) := by
  simp only [exPair, exAvg, ← sum_div]
  ring

def diffEntry (N L q : ℕ) (a b : ℕ → ℝ) (i j : ℕ) : ℝ :=
  (∑ n ∈ range (cutoff N L+1), term q a i n * term q b j n) / (2*(N:ℝ))

def diffMean (N L q : ℕ) (a b : ℕ → ℝ) : ℝ :=
  exPair L (diffEntry N L q a b)

theorem diffMean_eq (N L q : ℕ) (a b : ℕ → ℝ) :
    diffMean N L q a b =
      (∑ n ∈ range (cutoff N L+1), shifted N L q a n * shifted N L q b n)/(2*(N:ℝ)) := by
  simp only [diffMean, shifted_avg, exPair_product, exPair_sum, exPair_div]
  rfl

theorem primeMean_diff (N q : ℕ) :
    primeMean N q = diffMean N (length N) q (P N) (P N) := by
  rw [diffMean_eq]
  simp only [primeMean, sqMean, shifted, A, sq]

theorem correction_diff (N q : ℕ) :
    correction N q = 2 * diffMean N (length N) q (P N) (model N q) -
      diffMean N (length N) q (model N q) (model N q) := by
  rw [diffMean_eq, diffMean_eq]
  simp only [correction, shifted, A, sq, mul_assoc, sum_sub_distrib, ← mul_sum]
  ring

def sumEntry (N q : ℕ) (a b : ℕ → ℝ) (δ i j : ℕ) : ℝ :=
  tr (conv (term q a i) (term q b j)) δ N / (2*(N:ℝ))

def sumMean (N L q : ℕ) (a b : ℕ → ℝ) (δ : ℕ) :=
  exPair L (sumEntry N q a b δ)

theorem sumMean_eq (N L q : ℕ) (a b : ℕ → ℝ) (δ : ℕ) :
    sumMean N L q a b δ =
      tr (conv (shifted N L q a) (shifted N L q b)) δ N / (2 * (N:ℝ)) := by
  by_cases h : δ ≤ N
  · simp only [sumMean, tr, ite_eq_left h, conv, shifted_avg,
      exPair_product, exPair_sum, exPair_div]
    unfold sumEntry
    simp only [tr, ite_eq_left h, conv]
  · simp [sumMean, sumEntry, tr, h, exPair, exAvg]

def combination (N L q : ℕ) (a b : ℕ → ℝ) : ℝ :=
  exAvg L (fun k => sumMean N L q a b (2^k)) - 0.024 * sumMean N L q a b 0

theorem form_combination (N L q : ℕ) (a b : ℕ → ℝ) :
    form N L (shifted N L q a) (shifted N L q b) = combination N L q a b := by
  simp only [combination, sumMean_eq, form, conv_D, tr, zero_le, ite_true, Nat.sub_zero, exAvg,
    ← sum_div]
  ring

theorem cross_combination (N q : ℕ) :
    cross N q = combination N (length N) q (P N) (model N q) +
      combination N (length N) q (model N q) (P N) -
      combination N (length N) q (model N q) (model N q) := by
  rw [← form_combination, ← form_combination, ← form_combination]
  rfl

end K3
end

/-! The local factors in (3.1) and (3.8). A value at zero of the
singular series is never used. The sum and difference are kept distinct. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace K3

def rho (q : ℕ) (j : ℕ) (x : ZMod q) : ℝ :=
  if allowed q x j then (q:ℝ) / q.totient else 0

def w0 (q : ℕ) (x : ZMod q) := 1 / (density q x + 0.03465)

def localShift (q j : ℕ) (x : ZMod q) := w0 q x * rho q j x

def eulerFactor (Q h p : ℕ) : ℝ :=
  if p.Prime ∧ ¬p ∣ Q then
    (1 - 1 / ((p:ℝ)-1)^2) * (if p ∣ h then ((p:ℝ)-1)/(p-2:ℝ) else 1)
  else 1

def series (Q h : ℕ) : ℝ :=
  if h = 0 then 0 else ∏' p : ℕ, eulerFactor Q h p

def difPower (i j : ℕ) := ((2:ℤ)^i - 2^j).natAbs

def refD (q : ℕ) [NeZero q] (i j : ℕ) : ℝ :=
  if i = j then 0 else
  series (2*q) (difPower i j) *
    average q (fun x => localShift q i x * localShift q j x)

def refS (N q : ℕ) [NeZero q] (δ i j : ℕ) : ℝ :=
  series (2*q) (N - δ - 2^i - 2^j) *
    average q (fun x => localShift q i x * localShift q j ((N : ZMod q) - δ - x))

def refB (q : ℕ) [NeZero q] (i : ℕ) := average q (fun x => w0 q x ^ 2 * rho q i x)

def mainD (N q : ℕ) [NeZero q] := exPair (length N) (refD q)

def mainS (N q δ : ℕ) [NeZero q] := exPair (length N) (refS N q δ)

theorem refD_eq (q i : ℕ) [NeZero q] : refD q i i = 0 := by
  simp [refD]

theorem rho_nonneg (q j : ℕ) (x : ZMod q) : 0 ≤ rho q j x := by
  unfold rho
  split
  · positivity
  · exact le_rfl

theorem refB_nonneg (q j : ℕ) [NeZero q] : 0 ≤ refB q j :=
  sum_nonneg fun a _ => mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (rho_nonneg _ _ _))

theorem rho_period_mean (q : ℕ) (x : ZMod q) :
    exAvg (period q) (fun j => rho q j x) = density q x := by
  simp only [exAvg, rho, ← sum_filter, sum_const, nsmul_eq_mul, density]
  ring

theorem avg_const (q : ℕ) [NeZero q] (v : ℝ) :
    average q (fun _ => v) = v := by
  rw [average, ← sum_mul, average_one, one_mul]

theorem avg_add (q : ℕ) [NeZero q] (f g : ZMod q → ℝ) :
    average q (fun a => f a + g a) = average q f + average q g := by
  simp only [average,mul_add,sum_add_distrib]

theorem avg_sub (q : ℕ) [NeZero q] (f g : ZMod q → ℝ) :
    average q (fun a => f a - g a) = average q f - average q g := by
  simp only [average,mul_sub,sum_sub_distrib]

theorem avg_smul (q : ℕ) [NeZero q] (c : ℝ) (f : ZMod q → ℝ) :
    average q (fun a => c * f a) = c * average q f := by
  unfold average
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem avg_mono {q : ℕ} [NeZero q] {f g : ZMod q → ℝ}
    (h : ∀ a, f a ≤ g a) : average q f ≤ average q g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (by positivity)

theorem avg_avg (q : ℕ) [NeZero q] (L : ℕ) (f : ℕ → ZMod q → ℝ) :
    exAvg L (fun i => average q (f i)) = average q (fun a => exAvg L (fun i => f i a)) := by
  simp only [exAvg,average,← mul_div_assoc,← mul_sum,← sum_div]
  rw [sum_comm (s:=Icc 1 L)]

theorem avg_reflect (q : ℕ) [NeZero q] (f : ZMod q → ℝ) (c : ZMod q) :
    average q (fun x => f (c-x)) = average q f := by
  unfold average
  let e : ZMod q ≃ ZMod q :=
    ⟨(fun x => c-x), (fun x => c-x), sub_sub_cancel c, sub_sub_cancel c⟩
  exact Fintype.sum_equiv e _ _ (fun i => rfl)

/-- Equation (2.9), in a form that only uses a finite probability space. -/
theorem average_reflection (q : ℕ) [NeZero q] (f : ZMod q → ℝ) (m A : ℝ)
    (hm : average q f = m) (ha : average q (fun x => f x ^ 2) ≤ A)
    (c : ZMod q) :
    2*m^2 - A ≤ average q (fun x => f x * f (c-x)) ∧
    average q (fun x => f x * f (c-x)) ≤ A := by
  have hsq : average q (fun x => f (c-x)^2) ≤ A :=
    (avg_reflect q (fun y => f y^2) c).le.trans ha
  have hv : average q (fun x => f (c-x)) = m := (avg_reflect q f c).trans hm
  have h1 := avg_mono (q:=q)
    (f:=fun _ => (0:ℝ))
    (g:=fun x => (f x ^ 2 + f (c-x)^2) + 2*(f x*f (c-x)) -
      4*m*(f x + f (c-x)) + 4*m^2)
    (fun i => by nlinarith only [sq_nonneg (f i + f (c-i) - 2*m)])
  have h2 := avg_mono (q:=q)
    (f:=fun x => 2*(f x*f (c-x))) (g:=fun x => f x ^ 2 + f (c-x)^2)
    (fun i => by nlinarith only [sq_nonneg (f i - f (c-i))])
  simp only [avg_add, avg_sub, avg_const, avg_smul, hv, hm] at h1 h2
  constructor
  · linarith only [h1, hsq, ha]
  · linarith only [h2, hsq, ha]

theorem B_mean_period (q : ℕ) [NeZero q] :
    exAvg (period q) (refB q) = diagonal q := by
  unfold refB diagonal
  rw [avg_avg]
  simp only [exAvg_mul, rho_period_mean, w0]

end K3
end

/-! From the uniform shifted correlations to the two estimates of Proposition 1.
The entries are real finite sums, not independent parameters.
The error on each diagonal entry is allowed to be εL since these entries
occur with total weight 1/L. -/
noncomputable section
open Finset Filter
namespace K3

def shifts (N : ℕ) (δ : ℕ) : Prop :=
  δ = 0 ∨ ∃ j ∈ Icc 1 (length N), δ = 2^j

def MixedSumAt (N q : ℕ) [NeZero q] (ε : ℝ) : Prop :=
  ∀ δ, shifts N δ → ∀ i ∈ Icc 1 (length N), ∀ j ∈ Icc 1 (length N),
    |sumEntry N q (P N) (model N q) δ i j - refS N q δ i j| ≤ ε ∧
    |sumEntry N q (model N q) (P N) δ i j - refS N q δ i j| ≤ ε ∧
    |sumEntry N q (model N q) (model N q) δ i j - refS N q δ i j| ≤ ε

def MixedDiffAt (N q : ℕ) [NeZero q] (ε : ℝ) : Prop :=
  ∀ i ∈ Icc 1 (length N), ∀ j ∈ Icc 1 (length N), i ≠ j →
    |diffEntry N (length N) q (P N) (model N q) i j - refD q i j| ≤ ε ∧
    |diffEntry N (length N) q (model N q) (model N q) i j - refD q i j| ≤ ε

def PrimePairsAt (N q : ℕ) [NeZero q] : Prop :=
  ∀ i ∈ Icc 1 (length N), ∀ j ∈ Icc 1 (length N), i ≠ j →
    diffEntry N (length N) q (P N) (P N) i j ≤ 3.415 * refD q i j

def Ediag (N q : ℕ) (a b : ℕ → ℝ) :=
  exAvg (length N) (fun i => diffEntry N (length N) q a b i i) / length N

def DiagonalAt (N q : ℕ) [NeZero q] (ε : ℝ) : Prop :=
  Ediag N q (P N) (P N) ≤ 1/2 * Real.log 2 * diagonal q + ε ∧
  (1/4 - 0.001/2)*Real.log 2 * diagonal q - ε ≤
    2 * Ediag N q (P N) (model N q) - Ediag N q (model N q) (model N q)

def ReflectionAt (N q : ℕ) [NeZero q] (ε : ℝ) : Prop :=
  ∀ δ, shifts N δ →
    2 * mean1 q ^ 2 - offDiag q - ε ≤ mainS N q δ ∧
    mainS N q δ ≤ offDiag q + ε

def DifferenceAt (N q : ℕ) [NeZero q] (ε : ℝ) : Prop :=
    mainD N q ≤ offDiag q + ε

def SumControl (N q δ : ℕ) : ℝ :=
  sumMean N (length N) q (P N) (model N q) δ +
  sumMean N (length N) q (model N q) (P N) δ -
  sumMean N (length N) q (model N q) (model N q) δ

theorem cross_average (N q : ℕ) :
    cross N q = exAvg (length N) (fun i => SumControl N q (2^i)) -
                 0.024 * SumControl N q 0 := by
  rw [cross_combination]
  simp only [SumControl, combination, exAvg_sub, exAvg_add]
  ring

theorem sum_control_approx (N q : ℕ) [NeZero q] (ε : ℝ) (hL : 0 < length N)
    (hm : MixedSumAt N q ε) (δ : ℕ) (hd : shifts N δ) :
    |SumControl N q δ - mainS N q δ| ≤ 3*ε := by
  have h := hm δ hd
  have ha := exPair_abs_error (length N) (sumEntry N q (P N) (model N q) δ) (refS N q δ)
    ε hL (fun i hi j hj => (h i hi j hj).1)
  have hb := exPair_abs_error (length N) (sumEntry N q (model N q) (P N) δ) (refS N q δ)
    ε hL (fun i hi j hj => (h i hi j hj).2.1)
  have hc := exPair_abs_error (length N) (sumEntry N q (model N q) (model N q) δ) (refS N q δ)
    ε hL (fun i hi j hj => (h i hi j hj).2.2)
  unfold SumControl sumMean mainS
  rw [abs_le] at *
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2]

theorem cross_estimate (N q : ℕ) [NeZero q] (ε : ℝ) (hε : 0 < ε) (hL : 0 < length N)
    (hm : MixedSumAt N q ε) (hr : ReflectionAt N q ε) :
    2*mean1 q ^ 2 - (1+0.024)*offDiag q - 5*ε ≤ cross N q := by
  have h0 := (abs_le.mp (sum_control_approx N q ε hL hm 0 (Or.inl rfl))).2
  have hu := (hr 0 (Or.inl rfl)).2
  have hlow : 2*mean1 q ^ 2 - offDiag q - 4*ε ≤
      exAvg (length N) (fun i => SumControl N q (2^i)) := by
    refine (exAvg_const (length N) _ hL).symm.le.trans (exAvg_mono ?_)
    intro i hi
    have hs : shifts N (2^i) := Or.inr ⟨i,hi,rfl⟩
    have hb := (abs_le.mp (sum_control_approx N q ε hL hm _ hs)).1
    linarith only [hb,(hr _ hs).1]
  rw [cross_average]
  linarith only [h0,hu,hlow,hε]

def Eoff (N q : ℕ) (a b : ℕ → ℝ) :=
  exPair (length N) fun i j => if i=j then 0 else diffEntry N (length N) q a b i j

theorem diff_split (N q : ℕ) (a b : ℕ → ℝ) :
    diffMean N (length N) q a b = Eoff N q a b + Ediag N q a b :=
  exPair_split _ _

theorem off_error (N q : ℕ) [NeZero q] (a b : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hL : 0 < length N) (h : ∀ i ∈ Icc 1 (length N), ∀ j ∈ Icc 1 (length N), i ≠ j →
      |diffEntry N (length N) q a b i j - refD q i j| ≤ ε) :
    |Eoff N q a b - mainD N q| ≤ ε := by
  apply exPair_abs_error _ _ _ _ hL
  intro i hi j hj
  by_cases he : i = j
  · subst j
    simpa only [ite_true, refD_eq, sub_zero, abs_zero] using hε.le
  · rw [ite_eq_right he]
    exact h i hi j hj he

theorem off_prime (N q : ℕ) [NeZero q] (h : PrimePairsAt N q) :
    Eoff N q (P N) (P N) ≤ 3.415 * mainD N q := by
  unfold mainD
  rw [← exPair_mul]
  apply exPair_mono
  intro i hi j hj
  by_cases he : i = j
  · subst j
    simp only [ite_true, refD_eq, mul_zero, le_refl]
  · rw [ite_eq_right he]
    exact h _ hi _ hj he

theorem mean_parts (N q : ℕ) [NeZero q] (ε : ℝ) (hε : 0 < ε)
    (hL : 0 < length N) (h : MixedDiffAt N q ε)
    (hp : PrimePairsAt N q) (he : DiagonalAt N q ε) :
    primeMean N q ≤ 3.415 * mainD N q + 1/2*Real.log 2 * diagonal q + ε ∧
    mainD N q + (1/4-0.001/2)*Real.log 2*diagonal q - 4*ε ≤ correction N q := by
  have h1 := (abs_le.mp (off_error N q (P N) (model N q) ε hε hL
    fun i hi j hj hne => (h i hi j hj hne).1)).1
  have h2 := (abs_le.mp (off_error N q (model N q) (model N q) ε hε hL
    fun i hi j hj hne => (h i hi j hj hne).2)).2
  constructor
  · rw [primeMean_diff, diff_split]
    linarith only [off_prime N q hp, he.1]
  · rw [correction_diff, diff_split, diff_split]
    linarith only [h1,h2,he.2]

def Asymp (p : ℕ → ℝ → Prop) := ∀ ε : ℝ, 0 < ε → EventuallyEven fun n => p n ε

theorem cross_from_sums {q : ℕ} [NeZero q] (hm : Asymp (fun N ε => MixedSumAt N q ε))
    (hr : Asymp (fun N ε => ReflectionAt N q ε)) : CrossLower q := by
  intro ε hε
  have h := ev_and (hm (ε/5) (by positivity)) (hr (ε/5) (by positivity))
  unfold EventuallyEven at *
  filter_upwards [length_pos, h] with N hL hN hev
  have hc := cross_estimate N q (ε/5) (by positivity) hL (hN hev).1 (hN hev).2
  ring_nf at hc ⊢
  exact hc

theorem ordinary_from_differences {q : ℕ} [NeZero q]
    (hm : Asymp (fun N ε => MixedDiffAt N q ε))
    (hr : Asymp (fun N ε => DifferenceAt N q ε))
    (hp : EventuallyEven (fun N => PrimePairsAt N q))
    (he : Asymp (fun N ε => DiagonalAt N q ε)) :
    MeanArithmetic q (fun N => mainD N q) := by
  intro ε hε
  have h := ev_and (ev_and (hm (ε/4) (by positivity)) (he (ε/4) (by positivity))) (ev_and (hr ε hε) hp)
  unfold EventuallyEven at *
  filter_upwards [length_pos,h] with N hL hN hev
  obtain ⟨⟨hm', he'⟩,hr',hp'⟩ := hN hev
  have hpair := mean_parts N q (ε/4) (by positivity) hL hm' hp' he'
  refine ⟨hr',?_,?_⟩
  · linarith only [hpair.1,hε]
  · linarith only [hpair.2]

end K3
end

/-! Averaging over a common period, including a uniform incomplete block. -/
noncomputable section
open Filter Finset
open scoped Topology
namespace K3

theorem period_pos (q : ℕ) [NeZero q] (hq : Odd q) : 0 < period q := by
  have hu : IsUnit (2:ZMod q) := by
    simpa using (ZMod.isUnit_iff_coprime 2 q).mpr (Nat.coprime_two_left.mpr hq)
  obtain ⟨u,hu⟩ := hu
  unfold period
  rw [← hu, orderOf_units]
  exact orderOf_pos u

theorem period_mod (q : ℕ) (j : ℕ) :
    (2:ZMod q)^(j+period q) = (2:ZMod q)^j := by
  rw [pow_add, period, pow_orderOf_eq_one, mul_one]

theorem rho_periodic (q : ℕ) (x : ZMod q) :
    Function.Periodic (fun j => rho q j x) (period q) := by
  intro j
  change rho q (j + period q) x = rho q j x
  unfold rho allowed
  rw [period_mod]

theorem refB_periodic (q : ℕ) [NeZero q] :
    Function.Periodic (refB q) (period q) := by
  intro j
  unfold refB
  refine congrArg (average q) ?_
  funext a
  rw [show rho q (j + period q) a = rho q j a from rho_periodic q a j]

theorem first_range (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Icc 1 n, f i = ∑ j ∈ range n, f (1+j) := by
  have h : Icc 1 n = Ico 1 (n+1) := by ext k; simp
  rw [h,sum_Ico_eq_sum_range]
  simp

def periodSum (f : ℕ → ℝ) (n : ℕ) := ∑ j ∈ range n, f (1+j)

theorem periodic_sum_blocks {f : ℕ → ℝ} {p : ℕ} (h : Function.Periodic f p)
    (n k : ℕ) :
    periodSum f (k*p+n) = k * periodSum f p + periodSum f n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, show k*p+p+n=p+(k*p+n) by omega, periodSum, sum_range_add]
    have he : ∑ j ∈ range (k*p+n), f (1+(p+j)) = periodSum f (k*p+n) := by
      exact sum_congr rfl fun j _ => by rw [show 1+(p+j)=1+j+p by omega, h (1+j)]
    rw [he,ih,Nat.cast_succ]
    unfold periodSum
    ring

theorem exAvg_period_multiple {f : ℕ → ℝ} {p m : ℕ} (hp : 0 < p) (hm : 0 < m)
    (h : Function.Periodic f p) (hd : p ∣ m) : exAvg m f = exAvg p f := by
  obtain ⟨k,rfl⟩ := hd
  have hk : 0 < k := Nat.pos_of_ne_zero fun hz => by simp [hz] at hm
  have h0 : periodSum f 0 = 0 := by simp [periodSum]
  have hs : periodSum f (p*k) = k * periodSum f p := by
    simpa only [Nat.add_zero, h0, add_zero, Nat.mul_comm k p] using periodic_sum_blocks h 0 k
  unfold exAvg
  rw [first_range, first_range]
  change periodSum f (p*k) / _ = periodSum f p / _
  rw [hs,Nat.cast_mul]
  field_simp

theorem periodic_error {f : ℕ → ℝ} {p : ℕ} (hp : 0 < p) (h : Function.Periodic f p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      |exAvg n f - exAvg p f| ≤ C/(n:ℝ) := by
  let err (i : ℕ) := |periodSum f i - i * exAvg p f|
  let C := ∑ i ∈ range p, err i
  refine ⟨C, sum_nonneg fun i _ => abs_nonneg _, ?_⟩
  intro n hn
  have he (v : ℕ) : exAvg v f = periodSum f v / v := by rw [exAvg,first_range]; rfl
  have ha : (n:ℝ)*exAvg n f = periodSum f n := by rw [he]; field_simp
  have hb : (p:ℝ)*exAvg p f = periodSum f p := by rw [he]; field_simp
  have hd : n/p*p + n%p = n := by rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
  have hc := periodic_sum_blocks h (n%p) (n/p)
  rw [hd] at hc
  have hc' : ((n/p:ℕ):ℝ) * p + ((n%p:ℕ):ℝ) = n := by exact_mod_cast hd
  have hj : (exAvg n f - exAvg p f) * n =
      periodSum f (n%p) - (n%p:ℕ) * exAvg p f := by
    rw [sub_mul, mul_comm (exAvg n f), ha, hc, ← hb]
    linear_combination -(exAvg p f) * hc'.symm
  rw [le_div_iff₀ (by positivity : (0:ℝ)<n), ← abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n)]
  have he' : |exAvg n f - exAvg p f| * (n:ℝ) = err (n%p) := by
    rw [← abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n), ← abs_mul, hj]
  rw [abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n), he']
  exact single_le_sum (f:=err) (fun i _ => abs_nonneg _) (mem_range.mpr (Nat.mod_lt n hp))

theorem periodic_mean {f : ℕ → ℝ} {p : ℕ} (hp : 0 < p) (h : Function.Periodic f p) :
    Tendsto (fun N => exAvg (length N) f) atTop (𝓝 (exAvg p f)) := by
  obtain ⟨C,_,he⟩ := periodic_error hp h
  have hC : Tendsto (fun N => C / (length N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop length_top
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hC.eventually (gt_mem_nhds hε),length_pos] with N hn hpos
  rw [Real.dist_eq]
  exact (he _ hpos).trans_lt hn

theorem B_mean_limit (q : ℕ) [NeZero q] (hq : Odd q) :
    Tendsto (fun N => exAvg (length N) (refB q)) atTop (𝓝 (diagonal q)) := by
  rw [← B_mean_period]
  exact periodic_mean (period_pos q hq) (refB_periodic q)

theorem B_scaled_limit (q : ℕ) [NeZero q] (hq : Odd q) :
    Tendsto (fun N => logn N / (length N : ℝ) * exAvg (length N) (refB q))
      atTop (𝓝 (Real.log 2 * diagonal q)) := inverse_ratio.mul (B_mean_limit q hq)

end K3
end

section
/-! §3. The diagonal contribution, with both normalizing factors 1/2 and
the multiplicity 1/L of equal exponent pairs. -/

open Filter Finset
open scoped Topology
noncomputable section
namespace K3

/-- Per-entry diagonal asymptotics before the average over shifts. -/
def DiagAsymptotic (q : ℕ) [NeZero q] : Prop :=
  ∀ ε : ℝ, 0 < ε → EventuallyEven fun N =>
    ∀ i ∈ Icc 1 (length N),
      |diffEntry N (length N) q (P N) (P N) i i -
        (1/2 * logn N)* refB q i| ≤ ε * length N ∧
      |diffEntry N (length N) q (P N) (model N q) i i -
        ((1/4-0.001/2) * logn N)*refB q i| ≤ ε * length N ∧
      |diffEntry N (length N) q (model N q) (model N q) i i -
        ((1/4-0.001/2) * logn N)*refB q i| ≤ ε * length N

theorem exAvg_abs_le {L : ℕ} (hL : 0 < L) {f g : ℕ → ℝ} {ε : ℝ}
    (h : ∀ i ∈ Icc 1 L, |f i - g i| ≤ ε) :
    |exAvg L f - exAvg L g| ≤ ε := by
  rw [← exAvg_sub, abs_le]
  exact ⟨(exAvg_const _ _ hL).symm.le.trans
          (exAvg_mono fun i hi => (abs_le.mp (h i hi)).1),
        (exAvg_mono fun i hi => (abs_le.mp (h i hi)).2).trans (exAvg_const _ _ hL).le⟩

theorem diag_one {q : ℕ} [NeZero q] {N : ℕ} (hL : 0 < length N)
    (f g : ℕ → ℝ) (c ε : ℝ)
    (h : ∀ i ∈ Icc 1 (length N),
      |diffEntry N (length N) q f g i i - c * logn N * refB q i| ≤ ε * length N) :
    |Ediag N q f g - c * (logn N / (length N : ℝ) * exAvg (length N) (refB q))| ≤ ε := by
  have ha := exAvg_abs_le hL
    (f:=fun i => diffEntry N (length N) q f g i i)
    (g:=fun i => c * logn N * refB q i) h
  rw [exAvg_mul] at ha
  have hpos : (0 : ℝ) < length N := by positivity
  have he := (div_le_iff₀ hpos).mpr ha
  rw [← abs_of_pos hpos, ← abs_div,sub_div] at he
  unfold Ediag
  convert he using 2
  ring

theorem diagonal_combined {q : ℕ} [NeZero q] (hq : Odd q)
    (hd : DiagAsymptotic q) : Asymp (fun N ε => DiagonalAt N q ε) := by
  intro ε hε
  have hu : 0 < ε/5 := by positivity
  have hlim := (Metric.tendsto_nhds.mp (B_scaled_limit q hq)) (ε/5) hu
  have he := hd (ε/5) hu
  unfold EventuallyEven at *
  filter_upwards [length_pos, he, hlim] with N hL hN hlo hev
  have h := hN hev
  have h1 := diag_one (q:=q) hL (P N) (P N) (1/2) (ε/5)
    fun i hi => (h i hi).1
  have h2 := diag_one (q:=q) hL (P N) (model N q) (1/4 - 0.001/2) (ε/5)
    fun i hi => (h i hi).2.1
  have h3 := diag_one (q:=q) hL (model N q) (model N q) (1/4 - 0.001/2) (ε/5)
    fun i hi => (h i hi).2.2
  rw [Real.dist_eq,abs_lt] at hlo
  refine ⟨?_,?_⟩
  · linarith only [(abs_le.mp h1).2,hlo.2,hε]
  · linarith only [(abs_le.mp h2).1,(abs_le.mp h3).2,hlo.1,hε]

end K3
end
end
