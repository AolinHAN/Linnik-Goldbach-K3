import K3.Data.LayerSums
import K3.Representations
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Local moments and the two energy coefficients -/

/-! Arithmetic data for (2.3)–(2.12). The local second moment used here
includes the upper allowance 0.00078 X, exactly as in (2.6). -/
noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace K3

def primorialOdd (Y : ℕ) : ℕ := ∏ p ∈ (Icc 3 Y).filter Nat.Prime, p

theorem primorialOdd_pos (Y : ℕ) : 0 < primorialOdd Y := by
  exact prod_pos (fun p hp => (mem_filter.mp hp).2.pos)

theorem primorialOdd_odd (Y : ℕ) : Odd (primorialOdd Y) := by
  rw [← Nat.coprime_two_left]
  apply Nat.Coprime.prod_right
  intro p hp
  obtain ⟨hp1,hp2⟩ := mem_filter.mp hp
  rw [mem_Icc] at hp1
  exact Nat.coprime_two_left.mpr (hp2.odd_of_ne_two (by omega))

def base : ℕ := primorialOdd 50000

theorem base_pos : 0 < base := primorialOdd_pos 50000
instance : NeZero base := ⟨base_pos.ne'⟩

def period (q : ℕ) : ℕ := orderOf (2 : ZMod q)

def allowed (q : ℕ) (a : ZMod q) (j : ℕ) : Prop :=
  IsUnit (a - (2 : ZMod q)^j)

def density (q : ℕ) (a : ZMod q) : ℝ :=
  (q:ℝ) / (q.totient * (period q : ℝ)) *
    (((Icc 1 (period q)).filter (allowed q a)).card : ℝ)

theorem density_nonneg (q : ℕ) (a : ZMod q) : 0 ≤ density q a := by
  unfold density
  positivity

def weight (q : ℕ) (a : ℕ) : ℝ := 1 / (density q (a : ZMod q) + 0.03465)

theorem weight_pos (q a : ℕ) : 0 < weight q a := by
  exact one_div_pos.mpr (add_pos_of_nonneg_of_pos (density_nonneg _ _) (by norm_num))

theorem weight_upper (q a : ℕ) : weight q a ≤ (0.03465 : ℝ)⁻¹ := by
  rw [weight, ← one_div (0.03465 : ℝ)]
  exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 0.03465)
    (le_add_of_nonneg_left (density_nonneg q (a : ZMod q)))

theorem weight_period (q a : ℕ) : weight q (a+q) = weight q a := by
  simp only [weight, Nat.cast_add, ZMod.natCast_self, add_zero]

def average (q : ℕ) [NeZero q] (f : ZMod q → ℝ) :=
  ∑ i : ZMod q, (1 / (q:ℝ)) * f i

theorem average_one (q : ℕ) [NeZero q] :
    ∑ _ : ZMod q, (1 / (q:ℝ)) = 1 := by
  rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, one_div]
  exact mul_inv_cancel₀ (by exact_mod_cast NeZero.ne q)

def InverseBound (q : ℕ) [NeZero q] : Prop :=
  average q (fun a => 1 / (density q a + 0.03465)) < 1.408

def mean1 (q : ℕ) [NeZero q] :=
  average q (fun a => (1 / (density q a + 0.03465)) * density q a)

def offDiag (q : ℕ) [NeZero q] :=
  average q (fun a => (1 / (density q a + 0.03465))^2 *
                      (density q a ^ 2 + 0.00078 * density q a))

def diagonal (q : ℕ) [NeZero q] :=
  average q (fun a => (1 / (density q a + 0.03465))^2 * density q a)

theorem offDiag_nonneg (q : ℕ) [NeZero q] : 0 ≤ offDiag q := by
  refine sum_nonneg fun i _ => ?_
  have hd := density_nonneg q i
  positivity

theorem diagonal_nonneg (q : ℕ) [NeZero q] : 0 ≤ diagonal q := by
  refine sum_nonneg fun i _ => ?_
  have hd := density_nonneg q i
  positivity

theorem moment_identity (q : ℕ) [NeZero q] :
    offDiag q + (0.03465 - 0.00078) * diagonal q = mean1 q := by
  unfold offDiag diagonal mean1 average
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hx := add_pos_of_nonneg_of_pos (density_nonneg q i) (by norm_num : (0:ℝ) < 0.03465)
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  field_simp
  ring

/-- The second identity in (2.10). -/
theorem mean_identity (q : ℕ) [NeZero q] :
    mean1 q = 1 - 0.03465 * average q (fun a => 1 / (density q a + 0.03465)) := by
  have hs := average_one q
  unfold mean1 average
  conv_rhs => lhs; rw [← hs]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hx := add_pos_of_nonneg_of_pos (density_nonneg q a) (by norm_num : (0:ℝ) < 0.03465)
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  field_simp
  ring

theorem mean_gt (q : ℕ) [NeZero q] (h : InverseBound q) :
    (0.9512:ℝ) < mean1 q := by
  rw [mean_identity]
  unfold InverseBound at h
  linarith only [h]

def mu (r : ℕ) : ℝ := (ArithmeticFunction.moebius r : ℤ)

def ramanujan (r n : ℕ) : ℝ :=
  ∑ d ∈ (Nat.gcd r n).divisors, (d:ℝ) * mu (r/d)

def level (N : ℕ) : ℕ := ⌊(N:ℝ)^((1/2:ℝ) - 0.001)⌋₊

def model (N q n : ℕ) : ℝ :=
  let Q := 2*q
  if 1 ≤ n ∧ n ≤ N ∧ n.Coprime Q then
    (Q:ℝ) / (Q.totient:ℝ) *
      ∑ r ∈ (Icc 1 (level N)).filter (fun r => r.Coprime Q),
         mu r * ramanujan r n / (r.totient : ℝ)
  else 0

def shifted (_N L q : ℕ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  weight q n * conv g (D L) n

def diff (N L q : ℕ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  A N L (weight q) n - shifted N L q g n

theorem diff_eq (N L q : ℕ) (g : ℕ → ℝ) (n : ℕ) :
    diff N L q g n = weight q n * conv (fun k => P N k - g k) (D L) n := by
  rw [diff, A, shifted, conv_sub_left, mul_sub]

def errorSeq (N q : ℕ) := diff N (length N) q (model N q)

def fourierError (N q : ℕ) := poly (cutoff N (length N)) (errorSeq N q)

def mass (N q : ℕ) := energy N (fourierError N q)

def height (N : ℕ) := multiplier N (length N)

def totalEnergy (N q : ℕ) := ∫ x, mass N q x ∂haar

def tailEnergy (N q : ℕ) (r : ℝ) := ∫ x in {x | r < height N x}, mass N q x ∂haar

def weightedError (N q : ℕ) := ∫ x, mass N q x * height N x ∂haar

theorem integral_total (N q : ℕ) :
    totalEnergy N q =
      (∑ n ∈ range (cutoff N (length N)+1), (errorSeq N q n)^2) / (2 * (N:ℝ)) := by
  unfold totalEnergy mass energy fourierError
  rw [integral_div, parseval]

theorem mass_nonneg (N q : ℕ) (x : Torus) : 0 ≤ mass N q x := by
  unfold mass energy
  positivity

theorem mass_int (N q : ℕ) : Integrable (mass N q) haar :=
  circle_int (continuous_energy _ _ (continuous_poly _ _))

theorem height_meas (N : ℕ) : Measurable (height N) :=
  (continuous_multiplier N (length N)).measurable

def cross (N q : ℕ) : ℝ :=
  let L := length N
  let a := A N L (weight q)
  let g := shifted N L q (model N q)
  form N L a g + form N L g a - form N L g g

theorem signed_lower (N q : ℕ) :
    cross N q - weightedError N q ≤ signed N (length N) (weight q) := by
  rw [signed_eq_form, form_decomp _ _ _ (shifted N (length N) q (model N q))]
  change cross N q - weightedError N q ≤
    cross N q + form N (length N) (errorSeq N q) (errorSeq N q)
  have hn := (abs_le.mp (abs_form_le N (length N) (errorSeq N q))).1
  rw [sub_eq_add_neg]
  exact add_le_add le_rfl hn

end K3
end

section
/-!
# Finite layers for the weighted Fourier error

Index 0 in Lean corresponds to the first radius in §2.2. There are n strict
upper level sets, plus the endpoint r n. The lemma is valid even for an
unsorted radius list; monotonicity is needed later to insert upper bounds for
each of the integrals with a nonnegative coefficient.
-/
namespace K3
open MeasureTheory

/-- The cut-off estimate at every intermediate endpoint. In particular this
retains the interval between the final threshold and the maximum value. -/
theorem layer_cutoff (n : ℕ) (r : ℕ → ℝ) (y a : ℝ) (ha : 0 ≤ a) :
    a * min y (r n) ≤ r 0 * a +
      ∑ i ∈ Finset.range n, (r (i+1) - r i) * (if r i < y then a else 0) := by
  induction n with
  | zero =>
      simpa [mul_comm] using mul_le_mul_of_nonneg_left (min_le_right y (r 0)) ha
  | succ n ih =>
      rw [Finset.sum_range_succ]
      by_cases h : r n < y
      · rw [ite_eq_left h]
        rw [min_eq_right h.le] at ih
        have hh := mul_le_mul_of_nonneg_left (min_le_right y (r (n+1))) ha
        linarith only [ih, hh]
      · rw [ite_eq_right h, mul_zero, add_zero]
        rw [min_eq_left (not_lt.mp h)] at ih
        exact le_trans (mul_le_mul_of_nonneg_left (min_le_left y (r (n+1))) ha) ih

/-- Pointwise step-function bound for a nonnegative density. -/
theorem layer_pointwise (n : ℕ) (r : ℕ → ℝ) (y a : ℝ) (ha : 0 ≤ a) (hy : y ≤ r n) :
    a * y ≤ r 0 * a +
      ∑ i ∈ Finset.range n, (r (i+1) - r i) * (if r i < y then a else 0) := by
  simpa only [min_eq_left hy] using layer_cutoff n r y a ha

/-- The integrated upper-level inequality. For the application one takes n = 104,
f = |z-b|, and g = |F|²/(2N). -/
theorem layer_integral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (n : ℕ) (r : ℕ → ℝ) (f g : α → ℝ) (hf : Measurable f) (hg : Integrable g μ)
    (hg0 : ∀ x, 0 ≤ g x) (hf0 : ∀ x, 0 ≤ f x) (htop : ∀ x, f x ≤ r n) :
    (∫ x, g x * f x ∂μ) ≤ r 0 * (∫ x, g x ∂μ) +
      ∑ i ∈ Finset.range n, (r (i+1)-r i) * (∫ x in {x | r i < f x}, g x ∂μ) := by
  let V (i : ℕ) := {x | r i < f x}
  let U (i : ℕ) (x : α) := (r (i+1)-r i) * (V i).indicator g x
  have hv (i : ℕ) : MeasurableSet (V i) := measurableSet_lt measurable_const hf
  have hu (i : ℕ) (_hi : i ∈ Finset.range n) : Integrable (U i) μ :=
    (hg.indicator (hv i)).const_mul _
  have hsum := integrable_finsetSum _ hu
  have hlhs : Integrable (fun x => g x * f x) μ := by
    apply (hg.const_mul (r n)).mono' (hg.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    refine ae_of_all μ ?_
    intro x
    rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (hg0 x) (hf0 x)), mul_comm]
    exact mul_le_mul_of_nonneg_right (htop x) (hg0 x)
  calc
    (∫ x, g x * f x ∂μ) ≤ ∫ x, r 0 * g x + ∑ i ∈ Finset.range n, U i x ∂μ := by
      apply integral_mono hlhs ((hg.const_mul (r 0)).add hsum)
      intro x
      change g x * f x ≤ r 0 * g x + ∑ i ∈ Finset.range n, U i x
      simpa only [U, V, Set.indicator, Set.mem_ofPred_eq] using
        layer_pointwise n r (f x) (g x) (hg0 x) (htop x)
    _ = _ := by
      rw [integral_add (hg.const_mul (r 0)) hsum, integral_const_mul,
        integral_finsetSum _ hu]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [U]
      rw [integral_const_mul, integral_indicator (hv i)]
/-- Collect the two coefficients in the finite sum. All the error terms use the
same tolerance and their weights telescope exactly to the last radius. -/
theorem layer_collect (n : ℕ) (r u d : ℕ → ℝ) (A B ε : ℝ) :
    r 0 * (2.415 * A + (1/4 + 0.001/2) * Real.log 2 * B + ε) +
      (∑ i ∈ Finset.range n, (r (i+1) - r i) *
        (u i * A + 1/2 * Real.log 2 * d i * B + ε)) =
    (2.415 * r 0 + ∑ i ∈ Finset.range n, (r (i+1) - r i) * u i) * A +
      Real.log 2 * ((1/4 + 0.001/2) * r 0 +
        (1/2) * ∑ i ∈ Finset.range n, (r (i+1) - r i) * d i) * B + r n * ε := by
  have hterm (i : ℕ) : (r (i+1) - r i) * (u i * A + 1/2 * Real.log 2 * d i * B + ε) =
      ((r (i+1) - r i) * u i) * A +
      ((r (i+1) - r i) * d i) * (1/2 * Real.log 2 * B) +
      (r (i+1) - r i) * ε := by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_range_sub]
  ring

/-- Insert the global and restricted second-moment bounds of §2.2. The cap
1.024 includes the final interval up to 1+b. -/
theorem layer_integral_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (r u d : ℕ → ℝ) (A B ε : ℝ) (f g : α → ℝ)
    (hr0 : 0 ≤ r 0) (hr : Monotone r) (hrEnd : r 104 = 1.024)
    (hf : Measurable f) (hg : Integrable g μ)
    (hg0 : ∀ x, 0 ≤ g x) (hf0 : ∀ x, 0 ≤ f x) (htop : ∀ x, f x ≤ 1.024)
    (hfull : (∫ x, g x ∂μ) ≤ 2.415 * A + (1/4 + 0.001/2) * Real.log 2 * B + ε)
    (htail : ∀ i ∈ Finset.range 104, (∫ x in {x | r i < f x}, g x ∂μ) ≤
      u i * A + 1/2 * Real.log 2 * d i * B + ε) :
    (∫ x, g x * f x ∂μ) ≤
      (2.415 * r 0 + ∑ i ∈ Finset.range 104, (r (i+1) - r i) * u i) * A +
      Real.log 2 * ((1/4 + 0.001/2) * r 0 +
        (1/2) * ∑ i ∈ Finset.range 104, (r (i+1) - r i) * d i) * B + 1.024 * ε := by
  have h := layer_integral μ 104 r f g hf hg hg0 hf0 (fun x => by rw [hrEnd]; exact htop x)
  have heq := layer_collect 104 r u d A B ε
  rw [hrEnd] at heq
  refine h.trans (le_trans ?_ heq.le)
  refine add_le_add (mul_le_mul_of_nonneg_left hfull hr0) (Finset.sum_le_sum ?_)
  intro i hi
  exact mul_le_mul_of_nonneg_left (htail i hi) (sub_nonneg.mpr (hr (Nat.le_succ i)))

end K3
end

/-! Exact combination of the two mean-square estimates. In this file the
analytic statements are explicit propositions, quantified over the even integers.
The final theorem is obtained in a separate file after removal of coincidences. -/
noncomputable section
open MeasureTheory Filter Finset
namespace K3

/-- A predicate holds at every sufficiently large even integer. -/
def EventuallyEven (p : ℕ → Prop) : Prop := ∀ᶠ n in atTop, Even n → p n

theorem ev_and {p q : ℕ → Prop} (hp : EventuallyEven p) (hq : EventuallyEven q) :
    EventuallyEven fun n => p n ∧ q n := by
  unfold EventuallyEven at *
  filter_upwards [hp, hq] with n hn hm
  exact fun he => ⟨hn he, hm he⟩

theorem ev_mono {p q : ℕ → Prop} (hp : EventuallyEven p)
    (h : ∀ n, p n → q n) : EventuallyEven q := by
  unfold EventuallyEven at *
  filter_upwards [hp] with n hn
  exact fun he => h n (hn he)

theorem ev_finset {ι : Type*} (s : Finset ι) {p : ι → ℕ → Prop}
    (hp : ∀ i ∈ s, EventuallyEven (p i)) :
    EventuallyEven fun n => ∀ i ∈ s, p i n := by
  have h : ∀ᶠ n in atTop, ∀ i ∈ s, Even n → p i n :=
    (Filter.eventually_all_finset s).mpr hp
  unfold EventuallyEven
  filter_upwards [h] with n hn
  exact fun he i hi => hn i hi he

/-- These bounds are the two- and three-shift arithmetic parts only.
The Fourier remainder is bounded by `signed_lower` above. -/
def CrossLower (q : ℕ) [NeZero q] : Prop :=
  ∀ ε : ℝ, 0 < ε → EventuallyEven fun N =>
    2 * mean1 q ^ 2 - (1 + 0.024) * offDiag q - ε ≤ cross N q

def FullBound (q : ℕ) [NeZero q] : Prop :=
  ∀ ε : ℝ, 0 < ε → EventuallyEven fun N =>
    totalEnergy N q ≤ 2.415 * offDiag q + (1/4 + 0.001/2) * Real.log 2 * diagonal q + ε

/-- Proposition 1, with both bounds at the same even N. -/
def GlobalBound (q : ℕ) [NeZero q] : Prop :=
  ∀ ε : ℝ, 0 < ε → EventuallyEven fun N =>
    2 * mean1 q ^ 2 - (1 + 0.024) * offDiag q - ε - weightedError N q ≤
      signed N (length N) (weight q) ∧
    totalEnergy N q ≤ 2.415 * offDiag q + (1/4 + 0.001/2) * Real.log 2 * diagonal q + ε

/-- Proposition 2, for the radii and coefficients of all 104 rows. -/
def Restricted (q : ℕ) [NeZero q] : Prop :=
  ∀ i ∈ range 104, ∀ ε : ℝ, 0 < ε → EventuallyEven fun N =>
    tailEnergy N q (radius i) ≤ coeffA i * offDiag q +
       1/2 * Real.log 2 * coeffB i * diagonal q + ε

def KA : ℝ := 1 + 0.024 + 2.415 * radius 0 +
    ∑ i ∈ range 104, (radius (i+1) - radius i) * coeffA i

def Bfactor : ℝ := (1/4 + 0.001/2) * radius 0 +
    (1/2) * ∑ i ∈ range 104, (radius (i+1) - radius i) * coeffB i

def KB : ℝ := Real.log 2 * Bfactor

theorem Bfactor_nonneg : 0 ≤ Bfactor := by
  exact add_nonneg (mul_nonneg (by norm_num) (radius_nonneg 0))
    (mul_nonneg (by norm_num) (sum_nonneg fun i _ =>
      mul_nonneg (sub_nonneg.mpr (radius_mono (Nat.le_succ i))) (coeffB_nonneg i)))

theorem KA_upper : KA ≤ 1.901645081 := boundA

theorem KB_upper : KB ≤ 0.064378441 := by
  have h : Real.log 2 ≤ 0.693147181 :=
    Real.log_two_lt_d9.le.trans (by norm_num)
  exact (mul_le_mul_of_nonneg_right h Bfactor_nonneg).trans boundB

theorem final_constants {q : ℕ} [NeZero q] :
    KA * offDiag q + KB * diagonal q ≤ 1.9017 * mean1 q := by
  have ha : KA ≤ 1.9017 := KA_upper.trans (by norm_num)
  have hb : KB ≤ 1.9017 * (0.03465 - 0.00078) := KB_upper.trans (by norm_num)
  rw [← moment_identity q]
  linarith only [mul_le_mul_of_nonneg_right ha (offDiag_nonneg q),
    mul_le_mul_of_nonneg_right hb (diagonal_nonneg q)]

private theorem margin_of_bounds (m u v : ℝ) (hm : 0.9512 < m)
    (hc : u + v ≤ 1.9017 * m) :
    8323 / 12500000 < 2*m^2-u-v := by
  have hp := mul_lt_mul_of_pos_left (show (0.0007:ℝ) < 2*m-1.9017 by linarith)
    (show 0 < m by linarith)
  linarith only [hm,hp,hc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem margin {q : ℕ} [NeZero q] (h : InverseBound q) :
    8323 / 12500000 < 2 * mean1 q ^ 2 - KA * offDiag q - KB * diagonal q := by
  exact margin_of_bounds (mean1 q) (KA*offDiag q) (KB*diagonal q)
    (mean_gt q h) (final_constants (q:=q))

theorem combined_pointwise (N q : ℕ) [NeZero q] (ε : ℝ)
    (hc : 2 * mean1 q ^ 2 - (1 + 0.024) * offDiag q - ε - weightedError N q ≤
      signed N (length N) (weight q))
    (hf : totalEnergy N q ≤ 2.415 * offDiag q +
      (1/4 + 0.001/2) * Real.log 2 * diagonal q + ε)
    (ht : ∀ i ∈ range 104, tailEnergy N q (radius i) ≤ coeffA i * offDiag q +
      1/2 * Real.log 2 * coeffB i * diagonal q + ε) :
    2 * mean1 q ^ 2 - KA * offDiag q - KB * diagonal q - 2.024 * ε ≤
      signed N (length N) (weight q) := by
  have he := layer_integral_bound haar radius coeffA coeffB (offDiag q) (diagonal q) ε
    (height N) (mass N q) (radius_nonneg 0) radius_mono radius_end
    (height_meas N) (mass_int N q) (mass_nonneg N q) (fun _ => norm_nonneg _)
    (multiplier_le N (length N)) hf ht
  unfold KA KB Bfactor
  unfold weightedError at hc
  linarith only [he, hc]

theorem combined {q : ℕ} [NeZero q] (hg : GlobalBound q)
    (ht : Restricted q) (ε : ℝ) (hε : 0 < ε) :
    EventuallyEven fun N =>
      2 * mean1 q ^ 2 - KA * offDiag q - KB * diagonal q - 2.024 * ε ≤
        signed N (length N) (weight q) := by
  have Ht : EventuallyEven fun N => ∀ i ∈ range 104,
      tailEnergy N q (radius i) ≤ coeffA i * offDiag q +
         1/2 * Real.log 2 * coeffB i * diagonal q + ε :=
    ev_finset (range 104) (p := fun i N =>
       tailEnergy N q (radius i) ≤ coeffA i * offDiag q +
         1/2 * Real.log 2 * coeffB i * diagonal q + ε) (fun i hi => ht i hi ε hε)
  exact ev_mono (ev_and (hg ε hε) Ht) fun N h =>
    combined_pointwise N q ε h.1.1 h.1.2 h.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem positive_count {q : ℕ} [NeZero q] (hi : InverseBound q) (hg : GlobalBound q)
    (ht : Restricted q) :
    EventuallyEven fun N => 0.00064 < signed N (length N) (weight q) := by
  apply ev_mono (combined hg ht 0.00001 (by norm_num))
  intro N h
  have claim (x y : ℝ) (hx : 8323 / 12500000 < x) (hy : x-2.024*0.00001 ≤ y) :
      0.00064 < y := by linarith only [hx,hy]
  exact claim (2*mean1 q^2-KA*offDiag q-KB*diagonal q) (signed N (length N) (weight q))
    (margin hi) h

theorem raw_count {q : ℕ} [NeZero q] (hi : InverseBound q) (hg : GlobalBound q)
    (ht : Restricted q) :
    EventuallyEven fun N => 0.0000015367968 * (N : ℝ) * (length N : ℝ)^3 /
        (Real.log N)^2 < (orderedCount N (length N) : ℝ) := by
  exact ev_mono (positive_count hi hg ht) fun N h =>
    orderedCount_lower N (length N) (weight q) (fun n => (weight_pos q n).le)
      (fun n _ => weight_upper q n) h

end K3
end
