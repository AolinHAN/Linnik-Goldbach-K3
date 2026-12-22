import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Ordered representations, convolution and Fourier duality -/

section
namespace K3

open Finset
noncomputable section

/-- Three positive exponents are sufficient for the at-most-three version. -/
def Representable (N : ℕ) : Prop :=
  ∃ p q i j k : ℕ, p.Prime ∧ q.Prime ∧ 1 ≤ i ∧ 1 ≤ j ∧ 1 ≤ k ∧
    N = p + q + 2^i + 2^j + 2^k

def LinnikThree : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → Representable N

/-- Additive convolution of sequences supported on the nonnegative integers. -/
def conv {R : Type*} [Semiring R] (f g : ℕ → R) (n : ℕ) : R :=
  ∑ k ∈ range (n + 1), f (n - k) * g k

def admissible (N p : ℕ) : Prop :=
  p.Prime ∧ p ≤ N ∧ (N : ℝ) / (Real.log N)^10 < p

def primeCount (N p : ℕ) : ℕ := by
  classical
  exact if admissible N p then 1 else 0

def powCount (L n : ℕ) : ℕ :=
  ((Icc 1 L).filter fun i => 2^i = n).card

/-- Counts ordered representations before removing coincidences. -/
def orderedCount (N L : ℕ) : ℕ :=
  let a := conv (primeCount N) (powCount L)
  conv (conv a a) (powCount L) N

def P (N p : ℕ) : ℝ :=
  primeCount N p * Real.log N

def D (L n : ℕ) : ℝ :=
  powCount L n / (L : ℝ)

def A (N L : ℕ) (w : ℕ → ℝ) (x : ℕ) : ℝ :=
  w x * conv (P N) (D L) x

/-- This is (A ∗ A ∗ (D − 0.024 δ₀))(N) / (2N), with the δ₀ part expanded. -/
def signed (N L : ℕ) (w : ℕ → ℝ) : ℝ :=
  let a := A N L w
  (conv (conv a a) (D L) N - 0.024 * conv a a N) / (2 * (N : ℝ))

/-- A nonnegative weight bounded by a constant times a multiplicity. -/
private def controlled (N : ℕ) (f : ℕ → ℝ) (F : ℕ → ℕ) (c : ℝ) : Prop :=
  ∀ n ≤ N, 0 ≤ f n ∧ f n ≤ c * (F n : ℝ)

private theorem controlled_conv {N : ℕ} {f g : ℕ → ℝ} {F G : ℕ → ℕ} {c d : ℝ}
    (hf : controlled N f F c) (hg : controlled N g G d) :
    controlled N (conv f g) (conv F G) (c*d) := by
  intro n hn
  constructor
  · apply Finset.sum_nonneg
    intro k hk
    rw [mem_range] at hk
    exact mul_nonneg (hf _ (by omega)).1 (hg _ (by omega)).1
  · unfold conv
    rw [Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    rw [mem_range] at hk
    obtain ⟨hf₀, hf₁⟩ := hf (n-k) (by omega)
    obtain ⟨hg₀, hg₁⟩ := hg k (by omega)
    refine le_trans (mul_le_mul hf₁ hg₁ hg₀ (hf₀.trans hf₁)) ?_
    rw [Nat.cast_mul]
    exact le_of_eq (by ring)

/-- The subtraction in the signed count can only reduce its size.
Each ordered tuple contributes at most W²(log N)²/L³ before division by 2N. -/
theorem signed_upper (N L : ℕ) (w : ℕ → ℝ) (W : ℝ) (hw : ∀ n, 0 ≤ w n)
    (hW : ∀ n ≤ N, w n ≤ W) :
    signed N L w ≤ (W^2 * (Real.log N)^2 * (orderedCount N L : ℝ) / (L : ℝ)^3) /
      (2 * (N : ℝ)) := by
  have hP : controlled N (P N) (primeCount N) (Real.log N) := by
    intro n _
    unfold P
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg N), le_of_eq (mul_comm _ _)⟩
  have hD : controlled N (D L) (powCount L) (L : ℝ)⁻¹ := by
    intro n _
    unfold D
    exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      le_of_eq (by rw [div_eq_mul_inv, mul_comm])⟩
  have ha : controlled N (A N L w) (conv (primeCount N) (powCount L))
      (W * (Real.log N * (L : ℝ)⁻¹)) := by
    intro n hn
    obtain ⟨h₀,h₁⟩ := controlled_conv hP hD n hn
    unfold A
    refine ⟨mul_nonneg (hw _) h₀, ?_⟩
    exact le_trans (mul_le_mul (hW n hn) h₁ h₀ ((hw n).trans (hW n hn)))
      (le_of_eq (mul_assoc _ _ _).symm)
  have hpair := controlled_conv ha ha
  have hmain := (controlled_conv hpair hD N le_rfl).2
  unfold signed
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans (sub_le_self _ (mul_nonneg (by norm_num) (hpair N le_rfl).1)) ?_
  refine le_trans hmain ?_
  unfold orderedCount
  rw [div_eq_mul_inv, ← inv_pow]
  exact le_of_eq (by ring)

/-- Quantitative lower bound of the manuscript before the exclusions, with
the original prime interval and exponent range. -/
theorem orderedCount_lower (N L : ℕ) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (hW : ∀ n ≤ N, w n ≤ (0.03465 : ℝ)⁻¹) (h : 0.00064 < signed N L w) :
    0.0000015367968 * (N : ℝ) * (L : ℝ)^3 / (Real.log N)^2 < (orderedCount N L : ℝ) := by
  have h' := h.trans_le (signed_upper N L w _ hw hW)
  have hN : (0 : ℝ) < N := by
    by_contra! hn
    have hz : (N : ℝ) = 0 := le_antisymm hn (by positivity)
    norm_num [hz] at h'
  have hL : (0 : ℝ) < L := by
    by_contra! hl
    have hz : (L : ℝ) = 0 := le_antisymm hl (by positivity)
    norm_num [hz] at h'
  have hl : Real.log N ≠ 0 := by
    intro hz
    norm_num [hz] at h'
  have h'' := (lt_div_iff₀ (by positivity : 0 < (L : ℝ)^3)).mp
    ((lt_div_iff₀ (by positivity : 0 < 2 * (N : ℝ))).mp h')
  rw [div_lt_iff₀ (sq_pos_of_ne_zero hl)]
  norm_num at h''
  linarith only [h'']

/- Identify the convolution count with a set of actual five-tuples. -/

def countBy {α : Type*} (s : Finset α) (f : α → ℕ) (n : ℕ) : ℕ :=
  (s.filter fun x => f x = n).card

theorem conv_countBy {α β : Type*} (s : Finset α) (t : Finset β)
    (f : α → ℕ) (g : β → ℕ) :
    conv (countBy s f) (countBy t g) =
      countBy (s ×ˢ t) (fun z => f z.1 + g z.2) := by
  funext n
  let U := (s ×ˢ t).filter fun z => f z.1 + g z.2 = n
  have hm : (U : Set (α × β)).MapsTo (fun z => g z.2) (range (n+1)) := by
    intro z hz
    have hz' : f z.1 + g z.2 = n := (Finset.mem_filter.mp hz).2
    exact Finset.mem_range.mpr (by dsimp; omega)
  change _ = U.card
  rw [Finset.card_eq_sum_card_fiberwise hm]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  unfold countBy
  rw [← Finset.card_product]
  congr 1
  ext ⟨x,y⟩
  simp only [U, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨hx,hfx⟩,hy,hgy⟩
    exact ⟨⟨⟨hx,hy⟩, by omega⟩,hgy⟩
  · rintro ⟨⟨⟨hx,hy⟩,hs⟩,hgy⟩
    exact ⟨⟨hx,by omega⟩,hy,hgy⟩

def primeSet (N : ℕ) : Finset ℕ := by
  classical
  exact (range (N+1)).filter (admissible N)

theorem mem_primeSet_iff (N p : ℕ) : p ∈ primeSet N ↔ admissible N p := by
  classical
  simp only [primeSet, mem_filter, mem_range]
  exact ⟨And.right, fun h => ⟨Nat.lt_succ_of_le h.2.1,h⟩⟩

theorem primeCount_eq_countBy (N : ℕ) : primeCount N = countBy (primeSet N) id := by
  classical
  funext p
  unfold countBy
  by_cases hp : admissible N p
  · have hh : ((primeSet N).filter fun x => id x = p) = {p} := by
      ext x
      simp [mem_primeSet_iff]
      rintro rfl
      exact hp
    rw [hh]
    simp [primeCount, hp]
  · have hh : ((primeSet N).filter fun x => id x = p) = ∅ := by
      ext x
      simp [mem_primeSet_iff]
      rintro hx rfl
      exact hp hx
    rw [hh]
    simp [primeCount, hp]

/-- Tuple order is (((p,i),(q,j)),k), matching the two copies of A. -/
abbrev RepTuple := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ

def orderedSet (N L : ℕ) : Finset RepTuple :=
  let U := primeSet N ×ˢ Icc 1 L
  ((U ×ˢ U) ×ˢ Icc 1 L).filter fun z =>
    z.1.1.1 + 2^z.1.1.2 + (z.1.2.1 + 2^z.1.2.2) + 2^z.2 = N

theorem orderedCount_eq_card (N L : ℕ) : orderedCount N L = (orderedSet N L).card := by
  have hpow : powCount L = countBy (Icc 1 L) (fun i : ℕ => 2^i) := rfl
  simp only [orderedCount, primeCount_eq_countBy, hpow, conv_countBy]
  rfl

theorem mem_orderedSet_iff (N L p q i j k : ℕ) :
    (((p,i),(q,j)),k) ∈ orderedSet N L ↔
    admissible N p ∧ admissible N q ∧ (1 ≤ i ∧ i ≤ L) ∧ (1 ≤ j ∧ j ≤ L) ∧
    (1 ≤ k ∧ k ≤ L) ∧ N = p + q + 2^i + 2^j + 2^k := by
  simp only [orderedSet, mem_filter, mem_product, mem_Icc, mem_primeSet_iff]
  constructor
  · rintro ⟨⟨⟨⟨hp,hi⟩,hq,hj⟩,hk⟩,hs⟩
    exact ⟨hp,hq,hi,hj,hk,by omega⟩
  · rintro ⟨hp,hq,hi,hj,hk,hs⟩
    exact ⟨⟨⟨⟨hp,hi⟩,hq,hj⟩,hk⟩,by omega⟩

def separated (z : RepTuple) : Prop :=
  z.1.1.1 ≠ z.1.2.1 ∧ z.1.1.2 ≠ z.1.2.2 ∧ z.1.1.2 ≠ z.2 ∧ z.1.2.2 ≠ z.2

open scoped Classical in
def distinctSet (N L : ℕ) : Finset RepTuple := (orderedSet N L).filter separated

open scoped Classical in
def collisionSet (N L : ℕ) : Finset RepTuple := (orderedSet N L).filter (fun z => ¬separated z)

theorem distinct_add_collisions (N L : ℕ) :
    (distinctSet N L).card + (collisionSet N L).card = orderedCount N L := by
  classical
  rw [orderedCount_eq_card]
  exact Finset.card_filter_add_card_filter_not separated

/-- Subtract the loss in (8.8) from the strict lower bound (8.6). -/
theorem distinctCount_lower (N L : ℕ)
    (ht : 0.0000015367968 * (N : ℝ) * (L : ℝ)^3 / (Real.log N)^2 < (orderedCount N L : ℝ))
    (hc : ((collisionSet N L).card : ℝ) ≤
      0.0000005367968 * (N : ℝ) * (L : ℝ)^3 / (Real.log N)^2) :
    0.000001 * (N : ℝ) * (L : ℝ)^3 / (Real.log N)^2 < ((distinctSet N L).card : ℝ) := by
  rw [← distinct_add_collisions, Nat.cast_add] at ht
  simp only [div_eq_mul_inv] at ht hc ⊢
  linarith only [ht,hc]

end
end K3
end

/-! Finite Fourier analysis with the positive sign used in §§1–3.
The analysis is on the circle, with its probability Haar measure.
All sequences here have non-negative indices. No out-of-range coefficient
of a product is silently wrapped back into the range of summation. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace K3

abbrev Torus := AddCircle (1 : ℝ)
abbrev haar : Measure Torus := AddCircle.haarAddCircle
abbrev wave (j : ℤ) : Torus → ℂ := ⇑(fourier j)

theorem wave_norm (j : ℤ) (x : Torus) : ‖wave j x‖ = 1 := by
  rw [wave, fourier_apply, Circle.norm_coe]

theorem continuous_wave (j : ℤ) : Continuous (wave j) := (fourier j).continuous

theorem circle_int {E : Type*} [NormedAddCommGroup E] {f : Torus → E}
    (h : Continuous f) : Integrable f haar :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

def poly (K : ℕ) (a : ℕ → ℝ) (x : Torus) : ℂ :=
  ∑ k ∈ range (K+1), (a k : ℂ) * wave k x

theorem continuous_poly (K : ℕ) (a : ℕ → ℝ) : Continuous (poly K a) := by
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_wave k)

theorem poly_sub (K : ℕ) (a b : ℕ → ℝ) (x : Torus) :
    poly K (fun n => a n - b n) x = poly K a x - poly K b x := by
  simp only [poly, Complex.ofReal_sub, sub_mul, sum_sub_distrib]

theorem coeff_poly_aux (K : ℕ) (a : ℕ → ℝ) (j : ℤ) :
    fourierCoeff (poly K a) j =
      ∑ k ∈ range (K+1), if j = (k : ℤ) then (a k : ℂ) else 0 := by
  have hh : poly K a = ∑ k ∈ range (K+1), (fun x : Torus => (a k : ℂ) * wave k x) := by
    ext x
    simp only [poly, Finset.sum_apply]
  rw [hh, fourierCoeff.sum (range (K+1)) (fun k (x : Torus) => (a k : ℂ) * wave k x)
    (fun k _ => circle_int (continuous_const.mul (continuous_wave k))), Finset.sum_apply]
  apply sum_congr rfl
  intro i _
  rw [fourierCoeff.const_mul, wave, fourierCoeff_fourier, Pi.single_apply]
  split <;> simp

theorem coeff_poly (K : ℕ) (a : ℕ → ℝ) (n : ℕ) (hn : n ≤ K) :
    fourierCoeff (poly K a) n = (a n : ℂ) := by
  rw [coeff_poly_aux, sum_eq_single_of_mem n (mem_range.mpr (by omega))]
  · simp
  · intro i _ h
    simp [Ne.symm h]

theorem coeff_poly_neg (K : ℕ) (a : ℕ → ℝ) (j : ℤ) (hj : j < 0) :
    fourierCoeff (poly K a) j = 0 := by
  rw [coeff_poly_aux]
  exact sum_eq_zero fun i _ => ite_eq_right (by omega)

/-- Multiplication by a finite Fourier sum, with the coefficient outside
its support handled by the formula itself. -/
theorem coeff_mul_poly (K : ℕ) (a : ℕ → ℝ) (f : Torus → ℂ) (hf : Continuous f) (j : ℤ) :
    fourierCoeff (fun x => f x * poly K a x) j =
    ∑ k ∈ range (K+1), fourierCoeff f (j - k) * (a k : ℂ) := by
  have h (x : Torus) :
      wave (-j) x * (f x * poly K a x) =
      ∑ k ∈ range (K+1), (wave (-(j - k)) x * f x) * (a k : ℂ) := by
    simp only [poly, mul_sum]
    apply sum_congr rfl
    intro k _
    have he : wave (-(j - k)) x = wave (-j) x * wave k x := by
      rw [show -(j - (k : ℤ)) = -j + k by ring]
      exact fourier_add
    rw [he]
    ring
  change (∫ x, wave (-j) x * (f x * poly K a x) ∂haar) = _
  simp_rw [h]
  rw [integral_finsetSum (range (K+1)) (f := fun k x => (wave (-(j - k)) x * f x) * (a k : ℂ))
    (fun i _ => circle_int (((continuous_wave _).mul hf).mul continuous_const))]
  exact sum_congr rfl fun k _ => integral_mul_const _ _

/-- A function with zero negative frequencies and prescribed coefficients
up to N. It can have additional frequencies above N. -/
structure Initial (N : ℕ) (f : Torus → ℂ) (a : ℕ → ℝ) : Prop where
  cont : Continuous f
  neg : ∀ j : ℤ, j < 0 → fourierCoeff f j = 0
  low : ∀ n : ℕ, n ≤ N → fourierCoeff f n = (a n : ℂ)

theorem initial_poly {N K : ℕ} (h : N ≤ K) (a : ℕ → ℝ) :
    Initial N (poly K a) a :=
  ⟨continuous_poly K a, coeff_poly_neg K a, fun n hn => coeff_poly K a n (hn.trans h)⟩

theorem Initial.mul_poly {N K : ℕ} {f : Torus → ℂ} {a : ℕ → ℝ}
    (hf : Initial N f a) (b : ℕ → ℝ) (hK : N ≤ K) :
    Initial N (fun x => f x * poly K b x) (conv a b) := by
  refine ⟨hf.cont.mul (continuous_poly _ _), ?_, ?_⟩
  · intro j hj
    rw [coeff_mul_poly _ _ _ hf.cont]
    exact sum_eq_zero fun k _ => by rw [hf.neg _ (by omega), zero_mul]
  · intro n hn
    rw [coeff_mul_poly _ _ _ hf.cont, conv, Complex.ofReal_sum]
    symm
    refine (sum_congr (s₂ := range (n+1)) (g := fun k : ℕ =>
       fourierCoeff f ((n : ℤ) - k) * (b k : ℂ)) rfl ?_).trans ?_
    · intro k hk
      rw [mem_range] at hk
      rw [← Int.ofNat_sub (show k ≤ n by omega), hf.low (n-k) (by omega), Complex.ofReal_mul]
    · refine sum_subset (range_mono (by omega)) ?_
      intro k hk hn'
      rw [mem_range] at hn'
      rw [hf.neg _ (by omega), zero_mul]

theorem parseval (K : ℕ) (a : ℕ → ℝ) :
    (∫ x, ‖poly K a x‖^2 ∂haar) = ∑ k ∈ range (K+1), a k ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  have hexp (x : Torus) :
      ((‖poly K a x‖^2 : ℝ) : ℂ) =
      ∑ k ∈ range (K+1), (a k : ℂ) * (wave (-(k:ℤ)) x * poly K a x) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    have ep : conj (poly K a x) = ∑ i ∈ range (K+1), conj ((a i : ℂ) * wave i x) :=
      map_sum _ _ _
    rw [ep, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [map_mul, Complex.conj_ofReal]
    have hw : wave (-(i:ℤ)) x = conj (wave i x) := fourier_neg
    rw [hw]
    ring
  simp_rw [hexp]
  rw [integral_finsetSum (range (K+1))
    (f := fun k x => (a k : ℂ) * (wave (-(k:ℤ)) x * poly K a x))
    (fun i _ => circle_int (continuous_const.mul ((continuous_wave _).mul (continuous_poly K a))))]
  apply sum_congr rfl
  intro i hi
  rw [integral_const_mul]
  change _ * fourierCoeff (poly K a) i = _
  rw [coeff_poly _ _ _ (Nat.le_of_lt_succ (mem_range.mp hi)), Complex.ofReal_pow, sq]

end K3
end

/-! The test-function inequality (6.3). This is valid for arbitrary L²
functions on the circle. It uses the modulus after integration. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped ComplexConjugate
namespace K3

abbrev OnCircle (f : Torus → ℂ) := MemLp f 2 haar

def onSet (V : Set Torus) (f : Torus → ℂ) : ℝ :=
  ∫ x in V, ‖f x‖^2 ∂haar

def whole (f : Torus → ℂ) : ℝ :=
  ∫ x, ‖f x‖^2 ∂haar

def testIntegral (u v : Torus → ℂ) : ℂ :=
  ∫ x, u x * conj (v x) ∂haar

theorem continuous_L2 {f : Torus → ℂ} (hf : Continuous f) : OnCircle f :=
  hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem int_sq {f : Torus → ℂ} (hf : OnCircle f) :
    Integrable (fun x => ‖f x‖^2) haar :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

theorem conj_L2 {f : Torus → ℂ} (hf : OnCircle f) :
    OnCircle (fun x => conj (f x)) := by
  apply hf.mono (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
  exact Eventually.of_forall fun x => (Complex.norm_conj _).le

theorem test_int {u v : Torus → ℂ} (hu : OnCircle u) (hv : OnCircle v) :
    Integrable (fun x => u x * conj (v x)) haar :=
  hu.integrable_mul (conj_L2 hv)

theorem test_point (F G f : ℂ) :
    ‖F‖^2 = ‖G‖^2 + ‖F-f‖^2 + 2*((F-G)*conj f).re - ‖G-f‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem test_le {F G f : Torus → ℂ} (hF : OnCircle F) (hG : OnCircle G)
    (hf : OnCircle f) (V : Set Torus) (h0 : ∀ x ∉ V, f x = 0) :
    onSet V F ≤ whole G + onSet V (F-f) + 2*‖testIntegral (F-G) f‖ := by
  let u := fun x => (F x-G x)*conj (f x)
  have hu : Integrable u haar := test_int (hF.sub hG) hf
  have hur : Integrable (fun x => (u x).re) haar := hu.re
  have he : (∫ x in V, (u x).re ∂haar) = (testIntegral (F-G) f).re := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact integral_re hu
    · intro x hx
      simp [u,h0 x hx]
  have ha := (int_sq hG).integrableOn (s:=V)
  have hb := (int_sq (hF.sub hf)).integrableOn (s:=V)
  have hc := hur.integrableOn (s:=V)
  have hab : Integrable (fun x => ‖G x‖^2 + ‖(F-f) x‖^2) (haar.restrict V) := ha.add hb
  calc
    onSet V F ≤ ∫ x in V, (‖G x‖^2 + ‖(F-f) x‖^2 + 2*(u x).re) ∂haar := by
      apply integral_mono (int_sq hF).integrableOn ((ha.add hb).add (hc.const_mul _))
      intro x
      dsimp only [Pi.add_apply,Pi.sub_apply]
      rw [test_point (F x) (G x) (f x)]
      exact sub_le_self _ (sq_nonneg _)
    _ = onSet V G + onSet V (F-f) + 2*(testIntegral (F-G) f).re := by
      rw [integral_add hab (hc.const_mul 2),
          integral_add ha hb,
        integral_const_mul,he]
      rfl
    _ ≤ _ := add_le_add (add_le_add
      (setIntegral_le_integral (int_sq hG) (Eventually.of_forall fun _ => sq_nonneg _))
      le_rfl) (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num))

theorem test_sub {u v f : Torus → ℂ} (hu : OnCircle u) (hv : OnCircle v)
    (hf : OnCircle f) :
    testIntegral (u-v) f = testIntegral u f - testIntegral v f := by
  simp only [testIntegral, Pi.sub_apply, sub_mul]
  exact integral_sub (test_int hu hf) (test_int hv hf)

theorem onSet_le {V : Set Torus} {f : Torus → ℂ} (hf : OnCircle f) :
    onSet V f ≤ whole f :=
  setIntegral_le_integral (int_sq hf) (Eventually.of_forall fun _ => sq_nonneg _)

theorem whole_onSet {V : Set Torus} {f : Torus → ℂ} (h : ∀ x ∉ V, f x = 0) :
    onSet V f = whole f :=
  setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [h x hx])

theorem onSet_nonneg (V : Set Torus) (f : Torus → ℂ) : 0 ≤ onSet V f :=
  integral_nonneg fun _ => sq_nonneg _

theorem whole_nonneg (f : Torus → ℂ) : 0 ≤ whole f := integral_nonneg fun _ => sq_nonneg _

end K3
end

/-! The signed convolution (2.2) and the passage to the integral in (2.13). -/
noncomputable section
open Finset MeasureTheory
open scoped ComplexConjugate
namespace K3

def length (N : ℕ) := ⌊Real.log ((N : ℝ) / (Real.log N)^20) / Real.log 2⌋₊

/-- Both cutoffs exceed N, so products up to the coefficient at N are exact.
The longer cutoff includes the entire convolution of a weight on [0,N] with D. -/
def cutoff (N L : ℕ) := N + 2 ^ L

def z (N L : ℕ) := poly (cutoff N L) (D L)

theorem total_pow (K L : ℕ) (hKL : 2^L ≤ K) :
    ∑ n ∈ range (K+1), powCount L n = L := by
  have hm : (↑(Icc 1 L) : Set ℕ).MapsTo (fun i => 2^i) (range (K+1)) := by
    intro i hi
    have hle := (mem_Icc.mp (show i ∈ Icc 1 L from hi)).2
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.pow_le_pow_right (by decide : 0 < 2) hle).trans hKL))
  have e := card_eq_sum_card_fiberwise hm
  rw [show (Icc 1 L).card = L from by simp] at e
  exact e.symm

theorem D_nonneg (L k : ℕ) : 0 ≤ D L k :=
  div_nonneg (by positivity) (by positivity)

theorem total_D (K L : ℕ) (hKL : 2^L ≤ K) (hL : 0 < L) :
    (∑ n ∈ range (K+1), D L n) = 1 := by
  unfold D
  rw [← sum_div, ← Nat.cast_sum, total_pow K L hKL, div_self (by positivity)]

theorem norm_z_le (N L : ℕ) (x : Torus) : ‖z N L x‖ ≤ 1 := by
  by_cases h : L = 0
  · simp [z, poly, h, D]
  have hsum := total_D (cutoff N L) L (Nat.le_add_left _ _) (by omega)
  unfold z poly
  apply (norm_sum_le _ _).trans
  simp only [norm_mul, wave_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (D_nonneg _ _)]
  exact hsum.le

def multiplier (N L : ℕ) (x : Torus) := ‖z N L x - (0.024 : ℂ)‖

theorem continuous_multiplier (N L : ℕ) : Continuous (multiplier N L) :=
  ((continuous_poly _ _).sub continuous_const).norm

theorem multiplier_le (N L : ℕ) (x : Torus) : multiplier N L x ≤ 1.024 := by
  have h : ‖(0.024 : ℂ)‖ = 0.024 := by
    rw [show (0.024 : ℂ) = ((0.024 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
  exact (norm_sub_le _ _).trans (by rw [h]; linarith only [norm_z_le N L x])

def form (N L : ℕ) (a b : ℕ → ℝ) : ℝ :=
  (conv (conv a b) (D L) N - 0.024 * conv a b N) / (2 * (N:ℝ))

theorem signed_eq_form (N L : ℕ) (w : ℕ → ℝ) :
    signed N L w = form N L (A N L w) (A N L w) := rfl

theorem conv_sub_left (a b c : ℕ → ℝ) (n : ℕ) :
    conv (fun k => a k - b k) c n = conv a c n - conv b c n := by
  simp only [conv, sub_mul, Finset.sum_sub_distrib]

theorem conv_sub_right (a b c : ℕ → ℝ) (n : ℕ) :
    conv a (fun k => b k - c k) n = conv a b n - conv a c n := by
  simp only [conv, mul_sub, Finset.sum_sub_distrib]

theorem form_sub_left (N L : ℕ) (a b c : ℕ → ℝ) :
    form N L (fun k => a k - b k) c = form N L a c - form N L b c := by
  have heq : conv (fun k => a k - b k) c = (fun n => conv a c n - conv b c n) :=
    funext (conv_sub_left a b c)
  rw [form, heq, conv_sub_left, form, form]
  ring

theorem form_sub_right (N L : ℕ) (a b c : ℕ → ℝ) :
    form N L a (fun k => b k - c k) = form N L a b - form N L a c := by
  have heq : conv a (fun k => b k - c k) = (fun n => conv a b n - conv a c n) :=
    funext (conv_sub_right a b c)
  rw [form, heq, conv_sub_left, form, form]
  ring

theorem form_decomp (N L : ℕ) (a g : ℕ → ℝ) :
    form N L a a = form N L a g + form N L g a - form N L g g +
      form N L (fun k => a k - g k) (fun k => a k - g k) := by
  rw [form_sub_left, form_sub_right, form_sub_right]
  ring

def energy (N : ℕ) (F : Torus → ℂ) (x : Torus) : ℝ := ‖F x‖^2/(2*(N:ℝ))

theorem continuous_energy (N : ℕ) (F : Torus → ℂ) (hF : Continuous F) :
    Continuous (energy N F) := (hF.norm.pow 2).div_const _

theorem form_exact (N L : ℕ) (a : ℕ → ℝ) :
    (∫ x, wave (-(N:ℤ)) x * (poly (cutoff N L) a x * poly (cutoff N L) a x) *
       (z N L x - (0.024 : ℂ)) ∂haar) =
    ((conv (conv a a) (D L) N - 0.024 * conv a a N : ℝ) : ℂ) := by
  let F := poly (cutoff N L) a
  have hn : N ≤ cutoff N L := Nat.le_add_right _ _
  have hc := (initial_poly hn a).mul_poly a hn
  have hz := hc.mul_poly (D L) hn
  have he : ∀ x, wave (-(N:ℤ)) x * (F x * F x) * (z N L x - 0.024) =
      wave (-(N:ℤ)) x * (F x * F x * z N L x) -
        (0.024:ℂ) * (wave (-(N:ℤ)) x * (F x * F x)) := by intro x; ring
  have hv : Continuous (fun x => wave (-(N:ℤ)) x * (F x * F x * z N L x)) :=
    (continuous_wave _).mul hz.cont
  have hw : Continuous (fun x => wave (-(N:ℤ)) x * (F x * F x)) :=
    (continuous_wave _).mul hc.cont
  change (∫ x, wave (-(N:ℤ)) x * (F x * F x) * (z N L x - 0.024) ∂haar) = _
  simp_rw [he]
  rw [integral_sub (circle_int hv)
      (circle_int (show Continuous (fun x => (0.024 : ℂ) * (wave (-(N:ℤ)) x * (F x * F x)))
        from continuous_const.mul hw)), integral_const_mul]
  change fourierCoeff (fun x => F x * F x * z N L x) N -
    0.024 * fourierCoeff (fun x => F x * F x) N = _
  unfold F z
  rw [hz.low _ le_rfl, hc.low _ le_rfl]
  push_cast
  norm_num

theorem abs_form_le (N L : ℕ) (a : ℕ → ℝ) :
    |form N L a a| ≤
      ∫ x, energy N (poly (cutoff N L) a) x * multiplier N L x ∂haar := by
  let F := poly (cutoff N L) a
  have h := norm_integral_le_integral_norm
    (μ := haar) (fun x => wave (-(N:ℤ)) x * (F x * F x) * (z N L x - 0.024))
  unfold F at h
  rw [form_exact, Complex.norm_real, Real.norm_eq_abs] at h
  simp only [norm_mul, wave_norm, one_mul, ← sq, norm_pow] at h
  unfold form energy multiplier
  rw [abs_div, abs_of_nonneg (show 0 ≤ 2 * (N:ℝ) by positivity)]
  simp_rw [div_mul_eq_mul_div]
  rw [integral_div]
  exact div_le_div_of_nonneg_right h (by positivity)

end K3
end
