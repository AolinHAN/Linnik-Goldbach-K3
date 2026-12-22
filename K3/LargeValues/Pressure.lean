import K3.PrimeSums.RationalGrids
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The binary cost and the two-block estimate -/

section
/-! §5.4. A recurrence for the number of nonzero digits in a signed
binary expansion without adjacent nonzero digits. We need only the
upper bound for the cost of adding a signed power and the two
recurrences for odd numbers modulo four. -/
namespace K3

def digitCost (n : ℕ) : ℕ :=
  if n ≤ 1 then n
  else if n%2=0 then digitCost (n/2)
  else min (digitCost (n/2)) (digitCost (n/2+1)) + 1
termination_by n
decreasing_by all_goals omega

@[simp] theorem digitCost_zero : digitCost 0 = 0 := by rw [digitCost];simp
@[simp] theorem digitCost_one : digitCost 1 = 1 := by rw [digitCost];simp

theorem digitCost_even (n : ℕ) : digitCost (2*n) = digitCost n := by
  by_cases h : n = 0
  · simp [h]
  · rw [digitCost,ite_eq_right (by omega : ¬ 2*n ≤ 1),ite_eq_left (by omega : 2*n%2 = 0),
      show 2*n/2=n by omega]

theorem digitCost_odd (n : ℕ) :
    digitCost (2*n+1) = min (digitCost n) (digitCost (n+1)) + 1 := by
  by_cases h : n = 0
  · simp [h]
  · rw [digitCost,ite_eq_right (by omega : ¬ 2*n+1 ≤ 1),ite_eq_right (by omega : ¬(2*n+1)%2 = 0),
      show (2*n+1)/2=n by omega]

theorem digitCost_lipschitz (n : ℕ) :
    digitCost (n+1) ≤ digitCost n+1 ∧ digitCost n ≤ digitCost (n+1)+1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 0
    · simp [h]
    have hu := ih (n/2) (by omega)
    rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with he|he
    · generalize n/2=m at he hu
      rw [he,digitCost_odd,digitCost_even]
      omega
    · generalize n/2=m at he hu
      rw [he,show 2*m+1+1=2*(m+1) by omega,digitCost_odd,digitCost_even]
      omega

def signedCost (z : ℤ) : ℕ := digitCost z.natAbs

@[simp] theorem signedCost_zero : signedCost 0 = 0 := by simp [signedCost]
@[simp] theorem signedCost_neg (z : ℤ) : signedCost (-z) = signedCost z := by simp [signedCost]

theorem signedCost_even (z : ℤ) : signedCost (2*z) = signedCost z := by
  simp [signedCost,Int.natAbs_mul,digitCost_even]

theorem signedCost_odd (z : ℤ) :
    signedCost (2*z+1) = min (signedCost z) (signedCost (z+1)) + 1 := by
  unfold signedCost
  rcases le_or_gt 0 z with h|h
  · rw [show (2*z+1).natAbs = 2*z.natAbs+1 by omega,
      show (z+1).natAbs = z.natAbs+1 by omega,digitCost_odd]
  · rw [show (2*z+1).natAbs = 2*(z+1).natAbs+1 by omega,
      show z.natAbs = (z+1).natAbs+1 by omega,digitCost_odd,min_comm]

theorem signedCost_lipschitz (z : ℤ) :
    signedCost (z+1) ≤ signedCost z+1 ∧ signedCost z ≤ signedCost (z+1)+1 := by
  unfold signedCost
  rcases le_or_gt 0 z with h|h
  · rw [show (z+1).natAbs = z.natAbs+1 by omega];exact digitCost_lipschitz _
  · rw [show z.natAbs = (z+1).natAbs+1 by omega]
    exact (digitCost_lipschitz _).symm

theorem signedCost_four_add (z : ℤ) :
    signedCost (4*z+1) = signedCost z+1 := by
  have ht := signedCost_lipschitz z
  rw [show 4*z+1 = 2*(2*z)+1 by omega,signedCost_odd,signedCost_even,signedCost_odd]
  omega

theorem signedCost_four_sub (z : ℤ) :
    signedCost (4*z-1) = signedCost z+1 := by
  rw [show 4*z-1 = -(4*(-z)+1) by omega,signedCost_neg,signedCost_four_add,signedCost_neg]

theorem signedCost_step (z : ℤ) (j : ℕ) :
    signedCost (z+2^j) ≤ signedCost z+1 := by
  induction j generalizing z with
  | zero => simpa using (signedCost_lipschitz z).1
  | succ j ih =>
    obtain ⟨v,hv⟩ : ∃ v, z = 2*v ∨ z = 2*v+1 := ⟨z/2,by omega⟩
    rw [pow_succ']
    rcases hv with he|he
    · rw [he,← mul_add,signedCost_even,signedCost_even]
      exact ih _
    · rw [he,show 2*v+1+2*2^j = 2*(v+2^j)+1 by ring,signedCost_odd,signedCost_odd,
        show v+2^j+1=v+1+2^j by ring]
      have h1 := ih v
      have h2 := ih (v+1)
      omega

theorem signedCost_sub (z : ℤ) (j : ℕ) :
    signedCost (z-2^j) ≤ signedCost z+1 := by
  rw [show z-2^j = -(-z+2^j) by ring,signedCost_neg]
  exact (signedCost_step (-z) j).trans_eq (by rw [signedCost_neg])

end K3
end

/-! A generating function version of the count in §5.4.
The two odd residue classes consume one nonzero digit and two places.
At this point no asymptotic approximation is necessary. -/
noncomputable section
open Finset
namespace K3

def wordBox (n : ℕ) : Finset ℤ := Icc (-(2:ℤ)^n) (2^n)
def wordSeries (r : ℝ) (n : ℕ) := ∑ z ∈ wordBox n, r^signedCost z

theorem in_wordBox {n : ℕ} {z : ℤ} :
    z ∈ wordBox n ↔ z.natAbs ≤ 2^n := by
  rw [wordBox,mem_Icc]
  have e : (2:ℤ)^n = ((2^n:ℕ):ℤ) := by simp
  rw [e];omega

theorem wordBox_split (n : ℕ) :
    wordBox (n+2) ⊆ (wordBox (n+1)).image (fun z => 2*z) ∪
      ((wordBox n).image (fun z => 4*z+1) ∪ (wordBox n).image (fun z => 4*z-1)) := by
  intro z hz
  rw [wordBox,mem_Icc,pow_succ,pow_succ] at hz
  simp only [wordBox,mem_union,mem_image,mem_Icc,pow_succ]
  rcases (show z%2=0 ∨ z%4=1 ∨ z%4=3 by omega) with h|h|h
  · exact Or.inl ⟨z/2,by omega,by omega⟩
  · exact Or.inr (Or.inl ⟨z/4,by omega,by omega⟩)
  · exact Or.inr (Or.inr ⟨(z+1)/4,by omega,by omega⟩)

theorem wordSeries_step {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    wordSeries r (n+2) ≤ wordSeries r (n+1) + 2*r*wordSeries r n := by
  let a := (wordBox (n+1)).image (fun z => 2*z)
  let b := (wordBox n).image (fun z => 4*z+1)
  let c := (wordBox n).image (fun z => 4*z-1)
  have hd : Disjoint b c := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨x,_,h⟩ := mem_image.mp hz
    obtain ⟨y,_,h'⟩ := mem_image.mp hz'
    omega
  have hd' : Disjoint a (b ∪ c) := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨x,_,h⟩ := mem_image.mp hz
    rcases mem_union.mp hz' with hv|hv <;>
      obtain ⟨y,_,h'⟩ := mem_image.mp hv <;> omega
  have ha : Function.Injective (fun z : ℤ => 2*z) := by intro x y h;dsimp only at h;omega
  have hb : Function.Injective (fun z : ℤ => 4*z+1) := by intro x y h;dsimp only at h;omega
  have hc : Function.Injective (fun z : ℤ => 4*z-1) := by intro x y h;dsimp only at h;omega
  have ht : wordSeries r (n+2) ≤ ∑ z ∈ a ∪ (b ∪ c), r^signedCost z :=
    sum_le_sum_of_subset_of_nonneg (wordBox_split _) (fun _ _ _ => pow_nonneg hr _)
  rw [sum_union hd', sum_union hd] at ht
  unfold a b c at ht
  rw [sum_image ha.injOn,sum_image hb.injOn,sum_image hc.injOn] at ht
  simp only [signedCost_even,signedCost_four_add,signedCost_four_sub,pow_succ,← sum_mul] at ht
  exact ht.trans_eq (by unfold wordSeries;ring)

theorem wordSeries_le {r v : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hv : 1 ≤ v)
    (he : v + 2*r ≤ v^2) (n : ℕ) :
    wordSeries r n ≤ 5*v^n := by
  have hp : 0 ≤ v := zero_le_one.trans hv
  have hsmall (j : ℕ) : wordSeries r j ≤ (wordBox j).card := by
    simpa only [wordSeries,sum_const,nsmul_eq_mul,mul_one] using
      (sum_le_sum (s:=wordBox j) (f:=fun z => r^signedCost z) (g:=fun _ => (1:ℝ))
        (fun _ _ => pow_le_one₀ hr hr'))
  induction n using Nat.twoStepInduction with
  | zero => exact (hsmall 0).trans (by norm_num [wordBox,Int.card_Icc])
  | one =>
    apply (hsmall 1).trans
    norm_num [wordBox,Int.card_Icc]
    linarith
  | more n hi hj =>
    apply (wordSeries_step hr n).trans
    apply (add_le_add hj (mul_le_mul_of_nonneg_left hi (by positivity))).trans
    have h := mul_le_mul_of_nonneg_right he (show 0 ≤ 5*v^n by positivity)
    simp only [pow_succ]
    linarith only [h]

end K3
end

/-! Optimization of the elementary generating function inequality.
The parameter r is the weight attached to a nonzero digit and v is
the positive characteristic root of the recurrence. -/
noncomputable section
open Finset
namespace K3

def entropy (β : ℝ) : ℝ :=
  (1-β)*Real.log (1-β) - β*Real.log β - (1-2*β)*Real.log (1-2*β) + β*Real.log 2

def growthRoot (β : ℝ) : ℝ := (1-β)/(1-2*β)
def digitPrice (β : ℝ) : ℝ := β*(1-β)/(2*(1-2*β)^2)

structure CostParameters (β v r : ℝ) : Prop where
  rpos : 0 < r
  rle : r ≤ 1
  vlo : 1 ≤ v
  vhi : v ≤ 2
  root : v + 2*r = v^2
  optimum : Real.log v - β*Real.log r = entropy β

theorem optimal_price {β : ℝ} (h1 : 0 < β) (h2 : β < 1/3) :
    CostParameters β (growthRoot β) (digitPrice β) := by
  have hp : 0 < 1-β := by linarith
  have hm : 0 < 1-2*β := by linarith
  unfold growthRoot digitPrice
  constructor
  · positivity
  · rw [div_le_one (by positivity)]
    nlinarith only [sq_nonneg (1-3*β),h2]
  · rw [one_le_div hm];linarith
  · rw [div_le_iff₀ hm];linarith
  · field_simp
    ring
  · rw [Real.log_div hp.ne' hm.ne', Real.log_div (by positivity) (by positivity),
      Real.log_mul h1.ne' hp.ne', Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity),
      Real.log_pow,entropy]
    push_cast
    ring

def padding (k : ℕ) : ℕ := Nat.log 2 (k+1)+1

theorem le_padding (k : ℕ) : k ≤ 2 ^ padding k :=
  (Nat.le_succ k).trans (Nat.lt_pow_succ_log_self (by decide : 1<2) (k+1)).le

theorem pow_padding {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 2) (k : ℕ) :
    v ^ padding k ≤ 2*((k:ℝ)+1) := by
  apply (pow_le_pow_left₀ h0 h1 _).trans
  have h := Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)
  rw [padding,pow_succ,mul_comm]
  exact_mod_cast (Nat.mul_le_mul_left 2 h)

theorem cost_exponential {β v r : ℝ} (h : CostParameters β v r) {k n : ℕ}
    (hk : (k:ℝ) ≤ n*β) :
    v^n/r^k ≤ Real.exp ((n:ℝ)*entropy β) := by
  have hv := zero_lt_one.trans_le h.vlo
  have hr := h.rpos
  have h0 : Real.log r ≤ 0 := Real.log_nonpos hr.le h.rle
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_div
    (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_exp,← h.optimum]
  linarith only [mul_le_mul_of_nonpos_right hk h0]

end K3
end

/-! An explicit upper bound for the set of frequencies arising from
a product of k real affine functions of a pair of blocks. Signed
representations of a frequency need not be unique. -/
noncomputable section
open Finset
namespace K3

def wordPairs (m n k : ℕ) :=
  ((wordBox (m+padding k)) ×ˢ (wordBox (n+padding k))).filter
    (fun z => signedCost z.1 + signedCost z.2 ≤ k)

theorem weighted_card {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (m n k : ℕ) :
    ((wordPairs m n k).card:ℝ)*r^k ≤
      wordSeries r (m+padding k)*wordSeries r (n+padding k) := by
  let w := fun z : ℤ × ℤ => r^signedCost z.1 * r^signedCost z.2
  have hi (z) (hz : z ∈ wordPairs m n k) : r^k ≤ w z := by
    unfold w;rw [← pow_add]
    exact pow_le_pow_of_le_one hr.le hr' (mem_filter.mp hz).2
  calc
    _ = ∑ _ ∈ wordPairs m n k, r^k := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ z ∈ wordPairs m n k, w z := sum_le_sum hi
    _ ≤ ∑ z ∈ wordBox (m+padding k) ×ˢ wordBox (n+padding k), w z :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by unfold w;positivity)
    _ = _ := by rw [sum_product,wordSeries,wordSeries,sum_mul];simp only [w,mul_sum]

theorem wordPairs_bound {β : ℝ} (h1 : 0 < β) (h2 : β < 1/3) {m n k : ℕ}
    (hk : (k:ℝ) ≤ (↑(m+n:ℕ):ℝ)*β) :
    ((wordPairs m n k).card:ℝ) ≤ 100*((k:ℝ)+1)^2 * Real.exp ((↑(m+n:ℕ):ℝ)*entropy β) := by
  let v := growthRoot β
  let r := digitPrice β
  have h : CostParameters β v r := optimal_price h1 h2
  have hv := zero_le_one.trans h.vlo
  have hr := h.rpos
  have hu := wordSeries_le hr.le h.rle h.vlo h.root.le
  have hc (j : ℕ) : wordSeries r j ≥ 0 := sum_nonneg fun _ _ => pow_nonneg hr.le _
  have h3 := (weighted_card h.rpos h.rle m n k).trans
    (mul_le_mul (hu _) (hu _) (hc _) (by positivity))
  have h4 := pow_le_pow_left₀ (pow_nonneg hv _) (pow_padding hv h.vhi k) 2
  have he := cost_exponential h hk
  calc
    _ ≤ (5*v^(m+padding k)*(5*v^(n+padding k)))/r^k :=
        (le_div_iff₀ (by positivity)).mpr h3
    _ = 25*(v^padding k)^2*(v^(m+n)/r^k) := by simp only [pow_add];ring
    _ ≤ 25*(2*((k:ℝ)+1))^2*Real.exp ((↑(m+n:ℕ):ℝ)*entropy β) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left h4 (by norm_num)) he
          (by positivity) (by positivity)
    _ = _ := by ring

structure TwoBlocks where
  a : ℕ
  m : ℕ
  b : ℕ
  n : ℕ

namespace TwoBlocks

def size (B : TwoBlocks) : ℕ := B.m+B.n

def encode (B : TwoBlocks) (w : ℤ × ℤ) : ℤ :=
  (2:ℤ)^B.a*w.1 + 2^B.b*w.2

def modes (B : TwoBlocks) (k : ℕ) : Finset ℤ :=
  (wordPairs B.m B.n k).image B.encode

theorem modes_bound (B : TwoBlocks) {β : ℝ} (h1 : 0 < β) (h2 : β < 1/3) {k : ℕ}
    (hk : (k:ℝ) ≤ B.size*β) :
    ((B.modes k).card:ℝ) ≤ 100*((k:ℝ)+1)^2 * Real.exp (B.size*entropy β) := by
  apply (Nat.cast_le.mpr (card_image_le (s:=wordPairs B.m B.n k) (f:=B.encode))).trans
  exact wordPairs_bound h1 h2 hk

end TwoBlocks
end K3
end

/-! Legal frequencies, before squaring the majorant. Keeping the
ordinary size bound separate prevents any loss in the degree from
padding the two signed strings. -/
noncomputable section
open Finset
namespace K3.TwoBlocks

def Indices (B : TwoBlocks) (j : ℕ) : Prop :=
  (∃ u < B.m, j = B.a+u) ∨ (∃ u < B.n, j = B.b+u)

def Within (B : TwoBlocks) (L : ℕ) : Prop := ∀ j, B.Indices j → j ≤ L

def Fits (B : TwoBlocks) (L k : ℕ) (z : ℤ) : Prop :=
  z.natAbs ≤ k*2^L ∧ ∃ x y : ℤ, x.natAbs ≤ k*2^B.m ∧ y.natAbs ≤ k*2^B.n ∧
    signedCost x + signedCost y ≤ k ∧ z = 2^B.a*x + 2^B.b*y

theorem fits_zero (B : TwoBlocks) (L k : ℕ) : B.Fits L k 0 := by
  refine ⟨by simp,0,0,?_⟩
  simp

theorem Fits.mono {B : TwoBlocks} {L k t : ℕ} {z : ℤ} (h : B.Fits L k z) (hk : k ≤ t) :
    B.Fits L t z := by
  obtain ⟨h0,x,y,h1,h2,h3,h4⟩ := h
  exact ⟨h0.trans (Nat.mul_le_mul_right _ hk),x,y,h1.trans (Nat.mul_le_mul_right _ hk),
    h2.trans (Nat.mul_le_mul_right _ hk),h3.trans hk,h4⟩

theorem Fits.neg {B : TwoBlocks} {L k : ℕ} {z : ℤ} (h : B.Fits L k z) :
    B.Fits L k (-z) := by
  obtain ⟨h0,x,y,h1,h2,h3,h4⟩ := h
  refine ⟨by simpa only [Int.natAbs_neg],-x,-y,?_⟩
  simp only [Int.natAbs_neg,signedCost_neg,h1,h2,h3,true_and]
  rw [h4];ring

theorem add_digit {j m k : ℕ} (hj : j ≤ m) {z : ℤ} (h : z.natAbs ≤ k*2^m) :
    (z+(2:ℤ)^j).natAbs ≤ (k+1)*2^m := by
  rw [Nat.succ_mul]
  apply (Int.natAbs_add_le _ _).trans
  apply Nat.add_le_add h
  rw [Int.natAbs_pow]
  exact Nat.pow_le_pow_right (by decide) hj

theorem Fits.step {B : TwoBlocks} {L k j : ℕ} {z : ℤ} (h : B.Fits L k z)
    (hr : B.Within L) (hj : B.Indices j) : B.Fits L (k+1) (z+2^j) := by
  obtain ⟨h0,x,y,h1,h2,h3,h4⟩ := h
  refine ⟨add_digit (hr j hj) h0,?_⟩
  rcases hj with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩
  · refine ⟨x+2^u,y,add_digit hu.le h1,h2.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),?_,?_⟩
    · have := signedCost_step x u;omega
    · rw [h4,pow_add];ring
  · refine ⟨x,y+2^u,h1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),add_digit hu.le h2,?_,?_⟩
    · have := signedCost_step y u;omega
    · rw [h4,pow_add];ring

theorem Fits.back {B : TwoBlocks} {L k j : ℕ} {z : ℤ} (h : B.Fits L k z)
    (hr : B.Within L) (hj : B.Indices j) : B.Fits L (k+1) (z-2^j) := by
  rw [show z-2^j = -(-z+2^j) by ring]
  exact (h.neg.step hr hj).neg

theorem Fits.mem {B : TwoBlocks} {L k : ℕ} {z : ℤ} (h : B.Fits L k z) : z ∈ B.modes k := by
  obtain ⟨_,x,y,h1,h2,h3,h4⟩ := h
  refine mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,h3⟩,h4.symm⟩
  · rw [in_wordBox,pow_add,mul_comm]
    exact h1.trans (Nat.mul_le_mul_right _ (le_padding _))
  · rw [in_wordBox,pow_add,mul_comm]
    exact h2.trans (Nat.mul_le_mul_right _ (le_padding _))

end K3.TwoBlocks
end

/-! The finite spectrum of a real function on the circle, including
negative frequencies. Parseval and the product formula are used
with an arbitrary finite set of possible frequencies. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace K3

theorem hCoeff_sum {ι : Type*} (s : Finset ι) {f : ι → Torus → ℝ}
    (h : ∀ i ∈ s, Continuous (f i)) (j : ℤ) :
    hCoeff (fun x => ∑ i ∈ s, f i x) j = ∑ i ∈ s, hCoeff (f i) j := by
  simp only [hCoeff,Complex.ofReal_sum,mul_sum]
  exact integral_finsetSum s (fun i hi => circle_int ((continuous_wave _).mul
    (Complex.continuous_ofReal.comp (h i hi))))

theorem hCoeff_add {f g : Torus → ℝ} (hf : Continuous f) (hg : Continuous g) (j : ℤ) :
    hCoeff (fun x => f x+g x) j = hCoeff f j+hCoeff g j := by
  simp only [hCoeff,Complex.ofReal_add,mul_add]
  exact integral_add (circle_int ((continuous_wave _).mul (Complex.continuous_ofReal.comp hf)))
    (circle_int ((continuous_wave _).mul (Complex.continuous_ofReal.comp hg)))

theorem hCoeff_scale (c : ℝ) (f : Torus → ℝ) (j : ℤ) :
    hCoeff (fun x => c*f x) j = (c:ℂ)*hCoeff f j := by
  simp only [hCoeff,Complex.ofReal_mul,mul_left_comm _ (c:ℂ),integral_const_mul]

theorem hCoeff_const (c : ℝ) {j : ℤ} (hj : j ≠ 0) :
    hCoeff (fun _ => c) j = 0 := by
  have h : (fun _ : Torus => (c:ℂ)) = fun x => (c:ℂ)*wave 0 x := by
    funext x;rw [wave,fourier_zero,mul_one]
  change fourierCoeff (fun _ : Torus => (c:ℂ)) j = 0
  rw [h,fourierCoeff.const_mul,wave,fourierCoeff_fourier,Pi.single_apply]
  simp [hj]

structure Spectrum (s : Finset ℤ) (f : Torus → ℝ) : Prop where
  cont : Continuous f
  vanish : ∀ j, j ∉ s → hCoeff f j = 0

theorem Spectrum.expand {s : Finset ℤ} {f : Torus → ℝ} (h : Spectrum s f) (x : Torus) :
    (f x:ℂ) = ∑ j ∈ s, hCoeff f j * wave j x := by
  let g : C(Torus,ℂ) := ⟨fun x => (f x:ℂ),Complex.continuous_ofReal.comp h.cont⟩
  have hg : Summable (fourierCoeff g) := summable_of_ne_finset_zero (s:=s) h.vanish
  have hs := has_pointwise_sum_fourier_series_of_summable (f:=g) hg x
  change HasSum (fun j => hCoeff f j * wave j x) (f x:ℂ) at hs
  rw [← hs.tsum_eq,tsum_eq_sum (s:=s)]
  intro j hj
  rw [h.vanish j hj,zero_mul]

theorem Spectrum.mul {s : Finset ℤ} {f g : Torus → ℝ} (h : Spectrum s f)
    (hg : Continuous g) (j : ℤ) :
    hCoeff (fun x => f x*g x) j = ∑ k ∈ s, hCoeff f k * hCoeff g (j-k) := by
  have he (x : Torus) :
      wave (-j) x * ((f x*g x:ℝ):ℂ) =
        ∑ k ∈ s, hCoeff f k * (wave (-(j-k)) x * (g x:ℂ)) := by
    rw [Complex.ofReal_mul,h.expand,sum_mul,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have h' : wave (-(j-k)) x = wave (-j) x * wave k x := by
      rw [show -(j-k) = -j+k by ring];exact fourier_add
    rw [h'];ring
  rw [hCoeff]
  simp_rw [he]
  rw [integral_finsetSum s
    (f:=fun k x => hCoeff f k * (wave (-(j-k)) x * (g x:ℂ)))
    (fun _ _ => circle_int (continuous_const.mul ((continuous_wave _).mul
      (Complex.continuous_ofReal.comp hg))))]
  exact sum_congr rfl fun _ _ => integral_const_mul _ _

theorem Spectrum.parseval {s : Finset ℤ} {f : Torus → ℝ} (h : Spectrum s f) :
    ∑ j ∈ s, ‖hCoeff f j‖^2 = ∫ x, f x ^ 2 ∂haar := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,← integral_complex_ofReal]
  have he (x : Torus) : ((f x^2:ℝ):ℂ) =
      ∑ k ∈ s, conj (hCoeff f k) * (wave (-k) x * (f x:ℂ)) := by
    rw [Complex.ofReal_pow,sq]
    have hx := congrArg (fun u : ℂ => conj u) (h.expand x)
    simp only [Complex.conj_ofReal,map_sum,map_mul] at hx
    conv_lhs => lhs;rw [hx]
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    have hw : wave (-i) x = conj (wave i x) := fourier_neg
    rw [hw,mul_assoc]
  simp_rw [he]
  rw [integral_finsetSum s
    (f:=fun k x => conj (hCoeff f k) * (wave (-k) x * (f x:ℂ)))
    (fun _ _ => circle_int (continuous_const.mul ((continuous_wave _).mul
      (Complex.continuous_ofReal.comp h.cont))))]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,mul_comm]
  rfl

end K3
end

/-! Directional averages over one or two blocks of consecutive powers.
Multiplication by one real mode changes a frequency by a single
signed power of two. -/
noncomputable section
open Finset MeasureTheory
open scoped ComplexConjugate
namespace K3

def projection (c : ℂ) (k : ℕ) (x : Torus) : ℝ := (c*lac k x).re

theorem projection_cont (c : ℂ) (k : ℕ) : Continuous (projection c k) :=
  Complex.continuous_re.comp (continuous_const.mul (continuous_wave _))

theorem projection_abs {c : ℂ} (hc : ‖c‖ = 1) (k : ℕ) (x : Torus) :
    |projection c k x| ≤ 1 :=
  (Complex.abs_re_le_norm (c*lac k x)).trans_eq (by rw [norm_mul,hc,lac_norm,mul_one])

def blockProjection (c : ℂ) (a m : ℕ) (x : Torus) :=
  ∑ j ∈ range m, projection c (a+j) x

theorem blockProjection_cont (c : ℂ) (a m : ℕ) : Continuous (blockProjection c a m) :=
  continuous_finsetSum _ fun _ _ => projection_cont _ _

theorem blockProjection_abs {c : ℂ} (hc : ‖c‖ = 1) (a m : ℕ) (x : Torus) :
    |blockProjection c a m x| ≤ m := by
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_sum (s:=range m) (fun j _ => projection_abs hc (a+j) x)).trans_eq
    (by simp)

theorem projection_coeff {f : Torus → ℝ} (hf : Continuous f) (c : ℂ) (k : ℕ) (j : ℤ) :
    hCoeff (fun x => f x*projection c k x) j =
    c/2 * hCoeff f (j-2^k) + conj c/2 * hCoeff f (j+2^k) := by
  have he (x : Torus) :
      wave (-j) x * ((f x*projection c k x:ℝ):ℂ) =
      c/2*(wave (-(j-2^k)) x * (f x:ℂ)) +
      conj c/2*(wave (-(j+2^k)) x * (f x:ℂ)) := by
    have h1 : wave (-(j-2^k)) x = wave (-j) x * wave (2^k) x := by
      rw [show -(j-2^k) = -j+2^k by ring];exact fourier_add
    have h2 : wave (-(j+2^k)) x = wave (-j) x * conj (wave (2^k) x) := by
      rw [show -(j+2^k) = -j+ -(2^k) by ring]
      exact (show wave (-j+ -(2^k)) x = wave (-j) x * wave (-(2^k)) x from fourier_add).trans
        (congrArg (fun t => wave (-j) x * t) fourier_neg)
    rw [Complex.ofReal_mul,projection,Complex.re_eq_add_conj,map_mul,h1,h2,lac,
      Nat.cast_pow,Nat.cast_ofNat]
    ring
  rw [hCoeff]
  simp_rw [he]
  have hi (t : ℂ) (l : ℤ) : Integrable (fun x => t*(wave l x*(f x:ℂ))) haar :=
    circle_int (continuous_const.mul ((continuous_wave _).mul (Complex.continuous_ofReal.comp hf)))
  rw [integral_add (hi _ _) (hi _ _),integral_const_mul,integral_const_mul]
  rfl

namespace TwoBlocks

def value (B : TwoBlocks) (c : ℂ) (x : Torus) :=
  blockProjection c B.a B.m x + blockProjection c B.b B.n x

def mean (B : TwoBlocks) (c : ℂ) (x : Torus) :=
  (B.size:ℝ)⁻¹ * B.value c x

theorem value_cont (B : TwoBlocks) (c : ℂ) : Continuous (B.value c) :=
  (blockProjection_cont c B.a B.m).add (blockProjection_cont c B.b B.n)

theorem mean_cont (B : TwoBlocks) (c : ℂ) : Continuous (B.mean c) :=
  continuous_const.mul (B.value_cont c)

theorem mean_abs (B : TwoBlocks) {c : ℂ} (hc : ‖c‖ = 1) (x : Torus) :
    |B.mean c x| ≤ 1 := by
  have h : |B.value c x| ≤ B.size :=
    (abs_add_le _ _).trans ((add_le_add (blockProjection_abs hc _ _ x)
      (blockProjection_abs hc _ _ x)).trans_eq (Nat.cast_add _ _).symm)
  rw [mean,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (B.size:ℝ)⁻¹)]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans inv_mul_le_one

def Admits (B : TwoBlocks) (L k : ℕ) (f : Torus → ℝ) : Prop :=
  ∀ j, hCoeff f j ≠ 0 → B.Fits L k j

theorem vanishes_block {B : TwoBlocks} {L k a m : ℕ} {f : Torus → ℝ}
    (hf : Continuous f) (hs : B.Admits L k f) (hr : B.Within L)
    (h : ∀ u < m, B.Indices (a+u)) {j : ℤ} (hj : ¬ B.Fits L (k+1) j) (c : ℂ) :
    hCoeff (fun x => f x*blockProjection c a m x) j = 0 := by
  simp only [blockProjection,mul_sum]
  rw [hCoeff_sum (range m) (f:=fun u x => f x*projection c (a+u) x)
    (fun _ _ => hf.mul (projection_cont _ _))]
  refine sum_eq_zero fun u hu => ?_
  have hi := h u (mem_range.mp hu)
  have hm : hCoeff f (j-2^(a+u)) = 0 := by
    by_contra hn
    exact hj (by simpa only [sub_add_cancel] using (hs _ hn).step hr hi)
  have hp : hCoeff f (j+2^(a+u)) = 0 := by
    by_contra hn
    exact hj (by simpa only [add_sub_cancel_right] using (hs _ hn).back hr hi)
  rw [projection_coeff hf,hm,hp];ring

theorem vanishes_mean {B : TwoBlocks} {L k : ℕ} {f : Torus → ℝ}
    (hf : Continuous f) (hs : B.Admits L k f) (hr : B.Within L)
    {j : ℤ} (hj : ¬ B.Fits L (k+1) j) (c : ℂ) :
    hCoeff (fun x => f x*B.mean c x) j = 0 := by
  simp only [mean,mul_left_comm (f _) (B.size:ℝ)⁻¹]
  rw [hCoeff_scale]
  simp only [value,mul_add]
  rw [hCoeff_add (f:=fun x => f x * blockProjection c B.a B.m x)
    (g:=fun x => f x * blockProjection c B.b B.n x)
    (hf.mul (blockProjection_cont _ _ _))
    (hf.mul (blockProjection_cont _ _ _))]
  rw [vanishes_block hf hs hr (a:=B.a) (m:=B.m)
      (fun u hu => Or.inl ⟨u,hu,rfl⟩) hj,
    vanishes_block hf hs hr (a:=B.b) (m:=B.n)
      (fun u hu => Or.inr ⟨u,hu,rfl⟩) hj]
  ring

end TwoBlocks
end K3
end

/-! The Wiener norm of a square. We first translate a frequency
interval injectively, then use Cauchy's inequality only on the
possible frequencies of the unsquared polynomial. -/
noncomputable section
open Finset MeasureTheory
namespace K3

def symBand (N : ℕ) := Icc (-(N:ℤ)) (N:ℤ)

theorem coeffMass_eq (N : ℕ) (f : Torus → ℝ) :
    coeffMass f N = ∑ j ∈ symBand N, ‖hCoeff f j‖ := by
  induction N with
  | zero => simp [coeffMass,symBand]
  | succ N ih =>
    have e : symBand (N+1) = insert ((N:ℤ)+1) (insert (-((N:ℤ)+1)) (symBand N)) := by
      ext j;simp only [symBand,mem_insert,mem_Icc,Nat.cast_add,Nat.cast_one];omega
    have h1 : (N:ℤ)+1 ∉ insert (-((N:ℤ)+1)) (symBand N) := by
      simp only [symBand,mem_insert,mem_Icc];omega
    have h2 : -((N:ℤ)+1) ∉ symBand N := by rw [symBand,mem_Icc];omega
    rw [e,sum_insert h1,sum_insert h2,← ih,coeffMass,coeffMass,sum_Icc_succ_top
      (by omega : 1 ≤ N+1),coeffPair,Nat.cast_add,Nat.cast_one]
    ring

theorem Spectrum.partial_norm {s : Finset ℤ} {f : Torus → ℝ} (h : Spectrum s f)
    (t : Finset ℤ) (k : ℤ) :
    (∑ j ∈ t, ‖hCoeff f (j-k)‖) ≤ ∑ j ∈ s, ‖hCoeff f j‖ := by
  have hi : Function.Injective (fun j : ℤ => j-k) := fun _ _ he => sub_left_inj.mp he
  have he : ∑ j ∈ t, ‖hCoeff f (j-k)‖ =
      ∑ j ∈ t.image (fun j => j-k), ‖hCoeff f j‖ := by rw [sum_image hi.injOn]
  rw [he]
  let u := t.image (fun j => j-k)
  have ht : (∑ j ∈ u ∩ s, ‖hCoeff f j‖) = ∑ j ∈ u, ‖hCoeff f j‖ := by
    refine sum_subset inter_subset_left fun j hj hn => ?_
    rw [h.vanish _ (fun hs => hn (mem_inter.mpr ⟨hj,hs⟩)),norm_zero]
  rw [← ht]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => norm_nonneg _

theorem Spectrum.square_mass {s : Finset ℤ} {f : Torus → ℝ} (h : Spectrum s f)
    (N : ℕ) :
    coeffMass (fun x => f x ^2) N ≤ s.card * ∫ x, f x ^ 2 ∂haar := by
  let w := fun k => ‖hCoeff f k‖
  have h1 (j : ℤ) : ‖hCoeff (fun x => f x^2) j‖ ≤ ∑ k ∈ s, w k*w (j-k) := by
    simp only [sq,h.mul h.cont]
    apply (norm_sum_le _ _).trans_eq
    exact sum_congr rfl fun _ _ => norm_mul _ _
  rw [coeffMass_eq,← h.parseval]
  apply (sum_le_sum (s:=symBand N) (fun j _ => h1 j)).trans
  rw [sum_comm]
  calc
    _ ≤ ∑ k ∈ s, w k * (∑ j ∈ s, w j) := by
      refine sum_le_sum fun k _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (h.partial_norm _ _) (norm_nonneg _)
    _ = (∑ k ∈ s, w k)^2 := by rw [← sum_mul,sq]
    _ ≤ _ := by
      simpa [w] using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) w

theorem Spectrum.band_square {s : Finset ℤ} {f : Torus → ℝ} (h : Spectrum s f)
    {T N : ℕ} (hd : ∀ k ∈ s, k.natAbs ≤ T) (hT : T+T ≤ N) :
    BandLimited (fun x => f x^2) N := by
  intro j hj
  simp only [sq,h.mul h.cont]
  refine sum_eq_zero fun k hk => ?_
  have he : j-k ∉ s := fun h' => by
    have h1 := hd _ hk
    have h2 := hd _ h'
    omega
  rw [h.vanish _ he,mul_zero]

theorem coeffMass_sum {ι : Type*} (s : Finset ι) {f : ι → Torus → ℝ}
    (h : ∀ i ∈ s, Continuous (f i)) (N : ℕ) :
    coeffMass (fun x => ∑ i ∈ s, f i x) N ≤ ∑ i ∈ s, coeffMass (f i) N := by
  simp only [coeffMass_eq,hCoeff_sum s h]
  rw [sum_comm (s:=s)]
  exact sum_le_sum fun _ _ => norm_sum_le _ _

theorem band_sum {ι : Type*} (s : Finset ι) {f : ι → Torus → ℝ}
    (h : ∀ i ∈ s, Continuous (f i)) {N : ℕ} (hb : ∀ i ∈ s, BandLimited (f i) N) :
    BandLimited (fun x => ∑ i ∈ s, f i x) N := by
  intro j hj
  rw [hCoeff_sum s h]
  exact sum_eq_zero fun i hi => hb i hi _ hj

end K3
end

/-! A polynomial specified by a list with repetitions, normalized at h.
We retain its signed value until squaring, so that the frequency count
uses the degree of the polynomial, not twice that degree. -/
noncomputable section
open MeasureTheory Finset
namespace K3

def rootProduct (u : List ℝ) (h x : ℝ) : ℝ :=
  (u.map (fun y => (x-y)/(h-y))).prod

@[simp] theorem rootProduct_nil (h x : ℝ) : rootProduct [] h x = 1 := by simp [rootProduct]

theorem rootProduct_cons (y h x : ℝ) (u : List ℝ) :
    rootProduct (y::u) h x = (h-y)⁻¹ * (rootProduct u h x * x + (-y)*rootProduct u h x) := by
  simp only [rootProduct,List.map_cons,List.prod_cons,div_eq_mul_inv];ring

theorem rootProduct_append (u v : List ℝ) (h x : ℝ) :
    rootProduct (u++v) h x = rootProduct u h x * rootProduct v h x := by
  simp [rootProduct]

theorem rootProduct_ge_one {u : List ℝ} {h x : ℝ} (hu : ∀ y ∈ u, y < h) (hx : h ≤ x) :
    1 ≤ rootProduct u h x := by
  induction u with
  | nil => simp
  | cons y u ih =>
    have hy := hu y List.mem_cons_self
    have hv : 1 ≤ (x-y)/(h-y) := (one_le_div (sub_pos.mpr hy)).mpr
      (sub_le_sub_right hx y)
    exact one_le_mul_of_one_le_of_one_le hv (ih (fun z hz => hu z (List.mem_cons_of_mem _ hz)))

theorem rootProduct_cont (u : List ℝ) (h : ℝ) : Continuous (rootProduct u h) := by
  induction u with
  | nil => simp only [show rootProduct [] h = fun _ => 1 by ext;simp];exact continuous_const
  | cons y u ih =>
    have e : rootProduct (y::u) h =
        fun x => (h-y)⁻¹*(rootProduct u h x*x+(-y)*rootProduct u h x) := by
      funext x;exact rootProduct_cons _ _ _ _
    rw [e]
    exact continuous_const.mul ((ih.mul continuous_id).add (continuous_const.mul ih))

namespace TwoBlocks

def polynomial (B : TwoBlocks) (c : ℂ) (h : ℝ) (u : List ℝ) (x : Torus) :=
  rootProduct u h (B.mean c x)

theorem polynomial_cont (B : TwoBlocks) (c : ℂ) (h : ℝ) (u : List ℝ) :
    Continuous (B.polynomial c h u) :=
  (rootProduct_cont _ _).comp (B.mean_cont c)

theorem polynomial_admits {B : TwoBlocks} {L : ℕ} (hr : B.Within L)
    (c : ℂ) (h : ℝ) (u : List ℝ) : B.Admits L u.length (B.polynomial c h u) := by
  induction u with
  | nil =>
    intro j hj
    by_cases he : j=0
    · subst j;exact fits_zero _ _ _
    exact False.elim (hj (hCoeff_const 1 he))
  | cons y u ih =>
    intro j hj
    rw [List.length_cons]
    by_contra hbad
    have h0 : hCoeff (B.polynomial c h u) j = 0 := by
      by_contra hz
      exact hbad ((ih _ hz).mono (Nat.le_succ _))
    have hf := B.polynomial_cont c h u
    have he : B.polynomial c h (y::u) =
        fun x => (h-y)⁻¹ * (B.polynomial c h u x * B.mean c x +
          (-y)*B.polynomial c h u x) := by
      funext x;exact rootProduct_cons _ _ _ _
    apply hj
    rw [he,hCoeff_scale,hCoeff_add
      (f:=fun x => B.polynomial c h u x * B.mean c x)
      (g:=fun x => (-y)*B.polynomial c h u x) (hf.mul (B.mean_cont c)) (continuous_const.mul hf),
      vanishes_mean hf ih hr hbad,hCoeff_scale,h0]
    ring

def possible (B : TwoBlocks) (L k : ℕ) :=
  (B.modes k).filter (fun j => j.natAbs ≤ k*2^L)

theorem polynomial_spectrum {B : TwoBlocks} {L : ℕ} (hr : B.Within L)
    (c : ℂ) (h : ℝ) (u : List ℝ) : Spectrum (B.possible L u.length) (B.polynomial c h u) := by
  refine ⟨B.polynomial_cont _ _ _,fun j hj => ?_⟩
  by_contra hz
  have hu := polynomial_admits hr c h u _ hz
  exact hj (mem_filter.mpr ⟨hu.mem,hu.1⟩)

def majorant (B : TwoBlocks) (c : ℂ) (h : ℝ) (u : List ℝ) (x : Torus) :=
  B.polynomial c h u x ^2

theorem majorant_cont (B : TwoBlocks) (c : ℂ) (h : ℝ) (u : List ℝ) :
    Continuous (B.majorant c h u) := (B.polynomial_cont _ _ _).pow 2

theorem majorant_band {B : TwoBlocks} {L N : ℕ} (hr : B.Within L)
    (c : ℂ) (h : ℝ) (u : List ℝ) (hn : 2*u.length*2^L ≤ N) :
    BandLimited (B.majorant c h u) N := by
  apply (polynomial_spectrum hr c h u).band_square (T:=u.length*2^L)
    (fun _ hk => (mem_filter.mp hk).2)
  rwa [← two_mul,← mul_assoc]

theorem majorant_mass {B : TwoBlocks} {L : ℕ} (hr : B.Within L)
    (c : ℂ) (h : ℝ) (u : List ℝ) (N : ℕ)
    {β : ℝ} (hb : 0 < β) (hb' : β < 1/3) (hk : (u.length:ℝ) ≤ B.size*β) :
    coeffMass (B.majorant c h u) N ≤
      100*((u.length:ℝ)+1)^2 * Real.exp (B.size*entropy β) *
        ∫ x, B.majorant c h u x ∂haar := by
  apply ((polynomial_spectrum hr c h u).square_mass N).trans
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (card_filter_le _ _)).trans (B.modes_bound hb hb' hk))
    (integral_nonneg fun x => sq_nonneg _)

end TwoBlocks
end K3
end

/-! §5.1. A pointwise positive test for the doubling map implies
a moment bound with an arbitrary nonnegative continuous factor
depending on the future. This also treats nonadjacent blocks. -/
noncomputable section
open MeasureTheory Finset
namespace K3

def antipode : Torus := shift (1 : ZMod 2)

theorem two_antipode : (2:ℕ) • antipode = 0 := shift_q _

theorem dilated_integral {d : ℕ} (hd : 0 < d) {g : Torus → ℝ} (hg : Continuous g) :
    (∫ x, g (d • x) ∂haar) = ∫ x, g x ∂haar := by
  have h := dilation_preserve hd
  have he := integral_map (μ:=haar) h.measurable.aemeasurable hg.aestronglyMeasurable
  rw [h.map_eq] at he
  exact he.symm

def exponential (c : ℂ) (s : ℝ) (a m : ℕ) (x : Torus) :=
  Real.exp (s * blockProjection c a m x)

theorem exponential_cont (c : ℂ) (s : ℝ) (a m : ℕ) : Continuous (exponential c s a m) :=
  (continuous_const.mul (blockProjection_cont c a m)).rexp

theorem exponential_pos (c : ℂ) (s : ℝ) (a m : ℕ) (x : Torus) :
    0 < exponential c s a m x := Real.exp_pos _

theorem exponential_translate (c : ℂ) (s : ℝ) (a m u : ℕ) (x : Torus) :
    exponential c s a m ((2^u:ℕ) • x) = exponential c s (u+a) m x := by
  simp only [exponential,blockProjection,projection,lac_shift,add_assoc]

theorem exponential_step (c : ℂ) (s : ℝ) (m : ℕ) (x : Torus) :
    exponential c s 0 (m+1) x =
      Real.exp (s * projection c 0 x) * exponential c s 0 m ((2:ℕ) • x) := by
  rw [show (2:ℕ) = 2^1 by decide,exponential_translate]
  simp only [exponential,blockProjection,zero_add,sum_range_succ',add_zero]
  rw [add_comm _ (projection c 0 x),mul_add,Real.exp_add]
  simp only [add_comm 1]

/-- The function is scaled so that its minimum is at least one. -/
structure PressureTest (c : ℂ) (s P C : ℝ) (f : Torus → ℝ) : Prop where
  cont : Continuous f
  lower : ∀ x, 1 ≤ f x
  upper : ∀ x, f x ≤ C
  step : ∀ x, f x * Real.exp (s * projection c 0 x) +
      f (x+antipode) * Real.exp (s * projection c 0 (x+antipode)) ≤
      2 * Real.exp P * f ((2:ℕ) • x)

namespace PressureTest

variable {c : ℂ} {s P C : ℝ} {f : Torus → ℝ} (h : PressureTest c s P C f)
include h

theorem constant_pos : 0 < C := zero_lt_one.trans_le ((h.lower 0).trans (h.upper 0))

theorem iterate_once {g : Torus → ℝ} (hg : Continuous g) (hn : ∀ x, 0 ≤ g x) :
    (∫ x, f x * Real.exp (s*projection c 0 x) * g ((2:ℕ) • x) ∂haar) ≤
      Real.exp P * ∫ x, f x*g x ∂haar := by
  let d := fun x : Torus => (2:ℕ) • x
  let w := fun x => f x * Real.exp (s*projection c 0 x) * g (d x)
  have hd : Continuous d := continuous_nsmul _
  have hw : Continuous w :=
    (h.cont.mul (continuous_const.mul (projection_cont c 0)).rexp).mul (hg.comp hd)
  have he (x : Torus) : d (x+antipode) = d x := by
    rw [show d (x+antipode) = (2:ℕ) • (x+antipode) from rfl,smul_add,two_antipode,add_zero]
  have hw' : Continuous (fun x => w (x+antipode)) := hw.comp (continuous_id.add continuous_const)
  have hm : (∫ x, w x+w (x+antipode) ∂haar) ≤
        ∫ x, 2*Real.exp P*(f (d x)*g (d x)) ∂haar := by
    apply integral_mono (circle_int (hw.add (hw.comp (continuous_id.add continuous_const))))
      (circle_int (continuous_const.mul ((h.cont.comp hd).mul (hg.comp hd))))
    intro x
    change w x + w (x+antipode) ≤ 2*Real.exp P*(f (d x)*g (d x))
    unfold w
    rw [he,← add_mul,← mul_assoc (2 * Real.exp P)]
    exact mul_le_mul_of_nonneg_right (h.step x) (hn _)
  rw [integral_add (circle_int hw) (circle_int hw'),
    integral_add_right_eq_self,integral_const_mul] at hm
  have hd' : (∫ x, f (d x)*g (d x) ∂haar) = ∫ x, f x*g x ∂haar :=
    dilated_integral (g:=fun x => f x*g x) (by decide : 0 < 2) (h.cont.mul hg)
  rw [hd'] at hm
  change (∫ x, w x ∂haar) ≤ _
  linarith only [hm]

theorem iterate {g : Torus → ℝ} (hg : Continuous g) (hn : ∀ x, 0 ≤ g x) (m : ℕ) :
    (∫ x, f x*exponential c s 0 m x*g ((2^m:ℕ) • x) ∂haar) ≤
      Real.exp ((m:ℝ)*P) * ∫ x, f x*g x ∂haar := by
  induction m with
  | zero => simp [exponential,blockProjection]
  | succ m ih =>
    let u := fun x : Torus => exponential c s 0 m x*g ((2^m:ℕ) • x)
    have hu : Continuous u := (exponential_cont _ _ _ _).mul (hg.comp (continuous_nsmul _))
    have hp := h.iterate_once hu (fun x => mul_nonneg (exponential_pos _ _ _ _ _).le (hn _))
    have he (x : Torus) :
        f x*exponential c s 0 (m+1) x*g ((2^(m+1):ℕ) • x) =
          f x*Real.exp (s*projection c 0 x)*u ((2:ℕ) • x) := by
      rw [exponential_step,pow_succ,mul_smul]
      unfold u;ring
    have hv (x : Torus) : f x*u x = f x*exponential c s 0 m x*g ((2^m:ℕ) • x) :=
      (mul_assoc _ _ _).symm
    simp_rw [he]
    apply hp.trans
    simp_rw [hv]
    rw [Nat.cast_succ,add_mul,one_mul,add_comm _ P,Real.exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le

end PressureTest
end K3
end

/-! The exponential moment for a pair of disjoint blocks, with
arbitrary gap. There is only a fixed extra multiplicative constant. -/
noncomputable section
open MeasureTheory
namespace K3

def TwoBlocks.Ordered (B : TwoBlocks) := B.a+B.m ≤ B.b

namespace PressureTest

variable {c : ℂ} {s P C : ℝ} {f : Torus → ℝ} (h : PressureTest c s P C f)
include h

theorem integral_bound {g : Torus → ℝ} (hg : Continuous g) (hn : ∀ x, 0 ≤ g x) (m : ℕ) :
    (∫ x, exponential c s 0 m x * g ((2^m:ℕ) • x) ∂haar) ≤
      C * Real.exp ((m:ℝ)*P) * ∫ x, g x ∂haar := by
  have hh : Continuous (fun x : Torus => g ((2^m:ℕ) • x)) :=
    hg.comp (continuous_nsmul _)
  have he := exponential_cont c s 0 m
  have hb : (∫ x, f x*g x ∂haar) ≤ C * ∫ x, g x ∂haar := by
    rw [← integral_const_mul]
    exact integral_mono (circle_int (h.cont.mul hg)) (circle_int (continuous_const.mul hg))
      (fun x => mul_le_mul_of_nonneg_right (h.upper x) (hn x))
  have hu := (h.iterate hg hn m).trans (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)
  rw [← mul_assoc,mul_comm (Real.exp _)] at hu
  apply le_trans _ hu
  exact integral_mono (circle_int (he.mul hh)) (circle_int ((h.cont.mul he).mul hh))
    (fun x => mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (exponential_pos _ _ _ _ _).le (h.lower x)) (hn _))

theorem single (a m : ℕ) :
    (∫ x, exponential c s a m x ∂haar) ≤ C * Real.exp ((m:ℝ)*P) := by
  have he := dilated_integral (show 0 < (2:ℕ)^a by positivity) (exponential_cont c s 0 m)
  simp only [exponential_translate,add_zero] at he
  rw [he]
  simpa using h.integral_bound (g:=fun _ => 1) continuous_const (fun _ => zero_le_one) m

theorem shifted {g : Torus → ℝ} (hg : Continuous g) (hn : ∀ x, 0 ≤ g x) (a m : ℕ) :
    (∫ x, exponential c s a m x * g ((2^(a+m):ℕ) • x) ∂haar) ≤
      C * Real.exp ((m:ℝ)*P) * ∫ x, g x ∂haar := by
  have he := dilated_integral (show 0 < (2:ℕ)^a by positivity)
    (g:=fun x => exponential c s 0 m x*g ((2^m:ℕ) • x))
    ((exponential_cont _ _ _ _).mul (hg.comp (continuous_nsmul _)))
  simp only [exponential_translate,add_zero,← mul_smul,← pow_add,add_comm m a] at he
  rw [he]
  exact h.integral_bound hg hn m

theorem two_blocks (B : TwoBlocks) (hb : B.Ordered) :
    (∫ x, Real.exp (s * B.value c x) ∂haar) ≤
      C^2 * Real.exp (B.size*P) := by
  let d := B.b - (B.a+B.m)
  have hd : B.a+B.m+d = B.b := Nat.add_sub_of_le hb
  have he := h.shifted (exponential_cont c s d B.n)
    (fun x => (exponential_pos _ _ _ _ x).le) B.a B.m
  simp only [exponential_translate,hd] at he
  have hC := h.constant_pos
  have hu := he.trans (mul_le_mul_of_nonneg_left (h.single d B.n)
    (show 0 ≤ C * Real.exp (B.m*P) by positivity))
  have hx (x : Torus) : Real.exp (s*B.value c x) =
      exponential c s B.a B.m x * exponential c s B.b B.n x := by
    rw [TwoBlocks.value,mul_add,Real.exp_add];rfl
  simp_rw [hx]
  apply hu.trans_eq
  rw [TwoBlocks.size,Nat.cast_add,add_mul,Real.exp_add]
  ring

end PressureTest
end K3
end

/-! Exponential majorization on a finite grid of slopes. At each point
we may choose the best slope and then dominate by the positive sum.
This avoids any assumption on a limiting distribution of the means. -/
noncomputable section
open MeasureTheory Finset Filter
namespace K3

structure PressureData (c : ℂ) where
  s : Fin 401 → ℝ
  P : Fin 401 → ℝ
  test : ∀ j, ∃ f, PressureTest c (s j) (P j) 200 f

def tilt {c : ℂ} (D : PressureData c) (j : Fin 401) (x : ℝ) :=
  D.s j * x - D.P j

def tilted {c : ℂ} (B : TwoBlocks) (D : PressureData c) (J : ℝ) (j : Fin 401) (x : Torus) :=
  Real.exp (B.size * (tilt D j (B.mean c x) - J))

theorem tilted_cont {c : ℂ} (B : TwoBlocks) (D : PressureData c) (J : ℝ) (j : Fin 401) :
    Continuous (tilted B D J j) :=
  (continuous_const.mul (((continuous_const.mul (B.mean_cont c)).sub
    continuous_const).sub continuous_const)).rexp

theorem tilted_mean {c : ℂ} {B : TwoBlocks} (hb : B.Ordered) (hn : 0 < B.size)
    (D : PressureData c) (J : ℝ) (j : Fin 401) :
    (∫ x, tilted B D J j x ∂haar) ≤ 200^2 * Real.exp (-(B.size:ℝ)*J) := by
  obtain ⟨f,hf⟩ := D.test j
  have he (x : Torus) : tilted B D J j x =
      Real.exp (-(B.size:ℝ)*(D.P j+J)) * Real.exp (D.s j*B.value c x) := by
    rw [tilted,tilt,TwoBlocks.mean,← Real.exp_add]
    congr 1
    have hp : 0 < (B.size:ℝ) := by positivity
    field_simp
    ring
  simp_rw [he]
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (hf.two_blocks B hb) (Real.exp_pos _).le).trans_eq
  rw [mul_left_comm,← Real.exp_add]
  congr 2;ring

def polynomialLoss (n : ℕ) (J : ℝ) := (401:ℝ)*200^2 * Real.exp (-(n:ℝ)*J)

theorem polynomial_mean {c : ℂ} (hc : ‖c‖ = 1) {B : TwoBlocks} (hb : B.Ordered)
    (hn : 0 < B.size) {D : PressureData c} {h J : ℝ} {u : List ℝ}
    (hu : ∀ x : ℝ, |x| ≤ 1 → ∃ j : Fin 401, rootProduct u h x ^ 2 ≤
      Real.exp (B.size * (tilt D j x - J))) :
    (∫ x, B.majorant c h u x ∂haar) ≤ polynomialLoss B.size J := by
  have hf := fun j => tilted_cont B D J j
  have he : (∫ x, B.majorant c h u x ∂haar) ≤
      ∫ x, ∑ j : Fin 401, tilted B D J j x ∂haar := by
    apply integral_mono (circle_int (B.majorant_cont _ _ _))
      (circle_int (continuous_finsetSum _ (fun j _ => hf j)))
    intro x
    obtain ⟨j,hj⟩ := hu _ (B.mean_abs hc x)
    exact hj.trans (single_le_sum (f:=fun j => tilted B D J j x)
      (fun _ _ => (Real.exp_pos _).le) (mem_univ j))
  refine he.trans ?_
  rw [integral_finsetSum univ (f:=tilted B D J) (fun j _ => circle_int (hf j))]
  apply (sum_le_sum (s:=univ) (fun j _ => tilted_mean hb hn D J j)).trans_eq
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,polynomialLoss,Nat.cast_ofNat,mul_assoc]

/-- A scalar polynomial for each large degree parameter n. This
intermediate statement has no dependence on the block position. -/
def ScalarPolynomials (c : ℂ) (h t : ℝ) : Prop :=
  ∃ (D : PressureData c) (β J : ℝ), 0 < β ∧ β < 1/3 ∧
    Real.log 2 * (t+8*kSmall) ≤ J ∧ entropy β-J ≤ Real.log 2 * (t-8*kSmall) ∧
    ∀ᶠ n : ℕ in atTop, ∃ u : List ℝ, (u.length:ℝ) ≤ n*β ∧
      (∀ y ∈ u, y < h) ∧
      (∀ x : ℝ, |x| ≤ 1 → ∃ j : Fin 401,
        rootProduct u h x ^ 2 ≤ Real.exp (n*(tilt D j x - J)))

end K3
end
