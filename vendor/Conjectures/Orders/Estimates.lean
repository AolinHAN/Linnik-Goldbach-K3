/- Adapted from Andrew D. Droll's goldbach-frontier, revision b9a1090c996159da138958e0939535a836e49d63.
Apache License 2.0. See vendor/README.md and vendor/Orders-LICENSE.
Changes in this supplement: extracted order lemmas, changed imports and namespace,
generalized the product bound, and stopped before the numerical order sample. -/
import Conjectures.Orders.Divisors
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Elementary estimates shared by the two Euler products. -/

namespace K3.Orders

open Finset
open scoped Classical
noncomputable section

lemma sum_telescope_le {s : Finset ℕ} {a : ℕ} {f g : ℕ → ℝ}
    (hs : ∀ j ∈ s, a ≤ j)
    (hf : ∀ j ∈ s, f j ≤ g j - g (j + 1))
    (hg : ∀ j ≥ a, 0 ≤ g j)
    (hg' : ∀ j ≥ a, g (j + 1) ≤ g j) :
    (∑ j ∈ s, f j) ≤ g a := by
  let b := max a (s.sup id + 1)
  have hab : a ≤ b := le_max_left _ _
  have hs' : s ⊆ Ico a b := by
    intro j hj
    have hle : j ≤ s.sup id := le_sup (f := id) hj
    exact mem_Ico.mpr ⟨hs j hj, (Nat.lt_succ_of_le hle).trans_le (le_max_right _ _)⟩
  calc
    (∑ j ∈ s, f j) ≤ ∑ j ∈ s, (g j - g (j + 1)) := sum_le_sum hf
    _ ≤ ∑ j ∈ Ico a b, (g j - g (j + 1)) :=
      sum_le_sum_of_subset_of_nonneg hs' fun j hj _ => sub_nonneg.mpr (hg' j (mem_Ico.mp hj).1)
    _ = g a - g b := by
      rw [sum_Ico_eq_sum_range]
      have h := Finset.sum_range_sub (fun i => g (a + i)) (b - a)
      have h' : a + (b - a) = b := by omega
      simpa [Nat.add_assoc, h', neg_sub] using congrArg Neg.neg h
    _ ≤ g a := sub_le_self _ (hg b hab)

lemma sum_over_odd_le {s : Finset ℕ} {a : ℕ} {f g : ℕ → ℝ}
    (hs : ∀ p ∈ s, Odd p ∧ 2 * a + 1 ≤ p)
    (hf : ∀ j ≥ a, f (2 * j + 1) ≤ g j - g (j + 1))
    (hg : ∀ j ≥ a, 0 ≤ g j)
    (hg' : ∀ j ≥ a, g (j + 1) ≤ g j) :
    (∑ p ∈ s, f p) ≤ g a := by
  have hodd (p : ℕ) (hp : p ∈ s) : 2 * (p / 2) + 1 = p := by
    have := Nat.odd_iff.mp (hs p hp).1
    omega
  calc
    (∑ p ∈ s, f p) = ∑ j ∈ s.image (· / 2), f (2 * j + 1) := by
      rw [sum_image]
      · exact sum_congr rfl fun p hp => by rw [hodd p hp]
      · intro p hp q hq h
        change p / 2 = q / 2 at h
        have := hodd p hp
        have := hodd q hq
        omega
    _ ≤ g a := by
      have ha : ∀ j ∈ s.image (· / 2), a ≤ j := by
        intro j hj
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
        have := (hs p hp).2
        omega
      exact sum_telescope_le ha (fun j hj => hf j (ha j hj)) hg hg'

lemma sum_odd_reciprocal_gap {s : Finset ℕ} (hs : ∀ p ∈ s, Odd p ∧ 2 < p) :
    (∑ p ∈ s, 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ 1 / 2 := by
  let g : ℕ → ℝ := fun j => 1 / (2 * (2 * (j : ℝ) - 1))
  have h := sum_over_odd_le (a := 1) (f := fun p => 1 / ((p : ℝ) * ((p : ℝ) - 2)))
    (g := g) (fun p hp => ⟨(hs p hp).1, by have := (hs p hp).2; omega⟩) ?_ ?_ ?_
  · convert h using 1 <;> norm_num [g]
  · intro j hj
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    dsimp [g]
    push_cast
    have hne' : 2 * ((j : ℝ) + 1) - 1 = 2 * (j : ℝ) + 1 := by ring
    rw [hne', show 2 * (j : ℝ) + 1 - 2 = 2 * (j : ℝ) - 1 by ring]
    have hpos : 0 < 2 * (j : ℝ) - 1 := by linarith
    have hne : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
    apply le_of_eq
    field_simp [hpos.ne', hne] <;> ring
  · intro j hj
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    dsimp [g]
    exact div_nonneg zero_le_one (by linarith)
  · intro j hj
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    dsimp [g]
    push_cast
    exact one_div_le_one_div_of_le (by linarith) (by linarith)

lemma log_two_upper : Real.log 2 < 694 / 1000 :=
  Real.log_two_lt_d9.trans (by norm_num)

lemma log_two_lower : (69 : ℝ) / 100 < Real.log 2 :=
  (by norm_num : (69 : ℝ) / 100 < 0.6931471803).trans Real.log_two_gt_d9

lemma log_prime_product_le {s : Finset ℕ} {n : ℕ} (hn : n ≠ 0)
    (hs : s ⊆ n.primeFactors) :
    (∑ p ∈ s, Real.log p) ≤ Real.log n := by
  have hp (p : ℕ) (hp : p ∈ s) : 0 < p := (Nat.prime_of_mem_primeFactors (hs hp)).pos
  have h : (∏ p ∈ s, p) ≤ n :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
      ((Finset.prod_dvd_prod_of_subset _ _ _ hs).trans n.prod_primeFactors_dvd)
  rw [← Real.log_prod (fun p hp' => Nat.cast_ne_zero.mpr (hp p hp').ne'), ← Nat.cast_prod]
  exact Real.log_le_log (by exact_mod_cast Finset.prod_pos hp) (by exact_mod_cast h)

lemma prime_count_log_le {s : Finset ℕ} {n : ℕ} {w : ℝ} (hn : n ≠ 0)
    (hs : s ⊆ n.primeFactors) (hw : 0 < w) (hsw : ∀ p ∈ s, w ≤ (p : ℝ)) :
    (s.card : ℝ) * Real.log w ≤ Real.log n := by
  calc
    _ = ∑ _p ∈ s, Real.log w := by simp
    _ ≤ ∑ p ∈ s, Real.log p :=
      sum_le_sum fun p hp => Real.log_le_log hw (hsw p hp)
    _ ≤ _ := log_prime_product_le hn hs

end
end K3.Orders
