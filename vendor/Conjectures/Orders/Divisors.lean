/- Adapted from Andrew D. Droll's goldbach-frontier, revision b9a1090c996159da138958e0939535a836e49d63.
Apache License 2.0. See vendor/README.md and vendor/Orders-LICENSE.
Changes in this supplement: extracted order lemmas, changed imports and namespace,
generalized the product bound, and stopped before the numerical order sample. -/
import Conjectures.Orders.Definitions

/-! Squarefree divisor expansions and the multiplicative-order indexing. -/

namespace K3.Orders

open Finset
open scoped Classical
noncomputable section

lemma odd_of_dvd_odd {a b : ℕ} (hab : a ∣ b) (hb : Odd b) : Odd a :=
  Nat.not_even_iff_odd.mp fun ha =>
    (Nat.not_even_iff_odd.mpr hb) (even_iff_two_dvd.mpr (ha.two_dvd.trans hab))

lemma prime_gt_two_of_odd {d p : ℕ} (hd : Odd d) (hp : p ∈ d.primeFactors) : 2 < p :=
  (Nat.prime_of_mem_primeFactors hp).odd_iff.mp
    (odd_of_dvd_odd (Nat.dvd_of_mem_primeFactors hp) hd)

lemma hWeight_nonneg (d : ℕ) : 0 ≤ hWeight d := by
  unfold hWeight
  split_ifs with hd
  · apply prod_nonneg
    intro p hp
    have hp' : (2 : ℝ) < p := by exact_mod_cast prime_gt_two_of_odd hd.1 hp
    positivity
  · exact le_rfl

@[simp] lemma hWeight_one : hWeight 1 = 1 := by
  simp [hWeight, eligible]

@[simp] lemma hWeight_zero : hWeight 0 = 0 := by
  simp [hWeight, eligible]

lemma squarefree_prime_prod {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq)
  · intro p hp
    exact (hs p hp).squarefree

lemma sum_squarefree_divisors (n : ℕ) (hn : n ≠ 0) (f : ℕ → ℝ) :
    (∑ d ∈ n.divisors.filter eligible, ∏ p ∈ d.primeFactors, f p) =
      ∏ p ∈ n.primeFactors.filter (2 < ·), (1 + f p) := by
  rw [prod_one_add]
  refine sum_bij (fun d _ => d.primeFactors) ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hd, hed⟩ := mem_filter.mp hd
    apply mem_powerset.mpr
    intro p hp
    exact mem_filter.mpr
      ⟨Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hn hp, prime_gt_two_of_odd hed.1 hp⟩
  · intro a ha b hb hab
    rw [← Nat.prod_primeFactors_of_squarefree (mem_filter.mp ha).2.2,
      ← Nat.prod_primeFactors_of_squarefree (mem_filter.mp hb).2.2, hab]
  · intro s hs
    have hsub := mem_powerset.mp hs
    have hprime : ∀ p ∈ s, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (mem_filter.mp (hsub hp)).1
    have hs' : s ⊆ n.primeFactors := fun p hp => (mem_filter.mp (hsub hp)).1
    have hdvd : (∏ p ∈ s, p) ∣ n :=
      (Finset.prod_dvd_prod_of_subset _ _ _ hs').trans n.prod_primeFactors_dvd
    have hodd : Odd (∏ p ∈ s, p) := by
      apply Nat.coprime_two_left.mp
      rw [Nat.prime_two.coprime_iff_not_dvd]
      intro hv
      obtain ⟨p, hp, hpv⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp hv
      have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hprime p hp)).mp hpv
      exact (Nat.ne_of_lt (mem_filter.mp (hsub hp)).2) he
    exact ⟨∏ p ∈ s, p, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hn⟩,
      hodd, squarefree_prime_prod hprime⟩, Nat.primeFactors_prod hprime⟩
  · intro d _
    rfl

lemma localMass_eq_shiftFactor {n : ℕ} (hn : n ≠ 0) : localMass n = shiftFactor n := by
  unfold localMass hWeight shiftFactor
  rw [← sum_filter, sum_squarefree_divisors n hn]
  apply prod_congr rfl
  intro p hp
  have hp' : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
  field_simp [show (p : ℝ) - 2 ≠ 0 by linarith]
  ring

lemma ord_dvd_iff {d k : ℕ} : ord d ∣ k ↔ d ∣ 2 ^ k - 1 := by
  by_cases hd : d = 1
  · subst d
    simp [ord]
  rw [ord, if_neg hd, orderOf_dvd_iff_pow_eq_one]
  have hpow : (1 : ℕ) ≤ 2 ^ k := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
  rw [← Nat.modEq_iff_dvd' hpow, Nat.ModEq.comm, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  rfl

lemma ord_pos {d : ℕ} (hd : Odd d) : 0 < ord d := by
  by_cases h : d = 1
  · simp [h, ord]
  have hd0 : NeZero d := ⟨by rintro rfl; simp at hd⟩
  let u := ZMod.unitOfCoprime 2 hd.coprime_two_left
  have hu : (u : ZMod d) = 2 := by simp [u]
  rw [ord, if_neg h, ← hu, orderOf_units]
  exact orderOf_pos u

lemma ord_le_index {d t : ℕ} (hd : eligible d) (ht : ord d ≤ t) :
    1 ≤ d ∧ d ≤ 2 ^ t := by
  have ho := ord_pos hd.1
  have hpow : 1 < (2 : ℕ) ^ ord d := one_lt_pow₀ (by decide) ho.ne'
  have hv : d ∣ 2 ^ ord d - 1 := ord_dvd_iff.mp dvd_rfl
  exact ⟨Nat.one_le_iff_ne_zero.mpr hd.2.ne_zero,
    (Nat.le_of_dvd (by omega) hv).trans
      ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) ht))⟩

lemma eligible_prime {p : ℕ} (hp : p.Prime) (h : 2 < p) : eligible p :=
  ⟨hp.odd_iff.mpr h, hp.squarefree⟩

lemma orderTerm_nonneg (d : ℕ) : 0 ≤ orderTerm d :=
  div_nonneg (hWeight_nonneg d) (Nat.cast_nonneg _)

lemma prod_one_add_le_exp (s : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ p ∈ s, 0 ≤ f p) :
    (∏ p ∈ s, (1 + f p)) ≤ Real.exp (∑ p ∈ s, f p) := by
  rw [Real.exp_sum]
  exact prod_le_prod₀ (fun p hp => by linarith [hf p hp])
    (fun p _ => by linarith [Real.add_one_le_exp (f p)])

end
end K3.Orders
