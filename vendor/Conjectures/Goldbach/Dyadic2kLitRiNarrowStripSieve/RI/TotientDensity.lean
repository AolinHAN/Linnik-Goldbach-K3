import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.VectorSieve

open Finset

namespace Dyadic2k.RI
noncomputable section

private def totientTwist (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => f n / n.totient, by simp⟩

private theorem totientTwist_apply (f : ArithmeticFunction ℝ) (n : ℕ) :
    totientTwist f n = f n / n.totient := rfl

private theorem totientTwist_mul {f g : ArithmeticFunction ℝ}
    (hcop : ∀ a b : ℕ, f a ≠ 0 → g b ≠ 0 → a.Coprime b) :
    totientTwist (f * g) = totientTwist f * totientTwist g := by
  ext n
  rw [totientTwist_apply, convolution_apply, convolution_apply, sum_div]
  apply sum_congr rfl
  intro d hd
  simp only [totientTwist_apply]
  by_cases hf : f d = 0
  · simp [hf]
  by_cases hg : g (n / d) = 0
  · simp [hg]
  have hfac : d * (n / d) = n := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
  have he : n.totient = d.totient * (n / d).totient := by
    rw [← Nat.totient_mul (hcop _ _ hf hg), hfac]
  rw [he, Nat.cast_mul, div_mul_div_comm]

/-- The density main term for a finite odd-supported function. -/
def oddTotientMass (D : ℕ) (f : ArithmeticFunction ℝ) : ℝ :=
  ∑ d ∈ oddModuli D, f d / d.totient

private theorem divisorSum_totientTwist_eq {B D : ℕ} (hBD : B ≤ D)
    (f : ArithmeticFunction ℝ) (hf : ∀ d, ¬ (Odd d ∧ d ≤ B) → f d = 0) :
    divisorSum (totientTwist f) D.factorial = oddTotientMass B f := by
  unfold divisorSum oddTotientMass
  change (∑ d ∈ D.factorial.divisors, totientTwist f d) =
    ∑ d ∈ oddModuli B, totientTwist f d
  symm
  apply sum_subset
  · intro d hd
    obtain ⟨hd, _⟩ := mem_filter.mp hd
    obtain ⟨hd1, hdB⟩ := mem_Icc.mp hd
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial (by omega) (hdB.trans hBD), Nat.factorial_ne_zero _⟩
  · intro d hd hnot
    have hd0 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.factorial_pos _)
    have hbad : ¬ (Odd d ∧ d ≤ B) := fun h =>
      hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨hd0, h.2⟩, h.1⟩)
    simp [totientTwist_apply, hf d hbad]

theorem oddSupport_convolution {A B D : ℕ} (hD : A * B ≤ D)
    {f g : ArithmeticFunction ℝ}
    (hf : ∀ d, ¬ (Odd d ∧ d ≤ A) → f d = 0)
    (hg : ∀ d, ¬ (Odd d ∧ d ≤ B) → g d = 0) :
    ∀ d, ¬ (Odd d ∧ d ≤ D) → (f * g) d = 0 := by
  intro d hD'
  rw [convolution_apply]
  apply sum_eq_zero
  intro a ha
  by_contra! hne
  have hf' : Odd a ∧ a ≤ A := not_not.mp (fun h => hne (by rw [hf a h, zero_mul]))
  have hg' : Odd (d / a) ∧ d / a ≤ B :=
    not_not.mp (fun h => hne (by rw [hg _ h, mul_zero]))
  have he : a * (d / a) = d := Nat.mul_div_cancel' (Nat.mem_divisors.mp ha).1
  exact hD' ⟨he ▸ hf'.1.mul hg'.1, he ▸ (Nat.mul_le_mul hf'.2 hg'.2).trans hD⟩

/-- The product of the small-prime and large-prime sieve masses is exact
    because every nonzero pair has coprime indices. -/
theorem oddTotientMass_convolution {A B D : ℕ} (hD : A * B ≤ D)
    {f g : ArithmeticFunction ℝ}
    (hf : ∀ d, ¬ (Odd d ∧ d ≤ A) → f d = 0)
    (hg : ∀ d, ¬ (Odd d ∧ d ≤ B) → g d = 0)
    (hcop : ∀ a b : ℕ, f a ≠ 0 → g b ≠ 0 → a.Coprime b) :
    oddTotientMass D (f * g) = oddTotientMass A f * oddTotientMass B g := by
  have hs := oddSupport_convolution hD hf hg
  let M := max D (max A B)
  have hcop' (a b : ℕ) (ha : totientTwist f a ≠ 0) (hb : totientTwist g b ≠ 0) :
       a.Coprime b := by
    apply hcop
    · intro h; exact ha (by simp [totientTwist_apply, h])
    · intro h; exact hb (by simp [totientTwist_apply, h])
  rw [← divisorSum_totientTwist_eq (D := M) (le_max_left _ _) _ hs,
    ← divisorSum_totientTwist_eq (D := M) ((le_max_left A B).trans (le_max_right _ _)) _ hf,
    ← divisorSum_totientTwist_eq (D := M) ((le_max_right A B).trans (le_max_right _ _)) _ hg,
    totientTwist_mul hcop, divisorSum_convolution_of_coprime hcop' (Nat.factorial_ne_zero _)]

end
end Dyadic2k.RI
