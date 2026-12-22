import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.IncompleteKloosterman

open Finset BigOperators

namespace FouvryRadziwill

noncomputable def primeSet (Q : ℝ) (a : ℤ) : Finset ℕ :=
  (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun p : ℕ => p.Prime ∧ Nat.Coprime p a.natAbs)

noncomputable def errUnres (α β : ℕ → ℂ) (M N : ℝ) (p : ℕ) (a : ℤ) : ℂ :=
  (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
    ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n : ℕ => (p : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)),
      α m * β n) -
  (((1 / (Nat.totient p : ℝ)) : ℝ) : ℂ) *
    (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
      ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n : ℕ => Nat.Coprime (m * n) p),
        α m * β n)

noncomputable def deltaPrime (α β : ℕ → ℂ) (M N Q : ℝ) (a : ℤ) : ℝ :=
  ∑ p ∈ primeSet Q a, ‖errUnres α β M N p a‖

noncomputable def errHyp (α β : ℕ → ℂ) (M N x : ℝ) (p : ℕ) (a : ℤ) : ℂ :=
  (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
    ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n : ℕ =>
      x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
      ((p : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))),
      α m * β n) -
  (((1 / (Nat.totient p : ℝ)) : ℝ) : ℂ) *
    (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
      ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n : ℕ =>
        x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
        Nat.Coprime (m * n) p),
        α m * β n)

noncomputable def deltaPrimeHyp (α β : ℕ → ℂ) (M N x Q : ℝ) (a : ℤ) : ℝ :=
  ∑ p ∈ primeSet Q a, ‖errHyp α β M N x p a‖

noncomputable def wErr1Phase (M : ℝ) (a h : ℤ) (t : ℝ) (q₁ q₂ n₁ n₂ : ℕ) : ℂ :=
  let d := Nat.gcd n₁ n₂
  let d₁ := BettinChandee.gcdInfty d (n₁ / d)
  let ν₁' := (n₁ / d) / d₁
  let ν₂ := n₂ / d
  BettinChandee.eC (((a * h : ℤ) : ℝ) / ((d * d₁ * ν₁' * q₁ * q₂ : ℕ) : ℝ)) *
  BettinChandee.eC (-(t * (h : ℝ) * M / ((q₁ * q₂ : ℕ) : ℝ))) *
  BettinChandee.eC (-(((a * h : ℤ) * (BettinChandee.invVal (ν₁' * q₁ * q₂) (d * d₁) : ℤ) : ℤ) : ℝ) /
      ((d * d₁ : ℕ) : ℝ)) *
  BettinChandee.eC ((((a * (((d₁ * ν₁' : ℕ) : ℤ) - (ν₂ : ℤ)) * h *
      (BettinChandee.invVal (d * d₁ * ν₂ * q₁) (ν₁' * q₂) : ℤ) : ℤ) : ℝ)) /
      ((ν₁' * q₂ : ℕ) : ℝ))

noncomputable def wErr1Core (M N Q D : ℝ) (H : ℕ) (a : ℤ) (t : ℝ)
    (c β : ℕ → ℂ) : ℂ :=
  ∑ q₁ ∈ primeSet Q a,
    ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
      (c q₁ * starRingEnd ℂ (c q₂)) / (((q₁ * q₂ : ℕ) : ℝ) : ℂ) *
      ∑ n₁ ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₁ q₂),
        ∑ n₂ ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n₂ : ℕ =>
            Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₂ q₂ ∧
            (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
            (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D),
          β n₁ * starRingEnd ℂ (β n₂) *
          ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
            wErr1Phase M a h t q₁ q₂ n₁ n₂

abbrev UnresRegime (M N x Q : ℝ) (ε : ℝ) : Prop :=
  2 ≤ N ∧ N ≤ M ∧ M * N / 2 ≤ x ∧ x ≤ 4 * M * N ∧ N ≤ Q ∧
  ((Real.exp ((Real.log x) ^ ε) ≤ N ∧
      N ≤ (Q ^ (-((11 : ℝ) / 12))) * (x ^ (((17 : ℝ) / 36) - ε))) ∨
   (Real.exp ((Real.log x) ^ ε) ≤ N ∧
      N ≤ (x ^ (((7 : ℝ) / 90) - ε)) ∧
      Q ≤ (x ^ (((53 : ℝ) / 105) - ε))))

abbrev UnresBoundProp : Prop :=
  ∀ (k : ℕ) (ε A : ℝ), 1 ≤ k → 0 < ε → ε < (1 : ℝ) / 10 → 0 < A →
    ∃ C : ℝ, 0 < C ∧
      ∀ (M N x Q : ℝ) (a : ℤ) (α β : ℕ → ℂ),
        UnresRegime M N x Q ε →
        1 ≤ a.natAbs → (a.natAbs : ℝ) ≤ x / 12 →
        (∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ≤ ((m.divisors.card : ℝ) ^ k)) →
        (∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖β n‖ ≤ ((n.divisors.card : ℝ) ^ k)) →
        deltaPrime α β M N Q a ≤ C * x / ((Real.log x) ^ A)

end FouvryRadziwill
