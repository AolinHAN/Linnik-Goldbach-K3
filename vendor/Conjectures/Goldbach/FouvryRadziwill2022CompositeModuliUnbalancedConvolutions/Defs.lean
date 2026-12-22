import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.Defs

open Finset BigOperators

namespace FouvryRadziwillComp

noncomputable def compSet (Q : ℝ) (a : ℤ) : Finset ℕ :=
  (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q : ℕ => 1 ≤ q ∧ Nat.Coprime q a.natAbs)

noncomputable def errCompUnres (α β : ℕ → ℂ) (M N : ℝ) (q : ℕ) (a : ℤ) : ℂ :=
  (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
    ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n : ℕ => (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)),
      α m * β n) -
  (((1 / (Nat.totient q : ℝ)) : ℝ) : ℂ) *
    (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
      ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n : ℕ => Nat.Coprime (m * n) q),
        α m * β n)

noncomputable def deltaComp (α β : ℕ → ℂ) (M N Q : ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ compSet Q a, ‖errCompUnres α β M N q a‖

noncomputable def errCompHyp (α β : ℕ → ℂ) (M N x : ℝ) (q : ℕ) (a : ℤ) : ℂ :=
  (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
    ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n : ℕ =>
      x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
      ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))),
      α m * β n) -
  (((1 / (Nat.totient q : ℝ)) : ℝ) : ℂ) *
    (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
      ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n : ℕ =>
        x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
        Nat.Coprime (m * n) q),
        α m * β n)

noncomputable def deltaCompHyp (α β : ℕ → ℂ) (M N x Q : ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ compSet Q a, ‖errCompHyp α β M N x q a‖

noncomputable def eStar (β : ℕ → ℂ) (N : ℝ) (δ δ' v : ℕ) : ℂ :=
  (∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n : ℕ => n % δ = δ' % δ ∧ Nat.Coprime n v),
    β n) -
  (((1 / (Nat.totient δ : ℝ)) : ℝ) : ℂ) *
    (∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n : ℕ => Nat.Coprime n (δ * v)),
      β n)

noncomputable def calEStar (β : ℕ → ℂ) (N Q : ℝ) : ℝ :=
  ∑ δ ∈ Finset.Icc 1 ⌊2 * Q⌋₊,
    ∑ v ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊),
      ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
        ‖eStar β N δ δ' v‖ ^ 2

def IsIntervalVonMangoldt (N : ℝ) (β : ℕ → ℂ) : Prop :=
  ∃ N₁ N₂ : ℕ, ⌊N⌋₊ ≤ N₁ ∧ N₁ ≤ N₂ ∧ N₂ ≤ ⌊2 * N⌋₊ ∧
    ∀ n, β n = if n ∈ Finset.Ioc N₁ N₂ then ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) else 0

def IsIntervalOne (N : ℝ) (β : ℕ → ℂ) : Prop :=
  ∃ N₁ N₂ : ℕ, ⌊N⌋₊ ≤ N₁ ∧ N₁ ≤ N₂ ∧ N₂ ≤ ⌊2 * N⌋₊ ∧
    ∀ n, β n = if n ∈ Finset.Ioc N₁ N₂ then (1 : ℂ) else 0

def IsAdmissibleBeta (N : ℝ) (β : ℕ → ℂ) : Prop :=
  IsIntervalVonMangoldt N β ∨ IsIntervalOne N β

def qGcd (q₁ q₂ : ℕ) : ℕ := Nat.gcd q₁ q₂

noncomputable def qSmooth1 (q₁ q₂ : ℕ) : ℕ :=
  BettinChandee.gcdInfty (qGcd q₁ q₂) (q₁ / qGcd q₁ q₂)

noncomputable def qSmooth2 (q₁ q₂ : ℕ) : ℕ :=
  BettinChandee.gcdInfty (qGcd q₁ q₂) (q₂ / qGcd q₁ q₂)

noncomputable def qPrime1 (q₁ q₂ : ℕ) : ℕ :=
  (q₁ / qGcd q₁ q₂) / qSmooth1 q₁ q₂

noncomputable def qPrime2 (q₁ q₂ : ℕ) : ℕ :=
  (q₂ / qGcd q₁ q₂) / qSmooth2 q₁ q₂

noncomputable def qGamma (q₁ q₂ : ℕ) : ℕ :=
  qGcd q₁ q₂ * qSmooth1 q₁ q₂ * qSmooth2 q₁ q₂

noncomputable def crtGammaSol (δ δ₁ δ₂ n₁ n₂ : ℕ) : ℤ :=
  let u₁ : ℤ := (BettinChandee.invVal (n₁ % (δ * δ₁)) (δ * δ₁) : ℤ)
  let u₂ : ℤ := (BettinChandee.invVal (n₂ % (δ * δ₂)) (δ * δ₂) : ℤ)
  let w : ℤ := (BettinChandee.invVal δ₁ δ₂ : ℤ)
  (u₁ + ((δ * δ₁ : ℕ) : ℤ) * w * ((u₂ - u₁) / (δ : ℤ))) % ((δ * δ₁ * δ₂ : ℕ) : ℤ)

noncomputable def compWErr1Phase (M : ℝ) (a h : ℤ) (t : ℝ) (q₁ q₂ n₁ n₂ : ℕ) : ℂ :=
  let δ := qGcd q₁ q₂
  let δ₁ := qSmooth1 q₁ q₂
  let δ₂ := qSmooth2 q₁ q₂
  let k'₁ := qPrime1 q₁ q₂
  let k'₂ := qPrime2 q₁ q₂
  let γ := qGamma q₁ q₂
  let d := Nat.gcd n₁ n₂
  let d₁ := BettinChandee.gcdInfty d (n₁ / d)
  let ν'₁ := (n₁ / d) / d₁
  let ν₂ := n₂ / d
  let lam := crtGammaSol δ δ₁ δ₂ n₁ n₂
  BettinChandee.eC (((a * h : ℤ) : ℝ) / ((γ * d * d₁ * ν'₁ * k'₁ * k'₂ : ℕ) : ℝ)) *
  BettinChandee.eC (-(t * (h : ℝ) * M / ((γ * k'₁ * k'₂ : ℕ) : ℝ))) *
  BettinChandee.eC ((((a * lam * h *
      (BettinChandee.invVal (k'₁ * k'₂) γ : ℤ) : ℤ) : ℝ)) / ((γ : ℕ) : ℝ)) *
  BettinChandee.eC (-(((a * h : ℤ) *
      (BettinChandee.invVal (ν'₁ * k'₁ * k'₂) (γ * d * d₁) : ℤ) : ℤ) : ℝ) /
      ((γ * d * d₁ : ℕ) : ℝ)) *
  BettinChandee.eC ((((a * (((d₁ * ν'₁ : ℕ) : ℤ) - (ν₂ : ℤ)) * h *
      (BettinChandee.invVal (γ * d * d₁ * ν₂ * k'₁) (ν'₁ * k'₂) : ℤ) : ℤ) : ℝ)) /
      ((ν'₁ * k'₂ : ℕ) : ℝ))

noncomputable def compWErr1Core (M N Q D : ℝ) (H : ℕ) (a : ℤ) (t : ℝ)
    (c β : ℕ → ℂ) : ℂ :=
  ∑ q₁ ∈ compSet Q a,
    ∑ q₂ ∈ (compSet Q a).filter (fun q₂ : ℕ =>
        (qGcd q₁ q₂ : ℝ) ≤ D ∧
        (qSmooth1 q₁ q₂ : ℝ) ≤ D ∧
        (qSmooth2 q₁ q₂ : ℝ) ≤ D),
      (c q₁ * starRingEnd ℂ (c q₂)) / (((qGamma q₁ q₂ * qPrime1 q₁ q₂ * qPrime2 q₁ q₂ : ℕ) : ℝ) : ℂ) *
      ∑ n₁ ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
        ∑ n₂ ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n₂ : ℕ =>
            Nat.Coprime n₂ q₂ ∧
            n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂ ∧
            (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
            (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D),
          β n₁ * starRingEnd ℂ (β n₂) *
          ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
            compWErr1Phase M a h t q₁ q₂ n₁ n₂

abbrev CompRegime (M N x Q : ℝ) (ε : ℝ) : Prop :=
  2 ≤ N ∧ N ≤ M ∧ M * N / 2 ≤ x ∧ x ≤ 4 * M * N ∧ 1 ≤ Q ∧
  ((Real.exp ((Real.log x) ^ ε) ≤ N ∧
      N ≤ (Q ^ (-((11 : ℝ) / 12))) * (x ^ (((17 : ℝ) / 36) - ε))) ∨
   (Real.exp ((Real.log x) ^ ε) ≤ N ∧
      N ≤ (x ^ (((7 : ℝ) / 90) - ε)) ∧
      Q ≤ (x ^ (((53 : ℝ) / 105) - ε))))

abbrev CompUnresBoundProp : Prop :=
  ∀ (k : ℕ) (ε A : ℝ), 1 ≤ k → 0 < ε → ε < (1 : ℝ) / 10 → 0 < A →
    ∃ C : ℝ, 0 < C ∧
      ∀ (M N x Q : ℝ) (a : ℤ) (α β : ℕ → ℂ),
        CompRegime M N x Q ε →
        1 ≤ a.natAbs → (a.natAbs : ℝ) ≤ x / 12 →
        (∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ≤ ((m.divisors.card : ℝ) ^ k)) →
        IsAdmissibleBeta N β →
        deltaComp α β M N Q a ≤ C * x / ((Real.log x) ^ A)

end FouvryRadziwillComp
