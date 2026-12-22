import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-! # Two primes and three powers of two

Theorem 1 and its hypothesis (1.5), using Mathlib alone. -/

noncomputable section
namespace Paper

/-- Equation (1.5), including imprimitive characters and modulus one. -/
def GRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

def L (N : ℕ) : ℕ :=
  ⌊Real.log ((N : ℝ) / (Real.log N)^20) / Real.log 2⌋₊

def Allowed (N i : ℕ) : Prop :=
  1 ≤ i ∧ i ≤ L N

def Represents (N : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ → Prop
  | (p, q, i, j, k) =>
    p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧
    ((N : ℝ) / (Real.log N)^10 < p ∧ p ≤ N) ∧
    ((N : ℝ) / (Real.log N)^10 < q ∧ q ≤ N) ∧
    Allowed N i ∧ Allowed N j ∧ Allowed N k ∧
    i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ N = p + q + 2^i + 2^j + 2^k

/-- Each ordering of the primes and of the three exponents is counted. -/
def Count (N : ℕ) : ℕ := Nat.card {x // Represents N x}

/-- The two bounds for the same N, with one threshold as in Theorem 1. -/
def Bounds : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, Even N →
    (1 / 10^6 : ℝ) * N * (L N : ℝ)^3 / (Real.log N)^2 < (Count N : ℝ) ∧
    (1 / 10^6 : ℝ) * N * Real.log N < (Count N : ℝ) ∧
    (Count N : ℝ) ≤ C * N * Real.log N

/-- Theorem 1, conditional on GRH exactly as in the article. -/
def TheoremOne : Prop := GRH → Bounds

end Paper
end
