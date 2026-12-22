import Mathlib

/- Adapted from Goldbach-Proofs (Apache-2.0), HeathBrown1986ArtinThreePrimesPrimitiveRootV2.HBSpectral
by gfhdhytghd, ee556a1fb181d53f86fc05c7c9b04e07a79c3271. Local namespace for this proof. -/

/-!
# Weighted quadratic estimates for the two sides of the trace formula

Each spectral parameter carries its own archimedean exponent. Keeping
the two weights inside the integral is useful at exceptional eigenvalues.
-/

noncomputable section
open MeasureTheory
namespace MRArtin.Spectral

variable {Ω : Type*}

def weighted (a : Ω → ℝ) (W : ℝ) (f : Ω → ℂ) (i : Ω) : ℝ :=
  (W ^ a i * ‖f i‖)^2

theorem weighted_nonneg (a : Ω → ℝ) (W : ℝ) (f : Ω → ℂ) (i : Ω) :
    0 ≤ weighted a W f i := sq_nonneg _

variable [MeasurableSpace Ω]

def Paid (μ : Measure Ω) (a : Ω → ℝ) (W : ℝ) (f : Ω → ℂ) (M : ℝ) : Prop :=
  Integrable (weighted a W f) μ ∧ (∫ i, weighted a W f i ∂μ) ≤ M

variable {μ ν : Measure Ω} {a : Ω → ℝ} {W : ℝ} {f : Ω → ℂ} {M D : ℝ}

theorem Paid.mono (q : Paid μ a W f M) (h : M ≤ D) : Paid μ a W f D :=
  ⟨q.1, q.2.trans h⟩

theorem Paid.add (p : Paid μ a W f M) (q : Paid ν a W f D) : Paid (μ + ν) a W f (M + D) :=
  ⟨p.1.add_measure q.1, by rw [integral_add_measure p.1 q.1]; exact add_le_add p.2 q.2⟩

theorem Paid.nn (p : Paid μ a W f M) : 0 ≤ M :=
  (integral_nonneg (weighted_nonneg a W f)).trans p.2

end MRArtin.Spectral
