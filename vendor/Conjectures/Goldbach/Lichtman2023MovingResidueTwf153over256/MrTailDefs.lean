import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrDefs

/-! The logarithmic loss for a short divisor moment with integer translation. -/
noncomputable section
open Finset Filter
namespace MR

def ShiftBound (r D : ℕ) : Prop :=
  ∀ᶠ H : ℕ in atTop, ∀ a : ℤ, a.natAbs ≤ H^2 →
    (∑ n ∈ Icc 1 (6*H), (((n:ℤ)-a).natAbs.divisors.card:ℝ)^r) ≤
      (H:ℝ) * Real.log H ^ D

def shiftLoss (r : ℕ) := sInf {D : ℕ | ShiftBound r D}

end MR
end
