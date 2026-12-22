import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSpecDefs

open Goldbach.Dyadic2k.HighModulus Finset Filter
noncomputable section
namespace MR.Rates

def FullMomentAt (ε : ℝ) (m H : ℕ) : Prop :=
  ∀ {M N Q R A K L : ℕ}, Fit ε H M N Q R A K → 0 < L →
    (L:ℝ) ≤ (H:ℝ)^(1+0.30*ε:ℝ) →
    ∀ (t : ℤ), (t = 1 ∨ t = -1) → ∀ (T v v' : ℝ),
    ((L ≤ 16*H ∧ (H:ℝ)^(-(1/10^18:ℝ)) ≤ T ∧ T ≤ 16 ∧ v' = v) ∨
      (16*H < L ∧ T = (L:ℝ)/H ∧ v' = T*v)) →
    ∀ (S : Finset ℕ) (b : ℕ → ℂ),
    (∀ d ∈ S, K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d) →
    (∀ d ∈ S, ‖b d‖ ≤ 1) →
    T^2 * BB.Rates.moment L (N/Q) (N*A) (N*R) K t v' ((Q:ℝ)*R^2/M/T) S b ≤
      (1+|v|)^m * (H:ℝ)^(-(1/100000:ℝ)) * (N*A:ℕ) * (N*R:ℕ) * (K:ℝ)^2

def FullMoment (ε : ℝ) : Prop :=
  ∃ m : ℕ, ∀ᶠ H : ℕ in atTop, FullMomentAt ε m H

end MR.Rates
end
