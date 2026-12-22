import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrGeoDefs
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.ProfileArrayDefs

/- Adapted from Goldbach-Proofs, Apache-2.0,
   PortWangSieveSbbSameBandPairLowerPremise.SelBound (SelDefs)
   and PortWangSieveSbbSameBandPairLowerPremise.ProfileArrayDefs. -/

open Finset Filter BB.Spectrum BB.Profile
open scoped ContDiff
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section
namespace MR.Spectrum

def DoubleAt (H : ℕ) (δ : ℝ) : Prop :=
  ∀ (r s L : ℕ), Odd r → Odd s → r.Coprime s →
    0 < L → L ≤ H → ((r*s : ℕ) : ℝ) ≤ (H:ℝ)^(1/2:ℝ) →
    L.Coprime (r*s) → ∀ ε : ℤ, |ε| = 1 → ∀ D M N : ℝ,
    (H:ℝ)^(-(10:ℝ)) ≤ D → D ≤ (H:ℝ)^(δ/20:ℝ) →
    M ≤ (H:ℝ)^10 → N ≤ (H:ℝ)^10 →
    ∀ S T : Finset ℕ, freqBox S M → freqBox T N →
    ∀ (φ : ℝ → ℂ) (R : ℝ), ContDiff ℝ ∞ φ →
    Function.support φ ⊆ Set.Icc (-8:ℝ) 8 → 0 ≤ R →
    (∀ u ∈ Set.Icc (-8:ℝ) 8, ∀ n : ℕ, n ≤ 4 → ‖iteratedDeriv n φ u‖ ≤ R) →
    ∀ (a : ℕ → ℕ → ℂ) (b : ℕ → ℂ) (B : ℝ), 0 ≤ B →
      (∀ m ∈ S, ∀ n ∈ T, ‖a m n‖ ≤ ‖b m‖) → (∀ m ∈ S, ‖b m‖ ≤ B) →
      ‖∑ m ∈ S, ∑ n ∈ T, a m n * geom r s ε (logTest D φ) m (L*n)‖ ≤
        R * gain H L D * (H:ℝ)^(1/4+δ:ℝ) * Real.sqrt (M*N/((r*s:ℕ):ℝ)) *
          (B + Real.sqrt (N/((r*s:ℕ):ℝ)) * Real.sqrt (coeffSq S b))

end MR.Spectrum

namespace MR.Profile

def ArrayAt (H : ℕ) (δ : ℝ) : Prop :=
  ∀ (r s L : ℕ), Odd r → Odd s → r.Coprime s →
    0 < L → L ≤ H → ((r*s : ℕ) : ℝ) ≤ (H:ℝ)^(1/2:ℝ) →
    L.Coprime (r*s) → ∀ ε : ℤ, |ε| = 1 → ∀ D M N : ℝ,
    (H:ℝ)^(-(9:ℝ)) ≤ D → D ≤ (H:ℝ)^(δ/80:ℝ) →
    M ≤ (H:ℝ)^10 → N ≤ (H:ℝ)^10 →
    ∀ S T : Finset ℕ, freqBox S M → freqBox T N →
    ∀ (F : ℕ → ℕ → ℝ → ℂ) (R : ℝ), 0 ≤ R →
    (∀ m ∈ S, ∀ n ∈ T, Regular (F m n) R) →
    ∀ (b : ℕ → ℂ) (B : ℝ), 0 ≤ B → (∀ m ∈ S, ‖b m‖ ≤ B) →
      ‖∑ m ∈ S, ∑ n ∈ T, b m * geom r s ε (logTest D (F m n)) m (L*n)‖ ≤
        R * MR.Spectrum.gain H L D * (H:ℝ)^(1/4+δ:ℝ) * Real.sqrt (M*N/((r*s:ℕ):ℝ)) *
          (B + Real.sqrt (N/((r*s:ℕ):ℝ)) * Real.sqrt (coeffSq S b))

end MR.Profile
end
