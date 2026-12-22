import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrGeoRating

/-!
The two bounds below refer to the same resolution. This follows the
single-frequency interface in WeakChenLi2026S1SieveLower.Spectrum.Bands
and the weighted one in HeathBrown1986ArtinThreePrimesPrimitiveRootV2.ArtinSpectrum
(Goldbach-Proofs, Apache-2.0).
-/

noncomputable section
open Finset MeasureTheory
open Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window R15Spec
namespace MR.Spectrum

def SinglePaid {Ω : Type} [MeasurableSpace Ω] (N : ℕ) [NeZero N] (a : Ω → ℝ)
    (μ : ℕ → Measure Ω) (B : Ω → ℕ → ℂ) : Prop :=
  ∀ j n : ℕ, 0 < n → ∀ W Q : ℝ, Rating N n W Q →
    MRArtin.Spectral.Paid (μ j) a W (packet B {n} (fun _ => 1) 0)
      ((priceConstant + 1) * ((2:ℝ)^(2*j))^3 * Q)

structure WeightedResolved {r s : ℕ} [NeZero (r*s)] {ε : ℤ} {A : ℝ}
    (P : R7Resolution r s ε A 1) : Prop where
  solo : SoloResolved P
  paid : let _ := P.mΩ
         SinglePaid (r*s) P.a (fun j => P.μd j + P.μc j) P.B

end MR.Spectrum
end
