import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSrcHBSpectral
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part054

/- Adapted from Goldbach-Proofs (Apache-2.0), HeathBrown1986ArtinThreePrimesPrimitiveRootV2.HBSpectralBox
by gfhdhytghd, ee556a1fb181d53f86fc05c7c9b04e07a79c3271. Local namespace for this proof. -/

/-! Two weighted inputs to the trace formula, using the conventions of
logtrusoul, Dyadic2kLitHighModulusGhClosure Part054. -/

noncomputable section
namespace MRArtin.Spectral
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.R15
open MeasureTheory

def BoxBudget {ρ σ z : ℕ} [NeZero (ρ*(z*σ))] {ε : ℤ} {A : ℝ}
    (P : R7Resolution ρ (z*σ) ε A 1)
    (n m e : ℕ) [NeZero e] (t : ℤ) (i : ℕ) (T : Finset ℕ) (b : ℕ → ℂ)
    (V M D : ℝ) : Prop :=
  let _ := P.mΩ
  let W := ((ρ*(z*σ):ℕ):ℝ)
  ∀ (ξ : ℂ) (h : ℕ),
    Paid (P.μd h + P.μc h) P.a W
      (packet P.B (leftBand (2^i)) (r16Left e σ t i (Real.pi*ξ.re)) 0)
      (R15Spec.bandCost h * (R15Spec.allowance n m h ξ * M)) ∧
    Paid (P.μd h + P.μc h) P.a (max 1 (W/V))
      (packet P.B' T (R15Spec.twist b V (-Real.pi*ξ.im)) 0)
      (R15Spec.bandCost h * (R15Spec.allowance n m h ξ * D))

end MRArtin.Spectral
