import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.ProfileBlock
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrGeoDefs

/- Adapted from Goldbach-Proofs, PortWangSieveSbbSameBandPairLowerPremise,
   ProfileBlockDefs.lean (Apache-2.0). -/
open Finset BB.Second BB.Profile
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped SchwartzMap
noncomputable section
namespace MR.Profile

def BlockAt (w g : 𝓢(ℝ,ℂ)) (H : ℕ) (δ C : ℝ) : Prop :=
  ∀ {r s L J Ymax : ℕ} [NeZero r] {ε τ d σ : ℤ}
    {M N U V p z Y T₀ Q Z : ℝ} {κ : ℕ → ℝ} {μ ν : ℕ × ℕ → ℝ}
    {S T : Finset ℕ} {I : ℕ → Finset (ℕ × ℕ)},
    Odd r → Odd s → r.Coprime s → 0 < L → L ≤ H →
    ((r*s : ℕ) : ℝ) ≤ (H:ℝ)^(1/2:ℝ) → L.Coprime (r*s) →
    |ε| = 1 → |τ| = 1 → r.Coprime d.natAbs → |σ| = 1 →
    (H:ℝ)^(-(9:ℝ)) ≤ scaleD r s L M N Y →
    scaleD r s L M N Y ≤ (H:ℝ)^(δ/80:ℝ) →
    M ≤ (H:ℝ)^10 → N ≤ (H:ℝ)^10 → freqBox S M → freqBox T N →
    0 < Y → 10^10*Y ≤ (Ymax:ℝ) → 0 ≤ T₀ → (J:ℝ)*T₀ ≤ 10^12 →
    |p| ≤ 2 → U*p = V → |z| ≤ Q → 0 ≤ Q → 0 ≤ Z →
    (∀ n ∈ T, ((I n).card:ℝ) ≤ Z) →
    (∀ k ∈ S, |κ k| ≤ Q) →
    (∀ n ∈ T, ∀ a ∈ I n, |μ a| ≤ Q ∧ |z*μ a| ≤ Q ∧ |ν a| ≤ 100) →
    ‖block w g r s L J Ymax ε τ d σ U V p z Y T₀ κ μ ν S T I‖ ≤
      C * (1 + Q + Q)^7 * Z * MR.Spectrum.gain H L (scaleD r s L M N Y) *
        (H:ℝ)^(1/4+δ:ℝ) * Real.sqrt (M*N/((r*s:ℕ):ℝ)) *
        ((2*J+1) + Real.sqrt (N/((r*s:ℕ):ℝ)) *
          Real.sqrt ((2*M+r)*(2*(J:ℝ)/r+1)*(2*J+1)))

end MR.Profile
end
