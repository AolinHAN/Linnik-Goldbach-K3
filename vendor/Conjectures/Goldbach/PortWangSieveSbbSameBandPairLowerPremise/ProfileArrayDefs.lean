import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SelBound
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SecondCore

/- ProfileDefs -/
section

/-! Profiles in the log-frequency variable and the progression variable
in the second completion. -/

open Finset Filter MeasureTheory
open scoped ContDiff FourierTransform
open Goldbach.Dyadic2k.HighModulus
noncomputable section
namespace BB.Profile

def profile (w g G₁ G₂ : ℝ → ℂ) (p z η ξ κ μ ν : ℝ) : ℂ :=
  ∫ ζ : ℝ, w ζ * g (μ/ζ) * G₁ (p*η/ζ-ξ) * star (G₂ (η/ζ)) *
    crossCuspExp (z*μ*ν/(ζ*η)-κ*ζ/|η|) / (ζ:ℂ)

structure Regular (f : ℝ → ℂ) (R : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  supp : Function.support f ⊆ Set.Icc (-60:ℝ) 60
  nn : 0 ≤ R
  bound : ∀ h : ℝ, ∀ n : ℕ, n ≤ 6 → ‖iteratedDeriv n f h‖ ≤ R

def basis (i : ℤ) (t h : ℝ) : ℂ :=
  ((Real.smoothTransition (h+1) - Real.smoothTransition h : ℝ) : ℂ) *
    crossCuspExp (t * (h + i))

def shifts : Finset ℤ := Icc (-60) 60

end BB.Profile
end

end

/- ProfileArrayDefs -/
section

/-! A test packet indexed by the pair of input frequencies. -/
open Finset Filter
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open BB.Spectrum
noncomputable section
namespace BB.Profile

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
        R * max 1 D⁻¹ * (H:ℝ)^(1/4+δ:ℝ) * Real.sqrt (M*N/((r*s:ℕ):ℝ)) *
          (B + Real.sqrt (N/((r*s:ℕ):ℝ)) * Real.sqrt (coeffSq S b))

end BB.Profile
end

end
