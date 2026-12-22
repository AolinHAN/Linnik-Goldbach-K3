import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part015

section

noncomputable section
namespace WeakChenS1.Geo
open MeasureTheory Filter Finset
open scoped ContDiff SchwartzMap FourierTransform
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal

def geoPhi (Y D : ℝ) (ξ : ℂ) (x : ℝ) : ℂ :=
  𝓕 (profile r6_CW_complex ((𝓕 r5DispersionSchwartzTest).smooth ⊤) Y D x) ξ

/-- A frequency on the first side, an arbitrary finite packet on the second.
The bound on the integral of W is independent of the coefficient vector. -/
def SingleAt (H : ℕ) : Prop :=
  ∀ (r s A : ℕ), Odd r → Odd s → r.Coprime s →
    0 < A → A ≤ H → ((r*s : ℕ) : ℝ) ≤ (H:ℝ)^(49/100:ℝ) →
    (Nat.gcd A (r*s):ℝ) ≤ (H:ℝ)^(1/100000:ℝ) →
    ∀ ε : ℤ, |ε| = 1 → ∀ D Y J : ℝ,
    (H:ℝ)^(-(10:ℝ)) ≤ D → D ≤ (H:ℝ)^(1/20000:ℝ) →
    |Y| ≤ (H:ℝ)^(1/100000:ℝ) → J ≤ (H:ℝ)^4 →
    ∀ S : Finset ℕ, freqBox S J →
    ∃ W : ℂ → ℝ, (∀ ξ, 0 ≤ W ξ) ∧ Integrable W volume ∧
      (∫ ξ, W ξ) ≤ (H:ℝ)^(1/2000:ℝ) ∧
      ∀ (ξ : ℂ) (b : ℕ → ℂ),
        ‖∑ n ∈ S, b n * geom r s ε (geoPhi Y D ξ) A n‖ ≤
          W ξ * max 1 D⁻¹ * (H:ℝ)^(1/4:ℝ) / Real.sqrt ((r*s:ℕ):ℝ) *
            Real.sqrt (1 + J/((r*s:ℕ):ℝ)) * Real.sqrt (coeffSq S b)

def SingleInput : Prop := ∀ᶠ H : ℕ in atTop, SingleAt H

end WeakChenS1.Geo
end

end

section

noncomputable section
namespace WeakChenS1.Geo
open MeasureTheory Filter Finset
open scoped ContDiff SchwartzMap FourierTransform
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal

def CompleteAt (H : ℕ) : Prop :=
  ∀ (L ρ σ e N C z : ℕ) (t τ : ℤ) (U V : ℝ),
    H ≤ 2*L → L ≤ H → Odd ρ → Odd σ → Odd e → ρ.Coprime (z*σ) →
    L.Coprime (ρ*σ) → (z = 1 ∨ z = e) →
    (e:ℝ) ≤ (H:ℝ)^(1/100000:ℝ) → ((ρ*(z*σ):ℕ):ℝ) ≤ (H:ℝ)^(49/100:ℝ) →
    0 < N → 0 < C → C ≤ H^3 → |t| = 1 → |τ| = 1 →
    U ≤ H → V ≤ H →
    xScale ρ (z*σ) 0 ((C:ℝ)/z) U ((L:ℝ)*V) ≤ (H:ℝ)^(1/20000:ℝ) →
    |dualScale τ e (z*σ) ((C:ℝ)/z) N U| ≤ (H:ℝ)^(1/100000:ℝ) →
    ∀ (S T : Finset ℕ), freqBox S U → freqBox T V →
    ∀ (a b : ℕ → ℂ) (B : ℝ), 0 ≤ B →
      (∀ m ∈ S, ‖a m‖ ≤ 1) → (∀ n ∈ T, ‖b n‖ ≤ B) →
      Real.sqrt ρ * ‖r6CompleteBox L ρ σ e N C z t τ S T a b‖ ≤
        (H:ℝ)^(-(249/1000:ℝ)) * C *
          (Real.sqrt ((ρ*σ:ℕ):ℝ) * B + Real.sqrt U * Real.sqrt (coeffSq T b))

def CompleteInput : Prop := ∀ᶠ H : ℕ in atTop, CompleteAt H

end WeakChenS1.Geo
end

end
