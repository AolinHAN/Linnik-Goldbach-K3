import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.GeoBound

/- Adapted from PortWangSieveSbbSameBandPairLowerPremise.GeoBound
   (GeoDefs, Goldbach-Proofs, Apache-2.0). -/

open Finset Filter BB.Spectrum
open scoped ContDiff
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal

noncomputable section
namespace MR.Spectrum

def gain (H L : ℕ) (D : ℝ) : ℝ := max 1 (D * Real.sqrt ((H:ℝ)/L))⁻¹

theorem one_le_gain (H L : ℕ) (D : ℝ) : 1 ≤ gain H L D := le_max_left _ _

theorem gain_pos (H L : ℕ) (D : ℝ) : 0 < gain H L D :=
  lt_of_lt_of_le zero_lt_one (one_le_gain H L D)

theorem gain_mono {H L L' : ℕ} {D : ℝ} (hl : 0 < L') (hle : L' ≤ L) (hd : 0 < D) :
    gain H L' D ≤ gain H L D := by
  by_cases hh : H = 0
  · simp [gain, hh]
  have : 0 < L := hl.trans_le hle
  refine max_le_max le_rfl (inv_anti₀ (by positivity) ?_)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hle))) hd.le

def SingleAt (H : ℕ) (δ : ℝ) : Prop :=
  ∀ (r s A : ℕ), Odd r → Odd s → r.Coprime s →
    0 < A → A ≤ H → ((r*s : ℕ) : ℝ) ≤ (H:ℝ)^(1/2:ℝ) →
    A.Coprime (r*s) → ∀ ε : ℤ, |ε| = 1 → ∀ D J : ℝ,
    (H:ℝ)^(-(10:ℝ)) ≤ D → D ≤ (H:ℝ)^(δ/10:ℝ) →
    ∀ S : Finset ℕ, freqBox S J →
    ∀ (φ : ℝ → ℂ) (M : ℝ), ContDiff ℝ ∞ φ →
    Function.support φ ⊆ Set.Icc (-8:ℝ) 8 → 0 ≤ M →
    (∀ u ∈ Set.Icc (-8:ℝ) 8, ∀ n : ℕ, n ≤ 4 → ‖iteratedDeriv n φ u‖ ≤ M) →
    ∀ b : ℕ → ℂ,
      ‖∑ n ∈ S, b n * geom r s ε (logTest D φ) A n‖ ≤
        M * gain H A D * (H:ℝ)^(1/4+δ:ℝ) / Real.sqrt ((r*s:ℕ):ℝ) *
          Real.sqrt (1 + J/((r*s:ℕ):ℝ)) * Real.sqrt (coeffSq S b)

end MR.Spectrum
end
