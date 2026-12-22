import K3.Transfer.Bilinear

/-! # The last sentence of Proposition 3

Translation preserves the Haar measure of the level set and the
absolute values of all Fourier coefficients of its majorant. -/

noncomputable section
open MeasureTheory Filter
namespace K3

def TranslatedBounds (i : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ v : Torus,
    haar.real {x | x-v ∈ layerSet N i} ≤ C * power N (-meshT i - kSmall) ∧
    ∀ Z : ℕ, BlockRange N i Z → ∃ G : Torus → ℝ,
      Continuous G ∧ (∀ x, 0 ≤ G x) ∧ (∀ x, x-v ∈ layerSet N i → 1 ≤ G x) ∧
      BandLimited G N ∧
      (Z:ℝ)*(∫ x, G x ∂haar) ≤ C*power Z (-kSmall) ∧
      coeffMass G N ≤ C*power Z (1-kSmall)

theorem translated_bounds {i : ℕ} (hm : LayerMeasure i) (hc : SpectralCover i) :
    TranslatedBounds i := by
  obtain ⟨A,hA,ha⟩ := hm
  obtain ⟨B,hB,hb⟩ := hc
  refine ⟨max A B,lt_max_of_lt_left hA,?_⟩
  filter_upwards [ha,hb] with N h1 h2 v
  have e : haar.real {x | x-v ∈ layerSet N i} = haar.real (layerSet N i) := by
    rw [measureReal_def,measureReal_def]
    simp only [sub_eq_add_neg]
    exact congrArg ENNReal.toReal (measure_preimage_add_right haar (-v) (layerSet N i))
  rw [e]
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (power_nonneg _ _)),?_⟩
  intro Z hz
  obtain ⟨H,hh,hu,hv⟩ := h2 Z hz
  have h0 (x) : 0 ≤ coverShift v H x := hh.nonneg _
  refine ⟨coverShift v H,coverShift_cont hh.cont v,h0,fun _ h => hh.major _ h,
    band_move hh.degree v,?_,?_⟩
  · rw [← coeff_zero h0,coeff_norm_move]
    exact hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (power_nonneg _ _))
  · rw [mass_move]
    exact hv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (power_nonneg _ _))

end K3
end
