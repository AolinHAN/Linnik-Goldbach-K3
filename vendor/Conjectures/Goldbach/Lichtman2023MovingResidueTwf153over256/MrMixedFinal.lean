import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrMixedTiny
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrMixBound

/-!
The constant mode allows an estimate uniform in the modulation parameter.
We use the estimate for the punctured sum at small width and the spectral
estimate at all other widths.
-/

noncomputable section
namespace MR.First
open Filter Finset BB.First

theorem mixed_bound :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K : ℕ} {B U₀ : ℝ} {t : ℤ} {d d' : ℕ},
      Scales H L F C K B U₀ → |t| = 1 →
      (K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d) →
      (K ≤ d' ∧ d' ≤ 2*K ∧ Odd d' ∧ L.Coprime d' ∧ Squarefree d') →
      ∀ v : ℝ, ‖hConst K v d'‖ * ‖mixOpen L F C K t v B d d' ⌈(H:ℝ)^(1/10^9:ℝ)*K⌉₊‖ ≤
        (H:ℝ)^(1/4+4/100000:ℝ) * Real.sqrt K * F * B := by
  obtain ⟨D,hD,hdec⟩ := hConst_decay 40000000002
  have htend := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100000)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [mixed_tiny, MR.First.mix_bound, htend.eventually_ge_atTop D] with H hsmall hlarge hDH
  intro L F C K B U₀ t d d' s ht hd hd' v
  have hH : (1:ℝ) ≤ H := by exact_mod_cast s.pos
  have hH₀ := zero_lt_one.trans_le hH
  have hB := s.bp
  rcases le_total B ((H:ℝ)^(-(1/10000000:ℝ))) with hb|hb
  · refine (hsmall (t:=t) s hb hd.1 hd.2.1 hd'.1 v).trans (le_mul_of_one_le_left hB.le ?_)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hH (by norm_num))
        (Real.one_le_sqrt.mpr (by exact_mod_cast s.kp))) (by exact_mod_cast s.fp)
  have h₁ := hlarge (v:=v) s hb ht hd hd'
  have h₂ : ‖hConst K v d'‖ * (1+|v|)^(40000000002:ℕ) ≤ (H:ℝ)^(1/100000:ℝ) :=
    (hdec s.kp hd'.1 v).trans hDH
  refine (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)).trans ?_
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  have hsum : (H:ℝ)^(1/100000:ℝ) * (H:ℝ)^(1/4+3/100000:ℝ) =
      (H:ℝ)^(1/4+4/100000:ℝ) := by
    rw [← Real.rpow_add hH₀]
    norm_num
  rw [← hsum]
  gcongr

end MR.First
end
