import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrMixBox
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrProfileArray
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MixBound

/-!
Adapted from Goldbach-Proofs, Apache-2.0,
PortWangSieveSbbSameBandPairLowerPremise.MixBound.
The mixed term with one vanishing frequency, at lengths above the tiny range.
-/

noncomputable section
namespace MR.First
open Filter Finset BB.First
open private BB.First.mix_absorb from
  Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MixBound

private theorem mixed_finite :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K d d' M₀ Y₀ : ℕ} {B v U₀ : ℝ} {t : ℤ},
    MixedRange H L F C K d M₀ Y₀ B U₀ → d' ≤ 2*K → Odd d' → L.Coprime d' →
    |t| = 1 → ‖mixCut L F C K t v B d d' M₀ Y₀‖ ≤
      mixE H ^ 206 * (H:ℝ)^(1/4+1/100000:ℝ) * Real.sqrt K * F * B := by
  filter_upwards [mix_ambient,weighted_piece (MR.Profile.array_input _ (by norm_num))] with H he hpiece
  intro L F C K d d' M₀ Y₀ B v U₀ t h hku ho hc ht
  let S := d'.divisors.filter (fun s => d.Coprime s)
  have hs : (S.card:ℝ) ≤ mixE H :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (he.divisors h.kh₂ hku)
  let Z := mixE H ^ 204 * (H:ℝ)^(1/4+1/100000:ℝ) * Real.sqrt K * F * B
  have hz : 0 ≤ Z := by have := h.bp; unfold Z; positivity
  refine (mix_mobius L F C K t v B d d' M₀ Y₀ h.cp ho.pos).trans ?_
  refine le_trans (b:=∑ _ ∈ S, 4*Z) (sum_le_sum ?_) ?_
  · intro s hs
    obtain ⟨hd,hdc⟩ := mem_filter.mp hs
    have hv := (Nat.mem_divisors.mp hd).1
    have hsl := (Nat.le_of_dvd ho.pos hv).trans hku
    have hcs := hc.of_dvd_right hv
    have hos : Odd s := by
      obtain ⟨u,hu⟩ := hv
      rw [hu] at ho
      exact (Nat.odd_mul.mp ho).1
    exact mix_signs _ _ _ _ _ _ _ _ _ _ _ fun _ _ hτ hσ =>
      hpiece h hsl hos hcs hdc ht hτ hσ
  · rw [sum_const,nsmul_eq_mul]
    have h4 : 4 ≤ mixE H := le_trans (by norm_num) he.large
    exact (mul_le_mul hs (mul_le_mul_of_nonneg_right h4 hz) (by positivity)
      he.pos.le).trans_eq (by unfold Z; ring)

theorem mix_bound :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K : ℕ} {t : ℤ} {v B U₀ : ℝ} {d d' : ℕ},
      Scales H L F C K B U₀ → (H:ℝ)^(-(1/10000000:ℝ)) ≤ B → |t| = 1 →
      (K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d) →
      (K ≤ d' ∧ d' ≤ 2*K ∧ Odd d' ∧ L.Coprime d' ∧ Squarefree d') →
      let M₀ := ⌈(H:ℝ)^(1/10^9:ℝ)*(K:ℝ)⌉₊
      ‖mixOpen L F C K t v B d d' M₀‖ ≤
        (1+|v|)^(40000000002:ℕ) * (H:ℝ)^(1/4+3/100000:ℝ) * Real.sqrt K * F * B := by
  filter_upwards [mix_ambient,mixed_finite,mix_cut] with H he hf hcut
  intro L F C K t v B U₀ d d' h hb ht hd hd'
  let M₀ := ⌈mixE H * K⌉₊
  let Y₀ := ⌈mixE H * B⌉₊
  have hr := mixed_range he h hb hd
  have h₁ := hcut (L:=L) (d':=d') (v:=v) (t:=t) h.fh₂ h.cp h.ch₂ h.kp h.kh₂
    h.bp h.bh₂ hd.1 hd.2.1
  have h₂ := hf (v:=v) hr hd'.2.1 hd'.2.2.1 hd'.2.2.2.1 ht
  have hX : 1 ≤ (1+|v|)^(40000000002 : ℕ) :=
    one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  exact (norm_le_norm_sub_add (mixOpen L F C K t v B d d' M₀)
    (mixCut L F C K t v B d d' M₀ Y₀)).trans
    ((add_le_add h₁ h₂).trans (BB.First.mix_absorb he h.kp h.fp h.bp hr.Bo hX))

end MR.First
end
