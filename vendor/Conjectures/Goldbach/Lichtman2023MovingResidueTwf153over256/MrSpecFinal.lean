import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MZeroZeroPair
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.FirstLarge
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSpecPair
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrFirstFull
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrMZero
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrMixedFinal

/-!
The scaled spectral moment for signed moving residues.
The final summation adapts FirstLarge and PairComplete from
PortWangSieveSbbSameBandPairLowerPremise (Goldbach-Proofs, Apache-2.0).
-/

open Finset Filter Goldbach.Dyadic2k.HighModulus
open private BB.First.gcd_total BB.First.absorb BB.First.combine from
  Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.FirstLarge

noncomputable section
namespace MR.First
open BB.First

private theorem window_pair :
    ∀ᶠ X : ℕ in atTop, ∀ {ε : ℝ} {H L F C K : ℕ} [R6Large H] {B U T : ℝ}
      {t : ℤ} {d d' : ℕ}, Window ε H X L T U → Physical ε H F C K B →
      (t = 1 ∨ t = -1) →
      (K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d) →
      (K ≤ d' ∧ d' ≤ 2*K ∧ Odd d' ∧ L.Coprime d' ∧ Squarefree d') →
      ∀ v : ℝ, T^2 * ‖pair L F C K t (U*v) (B/T) d d'‖ ≤
        (1+|v|)^6 * (H:ℝ)^(-(1/50000:ℝ)) * ((C:ℝ)/K) * C * (Nat.gcd d d':ℝ) := by
  filter_upwards [MR.First.full_bound,MR.First.mixed_bound,MR.First.m_zero,
    pair_complete,doubleZero_bound] with X hf hm hz hp hdd
  intro ε H L F C K _ B U T t d d' a p ht hd hd' v
  have s := a.scaled p
  have htt : |t| = 1 := by rcases ht with h|h <;> simp [h]
  have hg := Nat.gcd_pos_of_pos_left d' (s.kp.trans_le hd.1)
  exact (a.price p hg).close_pair a.u₀
    (hp (L:=L) (t:=t) (v:=U*v) s.fh₂ s.cp s.ch₂ s.kp s.kh₂ s.bp s.bh₂
      hd.1 hd.2.1 hd'.1 hd'.2.1)
    (hz s ht hd.1 hd.2.1 hd'.1 hd'.2.1 v)
    (hf s htt hd hd' (U*v))
    (hm s htt hd hd' (U*v)) (hm s htt hd' hd (U*v))
    (hdd s.cp s.ch₂ s.kp s.kh₂ _ (U*v) d d')

end MR.First

namespace MR.Rates
open MR.First

theorem scaledMoment (ε : ℝ) (he : 0 < ε) (he' : ε < 1/10) : ScaledMoment ε := by
  obtain ⟨X₀,hX⟩ := eventually_atTop.1 window_pair
  refine ⟨6, ?_⟩
  filter_upwards [r6_large,BB.First.absorb,windows he he',eventually_ge_atTop X₀]
    with H hH hlog hwin hbig
  intro M N Q R A K L h hl hu hB t ht T v v' hv S b hs hb
  obtain ⟨X,U,v₀,a,rfl,hv₀⟩ := hwin hl hu T v v' hv
  have p := physical he h hB
  have h₁ : N*R ≤ 4*(N*A)*K :=
    (Nat.mul_le_mul_left N h.ad.1).trans_eq (by ring)
  have h₂ : N*A*K ≤ 2*(N*R) := by
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left N h.ad.2).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left
    (BB.First.moment_le_pairs (Nat.mul_pos h.np h.rp) h.kp h₁ h₂ hb) (sq_nonneg T)).trans ?_
  simp only [mul_sum]
  refine (sum_le_sum fun d hd => sum_le_sum fun e he₁ =>
    hX X (hbig.trans a.xh) a p ht (hs d hd) (hs e he₁) v₀).trans ?_
  simp only [← mul_sum]
  have hs' : S ⊆ Icc 1 (2*K) :=
    fun d hd => mem_Icc.mpr ⟨h.kp.trans_le (hs d hd).1,(hs d hd).2.1⟩
  refine (mul_le_mul_of_nonneg_left (BB.First.gcd_total hs') (by positivity)).trans
    ((BB.First.combine r6_pos h.kp h₁ (by positivity) (hlog K h.kp p.kh)).trans ?_)
  gcongr

end MR.Rates
end
