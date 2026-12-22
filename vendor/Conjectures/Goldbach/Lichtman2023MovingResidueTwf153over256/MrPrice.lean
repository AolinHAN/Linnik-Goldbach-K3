import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrPricePay
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrPulseDefs

/-!
Group rows after the narrow strip has been removed. A fiber of the
selection map can be any subset of the outer dyadic interval. On that
fiber the two copies of the right coefficient are the same convolution.
-/

open Goldbach.Dyadic2k.HighModulus Filter Finset
open scoped Classical
noncomputable section

namespace MR

private lemma selected_sum_le {H M N Q R A K : ℕ} {x : Shell} {α : ℕ → ℝ}
    {S : Finset ℕ} {w : Rows} {G : Windows} {C : ℝ}
    (hf : Family H Q R x S w) (hs : Selected H R A K x S w) (hc : 0 ≤ C)
    (hb : ∀ (T : Finset ℕ) (ell : Right), Family H Q R x T (fun _ => ell) →
      Split H R A K x ell → winPart H M N R x α T (fun _ => ell) G ≤ C) :
    winPart H M N R x α S w G ≤ (H:ℝ)^(0.000002 : ℝ) * C := by
  obtain ⟨I,pick,z,hI,hpick,hw,hz⟩ := hs
  let T (i : ℕ × ℕ) := S.filter (fun b => pick b = i)
  have same (i) (b) (h : b ∈ T i) : w b = z i := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    exact (hw b h₁).trans (congrArg z h₂)
  have fam (i) : Family H Q R x (T i) (fun _ => z i) := by
    refine ⟨fun b h => hf.band b (mem_filter.mp h).1,
      fun b h => hf.unit b (mem_filter.mp h).1, ?_, ?_⟩
    · intro b h
      rw [← same i b h]
      exact hf.right b (mem_filter.mp h).1
    · intro b h
      rw [← same i b h]
      exact hf.size b (mem_filter.mp h).1
  calc
    winPart H M N R x α S w G =
        ∑ i ∈ I, winPart H M N R x α (T i) (fun _ => z i) G := by
      unfold winPart part
      rw [← sum_fiberwise_of_maps_to hpick]
      refine sum_congr rfl fun i _ => sum_congr rfl fun b h => ?_
      rw [same i b h]
    _ ≤ ∑ _i ∈ I, C := sum_le_sum fun i hi => hb (T i) (z i) (fam i) (hz i hi)
    _ = (I.card : ℝ) * C := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hI hc

open Rates

theorem far_of_entry {ε : ℝ} {W : Admits} (hm : FullMoment ε)
    (he : ∀ m : ℕ, ∃ D : ℝ, 0 ≤ D ∧ EnergyAt ε m D W)
    (hb : ∀ {m H M N Q R A K : ℕ} {D : ℝ} {x : Shell} {B α : Wang2.Pack.Weight}
      {S : Finset ℕ} {ell : Right} {G : Windows},
      0 ≤ D → EnergyAt ε m D W → FullMomentAt ε m H →
      Site ε H x → Rect H M N x B α → Params ε H M N Q R A K →
      2*R ≤ H → 1 ≤ Real.log H → Family H Q R x S (fun _ => ell) →
      Split H R A K x ell → W H M N x G →
      winPart H M N R x α S (fun _ => ell) G ≤
        2 * (120 * Real.log H * price H M N Q R A K D)) :
    FarBound ε W := by
  obtain ⟨m,hm⟩ := hm
  obtain ⟨D,hD,hE⟩ := he m
  intro p
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [ht.eventually hm, price_pay (ε := ε) p hD,
    (Real.tendsto_log_atTop.comp hu).eventually_ge_atTop 1]
    with k hM hpay hlog H x h M N B α hr Q R A K hp S w hf hs G hg
  have hn := price_nn H M N Q R A K hD
  have hl : 0 < Real.log H := zero_lt_one.trans_le hlog
  refine le_trans (selected_sum_le hf hs ?_ ?_) (hpay hp.fit)
  · positivity
  · intro T ell hf' hs'
    exact hb hD hE hM h hr hp hp.scale.cap hlog hf' hs' hg

end MR
end
