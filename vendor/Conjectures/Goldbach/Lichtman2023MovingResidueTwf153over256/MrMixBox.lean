import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSpecDefs
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrMixArray
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MixBox

/-!
Adapted from Goldbach-Proofs, Apache-2.0,
PortWangSieveSbbSameBandPairLowerPremise.MixRange and MixBox (including MixScale).
We estimate the upper endpoint with the actual L, but apply the scalar
comparison at the ambient H after using the weighted spectral estimate.
-/

noncomputable section
namespace MR.First
open Finset Filter BB.First BB.Profile BB.Spectrum
open Goldbach.Dyadic2k.HighModulus.BilateralLocal

open private BB.First.mix_scale_low BB.First.mix_scale_factor1 BB.First.mix_scale_factor2 from
  Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MixBox

private theorem mix_scale_high {E L F C K B d M N : ℝ}
    (hE : 10^20 ≤ E) (hL : 1 ≤ L) (hF : 1 ≤ F) (hC : 1 ≤ C)
    (hK : 1 ≤ K) (hB : 0 < B) (hd : K ≤ d)
    (hhi : L*F*B ≤ E*C^2)
    (hM : 1/2 ≤ M) (hN : 1/2 ≤ N) (hm : M ≤ 2*E*K) (hn : N ≤ 2*E^100*F*B) :
    4*Real.pi*Real.sqrt (M*L*N)/(C*Real.sqrt d) ≤ E^125 := by
  have hE1 : 1 ≤ E := by linarith
  have hE0 : 0 < E := by linarith
  have hL0 : 0 < L := by linarith
  have hF0 : 0 < F := by linarith
  have hC0 : 0 < C := by linarith
  have hK0 : 0 < K := by linarith
  have hd0 : 0 < d := by linarith
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have hπ : 4*Real.pi ≤ 16 := by linarith [Real.pi_lt_four]
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow, mul_pow (4*Real.pi), Real.sq_sqrt (by positivity),
    mul_pow C, Real.sq_sqrt hd0.le]
  calc
    (4 * Real.pi) ^ 2 * (M * L * N) / (C ^ 2 * d)
      ≤ 16 ^ 2 * ((2 * E * K) * L * (2 * E ^ 100 * F * B)) / (C ^ 2 * K) :=
        div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr)
    _ = 4 * 16 ^ 2 * E ^ 101 * (L * F * B) / C ^ 2 := by
        field_simp; ring
    _ ≤ 4 * 16 ^ 2 * E ^ 101 * (E * C ^ 2) / C ^ 2 := by gcongr
    _ = (4 * 16 ^ 2) * E ^ 102 := by field_simp
    _ ≤ E * E ^ 102 := by
        have hc : (4 * 16 ^ 2 : ℝ) ≤ E := by linarith
        gcongr
    _ = E ^ 103 := by ring
    _ ≤ E ^ 250 := pow_le_pow_right₀ hE1 (by norm_num)
    _ = (E ^ 125) ^ 2 := by ring

private theorem weighted_scale {H E L F C K B d s M N : ℝ}
    (hE : 10^20 ≤ E) (he : E ≤ H)
    (hL : 1 ≤ L) (hF : 1 ≤ F) (hC : 1 ≤ C) (hc : C ≤ H^2)
    (hK : 1 ≤ K) (hk : K ≤ H^2) (hB : 0 < B) (hb : 1 ≤ E^100*B)
    (hd : K ≤ d) (hd' : d ≤ 2*K) (hs : 1 ≤ s)
    (hlo : C^2 ≤ 10^9*H*F*B) (hhi : L*F*B ≤ E*C^2)
    (hM : 1/2 ≤ M) (hN : 1/2 ≤ N) (hm : M ≤ 2*E*K) (hn : N ≤ 2*E^100*F*B) :
    let D := 4*Real.pi*Real.sqrt (M*L*N)/(C*Real.sqrt d)
    H^(-(9:ℝ)) ≤ D ∧ D ≤ E^125 ∧
    Real.sqrt d * (max 1 (D * Real.sqrt (H/L))⁻¹ * Real.sqrt (M*N/(d*s)) *
      (1 + Real.sqrt (N/(d*s)) * Real.sqrt (2*M))) ≤
      E^200 * Real.sqrt K * F * B := by
  intro D
  have hE1 : 1 ≤ E := by linarith
  have hE0 : 0 < E := by linarith
  have hF0 : 0 < F := by linarith
  have hK0 : 0 < K := by linarith
  refine ⟨BB.First.mix_scale_low hE he hL hC hc hK hk hd hd' hM hN,
    mix_scale_high hE hL hF hC hK hB hd hhi hM hN hm hn, ?_⟩
  have hf1 : Real.sqrt d * (max 1 (D * Real.sqrt (H/L))⁻¹ * Real.sqrt (M*N/(d*s))) ≤
      E^52 * Real.sqrt (K*F*B) :=
    by
      have hL0 := zero_lt_one.trans_le hL
      have hH : 1 ≤ H := hE1.trans he
      have heq : D * Real.sqrt (H/L) =
          4 * Real.pi * Real.sqrt (M*H*N)/(C*Real.sqrt d) := by
        have hm₀ : 0 < M := by linarith
        have hn₀ : 0 < N := by linarith
        dsimp only [D]
        rw [div_mul_eq_mul_div, mul_assoc, ← Real.sqrt_mul (by positivity),
          show M*L*N*(H/L) = M*H*N by field_simp]
      rw [heq]
      exact BB.First.mix_scale_factor1 hE hH hF hC hK hB hd hd' hs hlo hM hN hm hn
  have hf2 : 1 + Real.sqrt (N/(d*s)) * Real.sqrt (2*M) ≤
      E^53 * Real.sqrt (F*B) :=
    BB.First.mix_scale_factor2 hE hF hK hB hb hd hs hM hN hm hn
  have hsqrt : Real.sqrt (K * F * B) * Real.sqrt (F * B) = Real.sqrt K * F * B := by
    rw [show K * F * B = K * (F * B) by ring, Real.sqrt_mul hK0.le,
      mul_assoc, Real.mul_self_sqrt (by positivity : 0 ≤ F * B), ← mul_assoc]
  rw [← mul_assoc (Real.sqrt d)]
  calc
    (Real.sqrt d * (max 1 (D * Real.sqrt (H/L))⁻¹ * Real.sqrt (M * N / (d * s)))) *
        (1 + Real.sqrt (N / (d * s)) * Real.sqrt (2 * M))
      ≤ (E ^ 52 * Real.sqrt (K * F * B)) * (E ^ 53 * Real.sqrt (F * B)) :=
        mul_le_mul hf1 hf2 (by positivity) (by positivity)
    _ = E ^ 105 * (Real.sqrt (K * F * B) * Real.sqrt (F * B)) := by ring
    _ = E ^ 105 * (Real.sqrt K * F * B) := by rw [hsqrt]
    _ ≤ E ^ 200 * (Real.sqrt K * F * B) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hE1 (by norm_num)) (by positivity)
    _ = E ^ 200 * Real.sqrt K * F * B := by ring

structure MixedRange (H L F C K d M₀ Y₀ : ℕ) (B U₀ : ℝ) : Prop extends Scales H L F C K B U₀ where
  Bo : 1 ≤ mixE H ^ 100 * B
  kl : K ≤ d
  ku : d ≤ 2*K
  odd : Odd d
  cop : L.Coprime d
  m : M₀ ≤ H^10
  n : F*Y₀ ≤ H^10
  m' : (M₀:ℝ) ≤ 2*mixE H*K
  n' : ((F*Y₀:ℕ):ℝ) ≤ 2*mixE H^100*F*B

variable {H L F C K d s M₀ Y₀ : ℕ} {B v U₀ : ℝ} {t τ σ : ℤ}

theorem mixed_range (he : MixAmbient H) (h : Scales H L F C K B U₀)
    (hl : (H:ℝ)^(-(1/10000000:ℝ)) ≤ B)
    (hd : K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d) :
    MixedRange H L F C K d ⌈mixE H*K⌉₊ ⌈mixE H*B⌉₊ B U₀ := by
  have hH := h.pos
  have hb := h.bp
  have hB := mixB_one hH hl
  have hE := he.pos
  have rnd {t : ℝ} (hp : 0 ≤ t) (ht : t ≤ (H:ℝ)^2) : ⌈mixE H*t⌉₊ ≤ H^3 := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_pow,pow_succ']
    exact mul_le_mul he.small ht hp (by positivity)
  refine ⟨h,hB,hd.1,hd.2.1,hd.2.2.1,hd.2.2.2.1,?_,?_,h.mh,?_⟩
  · exact (rnd (by positivity) (by exact_mod_cast h.kh₂)).trans
      (Nat.pow_le_pow_right hH (by decide))
  · refine (Nat.mul_le_mul h.fh₂ (rnd hb.le h.bh₂)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right hH (by decide)
  · have hh : mixE H * B ≤ mixE H^100 * B :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ he.one (by decide)) hb.le
    have h' : (⌈mixE H * B⌉₊:ℝ) ≤ 2*mixE H^100 * B :=
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ mixE H*B)).le.trans (by linarith)
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left h' (by positivity : (0:ℝ) ≤ F)).trans_eq (by ring)

theorem weighted_box (he : MixAmbient H) (hsp : MR.Profile.ArrayAt H (1/100000:ℝ))
    (h : MixedRange H L F C K d M₀ Y₀ B U₀) (hs : s ≤ 2*K) (ho : Odd s)
    (hc : L.Coprime s) (hd : d.Coprime s) (ht : |t| = 1) (hτ : |τ| = 1) (hσ : |σ| = 1)
    {S T : Finset ℕ} (hh : T ⊆ Icc 1 (F*Y₀)) {M N : ℝ}
    (hm : M ≤ (M₀:ℝ)) (hn : N ≤ ((F*Y₀:ℕ):ℝ))
    (hS : freqBox S M) (hT : freqBox T N) :
    ‖∑ m ∈ S, ∑ n ∈ T,
      mixCoeff F K Y₀ d v B σ n * mixLine C K d s (τ*m) ((L:ℤ)*t*σ*n)‖ ≤
      mixE H ^ 2 * mixE H * (H:ℝ)^(1/4+1/100000:ℝ) *
        (mixE H^200 * Real.sqrt K * F * B) := by
  have hB := h.bp
  have hz := weighted_scale (d:=(d:ℝ)) (s:=(s:ℝ)) (L:=(L:ℝ)) he.large he.small
    (by exact_mod_cast h.lp) (by exact_mod_cast h.fp) (by exact_mod_cast h.cp)
    (by exact_mod_cast h.ch₂) (by exact_mod_cast h.kp) (by exact_mod_cast h.kh₂)
    h.bp h.Bo (by exact_mod_cast h.kl) (by exact_mod_cast h.ku) (by exact_mod_cast ho.pos)
    (h.hi.trans (by gcongr; norm_num)) h.lo hS.1 hT.1 (hm.trans h.m') (hn.trans h.n')
  have hm' : M ≤ (H:ℝ)^10 := hm.trans (by exact_mod_cast h.m)
  have hn' : N ≤ (H:ℝ)^10 := hn.trans (by exact_mod_cast h.n)
  have hcoeff (n : ℕ) (hn : n ∈ T) : ‖mixCoeff F K Y₀ d v B σ n‖ ≤ mixE H ^ 2 := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp (hh hn)
    exact he.coeff _ _ _ _ _ _ _ _ h.kp h.kl h.ku hl (hu.trans h.n)
  have hlev := h.toScales.level_of ((Nat.mul_le_mul h.ku hs).trans_eq (sq _).symm)
  refine (weighted_array (Z:=mixE H ^ 2) (@mix_klo) he.reg he.pos.le hsp h.cp h.kp
    h.odd ho hd h.lp h.lh hlev (h.cop.mul_right hc) ht hτ hσ hz.1
    (hz.2.1.trans (mixD_le h.toScales.pos)) hm' hn' hS hT _ hcoeff (by positivity)).trans ?_
  exact mul_le_mul_of_nonneg_left hz.2.2 (by have := he.pos; positivity)

theorem weighted_piece
    (ha : ∀ᶠ H : ℕ in atTop, MR.Profile.ArrayAt H (1/100000:ℝ)) :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K d s M₀ Y₀ : ℕ} {B v U₀ : ℝ} {t τ σ : ℤ},
    MixedRange H L F C K d M₀ Y₀ B U₀ → s ≤ 2*K → Odd s → L.Coprime s → d.Coprime s →
    |t| = 1 → |τ| = 1 → |σ| = 1 →
    ‖mixPiece L F C K t v B d s M₀ Y₀ τ σ‖ ≤
      mixE H ^ 204 * (H:ℝ)^(1/4+1/100000:ℝ) * Real.sqrt K * F * B := by
  filter_upwards [mix_ambient,ha,
    dyad_Icc (1/10^9) (by positivity)] with H he hsp hdy
  intro L F C K d s M₀ Y₀ B v U₀ t τ σ h hs ho hc hd ht hτ hσ
  rw [mixPiece]
  have he' := he.pos
  have hb := h.bp
  refine le_trans (hdy (E:=mixE H ^ 2 * mixE H * (H:ℝ)^(1/4+1/100000:ℝ) *
    (mixE H^200 * Real.sqrt K * F * B)) h.m h.n (by positivity) ?_) ?_
  · exact fun S _ T hh _ _ hm hn hS hT =>
      weighted_box he hsp h hs ho hc hd ht hτ hσ hh hm hn hS hT
  · exact le_of_eq (by rw [← mixE]; ring)

end MR.First
end
