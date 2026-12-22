import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrGeoKernel
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrGeoSingle
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrGeoResolution

/- Adapted from PortWangSieveSbbSameBandPairLowerPremise.GeoBound and
   WeakChenLi2026S1SieveLower.Spectrum.Transform (Goldbach-Proofs, Apache-2.0),
   using the weighted resolution for the left frequency. Only the exceptional
   factor sees the adjusted scale. -/

open private BB.Spectrum.diag_bound BB.Spectrum.absorb_log
  BB.Spectrum.cut_log BB.Spectrum.cut_fourth BB.Spectrum.feeConst from
  Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.GeoBound

open BB.Spectrum
open Finset Filter MeasureTheory
open scoped ContDiff
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open Goldbach.Dyadic2k.HighModulus.R15Spec
open WeakChenS1.Spectral
noncomputable section
namespace MR.Spectrum

variable {W P J D C M K R H Z δ : ℝ}

set_option maxHeartbeats 1400000 in
private theorem normalize_cost {B : ℕ} {d : ℝ} (hδ : 0 < δ)
    (hc : 0 ≤ C) (hk : 0 ≤ K) (hr : 0 ≤ R)
    (hd : 0 < d) (hH : 1 ≤ H) (hP : 0 < P)
    (hw : 0 < W) (hp : P ≤ H^(1/2:ℝ)) (hb : 1/(B:ℝ) ≤ δ/10)
    (hl : H^(-(10:ℝ)) ≤ D) (hu : D ≤ H^(δ/10))
    (hj : 0 < J) (hz : 0 ≤ Z) (hm : 0 ≤ M)
    (habs : BB.Spectrum.feeConst C K R d * (1 + (10+δ/10) * Real.log H) ≤ H^(δ/2)) :
    C * M * (1 + |Real.log D|) * (1+D)^4 * (max 1 ((4*Real.pi/(D * Real.sqrt W))^2))^(1/4:ℝ) *
      (R * (Real.sqrt (K * (1 + H^(1/2+1/(B:ℝ)+1/(B:ℝ))/P)) *
        Real.sqrt ((2+4/(P*(d * Real.exp (-8) / (4*Real.pi*J)))) * (18*Z)))) * 2 ≤
      M * max 1 (D * Real.sqrt W)⁻¹ * H^(1/4+δ:ℝ) / Real.sqrt P *
        Real.sqrt (1 + J/P) * Real.sqrt Z := by
  have h : 0 < H := by linarith
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hl
  have hy := Real.log_nonneg hH
  have hq := ordinaryFactor_pos hd
  calc
    _ ≤ C*M * (1+(10+δ/10)*Real.log H) * (16*H^(δ*4/10)) * ((1+4*Real.pi) * max 1 (D * Real.sqrt W)⁻¹) *
        (R * (Real.sqrt (K * 2) * H^(1/4+δ/10:ℝ) / Real.sqrt P *
          (Real.sqrt (ordinaryFactor d) * Real.sqrt (1+J/P) * Real.sqrt Z))) * 2 := by
      have h₁ := BB.Spectrum.cut_log hδ hH hl hu
      have h₂ := BB.Spectrum.cut_fourth hδ hH hD hu
      have h₃ := bessel_scale (mul_pos hD (Real.sqrt_pos.mpr hw))
      have h₄ := BB.Spectrum.diag_bound hδ hH hP h.le le_rfl hp hb hk
      have h₅ := right_scale hP hd hj hz
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul
        (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hc hm)) h₂
          (by positivity) (by positivity)) h₃ (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul h₄ h₅ (by positivity) (by positivity)) hr)
        (by positivity) (by positivity)
    _ = M * max 1 (D * Real.sqrt W)⁻¹ *
        (BB.Spectrum.feeConst C K R d * (1 + (10+δ/10) * Real.log H) * H^(δ*4/10) * H^(1/4+δ/10:ℝ)) /
          Real.sqrt P * Real.sqrt (1 + J/P) * Real.sqrt Z := by unfold BB.Spectrum.feeConst; ring
    _ ≤ M * max 1 (D * Real.sqrt W)⁻¹ * (H^(δ/2) * H^(δ*4/10) * H^(1/4+δ/10:ℝ)) /
          Real.sqrt P * Real.sqrt (1 + J/P) * Real.sqrt Z := by gcongr
    _ = _ := by
      rw [← Real.rpow_add h,← Real.rpow_add h,show δ/2+δ*4/10+(1/4+δ/10)=1/4+δ by ring]

theorem single_input (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ H : ℕ in atTop, SingleAt H δ := by
  obtain ⟨A,hA,hTrace⟩ := weighted_resolution
  obtain ⟨B,hB⟩ := exists_nat_gt (3+10/δ)
  have hb₀ : 3 ≤ B := by
    have hh : (3:ℝ) ≤ B := by linarith [show 0 < 10/δ by positivity]
    exact_mod_cast hh
  have hb : 1/(B:ℝ) ≤ δ/10 := by
    have hp : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by omega)
    have h : 10/δ < (B:ℝ) := by linarith
    rw [div_le_div_iff₀ hp (by positivity : (0:ℝ)<10)]
    linarith [(div_lt_iff₀ hδ).mp h]
  obtain ⟨K,hK,hRate⟩ := MR.Spectrum.rating_uniform hb₀
  have hp := priceConstant_pos
  have hC := mul_nonneg (loss_pos 0).le hA
  have he := BB.Spectrum.absorb_log hδ (BB.Spectrum.feeConst (loss 0 * A) K (priceConstant+1) small)
    (by unfold BB.Spectrum.feeConst; positivity)
  filter_upwards [he, eventually_ge_atTop 1] with H hE hH
  have hH' : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  intro r s x hr hs hrs hx hxh hlevel hg ε he D J hD hD' S hS φ M hφ hsupp hM hdφ b
  let : NeZero (r*s) := ⟨(hr.mul hs).pos.ne'⟩
  obtain ⟨P,hP,p⟩ := hTrace r s hr hs hrs ε he
  have hq := hRate hx hxh hg
  have hw : 1 ≤ (H:ℝ)/x := (one_le_div (by positivity)).mpr (by exact_mod_cast hxh)
  have hj : 0 < J := by linarith [hS.1]
  have hpos (n : ℕ) (hn : n ∈ S) : 0 < n :=
    (Nat.cast_pos (α:=ℝ)).mp (hj.trans (hS.2 _ hn).1)
  have ht (n : ℕ) (hn : n ∈ S) : J/2 ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*J :=
    ⟨by linarith [(hS.2 _ hn).1],(hS.2 _ hn).2⟩
  have h₀ : 0 < (H:ℝ) := by linarith
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hD
  have c : LogPacket D φ M := ⟨hd,hφ,hsupp,hM,hdφ⟩
  refine (MR.Spectrum.packet_geom p hA hP hr.pos he hx hpos hw hq hj ht c b).trans ?_
  have hL : 0 < ((r*s:ℕ):ℝ) := by exact_mod_cast (hr.mul hs).pos
  have hub := normalize_cost hδ hC hK (R := priceConstant+1) (by positivity) small_pos hH' hL
    hq.pos hlevel hb hD hD' hj (coeffSq_nonneg S b) hM hE
  unfold packetCost
  rw [mul_right_comm (loss 0) M A]
  simpa only [gain,ordinary,lowHeight,Nat.cast_ofNat] using hub

end MR.Spectrum
end
