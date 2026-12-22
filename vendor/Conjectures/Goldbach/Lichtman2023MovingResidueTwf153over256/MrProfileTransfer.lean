import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSelBound
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.ProfileArray

/- Adapted from Goldbach-Proofs, Apache-2.0,
   PortWangSieveSbbSameBandPairLowerPremise.ProfileArray
   (ProfilePacket and ProfileArray). -/

open Finset Filter MeasureTheory
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open BB.Spectrum hiding DoubleAt double_input
open BB.Profile hiding ArrayAt packet_bound array_input
open scoped FourierTransform

open private BB.Profile.scaled_coeff BB.Profile.charge_bound BB.Profile.packet_eq
  BB.Profile.scaleCharge BB.Profile.sum_bound BB.Profile.absorb from
  Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.ProfileArray

noncomputable section
namespace MR.Profile

/-- The effective scale is used only for the price of the estimate.
The test function and the band condition still use the actual scale. -/
def charge (H L : ℕ) (δ R D M N P B Y : ℝ) : ℝ :=
  BB.Profile.charge H δ R (D * Real.sqrt ((H:ℝ)/L)) M N P B Y

variable {H r s L : ℕ} {D δ R M N B C A : ℝ} {ε i : ℤ} {S T : Finset ℕ}
  {F : ℕ → ℕ → ℝ → ℂ} {b : ℕ → ℂ}

theorem packet_bound (hc : 0 < C) (ha : 0 < A)
    (hf : ∀ m ∈ S, ∀ n ∈ T, ∀ t : ℝ, ‖𝓕 (F m n) t‖ ≤ R * (C/(1+|t|)^6))
    (h : MR.Spectrum.DoubleAt H (δ/2)) (hH : Real.exp 60 ≤ (H:ℝ))
    (hz : Real.exp 60 ≤ (H:ℝ)^(δ/80))
    (hr : Odd r) (hs : Odd s) (hrs : r.Coprime s)
    (hL : 0 < L) (hLH : L ≤ H) (hp : ((r*s:ℕ):ℝ) ≤ (H:ℝ)^(1/2:ℝ))
    (hg : L.Coprime (r*s)) (he : |ε| = 1)
    (hd : (H:ℝ)^(-(9:ℝ)) ≤ D) (hu : D ≤ (H:ℝ)^(δ/80:ℝ))
    (hm : M ≤ (H:ℝ)^10) (hn : N ≤ (H:ℝ)^10)
    (hS : freqBox S M) (hT : freqBox T N) (hR : 0 ≤ R)
    (hB : 0 ≤ B) (hb : ∀ m ∈ S, ‖b m‖ ≤ B) (hi : i ∈ shifts)
    (t : ℝ) (hc' : ∀ x ∈ Set.Icc (-8:ℝ) 8, ∀ n : ℕ, n ≤ 4 →
      ‖iteratedDeriv n (basis i t) x‖ ≤ A*(1+|t|)^4) :
    ‖packet r s L ε D S T F b i t‖ ≤
      A * C * Real.exp 60 * charge H L (δ/2) R D M N ((r*s:ℕ):ℝ) B (coeffSq S b) * decay t := by
  have hh : 0 < (H:ℝ) := (Real.exp_pos _).trans_le hH
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hd
  have hsc := scale_band hi hH hz hd hu
  let θ := R * (C/(1+|t|)^6)
  have hθ : 0 ≤ θ := by unfold θ; positivity
  have hf₀ (m : ℕ) (hm' : m ∈ S) (n : ℕ) (hn' : n ∈ T) :
      ‖b m * 𝓕 (F m n) t‖ ≤ ‖b m * (θ:ℂ)‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hθ]
    exact mul_le_mul_of_nonneg_left (hf m hm' n hn' t) (norm_nonneg _)
  have hb₀ (m : ℕ) (hm' : m ∈ S) : ‖b m * (θ:ℂ)‖ ≤ B * θ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hθ]
    exact mul_le_mul_of_nonneg_right (hb m hm') hθ
  have hgeo := h r s L hr hs hrs hL hLH hp hg ε he (scaled D i) M N hsc.1 hsc.2 hm hn
    S T hS hT (basis i t) (A*(1+|t|)^4) (basis_smooth i t) (basis_supp i t) (by positivity)
    hc' _ _ _ (mul_nonneg hB hθ) hf₀ hb₀
  rw [BB.Profile.scaled_coeff hθ] at hgeo
  unfold BB.Profile.packet
  simp_rw [← mul_assoc]
  refine hgeo.trans ?_
  have hD' : 0 < D * Real.sqrt ((H:ℝ)/L) := by positivity
  unfold MR.Spectrum.gain
  rw [show scaled D i * Real.sqrt ((H:ℝ)/L) =
    scaled (D * Real.sqrt ((H:ℝ)/L)) i by unfold scaled; ring]
  exact BB.Profile.charge_bound hh hi hD' hR hB hc ha t

theorem array_input_of_double (δ : ℝ) (hδ : 0 < δ)
    (hdouble : ∀ᶠ H : ℕ in atTop, MR.Spectrum.DoubleAt H (δ/2)) :
    ∀ᶠ H : ℕ in atTop, ArrayAt H δ := by
  obtain ⟨A,hA,h₁⟩ := basis_bound
  obtain ⟨C,hC,h₂⟩ := fourier_bound
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hl := (tendsto_rpow_atTop (show (0:ℝ) < δ/80 by positivity)).comp ht
  have hk := (tendsto_rpow_atTop (show (0:ℝ) < δ/2 by positivity)).comp ht
  filter_upwards [hdouble, ht.eventually_ge_atTop (Real.exp 60),
    hl.eventually_ge_atTop (Real.exp 60), hk.eventually_ge_atTop (BB.Profile.scaleCharge A C)]
    with H h hH hz hcost
  intro r s L hr hs hrs hL hLH hp hg ε he D M N hd hu hm hn S T hS hT F R hR hF b B hB hb
  have hh : 0 < (H:ℝ) := (Real.exp_pos _).trans_le hH
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hd
  rw [BB.Profile.packet_eq hr.pos hs.pos hD hF b ε L]
  refine le_trans (BB.Profile.sum_bound (A:=A) (C:=C)
    (Y:=charge H L (δ/2) R D M N ((r*s:ℕ):ℝ) B (coeffSq S b)) ?_)
      (BB.Profile.absorb (D := D * Real.sqrt ((H:ℝ)/L)) hh hR hB hcost)
  intro i hi t
  exact packet_bound hC hA (fun m h₀ n h₀' => h₂ (hF m h₀ n h₀')) h hH hz
    hr hs hrs hL hLH hp hg he hd hu hm hn hS hT hR hB hb hi t (h₁ i hi t)

end MR.Profile
end
