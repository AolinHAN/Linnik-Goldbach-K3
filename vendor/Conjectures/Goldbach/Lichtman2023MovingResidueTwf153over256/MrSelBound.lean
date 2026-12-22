import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSelDefs

/- Adapted from Goldbach-Proofs, Apache-2.0,
   PortWangSieveSbbSameBandPairLowerPremise.SelBound.
   The Selberg transfer uses the public BB.Spectrum.Sel.Data estimate. -/

open Finset Filter
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open BB.Spectrum hiding SingleAt DoubleAt double_of_single double_input single_input

noncomputable section
namespace MR.Spectrum

theorem double_of_single {H : ℕ} {δ : ℝ} (hH : 1 ≤ H)
    (hq : Sel.Budget (H^10) ((H:ℝ)^(δ/10:ℝ))) (h : SingleAt H (δ/2)) :
    DoubleAt H δ := by
  intro r s L hr hs hrs hL hLH hP hcop ε hε D U V hd hd' hu hv S T hS hT
    φ R hφ hsupp hR hdr a b B hB ha hb
  have hH' : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hp : 0 < (H:ℝ) := by linarith
  have h₀ : 0 < D := lt_of_lt_of_le (by positivity) hd
  have hpow : H ≤ H^10 := by simpa only [pow_one] using pow_le_pow_right₀ hH (by decide : 1 ≤ 10)
  have hsH : s ≤ H := by
    have hsP : s ≤ r*s := Nat.le_mul_of_pos_left _ hr.pos
    have hPH : (H:ℝ)^(1/2:ℝ) ≤ (H:ℝ) := Real.rpow_le_self_of_one_le hH' (by norm_num)
    exact hsP.trans (Nat.cast_le.mp (hP.trans hPH))
  let C := R * gain H L D * (H:ℝ)^(1/4 + δ/2:ℝ)
  let Q := (H:ℝ)^(δ/10:ℝ)
  have hg := gain_pos H L D
  have hc : 0 ≤ C := by unfold C; positivity
  have hdata : Sel.Data (H^10) r s L ε (logTest D φ) U V C Q := by
    refine ⟨hr.pos,hs.pos,hL,hcop,hε,logTest_zero h₀ hsupp,
      by exact_mod_cast hu,by exact_mod_cast hv,hc,by unfold Q; positivity,hq.tau,?_⟩
    intro s' L' hss hLL J Y hY c
    have hs' := hs.of_dvd_nat hss
    have hr' := hrs.coprime_dvd_right hss
    have hLd := Nat.pos_of_dvd_of_pos hLL hL
    have hLh := (Nat.le_of_dvd hL hLL).trans hLH
    have hdv := mul_dvd_mul_left r hss
    have hcop' := (hcop.coprime_dvd_left hLL).coprime_dvd_right hdv
    have hlev := (Nat.cast_le.mpr (Nat.le_of_dvd (hr.mul hs).pos hdv)).trans hP
    have hd'' : D ≤ (H:ℝ)^(δ/2/10:ℝ) := hd'.trans_eq (by congr 1; ring)
    refine (h r s' L' hr hs' hr' hLd hLh hlev hcop' ε hε D J hd hd'' Y hY φ R hφ
      hsupp hR hdr c).trans ?_
    unfold C
    have hg' := gain_mono (H := H) hLd (Nat.le_of_dvd hL hLL) h₀
    gcongr
  have cost := hq.cost hL hs.pos (hLH.trans hpow) (hsH.trans hpow)
  refine (hdata.transfer hS hT cost a hB hb ha).trans ?_
  have hsum : C * (8 * Real.sqrt Q * Q^3) ≤
      R * gain H L D * (H:ℝ)^(1/4+δ:ℝ) := by
    apply (mul_le_mul_of_nonneg_left (Sel.absorb hq) hc).trans_eq
    unfold C
    rw [mul_assoc _ ((H:ℝ)^(1/4+δ/2:ℝ)), ←Real.rpow_add hp]
    congr 2
    ring
  rw [Sel.size,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum (Real.sqrt_nonneg _))
    (by positivity)

theorem double_input_of_single (δ : ℝ) (hδ : 0 < δ)
    (hsingle : ∀ᶠ H : ℕ in atTop, SingleAt H (δ/2)) :
    ∀ᶠ H : ℕ in atTop, DoubleAt H δ := by
  filter_upwards [eventually_ge_atTop 1, Sel.budget_eventually δ hδ,
    hsingle] with H hH hq h
  exact double_of_single hH hq h

end MR.Spectrum
end
