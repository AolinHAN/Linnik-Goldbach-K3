import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSelDyadScale
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SelSlow
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrProfileBlock

/- Adapted from Goldbach-Proofs, SelDyadBound.lean (Apache-2.0). -/

/-! Uniform estimate for one positive dyadic pair, including the geometric
normalization and the cost of the factorization of the second frequency. -/

open Finset Filter
open scoped SchwartzMap
noncomputable section
namespace MR.Profile
open BB.Profile

private theorem growth {C E : ℝ} (hc : 0 < C) (he : 1 ≤ E)
    (hce : C*5^7 ≤ E) :
    C * (1 + 2*E^4 + 2*E^4)^7 * E ≤ E^50 := by
  have ht : 1 + 2*E^4 + 2*E^4 ≤ 5*E^4 := by
    have h4 : 1 ≤ E^4 := one_le_pow₀ he
    linarith only [h4]
  calc
    _ ≤ C * (5*E^4)^7 * E := by gcongr
    _ = C * 5^7 * E^29 := by ring
    _ ≤ E * E^29 := mul_le_mul_of_nonneg_right hce (by positivity)
    _ = E^30 := by ring
    _ ≤ _ := pow_le_pow_right₀ he (by decide)

private theorem combine {x A W D T Z Y E b F K B γ v : ℝ}
    (ha : 0 ≤ A) (hd : 0 ≤ D) (ht : 0 ≤ T) (hz : 0 ≤ Z) (hy : 0 ≤ Y)
    (hx : x ≤ W * D * T * Z * Y) (hw : W ≤ E^50)
    (h : A * (D * Z * Y) ≤ E^400 * b * F*K*B*γ/v) :
    A*x ≤ E^450 * T * b * F*K*B*γ/v := by
  apply (mul_le_mul_of_nonneg_left hx ha).trans
  calc
    _ = W * T * (A*(D*Z*Y)) := by ring
    _ ≤ E^50 * T * (E^400 * b * F*K*B*γ/v) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hw ht) h (by positivity) (by positivity)
    _ = _ := by ring

private theorem dyad_of_block {W g : 𝓢(ℝ,ℂ)} {H : ℕ} {δ C₀ E : ℝ}
    (h : BlockAt W g H δ C₀) (hc : 0 < C₀) (hce : C₀*5^7 ≤ E)
    (he : 10^20 ≤ E) (heδ : E^5 ≤ (H:ℝ)^(δ/80:ℝ))
    (htau : ∀ n : ℕ, n ≤ 4*(H^10)^2 → (n.divisors.card:ℝ) ≤ E) :
    DyadAt W g H δ E := by
  intro r s L j Ymax _ ε τ d σ K F B γ J e u v w C U₀ M N U V p z κ μ ν S T I
    t hε hτ hd hσ hp hup hz hM10 hN10 hS hT hM hN hκ hI
  have hm := WeakChenS1.Geo.freq_pos hS
  have hn := WeakChenS1.Geo.freq_pos hT
  have hD := t.scale_low hS.1 hT.1
  have hD' := (t.scale_high he hm hn hM hN).trans heδ
  have hX := t.dyad_scale he hm hn hM hN
  have hI' (n : ℕ) (hnT : n ∈ T) : ((I n).card:ℝ) ≤ E := by
    have hp' := WeakChenS1.Geo.freq_int_pos hT hnT
    have hn' : n ≤ 2*H^10 := WeakChenS1.Geo.freq_le hT (by exact_mod_cast hN10) hnT
    have hn'' : n ≤ 4*(H^10)^2 :=
      hn'.trans (Nat.mul_le_mul (by decide) (Nat.le_self_pow (by decide) _))
    exact (Nat.cast_le.mpr (fiber_card hp' _ (fun a ha => (hI n hnT a ha).1))).trans
      (htau _ hn'')
  have hE : 1 ≤ E := by linarith only [he]
  have hB := t.bp
  have hr := t.ro.pos
  have hu := t.up
  have hJ := t.div
  have hC := t.cp
  have hmu : 2*E ≤ 2*E^4 :=
    mul_le_mul_of_nonneg_left (le_self_pow₀ hE (by decide)) (by norm_num)
  have hz' : |z| ≤ 2*E^4 := hz.trans ((show E ≤ 2*E by linarith only [hE]).trans hmu)
  have hfreq (n : ℕ) (hnT : n ∈ T) (a : ℕ × ℕ) (ha : a ∈ I n) :
      |μ a| ≤ 2*E^4 ∧ |z*μ a| ≤ 2*E^4 ∧ |ν a| ≤ 100 := by
    obtain ⟨hμ,hν⟩ := (hI n hnT a ha).2
    refine ⟨hμ.trans hmu, ?_, hν⟩
    rw [abs_mul]
    calc
      _ ≤ E * (2*E) := mul_le_mul hz hμ (by positivity) (by positivity)
      _ = 2*E^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hE (by decide)) (by norm_num)
  have hblk := h (U:=U) (V:=V) (κ:=κ) (μ:=μ) (ν:=ν) (I:=I) (Q:=2*E^4) (Z:=E)
    t.ro t.so t.cop t.lp t.lH t.level t.lcop hε hτ hd hσ hD hD' hM10 hN10 hS hT
    (by positivity) t.y (by positivity) t.labels hp hup hz' (by positivity) (by positivity)
    hI' hκ hfreq
  have hep := t.ep
  exact combine (by positivity) (MR.Spectrum.gain_pos _ _ _).le (by positivity) (by positivity)
    (by positivity) hblk (growth hc hE hce) hX

theorem dyad_input (W g : 𝓢(ℝ,ℂ)) (hw : Function.support (W : ℝ → ℂ) ⊆ BB.Profile.Reg.band)
    (δ η : ℝ) (hη : 0 < η) (_hη' : 100*η ≤ 1) (hδ : 400*η ≤ δ) :
    ∀ᶠ H : ℕ in atTop, DyadAt W g H δ ((H:ℝ)^η) := by
  obtain ⟨C₀,hc,hbi⟩ := MR.Profile.block_input W g hw δ (by linarith)
  have ht : Tendsto (fun H : ℕ => (H:ℝ)^η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  filter_upwards [hbi, BB.Spectrum.Sel.budget_eventually (10*η) (by positivity),
    eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop (10^20)),
    ht.eventually (eventually_ge_atTop (C₀*5^7))] with H hb hτ hH he hec
  rw [show 10*η/10 = η by ring] at hτ
  have hH' : (1:ℝ) ≤ H := by exact_mod_cast hH
  have heδ : ((H:ℝ)^η)^5 ≤ (H:ℝ)^(δ/80:ℝ) := by
    rw [←Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    apply Real.rpow_le_rpow_of_exponent_le hH'
    push_cast
    linarith
  exact @dyad_of_block W g H δ C₀ ((H:ℝ)^η) hb hc hec he heδ hτ.tau

end MR.Profile
end
