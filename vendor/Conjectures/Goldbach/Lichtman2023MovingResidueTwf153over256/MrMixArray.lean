import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSelDefs
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MixRange

/-!
Adapted from Goldbach-Proofs, Apache-2.0,
PortWangSieveSbbSameBandPairLowerPremise.MixRange (MixArray).
The weighted array estimate retains the correction for the actual left frequency.
-/

noncomputable section
namespace MR.First
open Finset BB.First BB.Second BB.Spectrum BB.Profile
open Goldbach.Dyadic2k.HighModulus.BilateralLocal

open private BB.First.mix_regular BB.First.mix_card from
  Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MixRange

variable {C K H F Y d s L m n : ℕ} {t τ σ : ℤ} {M N δ R Z : ℝ} {S T : Finset ℕ}

lemma weighted_array (hkl : MixKloId) (hreg : MixRegular R) (hR : 0 ≤ R)
    (hsp : MR.Profile.ArrayAt H δ) (hC : 0 < C) (hK : 0 < K)
    (hd : Odd d) (hs : Odd s) (hds : d.Coprime s)
    (hL : 0 < L) (hLH : L ≤ H) (hp : ((d*s:ℕ):ℝ) ≤ (H:ℝ)^(1/2:ℝ))
    (hc : L.Coprime (d*s)) (ht : |t| = 1) (hτ : |τ| = 1) (hσ : |σ| = 1)
    (hD : (H:ℝ)^(-(9:ℝ)) ≤ mixD L C d M N)
    (hD' : mixD L C d M N ≤ (H:ℝ)^(δ/80:ℝ))
    (hM : M ≤ (H:ℝ)^10) (hN : N ≤ (H:ℝ)^10) (hS : freqBox S M) (hT : freqBox T N)
    (a : ℕ → ℂ) (ha : ∀ n ∈ T, ‖a n‖ ≤ Z) (hZ : 0 ≤ Z) :
    ‖∑ m ∈ S, ∑ n ∈ T, a n * mixLine C K d s (τ*m) ((L:ℤ)*t*σ*n)‖ ≤
      Z * R * (H:ℝ)^(1/4+δ:ℝ) * (Real.sqrt d *
        (MR.Spectrum.gain H L (mixD L C d M N) * Real.sqrt (M*N/((d:ℝ)*s)) *
          (1 + Real.sqrt (N/((d:ℝ)*s)) * Real.sqrt (2*M)))) := by
  have hm : 0 < M := by linarith [hS.1]
  have hn : 0 < N := by linarith [hT.1]
  have heps : |τ*(t*σ)| = 1 := by rw [abs_mul,abs_mul,hτ,ht,hσ,mul_one,mul_one]
  let G := mixTest K τ M N a
  have he : scaleD d s L M N ((C:ℝ)/s) = mixD L C d M N := by
    have hh := hs.pos
    rw [scaleD,mixD,mul_div_cancel₀ _ (by positivity)]
  have hi : (∑ m ∈ S, ∑ n ∈ T, a n * mixLine C K d s (τ*m) ((L:ℤ)*t*σ*n)) =
      (Real.sqrt d:ℂ) * ∑ m ∈ S, ∑ n ∈ T, (1:ℂ) *
        geom d s (τ*(t*σ)) (logTest (mixD L C d M N) (G m n)) m (L*n) := by
    simp only [mul_sum,one_mul]
    refine sum_congr rfl fun m h₁ => sum_congr rfl fun n h₂ => ?_
    rw [← he]
    exact mix_geom hkl hC hK hd.pos hs.pos hL
      (by exact_mod_cast hm.trans (hS.2 m h₁).1) (by exact_mod_cast hn.trans (hT.2 n h₂).1)
      hm hn hτ t σ a
  have h := hsp d s L hd hs hds hL hLH hp hc _ heps _ M N hD hD' hM hN S T hS hT
    G _ (mul_nonneg hZ hR) (fun _ h₁ _ h₂ => BB.First.mix_regular hreg hS hT ha hZ _ _ h₁ h₂)
    (fun _ => 1) 1 one_pos.le (by simp)
  rw [hi,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans ?_
  rw [Nat.cast_mul]
  refine le_trans (b:=Real.sqrt d * (Z * R * MR.Spectrum.gain H L (mixD L C d M N) *
    (H:ℝ)^(1/4+δ:ℝ) * Real.sqrt (M*N/((d:ℝ)*s)) *
    (1 + Real.sqrt (N/((d:ℝ)*s)) * Real.sqrt (2*M)))) ?_ (by exact le_of_eq (by ring))
  have hg := MR.Spectrum.gain_pos H L (mixD L C d M N)
  gcongr
  exact BB.First.mix_card hS

end MR.First
end
