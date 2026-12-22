import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrProfileArray
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrProfileBlockDefs
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrProfileReg
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSelAbel

/- Adapted from Goldbach-Proofs, PortWangSieveSbbSameBandPairLowerPremise,
   ProfileBlock.lean and ProfileArray.lean (Apache-2.0). The common modulation
   is removed before estimating any difference of the profile. -/
open Finset Filter BB BB.Second BB.Spectrum BB.Profile
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped SchwartzMap
noncomputable section
namespace MR.Profile

theorem block_input (w g : 𝓢(ℝ,ℂ)) (hw : Function.support (w : ℝ → ℂ) ⊆ Reg.band)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop, MR.Profile.BlockAt w g H δ C := by
  obtain ⟨C,hC,hreg⟩ := MR.Profile.profile_reg w g hw
  refine ⟨10^14*C,by positivity, ?_⟩
  filter_upwards [MR.Profile.array_input δ hδ] with H hH
  intro r s L J Ymax _ ε τ d σ M N U V p z Y T₀ Q Z κ μ ν S T I
    hr hs hrs hL hLH hP hcop hε hτ hd hσ hD hD' hM hN hS hT hY hmax hT₀ hJ hp hup _ hQ hZ hI hκ hμ
  let R := C * (1 + Q + Q)^7
  let ω := fun j : ℤ => crossCuspExp (-U * (j*T₀))
  have hω (j : ℤ) : ‖ω j‖ = 1 := by
    simp [ω, crossCuspExp, Complex.norm_exp]
  let F : ℕ → ℕ → ℕ × ℕ → ℤ → ℝ → ℂ := fun k n a j h =>
    profile w g (Separate.test 0) (Separate.test 0) p z
      (logRatio σ k n M N * Real.exp (-h)) (j*T₀) (κ k) (μ a) (ν a)
  have hF (k : ℕ) (hk : k ∈ S) (n : ℕ) (hn : n ∈ T) (a : ℕ × ℕ) (ha : a ∈ I n)
      (j : ℤ) (hj : j ∈ Icc (-(J:ℤ)) J) :
      Regular (F k n a j) R ∧
        (j < J → Regular (fun x => F k n a j x - F k n a (j+1) x) (R*T₀)) := by
    have ⟨ht,ht'⟩ := ratio_bounds hσ hS hT hk hn
    have hg := hreg p z (logRatio σ k n M N) 0 0 (κ k) (μ a) (ν a)
      (by linarith) ht ht' (hμ n hn a ha).2.2
    obtain ⟨hb,hb'⟩ := adjacent hT₀ hJ hg j hj
    have hle : C*(1+|(0:ℝ)|+|0|+|κ k|+|z*μ a|)^7 ≤ R := by
      dsimp only [R]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 7) hC.le
      rw [abs_zero]
      linarith [hκ k hk,(hμ n hn a ha).2.1]
    exact ⟨hb.mono hle,fun hlt => (hb' hlt).mono (mul_le_mul_of_nonneg_right hle hT₀)⟩
  have he : block w g r s L J Ymax ε τ d σ U V p z Y T₀ κ μ ν S T I =
      ∑ k ∈ S, ∑ n ∈ T, ∑ a ∈ I n,
        ∑ j ∈ (Icc (-(J:ℤ)) J).filter (fun j => r.Coprime j.natAbs),
          (ω j * phase r (τ*k) (d*j)) *
            geom r s ε (logTest (scaleD r s L M N Y) (F k n a j)) k (L*n) := by
    refine sum_congr rfl fun k hk => sum_congr rfl fun n hn => sum_congr rfl fun a _ =>
      sum_congr rfl fun j _ => ?_
    have hMp : 0 < M := by linarith [hS.1]
    have hNp : 0 < N := by linarith [hT.1]
    have hk' : 0 < k := by exact_mod_cast hMp.trans (hS.2 k hk).1
    have hn' : 0 < n := by exact_mod_cast hNp.trans (hT.2 n hn).1
    rw [mul_comm (ω j), mul_assoc (phase r (τ*k) (d*j))]
    refine congrArg (_ * ·) ?_
    unfold F
    rw [← profile_geom hr.pos hs.pos hL hk' hn' hMp hNp hY hmax hσ w g hw 0 0 p z
      (j*T₀) (κ k) (μ a) (ν a) hp ε, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [profile_remove _ _ U V _ _ _ _ _ _ _ hup, mul_assoc]
  rw [he, mul_assoc (10^14:ℝ) C]
  exact hH.abel ω hω hr hs hrs hL hLH hP hcop hε hτ hd hD hD' hM hN hS hT I F
    (show 0 ≤ R by unfold R; positivity) hZ hI hT₀ hJ hF

end MR.Profile
end
