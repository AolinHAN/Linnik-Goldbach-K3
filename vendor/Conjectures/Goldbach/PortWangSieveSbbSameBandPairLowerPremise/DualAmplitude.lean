import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.DualKernel
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SecondCore
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.Lattice
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.ProfileArrayDefs

/- DualCRTLine -/
section

open Finset Goldbach.Dyadic2k.HighModulus
noncomputable section
namespace BB.Second

theorem dual_line (r s b e C : ℕ) (j y n : ℤ) (W : ℕ → ℂ) :
    line r s b e C j y n W =
      ∑ c ∈ Icc 1 C, W c * dualCRTWeight r s b e j y n c := by
  simp only [line, dualCRTWeight, Int.natAbs_natCast, mul_ite, mul_zero]

theorem dual_line_tsum {r s b e C : ℕ} {j y n : ℤ} (W : ℤ → ℂ)
    (hW : ∀ c, c ∉ Icc (1:ℤ) C → W c = 0) :
    line r s b e C j y n (fun c => W c) =
      ∑' c : ℤ, W c * dualCRTWeight r s b e j y n c := by
  rw [dual_line, tsum_eq_sum (s := Icc (1:ℤ) C) (fun i hi => by rw [hW i hi, zero_mul])]
  refine sum_bij (fun c _ => (c:ℤ)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro c hc
    exact mem_Icc.mpr (by exact_mod_cast mem_Icc.mp hc)
  · intro u _ v _ h
    exact_mod_cast h
  · intro z hz
    rw [mem_Icc] at hz
    exact ⟨z.toNat, mem_Icc.mpr (by omega), by omega⟩

end BB.Second
end

end

/- DualWeight -/
section

/-! The actual completions. The second weight g is already a Fourier transform. -/

open Finset Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap ContDiff
noncomputable section

namespace BB.Second

def dualWeight (w g G₁ G₂ : ℝ → ℂ) (B C K : ℝ)
    (_f : ℕ) (m : ℤ) (c : ℕ) (Y Z : ℤ) : ℂ :=
  w (c/C) * g (m*C/(K*c)) * G₁ (B*Z/c) * star (G₂ (B*Y/c)) / (c:ℂ)

def amplitude (w g G₁ G₂ : ℝ → ℂ) (p z η ξ μ ν ζ : ℝ) : ℂ :=
  w ζ * g (μ/ζ) * G₁ (p*η/ζ-ξ) * star (G₂ (η/ζ)) *
    crossCuspExp (z*μ*ν/(ζ*η)) / (ζ:ℂ)

end BB.Second
end

end

/- DualAmplitude -/
section

open Finset Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap ContDiff
noncomputable section

namespace BB.Second


private theorem phase_product (x y : ℝ) :
    crossCuspExp (x+y) = crossCuspExp x * crossCuspExp y := by
  simp only [crossCuspExp, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem amplitude_fourier (w g G₁ G₂ : ℝ → ℂ) (p z η ξ κ μ ν : ℝ) :
    𝓕 (amplitude w g G₁ G₂ p z η ξ μ ν) (κ/|η|) =
      Profile.profile w g G₁ G₂ p z η ξ κ μ ν := by
  have h0 : crossCuspExp 0 = 1 := by simp [crossCuspExp]
  have hf (f : ℝ → ℂ) (x : ℝ) :
      𝓕 f x = ∫ t : ℝ, f t * crossCuspExp (-x*t) := by
    simpa [h0] using abl_moving_fourier_shift f (q := 1) zero_lt_one x 0
  rw [hf, Profile.profile]
  apply MeasureTheory.integral_congr_ae
  refine Filter.Eventually.of_forall fun ζ => ?_
  simp only [amplitude, sub_eq_add_neg, phase_product, neg_mul]
  rw [show -(κ/|η| * ζ) = -(κ*ζ/|η|) by ring]
  ring

variable (w g G₁ G₂ : 𝓢(ℝ, ℂ))
    (hw : Function.support (w : ℝ → ℂ) ⊆ Set.Icc (1/2:ℝ) 8)

include hw in
theorem amplitude_support (p z η ξ μ ν : ℝ) :
    Function.support (amplitude w g G₁ G₂ p z η ξ μ ν) ⊆ Set.Icc (1/2:ℝ) 8 := by
  intro t ht
  exact hw (fun h => ht (by simp [amplitude,h]))

include hw in
theorem amplitude_smooth (p z η ξ μ ν : ℝ) :
    ContDiff ℝ ∞ (amplitude w g G₁ G₂ p z η ξ μ ν) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x = 0
  · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (show x < (1/2:ℝ) by norm_num [hx])] with y hy
    by_contra hne
    exact hy.not_ge (amplitude_support w g G₁ G₂ hw p z η ξ μ ν hne).1
  unfold amplitude crossCuspExp

  have h₁ : ContDiffAt ℝ ∞ (fun ζ : ℝ => g (μ/ζ)) x :=
    (g.smooth ⊤).contDiffAt.comp x (contDiffAt_const.div contDiffAt_id hx)
  have h₂ : ContDiffAt ℝ ∞ (fun ζ : ℝ => G₁ (p*η/ζ-ξ)) x :=
    (G₁.smooth ⊤).contDiffAt.comp x ((contDiffAt_const.div contDiffAt_id hx).sub contDiffAt_const)
  have h₃ : ContDiffAt ℝ ∞ (fun ζ : ℝ => star (G₂ (η/ζ))) x :=
    Complex.conjCLE.contDiff.contDiffAt.comp x ((G₂.smooth ⊤).contDiffAt.comp x (contDiffAt_const.div contDiffAt_id hx))
  have h₄ : ContDiffAt ℝ ∞ (fun ζ : ℝ => z*μ*ν/(ζ*η)) x := by
    by_cases hη : η = 0
    · simp only [hη, mul_zero, div_zero]; exact contDiffAt_const
    exact contDiffAt_const.div (contDiffAt_id.mul contDiffAt_const) (mul_ne_zero hx hη)
  have h₅ : ContDiffAt ℝ ∞ (fun ζ : ℝ => crossCuspExp (z*μ*ν/(ζ*η))) x :=
    (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x h₄)).cexp
  simp only [div_eq_mul_inv, ← Complex.ofReal_inv]
  have h₆ : ContDiffAt ℝ ∞ (fun ζ : ℝ => ((ζ⁻¹:ℝ):ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_id.inv hx)
  exact (((((w.smooth ⊤).contDiffAt.mul h₁).mul h₂).mul h₃).mul h₅).mul h₆

end BB.Second
end

end
