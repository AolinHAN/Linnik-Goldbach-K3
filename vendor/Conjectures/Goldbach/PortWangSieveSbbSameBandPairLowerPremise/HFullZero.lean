import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SecondCore
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.FirstPoisson
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.Lattice

/- HFullDefs -/
section

/-! All frequencies, including the zero frequency in each factor. -/
open scoped FourierTransform SchwartzMap
noncomputable section
namespace BB.First
open BB.Second

def hFull (G : 𝓢(ℝ,ℂ)) (B : ℝ) (n : ℤ) (c : ℕ) [NeZero c] (x : (ZMod c)ˣ) (d : ℕ) : ℂ :=
  ∑' h : ℤ, 𝓕 (G : ℝ → ℂ) ((h:ℝ)/B) * phase c (n*h) ((x.val.val:ℤ) * d)

def hBoth (G₁ G₂ : 𝓢(ℝ,ℂ)) (B : ℝ) (n m : ℤ) (c d d' : ℕ) : ℂ :=
  if hc : c ≠ 0 then
    letI : NeZero c := ⟨hc⟩
    ∑ x : (ZMod c)ˣ, ZMod.stdAddChar ((m:ZMod c)*(x:ZMod c)) *
      hFull G₁ B n c x d * star (hFull G₂ B n c x d')
  else 0

end BB.First
end

end

/- HFullZero -/
section

/-! Restoring the missing zero frequency in one factor. -/

open Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap
noncomputable section
namespace BB.First
open BB.Second

theorem hFull_summable (G : 𝓢(ℝ,ℂ)) {B : ℝ} (hB : 0 < B) (n : ℤ) (c : ℕ) [NeZero c]
    (x : (ZMod c)ˣ) (d : ℕ) :
    Summable (fun h : ℤ => 𝓕 (G : ℝ → ℂ) ((h:ℝ)/B) * phase c (n*h) ((x.val.val:ℤ) * d)) := by
  have hscaled := (summable_schwartz_fourier_scaled G hB).mul_left (B:ℂ)
  simp only [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hB.ne', Complex.ofReal_one,
    one_mul] at hscaled
  apply Summable.of_norm_bounded hscaled.norm
  intro h
  have hu (z : ZMod c) : ‖ZMod.stdAddChar z‖ = 1 := (ZMod.toCircle _).norm_coe
  simp [phase_eq, hu]

theorem hFull_eq (G : 𝓢(ℝ,ℂ)) {B : ℝ} (hB : 0 < B) (n : ℤ) (c : ℕ) [NeZero c]
    (x : (ZMod c)ˣ) (d : ℕ) :
    hFull G B n c x d = hSum G B n c x d + 𝓕 (G : ℝ → ℂ) 0 := by
  let F (h : ℤ) := 𝓕 (G : ℝ → ℂ) ((h:ℝ)/B) * phase c (n*h) ((x.val.val:ℤ)*d)
  let z (h : ℤ) := if h = 0 then 𝓕 (G : ℝ → ℂ) 0 else 0
  have hs : Summable z := summable_of_ne_finset_zero (s := {0}) (by simp [z]; tauto)
  have ht : (∑' h : ℤ, z h) = 𝓕 (G : ℝ → ℂ) 0 := by
    rw [tsum_eq_sum (s := {0}) (by simp [z]; tauto)]
    simp [z]
  have hz : F 0 = 𝓕 (G : ℝ → ℂ) 0 := by simp [F, phase_eq]
  have he : hSum G B n c x d = ∑' h : ℤ, (F h - z h) := by
    unfold hSum
    refine tsum_congr fun h => ?_
    by_cases hh : h = 0
    · simp only [hh, z, hz, ite_true, sub_self]
    · simp [F,z,hh]
  have hf : Summable F := hFull_summable G hB n c x d
  rw [he, hf.tsum_sub hs, ht, sub_add_cancel]
  rfl

end BB.First
end

end
