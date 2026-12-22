import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSeparateIntegral
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSplitDefs

/-!
Separation of the retained signed windows. In the large residue case
the second inversion evaluates the fixed cutoff at -1, hence gives one.
The integer frequency on the original side is -σ times the new one.
Uses the Fourier weights of Goldbach-Proofs,
PortWangSieveSbbSameBandPairLowerPremise, Separate.lean, Apache-2.0.
-/

open MeasureTheory Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap
noncomputable section
namespace MR.Separate

def coeff : Option Bool → ℝ
  | none => 0
  | some _ => 1

private def extra : Option Bool → 𝓢(ℝ,ℂ)
  | none => BB.Separate.ψ
  | some top => MR.mask top

private def shift : Option Bool → ℝ
  | none => -1
  | some _ => 0

def amp (o : Option Bool) (σ : ℤ) (l τ : ℝ) (z : ℝ × ℝ) : ℂ :=
  weight BB.Move.G (-(σ:ℝ)*l) τ z.1 * weight (extra o) (-l) (shift o) z.2

theorem amp_decay (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (o : Option Bool) (σ : ℤ), (σ = 1 ∨ σ = -1) →
    ∀ l ∈ Set.Icc (1/4:ℝ) 16, ∀ (τ : ℝ) (z : ℝ × ℝ),
      ‖amp o σ l τ z‖ ≤ C / ((1 + |z.1|)^k * (1 + |z.2|)^k) := by
  obtain ⟨C,hC,h⟩ := weight_decay BB.Move.G k
  choose D hD g using fun o : Option Bool => weight_decay (extra o) k
  obtain ⟨E,hE⟩ := Finite.exists_le D
  have hep := lt_of_lt_of_le (hD none) (hE none)
  refine ⟨C*E, by positivity, ?_⟩
  intro o σ hσ l hl τ z
  have hlp : 0 < l := by linarith [hl.1]
  have h₁ : |-(σ:ℝ)*l| = l := by
    rcases hσ with rfl | rfl <;> simp [abs_of_pos hlp]
  have h₂ : |-l| = l := by rw [abs_neg,abs_of_pos hlp]
  rw [amp,norm_mul,← div_mul_div_comm]
  apply mul_le_mul (h _ (h₁.symm ▸ hl) τ z.1) _ (norm_nonneg _) (by positivity)
  exact (g o _ (h₂.symm ▸ hl) (shift o) z.2).trans
    (div_le_div_of_nonneg_right (hE o) (by positivity))

variable {l τ d B T : ℝ} {σ : ℤ} {o : Option Bool} {F : 𝓢(ℝ,ℂ)}

def Form (F : 𝓢(ℝ,ℂ)) (o : Option Bool) (σ : ℤ) (τ T : ℝ) : Prop :=
  match o with
  | none => F = BB.Move.G
  | some top => F = MR.wind τ T σ top

theorem form_layer (H M : ℕ) (x : Shell) (T : ℝ) (σ : ℤ) (top : Bool) (n : ℕ) :
    Form (layer H M x T σ top n) (if x.L ≤ 16*H then some top else none) σ (tau x M n) T := by
  unfold layer
  split <;> rfl

private theorem signed_ne (hσ : σ = 1 ∨ σ = -1) (hl : 0 < l) : -(σ:ℝ)*l ≠ 0 := by
  rcases hσ with rfl | rfl <;> simp [hl.ne']

theorem separate_integrable (o : Option Bool) (hσ : σ = 1 ∨ σ = -1)
    (hl : 0 < l) (τ d B T : ℝ) (j : ℤ) :
    Integrable (fun z : ℝ × ℝ => amp o σ l τ z *
      𝓕 (BB.Separate.test ((T*z.1 + coeff o*z.2)*d) : ℝ → ℂ) ((j:ℝ)/(B/T))) :=
  pair_integrable BB.Move.G (extra o) (signed_ne hσ hl) (neg_ne_zero.mpr hl.ne')
    τ (shift o) T (coeff o) d ((j:ℝ)/(B/T))

private theorem window (hF : Form F o σ τ T) (hσ : σ = 1 ∨ σ = -1) (hT : 0 < T)
    (l d z : ℝ) :
    BB.Move.G (-(σ:ℝ)*l*(T*d*z)+τ) * extra o (-l*(coeff o*d*z)+shift o) =
      F (τ - (σ:ℝ)*l*T*d*z) := by
  rw [show -(σ:ℝ)*l*(T*d*z)+τ = τ - (σ:ℝ)*l*T*d*z by ring]
  cases o with
  | none =>
    have hψ : BB.Separate.ψ (-1) = 1 :=
      BB.Separate.ψ_eq_one (by constructor <;> norm_num)
    change F = BB.Move.G at hF
    simp only [hF,extra,coeff,shift,zero_mul,mul_zero,zero_add,hψ,mul_one]
  | some top =>
    change F = MR.wind τ T σ top at hF
    rw [hF,wind_apply]
    simp only [extra,coeff,shift,one_mul,add_zero]
    congr 2
    rcases hσ with rfl | rfl <;> push_cast <;> field_simp <;> ring

private theorem window_integral (hF : Form F o σ τ T) (hσ : σ = 1 ∨ σ = -1)
    (hs : ∀ z : ℝ, F (τ - (σ:ℝ)*l*T*d*z) ≠ 0 →
        z ∈ Set.Icc (-10^8 : ℝ) (-1/64000))
    (hl : 0 < l) (hT : 0 < T) (ξ : ℝ) :
    (∫ z : ℝ × ℝ, amp o σ l τ z *
      𝓕 (BB.Separate.test ((T*z.1 + coeff o*z.2)*d) : ℝ → ℂ) ξ) =
    ∫ t : ℝ, F (-(σ:ℝ)*l*T*d*t+τ) * crossCuspExp (-ξ*t) := by
  unfold amp
  rw [pair_integral BB.Move.G (extra o) (signed_ne hσ hl) (neg_ne_zero.mpr hl.ne')]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [window hF hσ hT, show -(σ:ℝ)*l*T*d*t+τ = τ - (σ:ℝ)*l*T*d*t by ring]
  by_cases h : F (τ - (σ:ℝ)*l*T*d*t) = 0
  · rw [h,zero_mul]
  · rw [BB.Separate.ψ_eq_one (hs t h),mul_one]

theorem separate (hF : Form F o σ τ T) (hσ : σ = 1 ∨ σ = -1)
    (hs : ∀ z : ℝ, F (τ - (σ:ℝ)*l*T*d*z) ≠ 0 →
        z ∈ Set.Icc (-10^8 : ℝ) (-1/64000))
    (hl : 0 < l) (hd : 0 < d) (hB : 0 < B) (hT : 0 < T) (j : ℤ) :
    (((B*l*d : ℝ)⁻¹ : ℝ) : ℂ) * 𝓕 (F : ℝ → ℂ) (((-σ*j:ℤ):ℝ)/(B*l*d)) *
      crossCuspExp (((-σ*j:ℤ):ℝ)*τ/(B*l*d)) =
    ((T/B : ℝ) : ℂ) * ∫ z : ℝ × ℝ, amp o σ l τ z *
      𝓕 (BB.Separate.test ((T*z.1 + coeff o*z.2)*d) : ℝ → ℂ) ((j:ℝ)/(B/T)) := by
  have hq := mul_ne_zero (mul_ne_zero (signed_ne hσ hl) hT.ne') hd.ne'
  have hq' : |-(σ:ℝ)*l*T*d| = l*T*d := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hl, abs_of_pos hd, abs_of_pos hT]
    rcases hσ with rfl | rfl <;> simp
  have he : (j:ℝ)/(B/T)/(-(σ:ℝ)*l*T*d) = ((-σ*j:ℤ):ℝ)/(B*l*d) := by
    rcases hσ with rfl | rfl <;> push_cast <;> field_simp
  have he' : (j:ℝ)/(B/T)*τ/(-(σ:ℝ)*l*T*d) = ((-σ*j:ℤ):ℝ)*τ/(B*l*d) := by
    rw [mul_div_right_comm, he, mul_div_right_comm]
  rw [window_integral hF hσ hs hl hT, ← signed_shift _ hq, hq', he, he',
    ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul,
    show T/B*(l*T*d)⁻¹ = (B*l*d)⁻¹ by field_simp]

end MR.Separate
end
