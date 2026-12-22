import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSeparate
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MomentGood
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrPulseDefs

/-!
Adapted from Goldbach-Proofs, PortWangSieveSbbSameBandPairLowerPremise,
MomentPulse and MomentEnergy (Apache-2.0). Absolute convergence justifies
exchanging the complete frequency sum with a two-dimensional integral.
-/

open Goldbach.Dyadic2k.HighModulus MeasureTheory Filter Finset
open scoped FourierTransform SchwartzMap
noncomputable section
namespace MR.Rates

def pulseKernel (z : ℝ × ℝ) : ℝ := ((1+|z.1|)^2)⁻¹ * ((1+|z.2|)^2)⁻¹

theorem pulseKernel_integrable : Integrable pulseKernel :=
  BB.Rates.kernel_integrable.mul_prod BB.Rates.kernel_integrable

lemma modulation_le {D T c : ℝ} (h : 1 ≤ D) (hT : |T| ≤ D) (hc : |c| ≤ D)
    (z : ℝ × ℝ) : 1 + |T*z.1 + c*z.2| ≤ D * (1+|z.1|) * (1+|z.2|) := by
  have ha := abs_add_le (T*z.1) (c*z.2)
  rw [abs_mul,abs_mul] at ha
  calc
    _ ≤ D + (D*|z.1| + D*|z.2|) := by
      refine add_le_add h (ha.trans ?_)
      gcongr
    _ ≤ _ := by
      have hD : 0 ≤ D := zero_le_one.trans h
      linarith [show 0 ≤ D*|z.1| * |z.2| by positivity]

private theorem weighted_tsum {W : ℤ → ℝ × ℝ → ℂ}
    (hW : ∀ j, Integrable (W j)) {D : ℝ}
    (hb : ∀ j x, ‖W j x‖ ≤ (|(j:ℝ)|^2)⁻¹ * (D * pulseKernel x)) :
    Integrable (fun v => ∑' j, W j v) ∧
      (∑' j, ∫ v, W j v) = ∫ v, ∑' j, W j v := by
  let f := fun j : ℤ => (|(j:ℝ)|^2)⁻¹
  have hs : Summable f := by
    convert Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2) using 1
    ext j
    unfold f
    rw [Real.rpow_neg (abs_nonneg _)]
    norm_cast
  let g := fun x : ℝ × ℝ => D * pulseKernel x
  have hm : ∀ j, AEStronglyMeasurable (W j) := fun j => (hW j).1
  have hn v : Summable fun j => ‖W j v‖ :=
    (hs.mul_right (g v)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hb j v)
  have hi := (pulseKernel_integrable.const_mul D).const_mul (∑' j, f j)
  refine ⟨hi.mono' (.tsum hm) (Eventually.of_forall fun v => ?_),?_⟩
  · refine (norm_tsum_le_tsum_norm (hn v)).trans ?_
    exact ((hn v).tsum_le_tsum (fun j => hb j v) (hs.mul_right (g v))).trans_eq tsum_mul_right
  · refine (hasSum_integral_of_dominated_convergence (fun j v => f j * g v) hm
      (fun j => Eventually.of_forall (hb j)) (Eventually.of_forall fun v => hs.mul_right (g v))
      ?_ (Eventually.of_forall fun v => (hn v).of_norm.hasSum)).tsum_eq
    simp_rw [tsum_mul_right]
    exact hi

variable {l τ d B T c C : ℝ} {σ : ℤ} {a : ℝ × ℝ → ℂ}

private theorem pulse_integral (hd : d ∈ Set.Icc (1:ℝ) 2) (hB : 0 < B) (hT : 0 < T)
    (hC : 0 < C) (ha : ∀ z, ‖a z‖ ≤ C / ((1+|z.1|)^4 * (1+|z.2|)^4))
    (hi : ∀ j : ℤ, Integrable (fun z : ℝ × ℝ => a z *
      𝓕 (BB.Separate.test ((T*z.1+c*z.2)*d) : ℝ → ℂ) ((j:ℝ)/(B/T))))
    (w : ℤ → ℂ) (hw : ∀ j, ‖w j‖ = 1) :
    let F := fun j : ℤ => fun z : ℝ × ℝ =>
      if j = 0 then (0:ℂ) else a z *
        (𝓕 (BB.Separate.test ((T*z.1+c*z.2)*d) : ℝ → ℂ) ((j:ℝ)/(B/T)) * w j)
    Integrable (fun z => ∑' j, F j z) ∧
      (∑' j, ∫ z, F j z) = ∫ z, ∑' j, F j z := by
  obtain ⟨D,hD,g⟩ := BB.Separate.test_decay
  let Z := 1+|T|+|c|
  have hZ : 1 ≤ Z := by unfold Z; linarith [abs_nonneg T,abs_nonneg c]
  have hZt : |T| ≤ Z := by unfold Z; linarith [abs_nonneg c]
  have hZc : |c| ≤ Z := by unfold Z; linarith [abs_nonneg T]
  have hBT := div_pos hB hT
  intro F
  refine weighted_tsum (D:=C*D*Z^2*(B/T)^2) ?_ ?_
  · intro j
    by_cases hj : j = 0
    · simp [F,hj]
    simp only [F,ite_eq_right hj,← mul_assoc]
    exact (hi j).mul_const (w j)
  · intro j z
    by_cases hj : j = 0
    · rw [show F j z = 0 from ite_eq_left hj,norm_zero]
      unfold pulseKernel
      positivity
    have hp : 0 < |(j:ℝ)| := abs_pos.mpr (by exact_mod_cast hj)
    simp only [F,ite_eq_right hj]
    rw [norm_mul,norm_mul,hw,mul_one]
    refine (mul_le_mul (ha z) (g d hd.1 hd.2 (T*z.1+c*z.2) ((j:ℝ)/(B/T)))
      (norm_nonneg _) (by positivity)).trans ?_
    rw [abs_div,abs_of_pos hBT]
    have hmod := modulation_le hZ hZt hZc z
    have hdiv : D*(1+|T*z.1+c*z.2|)^2/(1+|(j:ℝ)|/(B/T))^2 ≤
        D*(Z*(1+|z.1|)*(1+|z.2|))^2/(|(j:ℝ)|/(B/T))^2 := by
      gcongr
      exact le_add_of_nonneg_left zero_le_one
    refine (mul_le_mul_of_nonneg_left hdiv
      (by positivity : 0 ≤ C / ((1+|z.1|)^4*(1+|z.2|)^4))).trans_eq ?_
    unfold pulseKernel
    field_simp

open Separate (amp coeff)

theorem pulse_transform {F : 𝓢(ℝ, ℂ)} {o : Option Bool}
    (hF : Separate.Form F o σ τ T) (hσ : σ = 1 ∨ σ = -1)
    (hs : ∀ z : ℝ, F (τ - (σ:ℝ)*l*T*d*z) ≠ 0 →
        z ∈ Set.Icc (-10^8 : ℝ) (-1/64000))
    (hl : l ∈ Set.Icc (1/4:ℝ) 16) (hd : d ∈ Set.Icc (1:ℝ) 2)
    (hB : 0 < B) (hT : 0 < T) (w : ℤ → ℂ) (hw : ∀ j, ‖w j‖ = 1) :
    let W := fun z : ℝ × ℝ => amp o σ l τ z * (∑' j : ℤ, if j = 0 then 0 else
      𝓕 (BB.Separate.test ((T*z.1+coeff o*z.2)*d) : ℝ → ℂ) ((j:ℝ)/(B/T)) * w j)
    Integrable W ∧
      (∑' j : ℤ, if j = 0 then 0 else
        (((B*l*d : ℝ)⁻¹ : ℝ) : ℂ) * 𝓕 (F : ℝ → ℂ) (((-σ*j:ℤ):ℝ)/(B*l*d)) *
          (w j * crossCuspExp (((-σ*j:ℤ):ℝ)*τ/(B*l*d)))) =
      ((T/B : ℝ) : ℂ) * ∫ z, W z := by
  intro W
  obtain ⟨C,hC,ha⟩ := Separate.amp_decay 4
  have hl' : 0 < l := by linarith [hl.1]
  have h := pulse_integral hd hB hT hC (ha o σ hσ l hl τ)
    (Separate.separate_integrable o hσ hl' τ d B T) w hw
  let A := fun j : ℤ => fun z : ℝ × ℝ =>
    if j = 0 then (0:ℂ) else amp o σ l τ z *
      (𝓕 (BB.Separate.test ((T*z.1+coeff o*z.2)*d) : ℝ → ℂ) ((j:ℝ)/(B/T)) * w j)
  have hf : W = fun z => ∑' j, A j z := by
    funext z
    unfold W
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    by_cases hj : j = 0 <;> simp [hj,A]
  rw [hf]
  refine ⟨h.1,?_⟩
  have he : (∑' j, ∫ z, A j z) = ∫ z, ∑' j, A j z := h.2
  rw [← he,← tsum_mul_left]
  refine tsum_congr fun j => ?_
  by_cases hj : j = 0
  · simp [A,hj]
  simp only [A,ite_eq_right hj]
  rw [mul_comm (w j),← mul_assoc,
    Separate.separate hF hσ hs hl' (zero_lt_one.trans_le hd.1) hB hT j]
  simp only [← mul_assoc,integral_mul_const]

lemma integrate_entries {ι κ : Type} (S : Finset ι) (P : Finset κ) (B : ℂ)
    (e : ι → κ → ℂ) (a : ι → ℂ) (b : κ → ℂ)
    (f : ι → ℝ × ℝ → ℂ) (g : ι → κ → ℝ × ℝ → ℂ)
    (h : ∀ z ∈ S, ∀ d ∈ P, Integrable (fun v => f z v * g z d v) ∧
      e z d = B * ∫ v, f z v * g z d v) :
    (∑ z ∈ S, a z * ∑ d ∈ P, b d * e z d) =
      B * ∫ v, ∑ z ∈ S, a z * f z v * ∑ d ∈ P, b d * g z d v := by
  let F := fun (z : ι) (d : κ) v => a z * b d * (f z v * g z d v)
  have hF (z) (hz : z ∈ S) (d) (hd : d ∈ P) : Integrable (F z d) :=
    (h z hz d hd).1.const_mul _
  have hh (z : ι) (v : ℝ × ℝ) :
      a z * f z v * (∑ d ∈ P, b d * g z d v) = ∑ d ∈ P, F z d v := by
    rw [mul_sum]
    refine sum_congr rfl fun d _ => ?_
    unfold F
    ring
  simp_rw [hh]
  rw [integral_finsetSum S (f := fun z v => ∑ d ∈ P, F z d v)
    (fun z hz => integrable_finsetSum P (hF z hz)), mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [integral_finsetSum P (hF z hz), mul_sum, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  unfold F
  rw [(h z hz d hd).2, integral_const_mul]
  ring

end MR.Rates
end
