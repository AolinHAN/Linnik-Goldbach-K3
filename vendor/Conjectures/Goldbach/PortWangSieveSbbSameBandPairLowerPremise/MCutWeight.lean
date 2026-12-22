import Mathlib
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.Separate

/- MCutTail -/
section

/-! Absolute convergence and a uniform two-sided frequency truncation. -/

open Finset
noncomputable section
namespace BB.First

theorem summable_inv_sq : Summable (fun m : ℤ => (|(m : ℝ)| ^ 2)⁻¹) := by
  convert Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2) using 1
  ext m
  rw [Real.rpow_neg (abs_nonneg _), Real.rpow_two]

theorem truncate_tsum :
    ∃ C : ℝ, 0 < C ∧ ∀ (a M : ℕ) (t R B : ℝ) (f : ℤ → ℂ),
      0 < t → 0 < R → R ≤ M*t → 0 ≤ B →
      (∀ m : ℤ, m ≠ 0 → ‖f m‖ * |(m:ℝ)*t|^(a+2) ≤ B) →
      Summable f ∧ ‖(∑' m, f m) - ∑ m ∈ Icc (-(M:ℤ)) M, f m‖ ≤ C*B*(1/t)^2/R^a := by
  let W := fun m : ℤ => (|(m : ℝ)| ^ 2)⁻¹
  have hw (m : ℤ) : 0 ≤ W m := by unfold W; positivity
  have hw' : Summable W := summable_inv_sq
  refine ⟨1 + ∑' m, W m, by have : 0 ≤ ∑' m, W m := tsum_nonneg hw; positivity, ?_⟩
  intro a M t R B f ht hR hM hB hf
  let S := Icc (-(M:ℤ)) (M:ℤ)
  let head := fun m : ℤ => if m ∈ S then f m else 0
  have hhead : Summable head := summable_of_ne_finset_zero
    (s := S) (fun m hm => ite_eq_right hm)
  have hsum : ∑' m, head m = ∑ m ∈ S, f m := by
    rw [tsum_eq_sum (s := S) (fun m hm => ite_eq_right hm)]
    exact sum_congr rfl fun m hm => ite_eq_left hm
  let L := B * (1/t)^2 / R^a
  have hL : 0 ≤ L := by unfold L; positivity
  have hb (m : ℤ) : ‖f m - head m‖ ≤ W m * L := by
    by_cases hm : m ∈ S
    · rw [show head m = f m from ite_eq_left hm, sub_self, norm_zero]
      exact mul_nonneg (hw m) hL
    rw [show head m = 0 from ite_eq_right hm, sub_zero]
    have hi : (M : ℤ) < |m| := lt_of_not_ge (fun h =>
      hm (mem_Icc.mpr (abs_le.mp h)))
    have hm0 : m ≠ 0 := by intro h; simp [h] at hi; omega
    have habs : 0 < |(m : ℝ)| := abs_pos.mpr (by exact_mod_cast hm0)
    have hr : R ≤ |(m : ℝ)| * t := hM.trans <| mul_le_mul_of_nonneg_right
      (by exact_mod_cast hi.le) ht.le
    have hh := hf m hm0
    rw [abs_mul, abs_of_pos ht, pow_add] at hh
    have hh' : ‖f m‖ * (R^a * (|(m:ℝ)| * t)^2) ≤ B := by
      refine le_trans ?_ hh
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hr _) (sq_nonneg _)) (norm_nonneg _)
    refine ((le_div_iff₀ (by positivity)).mpr hh').trans_eq ?_
    dsimp [W, L]
    field_simp
  have htail := (hw'.mul_right L).of_nonneg_of_le (fun _ => norm_nonneg _) hb
  have hs : Summable f := by
    simpa only [sub_add_cancel] using htail.of_norm.add hhead
  refine ⟨hs, ?_⟩
  change ‖(∑' m, f m) - ∑ m ∈ S, f m‖ ≤ _
  rw [← hsum, ← hs.tsum_sub hhead]
  refine (norm_tsum_le_tsum_norm htail).trans ?_
  refine (htail.tsum_le_tsum hb (hw'.mul_right L)).trans ?_
  rw [tsum_mul_right]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hL).trans_eq
    (by unfold L; ring)

end BB.First
end

end

/- MCutWeight -/
section

/-! Rapid decay for an arbitrary Schwartz function and the modulated window.
The comparison of translated arguments is the one in BB.Separate.test_decay. -/

open scoped SchwartzMap FourierTransform
noncomputable section
namespace BB.First

theorem schwartz_decay (G : 𝓢(ℝ,ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ‖𝓕 (G : ℝ → ℂ) x‖ * (1+|x|)^k ≤ C := by
  obtain ⟨C,hC,h⟩ := Separate.weight_bound G k
  refine ⟨C,hC,fun x => (le_div_iff₀ (by positivity : 0 < (1+|x|)^k)).mp ?_⟩
  simpa using h 1 (by norm_num) x

theorem test_decay (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ v w : ℝ, 1 ≤ w → w ≤ 2 → ∀ x : ℝ,
    ‖𝓕 (Separate.test (v*w) : ℝ → ℂ) x‖ * (1+|x|)^k ≤ C*(1+|v|)^k := by
  obtain ⟨C,hC,h⟩ := schwartz_decay Separate.ψ k
  refine ⟨C*2^k, by positivity, ?_⟩
  intro v w hw hw' x
  have h₁ : 1 + |x| ≤ 2 * (1 + |v|) * (1 + |x-v*w|) := by
    have ha := abs_add_le (x-v*w) (v*w)
    rw [sub_add_cancel, abs_mul, abs_of_pos (by linarith : 0 < w)] at ha
    nlinarith [abs_nonneg v, abs_nonneg (x-v*w)]
  rw [Separate.test_fourier]
  calc
    _ ≤ ‖𝓕 (Separate.ψ : ℝ → ℂ) (x-v*w)‖ * (2 * (1 + |v|) * (1 + |x-v*w|))^k := by gcongr
    _ = ‖𝓕 (Separate.ψ : ℝ → ℂ) (x-v*w)‖ * (1 + |x-v*w|)^k * 2^k * (1 + |v|)^k := by
      rw [mul_pow, mul_pow]
      ring
    _ ≤ _ := by gcongr; exact h _

theorem test_l1 : ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, 1 ≤ w → w ≤ 2 → ∀ v B : ℝ, 0 < B →
    Summable (fun h : ℤ => ‖𝓕 (Separate.test (v*w) : ℝ → ℂ) ((h:ℝ)/B)‖) ∧
    (∑' h : ℤ, ‖𝓕 (Separate.test (v*w) : ℝ → ℂ) ((h:ℝ)/B)‖) ≤ C*(1+|v|)^2*(1+B)^2 := by
  let W := fun m : ℤ => (if m = 0 then (1:ℝ) else 0) + (|(m : ℝ)|^2)⁻¹
  have hw (m : ℤ) : 0 ≤ W m := by unfold W; split <;> positivity
  have hw' : Summable W :=
    (summable_of_ne_finset_zero (s := {0}) (f := fun m : ℤ => if m = 0 then (1:ℝ) else 0)
      (by simp)).add summable_inv_sq
  have hwp : 0 < 1 + ∑' m, W m := add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg hw)
  obtain ⟨C,hC,h⟩ := Separate.test_decay
  refine ⟨(1+∑' m, W m)*C, by positivity, ?_⟩
  intro w h₁ h₂ v B hB
  let L := C*(1+|v|)^2*(1+B)^2
  have hL : 0 ≤ L := by unfold L; positivity
  have hb (m : ℤ) : ‖𝓕 (Separate.test (v*w) : ℝ → ℂ) ((m:ℝ)/B)‖ ≤ W m * L := by
    refine (h w h₁ h₂ v ((m:ℝ)/B)).trans ?_
    by_cases hm : m = 0
    · simp only [hm, Int.cast_zero, zero_div, abs_zero, add_zero, one_pow, div_one, W,
        ite_true, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        inv_zero, one_mul, L]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
    have hp : 0 < |(m:ℝ)| := abs_pos.mpr (by exact_mod_cast hm)
    rw [abs_div,abs_of_pos hB]
    refine le_trans (div_le_div_of_nonneg_left (by positivity)
      (by positivity : 0 < (|(m:ℝ)|/B)^2)
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) 2)) ?_
    dsimp [W,L]
    rw [ite_eq_right hm, zero_add,
      show C * (1 + |v|)^2 / (|(m:ℝ)| / B)^2 =
        (|(m : ℝ)|^2)⁻¹ * (C*(1+|v|)^2 * B^2) by field_simp]
    gcongr
    linarith
  have hs := (hw'.mul_right L).of_nonneg_of_le (fun _ => norm_nonneg _) hb
  refine ⟨hs, (hs.tsum_le_tsum hb (hw'.mul_right L)).trans ?_⟩
  rw [tsum_mul_right]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hL).trans_eq
    (by unfold L; ring)

end BB.First
end

end
