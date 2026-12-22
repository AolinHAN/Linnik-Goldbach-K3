import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSpecPrice

/-!
The two mixed terms are paired with their respective zero-frequency
coefficients before using the triangle inequality.
Adapted from PairScalar in PortWangSieveSbbSameBandPairLowerPremise
(Goldbach-Proofs, Apache-2.0).
-/

open Goldbach.Dyadic2k.HighModulus
noncomputable section
namespace MR.First

private theorem combine_scaled {P Z A V W D α β : ℂ} {T Y R : ℝ} (hY : 0 ≤ Y)
    (hP : T^2 * ‖P - (Z+(Y:ℂ)*(A-star β*V-α*star W-D))‖ ≤ Y*R)
    (hZ : T^2 * ‖Z‖ ≤ Y*R) (hA : T^2 * ‖A‖ ≤ R)
    (hV : T^2 * (‖β‖ * ‖V‖) ≤ R)
    (hW : T^2 * (‖α‖ * ‖W‖) ≤ R)
    (hD : T^2 * ‖D‖ ≤ R) :
    T^2 * ‖P‖ ≤ 6 * Y * R := by
  have ht := sq_nonneg T
  have h₁ : T^2 * ‖A-star β*V-α*star W-D‖ ≤ R+R+R+R := by
    have h₁ := (norm_sub_le (A-star β*V-α*star W) D).trans (add_le_add
      ((norm_sub_le ..).trans (add_le_add (norm_sub_le ..) le_rfl)) le_rfl)
    rw [norm_mul (star β),norm_mul α,norm_star,norm_star] at h₁
    refine (mul_le_mul_of_nonneg_left h₁ ht).trans ?_
    simp only [mul_add]
    exact add_le_add (add_le_add (add_le_add hA hV) hW) hD
  let B := Z+(Y:ℂ)*(A-star β*V-α*star W-D)
  have hB : T^2 * ‖B‖ ≤ Y*R + Y*(R+R+R+R) := by
    refine (mul_le_mul_of_nonneg_left (norm_add_le ..) ht).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hY,mul_add,
      mul_left_comm (T^2) Y]
    exact add_le_add hZ (mul_le_mul_of_nonneg_left h₁ hY)
  calc
    _ ≤ T^2 * (‖P - B‖ + ‖B‖) := by
      apply mul_le_mul_of_nonneg_left _ ht
      simpa only [sub_add_cancel] using norm_add_le (P-B) B
    _ ≤ Y*R + (Y*R + Y*(R+R+R+R)) := by rw [mul_add]; exact add_le_add hP hB
    _ = _ := by ring

theorem Price.close_pair {H X F C K γ : ℕ} [hH : R6Large H] {B U T : ℝ}
    {P Z A V W D α β : ℂ} {v : ℝ}
    (hp : Price H X F C K γ B U T) (hu : 1 ≤ U)
    (hP : ‖P-(Z+((C:ℂ)/K)*(A-star β*V-α*star W-D))‖ ≤
      (1+|U*v|)^4 * (X:ℝ)^(-(10:ℝ)))
    (hZ : ‖Z‖ ≤ (1+|v|)^6 * (X:ℝ)^(1/100000:ℝ) * ((C:ℝ)/K) *
      F * ((C:ℝ)*(U*B)*γ/K+(U*B)^2))
    (hA : ‖A‖ ≤ (X:ℝ)^(1/4+7/100000:ℝ)*Real.sqrt U*F*K*Real.sqrt B*Real.sqrt γ)
    (hV : ‖β‖*‖V‖ ≤ (X:ℝ)^(1/4+4/100000:ℝ)*Real.sqrt K*F*B)
    (hW : ‖α‖*‖W‖ ≤ (X:ℝ)^(1/4+4/100000:ℝ)*Real.sqrt K*F*B)
    (hD : ‖D‖ ≤ (X:ℝ)^(1/10^8:ℝ)*F*K) :
    T^2 * ‖P‖ ≤ (1+|v|)^6 * (H:ℝ)^(-(1/50000:ℝ)) * ((C:ℝ)/K) * C * γ := by
  let R := (H:ℝ)^(-(3/100000:ℝ))*C*γ
  have hr : 0 ≤ R := by unfold R; positivity
  have hx : 1 ≤ 1+|v| := le_add_of_nonneg_right (abs_nonneg _)
  have hr' : R ≤ (1+|v|)^6*R := le_mul_of_one_le_left hr (one_le_pow₀ hx)
  have ht := sq_nonneg T
  have hy : 0 ≤ (C:ℝ)/K := by positivity
  have h₀ : 6*((C:ℝ)/K)*((1+|v|)^6 * R) ≤
      (1+|v|)^6 * (H:ℝ)^(-(1/50000:ℝ)) * ((C:ℝ)/K) * C * γ := by
    have h₆ : (6:ℝ) ≤ (H:ℝ)^(1/100000:ℝ) :=
      (show (6:ℝ) ≤ 64 by norm_num).trans (hH.small.trans (r6_mono (by norm_num [r6ι])))
    rw [show -(1/50000:ℝ) = 1/100000 + -(3/100000) by norm_num, Real.rpow_add r6_pos]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₆ hy)
      (by positivity : 0 ≤ (1+|v|)^6*R)).trans_eq ?_
    unfold R
    ring
  refine le_trans (combine_scaled (P:=P) (Z:=Z) (A:=A) (V:=V) (W:=W)
    (D:=D) (α:=α) (β:=β) hy ?_ ?_ ?_ ?_ ?_ ?_) h₀
  · push_cast
    have hu₀ := zero_lt_one.trans_le hu
    have h₁ : (1+|U*v|)^4 ≤ U^4*(1+|v|)^6 := by
      have hx' : 1+|U*v| ≤ U*(1+|v|) := by
        rw [abs_mul,abs_of_pos hu₀,mul_add,mul_one]
        exact add_le_add hu le_rfl
      refine (pow_le_pow_left₀ (by positivity) hx' 4).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide)) (by positivity)
    calc
      _ ≤ T^2*((U^4*(1+|v|)^6)*(X:ℝ)^(-(10:ℝ))) :=
        mul_le_mul_of_nonneg_left (hP.trans
          (mul_le_mul_of_nonneg_right h₁ (by positivity))) ht
      _ = (1+|v|)^6 * (T^2*(U^4*(X:ℝ)^(-(10:ℝ)))) := by ring
      _ ≤ (1+|v|)^6 * ((C:ℝ)/K*R) := mul_le_mul_of_nonneg_left hp.tail (by positivity)
      _ = _ := by ring
  · refine (mul_le_mul_of_nonneg_left hZ ht).trans ?_
    rw [← mul_assoc ((C:ℝ)/K)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hp.zero (by positivity))
    ring
  · exact (mul_le_mul_of_nonneg_left hA ht).trans (hp.full.trans hr')
  · exact (mul_le_mul_of_nonneg_left hV ht).trans (hp.mixed.trans hr')
  · exact (mul_le_mul_of_nonneg_left hW ht).trans (hp.mixed.trans hr')
  · exact (mul_le_mul_of_nonneg_left hD ht).trans (hp.both.trans hr')

end MR.First
end
