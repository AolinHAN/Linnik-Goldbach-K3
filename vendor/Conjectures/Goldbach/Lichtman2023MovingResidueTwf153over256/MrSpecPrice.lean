import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSpecScale

/-!
Scalar comparisons for a window on either side of the moving residue.
Adapted from FirstPrice in PortWangSieveSbbSameBandPairLowerPremise
(Goldbach-Proofs, Apache-2.0). The factor T² is retained throughout.
-/

open Goldbach.Dyadic2k.HighModulus
noncomputable section
namespace MR.First

structure Price (H X F C K γ : ℕ) (b U T : ℝ) : Prop where
  zero : T^2 * ((X:ℝ)^(1/100000:ℝ)*F*((C:ℝ)*(U*b)*γ/K+(U*b)^2)) ≤
    (H:ℝ)^(-(3/100000:ℝ))*C*γ
  mixed : T^2 * ((X:ℝ)^(1/4+4/100000:ℝ)*Real.sqrt K*F*b) ≤
    (H:ℝ)^(-(3/100000:ℝ))*C*γ
  both : T^2 * ((X:ℝ)^(1/10^8:ℝ)*F*K) ≤ (H:ℝ)^(-(3/100000:ℝ))*C*γ
  full : T^2 * ((X:ℝ)^(1/4+7/100000:ℝ)*Real.sqrt U*F*K*Real.sqrt b*Real.sqrt γ) ≤
    (H:ℝ)^(-(3/100000:ℝ))*C*γ
  tail : T^2 * (U^4 * (X:ℝ)^(-(10:ℝ))) ≤
    (C:ℝ)/K*((H:ℝ)^(-(3/100000:ℝ))*C*γ)

variable {ε : ℝ} {H X L F C K γ : ℕ} {B T U : ℝ}
  [hH : R6Large H] (a : Window ε H X L T U) (p : Physical ε H F C K B)
include a p

private theorem small_terms {D δ : ℝ} (hg : 0 < γ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 7/100000)
    (h : D ≤ (C:ℝ)*B*γ/K + (K:ℝ)^2) :
    (X:ℝ)^δ * U^2 * F * D ≤ (H:ℝ)^(-(3/100000:ℝ))*C*γ := by
  have hk : (0:ℝ) < K := by exact_mod_cast p.kp
  have hγ : (1:ℝ) ≤ γ := by exact_mod_cast hg
  let cap := (H:ℝ)^(0.00014+0.60*ε:ℝ)
  have hc : 0 < cap := Real.rpow_pos_of_pos r6_pos _
  have hd : cap*F*((C:ℝ)*B*γ/K) ≤ (C:ℝ)*γ := by
    rw [← mul_div_assoc,div_le_iff₀ hk]
    calc
      _ = (cap*F*B) * ((C:ℝ)*γ) := by ring
      _ ≤ (K:ℝ) * ((C:ℝ)*γ) := mul_le_mul_of_nonneg_right p.diag (by positivity)
      _ = _ := by ring
  have hsq : cap*F*(K:ℝ)^2 ≤ (C:ℝ)*γ := by
    have hu : R6Up H ((K:ℝ)*Real.sqrt F) (0.24694-0.675*ε) := ⟨by positivity,p.dual⟩
    have ht := ((r6_exact H (0.00014+0.60*ε)).times (hu.power 2)).raise
      (b:=0.4998) (by norm_num; linarith only [a.epos])
    calc
      _ = cap*((K:ℝ)*Real.sqrt F)^2 := by
        rw [mul_pow,Real.sq_sqrt (by positivity)]
        ring
      _ ≤ C := ht.le.trans p.clo
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hγ
  have ht : (X:ℝ)^δ*U^2*2 ≤ (H:ℝ)^(-(3/100000:ℝ))*cap := by
    unfold cap
    rw [← Real.rpow_add r6_pos]
    have hx := a.xu_bound.realPower hδ
    have htwo := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
    refine (((hx.times (a.ub.power 2)).times htwo).raise ?_).le
    have hv : (1+0.30*ε)*δ ≤ (1+0.30*ε)*(7/100000) :=
      mul_le_mul_of_nonneg_left hδ' (by linarith only [a.epos])
    norm_num [r6ι]
    linarith only [hv,a.esmall]
  have hsum : cap*F*D ≤ 2*((C:ℝ)*γ) := by
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ cap*F)).trans ?_
    rw [mul_add, two_mul]
    exact add_le_add hd hsq
  apply le_of_mul_le_mul_left _ hc
  calc
    _ = (X:ℝ)^δ*U^2*(cap*F*D) := by ring
    _ ≤ (X:ℝ)^δ*U^2*(2*((C:ℝ)*γ)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (X:ℝ)^δ*U^2*2*((C:ℝ)*γ) := by ring
    _ ≤ (H:ℝ)^(-(3/100000:ℝ))*cap*((C:ℝ)*γ) :=
      mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by ring


private theorem root_term :
    T^2 * ((X:ℝ)^(1/4+7/100000:ℝ)*Real.sqrt U*F*K*Real.sqrt (B/T)) ≤
      (H:ℝ)^(-(3/100000:ℝ))*C := by
  have hu := a.up
  have ht := a.tp
  have hb := p.bp
  have htu := a.tu
  have hs : T^2 * (Real.sqrt U * Real.sqrt (B/T)) ≤ U^2 * Real.sqrt B := by
    have he : Real.sqrt B = Real.sqrt T * Real.sqrt (B/T) := by
      rw [← Real.sqrt_mul ht.le,mul_div_cancel₀ _ ht.ne']
    calc
      _ = T * Real.sqrt U * Real.sqrt T * Real.sqrt B := by
        rw [he]
        linear_combination -T * Real.sqrt U * Real.sqrt (B/T) * Real.sq_sqrt ht.le
      _ ≤ U * Real.sqrt U * Real.sqrt U * Real.sqrt B := by gcongr
      _ = _ := by rw [mul_assoc U,Real.mul_self_sqrt hu.le]; ring
  have hd : R6Up H ((K:ℝ)*Real.sqrt F) (0.24694-0.675*ε) := ⟨by positivity,p.dual⟩
  have he := a.xu_bound.realPower (by norm_num : (0:ℝ) ≤ 1/4+7/100000)
  have hmax := (((he.times (a.ub.power 2)).times hd).raise
    (b:= -(3/100000:ℝ)+0.4999) (by norm_num; linarith only [a.esmall])).le
  calc
    _ = (X:ℝ)^(1/4+7/100000:ℝ)*F*K*(T^2*(Real.sqrt U*Real.sqrt (B/T))) := by ring
    _ ≤ (X:ℝ)^(1/4+7/100000:ℝ)*F*K*(U^2*Real.sqrt B) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (X:ℝ)^(1/4+7/100000:ℝ)*U^2*((K:ℝ)*Real.sqrt F)*Real.sqrt ((F:ℝ)*B) := by
      rw [Real.sqrt_mul (by positivity)]
      linear_combination -((X:ℝ)^(1/4+7/100000:ℝ))*U^2*K*Real.sqrt B *
        Real.sq_sqrt (show (0:ℝ) ≤ F by positivity)
    _ ≤ (H:ℝ)^(-(3/100000:ℝ)+0.4999)*Real.sqrt ((F:ℝ)*B) :=
      mul_le_mul_of_nonneg_right hmax (Real.sqrt_nonneg _)
    _ ≤ _ := by
      rw [Real.rpow_add r6_pos,mul_assoc]
      exact mul_le_mul_of_nonneg_left p.cov (by positivity)

private theorem price_tail (hg : 0 < γ) :
    T^2 * (U^4*(X:ℝ)^(-(10:ℝ))) ≤ (C:ℝ)/K*((H:ℝ)^(-(3/100000:ℝ))*C*γ) := by
  have hK : (0:ℝ) < K := by exact_mod_cast p.kp
  have hC : (1:ℝ) ≤ C := by exact_mod_cast p.cp
  have hG : (1:ℝ) ≤ γ := by exact_mod_cast hg
  have hp : (0:ℝ) < H := r6_pos
  have h₁ : (H:ℝ)^(-(1:ℝ)) ≤ (C:ℝ)/K := by
    rw [Real.rpow_neg hp.le,Real.rpow_one,← one_div]
    exact (one_div_le_one_div_of_le hK (by exact_mod_cast p.kh)).trans
      (div_le_div_of_nonneg_right hC hK.le)
  have hx := Real.rpow_le_rpow_of_nonpos hp (show (H:ℝ) ≤ X by exact_mod_cast a.xh)
    (by norm_num : -(10:ℝ) ≤ 0)
  have ht := a.tp
  have hu := a.up
  have htu := a.tu
  have hv := ((a.ub.power 6).times (r6_exact H (-10))).raise
    (b:= -(1:ℝ)+ -(3/100000)) (by norm_num; linarith only [a.esmall])
  calc
    _ ≤ U^2 * (U^4*(H:ℝ)^(-(10:ℝ))) := by gcongr
    _ = U^6 * (H:ℝ)^(-(10:ℝ)) := by ring
    _ ≤ (H:ℝ)^(-(1:ℝ)+ -(3/100000)) := hv.le
    _ = (H:ℝ)^(-(1:ℝ))*((H:ℝ)^(-(3/100000:ℝ))*1*1) := by
      rw [Real.rpow_add hp,mul_one,mul_one]
    _ ≤ _ := by gcongr


theorem Window.price (hg : 0 < γ) : Price H X F C K γ (B/T) U T := by
  have hk : (1:ℝ) ≤ K := by exact_mod_cast p.kp
  have hγ : (1:ℝ) ≤ γ := by exact_mod_cast hg
  have ht := a.tp
  have hu := a.up
  have hb := p.bp
  have htu := a.tu
  have hbk := p.bk
  have hbk' := (a.scaled p).bk
  have hroot := root_term a p
  refine ⟨?_,?_,?_,?_,price_tail a p hg⟩
  · have he : T^2 * ((X:ℝ)^(1/100000:ℝ)*F*((C:ℝ)*(U*(B/T))*γ/K+(U*(B/T))^2)) =
        (X:ℝ)^(1/100000:ℝ)*F*
          ((T*U)*((C:ℝ)*B*γ/K)+U^2*B^2) := by
      field_simp
    rw [he]
    calc
      _ ≤ (X:ℝ)^(1/100000:ℝ)*F*
          ((U*U)*((C:ℝ)*B*γ/K)+U^2*B^2) := by gcongr
      _ = (X:ℝ)^(1/100000:ℝ)*U^2*F*((C:ℝ)*B*γ/K+B^2) := by ring
      _ ≤ _ := small_terms a p hg (by norm_num) (by norm_num)
        (add_le_add le_rfl (pow_le_pow_left₀ hb.le hbk _))
  · have hrt : Real.sqrt K*(B/T) ≤ (K:ℝ)*Real.sqrt (B/T) := by
      calc
        _ = Real.sqrt K * Real.sqrt (B/T) * Real.sqrt (B/T) := by
          rw [mul_assoc,Real.mul_self_sqrt (by positivity)]
        _ ≤ Real.sqrt K * Real.sqrt K * Real.sqrt (B/T) := by gcongr
        _ = _ := by rw [Real.mul_self_sqrt (by positivity)]
    have hx : 1 ≤ (X:ℝ) := hH.large.le.trans (by exact_mod_cast a.xh)
    have hp : (X:ℝ)^(1/4+4/100000:ℝ) ≤ (X:ℝ)^(1/4+7/100000:ℝ) * Real.sqrt U :=
      (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1:ℝ)/4+4/100000 ≤ 1/4+7/100000)).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr a.u₀))
    calc
      _ = T^2 * ((X:ℝ)^(1/4+4/100000:ℝ)*F*(Real.sqrt K*(B/T))) := by ring
      _ ≤ T^2 * ((X:ℝ)^(1/4+7/100000:ℝ)*Real.sqrt U*F*((K:ℝ)*Real.sqrt (B/T))) := by
        gcongr T ^ 2 * (?_ * (F:ℝ) * ?_)
      _ ≤ _ := by
        rw [← mul_assoc _ (K:ℝ)]
        exact hroot.trans (le_mul_of_one_le_right (by positivity) hγ)
  · calc
      _ ≤ U^2 * ((X:ℝ)^(1/10^8:ℝ)*F*K) := by gcongr
      _ = (X:ℝ)^(1/10^8:ℝ)*U^2*F*K := by ring
      _ ≤ _ := small_terms a p hg (by norm_num) (by norm_num)
        ((le_self_pow₀ hk (by decide : 2 ≠ 0)).trans
          (le_add_of_nonneg_left (by positivity)))
  · have hrt : Real.sqrt γ ≤ γ :=
      (Real.sqrt_le_left (by positivity)).mpr (le_self_pow₀ hγ (by decide))
    rw [← mul_assoc]
    exact mul_le_mul hroot hrt (by positivity) (by positivity)

end MR.First
end
