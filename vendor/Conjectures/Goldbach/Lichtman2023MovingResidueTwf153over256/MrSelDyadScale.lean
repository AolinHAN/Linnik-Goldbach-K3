import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSelDyad
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrGeoDefs

/- Adapted from Goldbach-Proofs, SelDyadScale.lean (Apache-2.0). -/

/-! Compatibility of the analytic scale with the two natural dyadic cutoffs. -/

noncomputable section
namespace MR.Profile.DyadData
open BB.Profile

variable {H r s L j Ymax : ℕ} {E K F B γ J e u v w C U₀ M N : ℝ}

theorem scale_low (h : DyadData H r s L j Ymax E K F B γ J e u v w C U₀)
    (hM : 1/2 ≤ M) (hN : 1/2 ≤ N) :
    (H:ℝ)^(-(9:ℝ)) ≤ scaleD r s L M N (C/(B*u*J)) := by
  have hr := h.ro.pos
  have hs := h.so.pos
  have hL := h.lp
  have hp : 0 < H := hL.trans_le h.lH
  have hH : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H from hp)
  have h₁ : 1 ≤ (r:ℝ) := by exact_mod_cast (show 1 ≤ r from hr)
  have hu := h.up
  have hJ := h.div
  have hb := h.bp
  have hc := h.cp
  have hy : C/(B*u*J) ≤ (H:ℝ)^4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hi : 1 ≤ (H:ℝ)*(B*u*J) := by
      rw [←mul_assoc, ←mul_assoc]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        h.xb hu) hJ
    exact h.ch.trans ((le_mul_of_one_le_right (by positivity) hi).trans_eq (by ring))
  have hs' : (s:ℝ)*Real.sqrt r ≤ H := by
    have hs₀ : Real.sqrt r ≤ r :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [h₁]⟩
    calc
      _ ≤ (s:ℝ)*r := by gcongr
      _ = ((r*s:ℕ):ℝ) := by push_cast; ring
      _ ≤ (H:ℝ)^(1/2:ℝ) := h.level
      _ ≤ _ := Real.rpow_le_self_of_one_le hH (by norm_num)
  have hden : (s:ℝ)*(C/(B*u*J))*Real.sqrt r ≤ (H:ℝ)^9 := by
    rw [mul_right_comm]
    exact (mul_le_mul hs' hy (by positivity) (by positivity)).trans
      ((show (H:ℝ)*(H:ℝ)^4 = (H:ℝ)^5 by ring).le.trans (pow_le_pow_right₀ hH (by decide)))
  have hmn : (1/2:ℝ) ≤ Real.sqrt (M*L*N) := by
    have h₀ : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L from hL)
    have hm : 0 < M := by linarith
    have hn : 0 < N := by linarith
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    exact (show (1/2:ℝ)^2 ≤ 1/2*1*(1/2) by norm_num).trans (by gcongr)
  have hnum : 1 ≤ 4*Real.pi*Real.sqrt (M*L*N) := by nlinarith only [hmn,Real.pi_gt_three]
  rw [scaleD, Real.rpow_neg (by positivity : 0 ≤ (H:ℝ)),Real.rpow_ofNat,←one_div]
  exact div_le_div₀ (by positivity) hnum (by positivity) hden

theorem scale_high (h : DyadData H r s L j Ymax E K F B γ J e u v w C U₀)
    (hE : 10^20 ≤ E) (hm : 0 < M) (hn : 0 < N)
    (hM : M ≤ 2*E^4*((r:ℝ)*s*e/(J*B))) (hN : N ≤ 2*E*(K*F/(u*v))) :
    scaleD r s L M N (C/(B*u*J)) ≤ E^5 := by
  have hr := h.ro.pos
  have hs := h.so.pos
  have hL := h.lp
  have hK := h.k
  have hF := h.f
  have hu := h.up
  have hv := h.vp
  have he := h.ep
  have hJ := h.div
  have hb := h.bp
  have hc := h.cp
  have h₀ : 0 < E := by linarith only [hE]
  have hπ : 4*Real.pi ≤ 16 := by linarith only [Real.pi_lt_four]
  have hratio : (L:ℝ)*w*F*B/C^2 ≤ E := (div_le_iff₀ (by positivity)).mpr h.clo
  have hlevel : K*J/(s:ℝ) ≤ 1 := div_le_one_of_le₀ h.sk (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [scaleD,div_pow,mul_pow (4*Real.pi),Real.sq_sqrt (by positivity),
    mul_pow ((s:ℝ)*_),Real.sq_sqrt (by positivity)]
  calc
    _ ≤ 16^2 * (2*E^4*((r:ℝ)*s*e/(J*B))*L * (2*E*(K*F/(u*v)))) /
        (((s:ℝ)*(C/(B*u*J)))^2*r) := by gcongr
    _ = 16^2 * (2*E^4) * (2*E) * (L*w*F*B/C^2) * (K*J/(s:ℝ)) := by
      rw [show w = e*u/v from (eq_div_iff (by positivity : v ≠ 0)).mpr h.eu.symm]
      field_simp
    _ ≤ 16^2 * (2*E^4) * (2*E) * E * 1 := by gcongr
    _ = 1024 * E^6 := by ring
    _ ≤ E^4 * E^6 := by
      have h4 : 1024 ≤ E^4 := (show 1024 ≤ E by linarith only [hE]).trans
        (le_self_pow₀ (by linarith only [hE]) (by decide))
      exact mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = _ := by ring

theorem dyad_scale (h : DyadData H r s L j Ymax E K F B γ J e u v w C U₀)
    (hE : 10^20 ≤ E) (hm : 0 < M) (hn : 0 < N)
    (hM : M ≤ 2*E^4*((r:ℝ)*s*e/(J*B))) (hN : N ≤ 2*E*(K*F/(u*v))) :
    B^2/(e*Real.sqrt r) * (MR.Spectrum.gain H L (scaleD r s L M N (C/(B*u*J))) *
        Real.sqrt (M*N/((r*s:ℕ):ℝ)) *
        ((2*(j:ℝ)+1) + Real.sqrt (N/((r*s:ℕ):ℝ)) *
          Real.sqrt ((2*M+r)*(2*(j:ℝ)/r+1)*(2*(j:ℝ)+1)))) ≤
      E^400 * Real.sqrt U₀ * F*K*Real.sqrt B*Real.sqrt γ/v := by
  have hr := h.ro.pos
  have hs := h.so.pos
  have hL := h.lp
  have hK := h.k
  have hF := h.f
  have hu := h.up
  have hv := h.vp
  have he := h.ep
  have hJ := h.div
  have hb := h.bp
  have hc := h.cp
  have h₁ : 1 ≤ E := by linarith only [hE]
  have h₂ : 2 * E ≤ E^100 :=
    (show 2*E ≤ E^2 by nlinarith only [hE]).trans (pow_le_pow_right₀ h₁ (by decide))
  have h₃ : 10^20 ≤ E^100 := (show 10^20 ≤ 2*E by linarith only [hE]).trans h₂
  have hj : (j:ℝ) ≤ E^100*(r:ℝ)/B := by
    rw [le_div_iff₀ hb, ←div_le_iff₀ (by positivity : (0:ℝ) < r),mul_div_assoc]
    exact h.labels.trans ((by norm_num : (10:ℝ)^12 ≤ 10^20).trans h₃)
  have h₂' : 2*E^4 ≤ E^100 := calc
    _ ≤ E * E^4 := mul_le_mul_of_nonneg_right (by linarith only [hE]) (by positivity)
    _ = E^5 := by ring
    _ ≤ _ := pow_le_pow_right₀ h₁ (by decide)
  have hw := h.wp
  have hH : 0 < H := hL.trans_le h.lH
  have hC' : C^2 ≤ 2*10^8*((H:ℝ)/w)*w*F*B := h.chi.trans_eq (by field_simp)
  have hd : Real.sqrt (M*((H:ℝ)/w)*N)/(s*(C/(B*u*J))*Real.sqrt r) ≤
      scaleD r s L M N (C/(B*u*J)) * Real.sqrt ((H:ℝ)/L) := by
    calc
      _ ≤ Real.sqrt (M*H*N)/(s*(C/(B*u*J))*Real.sqrt r) := by
        have hw' : (H:ℝ)/w ≤ H := div_le_self (Nat.cast_nonneg _) hw
        gcongr
      _ = Real.sqrt (M*L*N)/(s*(C/(B*u*J))*Real.sqrt r) * Real.sqrt ((H:ℝ)/L) := by
        rw [div_mul_eq_mul_div, ← Real.sqrt_mul (by positivity),
          show M*L*N*((H:ℝ)/L) = M*H*N by field_simp]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        unfold scaleD
        exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (Real.sqrt_nonneg _)
          (by linarith only [Real.pi_gt_three])) (by positivity)
  rw [Nat.cast_mul]
  have hbound := nonzero_scale h₃ hm hn (Nat.cast_nonneg j) (Nat.cast_pos.mpr hr)
    (Nat.cast_pos.mpr hs) (by positivity : 0 < (H:ℝ)/w) h.k h.f h.bp h.gam h.div
    h.ep h.up h.vp h.wp h.cp h.rk h.rk' h.sk h.sk' h.eu h.bk h.u₀ h.eb hC'
    (hM.trans (mul_le_mul_of_nonneg_right h₂' (by positivity)))
    (hN.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))) hj hd
  rw [←pow_mul] at hbound
  exact hbound

end MR.Profile.DyadData
end
