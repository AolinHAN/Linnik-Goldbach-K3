import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSelDyadDefs

/- Adapted from Goldbach-Proofs, SelDyad.lean (Apache-2.0). -/

/-! Scalar bounds for a nonzero dyadic frequency box.
The effective modulus has two factors r and s.  The parameters e and u
are the two divisors removed in the lifted unit sum, with e u = w v. -/

noncomputable section
namespace MR.Profile
namespace Dyad

variable {E M N D j r s L K F B γ J e u v w C U₀ : ℝ}

private theorem ratio (hE : 10^20 ≤ E) (hL : 0 < L)
    (hK : 0 < K) (hF : 0 < F) (hB : 0 < B) (hJ : 0 < J)
    (he : 0 < e) (hu : 0 < u) (hv : 0 < v)
    (hs' : s ≤ 2*K*J) (heu : e*u = w*v)
    (hC' : C^2 ≤ 2*10^8*L*w*F*B) :
    s*C^2/(L*(B*u*J)^2) ≤ E^2 * (e*K*F/(J*B*u*v)) := by
  have hw : w = e*u/v := (eq_div_iff hv.ne').mpr heu.symm
  calc
    _ ≤ (2*K*J)*(2*10^8*L*w*F*B)/(L*(B*u*J)^2) :=
      div_le_div_of_nonneg_right (mul_le_mul hs' hC' (sq_nonneg _) (by positivity)) (by positivity)
    _ = (4*10^8) * (e*K*F/(J*B*u*v)) := by rw [hw]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

private theorem scale (hE : 10^20 ≤ E) (hM : 0 < M) (hN : 0 < N)
    (hr : 0 < r) (hs : 0 < s) (hL : 0 < L) (hK : 0 < K) (hF : 0 < F) (hB : 0 < B)
    (hJ : 0 < J) (he : 0 < e) (hu : 0 < u) (hv : 0 < v) (hC : 0 < C)
    (hs' : s ≤ 2*K*J) (heu : e*u = w*v) (hC' : C^2 ≤ 2*10^8*L*w*F*B)
    (hM' : M ≤ E*(r*s*e/(J*B))) (hN' : N ≤ E*(K*F/(u*v)))
    (hD : Real.sqrt (M*L*N)/(s*(C/(B*u*J))*Real.sqrt r) ≤ D) :
    max 1 D⁻¹ * Real.sqrt (M*N/(r*s)) ≤ E * Real.sqrt (e*K*F/(J*B*u*v)) := by
  have hE' : 0 < E := by linarith
  have hp : 0 < Real.sqrt (M*L*N)/(s*(C/(B*u*J))*Real.sqrt r) := by positivity
  rw [max_mul_of_nonneg _ _ (Real.sqrt_nonneg _), one_mul]
  refine max_le ?_ ?_
  · apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity),mul_pow, Real.sq_sqrt (by positivity)]
    calc
      _ ≤ (E*(r*s*e/(J*B)))*(E*(K*F/(u*v)))/(r*s) := by gcongr
      _ = _ := by field_simp
  · apply (mul_le_mul_of_nonneg_right (inv_anti₀ hp hD) (Real.sqrt_nonneg _)).trans
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,inv_pow,div_pow,Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt hr.le,
      Real.sq_sqrt (by positivity),mul_pow E, Real.sq_sqrt (by positivity)]
    exact (le_of_eq (by field_simp)).trans (ratio hE hL hK hF hB hJ he hu hv hs' heu hC')

private theorem exterior (hE : 0 < E) (hr : 0 < r) (hK : 0 < K) (hF : 0 < F)
    (hB : 0 < B) (hγ : 0 < γ) (hJ : 0 < J)
    (he : 0 < e) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hrK : K ≤ γ*r*J) (heu : e*u = w*v) :
    B^2/(e*Real.sqrt r) * (E * Real.sqrt (e*K*F/(J*B*u*v))) ≤
      E * B * Real.sqrt (B*F*γ/w)/v := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,div_pow,mul_pow e, Real.sq_sqrt hr.le, mul_pow E,
    Real.sq_sqrt (by positivity),div_pow,mul_pow (E*B),Real.sq_sqrt (by positivity)]
  calc
    _ = (E*B)^2 * (B*F*(K/(r*J))/w)/v^2 := by
      rw [show w = e*u/v from (eq_div_iff hv.ne').mpr heu.symm]
      field_simp
    _ ≤ _ := by
      have hγ' : K/(r*J) ≤ γ := (div_le_iff₀ (by positivity)).mpr (by rwa [←mul_assoc])
      gcongr

private theorem cross_bound (hE : 1 ≤ E) (hr : 0 < r) (hs : 0 < s) (hN : 0 < N)
    (hK : 1 ≤ K) (hF : 1 ≤ F) (hB : 0 < B) (hJ : 1 ≤ J)
    (he : 1 ≤ e) (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w)
    (hsK : K*J ≤ s) (heu : e*u = w*v) (hBK : B ≤ K)
    (hM' : M ≤ E*(r*s*e/(J*B))) (hN' : N ≤ E*(K*F/(u*v))) :
    N/(r*s) * (2*M+r) ≤ 3*E^2 * (K/B) * (w*F) := by
  have hm : r ≤ E*(r*s*e/(J*B)) := by
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hE)
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = r * (B * J) := by ring
      _ ≤ r*s := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hBK (by positivity)).trans hsK) hr.le
      _ ≤ r*s*e := le_mul_of_one_le_right (by positivity) he
  have h2 : 2*M+r ≤ 3*(E*(r*s*e/(J*B))) := by linarith
  calc
    _ ≤ (E*(K*F/(u*v)))/(r*s) * (3*(E*(r*s*e/(J*B)))) :=
      (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ N/(r*s))).trans
        (mul_le_mul_of_nonneg_right (by gcongr) (by positivity))
    _ = (3*E^2 * (K/B) * (w*F))/(J*u^2) := by
      rw [show w = e*u/v from (eq_div_iff (by positivity : v ≠ 0)).mpr heu.symm]
      field_simp
    _ ≤ _ := div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hJ (one_le_pow₀ hu))

private theorem bracket_bound (hE : 10^20 ≤ E) (hM : 0 < M) (hN : 0 < N) (hj : 0 ≤ j)
    (hr : 0 < r) (hs : 0 < s) (hK : 1 ≤ K) (hF : 1 ≤ F) (hB : 0 < B) (hw : 1 ≤ w)
    (hrK : r ≤ 2*K) (hBK : B ≤ K) (hU : 1 ≤ U₀) (hEB : 1 ≤ E*U₀*B) (hj' : j ≤ E*r/B)
    (hcross : N/(r*s) * (2*M+r) ≤ 3*E^2 * (K/B) * (w*F)) :
    (2*j+1) + Real.sqrt (N/(r*s)) * Real.sqrt ((2*M+r)*(2*j/r+1)*(2*j+1)) ≤
      E^3 * (K/B) * Real.sqrt (w*F) * Real.sqrt U₀ := by
  have hE1 : 1 ≤ E := by linarith
  have h1 : 1 ≤ K/B := (le_div_iff₀ hB).mpr (by rwa [one_mul])
  have h2 : 1 ≤ E*(K/B) := one_le_mul_of_one_le_of_one_le hE1 h1
  have h3 : 1 ≤ Real.sqrt (w*F) := Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hw hF)
  have h0 : 2*j+1 ≤ 5*E*(K/B) := by
    have h0 := hj'.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrK
      (by positivity : 0 ≤ E)) hB.le)
    rw [show E*(2*K)/B = 2*(E*(K/B)) by ring] at h0
    linarith
  have h4 : 2*j/r+1 ≤ 3*E^2*U₀ := by
    have h4 : 2*j/r ≤ 2*E^2*U₀ := by
      calc
        _ ≤ 2*(E*r/B)/r := by gcongr
        _ = 2*E/B := by field_simp
        _ ≤ 2*E^2*U₀ := by
          apply (div_le_iff₀ hB).mpr
          nlinarith only [mul_le_mul_of_nonneg_left hEB (by positivity : 0 ≤ 2*E)]
    have h1' : 1 ≤ E^2*U₀ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hE1) hU
    linarith only [h1', h4]
  have h5 : 2*j+1 ≤ (E^3/2)*(K/B)*Real.sqrt (w*F) := by
    apply h0.trans
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) h3)
    have hx : 5*E ≤ E^3/2 := by
      nlinarith [mul_le_mul_of_nonneg_left
        (show 10 ≤ E^2 by nlinarith) (by positivity : 0 ≤ E)]
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  have h6 : Real.sqrt (N/(r*s)) * Real.sqrt ((2*M+r)*(2*j/r+1)*(2*j+1)) ≤
      (E^3/2)*(K/B)*Real.sqrt (w*F) * Real.sqrt U₀ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
      mul_pow ((E^3/2)*(K/B)*Real.sqrt (w*F)),mul_pow ((E^3/2)*(K/B)),
      Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    calc
      _ = N/(r*s)*(2*M+r)*(2*j/r+1)*(2*j+1) := by ring
      _ ≤ (3*E^2 * (K/B) * (w*F))*(3*E^2*U₀)*(5*E*(K/B)) := by gcongr
      _ = (45*E^5)*(K/B)^2*(w*F)*U₀ := by ring
      _ ≤ (E^3/2)^2*(K/B)^2*(w*F)*U₀ := by
        have h7 : 45*E^5 ≤ (E^3/2)^2 := by
          nlinarith only [mul_le_mul_of_nonneg_right (show 180 ≤ E by linarith)
            (by positivity : 0 ≤ E^5)]
        gcongr
      _ = _ := by ring
  have h5' := h5.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hU))
  exact (add_le_add h5' h6).trans_eq (by ring)

end Dyad

theorem nonzero_scale {E M N D j r s L K F B γ J e u v w C U₀ : ℝ}
    (hE : 10^20 ≤ E) (hM : 0 < M) (hN : 0 < N) (hj : 0 ≤ j)
    (hr : 0 < r) (hs : 0 < s) (hL : 0 < L)
    (hK : 1 ≤ K) (hF : 1 ≤ F) (hB : 0 < B) (hγ : 1 ≤ γ) (hJ : 1 ≤ J)
    (he : 1 ≤ e) (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hC : 0 < C)
    (hrK : K ≤ γ*r*J) (hr' : γ*r*J ≤ 2*K) (hsK : K*J ≤ s) (hs' : s ≤ 2*K*J)
    (heu : e*u = w*v) (hBK : B ≤ K) (hU : 1 ≤ U₀) (hEB : 1 ≤ E*U₀*B)
    (hC' : C^2 ≤ 2*10^8*L*w*F*B)
    (hM' : M ≤ E*(r*s*e/(J*B))) (hN' : N ≤ E*(K*F/(u*v)))
    (hj' : j ≤ E*r/B)
    (hD : Real.sqrt (M*L*N)/(s*(C/(B*u*J))*Real.sqrt r) ≤ D) :
    B^2/(e*Real.sqrt r) * (max 1 D⁻¹ * Real.sqrt (M*N/(r*s)) *
      ((2*j+1) + Real.sqrt (N/(r*s)) *
        Real.sqrt ((2*M+r)*(2*j/r+1)*(2*j+1)))) ≤ E^4 * Real.sqrt U₀ * F*K*Real.sqrt B*Real.sqrt γ/v
    := by
  have hE1 : 1 ≤ E := by linarith
  have hZ := Dyad.scale hE hM hN hr hs hL (by positivity) (by positivity) hB
    (by positivity) (by positivity) (by positivity) (by positivity) hC hs' heu hC' hM' hN' hD
  have hcost := Dyad.exterior (by positivity : 0 < E) hr (by positivity) (by positivity : 0 < F)
    hB (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) hrK heu
  have hcross := Dyad.cross_bound hE1 hr hs hN hK hF hB hJ he hu hv hw hsK heu hBK hM' hN'
  have hr2 : r ≤ 2*K :=
    (le_mul_of_one_le_left hr.le hγ).trans
      ((le_mul_of_one_le_right (by positivity) hJ).trans hr')
  have hbr := Dyad.bracket_bound hE hM hN hj hr hs hK hF hB hw hr2 hBK hU hEB hj' hcross
  have hleft := (mul_le_mul_of_nonneg_left hZ (show 0 ≤ B^2/(e*Real.sqrt r) by positivity)).trans hcost
  rw [←mul_assoc]
  refine (mul_le_mul hleft hbr (by positivity) (by positivity)).trans_eq ?_
  have hfold : Real.sqrt (B*F*γ/w) * Real.sqrt (w*F) = Real.sqrt B * F * Real.sqrt γ := by
    rw [←Real.sqrt_mul (by positivity), show B*F*γ/w*(w*F) = B*F^2*γ by field_simp,
      Real.sqrt_mul (by positivity),Real.sqrt_mul hB.le,Real.sqrt_sq (by positivity)]
  calc
    _ = (E^4*Real.sqrt U₀*K/v)*(Real.sqrt (B*F*γ/w) * Real.sqrt (w*F)) := by field_simp
    _ = _ := by rw [hfold]; ring

end MR.Profile
end
