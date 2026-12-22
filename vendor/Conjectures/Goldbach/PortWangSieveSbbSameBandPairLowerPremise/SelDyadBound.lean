import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.ProfileBlock
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SelAbel
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SelSlow

/- SelDyadDefs -/
section

/-! Hypotheses at one positive dyadic frequency box. -/

open Finset
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped SchwartzMap
noncomputable section
namespace BB.Profile

structure DyadData (H r s L j Ymax : ℕ) (E K F B γ J e u v w C : ℝ) : Prop where
  ro : Odd r
  so : Odd s
  cop : r.Coprime s
  lp : 0 < L
  lH : L ≤ H
  level : ((r*s : ℕ) : ℝ) ≤ (H:ℝ)^(1/2:ℝ)
  lcop : L.Coprime (r*s)
  k : 1 ≤ K
  f : 1 ≤ F
  bp : 0 < B
  gam : 1 ≤ γ
  div : 1 ≤ J
  ep : 1 ≤ e
  up : 1 ≤ u
  vp : 1 ≤ v
  wp : 1 ≤ w
  cp : 0 < C
  rk : K ≤ γ*r*J
  rk' : γ*r*J ≤ 2*K
  sk : K*J ≤ s
  sk' : (s:ℝ) ≤ 2*K*J
  eu : e*u = w*v
  bk : B ≤ K
  eb : 1 ≤ E^100*B
  clo : (L:ℝ)*w*F*B ≤ 10^7*C^2
  chi : C^2 ≤ 2*10^8*L*w*F*B
  ch : C ≤ (H:ℝ)^3
  y : 10^10*(C/(B*u*J)) ≤ (Ymax:ℝ)
  labels : (j:ℝ)*(B/r) ≤ 10^12

def DyadAt (W g : 𝓢(ℝ,ℂ)) (H : ℕ) (δ E : ℝ) : Prop :=
  ∀ {r s L j Ymax : ℕ} [NeZero r] {ε τ d σ : ℤ}
    {K F B γ J e u v w C M N U V p z : ℝ}
    {κ : ℕ → ℝ} {μ ν : ℕ × ℕ → ℝ}
    {S T : Finset ℕ} {I : ℕ → Finset (ℕ × ℕ)},
    DyadData H r s L j Ymax E K F B γ J e u v w C →
    |ε| = 1 → |τ| = 1 → r.Coprime d.natAbs → |σ| = 1 →
    |p| ≤ 2 → |z| ≤ 10^7 →
    M ≤ (H:ℝ)^10 → N ≤ (H:ℝ)^10 → freqBox S M → freqBox T N →
    M ≤ 2*E*((r:ℝ)*s*e/(J*B)) → N ≤ 2*E*(K*F/(u*v)) →
    (∀ k ∈ S, |κ k| ≤ 2*E) →
    (∀ n ∈ T, ∀ a ∈ I n, a.1*a.2 = n ∧ |μ a| ≤ 2*E ∧ |ν a| ≤ 100) →
    B^2/(e*Real.sqrt r) *
      ‖block W g r s L j Ymax ε τ d σ U V p z (C/(B*u*J)) (B/r) κ μ ν S T I‖ ≤
      E^409 * (H:ℝ)^(1/4+δ:ℝ) * (1+|U|+|V|)^7 * F*K*Real.sqrt B*Real.sqrt γ/v

end BB.Profile
end

end

/- SelDyad -/
section

/-! Scalar bounds for a nonzero dyadic frequency box.
The effective modulus has two factors r and s.  The parameters e and u
are the two divisors removed in the lifted unit sum, with e u = w v. -/

noncomputable section
namespace BB.Profile
namespace Dyad

variable {E M N D j r s L K F B γ J e u v w C : ℝ}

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
    (hrK : r ≤ 2*K) (hBK : B ≤ K) (hEB : 1 ≤ E*B) (hj' : j ≤ E*r/B)
    (hcross : N/(r*s) * (2*M+r) ≤ 3*E^2 * (K/B) * (w*F)) :
    (2*j+1) + Real.sqrt (N/(r*s)) * Real.sqrt ((2*M+r)*(2*j/r+1)*(2*j+1)) ≤
      E^3 * (K/B) * Real.sqrt (w*F) := by
  have hE1 : 1 ≤ E := by linarith
  have h1 : 1 ≤ K/B := (le_div_iff₀ hB).mpr (by rwa [one_mul])
  have h2 : 1 ≤ E*(K/B) := one_le_mul_of_one_le_of_one_le hE1 h1
  have h3 : 1 ≤ Real.sqrt (w*F) := Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hw hF)
  have h0 : 2*j+1 ≤ 5*E*(K/B) := by
    have h0 := hj'.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrK
      (by positivity : 0 ≤ E)) hB.le)
    rw [show E*(2*K)/B = 2*(E*(K/B)) by ring] at h0
    linarith
  have h4 : 2*j/r+1 ≤ 3*E^2 := by
    have h4 : 2*j/r ≤ 2*E^2 := by
      calc
        _ ≤ 2*(E*r/B)/r := by gcongr
        _ = 2*E/B := by field_simp
        _ ≤ 2*E^2 := by
          apply (div_le_iff₀ hB).mpr
          nlinarith [mul_le_mul_of_nonneg_left hEB (by positivity : 0 ≤ E)]
    nlinarith
  have h5 : 2*j+1 ≤ (E^3/2)*(K/B)*Real.sqrt (w*F) := by
    apply h0.trans
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) h3)
    have hx : 5*E ≤ E^3/2 := by
      nlinarith [mul_le_mul_of_nonneg_left
        (show 10 ≤ E^2 by nlinarith) (by positivity : 0 ≤ E)]
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  have h6 : Real.sqrt (N/(r*s)) * Real.sqrt ((2*M+r)*(2*j/r+1)*(2*j+1)) ≤
      (E^3/2)*(K/B)*Real.sqrt (w*F) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
      mul_pow ((E^3/2)*(K/B)),Real.sq_sqrt (by positivity)]
    calc
      _ = N/(r*s)*(2*M+r)*(2*j/r+1)*(2*j+1) := by ring
      _ ≤ (3*E^2 * (K/B) * (w*F))*(3*E^2)*(5*E*(K/B)) := by gcongr
      _ = (45*E^5)*(K/B)^2*(w*F) := by ring
      _ ≤ (E^3/2)^2*(K/B)^2*(w*F) := by
        have h7 : 45*E^5 ≤ (E^3/2)^2 := by
          nlinarith only [mul_le_mul_of_nonneg_right (show 180 ≤ E by linarith)
            (by positivity : 0 ≤ E^5)]
        gcongr
      _ = _ := by ring
  exact (add_le_add h5 h6).trans_eq (by ring)

end Dyad

theorem nonzero_scale {E M N D j r s L K F B γ J e u v w C : ℝ}
    (hE : 10^20 ≤ E) (hM : 0 < M) (hN : 0 < N) (hj : 0 ≤ j)
    (hr : 0 < r) (hs : 0 < s) (hL : 0 < L)
    (hK : 1 ≤ K) (hF : 1 ≤ F) (hB : 0 < B) (hγ : 1 ≤ γ) (hJ : 1 ≤ J)
    (he : 1 ≤ e) (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hC : 0 < C)
    (hrK : K ≤ γ*r*J) (hr' : γ*r*J ≤ 2*K) (hsK : K*J ≤ s) (hs' : s ≤ 2*K*J)
    (heu : e*u = w*v) (hBK : B ≤ K) (hEB : 1 ≤ E*B)
    (hC' : C^2 ≤ 2*10^8*L*w*F*B)
    (hM' : M ≤ E*(r*s*e/(J*B))) (hN' : N ≤ E*(K*F/(u*v)))
    (hj' : j ≤ E*r/B)
    (hD : Real.sqrt (M*L*N)/(s*(C/(B*u*J))*Real.sqrt r) ≤ D) :
    B^2/(e*Real.sqrt r) * (max 1 D⁻¹ * Real.sqrt (M*N/(r*s)) *
      ((2*j+1) + Real.sqrt (N/(r*s)) *
        Real.sqrt ((2*M+r)*(2*j/r+1)*(2*j+1)))) ≤ E^4 * F*K*Real.sqrt B*Real.sqrt γ/v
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
  have hbr := Dyad.bracket_bound hE hM hN hj hr hs hK hF hB hw hr2 hBK hEB hj' hcross
  have hleft := (mul_le_mul_of_nonneg_left hZ (show 0 ≤ B^2/(e*Real.sqrt r) by positivity)).trans hcost
  rw [←mul_assoc]
  refine (mul_le_mul hleft hbr (by positivity) (by positivity)).trans_eq ?_
  have hfold : Real.sqrt (B*F*γ/w) * Real.sqrt (w*F) = Real.sqrt B * F * Real.sqrt γ := by
    rw [←Real.sqrt_mul (by positivity), show B*F*γ/w*(w*F) = B*F^2*γ by field_simp,
      Real.sqrt_mul (by positivity),Real.sqrt_mul hB.le,Real.sqrt_sq (by positivity)]
  calc
    _ = (E^4*K/v)*(Real.sqrt (B*F*γ/w) * Real.sqrt (w*F)) := by field_simp
    _ = _ := by rw [hfold]; ring

end BB.Profile
end

end

/- SelDyadScale -/
section

/-! Compatibility of the analytic scale with the two natural dyadic cutoffs. -/

noncomputable section
namespace BB.Profile.DyadData

variable {H r s L j Ymax : ℕ} {E K F B γ J e u v w C M N : ℝ}

theorem scale_low (h : DyadData H r s L j Ymax E K F B γ J e u v w C)
    (hE : E^100 ≤ H) (hM : 1/2 ≤ M) (hN : 1/2 ≤ N) :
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
        (h.eb.trans (mul_le_mul_of_nonneg_right hE hb.le)) hu) hJ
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

theorem scale_high (h : DyadData H r s L j Ymax E K F B γ J e u v w C)
    (hE : 10^20 ≤ E) (hm : 0 < M) (hn : 0 < N)
    (hM : M ≤ 2*E*((r:ℝ)*s*e/(J*B))) (hN : N ≤ 2*E*(K*F/(u*v))) :
    scaleD r s L M N (C/(B*u*J)) ≤ E^2 := by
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
  have hratio : (L:ℝ)*w*F*B/C^2 ≤ 10^7 := (div_le_iff₀ (by positivity)).mpr h.clo
  have hlevel : K*J/(s:ℝ) ≤ 1 := div_le_one_of_le₀ h.sk (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [scaleD,div_pow,mul_pow (4*Real.pi),Real.sq_sqrt (by positivity),
    mul_pow ((s:ℝ)*_),Real.sq_sqrt (by positivity)]
  calc
    _ ≤ 16^2 * (2*E*((r:ℝ)*s*e/(J*B))*L * (2*E*(K*F/(u*v)))) /
        (((s:ℝ)*(C/(B*u*J)))^2*r) := by gcongr
    _ = 16^2 * (2*E)^2 * (L*w*F*B/C^2) * (K*J/(s:ℝ)) := by
      rw [show w = e*u/v from (eq_div_iff (by positivity : v ≠ 0)).mpr h.eu.symm]
      field_simp
    _ ≤ 16^2 * (2*E)^2 * 10^7 * 1 := by gcongr
    _ ≤ _ := by
      have hh : 16^2*(2:ℝ)^2*10^7 ≤ E^2 := by nlinarith only [hE]
      nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg E)]

theorem dyad_scale (h : DyadData H r s L j Ymax E K F B γ J e u v w C)
    (hE : 10^20 ≤ E) (hm : 0 < M) (hn : 0 < N)
    (hM : M ≤ 2*E*((r:ℝ)*s*e/(J*B))) (hN : N ≤ 2*E*(K*F/(u*v))) :
    B^2/(e*Real.sqrt r) * (max 1 (scaleD r s L M N (C/(B*u*J)))⁻¹ *
        Real.sqrt (M*N/((r*s:ℕ):ℝ)) *
        ((2*(j:ℝ)+1) + Real.sqrt (N/((r*s:ℕ):ℝ)) *
          Real.sqrt ((2*M+r)*(2*(j:ℝ)/r+1)*(2*(j:ℝ)+1)))) ≤
      E^400 * F*K*Real.sqrt B*Real.sqrt γ/v := by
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
  have hd : Real.sqrt (M*L*N)/(s*(C/(B*u*J))*Real.sqrt r) ≤ scaleD r s L M N (C/(B*u*J)) := by
    unfold scaleD
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (Real.sqrt_nonneg _)
      (by linarith only [Real.pi_gt_three])) (by positivity)
  rw [Nat.cast_mul]
  have hbound := nonzero_scale h₃ hm hn (Nat.cast_nonneg j) (Nat.cast_pos.mpr hr)
    (Nat.cast_pos.mpr hs) (Nat.cast_pos.mpr hL) h.k h.f h.bp h.gam h.div
    h.ep h.up h.vp h.wp h.cp h.rk h.rk' h.sk h.sk' h.eu h.bk h.eb h.chi
    (hM.trans (mul_le_mul_of_nonneg_right h₂ (by positivity)))
    (hN.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))) hj hd
  rw [←pow_mul] at hbound
  exact hbound

end BB.Profile.DyadData
end

end

/- SelDyadBound -/
section

/-! Uniform estimate for one positive dyadic pair, including the geometric
normalization and the cost of the factorization of the second frequency. -/

open Finset Filter
open scoped SchwartzMap
noncomputable section
namespace BB.Profile

private theorem growth {C E b : ℝ} (hc : 0 < C) (he : 1 ≤ E) (hb : 1 ≤ b)
    (hce : C*5^7 ≤ E) :
    C * (b + 2*E + 2*E)^7 * E ≤ E^9 * b^7 := by
  have ht : b + 2*E + 2*E ≤ 5*E*b := by
    nlinarith only [hb,he,mul_le_mul_of_nonneg_left hb (show 0 ≤ E by linarith)]
  calc
    _ ≤ C * (5*E*b)^7 * E := by gcongr
    _ = C * 5^7 * (E^8*b^7) := by ring
    _ ≤ E * (E^8*b^7) := mul_le_mul_of_nonneg_right hce (by positivity)
    _ = _ := by ring

private theorem combine {x A W D T Z Y E b F K B γ v : ℝ}
    (ha : 0 ≤ A) (hd : 0 ≤ D) (ht : 0 ≤ T) (hz : 0 ≤ Z) (hy : 0 ≤ Y)
    (he : 0 ≤ E) (hb : 0 ≤ b)
    (hx : x ≤ W * D * T * Z * Y) (hw : W ≤ E^9*b)
    (h : A * (D * Z * Y) ≤ E^400 * F*K*B*γ/v) :
    A*x ≤ E^409 * T * b * F*K*B*γ/v := by
  apply (mul_le_mul_of_nonneg_left hx ha).trans
  calc
    _ = W * T * (A*(D*Z*Y)) := by ring
    _ ≤ E^9*b * T * (E^400 * F*K*B*γ/v) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hw ht) h (by positivity) (by positivity)
    _ = _ := by ring

private theorem dyad_of_block {W g : 𝓢(ℝ,ℂ)} {H : ℕ} {δ C₀ E : ℝ}
    (h : BlockAt W g H δ C₀) (hc : 0 < C₀) (hce : C₀*5^7 ≤ E)
    (he : 10^20 ≤ E) (heH : E^100 ≤ H) (heδ : E^2 ≤ (H:ℝ)^(δ/80:ℝ))
    (htau : ∀ n : ℕ, n ≤ 4*(H^10)^2 → (n.divisors.card:ℝ) ≤ E) :
    DyadAt W g H δ E := by
  intro r s L j Ymax _ ε τ d σ K F B γ J e u v w C M N U V p z κ μ ν S T I
    t hε hτ hd hσ hp hz hM10 hN10 hS hT hM hN hκ hI
  have hm := WeakChenS1.Geo.freq_pos hS
  have hn := WeakChenS1.Geo.freq_pos hT
  have hD := t.scale_low heH hS.1 hT.1
  have hD' := (t.scale_high he hm hn hM hN).trans heδ
  have hX := t.dyad_scale he hm hn hM hN
  have hI' (n : ℕ) (hnT : n ∈ T) : ((I n).card:ℝ) ≤ E := by
    have hp' := WeakChenS1.Geo.freq_int_pos hT hnT
    have hn' : n ≤ 2*H^10 := WeakChenS1.Geo.freq_le hT (by exact_mod_cast hN10) hnT
    have hn'' : n ≤ 4*(H^10)^2 :=
      hn'.trans (Nat.mul_le_mul (by decide) (Nat.le_self_pow (by decide) _))
    exact (Nat.cast_le.mpr (fiber_card hp' _ (fun a ha => (hI n hnT a ha).1))).trans
      (htau _ hn'')
  have hE : 1 ≤ E := by linarith only [he]
  have hB := t.bp
  have hr := t.ro.pos
  have hu := t.up
  have hJ := t.div
  have hC := t.cp
  have hblk := h (U:=U) (V:=V) (κ:=κ) (μ:=μ) (ν:=ν) (I:=I) (Q:=2*E) (Z:=E)
    t.ro t.so t.cop t.lp t.lH t.level t.lcop hε hτ hd hσ hD hD' hM10 hN10 hS hT
    (by positivity) t.y (by positivity) t.labels hp hz (by positivity) (by positivity)
    hI' hκ (fun n hnT a ha => (hI n hnT a ha).2)
  have hep := t.ep
  have hg := growth hc hE (show 1 ≤ 1+|U|+|V| by linarith only [abs_nonneg U,abs_nonneg V]) hce
  exact combine (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) hblk hg hX

theorem dyad_input (W g : 𝓢(ℝ,ℂ)) (hw : Function.support (W : ℝ → ℂ) ⊆ Reg.band)
    (δ η : ℝ) (hη : 0 < η) (hη' : 100*η ≤ 1) (hδ : 160*η ≤ δ) :
    ∀ᶠ H : ℕ in atTop, DyadAt W g H δ ((H:ℝ)^η) := by
  obtain ⟨C₀,hc,hbi⟩ := block_input W g hw δ (by linarith)
  have ht : Tendsto (fun H : ℕ => (H:ℝ)^η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  filter_upwards [hbi, BB.Spectrum.Sel.budget_eventually (10*η) (by positivity),
    eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop (10^20)),
    ht.eventually (eventually_ge_atTop (C₀*5^7))] with H hb hτ hH he hec
  rw [show 10*η/10 = η by ring] at hτ
  have hH' : (1:ℝ) ≤ H := by exact_mod_cast hH
  have heH : ((H:ℝ)^η)^100 ≤ (H:ℝ) := by
    rw [←Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    apply Real.rpow_le_self_of_one_le hH'
    push_cast
    linarith
  have heδ : ((H:ℝ)^η)^2 ≤ (H:ℝ)^(δ/80:ℝ) := by
    rw [←Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    apply Real.rpow_le_rpow_of_exponent_le hH'
    push_cast
    linarith
  exact @dyad_of_block W g H δ C₀ ((H:ℝ)^η) hb hc hec he heH heδ hτ.tau

end BB.Profile
end

end
