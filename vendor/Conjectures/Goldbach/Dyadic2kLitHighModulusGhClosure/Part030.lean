import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part029


/- Source module R10SpecArc

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R9MS
open Set MeasureTheory BilateralLocal.Petersson
open scoped UpperHalfPlane ComplexConjugate Pointwise MatrixGroups Function ENNReal
noncomputable section

instance (N : ℕ) [NeZero N] : (Gamma0Perm N).FiniteIndex := by
  apply Subgroup.finiteIndex_iff.mpr
  have hdiv := (CongruenceSubgroup.Gamma0 N).index_map_dvd
    (show Function.Surjective modularPermHom from modularPerm_surjective)
  exact ne_zero_of_dvd_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := CongruenceSubgroup.Gamma0 N)) hdiv

instance (N : ℕ) [NeZero N] : Finite (Quotient (QuotientGroup.rightRel (Gamma0Perm N))) := by
  exact Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel (Gamma0Perm N)).symm

def rightCosetMul {G : Type*} [Group G] (L : Subgroup G) (g : G) :
    Quotient (QuotientGroup.rightRel L) → Quotient (QuotientGroup.rightRel L) :=
  Quotient.map' (· * g) (fun a b h => by
    change (QuotientGroup.rightRel L) a b at h
    rwa [QuotientGroup.rightRel_apply, mul_inv_rev, mul_assoc b, ← mul_assoc g, mul_inv_cancel, one_mul,
      ← QuotientGroup.rightRel_apply])

def rightCosetMulEquiv {G : Type*} [Group G] (L : Subgroup G) (g : G) :
    Quotient (QuotientGroup.rightRel L) ≃ Quotient (QuotientGroup.rightRel L) where
  toFun := rightCosetMul L g
  invFun := rightCosetMul L g⁻¹
  left_inv i := Quotient.inductionOn i (fun a => by
    change Quotient.mk _ ((a * g) * g⁻¹) = Quotient.mk _ a
    rw [mul_assoc, mul_inv_cancel, mul_one])
  right_inv i := Quotient.inductionOn i (fun a => by
    change Quotient.mk _ ((a * g⁻¹) * g) = Quotient.mk _ a
    rw [mul_assoc, inv_mul_cancel, mul_one])

  
theorem poincare_series_invariant {G X : Type*} [Group G] [MulAction G X] (L : Subgroup G) (φ : X → ℂ) (hφ : ∀ (h : L) x, φ (h • x) = φ x)
    (g : G) (x : X) :
    (∑' i, φ (rightCosetRep L i • (g • x))) = ∑' i, φ (rightCosetRep L i • x) := by
  let e := rightCosetMulEquiv L g
  calc
    _ = ∑' i, φ (rightCosetRep L (e i) • x) := by
      apply tsum_congr
      intro i
      have hi : Quotient.mk (QuotientGroup.rightRel L) (rightCosetRep L i * g) =
          Quotient.mk (QuotientGroup.rightRel L) (rightCosetRep L (e i)) := by
        calc
          _ = e (Quotient.mk _ (rightCosetRep L i)) := rfl
          _ = e i := congrArg e (Quotient.out_eq i)
          _ = _ := (Quotient.out_eq (e i)).symm
      let h : L := ⟨rightCosetRep L (e i) * (rightCosetRep L i * g)⁻¹,
        QuotientGroup.rightRel_apply.mp (Quotient.exact hi)⟩
      have hrel : (h : G) * (rightCosetRep L i * g) = rightCosetRep L (e i) := by
        dsimp only [h]
        simp [mul_assoc]
      calc
        _ = φ (h • ((rightCosetRep L i * g) • x)) := by rw [hφ, mul_smul]
        _ = _ := by
          change φ ((h : G) • ((rightCosetRep L i * g) • x)) = _
          rw [← mul_smul, hrel]
    _ = _ := e.tsum_eq (fun i : Quotient (QuotientGroup.rightRel L) => φ (rightCosetRep L i • x))

abbrev Gamma0VolumeTile (N : ℕ) := Quotient (QuotientGroup.rightRel (Gamma0Perm N))

 
 
def gamma0TileHorizontalTrace (N : ℕ) (F : ℍ → ℂ) (i : Gamma0VolumeTile N)
    {y : ℝ} (hy : 0 < y) (x : ℝ) : ℂ :=
  F (rightCosetRep (Gamma0Perm N) i • (⟨⟨x, y⟩, hy⟩ : ℍ))

theorem modular_T_smul_horizontal {y : ℝ} (hy : 0 < y) (x : ℝ) :
    modularPerm ModularGroup.T • (⟨⟨x, y⟩, hy⟩ : ℍ) = (⟨⟨x + 1, y⟩, hy⟩ : ℍ) := by
  rw [modularPerm_smul, ← zpow_one ModularGroup.T]
  apply UpperHalfPlane.ext
  apply Complex.ext
  · exact_mod_cast ModularGroup.re_T_zpow_smul (⟨⟨x, y⟩, hy⟩ : ℍ) (1 : ℤ)
  · exact ModularGroup.im_T_zpow_smul (⟨⟨x, y⟩, hy⟩ : ℍ) (1 : ℤ)

  
def cuspArcRadialPoint (z : ℍ) (t : ℝ) : ℍ := ⟨(Real.exp t : ℂ) * z, by
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  exact mul_pos (Real.exp_pos t) z.im_pos⟩

theorem modular_S_arcRadialPoint (z : ℍ) (t : ℝ) :
    modularPerm ModularGroup.S • cuspArcRadialPoint z t =
      cuspArcRadialPoint (modularPerm ModularGroup.S • z) (-t) := by
  have h (w : ℍ) : (↑(modularPerm ModularGroup.S • w) : ℂ) = (-(w : ℂ))⁻¹ := by
    rw [modularPerm_smul, UpperHalfPlane.modular_S_smul]
  apply UpperHalfPlane.ext
  rw [h]
  change (-(↑(Real.exp t) * (z : ℂ)))⁻¹ = ↑(Real.exp (-t)) * ↑(modularPerm ModularGroup.S • z)
  rw [h, Real.exp_neg, Complex.ofReal_inv, ← mul_neg, dyadicClosureGlobalMulInvRev, mul_comm]

theorem modular_S_unitArc_reflection (z : ℍ) (hz : Complex.normSq (z : ℂ) = 1) :
    (modularPerm ModularGroup.S • z).re = -z.re ∧ (modularPerm ModularGroup.S • z).im = z.im := by
  rw [modularPerm_smul, UpperHalfPlane.modular_S_smul]
  change ((-(z : ℂ))⁻¹).re = -z.re ∧ ((-(z : ℂ))⁻¹).im = z.im
  rw [Complex.inv_re, Complex.inv_im, Complex.normSq_neg, hz, Complex.neg_re, Complex.neg_im]
  simp

  
def gamma0TileArcTrace (N : ℕ) (F : ℍ → ℂ) (z : ℍ) (i : Gamma0VolumeTile N) (t : ℝ) : ℂ :=
  F (rightCosetRep (Gamma0Perm N) i • cuspArcRadialPoint z t)

  
def gamma0CoreArcFlux (N : ℕ) (F G : ℍ → ℂ)
    (DrF DrG : ℍ → Gamma0VolumeTile N → ℂ) (z : ℍ) : ℂ :=
  ∑' i, (gamma0TileArcTrace N F z i 0 * conj (DrG z i) -
    DrF z i * conj (gamma0TileArcTrace N G z i 0))

 
 
theorem gamma0_core_arc_flux_reverses (N : ℕ) [NeZero N]
    (F G : ℍ → ℂ) (hF : ∀ (g : Gamma0Perm N) z, F (g • z) = F z)
    (hG : ∀ (g : Gamma0Perm N) z, G (g • z) = G z)
    (DrF DrG : ℍ → Gamma0VolumeTile N → ℂ)
    (hDrF : ∀ z i, HasDerivAt (gamma0TileArcTrace N F z i) (DrF z i) 0)
    (hDrG : ∀ z i, HasDerivAt (gamma0TileArcTrace N G z i) (DrG z i) 0) (z : ℍ) :
    gamma0CoreArcFlux N F G DrF DrG (modularPerm ModularGroup.S • z) =
      -gamma0CoreArcFlux N F G DrF DrG z := by
  classical
  let _ : Fintype (Gamma0VolumeTile N) := Fintype.ofFinite _
  let z' := modularPerm ModularGroup.S • z
  let f := gamma0TileArcTrace N F
  let g := gamma0TileArcTrace N G
  let B (w : ℍ) (x t : ℝ) : ℂ := ∑ i, f w i x * conj (g w i t)
  let B₁ (w : ℍ) : ℂ := ∑ i, DrF w i * conj (g w i 0)
  let B₂ (w : ℍ) : ℂ := ∑ i, f w i 0 * conj (DrG w i)
  have hS (x t : ℝ) : B z' (-x) (-t) = B z x t := by
    let φ (p : ℍ × ℍ) : ℂ := F p.1 * conj (G p.2)
    have hφ (δ : Gamma0Perm N) (p : ℍ × ℍ) : φ (δ • p) = φ p := by
      change F (δ • p.1) * conj (G (δ • p.2)) = _
      rw [hF, hG]
    have h := poincare_series_invariant (Gamma0Perm N) φ hφ (modularPerm ModularGroup.S)
      (cuspArcRadialPoint z x, cuspArcRadialPoint z t)
    simpa only [z', B, f, g, φ, gamma0TileArcTrace, Prod.smul_fst, Prod.smul_snd,
      modular_S_arcRadialPoint, tsum_fintype] using h
  have h₁ (w : ℍ) : deriv (fun u => B w u 0) 0 = B₁ w := by
    apply HasDerivAt.deriv
    apply HasDerivAt.fun_sum
    intro i _
    exact (hDrF w i).mul_const _
  have h₂ (w : ℍ) : deriv (B w 0) 0 = B₂ w := by
    apply HasDerivAt.deriv
    apply HasDerivAt.fun_sum
    intro i _
    exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hDrG w i)).const_mul _
  have hS₁ (x : ℝ) : B z' (-x) 0 = B z x 0 := by simpa only [neg_zero] using hS x 0
  have hS₂ (t : ℝ) : B z' 0 (-t) = B z 0 t := by simpa only [neg_zero] using hS 0 t
  have hs₁ : -B₁ z' = B₁ z := by
    have h := congrArg (fun K : ℝ → ℂ => deriv K 0) (funext hS₁)
    change deriv (fun u => B z' (-u) 0) 0 = deriv (fun u => B z u 0) 0 at h
    rw [deriv_comp_neg (fun u => B z' u 0), neg_zero, h₁, h₁] at h
    exact h
  have hs₂ : -B₂ z' = B₂ z := by
    simpa only [deriv_comp_neg, neg_zero, h₂] using
      congrArg (fun K : ℝ → ℂ => deriv K 0) (funext hS₂)
  change gamma0CoreArcFlux N F G DrF DrG z' = _
  simp only [gamma0CoreArcFlux, tsum_fintype, Finset.sum_sub_distrib]
  change B₂ z' - B₁ z' = -(B₂ z - B₁ z)
  rw [← hs₁, ← hs₂]
  ring

def cuspCoreArcPoint (x : ℝ) : ℍ := upperFromCoordinates (x, Real.sqrt (1 - x ^ 2))

private theorem cuspCoreArcPoint_coords {x : ℝ} (hx : x ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    (cuspCoreArcPoint x : ℂ) = ⟨x, Real.sqrt (1 - x ^ 2)⟩ := by
  have h₁ : |x| ≤ 1 / 2 := abs_le.mpr hx
  have h₂ : x ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) h₁ 2
  have h₃ : 0 < 1 - x ^ 2 := by nlinarith only [h₂]
  unfold cuspCoreArcPoint upperFromCoordinates
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (Real.sqrt_pos.mpr h₃)]

theorem modular_S_cuspCoreArcPoint {x : ℝ} (hx : x ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    modularPerm ModularGroup.S • cuspCoreArcPoint x = cuspCoreArcPoint (-x) := by
  have hx' : -x ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hz : Complex.normSq (cuspCoreArcPoint x : ℂ) = 1 := by
    rw [cuspCoreArcPoint_coords hx, Complex.normSq_apply]
    change x * x + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) = 1
    have hh : x ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) 2
    rw [Real.mul_self_sqrt (by nlinarith only [hh])]
    ring
  have hr := modular_S_unitArc_reflection (cuspCoreArcPoint x) hz
  apply UpperHalfPlane.ext
  apply Complex.ext
  · change (modularPerm ModularGroup.S • cuspCoreArcPoint x).re = (cuspCoreArcPoint (-x)).re
    rw [hr.1]
    change -(cuspCoreArcPoint x : ℂ).re = (cuspCoreArcPoint (-x) : ℂ).re
    rw [cuspCoreArcPoint_coords hx, cuspCoreArcPoint_coords hx']
  · change (modularPerm ModularGroup.S • cuspCoreArcPoint x).im = (cuspCoreArcPoint (-x)).im
    rw [hr.2]
    change (cuspCoreArcPoint x : ℂ).im = (cuspCoreArcPoint (-x) : ℂ).im
    rw [cuspCoreArcPoint_coords hx, cuspCoreArcPoint_coords hx']
    change Real.sqrt (1 - x ^ 2) = Real.sqrt (1 - (-x) ^ 2)
    rw [neg_sq]

 
 
theorem gamma0_core_arc_integral_flux_cancel (N : ℕ) [NeZero N]
    (F G : ℍ → ℂ) (hF : ∀ (g : Gamma0Perm N) z, F (g • z) = F z)
    (hG : ∀ (g : Gamma0Perm N) z, G (g • z) = G z)
    (DrF DrG : ℍ → Gamma0VolumeTile N → ℂ)
    (hDrF : ∀ z i, HasDerivAt (gamma0TileArcTrace N F z i) (DrF z i) 0)
    (hDrG : ∀ z i, HasDerivAt (gamma0TileArcTrace N G z i) (DrG z i) 0) :
    (∫ x in (-(1 / 2) : ℝ)..(1 / 2), (Real.sqrt (1 - x ^ 2))⁻¹ •
      gamma0CoreArcFlux N F G DrF DrG (cuspCoreArcPoint x)) = 0 := by
  let B (x : ℝ) := (Real.sqrt (1 - x ^ 2))⁻¹ • gamma0CoreArcFlux N F G DrF DrG (cuspCoreArcPoint x)
  have hB (x : ℝ) (hx : x ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) : B (-x) = -B x := by
    dsimp only [B]
    rw [neg_sq, ← modular_S_cuspCoreArcPoint hx,
      gamma0_core_arc_flux_reverses N F G hF hG DrF DrG hDrF hDrG, smul_neg]
  have h₁ := intervalIntegral.integral_comp_neg (a := (-(1 / 2) : ℝ)) (b := (1 / 2 : ℝ)) B
  rw [neg_neg] at h₁
  have h₂ : (∫ x in (-(1 / 2) : ℝ)..(1 / 2), B (-x)) =
      ∫ x in (-(1 / 2) : ℝ)..(1 / 2), -B x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (-(1 / 2) : ℝ) ≤ 1 / 2)]
    exact hB
  rw [intervalIntegral.integral_neg] at h₂
  change (∫ x in (-(1 / 2) : ℝ)..(1 / 2), B x) = 0
  have h := h₁.symm.trans h₂
  linear_combination h / 2

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R10SpecTile

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R9MS
open Set MeasureTheory BilateralLocal.Petersson
open scoped UpperHalfPlane ComplexConjugate Pointwise MatrixGroups Function ENNReal
noncomputable section

 
 
theorem gamma0TileArcTrace_hasDerivAt_from_coordinates (N : ℕ) (i : Gamma0VolumeTile N)
    (F : ℍ → ℂ) {x : ℝ} (hx : x ∈ Icc (-(1 / 2) : ℝ) (1 / 2))
    (DF : (ℝ × ℝ) →L[ℝ] ℂ)
    (hF : HasFDerivAt (fun p => F (rightCosetRep (Gamma0Perm N) i • upperFromCoordinates p))
      DF (x, standardCoreHeight x)) :
    HasDerivAt (gamma0TileArcTrace N F (cuspCoreArcPoint x) i) (DF (x, standardCoreHeight x)) 0 := by
  let P (t : ℝ) : ℝ × ℝ := (Real.exp t * x, Real.exp t * standardCoreHeight x)
  have hP0 : P 0 = (x, standardCoreHeight x) := by simp [P]
  have hP : HasDerivAt P (x, standardCoreHeight x) 0 := by
    convert ((Real.hasDerivAt_exp 0).mul_const x).prodMk
      ((Real.hasDerivAt_exp 0).mul_const (standardCoreHeight x)) using 1
    simp
  have hRadial (t : ℝ) : upperFromCoordinates (P t) = cuspArcRadialPoint (cuspCoreArcPoint x) t := by
    have hp : 0 < (P t).2 := mul_pos (Real.exp_pos t) (standardCoreHeight_pos hx)
    rw [upperFromCoordinates, UpperHalfPlane.ofComplex_apply_of_im_pos hp]
    apply UpperHalfPlane.ext
    change (⟨(P t).1, (P t).2⟩ : ℂ) = (Real.exp t : ℂ) * (cuspCoreArcPoint x : ℂ)
    have hc : (cuspCoreArcPoint x : ℂ) = ⟨x, standardCoreHeight x⟩ := by
      unfold cuspCoreArcPoint upperFromCoordinates
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (standardCoreHeight_pos hx)]
      rfl
    rw [hc]
    apply Complex.ext <;>
      simp only [P, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, add_zero]
  rw [← hP0] at hF
  have hd := hF.comp_hasDerivAt 0 hP
  change HasDerivAt (fun t => F (rightCosetRep (Gamma0Perm N) i •
    cuspArcRadialPoint (cuspCoreArcPoint x) t)) _ _
  simpa only [Function.comp_def, hRadial] using hd

 
 
theorem greenFlux_radial_eq_cartesian (x y : ℝ) (f g : ℂ) (df dg : (ℝ × ℝ) →L[ℝ] ℂ) :
    (x • (f * conj (dg (1, 0)) - df (1, 0) * conj g) +
      y • (f * conj (dg (0, 1)) - df (0, 1) * conj g)) =
        f * conj (dg (x, y)) - df (x, y) * conj g := by
  rw [show (x, y) = x • ((1, 0) : ℝ × ℝ) + y • ((0, 1) : ℝ × ℝ) by ext <;> simp]
  simp only [df.map_add, dg.map_add, df.map_smul, dg.map_smul]
  simp only [Complex.real_smul, map_mul, map_add, Complex.conj_ofReal]
  ring

  
structure CoreFunctionData (Y : ℝ) where
  value : ℝ × ℝ → ℂ
  dValue : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℂ
  dX : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℂ
  dY : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℂ
  continuous_value : ContinuousOn value (standardCoreRegion Y)
  continuous_dValue : ContinuousOn dValue (standardCoreRegion Y)
  continuous_dX : ContinuousOn dX (standardCoreRegion Y)
  continuous_dY : ContinuousOn dY (standardCoreRegion Y)
  hasFDerivAt_value : ∀ p ∈ standardCoreRegion Y, HasFDerivAt value (dValue p) p
  hasFDerivAt_x : ∀ p ∈ standardCoreRegion Y, HasFDerivAt (fun q => dValue q (1, 0)) (dX p) p
  hasFDerivAt_y : ∀ p ∈ standardCoreRegion Y, HasFDerivAt (fun q => dValue q (0, 1)) (dY p) p

def CoreFunctionData.positiveLaplacian {Y : ℝ} (F : CoreFunctionData Y) (p : ℝ × ℝ) : ℂ :=
  -(p.2 : ℂ) ^ 2 * (F.dX p (1, 0) + F.dY p (0, 1))

def coreGreenFluxForDirection {Y : ℝ} (F G : CoreFunctionData Y) (v : ℝ × ℝ) (p : ℝ × ℝ) : ℂ :=
  F.value p * conj (G.dValue p v) - F.dValue p v * conj (G.value p)

private def coreGreenFluxDerivative {Y : ℝ} (F G : CoreFunctionData Y) (v : ℝ × ℝ)
    (DF DG : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℂ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℂ :=
  F.value p • (Complex.conjCLE.toContinuousLinearMap.comp (DG p)) + conj (G.dValue p v) • F.dValue p -
    (F.dValue p v • (Complex.conjCLE.toContinuousLinearMap.comp (G.dValue p)) + conj (G.value p) • DF p)

private theorem coreGreenFluxForDirection_continuousOn {Y : ℝ} (F G : CoreFunctionData Y) (v : ℝ × ℝ) :
    ContinuousOn (coreGreenFluxForDirection F G v) (standardCoreRegion Y) :=
  (F.continuous_value.mul (Complex.continuous_conj.comp_continuousOn
    (G.continuous_dValue.clm_apply continuousOn_const))).sub
    ((F.continuous_dValue.clm_apply continuousOn_const).mul
      (Complex.continuous_conj.comp_continuousOn G.continuous_value))

private theorem coreGreenFluxDerivative_continuousOn {Y : ℝ} (F G : CoreFunctionData Y) (v : ℝ × ℝ)
    {DF DG : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℂ} (hDF : ContinuousOn DF (standardCoreRegion Y))
    (hDG : ContinuousOn DG (standardCoreRegion Y)) :
    ContinuousOn (coreGreenFluxDerivative F G v DF DG) (standardCoreRegion Y) :=
  ((F.continuous_value.smul (continuousOn_const.clm_comp hDG)).add
    ((Complex.continuous_conj.comp_continuousOn (G.continuous_dValue.clm_apply continuousOn_const)).smul
      F.continuous_dValue)).sub
    (((F.continuous_dValue.clm_apply continuousOn_const).smul
      (continuousOn_const.clm_comp G.continuous_dValue)).add
    ((Complex.continuous_conj.comp_continuousOn G.continuous_value).smul hDF))

private theorem coreGreenFluxForDirection_hasFDerivAt {Y : ℝ} {p : ℝ × ℝ} (hp : p ∈ standardCoreRegion Y)
    (F G : CoreFunctionData Y) (v : ℝ × ℝ) {DF DG : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℂ}
    (hF : HasFDerivAt (fun q => F.dValue q v) (DF p) p)
    (hG : HasFDerivAt (fun q => G.dValue q v) (DG p) p) :
    HasFDerivAt (coreGreenFluxForDirection F G v) (coreGreenFluxDerivative F G v DF DG p) p :=
  ((F.hasFDerivAt_value p hp).mul (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp p hG)).sub
    (hF.mul (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp p (G.hasFDerivAt_value p hp)))

def coreGreenPlanarFlux {Y : ℝ} (F G : CoreFunctionData Y) : PlanarFlux (standardCoreRegion Y) where
  horizontal := coreGreenFluxForDirection F G (1, 0)
  vertical := coreGreenFluxForDirection F G (0, 1)
  dHorizontal := coreGreenFluxDerivative F G (1, 0) F.dX G.dX
  dVertical := coreGreenFluxDerivative F G (0, 1) F.dY G.dY
  continuous_horizontal := coreGreenFluxForDirection_continuousOn F G _
  continuous_vertical := coreGreenFluxForDirection_continuousOn F G _
  continuous_dHorizontal := coreGreenFluxDerivative_continuousOn F G _ F.continuous_dX G.continuous_dX
  continuous_dVertical := coreGreenFluxDerivative_continuousOn F G _ F.continuous_dY G.continuous_dY
  hasFDerivAt_horizontal p hp := coreGreenFluxForDirection_hasFDerivAt hp F G _
    (F.hasFDerivAt_x p hp) (G.hasFDerivAt_x p hp)
  hasFDerivAt_vertical p hp := coreGreenFluxForDirection_hasFDerivAt hp F G _
    (F.hasFDerivAt_y p hp) (G.hasFDerivAt_y p hp)

theorem coreGreen_divergence_eigen {Y : ℝ} {p : ℝ × ℝ} (F G : CoreFunctionData Y) {ell κ : ℂ}
    (hF : F.positiveLaplacian p = ell * F.value p)
    (hG : G.positiveLaplacian p = κ * G.value p) :
    p.2 ^ 2 • (coreGreenPlanarFlux F G).divergence p =
      (ell - conj κ) * (F.value p * conj (G.value p)) := by
  have hG' := congrArg (starRingEnd ℂ) hG
  simp only [CoreFunctionData.positiveLaplacian, map_mul, map_add, map_neg, map_pow, Complex.conj_ofReal] at hF hG'
  have hc (z : ℂ) : Complex.conjCLE.toContinuousLinearMap z = conj z := rfl
  simp only [PlanarFlux.divergence, coreGreenPlanarFlux, coreGreenFluxDerivative, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, hc, Complex.real_smul, Complex.ofReal_pow]
  linear_combination conj (G.value p) * hF - F.value p * hG'

  
theorem standardTruncatedCore_green {Y : ℝ} (hY : 1 ≤ Y) (F G : CoreFunctionData Y) {ell κ : ℂ}
    (hF : ∀ p ∈ standardCoreRegion Y, F.positiveLaplacian p = ell * F.value p)
    (hG : ∀ p ∈ standardCoreRegion Y, G.positiveLaplacian p = κ * G.value p) :
    (ell - conj κ) * (∫ z in standardTruncatedCore Y,
      F.value (upperCoordinates z) * conj (G.value (upperCoordinates z))) =
      (∫ y in standardCoreHeight (1 / 2)..Y, coreGreenFluxForDirection F G (1, 0) (1 / 2, y)) -
      (∫ y in standardCoreHeight (1 / 2)..Y, coreGreenFluxForDirection F G (1, 0) (-(1 / 2), y)) +
      ∫ x in (-(1 / 2) : ℝ)..(1 / 2), coreGreenFluxForDirection F G (0, 1) (x, Y) -
        (standardCoreHeight x)⁻¹ • coreGreenFluxForDirection F G (x, standardCoreHeight x) (x, standardCoreHeight x) := by
  rw [← integral_const_mul]
  have he : (∫ z in standardTruncatedCore Y, (ell - conj κ) *
      (F.value (upperCoordinates z) * conj (G.value (upperCoordinates z)))) =
      ∫ z in standardTruncatedCore Y, z.im ^ 2 • (coreGreenPlanarFlux F G).divergence (upperCoordinates z) := by
    apply setIntegral_congr_fun (standardTruncatedCore_measurableSet Y)
    intro z hz
    have hp : upperCoordinates z ∈ standardCoreRegion Y := by
      rw [← upperCoordinates_standardTruncatedCore Y]
      exact ⟨z, hz, rfl⟩
    exact (coreGreen_divergence_eigen F G (hF _ hp) (hG _ hp)).symm
  refine he.trans ((standardTruncatedCore_setIntegral_divergence hY _).trans ?_)
  refine (standardCoreRegion_divergence hY (coreGreenPlanarFlux F G)).trans ?_
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  simp only [coreGreenPlanarFlux]
  congr 2
  exact greenFlux_radial_eq_cartesian x (standardCoreHeight x) (F.value _) (G.value _) (F.dValue _) (G.dValue _)

def standardOpenTruncatedCore (Y : ℝ) : Set ℍ := ModularGroup.fdo ∩ UpperHalfPlane.im ⁻¹' Iic Y

theorem standardOpenTruncatedCore_ae_eq_closed (Y : ℝ) :
    standardOpenTruncatedCore Y =ᵐ[(volume : Measure ℍ)] standardTruncatedCore Y := by
  filter_upwards [modular_isFundamentalDomain.ae_covers] with z ⟨g, hg⟩
  constructor
  · rintro ⟨hz, hy⟩
    exact ⟨ModularGroup.fdo_subset_fd hz, hy⟩
  · rintro ⟨hz, hy⟩
    obtain ⟨a, rfl⟩ := modularPerm_surjective g
    rw [modularPerm_smul] at hg
    have hh : a⁻¹ • (a • z) ∈ ModularGroup.fd := by rw [inv_smul_smul]; exact hz
    rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fd hg hh with ha | ha
    · have ha' : a = 1 := inv_eq_one.mp ha
      exact ⟨by simpa only [ha', one_smul] using hg, hy⟩
    · have hs : a⁻¹ • (a • z) = a • z := by rw [ha, ModularGroup.SL_neg_smul, one_smul]
      rw [inv_smul_smul] at hs
      exact ⟨hs.symm ▸ hg, hy⟩

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R10SpecLocal

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R9MS
open Set MeasureTheory BilateralLocal.Petersson
open scoped UpperHalfPlane ComplexConjugate Pointwise MatrixGroups Function ENNReal
noncomputable section

def gamma0TilePullback (N : ℕ) (F : ℍ → ℂ) (i : Gamma0VolumeTile N) (x y : ℝ) : ℂ :=
  F (rightCosetRep (Gamma0Perm N) i • upperFromCoordinates (x, y))

  
structure AutomorphicGreenData (N : ℕ) (Y : Gamma0VolumeTile N → ℝ) where
  value : ℍ → ℂ
  invariant : ∀ (g : Gamma0Perm N) z, value (g • z) = value z
  tile : (i : Gamma0VolumeTile N) → CoreFunctionData (Y i)
  tile_value : ∀ i p, (tile i).value p = gamma0TilePullback N value i p.1 p.2
  radial_differentiable : ∀ z i, DifferentiableAt ℝ (gamma0TileArcTrace N value z i) 0

theorem automorphicGreenData_vertical_deriv {N : ℕ} {Y : Gamma0VolumeTile N → ℝ} (F : AutomorphicGreenData N Y)
    (i : Gamma0VolumeTile N) {x y : ℝ} (hp : (x, y) ∈ standardCoreRegion (Y i)) :
    deriv (gamma0TilePullback N F.value i x) y = (F.tile i).dValue (x, y) (0, 1) := by
  have h : HasDerivAt (fun t : ℝ => (x, t)) (0, 1) y := (hasDerivAt_const (x := y) x).prodMk (hasDerivAt_id y)
  have hd := ((F.tile i).hasFDerivAt_value _ hp).comp_hasDerivAt y h
  have he : (F.tile i).value ∘ (fun t : ℝ => (x, t)) = gamma0TilePullback N F.value i x := by
    funext t
    exact F.tile_value i (x, t)
  rw [he] at hd
  exact hd.deriv

theorem automorphicGreenData_horizontal_value {N : ℕ} {Y : Gamma0VolumeTile N → ℝ} (F : AutomorphicGreenData N Y)
    (i : Gamma0VolumeTile N) {x y : ℝ} (hy : 0 < y) :
    (F.tile i).value (x, y) = gamma0TileHorizontalTrace N F.value i hy x := by
  rw [F.tile_value]
  simp only [gamma0TilePullback, gamma0TileHorizontalTrace, upperFromCoordinates]
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨x, y⟩) hy]

theorem automorphicGreenData_horizontal_deriv {N : ℕ} {Y : Gamma0VolumeTile N → ℝ} (F : AutomorphicGreenData N Y)
    (i : Gamma0VolumeTile N) {x y : ℝ} (hy : 0 < y) (hp : (x, y) ∈ standardCoreRegion (Y i)) :
    deriv (gamma0TileHorizontalTrace N F.value i hy) x = (F.tile i).dValue (x, y) (1, 0) := by
  have h : HasDerivAt (fun t : ℝ => (t, y)) (1, 0) x := (hasDerivAt_id x).prodMk (hasDerivAt_const (x := x) y)
  have hd := ((F.tile i).hasFDerivAt_value _ hp).comp_hasDerivAt x h
  have he : (F.tile i).value ∘ (fun t : ℝ => (t, y)) = gamma0TileHorizontalTrace N F.value i hy := by
    funext t
    exact automorphicGreenData_horizontal_value F i hy
  rw [he] at hd
  exact hd.deriv

theorem automorphicGreenData_arc_value {N : ℕ} {Y : Gamma0VolumeTile N → ℝ} (F : AutomorphicGreenData N Y)
    (i : Gamma0VolumeTile N) (x : ℝ) :
    (F.tile i).value (x, standardCoreHeight x) = gamma0TileArcTrace N F.value (cuspCoreArcPoint x) i 0 := by
  rw [F.tile_value]
  have h (z : ℍ) : cuspArcRadialPoint z 0 = z := by
    apply UpperHalfPlane.ext
    change (Real.exp 0 : ℂ) * (z : ℂ) = z
    simp
  simp only [gamma0TilePullback, gamma0TileArcTrace, h, cuspCoreArcPoint, standardCoreHeight]

theorem automorphicGreenData_radial_deriv {N : ℕ} {Y : Gamma0VolumeTile N → ℝ} (F : AutomorphicGreenData N Y)
    (i : Gamma0VolumeTile N) {x : ℝ} (hx : x ∈ Icc (-(1 / 2) : ℝ) (1 / 2))
    (hp : (x, standardCoreHeight x) ∈ standardCoreRegion (Y i)) :
    deriv (gamma0TileArcTrace N F.value (cuspCoreArcPoint x) i) 0 =
      (F.tile i).dValue (x, standardCoreHeight x) (x, standardCoreHeight x) := by
  have he : (F.tile i).value = fun p : ℝ × ℝ =>
      F.value (rightCosetRep (Gamma0Perm N) i • upperFromCoordinates p) := by ext p; exact F.tile_value i p
  apply HasDerivAt.deriv
  apply gamma0TileArcTrace_hasDerivAt_from_coordinates N i F.value hx
  rw [← he]
  exact (F.tile i).hasFDerivAt_value _ hp

theorem greenFluxForDirection_continuous {Y : ℝ} (F G : CoreFunctionData Y) (v : ℝ × ℝ) :
    ContinuousOn (coreGreenFluxForDirection F G v) (standardCoreRegion Y) :=
  (F.continuous_value.mul (Complex.continuous_conj.comp_continuousOn
    (G.continuous_dValue.clm_apply continuousOn_const))).sub
    ((F.continuous_dValue.clm_apply continuousOn_const).mul
      (Complex.continuous_conj.comp_continuousOn G.continuous_value))

theorem coreGreenArc_intervalIntegrable {Y : ℝ} (hY : 1 ≤ Y) (F G : CoreFunctionData Y) :
    IntervalIntegrable (fun x => (standardCoreHeight x)⁻¹ • coreGreenFluxForDirection F G
      (x, standardCoreHeight x) (x, standardCoreHeight x)) volume (-(1 / 2)) (1 / 2) := by
  let I : Set ℝ := Icc (-(1 / 2)) (1 / 2)
  let p (x : ℝ) := (x, standardCoreHeight x)
  have hp (x : ℝ) (hx : x ∈ I) : p x ∈ standardCoreRegion Y :=
    ⟨hx, le_rfl, (standardCoreHeight_le_one x).trans hY⟩
  have hc : Continuous standardCoreHeight := by unfold standardCoreHeight; fun_prop
  have cp : Continuous p := continuous_id.prodMk hc
  have cv (H : CoreFunctionData Y) := H.continuous_value.comp cp.continuousOn hp
  have cd (H : CoreFunctionData Y) : ContinuousOn (fun x => H.dValue (p x) (p x)) I :=
    (H.continuous_dValue.comp cp.continuousOn hp).clm_apply cp.continuousOn
  have cf : ContinuousOn (fun x => coreGreenFluxForDirection F G (p x) (p x)) I :=
    ((cv F).mul (Complex.continuous_conj.comp_continuousOn (cd G))).sub
      ((cd F).mul (Complex.continuous_conj.comp_continuousOn (cv G)))
  exact ((hc.continuousOn.inv₀ fun _ hx => (standardCoreHeight_pos hx).ne').smul cf).intervalIntegrable_of_Icc
    (by norm_num)

theorem gamma0Core_circular_side {N : ℕ} [NeZero N] {Y : Gamma0VolumeTile N → ℝ} (hY : ∀ i, 1 ≤ Y i)
    (F G : AutomorphicGreenData N Y) :
    (∑' i : Gamma0VolumeTile N, ∫ x in (-(1 / 2) : ℝ)..(1 / 2),
      (standardCoreHeight x)⁻¹ • coreGreenFluxForDirection (F.tile i) (G.tile i)
        (x, standardCoreHeight x) (x, standardCoreHeight x)) = 0 := by
  classical
  let _ : Fintype (Gamma0VolumeTile N) := Fintype.ofFinite _
  let I : Set ℝ := Icc (-(1 / 2)) (1 / 2)
  let p (x : ℝ) := (x, standardCoreHeight x)
  let A (i : Gamma0VolumeTile N) (x : ℝ) := (standardCoreHeight x)⁻¹ •
    coreGreenFluxForDirection (F.tile i) (G.tile i) (p x) (p x)
  have hp (i : Gamma0VolumeTile N) (x : ℝ) (hx : x ∈ I) : p x ∈ standardCoreRegion (Y i) :=
    ⟨hx, le_rfl, (standardCoreHeight_le_one x).trans (hY i)⟩
  have hi (i : Gamma0VolumeTile N) : IntervalIntegrable (A i) volume (-(1 / 2)) (1 / 2) := by
    exact coreGreenArc_intervalIntegrable (hY i) (F.tile i) (G.tile i)
  let D (H : AutomorphicGreenData N Y) (z : ℍ) (i : Gamma0VolumeTile N) :=
    deriv (gamma0TileArcTrace N H.value z i) 0
  have hD (H : AutomorphicGreenData N Y) (z : ℍ) (i : Gamma0VolumeTile N) :
      HasDerivAt (gamma0TileArcTrace N H.value z i) (D H z i) 0 := (H.radial_differentiable z i).hasDerivAt
  have h := gamma0_core_arc_integral_flux_cancel N F.value G.value F.invariant G.invariant
    (D F) (D G) (hD F) (hD G)
  change (∑' i, ∫ x in (-(1 / 2) : ℝ)..(1 / 2), A i x) = 0
  simp only [tsum_fintype]
  rw [← intervalIntegral.integral_finsetSum (fun i _ => hi i)]
  refine (intervalIntegral.integral_congr ?_).trans h
  intro x hx
  rw [uIcc_of_le (by norm_num : (-(1 / 2) : ℝ) ≤ 1 / 2)] at hx
  have he (i : Gamma0VolumeTile N) :
      gamma0TileArcTrace N F.value (cuspCoreArcPoint x) i 0 * conj (D G (cuspCoreArcPoint x) i) -
        D F (cuspCoreArcPoint x) i * conj (gamma0TileArcTrace N G.value (cuspCoreArcPoint x) i 0) =
        coreGreenFluxForDirection (F.tile i) (G.tile i) (p x) (p x) := by
    rw [← automorphicGreenData_arc_value F i, ← automorphicGreenData_arc_value G i]
    rw [show D F (cuspCoreArcPoint x) i = _ from automorphicGreenData_radial_deriv F i hx (hp i x hx),
      show D G (cuspCoreArcPoint x) i = _ from automorphicGreenData_radial_deriv G i hx (hp i x hx)]
    rfl
  simp only [A, gamma0CoreArcFlux, tsum_fintype, ← Finset.smul_sum, he, standardCoreHeight]

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R10SpecMode

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R9MS
open Set MeasureTheory BilateralLocal.Petersson
open scoped UpperHalfPlane ComplexConjugate Pointwise MatrixGroups Function ENNReal
noncomputable section

private theorem oldformRadialCoordinates (z : ℍ) (t : ℝ) :
    upperFromCoordinates (Real.exp t * z.re, Real.exp t * z.im) = cuspArcRadialPoint z t := by
  have hp : 0 < Real.exp t * z.im := mul_pos (Real.exp_pos t) z.im_pos
  rw [upperFromCoordinates, UpperHalfPlane.ofComplex_apply_of_im_pos
    (z := ⟨Real.exp t * z.re, Real.exp t * z.im⟩) hp]
  apply UpperHalfPlane.ext
  apply Complex.ext
  · change Real.exp t * z.re = ((Real.exp t : ℂ) * (z : ℂ)).re
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rfl
  · change Real.exp t * z.im = ((Real.exp t : ℂ) * (z : ℂ)).im
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rfl

def positivePlane : Set (ℝ × ℝ) := { p | 0 < p.2 }

theorem positivePlane_open : IsOpen positivePlane :=
  isOpen_lt continuous_const continuous_snd

def dirDiff (F : ℝ × ℝ → ℂ) (u p : ℝ × ℝ) := fderiv ℝ F p u

def lap (F : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :=
  -(p.2 : ℂ) ^ 2 * (fderiv ℝ (dirDiff F (1,0)) p (1,0) + fderiv ℝ (dirDiff F (0,1)) p (0,1))

variable {N : ℕ} {f : ℍ → ℂ} {t : ℝ}

def onTile (f : ℍ → ℂ) (i : Gamma0VolumeTile N) (p : ℝ × ℝ) :=
  gamma0TilePullback N f i p.1 p.2

structure Mode (N : ℕ) (t : ℝ) (f : ℍ → ℂ) : Prop where
  invariant : ∀ g : Gamma0Perm N, ∀ z, f (g • z) = f z
  smooth : ∀ i : Gamma0VolumeTile N, ContDiffOn ℝ 2 (onTile f i) positivePlane
  eigen : ∀ i : Gamma0VolumeTile N, ∀ p ∈ positivePlane,
    lap (onTile f i) p = (1/4+(t:ℂ)^2)*onTile f i p

theorem Mode.diff (h : Mode N t f) (i : Gamma0VolumeTile N) (p : ℝ × ℝ) (hp : 0 < p.2) :
    DifferentiableAt ℝ (onTile f i) p :=
  ((h.smooth i).differentiableOn (by norm_num) p hp).differentiableAt
    (positivePlane_open.mem_nhds hp)

theorem Mode.continuous (h : Mode N t f) : Continuous f := by
  let i : Gamma0VolumeTile N := Quotient.mk (QuotientGroup.rightRel (Gamma0Perm N)) 1
  let a := rightCosetRep (Gamma0Perm N) i
  have hm : Continuous (fun z : ℍ => upperCoordinates (a⁻¹ • z)) :=
    (UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im).comp (continuous_const_smul _)
  have hc := (h.smooth i).continuousOn.comp_continuous hm
    (fun z => (a⁻¹ • z).im_pos)
  have he : onTile f i ∘ (fun z : ℍ => upperCoordinates (a⁻¹ • z)) = f := by
    funext z
    change f (a • upperFromCoordinates (upperCoordinates (a⁻¹ • z))) = _
    rw [upperFromCoordinates_upperCoordinates,smul_inv_smul]
  rwa [he] at hc

def Mode.restrict (h : Mode N t f) (i : Gamma0VolumeTile N) (Y : ℝ) :
    CoreFunctionData Y := by
  have hu : standardCoreRegion Y ⊆ positivePlane :=
    fun _ hp => (standardCoreHeight_pos hp.1).trans_le hp.2.1
  have hc : ContDiffOn ℝ 1 (fderiv ℝ (onTile f i)) positivePlane :=
    (h.smooth i).fderiv_of_isOpen positivePlane_open (by norm_num)
  have hd (u : ℝ × ℝ) : ContDiffOn ℝ 1 (dirDiff (onTile f i) u) positivePlane :=
    hc.clm_apply contDiffOn_const
  have hcd (u : ℝ × ℝ) :=
    ((hd u).continuousOn_fderiv_of_isOpen positivePlane_open le_rfl).mono hu
  have hfd (u p : ℝ × ℝ) (hp : p ∈ standardCoreRegion Y) :=
    (((hd u).differentiableOn_one p (hu hp)).differentiableAt
      (positivePlane_open.mem_nhds (hu hp))).hasFDerivAt
  exact ⟨onTile f i,fderiv ℝ (onTile f i),fderiv ℝ (dirDiff (onTile f i) (1,0)),
    fderiv ℝ (dirDiff (onTile f i) (0,1)),(h.smooth i).continuousOn.mono hu,
    hc.continuousOn.mono hu,hcd _,hcd _,fun p hp => (h.diff i p (hu hp)).hasFDerivAt,
    hfd _,hfd _⟩

def Mode.greenData (h : Mode N t f) (Y : Gamma0VolumeTile N → ℝ) :
    AutomorphicGreenData N Y := by
  refine ⟨f,h.invariant,fun i => h.restrict i (Y i),fun _ _ => rfl,?_⟩
  intro z i
  let T (s : ℝ) := (Real.exp s * z.re, Real.exp s * z.im)
  have hT : DifferentiableAt ℝ T 0 := by dsimp only [T]; fun_prop
  have hp : 0 < (T 0).2 := mul_pos (Real.exp_pos 0) z.im_pos
  have hd := (h.diff i (T 0) hp).comp 0 hT
  have he : onTile f i ∘ T = gamma0TileArcTrace N f z i := by
    funext s
    change f (rightCosetRep (Gamma0Perm N) i • upperFromCoordinates (T s)) =
      f (rightCosetRep (Gamma0Perm N) i • cuspArcRadialPoint z s)
    rw [oldformRadialCoordinates]
  rwa [he] at hd

theorem Mode.greenData_eigen (h : Mode N t f) (Y : Gamma0VolumeTile N → ℝ)
    (i : Gamma0VolumeTile N) (p : ℝ × ℝ) (hp : p ∈ standardCoreRegion (Y i)) :
    ((h.greenData Y).tile i).positiveLaplacian p =
      (1/4+(t:ℂ)^2)*((h.greenData Y).tile i).value p :=
  h.eigen i p ((standardCoreHeight_pos hp.1).trans_le hp.2.1)

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R10SpecConformal

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R9MS
open Complex Filter Set MeasureTheory BilateralLocal.Petersson
open scoped Topology UpperHalfPlane ComplexConjugate Pointwise MatrixGroups Function ENNReal
noncomputable section

def cuspPositiveLaplacianAt (F : ℍ → ℂ) (z : ℍ) : ℂ :=
  let G := F ∘ UpperHalfPlane.ofComplex
  (-(z.im ^ 2) : ℝ) • (fderiv ℝ (fun x => fderiv ℝ G x 1) z 1 + fderiv ℝ (fun x => fderiv ℝ G x I) z I)

private theorem complex_trace_mul (B : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℂ) (a : ℂ) :
    B a a + B (a * I) (a * I) = Complex.normSq a • (B 1 1 + B I I) := by
  have ha : a = a.re • (1 : ℂ) + a.im • I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have haI : a * I = (-a.im) • (1 : ℂ) + a.re • I := by
    apply Complex.ext <;> simp [Complex.real_smul, Complex.mul_re, Complex.mul_im]
  calc
    _ = B (a.re • (1 : ℂ) + a.im • I) (a.re • (1 : ℂ) + a.im • I) +
        B ((-a.im) • (1 : ℂ) + a.re • I) ((-a.im) • (1 : ℂ) + a.re • I) :=
      congrArg₂ (fun v w => B v v + B w w) ha haI
    _ = _ := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
      simp only [Complex.normSq_apply, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]
      ring

def complexPlaneSecondTrace (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  fderiv ℝ (fun x => fderiv ℝ F x 1) z 1 + fderiv ℝ (fun x => fderiv ℝ F x I) z I

private theorem complexPlaneSecondTrace_eq (F : ℂ → ℂ) {z : ℂ}
    (hF : DifferentiableAt ℝ (fderiv ℝ F) z) :
    complexPlaneSecondTrace F z =
      fderiv ℝ (fderiv ℝ F) z 1 1 + fderiv ℝ (fderiv ℝ F) z I I := by
  unfold complexPlaneSecondTrace
  simp [fderiv_clm_apply hF (differentiableAt_const _)]

private theorem complexPlaneSecondDerivative_comp {F G : ℂ → ℂ} {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (hF : ContDiffOn ℝ 2 F U) (hG : AnalyticOnNhd ℂ G V) (hGU : MapsTo G V U) {z : ℂ} (hz : z ∈ V) (v : ℂ) :
    fderiv ℝ (fun w => fderiv ℝ (F ∘ G) w v) z v =
      fderiv ℝ (fderiv ℝ F) (G z) (deriv G z * v) (deriv G z * v) +
        fderiv ℝ F (G z) (deriv (deriv G) z * v * v) := by
  have hFG (w : ℂ) (hw : w ∈ V) : DifferentiableAt ℝ F (G w) :=
    (hF.contDiffAt (hU.mem_nhds (hGU hw))).differentiableAt (by decide)
  have hD (w : ℂ) (hw : w ∈ V) : HasDerivAt G (deriv G w) w :=
    (hG w hw).differentiableAt.hasDerivAt
  have hEq : (fun w => fderiv ℝ (F ∘ G) w v) =ᶠ[𝓝 z]
      (fun w => fderiv ℝ F (G w) (deriv G w * v)) := by
    filter_upwards [hV.mem_nhds hz] with w hw
    have hDG := (hD w hw).hasFDerivAt.restrictScalars ℝ
    rw [fderiv_comp w (hFG w hw) hDG.differentiableAt, hDG.fderiv]
    simp [mul_comm]
  have hFF : DifferentiableAt ℝ (fderiv ℝ F) (G z) := by
    exact ((hF.fderiv_of_isOpen hU (show (1 : WithTop ℕ∞) + 1 ≤ 2 by decide)).contDiffAt
      (hU.mem_nhds (hGU hz))).differentiableAt (by decide)
  have hA := hFF.hasFDerivAt.comp z ((hD z hz).hasFDerivAt.restrictScalars ℝ)
  have hDeriv : HasDerivAt (deriv G) (deriv (deriv G) z) z :=
    (hG z hz).deriv.differentiableAt.hasDerivAt
  have hB := (hDeriv.mul_const v).hasFDerivAt.restrictScalars ℝ
  have hProd := (hA.clm_apply hB).fderiv
  simp only [Function.comp_apply] at hProd
  rw [hEq.fderiv_eq, hProd]
  simp [mul_comm v, add_comm]

theorem complexPlaneSecondTrace_comp_analytic {F G : ℂ → ℂ} {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (hF : ContDiffOn ℝ 2 F U) (hG : AnalyticOnNhd ℂ G V) (hGU : MapsTo G V U) {z : ℂ} (hz : z ∈ V) :
    complexPlaneSecondTrace (F ∘ G) z = Complex.normSq (deriv G z) • complexPlaneSecondTrace F (G z) := by
  have hFF : DifferentiableAt ℝ (fderiv ℝ F) (G z) :=
    ((hF.fderiv_of_isOpen hU (show (1 : WithTop ℕ∞) + 1 ≤ 2 by decide)).contDiffAt
      (hU.mem_nhds (hGU hz))).differentiableAt (by decide)
  rw [complexPlaneSecondTrace_eq F hFF, complexPlaneSecondTrace,
    complexPlaneSecondDerivative_comp hU hV hF hG hGU hz,
    complexPlaneSecondDerivative_comp hU hV hF hG hGU hz]
  simp only [mul_one, mul_assoc, Complex.I_mul_I, mul_neg, map_neg]
  rw [show ∀ a b c : ℂ, a + b + (c + -b) = a + c from by intros; ring]
  exact complex_trace_mul (fderiv ℝ (fderiv ℝ F) (G z)).toLinearMap₁₂ (deriv G z)

private def cuspModularComplex (g : SL(2, ℤ)) (z : ℂ) : ℂ :=
  ((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * z + (g 1 1 : ℂ))

private theorem cuspModularComplex_coe (g : SL(2, ℤ)) (z : ℍ) : cuspModularComplex g z = ↑(g • z : ℍ) := by
  rw [ModularGroup.sl_moeb, UpperHalfPlane.coe_smul_of_det_pos (by simp), modular_denominator]
  simp [cuspModularComplex, UpperHalfPlane.num, Matrix.SpecialLinearGroup.toGL]

private theorem cuspModularComplex_hasDerivAt (g : SL(2, ℤ)) (z : ℍ) :
    HasDerivAt (cuspModularComplex g) ((UpperHalfPlane.denom (g : GL (Fin 2) ℝ) z) ^ 2)⁻¹ (z : ℂ) := by
  have hDen := UpperHalfPlane.denom_ne_zero (g : GL (Fin 2) ℝ) z
  rw [modular_denominator] at hDen ⊢
  have hDet : (g 0 0 : ℂ) * (g 1 1 : ℂ) - (g 0 1 : ℂ) * (g 1 0 : ℂ) = 1 := by
    exact_mod_cast (show g 0 0 * g 1 1 - g 0 1 * g 1 0 = (1 : ℤ) from
      (Matrix.det_fin_two g.val).symm.trans g.property)
  unfold cuspModularComplex
  have hA := ((hasDerivAt_id (z : ℂ)).const_mul (g 0 0 : ℂ)).add_const (g 0 1 : ℂ)
  have hB := ((hasDerivAt_id (z : ℂ)).const_mul (g 1 0 : ℂ)).add_const (g 1 1 : ℂ)
  have hNum : (g 0 0 : ℂ) * ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) -
      ((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) * (g 1 0 : ℂ) = 1 := by linear_combination hDet
  simpa only [Pi.div_def, mul_one, id_eq, hNum, one_div] using hA.div hB hDen

private theorem cuspModularComplex_analytic (g : SL(2, ℤ)) :
    AnalyticOnNhd ℂ (cuspModularComplex g) {w : ℂ | 0 < w.im} := by
  intro w hw
  let z : ℍ := ⟨w, hw⟩
  have hDen := UpperHalfPlane.denom_ne_zero (g : GL (Fin 2) ℝ) z
  rw [modular_denominator] at hDen
  unfold cuspModularComplex
  have hA : AnalyticAt ℂ (fun x : ℂ => (g 0 0 : ℂ) * x + (g 0 1 : ℂ)) w :=
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  have hB : AnalyticAt ℂ (fun x : ℂ => (g 1 0 : ℂ) * x + (g 1 1 : ℂ)) w :=
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  exact hA.div hB hDen

private theorem cuspModularComplex_maps (g : SL(2, ℤ)) :
    MapsTo (cuspModularComplex g) {w : ℂ | 0 < w.im} {w : ℂ | 0 < w.im} := by
  intro w hw
  let z : ℍ := ⟨w, hw⟩
  change 0 < (cuspModularComplex g (z : ℂ)).im
  rw [cuspModularComplex_coe]
  exact (g • z).im_pos

private theorem cuspModularComplex_pullback_eqOn (F : ℍ → ℂ) (g : SL(2, ℤ)) :
    EqOn ((F ∘ UpperHalfPlane.ofComplex) ∘ cuspModularComplex g)
      ((fun z : ℍ => F (g • z)) ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im} := by
  intro w hw
  let z : ℍ := ⟨w, hw⟩
  change F (UpperHalfPlane.ofComplex (cuspModularComplex g (z : ℂ))) = F (g • UpperHalfPlane.ofComplex (z : ℂ))
  rw [cuspModularComplex_coe, UpperHalfPlane.ofComplex_apply_of_im_pos (g • z).im_pos,
    UpperHalfPlane.ofComplex_apply_of_im_pos z.im_pos]

theorem contDiffOn_cuspModularPullback (F : ℍ → ℂ)
    (hF : ContDiffOn ℝ 2 (F ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im}) (g : SL(2, ℤ)) :
    ContDiffOn ℝ 2 ((fun z : ℍ => F (g • z)) ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im} := by
  have hc : ContDiffOn ℝ 2 (cuspModularComplex g) {w : ℂ | 0 < w.im} := by
    intro w hw
    have hd : ContDiffAt ℂ 2 (cuspModularComplex g) w := (cuspModularComplex_analytic g w hw).contDiffAt
    exact (hd.restrict_scalars ℝ).contDiffWithinAt
  exact (hF.comp hc (cuspModularComplex_maps g)).congr (cuspModularComplex_pullback_eqOn F g).symm

theorem cuspPositiveLaplacianAt_modularPullback (F : ℍ → ℂ)
    (hF : ContDiffOn ℝ 2 (F ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im}) (g : SL(2, ℤ)) (z : ℍ) :
    cuspPositiveLaplacianAt (fun w => F (g • w)) z = cuspPositiveLaplacianAt F (g • z) := by
  have hU : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hz : (z : ℂ) ∈ {w : ℂ | 0 < w.im} := z.im_pos
  have hEq : ((F ∘ UpperHalfPlane.ofComplex) ∘ cuspModularComplex g) =ᶠ[𝓝 (z : ℂ)]
      ((fun w : ℍ => F (g • w)) ∘ UpperHalfPlane.ofComplex) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact cuspModularComplex_pullback_eqOn F g hw
  have hd (v : ℂ) : (fun w => fderiv ℝ ((F ∘ UpperHalfPlane.ofComplex) ∘ cuspModularComplex g) w v) =ᶠ[𝓝 (z : ℂ)]
      (fun w => fderiv ℝ ((fun w : ℍ => F (g • w)) ∘ UpperHalfPlane.ofComplex) w v) :=
    (hEq.fderiv (𝕜 := ℝ)).mono (fun _ h => congrArg (fun A : ℂ →L[ℝ] ℂ => A v) h)
  have hTrace : complexPlaneSecondTrace (((fun w : ℍ => F (g • w))) ∘ UpperHalfPlane.ofComplex) z =
      complexPlaneSecondTrace ((F ∘ UpperHalfPlane.ofComplex) ∘ cuspModularComplex g) z := by
    unfold complexPlaneSecondTrace
    rw [(hd 1).fderiv_eq, (hd I).fderiv_eq]
  have hNorm : (g • z).im ^ 2 = z.im ^ 2 * Complex.normSq (deriv (cuspModularComplex g) z) := by
    rw [ModularGroup.im_smul_eq_div_normSq, (cuspModularComplex_hasDerivAt g z).deriv, map_inv₀, map_pow]
    ring
  change (-(z.im ^ 2) : ℝ) • complexPlaneSecondTrace ((fun w : ℍ => F (g • w)) ∘ UpperHalfPlane.ofComplex) z =
    (-((g • z).im ^ 2) : ℝ) • complexPlaneSecondTrace (F ∘ UpperHalfPlane.ofComplex) ((g • z : ℍ) : ℂ)
  rw [hTrace, complexPlaneSecondTrace_comp_analytic hU hU hF (cuspModularComplex_analytic g)
    (cuspModularComplex_maps g) hz, cuspModularComplex_coe, ← mul_smul, neg_mul, ← hNorm]

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R10SpecAmbient

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R9MS
open Complex Set MeasureTheory Filter BilateralLocal.Petersson
open scoped UpperHalfPlane MatrixGroups Topology
noncomputable section

structure Ambient (N : ℕ) (t : ℝ) (f : ℍ → ℂ) : Prop where
  invariant : ∀ g : Gamma0Perm N, ∀ z, f (g • z) = f z
  smooth : ContDiffOn ℝ 2 (f ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im}
  eigen : ∀ z, cuspPositiveLaplacianAt f z = (1/4+(t:ℂ)^2)*f z

variable {N : ℕ} {f : ℍ → ℂ} {t : ℝ}

theorem realPlane (F : ℂ → ℂ) (hF : ContDiffOn ℝ 2 F {w : ℂ | 0 < w.im}) :
    let T := Complex.equivRealProdCLM.symm.toContinuousLinearMap
    ContDiffOn ℝ 2 (F ∘ T) positivePlane ∧
      ∀ p ∈ positivePlane, lap (F ∘ T) p =
        (-(p.2 ^ 2) : ℝ) • complexPlaneSecondTrace F (T p) := by
  intro T
  let U : Set ℂ := {w | 0 < w.im}
  let H (v : ℂ) (z : ℂ) := fderiv ℝ F z v
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hT₁ : T (1, 0) = 1 := by apply Complex.ext <;> rfl
  have hT₂ : T (0, 1) = I := by apply Complex.ext <;> rfl
  have hMap : MapsTo T positivePlane U := fun _ hp => hp
  refine ⟨hF.comp T.contDiff.contDiffOn hMap, ?_⟩
  intro p hp
  have hd (u : ℝ × ℝ) :
      fderiv ℝ (dirDiff (F ∘ T) u) p = (fderiv ℝ (H (T u)) (T p)).comp T := by
    have he : dirDiff (F ∘ T) u =ᶠ[𝓝 p] H (T u) ∘ T := by
      filter_upwards [positivePlane_open.mem_nhds hp] with q hq
      have hf := ((hF.contDiffAt (hU.mem_nhds (hMap hq))).differentiableAt
        (by decide)).hasFDerivAt.comp q T.hasFDerivAt
      rw [dirDiff,hf.fderiv]
      rfl
    have hH : ContDiffOn ℝ 1 (H (T u)) U :=
      (hF.fderiv_of_isOpen hU (show (1 : WithTop ℕ∞) + 1 ≤ 2 by decide)).clm_apply contDiffOn_const
    rw [he.fderiv_eq]
    exact (((hH.contDiffAt (hU.mem_nhds (hMap hp))).differentiableAt
      (by decide)).hasFDerivAt.comp p T.hasFDerivAt).fderiv
  rw [lap,hd,hd]
  simp only [ContinuousLinearMap.comp_apply,hT₁,hT₂,H,complexPlaneSecondTrace,
    Complex.real_smul,Complex.ofReal_neg,Complex.ofReal_pow]

theorem Ambient.modular (h : Ambient N t f) (g : SL(2, ℤ)) :
    let G := fun p => f (g • upperFromCoordinates p)
    ContDiffOn ℝ 2 G positivePlane ∧
      ∀ p ∈ positivePlane, lap G p = (1/4+(t:ℂ)^2)*G p := by
  intro G
  have hG := realPlane _ (contDiffOn_cuspModularPullback f h.smooth g)
  refine ⟨hG.1,fun p hp => ?_⟩
  let z : ℍ := ⟨⟨p.1,p.2⟩,hp⟩
  have hz : upperFromCoordinates p = z :=
    UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨p.1,p.2⟩) hp
  have he : lap G p = cuspPositiveLaplacianAt (fun w => f (g • w)) z := hG.2 p hp
  rw [he,cuspPositiveLaplacianAt_modularPullback f h.smooth,h.eigen]
  change _ = _ * f (g • upperFromCoordinates p)
  rw [hz]

theorem Ambient.mode (h : Ambient N t f) : Mode N t f := by
  have ht (i : Gamma0VolumeTile N) :
      ContDiffOn ℝ 2 (onTile f i) positivePlane ∧
        ∀ p ∈ positivePlane, lap (onTile f i) p = (1/4+(t:ℂ)^2)*onTile f i p := by
    obtain ⟨g,hg⟩ := modularPerm_surjective (rightCosetRep (Gamma0Perm N) i)
    unfold onTile gamma0TilePullback
    rw [← hg]
    exact h.modular g
  exact ⟨h.invariant,fun i => (ht i).1,fun i => (ht i).2⟩

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R10SpecSide

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R9MS
open Set MeasureTheory BilateralLocal.Petersson
open scoped UpperHalfPlane ComplexConjugate Pointwise MatrixGroups
noncomputable section

variable {N : ℕ} {Y : Gamma0VolumeTile N → ℝ}

def turn (N : ℕ) : Equiv.Perm (Gamma0VolumeTile N) :=
  rightCosetMulEquiv (Gamma0Perm N) (modularPerm ModularGroup.T)

theorem tile_eval {f : ℍ → ℂ} (hf : ∀ g : Gamma0Perm N, ∀ z, f (g • z) = f z)
    (i : Gamma0VolumeTile N) (g : ModularPermGroup)
    (hg : Quotient.mk (QuotientGroup.rightRel (Gamma0Perm N)) g = i) (z : ℍ) :
    f (rightCosetRep (Gamma0Perm N) i • z) = f (g • z) := by
  let a := rightCosetRep (Gamma0Perm N) i
  let h : Gamma0Perm N := ⟨a*g⁻¹,
    QuotientGroup.rightRel_apply.mp (Quotient.exact (hg.trans (Quotient.out_eq i).symm))⟩
  have he : (h : ModularPermGroup) * g = a := inv_mul_cancel_right _ _
  have hi := hf h (g • z)
  change f ((h : ModularPermGroup) • (g • z)) = _ at hi
  rw [← mul_smul,he] at hi
  exact hi

theorem horizontal_step (F : AutomorphicGreenData N Y) (i : Gamma0VolumeTile N)
    {y : ℝ} (hy : 0 < y) :
    gamma0TileHorizontalTrace N F.value (turn N i) hy =
      (fun x => gamma0TileHorizontalTrace N F.value i hy (x + 1)) := by
  let a := rightCosetRep (Gamma0Perm N) i
  have hh : Quotient.mk (QuotientGroup.rightRel (Gamma0Perm N)) (a*modularPerm ModularGroup.T) =
      turn N i := congrArg (turn N) (Quotient.out_eq i)
  funext x
  unfold gamma0TileHorizontalTrace
  rw [tile_eval F.invariant _ _ hh, mul_smul, modular_T_smul_horizontal]

theorem gamma0Core_vertical_sides (hY : ∀ i, 1 ≤ Y i)
    (hT : ∀ i, Y (turn N i) = Y i)
    (F G : AutomorphicGreenData N Y) :
    (∑' i : Gamma0VolumeTile N, ∫ y in standardCoreHeight (1 / 2)..Y i,
      coreGreenFluxForDirection (F.tile i) (G.tile i) (1, 0) (1 / 2, y)) =
    (∑' i : Gamma0VolumeTile N, ∫ y in standardCoreHeight (1 / 2)..Y i,
      coreGreenFluxForDirection (F.tile i) (G.tile i) (1, 0) (-(1 / 2), y)) := by
  refine Eq.trans ?_ ((turn N).tsum_eq (fun i =>
    ∫ y in standardCoreHeight (1 / 2)..Y i,
      coreGreenFluxForDirection (F.tile i) (G.tile i) (1, 0) (-(1 / 2), y)))
  apply tsum_congr
  intro i
  refine Eq.trans ?_ (congrArg (fun b => ∫ y in standardCoreHeight (1 / 2)..b,
    coreGreenFluxForDirection (F.tile (turn N i)) (G.tile (turn N i)) (1, 0) (-(1 / 2), y))
    (hT i).symm)
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le ((standardCoreHeight_le_one _).trans (hY i))] at hy
  have hu : (-(1 / 2) : ℝ) ≤ 1 / 2 := by norm_num
  have hy0 : 0 < y := (standardCoreHeight_pos (right_mem_Icc.mpr hu)).trans_le hy.1
  have hr : (1/2,y) ∈ standardCoreRegion (Y i) := ⟨right_mem_Icc.mpr hu,hy⟩
  have hl : (-(1/2),y) ∈ standardCoreRegion (Y (turn N i)) := by
    refine ⟨left_mem_Icc.mpr hu, ?_⟩
    simpa only [hT,standardCoreHeight,neg_sq] using hy
  simp only [coreGreenFluxForDirection]
  rw [automorphicGreenData_horizontal_value F _ hy0,
    automorphicGreenData_horizontal_value G _ hy0,
    automorphicGreenData_horizontal_value F _ hy0,
    automorphicGreenData_horizontal_value G _ hy0,
    ← automorphicGreenData_horizontal_deriv F _ hy0 hr,
    ← automorphicGreenData_horizontal_deriv G _ hy0 hr,
    ← automorphicGreenData_horizontal_deriv F _ hy0 hl,
    ← automorphicGreenData_horizontal_deriv G _ hy0 hl,
    horizontal_step,horizontal_step,deriv_comp_add_const,deriv_comp_add_const,
    show (-(1/2):ℝ)+1 = 1/2 by norm_num]
  simp only [show (-(1/2):ℝ)+1 = 1/2 by norm_num]

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R10SpecVolume

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R9MS
open Set MeasureTheory BilateralLocal.Petersson
open scoped UpperHalfPlane ComplexConjugate Pointwise MatrixGroups Function ENNReal
noncomputable section

private theorem modular_fd_im_lower {z : ℍ} (hz : z ∈ ModularGroup.fd) : (1 / 2 : ℝ) ≤ z.im := by
  have hRe : |z.re| ≤ 1 / 2 := hz.2
  have hSq := hz.1
  change 1 ≤ Complex.normSq (z : ℂ) at hSq
  rw [Complex.normSq_apply] at hSq
  by_contra! hy
  have hReSq := pow_le_pow_left₀ (abs_nonneg z.re) hRe 2
  have hImSq := pow_le_pow_left₀ z.im_pos.le hy.le 2
  rw [sq_abs] at hReSq
  change 1 ≤ z.re * z.re + z.im * z.im at hSq
  nlinarith only [hSq, hReSq, hImSq]

theorem modular_truncated_isCompact (Y : ℝ) :
    IsCompact (ModularGroup.fd ∩ UpperHalfPlane.im ⁻¹' Iic Y) := by
  let R := Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc (1 / 2 : ℝ) Y
  let K := Complex.equivRealProdCLM.symm '' R
  let A := {z : ℂ | 1 ≤ Complex.normSq z}
  have hA : IsClosed A := isClosed_le continuous_const Complex.continuous_normSq
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  rw [UpperHalfPlane.isEmbedding_coe.isCompact_iff]
  have hImage : (fun z : ℍ => (z : ℂ)) '' (ModularGroup.fd ∩ UpperHalfPlane.im ⁻¹' Iic Y) = K ∩ A := by
    ext w
    constructor
    · rintro ⟨z, ⟨hz, hY⟩, rfl⟩
      refine ⟨⟨(z.re, z.im), ⟨abs_le.mp hz.2, modular_fd_im_lower hz, hY⟩, ?_⟩, hz.1⟩
      exact Complex.ext (by rfl) (by rfl)
    · rintro ⟨⟨p, ⟨hp, hy⟩, rfl⟩, hw⟩
      let w : ℂ := Complex.equivRealProdCLM.symm p
      have hIm : w.im = p.2 := rfl
      have hz : 0 < w.im := by rw [hIm]; exact (by norm_num : (0 : ℝ) < 1 / 2).trans_le hy.1
      exact ⟨⟨w, hz⟩, ⟨⟨hw, abs_le.mpr hp⟩, hy.2⟩, rfl⟩
  rw [hImage]
  exact hK.inter_right hA

def gamma0TruncatedVolumeCore (N : ℕ) (Y : Gamma0VolumeTile N → ℝ) : Set ℍ :=
  ⋃ i, rightCosetRep (Gamma0Perm N) i • standardOpenTruncatedCore (Y i)

 
 
theorem gamma0TruncatedVolumeCore_setIntegral_tiles (N : ℕ) [NeZero N] (Y : Gamma0VolumeTile N → ℝ) (F : ℍ → ℂ)
    (hF : IntegrableOn F (gamma0TruncatedVolumeCore N Y) volume) :
    (∫ z in gamma0TruncatedVolumeCore N Y, F z) =
      ∑' i : Gamma0VolumeTile N, ∫ z in standardTruncatedCore (Y i),
        F (rightCosetRep (Gamma0Perm N) i • z) := by
  let D (i : Gamma0VolumeTile N) := standardOpenTruncatedCore (Y i)
  let a := rightCosetRep (Gamma0Perm N)
  have hD (i : Gamma0VolumeTile N) : MeasurableSet (D i) := ModularGroup.isOpen_fdo.measurableSet.inter
    (UpperHalfPlane.continuous_im.measurable measurableSet_Iic)
  have hDi (i : Gamma0VolumeTile N) : MeasurableSet (a i • D i) := (hD i).const_smul _
  have hInj : Function.Injective a := by
    intro i j hij
    have h := congrArg (Quotient.mk (QuotientGroup.rightRel (Gamma0Perm N))) hij
    exact (Quotient.out_eq i).symm.trans (h.trans (Quotient.out_eq j))
  have hT : Pairwise (AEDisjoint (volume : Measure ℍ) on fun i => a i • D i) := by
    intro i j hij
    exact (modular_isFundamentalDomain.aedisjoint (hInj.ne hij)).mono
      (smul_set_mono inter_subset_left) (smul_set_mono inter_subset_left)
  unfold gamma0TruncatedVolumeCore at hF ⊢
  rw [integral_iUnion_ae (fun i => (hDi i).nullMeasurableSet) hT hF]
  apply tsum_congr
  intro i
  calc
    _ = ∫ z in D i, F (a i • z) := (measurePreserving_smul (a i) (volume : Measure ℍ)).setIntegral_image_emb
      (measurableEmbedding_const_smul _) F (D i)
    _ = _ := by rw [Measure.restrict_congr_set (standardOpenTruncatedCore_ae_eq_closed (Y i))]

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R10SpecVariable

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R9MS
open Set MeasureTheory BilateralLocal.Petersson
open scoped UpperHalfPlane ComplexConjugate Pointwise MatrixGroups Function ENNReal
noncomputable section

def verticalGreenDensity (F G : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  F x y * conj (deriv (G x) y) - deriv (F x) y * conj (G x y)

theorem gamma0_truncated_green {N : ℕ} [NeZero N] {Y : Gamma0VolumeTile N → ℝ}
    (hY : ∀ i, 1 ≤ Y i) (hTurn : ∀ i, Y (turn N i) = Y i)
    (F G : AutomorphicGreenData N Y) {ell κ : ℂ}
    (hF : ∀ i p, p ∈ standardCoreRegion (Y i) → (F.tile i).positiveLaplacian p = ell * (F.tile i).value p)
    (hG : ∀ i p, p ∈ standardCoreRegion (Y i) → (G.tile i).positiveLaplacian p = κ * (G.tile i).value p)
    (hInt : IntegrableOn (fun z => F.value z * conj (G.value z)) (gamma0TruncatedVolumeCore N Y) volume) :
    (ell - conj κ) * (∫ z in gamma0TruncatedVolumeCore N Y,
      F.value z * conj (G.value z)) =
      ∑' i : Gamma0VolumeTile N, ∫ x in (-(1 / 2) : ℝ)..(1 / 2),
        verticalGreenDensity (gamma0TilePullback N F.value i) (gamma0TilePullback N G.value i) x (Y i) := by
  classical
  let _ : Fintype (Gamma0VolumeTile N) := Fintype.ofFinite _
  let I : Set ℝ := Icc (-(1 / 2)) (1 / 2)
  let R (i : Gamma0VolumeTile N) := ∫ y in standardCoreHeight (1 / 2)..Y i,
    coreGreenFluxForDirection (F.tile i) (G.tile i) (1, 0) (1 / 2, y)
  let L (i : Gamma0VolumeTile N) := ∫ y in standardCoreHeight (1 / 2)..Y i,
    coreGreenFluxForDirection (F.tile i) (G.tile i) (1, 0) (-(1 / 2), y)
  let A (i : Gamma0VolumeTile N) := ∫ x in (-(1 / 2) : ℝ)..(1 / 2), (standardCoreHeight x)⁻¹ •
    coreGreenFluxForDirection (F.tile i) (G.tile i) (x, standardCoreHeight x) (x, standardCoreHeight x)
  let T (i : Gamma0VolumeTile N) := ∫ x in (-(1 / 2) : ℝ)..(1 / 2),
    coreGreenFluxForDirection (F.tile i) (G.tile i) (0, 1) (x, Y i)
  let B (i : Gamma0VolumeTile N) := ∫ z in standardTruncatedCore (Y i),
    (F.tile i).value (upperCoordinates z) * conj ((G.tile i).value (upperCoordinates z))
  have hLR : (∑ i, R i) = ∑ i, L i := by
    simpa only [tsum_fintype] using gamma0Core_vertical_sides hY hTurn F G
  have hA : (∑ i, A i) = 0 := by simpa only [tsum_fintype] using gamma0Core_circular_side hY F G
  have hTMap (i : Gamma0VolumeTile N) (x : ℝ) (hx : x ∈ I) : (x, Y i) ∈ standardCoreRegion (Y i) :=
    ⟨hx, (standardCoreHeight_le_one x).trans (hY i), le_rfl⟩
  have hWidth : (-(1 / 2) : ℝ) ≤ 1 / 2 := by norm_num
  have hT (i : Gamma0VolumeTile N) : IntervalIntegrable
      (fun x => coreGreenFluxForDirection (F.tile i) (G.tile i) (0, 1) (x, Y i)) volume (-(1 / 2)) (1 / 2) :=
    ((greenFluxForDirection_continuous (F.tile i) (G.tile i) (0, 1)).comp
      (continuous_id.prodMk continuous_const).continuousOn (hTMap i)).intervalIntegrable_of_Icc hWidth
  have hGEach (i : Gamma0VolumeTile N) : (ell - conj κ) * B i = R i - L i + (T i - A i) := by
    refine (standardTruncatedCore_green (hY i) (F.tile i) (G.tile i) (hF i) (hG i)).trans ?_
    exact congrArg (fun r : ℂ => R i - L i + r)
      (intervalIntegral.integral_sub (hT i) (coreGreenArc_intervalIntegrable (hY i) (F.tile i) (G.tile i)))
  have hTop (i : Gamma0VolumeTile N) : T i =
      ∫ x in (-(1 / 2) : ℝ)..(1 / 2),
        verticalGreenDensity (gamma0TilePullback N F.value i) (gamma0TilePullback N G.value i) x (Y i) := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hp := hTMap i x (by rwa [uIcc_of_le hWidth] at hx)
    change coreGreenFluxForDirection (F.tile i) (G.tile i) (0, 1) (x, Y i) = _
    simp only [coreGreenFluxForDirection, F.tile_value, G.tile_value, verticalGreenDensity,
      automorphicGreenData_vertical_deriv F i hp, automorphicGreenData_vertical_deriv G i hp]
  have hMass : (∫ z in gamma0TruncatedVolumeCore N Y, F.value z * conj (G.value z)) = ∑ i, B i := by
    rw [gamma0TruncatedVolumeCore_setIntegral_tiles N Y _ hInt]
    have hEq (i : Gamma0VolumeTile N) : (∫ z in standardTruncatedCore (Y i),
      F.value (rightCosetRep (Gamma0Perm N) i • z) * conj (G.value (rightCosetRep (Gamma0Perm N) i • z))) = B i := by
      simp only [B, F.tile_value, G.tile_value, gamma0TilePullback, Prod.eta, upperFromCoordinates_upperCoordinates]
    simp_rw [hEq, tsum_fintype]
  rw [hMass, Finset.mul_sum]
  simp only [hGEach, Finset.sum_add_distrib, Finset.sum_sub_distrib, hLR, hA, sub_self, sub_zero, zero_add]
  rw [tsum_fintype]
  calc
    (∑ i, T i) = ∑ i, ∫ x in (-(1 / 2) : ℝ)..(1 / 2),
        verticalGreenDensity (gamma0TilePullback N F.value i) (gamma0TilePullback N G.value i) x (Y i) :=
      Finset.sum_congr rfl (fun i _ => hTop i)

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R10SpecOrbit

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R9MS
open Set MeasureTheory BilateralLocal.Petersson Function
open scoped UpperHalfPlane ComplexConjugate Pointwise MatrixGroups
noncomputable section

abbrev Mouth (N : ℕ) := Quotient (Equiv.Perm.SameCycle.setoid (turn N))

variable {N : ℕ}

def mouth (i : Gamma0VolumeTile N) : Mouth N :=
  Quotient.mk (Equiv.Perm.SameCycle.setoid (turn N)) i

def spanT (j : Mouth N) : ℕ := minimalPeriod (turn N) j.out

abbrev Slice (N : ℕ) := Σ j : Mouth N, Fin (spanT j)

def slice (p : Slice N) : Gamma0VolumeTile N := (turn N)^[p.2.val] p.1.out

theorem mouth_turn (i : Gamma0VolumeTile N) : mouth (turn N i) = mouth i :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _))

theorem mouth_iterate (i : Gamma0VolumeTile N) (k : ℕ) :
    mouth ((turn N)^[k] i) = mouth i := by
  induction k with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', mouth_turn, ih]

theorem mouth_slice (p : Slice N) : mouth (slice p) = p.1 :=
  (mouth_iterate _ _).trans (Quotient.out_eq p.1)

theorem slice_injective (N : ℕ) : Injective (slice (N := N)) := by
  rintro ⟨c,i⟩ ⟨d,j⟩ he
  have hc : c = d := (mouth_slice ⟨c,i⟩).symm.trans ((congrArg mouth he).trans (mouth_slice ⟨d,j⟩))
  subst d
  have hij : i = j := Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod
    (f := turn N) (x := c.out) i.isLt j.isLt).mp he)
  subst j
  rfl

variable [NeZero N]

theorem spanT_pos (j : Mouth N) : 0 < spanT j :=
  minimalPeriod_pos_of_mem_periodicPts ((turn N).injective.mem_periodicPts _)

theorem slice_surjective (N : ℕ) [NeZero N] : Surjective (slice (N := N)) := by
  intro i
  let j := mouth i
  have hj : (turn N).SameCycle j.out i := Quotient.exact (Quotient.out_eq j)
  obtain ⟨k,hk⟩ := hj.exists_nat_pow_eq
  refine ⟨⟨j,k % spanT j, Nat.mod_lt _ (spanT_pos j)⟩,?_⟩
  have h (u : ℕ) : (turn N)^[u] j.out = (turn N ^ u) j.out := by
    induction u with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',ih,pow_succ',Equiv.Perm.mul_apply]
  exact (iterate_mod_minimalPeriod_eq (f := turn N) (x := j.out) (n := k)).trans ((h k).trans hk)

def tiles (N : ℕ) [NeZero N] : Slice N ≃ Gamma0VolumeTile N :=
  Equiv.ofBijective slice ⟨slice_injective N,slice_surjective N⟩

def cutoff (N : ℕ) (n : ℕ) (i : Gamma0VolumeTile N) : ℝ :=
  spanT (mouth i) * topY n

theorem cutoff_ge (n : ℕ) (i : Gamma0VolumeTile N) : 1 ≤ cutoff N n i :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast (spanT_pos (mouth i))) (topY_ge n)

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R10SpecChart

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R9MS
open Set MeasureTheory BilateralLocal.Petersson
open scoped UpperHalfPlane ComplexConjugate Pointwise MatrixGroups Function ENNReal
noncomputable section

private theorem chartModularTZpowCoordinates (x : ℝ) {y : ℝ} (hy : 0 < y) (k : ℤ) :
    ModularGroup.T ^ k • upperFromCoordinates (x, y) = upperFromCoordinates (x + k, y) := by
  rw [upperFromCoordinates, UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨x, y⟩) hy,
    upperFromCoordinates, UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨x + k, y⟩) hy]
  apply UpperHalfPlane.ext
  apply Complex.ext
  · exact ModularGroup.re_T_zpow_smul (⟨⟨x, y⟩, hy⟩ : ℍ) k
  · exact ModularGroup.im_T_zpow_smul (⟨⟨x, y⟩, hy⟩ : ℍ) k

open Matrix Filter
open scoped Topology

variable {N : ℕ} {f : ℍ → ℂ}

def cuspRep (j : Mouth N) : SL(2, ℤ) :=
  (modularPerm_surjective (rightCosetRep (Gamma0Perm N) j.out)).choose

theorem cuspRep_eq (j : Mouth N) :
    modularPerm (cuspRep j) = rightCosetRep (Gamma0Perm N) j.out :=
  (modularPerm_surjective _).choose_spec

theorem orbit_pull (hf : ∀ g : Gamma0Perm N, ∀ z, f (g • z) = f z)
    (j : Mouth N) (k : ℕ) (z : ℍ) :
    f (rightCosetRep (Gamma0Perm N) ((turn N)^[k] j.out) • z) =
      f (cuspRep j • (ModularGroup.T ^ (k : ℤ) • z)) := by
  induction k generalizing z with
  | zero => simp only [Function.iterate_zero_apply,Nat.cast_zero,zpow_zero,one_smul,
      ← cuspRep_eq,modularPerm_smul]
  | succ k ih =>
    let i := (turn N)^[k] j.out
    have hh : Quotient.mk (QuotientGroup.rightRel (Gamma0Perm N))
        (rightCosetRep (Gamma0Perm N) i * modularPerm ModularGroup.T) =
        turn N i := congrArg (turn N) (Quotient.out_eq i)
    rw [Function.iterate_succ_apply',tile_eval hf _ _ hh,mul_smul,modularPerm_smul,
      Nat.cast_succ,dyadicClosureGlobalZpowAdd,zpow_one,mul_smul]
    exact ih _

variable [NeZero N]

theorem spanT_real (j : Mouth N) : 0 < (spanT j : ℝ) := by exact_mod_cast spanT_pos j

  
def scaleCusp (j : Mouth N) : GL (Fin 2) ℝ :=
  (cuspRep j : GL (Fin 2) ℝ) * oldform_realGL !![(2:ℤ)*spanT j, -1; 0,2] (by
    have hp := spanT_pos j
    simp [Matrix.det_fin_two,hp.ne'])

theorem scaleCusp_action (j : Mouth N) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    scaleCusp j • upperFromCoordinates (x,y) =
      cuspRep j • upperFromCoordinates ((spanT j:ℝ)*x - 1/2,(spanT j:ℝ)*y) := by
  have hp := spanT_pos j
  rw [scaleCusp,mul_smul,oldform_realGL_upperTriangular _ _ _ (by positivity) (by norm_num),
    ModularGroup.sl_moeb]
  congr 1
  have hw := mul_pos (spanT_real j) hy
  rw [upperFromCoordinates, UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨x, y⟩) hy,
    upperFromCoordinates, UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨_, _⟩) hw]
  apply UpperHalfPlane.ext
  simp only [oldformAffine,UpperHalfPlane.coe_mk]
  apply Complex.ext <;> simp
  ring

def localX (j : Mouth N) (k : ℕ) (x : ℝ) : ℝ :=
  (spanT j : ℝ)⁻¹ * x + (spanT j : ℝ)⁻¹ * (k + 1/2 : ℝ)

theorem normalized_pull (hf : ∀ g : Gamma0Perm N, ∀ z, f (g • z) = f z)
    (j : Mouth N) (k : Fin (spanT j)) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    cuspPull (scaleCusp j) f y (localX j k.val x) =
      gamma0TilePullback N f (slice ⟨j,k⟩) x ((spanT j:ℝ)*y) := by
  have hw := mul_pos (spanT_real j) hy
  have he : (spanT j:ℝ) * localX j k.val x - 1 / 2 = x + ((k.val:ℤ):ℝ) := by
    unfold localX
    push_cast
    rw [mul_add,← mul_assoc,← mul_assoc, mul_inv_cancel₀ (spanT_real j).ne']
    ring
  rw [cuspPull,scaleCusp_action _ _ hy,he]
  unfold gamma0TilePullback slice
  rw [orbit_pull hf,chartModularTZpowCoordinates _ hw]

theorem normalized_slope (hf : ∀ g : Gamma0Perm N, ∀ z, f (g • z) = f z)
    (j : Mouth N) (k : Fin (spanT j)) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    cuspSlope (scaleCusp j) f y (localX j k.val x) =
      (spanT j:ℝ) • deriv (gamma0TilePullback N f (slice ⟨j,k⟩) x) ((spanT j:ℝ)*y) := by
  rw [cuspSlope,← deriv_comp_mul_left]
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [lt_mem_nhds hy] with t ht
  exact normalized_pull hf j k x ht

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R10SpecTop

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R9MS
open Set MeasureTheory BilateralLocal.Petersson
open scoped UpperHalfPlane ComplexConjugate MatrixGroups
noncomputable section

variable {N : ℕ} [NeZero N] {f g : ℍ → ℂ}

def topCurrent (W : GL (Fin 2) ℝ) (f g : ℍ → ℂ) (n : ℕ) (X : ℝ) : ℂ :=
  cuspPull W g (topY n) X * conj (cuspSlope W f (topY n) X) -
    cuspSlope W g (topY n) X * conj (cuspPull W f (topY n) X)

def tileTop (N : ℕ) (f g : ℍ → ℂ) (n : ℕ) (i : Gamma0VolumeTile N) :=
  ∫ x in (-(1/2):ℝ)..1/2,
    verticalGreenDensity (gamma0TilePullback N g i) (gamma0TilePullback N f i) x (cutoff N n i)

theorem sliced_top (hf : ∀ a : Gamma0Perm N, ∀ z, f (a • z) = f z)
    (hg : ∀ a : Gamma0Perm N, ∀ z, g (a • z) = g z)
    (n : ℕ) (j : Mouth N) (k : Fin (spanT j)) :
    tileTop N f g n (slice ⟨j,k⟩) =
      ∫ X in (k.val:ℝ)/spanT j..((k.val+1:ℕ):ℝ)/spanT j,
        topCurrent (scaleCusp j) f g n X := by
  have hp : 0 < topY n := zero_lt_one.trans_le (topY_ge n)
  have h (x : ℝ) :
      verticalGreenDensity (gamma0TilePullback N g (slice ⟨j,k⟩))
        (gamma0TilePullback N f (slice ⟨j,k⟩)) x (cutoff N n (slice ⟨j,k⟩)) =
        (spanT j:ℝ)⁻¹ • topCurrent (scaleCusp j) f g n (localX j k.val x) := by
    rw [topCurrent,normalized_pull hf j k _ hp,normalized_pull hg j k _ hp,
      normalized_slope hf j k _ hp,normalized_slope hg j k _ hp,cutoff,mouth_slice]
    change verticalGreenDensity _ _ x ((spanT j:ℝ)*topY n) = _
    simp only [verticalGreenDensity,Complex.real_smul,Complex.ofReal_inv,map_mul,Complex.conj_ofReal]
    have hw := Complex.ofReal_ne_zero.mpr (spanT_real j).ne'
    push_cast at hw ⊢
    field_simp
  unfold tileTop
  simp_rw [h]
  unfold localX
  rw [intervalIntegral.integral_smul,intervalIntegral.smul_integral_comp_mul_add]
  congr 1 <;> push_cast <;> ring

theorem sum_top (hf : ∀ a : Gamma0Perm N, ∀ z, f (a • z) = f z)
    (hg : ∀ a : Gamma0Perm N, ∀ z, g (a • z) = g z)
    (n : ℕ) (hc : ∀ j : Mouth N, ContinuousOn (topCurrent (scaleCusp j) f g n) (Icc 0 1)) :
    (∑' i, tileTop N f g n i) = ∑' j : Mouth N, actualFlux (scaleCusp j) f g n := by
  classical
  let _ : Fintype (Mouth N) := Fintype.ofFinite _
  rw [← (tiles N).tsum_eq (tileTop N f g n),tsum_fintype,tsum_fintype,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  let a (k : ℕ) := (k:ℝ)/spanT j
  let H := topCurrent (scaleCusp j) f g n
  have hw := spanT_real j
  have hi (k : ℕ) (hk : k < spanT j) : IntervalIntegrable H volume (a k) (a (k+1)) := by
    have hm : Monotone a := fun _ _ h => div_le_div_of_nonneg_right (by exact_mod_cast h) hw.le
    have ha : 0 ≤ a k := by unfold a; positivity
    have hb : a (k+1) ≤ 1 := (div_le_one hw).mpr (by exact_mod_cast hk)
    exact ((hc j).mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc (hm (Nat.le_succ _))
  calc
    _ = ∑ k : Fin (spanT j), ∫ X in a k.val..a (k.val+1), H X :=
      Finset.sum_congr rfl (fun k _ => sliced_top hf hg n j k)
    _ = ∫ X in a 0..a (spanT j), H X := by
      rw [Fin.sum_univ_eq_sum_range (fun k => ∫ X in a k..a (k+1), H X),
        intervalIntegral.sum_integral_adjacent_intervals hi]
    _ = _ := by
      rw [show a 0 = 0 by simp [a],show a (spanT j) = 1 from div_self hw.ne']
      rfl

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R10SpecExhaust

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R9MS
open Set MeasureTheory Filter BilateralLocal.Petersson
open scoped UpperHalfPlane Pointwise
noncomputable section

variable {N : ℕ} [NeZero N]

def tileCore (Y : Gamma0VolumeTile N → ℝ) (n : ℕ) : Set ℍ :=
  (⋃ i, rightCosetRep (Gamma0Perm N) i • standardTruncatedCore (Y i)) ∪
    (CompactExhaustion.choice ℍ n ∩ (gamma0FundamentalDomain N)ᶜ)

theorem tileCore_compact (Y : Gamma0VolumeTile N → ℝ) (n : ℕ) :
    IsCompact (tileCore Y n) := by
  have ho : IsOpen (gamma0FundamentalDomain N) :=
    isOpen_iUnion (fun _ => ModularGroup.isOpen_fdo.smul _)
  refine IsCompact.union (isCompact_iUnion fun i => ?_)
    (((CompactExhaustion.choice ℍ).isCompact n).inter_right ho.isClosed_compl)
  exact (modular_truncated_isCompact (Y i)).image (continuous_const_smul _)

omit [NeZero N] in
theorem tileCore_mono {Y : ℕ → Gamma0VolumeTile N → ℝ} (hm : Monotone Y) :
    Monotone (fun n => tileCore (Y n) n) := by
  intro m n h
  exact union_subset_union
    (iUnion_mono fun i => smul_set_mono (inter_subset_inter_right _
      (preimage_mono (Iic_subset_Iic.mpr (hm h i)))))
    (inter_subset_inter_left _ ((CompactExhaustion.choice ℍ).subset h))

omit [NeZero N] in
theorem tileCore_cover {Y : ℕ → Gamma0VolumeTile N → ℝ}
    (hy : ∀ i, Tendsto (fun n => Y n i) atTop atTop) :
    (⋃ n, tileCore (Y n) n) = univ := by
  apply iUnion_eq_univ_iff.mpr
  intro z
  by_cases hz : z ∈ gamma0FundamentalDomain N
  · obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.mp hz
    obtain ⟨n,hn⟩ := ((hy i).eventually (eventually_ge_atTop w.im)).exists
    exact ⟨n,Or.inl (mem_iUnion.mpr ⟨i, w, ⟨ModularGroup.fdo_subset_fd hw,hn⟩, rfl⟩)⟩
  · obtain ⟨n,hn⟩ := (CompactExhaustion.choice ℍ).exists_mem z
    exact ⟨n,Or.inr ⟨hn,hz⟩⟩

theorem tileCore_measure (Y : Gamma0VolumeTile N → ℝ) (n : ℕ) :
    (levelMeasure N).restrict (tileCore Y n) =
      volume.restrict (gamma0TruncatedVolumeCore N Y) := by
  rw [levelMeasure, Measure.restrict_restrict (tileCore_compact Y n).measurableSet]
  apply Measure.restrict_congr_set
  let a := rightCosetRep (Gamma0Perm N)
  have hs (i : Gamma0VolumeTile N) : a i • standardTruncatedCore (Y i) =ᵐ[(volume : Measure ℍ)]
      a i • standardOpenTruncatedCore (Y i) :=
    (smul_set_ae_eq _).mpr (standardOpenTruncatedCore_ae_eq_closed (Y i)).symm
  filter_upwards [ae_all_iff.mpr hs] with z hz
  constructor
  · rintro ⟨ht,hd⟩
    rcases ht with ht|ht
    · obtain ⟨i,hi⟩ := mem_iUnion.mp ht
      exact mem_iUnion.mpr ⟨i,(hz i).mp hi⟩
    · exact (ht.2 hd).elim
  · intro ht
    obtain ⟨i,hi⟩ := mem_iUnion.mp ht
    exact ⟨Or.inl (mem_iUnion.mpr ⟨i,(hz i).mpr hi⟩),
      mem_iUnion.mpr ⟨i,smul_set_mono inter_subset_left hi⟩⟩

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R10SpecCore

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R9MS
open Set MeasureTheory Filter BilateralLocal.Petersson
open scoped UpperHalfPlane ComplexConjugate MatrixGroups
noncomputable section

variable {N : ℕ} [NeZero N] {x y : ℝ} {W : GL (Fin 2) ℝ} {f g : ℍ → ℂ}
  {R : Tail x} {S : Tail y} {a b c d : ℂ}

theorem current_continuous (hf : R.chart W f a b) (hg : S.chart W g c d)
    {n : ℕ} (hn : 1 ≤ n) : ContinuousOn (topCurrent W f g n) (Icc 0 1) := by
  have hf₀ : ContinuousOn (whole R a b n) (Icc 0 1) := (R.cont (topY_ge n)).add continuousOn_const
  have hg₀ : ContinuousOn (whole S c d n) (Icc 0 1) := (S.cont (topY_ge n)).add continuousOn_const
  have hf₁ : ContinuousOn (wholeDy R a b n) (Icc 0 1) := (R.contDy (topY_ge n)).add continuousOn_const
  have hg₁ : ContinuousOn (wholeDy S c d n) (Icc 0 1) := (S.contDy (topY_ge n)).add continuousOn_const
  refine ((hg₀.mul (Complex.continuous_conj.comp_continuousOn hf₁)).sub
    (hg₁.mul (Complex.continuous_conj.comp_continuousOn hf₀))).congr ?_
  intro X hX
  simp only [topCurrent,hf.atTopY n hX,hg.atTopY n hX,hf.slope hn hX,hg.slope hn hX,
    Pi.sub_apply, Pi.mul_apply, Function.comp_apply]

def assembled (N n : ℕ) : Set ℍ := tileCore (cutoff N n) n

theorem assembled_compact (N : ℕ) [NeZero N] (n : ℕ) : IsCompact (assembled N n) :=
  tileCore_compact _ _

theorem assembled_mono (N : ℕ) : Monotone (assembled N) := by
  apply tileCore_mono
  intro m n h i
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity))

theorem assembled_cover (N : ℕ) [NeZero N] : (⋃ n, assembled N n) = univ :=
  tileCore_cover (fun i => topY_limit.const_mul_atTop (spanT_real (mouth i)))

theorem Mode.green (hf : Mode N x f) (hg : Mode N y g) (n : ℕ)
    (hc : ∀ j : Mouth N, ContinuousOn (topCurrent (scaleCusp j) f g n) (Icc 0 1)) :
    ((y:ℂ)^2-(x:ℂ)^2) * (∫ z in assembled N n, g z * conj (f z) ∂levelMeasure N) =
      ∑' j : Mouth N, actualFlux (scaleCusp j) f g n := by
  let Y := cutoff N n
  have he : (levelMeasure N).restrict (assembled N n) =
      volume.restrict (gamma0TruncatedVolumeCore N Y) := tileCore_measure _ _
  have hInt : IntegrableOn (fun z => g z * conj (f z)) (gamma0TruncatedVolumeCore N Y) volume := by
    unfold IntegrableOn
    rw [← he]
    exact ((hg.continuous.mul (Complex.continuous_conj.comp hf.continuous)).continuousOn.integrableOn_compact
      (assembled_compact N n) (μ := (volume : Measure ℍ))).mono_measure Measure.restrict_le_self
  have ht (i : Gamma0VolumeTile N) : Y (turn N i) = Y i := by simp [Y,cutoff,mouth_turn]
  have h := gamma0_truncated_green (cutoff_ge n) ht (hg.greenData Y) (hf.greenData Y)
    (hg.greenData_eigen Y) (hf.greenData_eigen Y) hInt
  rw [he,← sum_top hf.invariant hg.invariant n hc]
  rw [show (y:ℂ)^2-(x:ℂ)^2 = (1/4+(y:ℂ)^2) - conj (1/4+(x:ℂ)^2) by
    simp only [map_add,map_div₀,map_pow,map_one,map_ofNat,Complex.conj_ofReal]; ring]
  exact h

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R10SpecTiled

-/
section
open MeasureTheory Set Filter
open scoped UpperHalfPlane ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus.R9MS
noncomputable section

structure CuspBox (N : ℕ) [NeZero N] (F : ℝ → ℍ → ℂ) (l r : ℝ) where
  mode : ∀ x ∈ Icc l r, Mode N x (F x)
  a : Mouth N → ℝ → ℂ
  b : Mouth N → ℝ → ℂ
  ha : ∀ j, ContDiff ℝ 1 (a j)
  hb : ∀ j, ContDiff ℝ 1 (b j)
  R : Mouth N → (x : ℝ) → Tail x
  chart : ∀ j, ∀ x ∈ Icc l r, (R j x).chart (scaleCusp j) (F x) (a j x) (b j x)
  cap : ℝ
  bounded : ∀ j, ∀ x ∈ Icc l r, (R j x).cap ≤ cap

variable {N : ℕ} {F G : ℝ → ℍ → ℂ} {k : ℂ} {l r : ℝ}

def CuspBox.compatible [NeZero N] (P : CuspBox N F l r) (Q : CuspBox N G l r) (k : ℂ) :=
  ∀ x ∈ Icc l r, (∑' j, Q.a j x * conj (P.a j x)) = k / (2*(Real.pi:ℂ))

def CuspBox.full [NeZero N] (P : CuspBox N F l r) (Q : CuspBox N G l r)
    (h : P.compatible Q k) : Full N F G k l r where
  ι := Mouth N
  fi := Fintype.ofFinite _
  K := assembled N
  compact := assembled_compact N
  mono := assembled_mono N
  cover := assembled_cover N
  W := scaleCusp
  a := P.a
  b := P.b
  c := Q.a
  d := Q.b
  ha := P.ha
  hb := P.hb
  hc := Q.ha
  hd := Q.hb
  incoming := by
    dsimp only
    let _ : Fintype (Mouth N) := Fintype.ofFinite _
    intro x hx
    simpa only [pair,tsum_fintype] using h x hx
  R := P.R
  S := Q.R
  left := P.chart
  right := Q.chart
  cap := max P.cap Q.cap
  bounded := fun j x hx =>
    ⟨(P.bounded j x hx).trans (le_max_left _ _),(Q.bounded j x hx).trans (le_max_right _ _)⟩
  green := by
    let _ : Fintype (Mouth N) := Fintype.ofFinite _
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    intro x hx y hy
    simpa only [core,tsum_fintype] using (P.mode x hx).green (Q.mode y hy) n
      (fun j => current_continuous (P.chart j x hx) (Q.chart j y hy) hn)

def TiledPair (N : ℕ) (F G : ℝ → ℍ → ℂ) (k : ℂ) : Prop :=
  LocalFamily F ∧ LocalFamily G ∧ ∃ _ : NeZero N, ∀ u v : ℝ, 0 < u →
    ∃ P : CuspBox N F u v, ∃ Q : CuspBox N G u v, P.compatible Q k

theorem TiledPair.fullPair (h : TiledPair N F G k) : FullPair N F G k := by
  obtain ⟨hf,hg,hN,hp⟩ := h
  refine ⟨hf,hg,fun u v hu => ?_⟩
  obtain ⟨P,Q,he⟩ := hp u v hu
  exact ⟨P.full Q he⟩

theorem TiledPair.greenPair (h : TiledPair N F G k) : GreenPair N F G k :=
  h.fullPair.greenPair

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R10SpecMean

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R9MS
open Set MeasureTheory BilateralLocal.Petersson
open scoped UpperHalfPlane ComplexConjugate Pointwise MatrixGroups Function ENNReal
noncomputable section

open Filter
open scoped Topology
theorem intervalIntegral_vertical_deriv_eq_zero (F : ℝ → ℝ → ℂ) {w y : ℝ} (hw : 0 ≤ w) (hy : 0 < y)
    (hF : ∀ v > 0, Continuous (F v)) (hD : ∀ x v, 0 < v → DifferentiableAt ℝ (F · x) v)
    (hC : ContinuousOn (fun p : ℝ × ℝ => deriv (F · p.1) p.2) {p | 0 < p.2})
    (hMean : ∀ v > 0, (∫ x in (0 : ℝ)..w, F v x) = 0) :
    (∫ x in (0 : ℝ)..w, deriv (F · x) y) = 0 := by
  let G (v x : ℝ) := deriv (fun u => F u x) v
  let S := Icc (y / 2) (y + 1)
  have hS : S ∈ 𝓝 y := Icc_mem_nhds (by linarith) (by linarith)
  have hPos (v : ℝ) (hv : v ∈ S) : 0 < v := (half_pos hy).trans_le hv.1
  change ContinuousOn (fun p : ℝ × ℝ => G p.2 p.1) {p | 0 < p.2} at hC
  have hK : IsCompact (Icc 0 w ×ˢ S) := isCompact_Icc.prod isCompact_Icc
  have hSub : Icc 0 w ×ˢ S ⊆ {p : ℝ × ℝ | 0 < p.2} := fun p hp => hPos p.2 hp.2
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn (hC.mono hSub).norm).bddAbove
  have hLine : Continuous (fun x : ℝ => (x, y)) := continuous_id.prodMk continuous_const
  have hG : Continuous (G y) := hC.comp_continuous hLine (fun _ => hy)
  have hBound (x : ℝ) (hx : x ∈ uIoc 0 w) (v : ℝ) (hv : v ∈ S) : ‖G v x‖ ≤ M := by
    have hx' : x ∈ Icc 0 w := by simpa only [uIcc_of_le hw] using uIoc_subset_uIcc hx
    exact hM ⟨(x, v), ⟨hx', hv⟩, rfl⟩
  have hMeas : ∀ᶠ v : ℝ in 𝓝 y, AEStronglyMeasurable (F v) (volume.restrict (uIoc 0 w)) := by
    filter_upwards [hS] with v hv
    exact (hF v (hPos v hv)).aestronglyMeasurable
  have hFD : ∀ᵐ x : ℝ ∂volume, x ∈ uIoc 0 w → ∀ v ∈ S, HasDerivAt (F · x) (G v x) v :=
    Eventually.of_forall fun x _ v hv => (hD x v (hPos v hv)).hasDerivAt
  have hInt := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    hS hMeas ((hF y hy).intervalIntegrable 0 w) hG.aestronglyMeasurable (Eventually.of_forall hBound)
    intervalIntegrable_const hFD).2
  have hConst : (fun v => ∫ x in (0 : ℝ)..w, F v x) =ᶠ[𝓝 y] (fun _ : ℝ => (0 : ℂ)) := by
    filter_upwards [Ioi_mem_nhds hy] with v hv
    exact hMean v hv
  exact hInt.deriv.symm.trans (hConst.deriv_eq.trans (deriv_const y 0))

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R10SpecColumn

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R9MS
open Set MeasureTheory
noncomputable section

abbrev SmoothStrip (u : ℝ → ℝ → ℂ) :=
  ContinuousOn (fun p : ℝ × ℝ => u p.2 p.1) positivePlane

structure Column (t : ℝ) (u : ℝ → ℝ → ℂ) where
  dx : ℝ → ℝ → ℂ
  dy : ℝ → ℝ → ℂ
  dxx : ℝ → ℝ → ℂ
  dyy : ℝ → ℝ → ℂ
  cv : SmoothStrip u
  cx : SmoothStrip dx
  cy : SmoothStrip dy
  cxx : SmoothStrip dxx
  cyy : SmoothStrip dyy
  hx : ∀ y > (0:ℝ), ∀ x, HasDerivAt (u y) (dx y x) x
  hy : ∀ y > (0:ℝ), ∀ x, HasDerivAt (fun r => u r x) (dy y x) y
  hxx : ∀ y > (0:ℝ), ∀ x, HasDerivAt (dx y) (dxx y x) x
  hyy : ∀ y > (0:ℝ), ∀ x, HasDerivAt (fun r => dy r x) (dyy y x) y
  periodic : ∀ y > (0:ℝ), ∀ x, u y (x+1) = u y x
  eigen : ∀ y > (0:ℝ), ∀ x, -(y:ℂ)^2*(dxx y x + dyy y x) = (1/4+(t:ℂ)^2)*u y x

variable {t : ℝ} {u v : ℝ → ℝ → ℂ}

def Column.sub (A : Column t u) (B : Column t v) : Column t (fun Y X => u Y X - v Y X) where
  dx := fun y x => A.dx y x - B.dx y x
  dy := fun y x => A.dy y x - B.dy y x
  dxx := fun y x => A.dxx y x - B.dxx y x
  dyy := fun y x => A.dyy y x - B.dyy y x
  cv := A.cv.sub B.cv
  cx := A.cx.sub B.cx
  cy := A.cy.sub B.cy
  cxx := A.cxx.sub B.cxx
  cyy := A.cyy.sub B.cyy
  hx := fun y hy x => (A.hx y hy x).sub (B.hx y hy x)
  hy := fun y hy x => (A.hy y hy x).sub (B.hy y hy x)
  hxx := fun y hy x => (A.hxx y hy x).sub (B.hxx y hy x)
  hyy := fun y hy x => (A.hyy y hy x).sub (B.hyy y hy x)
  periodic := fun y hy x => by rw [A.periodic y hy x,B.periodic y hy x]
  eigen := fun y hy x => by linear_combination A.eigen y hy x - B.eigen y hy x

theorem SmoothStrip.closed (h : SmoothStrip u) :
    ContinuousOn (Function.uncurry u) (Ici 1 ×ˢ Icc 0 1) :=
  h.comp continuous_swap.continuousOn
    (fun p hp => show 0 < p.1 from zero_lt_one.trans_le hp.1)

theorem Column.dx_equal (A : Column t u) (y : ℝ) (hy : 0 < y) :
    A.dx y 1 = A.dx y 0 := by
  have he : (fun x => u y (x+1)) = u y := funext (A.periodic y hy)
  have hd := congrArg (fun g : ℝ → ℂ => deriv g 0) he
  simpa only [deriv_comp_add_const,zero_add,(A.hx y hy 1).deriv,(A.hx y hy 0).deriv] using hd

theorem Column.dy_mean (A : Column t u)
    (hu : ∀ Y > 0, (∫ X in (0:ℝ)..1, u Y X) = 0) (y : ℝ) (hy : 0 < y) :
    (∫ X in (0:ℝ)..1, A.dy y X) = 0 := by
  have he (X : ℝ) := (A.hy y hy X).deriv
  simp_rw [← he]
  apply intervalIntegral_vertical_deriv_eq_zero u zero_le_one hy _ _ _ hu
  · exact fun r hr => A.cv.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => hr)
  · exact fun X Y hY => (A.hy Y hY X).differentiableAt
  · exact A.cy.congr (fun p hp => (A.hy p.2 hp p.1).deriv)

structure Controlled (u : ℝ → ℝ → ℂ) (C : ℝ) : Prop where
  pos : 0 ≤ C
  mean : ∀ Y > 0, (∫ X in (0:ℝ)..1, u Y X) = 0
  size : ∀ Y ≥ 1, ∀ X ∈ Icc (0:ℝ) 1, ‖u Y X‖ ≤ C
  slope : ∀ Y ≥ 1, ∀ X ∈ Icc (0:ℝ) 1, ‖deriv (fun r => u r X) Y‖ ≤ C / Y

def Column.tail (A : Column t u) {C : ℝ} (h : Controlled u C) : Tail t where
  value := u
  dx := A.dx
  dy := A.dy
  dxx := A.dxx
  dyy := A.dyy
  continuous_value := A.cv.closed
  continuous_dx := A.cx.closed
  continuous_dy := A.cy.closed
  continuous_dxx := A.cxx.closed
  continuous_dyy := A.cyy.closed
  hasDerivAt_dx := fun y hy x _ => A.hx y (zero_lt_one.trans_le hy) x
  hasDerivAt_dxx := fun y hy x _ => A.hxx y (zero_lt_one.trans_le hy) x
  hasDerivAt_dy := fun y hy x _ => A.hy y (zero_lt_one.trans_le hy) x
  hasDerivAt_dyy := fun y hy x _ => A.hyy y (zero_lt_one.trans_le hy) x
  periodic_value := fun y hy => by simpa using A.periodic y (zero_lt_one.trans_le hy) 0
  periodic_dx := fun y hy => A.dx_equal y (zero_lt_one.trans_le hy)
  eigen := fun y hy x _ => A.eigen y (zero_lt_one.trans_le hy) x
  mean := fun y hy => h.mean y (zero_lt_one.trans_le hy)
  meanDy := fun y hy => A.dy_mean h.mean y (zero_lt_one.trans_le hy)
  cap := C
  nonneg := h.pos
  bounded := h.size
  decays := fun y hy x hx => by
    rw [← (A.hy y (zero_lt_one.trans_le hy) x).deriv]
    exact h.slope y hy x hx

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R10SpecPeriodic

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R9MS
open Set MeasureTheory BilateralLocal.Petersson
open scoped UpperHalfPlane ComplexConjugate Pointwise MatrixGroups Function ENNReal
noncomputable section

theorem modular_T_zpow_smul_upperFromCoordinates (x : ℝ) {y : ℝ} (hy : 0 < y) (k : ℤ) :
    ModularGroup.T ^ k • upperFromCoordinates (x, y) = upperFromCoordinates (x + k, y) := by
  rw [upperFromCoordinates, UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨x, y⟩) hy,
    upperFromCoordinates, UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨x + k, y⟩) hy]
  apply UpperHalfPlane.ext
  apply Complex.ext
  · exact ModularGroup.re_T_zpow_smul (⟨⟨x, y⟩, hy⟩ : ℍ) k
  · exact ModularGroup.im_T_zpow_smul (⟨⟨x, y⟩, hy⟩ : ℍ) k

variable {N : ℕ} [NeZero N] {t : ℝ} {f : ℍ → ℂ}

theorem cuspPull_periodic (hf : ∀ a : Gamma0Perm N, ∀ z, f (a • z) = f z)
    (j : Mouth N) (y : ℝ) (hy : 0 < y) (x : ℝ) :
    cuspPull (scaleCusp j) f y (x+1) = cuspPull (scaleCusp j) f y x := by
  let w := (spanT j:ℝ)
  have hs : (turn N)^[spanT j] j.out = j.out := Function.iterate_minimalPeriod
  have hh := orbit_pull hf j (spanT j) (upperFromCoordinates (w*x-1/2,w*y))
  rw [hs,← cuspRep_eq,modularPerm_smul,modular_T_zpow_smul_upperFromCoordinates _
    (mul_pos (spanT_real j) hy)] at hh
  have he : w * x - 1/2 + ((spanT j:ℤ):ℝ) = (spanT j:ℝ) * (x+1) - 1/2 := by
    unfold w
    push_cast
    ring
  rw [he] at hh
  rw [cuspPull,cuspPull,scaleCusp_action _ _ hy,scaleCusp_action _ _ hy]
  exact hh.symm

def translateStrip (w : ℝ) (x y : ℝ) : ℝ × ℝ := (w*x-1/2,w*y)

theorem pull_eq_onTile (j : Mouth N) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    cuspPull (scaleCusp j) f y x = onTile f j.out (translateStrip (spanT j) x y) := by
  rw [cuspPull,scaleCusp_action _ _ hy,onTile,gamma0TilePullback,← cuspRep_eq,modularPerm_smul]
  rfl

variable {w : ℝ} {V : ℝ × ℝ → ℂ}

theorem strip_cont (hw : 0 < w) (hc : ContinuousOn V positivePlane) :
    SmoothStrip (fun y x => V (translateStrip w x y)) :=
  hc.comp (f := fun p : ℝ × ℝ => translateStrip w p.1 p.2) (s := positivePlane)
    (((continuous_const.mul continuous_fst).sub continuous_const).prodMk
      (continuous_const.mul continuous_snd)).continuousOn
    (fun p hp => show 0 < w * p.2 from mul_pos hw hp)

theorem strip_horiz (hw : 0 < w) (hc : ContDiffOn ℝ 1 V positivePlane)
    {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasDerivAt (fun u => V (translateStrip w u y)) (w • dirDiff V (1,0) (translateStrip w x y)) x := by
  have hp : translateStrip w x y ∈ positivePlane := mul_pos hw hy
  have ht : HasDerivAt (fun u => translateStrip w u y) (w • ((1,0) : ℝ × ℝ)) x := by
    simpa [translateStrip] using (((hasDerivAt_id' x).const_mul w).sub_const (1/2:ℝ)).prodMk
      (hasDerivAt_const x (w*y))
  have hd := ((hc.differentiableOn_one _ hp).differentiableAt
    (positivePlane_open.mem_nhds hp)).hasFDerivAt.comp_hasDerivAt x ht
  simpa only [Function.comp_def,map_smul,dirDiff] using hd

theorem strip_vert (hw : 0 < w) (hc : ContDiffOn ℝ 1 V positivePlane)
    {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasDerivAt (fun u => V (translateStrip w x u)) (w • dirDiff V (0,1) (translateStrip w x y)) y := by
  have hp : translateStrip w x y ∈ positivePlane := mul_pos hw hy
  have ht : HasDerivAt (fun u => translateStrip w x u) (w • ((0,1) : ℝ × ℝ)) y := by
    simpa [translateStrip] using (hasDerivAt_const y (w*x-1/2)).prodMk
      ((hasDerivAt_id' y).const_mul w)
  have hd := ((hc.differentiableOn_one _ hp).differentiableAt
    (positivePlane_open.mem_nhds hp)).hasFDerivAt.comp_hasDerivAt y ht
  simpa only [Function.comp_def,map_smul,dirDiff] using hd

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R10SpecHeight

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R9MS
open Set MeasureTheory BilateralLocal.Petersson
open scoped UpperHalfPlane ComplexConjugate Pointwise MatrixGroups Function ENNReal
noncomputable section

open Complex Filter
open scoped Topology
def heightBase (s : ℂ) (y : ℝ) : ℂ := Complex.exp (s * (Real.log y : ℂ))

def cuspHeightEigenfunction (s : ℂ) (z : ℍ) : ℂ := heightBase s z.im

theorem cuspHeightEigenfunction_apply (s : ℂ) (z : ℍ) :
    cuspHeightEigenfunction s z = Complex.exp (s * (Real.log z.im : ℂ)) := rfl

theorem cuspHeightEigenfunction_continuous (s : ℂ) : Continuous (cuspHeightEigenfunction s) := by
  rw [continuous_iff_continuousAt]
  intro z
  have hLog : ContinuousAt (fun w : ℍ => Real.log w.im) z :=
    (Real.continuousAt_log z.im_pos.ne').comp UpperHalfPlane.continuous_im.continuousAt
  exact Complex.continuous_exp.continuousAt.comp
    (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hLog))

def heightBaseFirst (s : ℂ) (y : ℝ) : ℂ := s * heightBase s y / (y : ℂ)

def heightBaseSecond (s : ℂ) (y : ℝ) : ℂ := s * (s - 1) * heightBase s y / (y : ℂ) ^ 2

theorem heightBase_hasDerivAt (s : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (heightBase s) (heightBaseFirst s y) y := by
  have hC := (Complex.ofRealCLM.hasFDerivAt.hasDerivAt).scomp y (Real.hasDerivAt_log hy.ne')
  have hS := hC.const_mul s
  have hE := ((Complex.hasDerivAt_exp (s * (Real.log y : ℂ))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y hS
  convert hE using 1
  · rfl
  · simp only [heightBaseFirst, heightBase, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]
    rw [div_eq_mul_inv]
    change (s * Complex.exp (s * (Real.log y : ℂ))) * (y : ℂ)⁻¹ =
      (s * (y : ℂ)⁻¹) * Complex.exp (s * (Real.log y : ℂ))
    ring

theorem heightBaseFirst_hasDerivAt (s : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (heightBaseFirst s) (heightBaseSecond s y) y := by
  have hNum := (heightBase_hasDerivAt s hy).const_mul s
  have hD : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 y := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  convert hNum.div hD (Complex.ofReal_ne_zero.mpr hy.ne') using 1
  · rfl
  · unfold heightBaseSecond heightBaseFirst
    field_simp [Complex.ofReal_ne_zero.mpr hy.ne']

theorem heightBase_contDiffOn (s : ℂ) : ContDiffOn ℝ 2 (heightBase s) (Ioi 0) := by
  have hLog : ContDiffOn ℝ 2 Real.log (Ioi 0) := fun y hy =>
    (Real.contDiffAt_log.mpr (ne_of_gt hy)).contDiffWithinAt
  have hC : ContDiffOn ℝ 2 (fun y : ℝ => (Real.log y : ℂ)) (Ioi 0) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hLog
  have hE : ContDiff ℂ 2 Complex.exp := Complex.contDiff_exp
  exact (hE.restrict_scalars ℝ).comp_contDiffOn (contDiffOn_const.mul hC)

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R10SpecPower

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R9MS
open Set MeasureTheory Complex Filter
open scoped Topology
noncomputable section

def expParameter (t : ℝ) := (2:ℂ)⁻¹+(t:ℂ)*I

theorem edgeExponent (t : ℝ) (a : ℂ) {y : ℝ} (hy : 0 < y) :
    powerEdge t a y = a * heightBase (expParameter t) y := by
  rw [powerEdge,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    ← Complex.ofReal_log hy.le,heightBase,expParameter,mul_comm (Real.log y:ℂ)]

theorem expParameter_eq (t : ℝ) :
    expParameter t * (1 - expParameter t) = (1/4+(t:ℂ)^2) := by
  unfold expParameter
  linear_combination -(t:ℂ)^2 * Complex.I_sq

def powerColumn (a : ℂ) {x t : ℝ} (h : x^2 = t^2) :
    Column t (fun y _ => powerEdge x a y) := by
  let s := expParameter x
  have hc : SmoothStrip (fun y _ => heightBase s y) :=
    (heightBase_contDiffOn s).continuousOn.comp continuous_snd.continuousOn (fun _ hp => hp)
  have hd : SmoothStrip (fun y _ => heightBaseFirst s y) :=
    (continuousOn_const.mul hc).div
      (Complex.continuous_ofReal.comp continuous_snd).continuousOn
      (fun _ hp => Complex.ofReal_ne_zero.mpr (ne_of_gt hp))
  have he : SmoothStrip (fun y _ => heightBaseSecond s y) :=
    (continuousOn_const.mul hc).div
      ((Complex.continuous_ofReal.comp continuous_snd).pow 2).continuousOn
      (fun _ hp => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hp)))
  refine ⟨fun _ _ => 0,fun y _ => a * heightBaseFirst s y,fun _ _ => 0,
    fun y _ => a * heightBaseSecond s y,?_,continuousOn_const,continuousOn_const.mul hd,
    continuousOn_const,continuousOn_const.mul he,fun _ _ X => hasDerivAt_const X _,?_,
    fun _ _ X => hasDerivAt_const X _,?_,fun _ _ _ => rfl,?_⟩
  · exact (continuousOn_const.mul hc).congr (fun _ hp => edgeExponent x a hp)
  · intro Y hY X
    apply ((heightBase_hasDerivAt s hY).const_mul a).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hY] with y hy
    exact edgeExponent x a hy
  · intro Y hY X
    exact (heightBaseFirst_hasDerivAt s hY).const_mul a
  · intro Y hY X
    have hx : s*(1-s) = 1/4+(t:ℂ)^2 := by
      rw [expParameter_eq x,← Complex.ofReal_pow, h, Complex.ofReal_pow]
    rw [zero_add,edgeExponent x a hY,← hx,heightBaseSecond]
    change -(Y:ℂ)^2 * (a*(s*(s-1)*heightBase s Y/(Y:ℂ)^2)) = s*(1-s)*(a*heightBase s Y)
    field_simp [Complex.ofReal_ne_zero.mpr hY.ne']
    ring

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R10SpecPull

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R9MS
open Set Filter MeasureTheory
open scoped Topology UpperHalfPlane MatrixGroups
noncomputable section

variable {N : ℕ} [NeZero N] {f : ℍ → ℂ} {t : ℝ}

set_option maxHeartbeats 550000 in
def Mode.column (h : Mode N t f) (j : Mouth N) : Column t (cuspPull (scaleCusp j) f) := by
  let w := (spanT j:ℝ)
  let V := onTile f j.out
  have hw := spanT_real j
  have hv : ContDiffOn ℝ 1 V positivePlane := (h.smooth j.out).of_le (by norm_num)
  have hd (u : ℝ × ℝ) : ContDiffOn ℝ 1 (dirDiff V u) positivePlane :=
    ((h.smooth j.out).fderiv_of_isOpen positivePlane_open
      (show (1:WithTop ℕ∞)+1 ≤ 2 by decide)).clm_apply contDiffOn_const
  have hc (u : ℝ × ℝ) : ContinuousOn (dirDiff (dirDiff V u) u) positivePlane :=
    ((hd u).continuousOn_fderiv_of_isOpen positivePlane_open le_rfl).clm_apply continuousOn_const
  let D (u : ℝ × ℝ) (y x : ℝ) := w • dirDiff V u (translateStrip w x y)
  let E (u : ℝ × ℝ) (y x : ℝ) := w • w • dirDiff (dirDiff V u) u (translateStrip w x y)
  have hD (u : ℝ × ℝ) : SmoothStrip (D u) :=
    (continuousOn_const (c := w)).smul (strip_cont hw (hd u).continuousOn)
  have hE (u : ℝ × ℝ) : SmoothStrip (E u) :=
    (continuousOn_const (c := w)).smul ((continuousOn_const (c := w)).smul (strip_cont hw (hc u)))
  refine ⟨D (1,0),D (0,1),E (1,0),E (0,1),?_,hD _,hD _,hE _,hE _,?_,?_,?_,?_,
    cuspPull_periodic h.invariant j,?_⟩
  · exact (strip_cont hw hv.continuousOn).congr (fun p hp => pull_eq_onTile j p.1 hp)
  · intro y hy x
    exact (strip_horiz hw hv hy x).congr_of_eventuallyEq
      (Eventually.of_forall fun u => pull_eq_onTile j u hy)
  · intro y hy x
    apply (strip_vert hw hv hy x).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hy] with r hr
    exact pull_eq_onTile j x hr
  · exact fun y hy x => (strip_horiz hw (hd (1,0)) hy x).const_smul w
  · exact fun y hy x => (strip_vert hw (hd (0,1)) hy x).const_smul w
  · intro y hy x
    have he := h.eigen j.out (translateStrip w x y) (mul_pos hw hy)
    rw [pull_eq_onTile j x hy,← he]
    simp only [E,lap,V,dirDiff,translateStrip,Complex.real_smul,Complex.ofReal_mul]
    ring

def remainder (W : GL (Fin 2) ℝ) (f : ℍ → ℂ) (t : ℝ) (a b : ℂ) (Y X : ℝ) :=
  cuspPull W f Y X - powerEdge t a Y - powerEdge (-t) b Y

def Mode.remainderColumn (h : Mode N t f) (j : Mouth N) (a b : ℂ) :
    Column t (remainder (scaleCusp j) f t a b) :=
  ((h.column j).sub (powerColumn a (x := t) rfl)).sub (powerColumn b (neg_sq t))

theorem Mode.remainderChart (h : Mode N t f) (j : Mouth N) (a b : ℂ) {C : ℝ}
    (hr : Controlled (remainder (scaleCusp j) f t a b) C) :
    ((h.remainderColumn j a b).tail hr).chart (scaleCusp j) f a b := by
  intro Y _ X _
  change _ = remainder _ _ _ _ _ Y X + _
  rw [remainder]
  ring

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R10SpecPhysical

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R9MS
open Set MeasureTheory Filter
open scoped UpperHalfPlane ComplexConjugate
noncomputable section

structure PhysicalBox (N : ℕ) [NeZero N] (F : ℝ → ℍ → ℂ) (l r : ℝ) where
  ambient : ∀ x ∈ Icc l r, Ambient N x (F x)
  a : Mouth N → ℝ → ℂ
  b : Mouth N → ℝ → ℂ
  ha : ∀ j, ContDiff ℝ 1 (a j)
  hb : ∀ j, ContDiff ℝ 1 (b j)
  cap : ℝ
  bound : ∀ j, ∀ x ∈ Icc l r, Controlled
    (remainder (scaleCusp j) (F x) x (a j x) (b j x)) cap

variable {N : ℕ} {F G : ℝ → ℍ → ℂ} {l r : ℝ} {k : ℂ}

private def emptyTail (t : ℝ) : Tail t where
  value := fun _ _ => 0
  dx := fun _ _ => 0
  dy := fun _ _ => 0
  dxx := fun _ _ => 0
  dyy := fun _ _ => 0
  continuous_value := continuousOn_const
  continuous_dx := continuousOn_const
  continuous_dy := continuousOn_const
  continuous_dxx := continuousOn_const
  continuous_dyy := continuousOn_const
  hasDerivAt_dx := fun _ _ x _ => hasDerivAt_const x _
  hasDerivAt_dxx := fun _ _ x _ => hasDerivAt_const x _
  hasDerivAt_dy := fun y _ _ _ => hasDerivAt_const y _
  hasDerivAt_dyy := fun y _ _ _ => hasDerivAt_const y _
  periodic_value := fun _ _ => rfl
  periodic_dx := fun _ _ => rfl
  eigen := by simp
  mean := by simp
  meanDy := by simp
  cap := 0
  nonneg := le_rfl
  bounded := by simp
  decays := by simp

def PhysicalBox.toBox [NeZero N] (P : PhysicalBox N F l r) : CuspBox N F l r := by
  classical
  let R (j : Mouth N) (x : ℝ) : Tail x :=
    if hx : x ∈ Icc l r then
      (((P.ambient x hx).mode).remainderColumn j (P.a j x) (P.b j x)).tail (P.bound j x hx)
    else emptyTail x
  refine ⟨fun x hx => (P.ambient x hx).mode,P.a,P.b,P.ha,P.hb,R,?_,P.cap,?_⟩
  · intro j x hx
    rw [show R j x = _ from dite_eq_left hx]
    exact (P.ambient x hx).mode.remainderChart j _ _ (P.bound j x hx)
  · intro j x hx
    rw [show R j x = _ from dite_eq_left hx]
    exact le_rfl

def PhysicalPair (N : ℕ) (F G : ℝ → ℍ → ℂ) (k : ℂ) : Prop :=
  LocalFamily F ∧ LocalFamily G ∧ ∃ _ : NeZero N, ∀ u v : ℝ, 0 < u →
    ∃ P : PhysicalBox N F u v, ∃ Q : PhysicalBox N G u v,
      ∀ x ∈ Icc u v, (∑' j, Q.a j x * conj (P.a j x)) = k / (2*(Real.pi:ℂ))

theorem PhysicalPair.tiledPair (h : PhysicalPair N F G k) : TiledPair N F G k := by
  obtain ⟨hf,hg,hN,hp⟩ := h
  refine ⟨hf,hg,hN,fun u v hu => ?_⟩
  obtain ⟨P,Q,he⟩ := hp u v hu
  exact ⟨P.toBox,Q.toBox,he⟩

theorem PhysicalPair.greenPair (h : PhysicalPair N F G k) : GreenPair N F G k :=
  h.tiledPair.greenPair

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R12OrthoMaass

-/
section
open Filter Set MeasureTheory UpperHalfPlane Matrix
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm Pointwise InnerProductSpace
namespace Goldbach.Dyadic2k.HighModulus.R12Ortho
open BilateralLocal.Petersson R10Petersson R8Spectrum R9MS
noncomputable section
open scoped Classical

structure Maass (r s : ℕ) where
  hr : (r:ℤ) ≠ 0
  b : ℤ
  d : ℤ
  hw : (r:ℤ)*1*d-(s:ℤ)*b*1=1
  I : Type
  E : Type
  finiteE : Fintype E
  u : I → ℝ
  a : E → ℝ
  discrete : ∀ T : ℝ, Set.Finite {i : I | |u i| ≤ T}
  exceptional : ∀ i, 0 < a i ∧ a i < 1/2
  f : I → ℍ → ℂ
  g : E → ℍ → ℂ
  ordGram : R8MaassGram (r*s) f
  excGram : R8MaassGram (r*s) g
  ordEigen : ∀ i, R8Eigen (r*s) (f i)
  excEigen : ∀ i, R8Eigen (r*s) (g i)
  δ : I → ℂ
  δx : E → ℂ
  unitδ : ∀ i, ‖δ i‖ = 1
  unitδx : ∀ i, ‖δx i‖ = 1
  ordAtkin : ∀ i z, f i (dyadicAtkinLehnerGL hr hw • z) = δ i * f i z
  excAtkin : ∀ i z, g i (dyadicAtkinLehnerGL hr hw • z) = δx i * g i z
  o : I → ℕ → ℂ
  x : E → ℕ → ℂ
  ordTable : ∀ i, whittakerTable (f i) 1 (o i) (ordinaryK (u i))
  excTable : ∀ i, whittakerTable (g i) 1 (x i) (exceptionalK (a i))
  C : Type
  finiteC : Fintype C
  nonempty : Nonempty C
  F : C → ℝ → ℍ → ℂ
  A : C → ℝ → ℤ → ℂ
  A' : C → ℝ → ℤ → ℂ
  base : ∀ c t, 0 < t → R8Induced (r*s) t (F c t)
  left : ∀ c t, 0 < t → rawExpansion (F c t) (A c t) t
  right : ∀ c t, 0 < t → rawExpansion (fun z => F c t (dyadicAtkinLehnerGL hr hw • z)) (A' c t) t
  physical : ∀ c e, PhysicalPair (r*s) (F c) (F e) (if c=e then 1 else 0)

variable {r s : ℕ}

def positive (t : ℝ) : ℝ := if 0 < t then t else 1

theorem positive_pos (t : ℝ) : 0 < positive t := by
  unfold positive
  split <;> positivity

theorem positive_eq {t : ℝ} (ht : 0 < t) : positive t = t := ite_eq_left ht

theorem meas_positive : Measurable positive :=
  Measurable.ite measurableSet_Ioi measurable_id measurable_const

theorem local_positive {F : ℝ → ℍ → ℂ} (h : LocalFamily F) : LocalFamily (F ∘ positive) where
  meas := h.meas.comp ((meas_positive.comp measurable_fst).prodMk measurable_snd)
  bound := by
    intro u v hu K hK
    obtain ⟨L,hL⟩ := h.bound u v hu K hK
    refine ⟨L,fun t ht z hz => ?_⟩
    simpa only [Function.comp_apply,positive_eq (hu.trans_le ht.1)] using hL t ht z hz

def box_positive {N : ℕ} [NeZero N] {F : ℝ → ℍ → ℂ} {u v : ℝ} (hu : 0 < u)
    (P : PhysicalBox N F u v) : PhysicalBox N (F ∘ positive) u v where
  ambient x hx := by simpa only [Function.comp_apply,positive_eq (hu.trans_le hx.1)] using P.ambient x hx
  a := P.a
  b := P.b
  ha := P.ha
  hb := P.hb
  cap := P.cap
  bound j x hx := by simpa only [Function.comp_apply,positive_eq (hu.trans_le hx.1)] using P.bound j x hx

theorem pair_positive {N : ℕ} {F G : ℝ → ℍ → ℂ} {k : ℂ} (h : PhysicalPair N F G k) :
    PhysicalPair N (F ∘ positive) (G ∘ positive) k := by
  obtain ⟨hf,hg,hN,hp⟩ := h
  refine ⟨local_positive hf,local_positive hg,hN,fun u v hu => ?_⟩
  obtain ⟨P,Q,he⟩ := hp u v hu
  exact ⟨box_positive hu P,box_positive hu Q,he⟩

def atNonzero (A : ℤ → ℂ) (n : ℤ) := if n=0 then 0 else A n

theorem nonzero_expansion {f : ℍ → ℂ} {A : ℤ → ℂ} {t : ℝ} (h : rawExpansion f A t) :
    rawExpansion f (atNonzero A) t := by
  intro n hn y hy
  simpa only [atNonzero,ite_eq_right hn] using h n hn y hy

end
end Goldbach.Dyadic2k.HighModulus.R12Ortho
end

/- Source module R12OrthoPlane

-/
section
open Filter Set MeasureTheory UpperHalfPlane Matrix
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm Pointwise
namespace Goldbach.Dyadic2k.HighModulus.R12Ortho
open BilateralLocal.Petersson R8Spectrum R9MS
noncomputable section

abbrev H (N k : ℕ) := {i : Rank N k // 2 ≤ k}

namespace Maass
variable {r s : ℕ} (M : Maass r s)

inductive Label (M : Maass r s) where
  | hol (k : ℕ) (i : H (r*s) k)
  | ord (i : M.I)
  | exc (i : M.E)

abbrev Ω := M.Label ⊕ (M.C × Ioi (0:ℝ))
local instance labelMeas : MeasurableSpace M.Label := ⊤
local instance channelMeas : MeasurableSpace M.C := ⊤
local instance labelDisc : DiscreteMeasurableSpace M.Label := ⟨fun _ => trivial⟩
local instance channelDisc : DiscreteMeasurableSpace M.C := ⟨fun _ => trivial⟩

theorem singleton : MeasurableSingletonClass M.Ω := by
  constructor
  rintro (i|u)
  · simpa using (measurableSet_singleton i).inl_image (β:=M.C × Ioi (0:ℝ))
  · simpa using (measurableSet_singleton u).inr_image (α:=M.Label)

def e (c : M.C) (t : ℝ) : M.Ω := Sum.inr (c, ⟨positive t,positive_pos t⟩)

theorem e_pos (c : M.C) {t : ℝ} (ht : 0 < t) :
    M.e c t = Sum.inr (c,⟨t,ht⟩) := by
  simp [e,positive_eq ht]

theorem e_meas (c : M.C) : Measurable (M.e c) :=
  measurable_inr.comp (measurable_const.prodMk (meas_positive.subtype_mk (h:=positive_pos)))

theorem e_emb (c : M.C) : MeasurableEmbedding (fun t : Ioi (0:ℝ) => M.e c t) := by
  rw [show (fun t : Ioi (0:ℝ) => M.e c t) = fun t => Sum.inr (c,t)
    by funext t;exact M.e_pos c t.property]
  exact MeasurableEmbedding.comp
    (show MeasurableEmbedding (Sum.inr : M.C × Ioi (0:ℝ) → M.Ω) from
      ⟨Sum.inr_injective,measurable_inr,fun _ hs => hs.inr_image⟩)
    (measurableEmbedding_prodMk_left c)

def ν : Measure M.Ω :=
  Measure.sum (fun c => (volume.restrict (Ioi (0:ℝ))).map (M.e c))

def plane : R9Plane M.ν where
  C := M.C
  finite := M.finiteC
  nonempty := M.nonempty
  e := M.e
  measAxis := M.e_meas
  emb := M.e_emb
  sep c d t u _ _ he := congrArg Prod.fst (Sum.inr.inj he)
  push := rfl

theorem wave_mem (c : M.C) (t : Ioi (0:ℝ)) : Sum.inr (c,t) ∈ M.plane.W :=
  ⟨c,t,t.property,M.e_pos c t.property⟩

theorem disc_not_mem (l : M.Label) : Sum.inl l ∉ M.plane.W := by
  rintro ⟨c,t,ht,h⟩
  cases h

def freq : M.Ω → ℝ := Sum.elim (fun
    | .ord i => M.u i
    | _ => 0) (fun z => z.2)

def excFreq : M.Ω → ℝ := Sum.elim (fun
    | .exc i => M.a i
    | _ => 0) (fun _ => 0)

def weight : M.Ω → ℕ := Sum.elim (fun
    | .hol k _ => k
    | _ => 0) (fun _ => 0)

def spectrum : R8Spectrum M.Ω where
  H := H (r*s)
  fH _ := inferInstance
  I := M.I
  E := M.E
  fE := M.finiteE
  hol k i := Sum.inl (.hol k i)
  ord i := Sum.inl (.ord i)
  exc i := Sum.inl (.exc i)
  u := M.freq
  a := M.excFreq
  w := M.weight
  ν := M.ν
  mu := Measurable.of_discrete.sumElim measurable_snd.subtype_coe
  ma := Measurable.of_discrete.sumElim measurable_const
  mw := Measurable.of_discrete.sumElim measurable_const
  discrete := M.discrete
  holData _ _ _ := ⟨rfl,rfl⟩
  ordData _ := ⟨rfl,rfl⟩
  excData i := ⟨rfl,rfl,(M.exceptional i).1.le⟩
  waveData := by
    filter_upwards [M.plane.full] with z hz
    obtain ⟨c,t,_,rfl⟩ := hz
    exact ⟨rfl,rfl⟩

end Maass
end
end Goldbach.Dyadic2k.HighModulus.R12Ortho
end

/- Source module R12OrthoLabels

-/
section
open Filter Set MeasureTheory UpperHalfPlane Matrix
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm Pointwise
namespace Goldbach.Dyadic2k.HighModulus.R12Ortho
open BilateralLocal.Petersson R8Spectrum R9MS
noncomputable section

theorem hol_zero {N k : ℕ} (hk : 2 ≤ k) (F : PeterssonCuspSpace N k) : holCoeff F 0 = 0 := by
  have h : (k:ℝ)-1 ≠ 0 := by
    have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
    linarith
  simp [holCoeff,peterssonCoefficientWeight,Real.zero_rpow h]

namespace Maass
local instance {r₀ s₀ : ℕ} (M₀ : R12Ortho.Maass r₀ s₀) : MeasurableSpace M₀.Label := M₀.labelMeas
local instance {r₀ s₀ : ℕ} (M₀ : R12Ortho.Maass r₀ s₀) : MeasurableSpace M₀.C := M₀.channelMeas
local instance {r₀ s₀ : ℕ} (M₀ : R12Ortho.Maass r₀ s₀) : DiscreteMeasurableSpace M₀.Label := M₀.labelDisc
local instance {r₀ s₀ : ℕ} (M₀ : R12Ortho.Maass r₀ s₀) : DiscreteMeasurableSpace M₀.C := M₀.channelDisc
variable {r s : ℕ} [NeZero (r*s)] (M : Maass r s) (hr : Odd r) (hs : Odd s)

def holForm (k : ℕ) (i : H (r*s) k) := (basis M.hr M.hw hr hs i.property).F i

def phase : M.Ω → ℂ := Sum.elim (fun
    | .hol _ i => (basis M.hr M.hw hr hs i.property).δ i
    | .ord i => M.δ i
    | .exc i => M.δx i) (fun _ => 1)

def B : M.Ω → ℕ → ℂ := Sum.elim (fun
    | .hol k i => holCoeff (M.holForm hr hs k i)
    | .ord i => M.o i
    | .exc i => M.x i)
    (fun z => r8Unbar (atNonzero (M.A z.1 z.2)) 1 z.2)

def B' (ε : ℤ) : M.Ω → ℕ → ℂ := Sum.elim (fun
    | .hol k i => fun n => (basis M.hr M.hw hr hs i.property).δ i * holCoeff (M.holForm hr hs k i) n
    | .ord i => fun n => M.δ i * r8Signed ε (M.o i) n
    | .exc i => fun n => M.δx i * r8Signed ε (M.x i) n)
    (fun z => r8Unbar (atNonzero (M.A' z.1 z.2)) ε z.2)

theorem phase_unit : ∀ i, ‖M.phase hr hs i‖ = 1 := by
  rintro (l|w)
  · cases l with
    | hol k i => exact (basis M.hr M.hw hr hs i.property).unit i
    | ord i => exact M.unitδ i
    | exc i => exact M.unitδx i
  exact norm_one

theorem phase_zero (ε : ℤ) (i : M.Ω) :
    M.B' hr hs ε i 0 = M.phase hr hs i * r8Signed ε (M.B hr hs i) 0 := by
  rcases i with (l|z)
  · cases l with
    | hol k i =>
      by_cases he : ε=1 <;> simp [B,B',r8Signed,he,hol_zero i.property]
    | ord i => rfl
    | exc i => rfl
  by_cases he : ε=1 <;> simp [B,B',r8Signed,he,r8Unbar,atNonzero]

theorem holGram (k : ℕ) (hk : 2 ≤ k) :
    R8Gram (r*s) k (fun i => (M.holForm hr hs k i : ℍ → ℂ)) :=
  (basis M.hr M.hw hr hs hk).gram.comp Subtype.val_injective

theorem spanning (k : ℕ) (hk : 2 ≤ k) :
    Submodule.span ℂ (Set.range (M.holForm hr hs k)) = ⊤ := by
  rw [show Set.range (M.holForm hr hs k) = Set.range (basis M.hr M.hw hr hs hk).F by
        ext f
        exact ⟨fun ⟨i,h⟩ => ⟨i.val,h⟩,fun ⟨i,h⟩ => ⟨⟨i,hk⟩,h⟩⟩]
  exact (basis M.hr M.hw hr hs hk).span

def gram : M.spectrum.GramExpansion (r*s) 1 (M.B hr hs) where
  F := M.holForm hr hs
  f := M.f
  g := M.g
  holGram := M.holGram hr hs
  ordGram := M.ordGram
  excGram := M.excGram
  holTable _ _ _ := rfl
  ordTable := M.ordTable
  excTable := M.excTable

def eigensystem {ε : ℤ} (he : |ε|=1) :
    R9EigenData M.spectrum (r*s) (dyadicAtkinLehnerGL M.hr M.hw) ε (M.B hr hs) (M.B' hr hs ε) where
  d := M.gram hr hs
  δ := M.phase hr hs
  unit := M.phase_unit hr hs
  hol _ hk i := ⟨(basis M.hr M.hw hr hs hk).eigen i.val,(basis M.hr M.hw hr hs hk).slash i.val⟩
  ord i := ⟨M.ordEigen i,M.ordAtkin i⟩
  exc i := ⟨M.excEigen i,M.exceptional i,M.excAtkin i⟩
  holR k hk i := ⟨(basis M.hr M.hw hr hs hk).δ i.val • M.holForm hr hs k i,
    ((basis M.hr M.hw hr hs hk).slash i.val).symm,(r8_hol_coeff _ _).symm⟩
  ordR := by
    intro i
    change whittakerTable (fun z => M.f i (dyadicAtkinLehnerGL M.hr M.hw • z)) ε _ _
    rw [funext (M.ordAtkin i)]
    exact r8_whittaker_scale (M.δ i) (r8_real_sign (M.ordEigen i).real (M.ordTable i) he)
  excR := by
    intro i
    change whittakerTable (fun z => M.g i (dyadicAtkinLehnerGL M.hr M.hw • z)) ε _ _
    rw [funext (M.excAtkin i)]
    exact r8_whittaker_scale (M.δx i) (r8_real_sign (M.excEigen i).real (M.excTable i) he)
  zero := M.phase_zero hr hs ε

end Maass
end
end Goldbach.Dyadic2k.HighModulus.R12Ortho
end

