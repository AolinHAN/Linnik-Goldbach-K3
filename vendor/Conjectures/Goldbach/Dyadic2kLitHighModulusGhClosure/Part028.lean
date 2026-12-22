import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part027


/- Source module R11OrthoTwoRows

-/
section
open Complex Matrix Set MeasureTheory
open UpperHalfPlane hiding I
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm Pointwise
namespace Goldbach.Dyadic2k.HighModulus
open R10Petersson
open BilateralLocal.Petersson
noncomputable section

 
 
open Filter
open scoped ENNReal Topology FourierTransform

private theorem R10Petersson.peterssonWeightTwoRegularizedSeed_eq_profile (ε : ℝ) (m : ℤ) (z : ℍ) :
    peterssonWeightTwoRegularizedSeed ε m z =
      cuspPoincareSeed m (fun y : ℝ => ((y ^ ε : ℝ) : ℂ) * Complex.exp (-((2 * Real.pi * (m : ℝ) * y : ℝ) : ℂ))) z := by
  exact (mul_assoc _ _ _).symm

private theorem R10Petersson.peterssonWeightTwoRegularizedSeed_slash_height (ε : ℝ) (m : ℤ) (G : GL (Fin 2) ℝ) (z : ℍ) :
    peterssonPositiveSlash 2 G (peterssonWeightTwoRegularizedSeed ε m) z =
      (((G • z).im ^ ε : ℝ) : ℂ) * peterssonPositiveSlash 2 G (peterssonHolomorphicSeed m) z := by
  unfold peterssonPositiveSlash peterssonWeightTwoRegularizedSeed
  ring

theorem R10Petersson.peterssonWeightTwoRegularizedSeed_same_bottom (ε : ℝ) (m : ℤ) (g h : SL(2, ℤ))
    (h₀ : g 1 0 = h 1 0) (h₁ : g 1 1 = h 1 1) (z : ℍ) :
    peterssonPositiveSlash 2 (peterssonSL g) (peterssonWeightTwoRegularizedSeed ε m) z =
      peterssonPositiveSlash 2 (peterssonSL h) (peterssonWeightTwoRegularizedSeed ε m) z := by
  rw [peterssonPositiveSlash_SL, peterssonPositiveSlash_SL, h₀, h₁,
    peterssonWeightTwoRegularizedSeed_eq_profile, peterssonWeightTwoRegularizedSeed_eq_profile,
    cuspPoincareSeed_eq_of_same_bottom_row g h h₀ h₁ m _ z]

theorem R10Petersson.peterssonWeightTwoRegularizedSeed_neg (ε : ℝ) (m : ℤ) (g : SL(2, ℤ)) (z : ℍ) :
    peterssonPositiveSlash 2 (peterssonSL (-g)) (peterssonWeightTwoRegularizedSeed ε m) z =
      peterssonPositiveSlash 2 (peterssonSL g) (peterssonWeightTwoRegularizedSeed ε m) z := by
  rw [peterssonPositiveSlash_SL, peterssonPositiveSlash_SL, peterssonWeightTwoRegularizedSeed_eq_profile,
    peterssonWeightTwoRegularizedSeed_eq_profile, cuspPoincareSeed_neg_SL]
  have hD : ((-g) 1 0 : ℂ) * (z : ℂ) + ((-g) 1 1 : ℂ) =
      -((g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ)) := by
    change ((-(g 1 0) : ℤ) : ℂ) * (z : ℂ) + ((-(g 1 1) : ℤ) : ℂ) = _
    push_cast
    ring
  rw [hD, neg_sq]

private theorem R10Petersson.norm_peterssonWeightTwoRegularizedSeed_slash_le (ε : ℝ) {m : ℤ} (hm : 0 < m)
    {G : GL (Fin 2) ℝ} (hG : 0 < G.val.det) (z : ℍ) :
    ‖peterssonPositiveSlash 2 G (peterssonWeightTwoRegularizedSeed ε m) z‖ ≤
      z.im⁻¹ * (G • z).im ^ (1 + ε) := by
  have hm' : 0 ≤ (m : ℝ) := by exact_mod_cast hm.le
  have hW : 0 < (G • z).im := (G • z).im_pos
  have hPhase : ‖fourier m ((G • z).re : UnitAddCircle)‖ = 1 := (AddCircle.toCircle _).norm_coe
  rw [peterssonWeightTwoRegularizedSeed_slash_height, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hW.le _), norm_peterssonPositiveSlash_even 1 m hG]
  simp only [peterssonPowerProfile, cuspPoincareSeed, norm_mul, hPhase,
    mul_one, pow_one, Complex.norm_real, Real.norm_of_nonneg hW.le, Complex.norm_exp,
    Complex.neg_re, Complex.ofReal_re]
  rw [Real.rpow_add hW, Real.rpow_one]
  have hExp : Real.exp (-(2 * Real.pi * (m : ℝ) * (G • z).im)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  calc
    _ ≤ (G • z).im ^ ε * (z.im⁻¹ * ((G • z).im * 1)) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 1200000 in
theorem R10Petersson.summable_norm_peterssonWeightTwoRegularizedRows {N : ℕ} {m : ℤ} (hm : 0 < m)
    {ε : ℝ} (hε : 0 < ε) (z : ℍ) {W : GL (Fin 2) ℝ} (hW : 0 < W.val.det) :
    Summable (fun p : EisensteinOrientedPrimitiveRow N =>
      ‖peterssonPositiveSlash 2 (peterssonSL (orientedPrimitiveRowRepresentative N p).val * W)
        (peterssonWeightTwoRegularizedSeed ε m) z‖) := by
  let w := W • z
  let s : ℂ := ((1 + ε : ℝ) : ℂ)
  have hS : 1 < s.re := by simpa [s] using hε
  have hSum : Summable (fun p : EisensteinOrientedPrimitiveRow N => z.im⁻¹ * ‖eisensteinLatticeTerm w s p.val‖) :=
    ((summable_norm_eisensteinLatticeTerm w hS).comp_injective Subtype.val_injective).mul_left z.im⁻¹
  refine hSum.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
  let g := (orientedPrimitiveRowRepresentative N p).val
  have hDet : 0 < (peterssonSL g * W).val.det := by
    rw [show (peterssonSL g * W).val.det = (peterssonSL g).val.det * W.val.det from Matrix.det_mul _ _,
      peterssonSL_det, one_mul]
    exact hW
  have hAction : (peterssonSL g * W) • z = g • w := by
    rw [mul_smul]
    exact oldform_realGL_SL _ _
  have hBottom : (g 1 0, g 1 1) = p.val := orientedPrimitiveRowRepresentative_bottom N p
  have hHeight : (g • w).im = w.im / Complex.normSq (latticeDenominator w p.val) := by
    have h₀ : g 1 0 = p.val.1 := congrArg Prod.fst hBottom
    have h₁ : g 1 1 = p.val.2 := congrArg Prod.snd hBottom
    rw [ModularGroup.im_smul_eq_div_normSq, modular_denominator, h₀, h₁, latticeDenominator]
  have hEq : ‖eisensteinLatticeTerm w s p.val‖ = (g • w).im ^ (1 + ε) := by
    rw [eisensteinLatticeTerm, ← hHeight, Complex.norm_cpow_real, Complex.norm_real,
      Real.norm_of_nonneg (g • w).im_pos.le]
  exact (norm_peterssonWeightTwoRegularizedSeed_slash_le ε hm hDet z).trans_eq (by rw [hAction, hEq])

set_option maxHeartbeats 1500000 in
 
 
theorem R10Petersson.continuous_peterssonWeightTwoRegularizedSeries (N : ℕ) {m : ℤ} (hm : 0 < m)
    {ε : ℝ} (hε : 0 < ε) : Continuous (peterssonWeightTwoRegularizedSeries N m ε) := by
  let R := EisensteinOrientedPrimitiveRow N
  let F (p : R) := peterssonPositiveSlash 2 (peterssonSL (orientedPrimitiveRowRepresentative N p).val)
    (peterssonWeightTwoRegularizedSeed ε m)
  have hFC (p : R) : Continuous (F p) := by
    let g := (orientedPrimitiveRowRepresentative N p).val
    have hS : Continuous (peterssonWeightTwoRegularizedSeed ε m) := by
      unfold peterssonWeightTwoRegularizedSeed
      have hPow : Continuous (fun z : ℍ => z.im ^ ε) :=
        continuous_im.rpow_const fun z => Or.inl z.im_pos.ne'
      have hSeed : Continuous (peterssonHolomorphicSeed m) := by
        show Continuous (fun z : ℍ => peterssonHolomorphicSeed m z)
        simp_rw [peterssonHolomorphicSeed_eq_exp]
        fun_prop
      exact (Complex.continuous_ofReal.comp hPow).mul hSeed
    have hDen : Continuous (fun z : ℍ => UpperHalfPlane.denom (peterssonSL g) z) :=
      (continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const
    change Continuous (peterssonPositiveSlash 2 (peterssonSL g) (peterssonWeightTwoRegularizedSeed ε m))
    unfold peterssonPositiveSlash
    exact ((continuous_const.div hDen (UpperHalfPlane.denom_ne_zero _)).pow 2).mul
      (hS.comp (continuous_const_smul _))
  rw [continuous_iff_continuousAt]
  intro z
  let a := z.im / 2
  let b := z.im + 1
  let M := ‖(z : ℂ)‖ + 1
  let K := {w : ℍ | a ≤ w.im ∧ w.im ≤ b ∧ ‖(w : ℂ)‖ ≤ M}
  have ha : 0 < a := half_pos z.im_pos
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hK : K ∈ 𝓝 z := by
    have h₁ : ∀ᶠ w : ℍ in 𝓝 z, a ≤ w.im :=
      UpperHalfPlane.continuous_im.continuousAt (Ici_mem_nhds (show a < z.im by dsimp only [a]; linarith [z.im_pos]))
    have h₂ : ∀ᶠ w : ℍ in 𝓝 z, w.im ≤ b :=
      UpperHalfPlane.continuous_im.continuousAt (Iic_mem_nhds (show z.im < b by dsimp only [b]; linarith))
    have h₃ : ∀ᶠ w : ℍ in 𝓝 z, ‖(w : ℂ)‖ ≤ M :=
      UpperHalfPlane.continuous_coe.norm.continuousAt (Iic_mem_nhds (show ‖(z : ℂ)‖ < M by dsimp only [M]; linarith))
    exact h₁.and (h₂.and h₃)
  let σ := 1 + ε
  let s : ℂ := (σ : ℂ)
  have hσ : 1 < σ := by unfold σ; linarith
  have hs : 1 < s.re := hσ
  let C := a⁻¹ * ((b * eisensteinLatticeBoundConstant a M) ^ σ /
    ((a * eisensteinLatticeBoundConstant a M) ^ σ))
  let B (p : R) := C * eisensteinLatticeMajorant a M σ p.val
  have hB : Summable B := ((summable_eisensteinLatticeMajorant a M hσ).mul_left C).comp_injective Subtype.val_injective
  have hTrue (p : R) (w : ℍ) (hw : w ∈ K) : ‖F p w‖ ≤ B p := by
    let g := (orientedPrimitiveRowRepresentative N p).val
    have hBottom : (g 1 0, g 1 1) = p.val := orientedPrimitiveRowRepresentative_bottom N p
    have hHeight : (g • w).im = w.im / Complex.normSq (latticeDenominator w p.val) := by
      have h₀ : g 1 0 = p.val.1 := congrArg Prod.fst hBottom
      have h₁ : g 1 1 = p.val.2 := congrArg Prod.snd hBottom
      rw [ModularGroup.im_smul_eq_div_normSq, modular_denominator, h₀, h₁, latticeDenominator]
    change ‖peterssonPositiveSlash 2 (peterssonSL g) (peterssonWeightTwoRegularizedSeed ε m) w‖ ≤ _
    refine (norm_peterssonWeightTwoRegularizedSeed_slash_le ε hm (peterssonSL_det g |>.symm ▸ zero_lt_one) w).trans ?_
    rw [show peterssonSL g • w = g • w from oldform_realGL_SL _ _]
    have hEq : ‖eisensteinLatticeTerm w s p.val‖ = (g • w).im ^ σ := by
      rw [eisensteinLatticeTerm, ← hHeight, Complex.norm_cpow_real, Complex.norm_real,
        Real.norm_of_nonneg (g • w).im_pos.le]
    change w.im⁻¹ * (g • w).im ^ σ ≤ _
    rw [← hEq]
    have hW := norm_eisensteinLatticeTerm_le w hw.2.2 hs p.val
    calc
      _ ≤ a⁻¹ * eisensteinLatticeMajorant w.im M σ p.val :=
        mul_le_mul (inv_anti₀ ha hw.1) hW (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        have hCA := eisensteinLatticeBoundConstant_pos ha hM
        have hCW := eisensteinLatticeBoundConstant_pos w.im_pos hM
        have hD : (w.im * eisensteinLatticeBoundConstant w.im M) ^ σ ≤ (b * eisensteinLatticeBoundConstant a M) ^ σ := by
          refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
          exact mul_le_mul hw.2.1 (eisensteinLatticeBoundConstant_antitone ha hw.1 hM) hCW.le
            (by dsimp only [b]; positivity)
        have hc : (a * eisensteinLatticeBoundConstant a M) ^ σ ≠ 0 := (Real.rpow_pos_of_pos (mul_pos ha hCA) _).ne'
        unfold B C eisensteinLatticeMajorant
        rw [div_eq_mul_inv]
        calc
          _ ≤ a⁻¹ * ((b * eisensteinLatticeBoundConstant a M) ^ σ *
              ((1 + |(p.val.1 : ℝ)|) ^ (-σ) * (1 + |(p.val.2 : ℝ)|) ^ (-σ))) := by gcongr
          _ = _ := by field_simp
  exact ((continuousOn_tsum (fun p => (hFC p).continuousOn) hB hTrue) z (mem_of_mem_nhds hK)).continuousAt hK

private theorem CrossCuspCell.peterssonWeightTwoRegularized_eq_rowRepresentative {r s c : ℕ}
    (hr : 1 < r) (hs : 0 < s) (hsc : 0 < s * c) (P : CrossCuspCell r s c) (m : ℤ) (ε : ℝ)
    {W : GL (Fin 2) ℝ} (hW : 0 < W.val.det) (z : ℍ) :
    peterssonPositiveSlash 2 (peterssonSL (orientedPrimitiveRowRepresentative (r * s)
      ((crossPoincareRowEquiv hr hs).symm (P.toCrossRow hsc))).val * W)
        (peterssonWeightTwoRegularizedSeed ε m) z =
    peterssonPositiveSlash 2 (peterssonSL (P.toSL * (cuspOneOverMatrix (s : ℤ))⁻¹) * W)
        (peterssonWeightTwoRegularizedSeed ε m) z := by
  let g := P.toSL * (cuspOneOverMatrix (s : ℤ))⁻¹
  let G := (orientedPrimitiveRowRepresentative (r * s)
    ((crossPoincareRowEquiv hr hs).symm (P.toCrossRow hsc))).val
  have hSL (v : SL(2, ℤ)) : 0 < (peterssonSL v).val.det := (peterssonSL_det v).symm ▸ zero_lt_one
  change peterssonPositiveSlash 2 (peterssonSL G * W) (peterssonWeightTwoRegularizedSeed ε m) z =
    peterssonPositiveSlash 2 (peterssonSL g * W) (peterssonWeightTwoRegularizedSeed ε m) z
  rw [← peterssonPositiveSlash_mul 2 (hSL G) hW, ← peterssonPositiveSlash_mul 2 (hSL g) hW]
  have hItem : peterssonPositiveSlash 2 (peterssonSL G) (peterssonWeightTwoRegularizedSeed ε m) (W • z) =
      peterssonPositiveSlash 2 (peterssonSL g) (peterssonWeightTwoRegularizedSeed ε m) (W • z) := by
    rcases P.rowRepresentative_bottom_choices hr hs hsc with h | h
    · exact peterssonWeightTwoRegularizedSeed_same_bottom ε m G g (congrArg Prod.fst h) (congrArg Prod.snd h) (W • z)
    · rw [← peterssonWeightTwoRegularizedSeed_neg ε m g]
      exact peterssonWeightTwoRegularizedSeed_same_bottom ε m G (-g)
        (congrArg Prod.fst h) (congrArg Prod.snd h) (W • z)
  exact congrArg ((((Real.sqrt W.val.det : ℝ) : ℂ) / UpperHalfPlane.denom W z) ^ 2 * ·) hItem

set_option maxHeartbeats 1000000 in
private theorem CrossCuspCell.translated_peterssonWeightTwoRegularized {r s c : ℕ}
    (P : CrossCuspCell r s c) (hr : 0 < r) (hsc : 0 < s * c) {b d : ℤ}
    (hBez : (r : ℤ) * d - (s : ℤ) * b = 1) (ε : ℝ) (m : ℤ) {x y : ℝ} (hy : 0 < y) (l : ℤ) :
    let W := dyadicAtkinLehnerGL (r := (r : ℤ)) (s := (s : ℤ)) (a := 1) (b := b) (c := 1) (d := d)
      (by exact_mod_cast hr.ne') (by simpa using hBez)
    let γ := (P.translate 0 l).toSL * (cuspOneOverMatrix (s : ℤ))⁻¹
    peterssonPositiveSlash 2 (peterssonSL γ * W) (peterssonWeightTwoRegularizedSeed ε m) (horocyclePoint x y hy) =
      cuspPhase m ((P.top : ℝ) / (s * c : ℕ)) *
        peterssonWeightTwoRegularizedKernel ε (Real.sqrt r * (s * c : ℕ)) m y
          (x + ((((b : ℝ) + (P.bottom : ℝ) / (s * c : ℕ)) / r) + (l : ℝ))) := by
  let W := dyadicAtkinLehnerGL (r := (r : ℤ)) (s := (s : ℤ)) (a := 1) (b := b) (c := 1) (d := d)
    (by exact_mod_cast hr.ne') (by simpa using hBez)
  let γ := (P.translate 0 l).toSL * (cuspOneOverMatrix (s : ℤ))⁻¹
  let z := horocyclePoint x y hy
  let q := Real.sqrt r * (s * c : ℕ)
  let X := x + ((((b : ℝ) + (P.bottom : ℝ) / (s * c : ℕ)) / r) + (l : ℝ))
  have hI := (P.translate 0 l).seed_normalized hsc hr hBez 0 (fun t : ℝ => (t : ℂ)) hy (x := x)
  have hHeight : ((peterssonSL γ * W) • z).im = peterssonRowHeight q y X := by
    rw [mul_smul, show peterssonSL γ • (W • z) = γ • (W • z) from oldform_realGL_SL _ _]
    have hI' : (γ • (W • z)).im = peterssonRowHeight q y
        (x + ((b : ℝ) + ((P.translate 0 l).bottom : ℝ) / (s * c : ℕ)) / r) := by
      apply Complex.ofReal_injective
      simpa [q, γ, W, z, peterssonRowHeight, realCuspPoincareKernel, cuspPhase, cuspPoincareSeed] using hI
    rw [hI']
    congr 1
    unfold X
    simp only [CrossCuspCell.translate, zero_mul, add_zero, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    have hq : ((s * c : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hsc.ne'
    have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
    ring
  change peterssonPositiveSlash 2 (peterssonSL γ * W) (peterssonWeightTwoRegularizedSeed ε m) z = _
  rw [peterssonWeightTwoRegularizedSeed_slash_height, hHeight,
    P.translated_peterssonPositiveSlash hr hsc hBez 2 m hy l, peterssonWeightTwoRegularizedKernel]
  ring

set_option maxHeartbeats 1600000 in
 
 
theorem R10Petersson.peterssonWeightTwoRegularizedSeries_atkinLehner_eq_fibers {r s : ℕ}
    (hr : 1 < r) (hs : 0 < s) (hrs : r.Coprime s) {b d : ℤ}
    (hBez : (r : ℤ) * d - (s : ℤ) * b = 1) {m : ℤ} (hm : 0 < m) {ε x y : ℝ}
    (hε : 0 < ε) (hy : 0 < y) :
    let W := dyadicAtkinLehnerGL (r := (r : ℤ)) (s := (s : ℤ)) (a := 1) (b := b) (c := 1) (d := d)
      (by exact_mod_cast (Nat.zero_lt_of_lt hr).ne') (by simpa using hBez)
    peterssonPositiveSlash 2 W (peterssonWeightTwoRegularizedSeries (r * s) m ε) (horocyclePoint x y hy) =
      peterssonWeightTwoRegularizedFibers hs hrs hBez m ε y x := by
  let hr' := Nat.zero_lt_of_lt hr
  let W := dyadicAtkinLehnerGL (r := (r : ℤ)) (s := (s : ℤ)) (a := 1) (b := b) (c := 1) (d := d)
    (by exact_mod_cast hr'.ne') (by simpa using hBez)
  let z := horocyclePoint x y hy
  let e := (crossCuspDoubleCosetsEquiv hr' hs hrs hBez).trans (crossPoincareRowEquiv hr hs).symm
  let F (p : EisensteinOrientedPrimitiveRow (r * s)) :=
    peterssonPositiveSlash 2 (peterssonSL (orientedPrimitiveRowRepresentative (r * s) p).val * W)
      (peterssonWeightTwoRegularizedSeed ε m) z
  have hW : 0 < W.val.det := by
    rw [show W.val.det = r from peterssonAtkinLehner_det hr' hBez]
    exact_mod_cast hr'
  have hLeft : peterssonPositiveSlash 2 W (peterssonWeightTwoRegularizedSeries (r * s) m ε) z = ∑' p, F p := by
    let C := (((Real.sqrt W.val.det : ℝ) : ℂ) / UpperHalfPlane.denom W z) ^ 2
    change C * (∑' p : EisensteinOrientedPrimitiveRow (r * s),
      peterssonPositiveSlash 2 (peterssonSL (orientedPrimitiveRowRepresentative (r * s) p).val)
        (peterssonWeightTwoRegularizedSeed ε m) (W • z)) = _
    rw [← tsum_mul_left]
    apply tsum_congr
    intro p
    have hG : 0 < (peterssonSL (orientedPrimitiveRowRepresentative (r * s) p).val).val.det :=
      (peterssonSL_det _).symm ▸ zero_lt_one
    exact peterssonPositiveSlash_mul 2 hG hW (peterssonWeightTwoRegularizedSeed ε m) z
  have habs : Summable (fun j => ‖F (e j)‖) :=
    (summable_norm_peterssonWeightTwoRegularizedRows hm hε z hW).comp_injective e.injective
  have hsub (c : CrossCuspModulus r) : Summable (fun j : (ZMod (s * c.val))ˣ × ℤ => ‖F (e ⟨c, j⟩)‖) :=
    habs.comp_injective (fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  change peterssonPositiveSlash 2 W (peterssonWeightTwoRegularizedSeries (r * s) m ε) z = _
  rw [hLeft, ← e.tsum_eq F, habs.of_norm.tsum_sigma' fun c => (hsub c).of_norm]
  unfold peterssonWeightTwoRegularizedFibers
  apply tsum_congr
  intro c
  let : NeZero (s * c.val) := ⟨(Nat.mul_pos hs c.property.1).ne'⟩
  let cell := crossCuspCanonicalCell hs hrs hBez c
  rw [(hsub c).of_norm.tsum_prod', tsum_fintype, peterssonWeightTwoRegularizedFiber]
  · apply Finset.sum_congr rfl
    intro u _
    rw [← tsum_mul_left]
    apply tsum_congr
    intro j
    change peterssonPositiveSlash 2 (peterssonSL (orientedPrimitiveRowRepresentative (r * s)
      ((crossPoincareRowEquiv hr hs).symm (((cell u).translate 0 j).toCrossRow
        (Nat.mul_pos hs c.property.1)))).val * W) (peterssonWeightTwoRegularizedSeed ε m) z = _
    rw [((cell u).translate 0 j).peterssonWeightTwoRegularized_eq_rowRepresentative hr hs
      (Nat.mul_pos hs c.property.1) m ε hW z]
    exact (cell u).translated_peterssonWeightTwoRegularized hr' (Nat.mul_pos hs c.property.1) hBez ε m hy j
  · intro u
    exact ((hsub c).comp_injective (Prod.mk_right_injective u)).of_norm

private def R10Petersson.peterssonInfinityPositiveRowEquiv (N : ℕ) : EisensteinPrimitiveRow N ≃ CrossPoincareRow 1 N where
  toFun p := ⟨p.val, p.property.1, p.property.2.1, by
    simpa only [Nat.cast_one, one_mul] using dvd_sub p.property.2.1 (dvd_mul_right (N : ℤ) p.val.2), p.property.2.2⟩
  invFun p := ⟨p.val, p.property.1, p.property.2.1, p.property.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

set_option maxHeartbeats 1400000 in
 
 
theorem R10Petersson.peterssonWeightTwoRegularizedSeries_infinity_eq_fibers {N : ℕ} (hN : 0 < N)
    {m : ℤ} (hm : 0 < m) {ε x y : ℝ} (hε : 0 < ε) (hy : 0 < y) :
    peterssonWeightTwoRegularizedSeries N m ε (horocyclePoint x y hy) =
      peterssonWeightTwoRegularizedSeed ε m (horocyclePoint x y hy) +
      peterssonWeightTwoRegularizedFibers hN (Nat.coprime_one_left N)
        (b := 0) (d := 1) (by norm_num) m ε y x := by
  let z := horocyclePoint x y hy
  let hBez : (1 : ℤ) * 1 - (N : ℤ) * 0 = 1 := by norm_num
  let e := (crossCuspDoubleCosetsEquiv (by decide : 0 < 1) hN (Nat.coprime_one_left N) hBez).trans
    (peterssonInfinityPositiveRowEquiv N).symm
  let R (p : EisensteinOrientedPrimitiveRow N) := peterssonPositiveSlash 2
    (peterssonSL (orientedPrimitiveRowRepresentative N p).val) (peterssonWeightTwoRegularizedSeed ε m) z
  have hR : Summable (fun p => ‖R p‖) := by
    simpa only [R, mul_one] using (summable_norm_peterssonWeightTwoRegularizedRows (N := N) hm hε z
      (W := 1) (by simp : 0 < (1 : GL (Fin 2) ℝ).val.det))
  let E := orientedPrimitiveRowOptionEquiv N
  have hRsome : Summable (fun p : EisensteinPrimitiveRow N => ‖R (E (some p))‖) :=
    hR.comp_injective (E.injective.comp (Option.some_injective _))
  have hRnone : R (E none) = peterssonWeightTwoRegularizedSeed ε m z := by
    have hRep : (orientedPrimitiveRowRepresentative N (E none)).val = (1 : SL(2, ℤ)) := by
      change (normalizedCuspRepresentative N (E.symm (E none))).val = _
      rw [Equiv.symm_apply_apply]
      rfl
    dsimp only [R]
    rw [hRep, peterssonPositiveSlash_SL]
    simp
  change (∑' p, R p) = _
  rw [← E.tsum_eq R, tsum_option_split _ hRsome.of_norm, hRnone]
  congr 1
  let T (p : EisensteinPrimitiveRow N) := R (E (some p))
  have habs : Summable (fun j => ‖T (e j)‖) := hRsome.comp_injective e.injective
  have hsub (c : CrossCuspModulus 1) : Summable (fun j : (ZMod (N * c.val))ˣ × ℤ => ‖T (e ⟨c, j⟩)‖) :=
    habs.comp_injective (fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  change (∑' p, T p) = _
  rw [← e.tsum_eq T, habs.of_norm.tsum_sigma' fun c => (hsub c).of_norm]
  unfold peterssonWeightTwoRegularizedFibers
  apply tsum_congr
  intro c
  let : NeZero (N * c.val) := ⟨(Nat.mul_pos hN c.property.1).ne'⟩
  let cell := crossCuspCanonicalCell hN (Nat.coprime_one_left N) hBez c
  rw [(hsub c).of_norm.tsum_prod', tsum_fintype, peterssonWeightTwoRegularizedFiber]
  · apply Finset.sum_congr rfl
    intro u _
    rw [← tsum_mul_left]
    apply tsum_congr
    intro j
    let P := (cell u).translate 0 j
    let v := (orientedPrimitiveRowRepresentative N (E (some (e ⟨c, (u, j)⟩)))).val
    have hv : (v 1 0, v 1 1) = (P.toSL 1 0, P.toSL 1 1) := by
      rw [show (v 1 0, v 1 1) = (E (some (e ⟨c, (u, j)⟩))).val from
        orientedPrimitiveRowRepresentative_bottom N _]
      rfl
    change peterssonPositiveSlash 2 (peterssonSL v) (peterssonWeightTwoRegularizedSeed ε m) z = _
    rw [peterssonWeightTwoRegularizedSeed_same_bottom ε m v P.toSL (congrArg Prod.fst hv) (congrArg Prod.snd hv) z]
    have h := (cell u).translated_peterssonWeightTwoRegularized (by decide : 0 < 1)
      (Nat.mul_pos hN c.property.1) hBez ε m (x := x) hy j
    let W := dyadicAtkinLehnerGL (r := 1) (s := (N : ℤ)) (a := 1) (b := 0) (c := 1) (d := 1)
      (by decide) (by norm_num)
    have hW : W = peterssonSL (cuspOneOverMatrix (N : ℤ)) := by
      have hM : dyadicAtkinLehnerMatrix 1 (N : ℤ) 1 0 1 1 = (cuspOneOverMatrix (N : ℤ)).val := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [dyadicAtkinLehnerMatrix, cuspOneOverMatrix]
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      exact congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ => (A i j : ℝ)) hM
    change peterssonPositiveSlash 2 (peterssonSL (P.toSL * (cuspOneOverMatrix (N : ℤ))⁻¹) * W)
      (peterssonWeightTwoRegularizedSeed ε m) z = _ at h
    rw [hW, ← peterssonSL_mul, inv_mul_cancel_right] at h
    exact h
  · intro u
    exact ((hsub c).comp_injective (Prod.mk_right_injective u)).of_norm

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11OrthoChartSeries

-/
section
open Complex Matrix Set MeasureTheory
open UpperHalfPlane hiding I
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm Pointwise
namespace Goldbach.Dyadic2k.HighModulus.R10Petersson
open BilateralLocal.Petersson
noncomputable section

 
 
open Filter
open scoped ENNReal Topology FourierTransform
def peterssonGeneralCuspRowMatrix {N : ℕ} {A : SL(2, ℤ)} (p : CuspTileNormalizedRow N 1 A) : SL(2, ℤ) :=
  p.property.2.choose

theorem peterssonGeneralCuspRowMatrix_bottom {N : ℕ} {A : SL(2, ℤ)} (p : CuspTileNormalizedRow N 1 A) :
    (peterssonGeneralCuspRowMatrix p) 1 0 = p.val.1 ∧ (peterssonGeneralCuspRowMatrix p) 1 1 = p.val.2 :=
  ⟨p.property.2.choose_spec.1, p.property.2.choose_spec.2.1⟩

private def peterssonGeneralCuspRowGamma {N : ℕ} {A : SL(2, ℤ)} (p : CuspTileNormalizedRow N 1 A) :
    CongruenceSubgroup.Gamma0 N :=
  ⟨1 * peterssonGeneralCuspRowMatrix p * A⁻¹, p.property.2.choose_spec.2.2⟩

private def peterssonGeneralCuspToOriented (N : ℕ) [NeZero N] (A : SL(2, ℤ)) :
    CuspTileNormalizedRow N 1 A ≃ EisensteinOrientedPrimitiveRow N :=

  (cuspTileCosetRowEquiv N A).trans
      ((normalizedCuspClassEquiv N).symm.trans (orientedPrimitiveRowOptionEquiv N))
private theorem peterssonGeneralCuspToOriented_same_class (N : ℕ) [NeZero N] (A : SL(2, ℤ))
    (p : CuspTileNormalizedRow N 1 A) :
    Quotient.mk (QuotientGroup.rightRel (gamma0Infinity N))
      (gamma0PermHom N (orientedPrimitiveRowRepresentative N (peterssonGeneralCuspToOriented N A p))) =
    Quotient.mk _ (gamma0PermHom N (peterssonGeneralCuspRowGamma p)) := by
  change normalizedCuspClassEquiv N ((orientedPrimitiveRowOptionEquiv N).symm
    (peterssonGeneralCuspToOriented N A p)) = _
  simp only [peterssonGeneralCuspToOriented, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

  rfl
private theorem peterssonGeneralCusp_regularized_slash (N : ℕ) [NeZero N] (A : SL(2, ℤ))
    (p : CuspTileNormalizedRow N 1 A) (m : ℤ) (ε : ℝ) (z : ℍ) :
    peterssonPositiveSlash 2
      (peterssonSL (orientedPrimitiveRowRepresentative N (peterssonGeneralCuspToOriented N A p)).val * peterssonSL A)
      (peterssonWeightTwoRegularizedSeed ε m) z =
    peterssonPositiveSlash 2 (peterssonSL (peterssonGeneralCuspRowMatrix p)) (peterssonWeightTwoRegularizedSeed ε m) z := by
  let G := orientedPrimitiveRowRepresentative N (peterssonGeneralCuspToOriented N A p)
  let H := peterssonGeneralCuspRowGamma p
  let M := peterssonGeneralCuspRowMatrix p
  let W := peterssonSL A
  let S := peterssonWeightTwoRegularizedSeed ε m
  have hClass := peterssonGeneralCuspToOriented_same_class N A p
  have hGa : H.val * A = M := by change (1 * M * A⁻¹) * A = M; group
  have hRow := gamma0_bottom_row_of_rightCoset_eq N G H hClass
  have hDet (g : SL(2, ℤ)) : 0 < (peterssonSL g).val.det := by rw [peterssonSL_det]; norm_num
  have hSeed : peterssonPositiveSlash 2 (peterssonSL G.val) S (W • z) =
      peterssonPositiveSlash 2 (peterssonSL H.val) S (W • z) := by
    rcases hRow with h | h
    · exact peterssonWeightTwoRegularizedSeed_same_bottom ε m G.val H.val (h 0).symm (h 1).symm (W • z)
    · rw [← peterssonWeightTwoRegularizedSeed_neg ε m H.val]
      apply peterssonWeightTwoRegularizedSeed_same_bottom ε m G.val (-H.val) _ _ (W • z)
      · change G.val 1 0 = -H.val 1 0
        rw [h 0, neg_neg]
      · change G.val 1 1 = -H.val 1 1
        rw [h 1, neg_neg]
  change peterssonPositiveSlash 2 (peterssonSL G.val * W) S z = peterssonPositiveSlash 2 (peterssonSL M) S z
  rw [← hGa, peterssonSL_mul, ← peterssonPositiveSlash_mul 2 (hDet G.val) (hDet A),
    ← peterssonPositiveSlash_mul 2 (hDet H.val) (hDet A)]
  exact congrArg ((((Real.sqrt W.val.det : ℝ) : ℂ) / UpperHalfPlane.denom W z) ^ 2 * ·) hSeed

theorem peterssonWeightTwoRegularizedSeries_chart_rows (N : ℕ) [NeZero N] (A : SL(2, ℤ))
    (m : ℤ) (ε : ℝ) (z : ℍ) :
    peterssonPositiveSlash 2 (peterssonSL A) (peterssonWeightTwoRegularizedSeries N m ε) z =
      ∑' p : CuspTileNormalizedRow N 1 A,
        peterssonPositiveSlash 2 (peterssonSL (peterssonGeneralCuspRowMatrix p))
          (peterssonWeightTwoRegularizedSeed ε m) z := by
  let W := peterssonSL A
  let E := peterssonGeneralCuspToOriented N A
  let S := peterssonWeightTwoRegularizedSeed ε m
  let F (p : EisensteinOrientedPrimitiveRow N) := peterssonPositiveSlash 2
    (peterssonSL (orientedPrimitiveRowRepresentative N p).val * W) S z
  have hDet (G : SL(2, ℤ)) : 0 < (peterssonSL G).val.det := by rw [peterssonSL_det]; norm_num
  have hLeft : peterssonPositiveSlash 2 W (peterssonWeightTwoRegularizedSeries N m ε) z = ∑' p, F p := by
    change (((Real.sqrt W.val.det : ℝ) : ℂ) / UpperHalfPlane.denom W z) ^ 2 *
      (∑' p : EisensteinOrientedPrimitiveRow N,
        peterssonPositiveSlash 2 (peterssonSL (orientedPrimitiveRowRepresentative N p).val) S (W • z)) = _
    rw [← tsum_mul_left]
    exact tsum_congr (fun p ↦ peterssonPositiveSlash_mul 2 (hDet _) (hDet A) S z)
  rw [hLeft, ← E.tsum_eq F]
  exact tsum_congr (fun p ↦ peterssonGeneralCusp_regularized_slash N A p m ε z)

theorem summable_norm_peterssonWeightTwoRegularizedChartRows {N : ℕ} [NeZero N]
    (A : SL(2, ℤ)) {m : ℤ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) (z : ℍ) :
    Summable (fun p : CuspTileNormalizedRow N 1 A ↦ ‖peterssonPositiveSlash 2
      (peterssonSL (peterssonGeneralCuspRowMatrix p)) (peterssonWeightTwoRegularizedSeed ε m) z‖) := by
  have hDet : 0 < (peterssonSL A).val.det := by rw [peterssonSL_det]; norm_num
  have h := (summable_norm_peterssonWeightTwoRegularizedRows (N := N) hm hε z hDet).comp_injective
    (peterssonGeneralCuspToOriented N A).injective
  exact h.congr (fun p ↦ congrArg norm (peterssonGeneralCusp_regularized_slash N A p m ε z))

end
end Goldbach.Dyadic2k.HighModulus.R10Petersson
end

/- Source module R11OrthoChartFourier

-/
section
open Complex Matrix Set MeasureTheory
open UpperHalfPlane hiding I
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm Pointwise
namespace Goldbach.Dyadic2k.HighModulus.R10Petersson
open BilateralLocal.Petersson
noncomputable section

 
 
open Filter
open scoped ENNReal Topology FourierTransform
def peterssonGeneralCuspShift (N c : ℕ) [NeZero c] (u : (ZMod c)ˣ) (j : ℕ) : ℝ :=
  (((u : ZMod c).val : ℤ) + (c : ℤ) * j : ℤ) / ((c * N : ℕ) : ℝ)

def peterssonGeneralCuspFiber (N c : ℕ) [NeZero c] (a b m : ℤ) (K : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ u : (ZMod c)ˣ, ∑ j ∈ Finset.range N,
    let d : ℤ := (u : ZMod c).val + (c : ℤ) * j
    (if (N : ℤ) ∣ a * c - b * d then (1 : ℂ) else 0) *
      cuspPhase m (((↑u⁻¹ : ZMod c).val : ℝ) / c) *
        ∑' l : ℤ, K (x + (peterssonGeneralCuspShift N c u j + (l : ℝ)))

  
theorem integral_peterssonGeneralCuspFiber (N c : ℕ) [NeZero c] (a b m n : ℤ)
    {K : ℝ → ℂ} (hK : Integrable K) :
    (∫ x in Ico (0 : ℝ) 1, peterssonGeneralCuspFiber N c a b m K x * cuspPhase (-n) x) =
      peterssonGeneralCuspArithmetic N c a b m n * (∫ x : ℝ, K x * cuspPhase (-n) x) := by
  let D := Ico (0 : ℝ) 1
  let d (u : (ZMod c)ˣ) (j : ℕ) : ℤ := (u : ZMod c).val + (c : ℤ) * j
  let P (u : (ZMod c)ˣ) (j : ℕ) :=
    (if (N : ℤ) ∣ a * c - b * d u j then (1 : ℂ) else 0) * cuspPhase m (((↑u⁻¹ : ZMod c).val : ℝ) / c)
  let F (u : (ZMod c)ˣ) (j : ℕ) (x : ℝ) :=
    P u j * ∑' l : ℤ, K (x + (peterssonGeneralCuspShift N c u j + (l : ℝ)))
  let G (u : (ZMod c)ˣ) (j : ℕ) (x : ℝ) := F u j x * cuspPhase (-n) x
  have hF (u : (ZMod c)ˣ) (j : ℕ) : IntegrableOn (F u j) D volume :=
    (integrable_periodized_shift K hK (peterssonGeneralCuspShift N c u j)).const_mul _
  have hG (u : (ZMod c)ˣ) (j : ℕ) : IntegrableOn (G u j) D volume := by
    have hPhase : Continuous (cuspPhase (-n)) := by unfold cuspPhase; fun_prop
    simpa only [G, IntegrableOn, mul_comm (cuspPhase (-n) _)] using (hF u j).bdd_mul (c := 1)
      hPhase.aestronglyMeasurable (Eventually.of_forall fun x ↦ (cuspPhase_norm (-n) x).le)
  have hEq (u : (ZMod c)ˣ) (j : ℕ) : (∫ x in D, G u j x) =
      P u j * (cuspPhase n (peterssonGeneralCuspShift N c u j) * ∫ x : ℝ, K x * cuspPhase (-n) x) := by
    change (∫ x in D, (P u j * _) * _) = _
    simp_rw [mul_assoc]
    rw [integral_const_mul, integral_periodized_shift_mul_cuspPhase K hK _ n]
  unfold peterssonGeneralCuspFiber peterssonGeneralCuspArithmetic
  change (∫ x in D, (∑ u, ∑ j ∈ Finset.range N, F u j x) * cuspPhase (-n) x) = _
  simp_rw [Finset.sum_mul]
  change (∫ x in D, ∑ u, ∑ j ∈ Finset.range N, G u j x) = _
  rw [integral_finsetSum _ (fun u _ ↦ integrable_finsetSum _ (fun j _ ↦ hG u j))]
  simp_rw [integral_finsetSum _ (fun j _ ↦ hG _ j), hEq]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [P, d, peterssonGeneralCuspShift]
  ring

theorem peterssonGeneralCuspFiber_integrable_norm_le (N c : ℕ) [NeZero c] (a b m : ℤ)
    {K : ℝ → ℂ} (hK : Integrable K) :
    IntegrableOn (peterssonGeneralCuspFiber N c a b m K) (Ico (0 : ℝ) 1) volume ∧
      (∫ x in Ico (0 : ℝ) 1, ‖peterssonGeneralCuspFiber N c a b m K x‖) ≤
        ((N * c : ℕ) : ℝ) * ∫ x : ℝ, ‖K x‖ := by
  let D := Ico (0 : ℝ) 1
  let d (u : (ZMod c)ˣ) (j : ℕ) : ℤ := (u : ZMod c).val + (c : ℤ) * j
  let P (u : (ZMod c)ˣ) (j : ℕ) :=
    (if (N : ℤ) ∣ a * c - b * d u j then (1 : ℂ) else 0) * cuspPhase m (((↑u⁻¹ : ZMod c).val : ℝ) / c)
  let F (u : (ZMod c)ˣ) (j : ℕ) (x : ℝ) :=
    P u j * ∑' l : ℤ, K (x + (peterssonGeneralCuspShift N c u j + (l : ℝ)))
  have hF (u : (ZMod c)ˣ) (j : ℕ) : IntegrableOn (F u j) D volume :=
    (integrable_periodized_shift K hK (peterssonGeneralCuspShift N c u j)).const_mul _
  have hP (u : (ZMod c)ˣ) (j : ℕ) : ‖P u j‖ ≤ 1 := by
    rw [show ‖P u j‖ = ‖if (N : ℤ) ∣ a * c - b * d u j then (1 : ℂ) else 0‖ by
      dsimp only [P]; rw [norm_mul, cuspPhase_norm, mul_one]]
    split <;> simp
  have hNorm (u : (ZMod c)ˣ) (j : ℕ) : (∫ x in D, ‖F u j x‖) ≤ ∫ x : ℝ, ‖K x‖ := by
    simp only [F, norm_mul, integral_const_mul]
    exact (mul_le_of_le_one_left (integral_nonneg fun _ ↦ norm_nonneg _) (hP u j)).trans
      (periodized_shift_integrable_integral_norm K hK (peterssonGeneralCuspShift N c u j)).2.2
  have hI : IntegrableOn (fun x ↦ ∑ u, ∑ j ∈ Finset.range N, F u j x) D volume :=
    integrable_finsetSum _ (fun u _ ↦ integrable_finsetSum _ (fun j _ ↦ hF u j))
  refine ⟨hI, ?_⟩
  have hMajor : IntegrableOn (fun x ↦ ∑ u, ∑ j ∈ Finset.range N, ‖F u j x‖) D volume :=
    integrable_finsetSum _ (fun u _ ↦ integrable_finsetSum _ (fun j _ ↦ (hF u j).norm))
  change (∫ x in D, ‖∑ u, ∑ j ∈ Finset.range N, F u j x‖) ≤ _
  calc
    _ ≤ ∫ x in D, ∑ u, ∑ j ∈ Finset.range N, ‖F u j x‖ :=
      integral_mono hI.norm hMajor (fun x ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _))
    _ = ∑ u, ∑ j ∈ Finset.range N, ∫ x in D, ‖F u j x‖ := by
      rw [integral_finsetSum _ (fun u _ ↦ integrable_finsetSum _ (fun j _ ↦ (hF u j).norm))]
      simp_rw [integral_finsetSum _ (fun j _ ↦ (hF _ j).norm)]
    _ ≤ ∑ _u : (ZMod c)ˣ, ∑ _j ∈ Finset.range N, ∫ x : ℝ, ‖K x‖ :=
      Finset.sum_le_sum (fun u _ ↦ Finset.sum_le_sum (fun j _ ↦ hNorm u j))
    _ = ((N * c.totient : ℕ) : ℝ) * ∫ x : ℝ, ‖K x‖ := by
      simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, Nat.cast_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left N (Nat.totient_le c))
      (integral_nonneg fun _ ↦ norm_nonneg _)

end
end Goldbach.Dyadic2k.HighModulus.R10Petersson
end

/- Source module R11OrthoTwoContour

-/
section
open Complex Matrix Set MeasureTheory
open UpperHalfPlane hiding I
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm Pointwise
namespace Goldbach.Dyadic2k.HighModulus.R10Petersson
open BilateralLocal.Petersson
noncomputable section

 
 
open Filter
open scoped ENNReal Topology FourierTransform
open Window
theorem norm_fourier_le_exp_of_horizontal_strip (f : ℂ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hf : DifferentiableOn ℂ f {z : ℂ | z.im ∈ Icc 0 A}) (g : ℝ → ℝ)
    (hg : Integrable g) (hbound : ∀ x y : ℝ, y ∈ Icc 0 A → ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ g x)
    (hpos : Tendsto g atTop (𝓝 0)) (hneg : Tendsto g atBot (𝓝 0)) {t : ℝ} (ht : t ≤ 0) :
    ‖𝓕 (fun x : ℝ => f x) t‖ ≤ Real.exp (2 * Real.pi * t * A) * ∫ x : ℝ, g x := by
  let e (z : ℂ) := Complex.exp (-(↑(2 * Real.pi * t) : ℂ) * I * z)
  let F (z : ℂ) := e z * f z
  have hF : DifferentiableOn ℂ F {z : ℂ | z.im ∈ Icc 0 A} := by
    have he : Differentiable ℂ e := by dsimp [e]; fun_prop
    exact he.differentiableOn.mul hf
  have hnorm (x y : ℝ) : ‖e ((x : ℂ) + (y : ℂ) * I)‖ = Real.exp (2 * Real.pi * t * y) := by
    dsimp only [e]
    rw [Complex.norm_exp]
    congr 1
    simp [mul_re, mul_im]
  have hFbound (x y : ℝ) (hy : y ∈ Icc 0 A) : ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤ g x := by
    simp only [F, norm_mul, hnorm]
    have he : Real.exp (2 * Real.pi * t * y) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht) hy.1)
    exact (mul_le_mul he (hbound x y hy) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hint (y : ℝ) (hy : y ∈ Icc 0 A) : Integrable (fun x : ℝ => F ((x : ℂ) + (y : ℂ) * I)) := by
    have hcont : Continuous (fun x : ℝ => F ((x : ℂ) + (y : ℂ) * I)) := by
      rw [← continuousOn_univ]
      refine hF.continuousOn.comp (by fun_prop) ?_
      intro x _
      simpa [mul_im] using hy
    exact hg.mono' hcont.aestronglyMeasurable (Eventually.of_forall (fun x => hFbound x y hy))
  have hline₀ : Integrable (fun x : ℝ => F x) := by simpa using hint 0 ⟨le_rfl, hA⟩
  have hlineA := hint A ⟨hA, le_rfl⟩
  have hshift := integral_horizontal_strip_eq F hA hF hline₀ hlineA g hFbound hpos hneg
  have hFourier : 𝓕 (fun x : ℝ => f x) t = ∫ x : ℝ, F x := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [F, e, smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [hFourier, hshift, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono hlineA.norm (hg.const_mul _)
  intro x
  simp only [F, norm_mul, hnorm]
  exact mul_le_mul_of_nonneg_left (hbound x A ⟨hA, le_rfl⟩) (Real.exp_nonneg _)

private def peterssonRowHeightComplex (q y : ℝ) (z : ℂ) : ℂ :=
  (((y / q ^ 2 : ℝ) : ℂ)) / (z ^ 2 + (y : ℂ) ^ 2)

private def peterssonWeightTwoKernelComplex (ε q m y : ℝ) (z : ℂ) : ℂ :=
  peterssonRowHeightComplex q y z ^ (ε : ℂ) *
    ((((q : ℂ) * (z + (y : ℂ) * I)) ^ 2)⁻¹ *
      Complex.exp (-(((2 * Real.pi * m : ℝ) : ℂ) * I) / ((q : ℂ) ^ 2 * (z + (y : ℂ) * I))))

private theorem peterssonComplexDenominator_re (y : ℝ) (z : ℂ) :
    (z ^ 2 + (y : ℂ) ^ 2).re = z.re ^ 2 + y ^ 2 - z.im ^ 2 := by
  simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]
  ring

private theorem peterssonComplexDenominator_re_ge {y : ℝ} (_hy : 0 < y)
    {z : ℂ} (hz : |z.im| ≤ y / 2) : y ^ 2 / 2 ≤ (z ^ 2 + (y : ℂ) ^ 2).re := by
  rw [peterssonComplexDenominator_re]
  have hz2 := sq_le_sq' ((abs_le.mp hz).1) ((abs_le.mp hz).2)
  nlinarith [sq_nonneg z.re, sq_nonneg y]

private theorem peterssonRowHeightComplex_re_pos {q y : ℝ} (hq : 0 < q) (hy : 0 < y)
    {z : ℂ} (hz : |z.im| ≤ y / 2) : 0 < (peterssonRowHeightComplex q y z).re := by
  let D := z ^ 2 + (y : ℂ) ^ 2
  have hD : 0 < D.re := (by positivity : 0 < y ^ 2 / 2).trans_le (peterssonComplexDenominator_re_ge hy hz)
  have hD₀ : D ≠ 0 := by intro h; simp [h] at hD
  unfold peterssonRowHeightComplex
  rw [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
  exact div_pos (mul_pos (by positivity) hD) (Complex.normSq_pos.mpr hD₀)

set_option maxHeartbeats 1000000 in
private theorem differentiableOn_peterssonWeightTwoKernelComplex (ε m : ℝ) {q y : ℝ}
    (hq : 0 < q) (hy : 0 < y) :
    DifferentiableOn ℂ (peterssonWeightTwoKernelComplex ε q m y) {z : ℂ | |z.im| ≤ y / 2} := by
  let S := {z : ℂ | |z.im| ≤ y / 2}
  have hD (z : ℂ) (hz : z ∈ S) : z ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by
    have hr := peterssonComplexDenominator_re_ge hy hz
    intro h
    rw [h, Complex.zero_re] at hr
    exact (not_le_of_gt (by positivity : 0 < y ^ 2 / 2)) hr
  have hW (z : ℂ) (hz : z ∈ S) : z + (y : ℂ) * I ≠ 0 := by
    have hi : 0 < z.im + y := by
      have hb := (abs_le.mp (show |z.im| ≤ y / 2 from hz)).1
      linarith
    intro h
    have := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero, Complex.zero_im] at this
    linarith
  have hQ : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  unfold peterssonWeightTwoKernelComplex
  apply DifferentiableOn.mul
  · apply DifferentiableOn.cpow_const
    · change DifferentiableOn ℂ (fun z : ℂ => ((y / q ^ 2 : ℝ) : ℂ) / (z ^ 2 + (y : ℂ) ^ 2)) S
      exact (differentiableOn_const _).div ((differentiableOn_id.pow 2).add
        (differentiableOn_const _)) hD
    · intro z hz
      exact Complex.mem_slitPlane_iff.mpr (Or.inl (peterssonRowHeightComplex_re_pos hq hy hz))
  · have hW' : DifferentiableOn ℂ (fun z : ℂ => z + (y : ℂ) * I) S :=
      differentiableOn_id.add (differentiableOn_const _)
    refine (((differentiableOn_const _).mul hW').pow 2 |>.inv ?_).mul
      (((differentiableOn_const _).div ((differentiableOn_const _).mul hW') ?_).cexp)
    · exact fun z hz => pow_ne_zero _ (mul_ne_zero hQ (hW z hz))
    · exact fun z hz => mul_ne_zero (pow_ne_zero _ hQ) (hW z hz)

private theorem peterssonWeightTwoKernelComplex_real (ε m : ℝ) {q y : ℝ} (hq : 0 < q)
    (hy : 0 < y) (x : ℝ) :
    peterssonWeightTwoKernelComplex ε q m y x = peterssonWeightTwoRegularizedKernel ε q m y x := by
  have hB : 0 ≤ peterssonRowHeight q y x := by unfold peterssonRowHeight; positivity
  have hR : peterssonRowHeightComplex q y (x : ℂ) = (peterssonRowHeight q y x : ℂ) := by
    simp only [peterssonRowHeightComplex, peterssonRowHeight, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_mul, Complex.ofReal_add]
    have hQ : (q : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hq.ne')
    have hD : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    field_simp
  unfold peterssonWeightTwoKernelComplex peterssonWeightTwoRegularizedKernel
  rw [hR, ← Complex.ofReal_cpow hB]
  rfl

private def peterssonWeightTwoContourMajorant (q y x : ℝ) : ℝ :=
  (max 1 (2 / y) * (min 1 ((y / 2) ^ 2))⁻¹ * (q ^ 2)⁻¹) * (1 + x ^ 2)⁻¹

set_option maxHeartbeats 1000000 in
private theorem norm_peterssonWeightTwoKernelComplex_le {ε q m y : ℝ} (hq : 1 ≤ q)
    (hm : 0 ≤ m) (hy : 0 < y) (hε : ε ∈ Icc (0 : ℝ) 1) (x a : ℝ) (ha : |a| ≤ y / 2) :
    ‖peterssonWeightTwoKernelComplex ε q m y ((x : ℂ) + (a : ℂ) * I)‖ ≤
      peterssonWeightTwoContourMajorant q y x := by
  let z := (x : ℂ) + (a : ℂ) * I
  let D := z ^ 2 + (y : ℂ) ^ 2
  have hz : |z.im| ≤ y / 2 := by simpa [z, Complex.mul_im] using ha
  have hD : y ^ 2 / 2 ≤ ‖D‖ := (peterssonComplexDenominator_re_ge hy hz).trans
    ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hReg : ‖peterssonRowHeightComplex q y z‖ ≤ 2 / y := by
    have hBase : y / q ^ 2 ≤ y := div_le_self hy.le (by nlinarith)
    unfold peterssonRowHeightComplex
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ y / q ^ 2)]
    calc
      _ ≤ (y / q ^ 2) / (y ^ 2 / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hD
      _ ≤ y / (y ^ 2 / 2) := div_le_div_of_nonneg_right hBase (by positivity)
      _ = _ := by field_simp [hy.ne']
  have hReg' : ‖peterssonRowHeightComplex q y z ^ (ε : ℂ)‖ ≤ max 1 (2 / y) := by
    rw [Complex.norm_cpow_real]
    by_cases h : 1 ≤ ‖peterssonRowHeightComplex q y z‖
    · exact ((Real.rpow_le_rpow_of_exponent_le h hε.2).trans_eq (Real.rpow_one _)).trans
        (hReg.trans (le_max_right _ _))
    · exact (Real.rpow_le_one (norm_nonneg _) (le_of_not_ge h) hε.1).trans (le_max_left _ _)
  have haY : y / 2 ≤ a + y := by linarith [(abs_le.mp ha).1]
  have hyA : 0 < a + y := (half_pos hy).trans_le haY
  have hZ : z + (y : ℂ) * I = (x : ℂ) + ((a + y : ℝ) : ℂ) * I := by
    dsimp only [z]
    push_cast
    ring
  have hM := norm_peterssonLineKernel_le 2 (zero_lt_one.trans_le hq) hm hyA x
  have hWnorm : ‖((a + y : ℝ) : ℂ) + (x : ℂ) * I‖ ^ 2 = (a + y) ^ 2 + x ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, sub_zero, add_zero, zero_add, mul_one, pow_two]
  let c := min 1 ((y / 2) ^ 2)
  have hc : 0 < c := lt_min zero_lt_one (sq_pos_of_pos (half_pos hy))
  have hcX : c * (1 + x ^ 2) ≤ (a + y) ^ 2 + x ^ 2 := by
    rw [mul_add, mul_one]
    exact add_le_add ((min_le_right _ _).trans (pow_le_pow_left₀ (half_pos hy).le haY 2))
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) ((y / 2) ^ 2)) (sq_nonneg x))
  unfold peterssonWeightTwoKernelComplex
  change ‖peterssonRowHeightComplex q y z ^ (ε : ℂ) * _‖ ≤ _
  rw [hZ, norm_mul]
  change _ * ‖peterssonLineKernel 2 q m (a + y) x‖ ≤ _
  apply (mul_le_mul hReg' hM (norm_nonneg _) (zero_le_one.trans (le_max_left _ _))).trans
  rw [norm_inv, norm_pow, hWnorm]
  change max 1 (2 / y) * ((q ^ 2)⁻¹ * ((a + y) ^ 2 + x ^ 2)⁻¹) ≤
    (max 1 (2 / y) * c⁻¹ * (q ^ 2)⁻¹) * (1 + x ^ 2)⁻¹
  have hInv := inv_anti₀ (mul_pos hc (by positivity)) hcX
  rw [mul_inv] at hInv
  calc
    _ ≤ max 1 (2 / y) * ((q ^ 2)⁻¹ * (c⁻¹ * (1 + x ^ 2)⁻¹)) := by gcongr
    _ = _ := by ring

def peterssonWeightTwoContourConstant (y : ℝ) : ℝ :=
  max 1 (2 / y) * (min 1 ((y / 2) ^ 2))⁻¹ * ∫ x : ℝ, (1 + x ^ 2)⁻¹

private theorem peterssonWeightTwoContourMajorant_neg (q y x : ℝ) :
    peterssonWeightTwoContourMajorant q y (-x) = peterssonWeightTwoContourMajorant q y x := by
  simp only [peterssonWeightTwoContourMajorant, neg_sq]

set_option maxHeartbeats 1200000 in
 
 
theorem norm_integral_peterssonWeightTwoRegularizedKernel_exp_le {q m y ε : ℝ}
    (hq : 1 ≤ q) (hm : 0 ≤ m) (hy : 0 < y) (hε : ε ∈ Icc (0 : ℝ) 1) (n : ℝ) :
    ‖∫ x : ℝ, peterssonWeightTwoRegularizedKernel ε q m y x *
      Complex.exp (((-2 * Real.pi * x * n : ℝ) : ℂ) * I)‖ ≤
        Real.exp (-Real.pi * y * |n|) * peterssonWeightTwoContourConstant y / q ^ 2 := by
  let F := peterssonWeightTwoKernelComplex ε q m y
  let G := peterssonWeightTwoContourMajorant q y
  have hF := differentiableOn_peterssonWeightTwoKernelComplex ε m (zero_lt_one.trans_le hq) hy
  have hG : Integrable G := integrable_inv_one_add_sq.const_mul _
  have hP : Tendsto (fun x : ℝ => 1 + x ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun x => le_add_of_nonneg_left zero_le_one) (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hPos : Tendsto G atTop (𝓝 0) := by
    change Tendsto (fun x : ℝ => (max 1 (2 / y) * (min 1 ((y / 2) ^ 2))⁻¹ * (q ^ 2)⁻¹) *
      (1 + x ^ 2)⁻¹) atTop (𝓝 0)
    simpa only [Function.comp_def, mul_zero] using
      (tendsto_inv_atTop_zero.comp hP).const_mul (max 1 (2 / y) * (min 1 ((y / 2) ^ 2))⁻¹ * (q ^ 2)⁻¹)
  have hNeg : Tendsto G atBot (𝓝 0) := by
    have h := hPos.comp tendsto_neg_atBot_atTop (α := ℝ)
    simpa only [Function.comp_def, G, peterssonWeightTwoContourMajorant_neg] using h
  have hStr (x a : ℝ) (ha : |a| ≤ y / 2) : ‖F ((x : ℂ) + (a : ℂ) * I)‖ ≤ G x :=
    norm_peterssonWeightTwoKernelComplex_le hq hm hy hε x a ha
  have hnBound : ‖𝓕 (fun x : ℝ => F x) n‖ ≤ Real.exp (-Real.pi * y * |n|) * ∫ x : ℝ, G x := by
    by_cases hn : n ≤ 0
    · have hStrip : DifferentiableOn ℂ F {z : ℂ | z.im ∈ Icc 0 (y / 2)} :=
        hF.mono fun z hz => by
          change |z.im| ≤ y / 2
          rw [abs_of_nonneg hz.1]
          exact hz.2
      have hb := norm_fourier_le_exp_of_horizontal_strip F (half_pos hy).le hStrip G hG
        (fun x a ha => hStr x a (by rw [abs_of_nonneg ha.1]; exact ha.2)) hPos hNeg hn
      rwa [show 2 * Real.pi * n * (y / 2) = -Real.pi * y * |n| by rw [abs_of_nonpos hn]; ring] at hb
    · have hStrip : DifferentiableOn ℂ (fun z : ℂ => F (-z)) {z : ℂ | z.im ∈ Icc 0 (y / 2)} := by
        refine hF.comp differentiableOn_id.neg ?_
        intro z hz
        change |(-z).im| ≤ y / 2
        rw [Complex.neg_im, abs_neg, abs_of_nonneg hz.1]
        exact hz.2
      have hB (x a : ℝ) (ha : a ∈ Icc 0 (y / 2)) : ‖F (-((x : ℂ) + (a : ℂ) * I))‖ ≤ G x := by
        have hb := hStr (-x) (-a) (by rw [abs_neg, abs_of_nonneg ha.1]; exact ha.2)
        simpa only [Complex.ofReal_neg, neg_mul, ← neg_add, G, peterssonWeightTwoContourMajorant_neg] using hb
      have hb := norm_fourier_le_exp_of_horizontal_strip _ (half_pos hy).le hStrip G hG hB hPos hNeg
        (show -n ≤ 0 from neg_nonpos.mpr (le_of_not_ge hn))
      have hReflect : 𝓕 (fun x : ℝ => F (-(x : ℂ))) (-n) = 𝓕 (fun x : ℝ => F x) n := by
        have h := congrFun (Real.fourierInv_eq_fourier_comp_neg (fun x : ℝ => F x)) (-n)
        rw [Real.fourierInv_eq_fourier_neg, neg_neg] at h
        simpa only [Complex.ofReal_neg] using h.symm
      rw [hReflect, show 2 * Real.pi * -n * (y / 2) = -Real.pi * y * |n| by
        rw [abs_of_pos (lt_of_not_ge hn)]; ring] at hb
      exact hb
  have hInt : 𝓕 (fun x : ℝ => F x) n = ∫ x : ℝ, peterssonWeightTwoRegularizedKernel ε q m y x *
      Complex.exp (((-2 * Real.pi * x * n : ℝ) : ℂ) * I) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp_rw [F, smul_eq_mul, peterssonWeightTwoKernelComplex_real ε m (zero_lt_one.trans_le hq) hy,
      mul_comm (Complex.exp _)]
  rw [hInt] at hnBound
  refine hnBound.trans_eq ?_
  unfold G peterssonWeightTwoContourMajorant peterssonWeightTwoContourConstant
  rw [integral_const_mul, div_eq_mul_inv]
  ring

end
end Goldbach.Dyadic2k.HighModulus.R10Petersson
end

/- Source module R11OrthoTwoFourierLimit

-/
section
open Complex Matrix Set MeasureTheory
open UpperHalfPlane hiding I
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm Pointwise
namespace Goldbach.Dyadic2k.HighModulus.R10Petersson
open BilateralLocal.Petersson
noncomputable section

 
 
open Filter
open scoped ENNReal Topology FourierTransform

def peterssonWeightTwoCrossCuspMode {r s : ℕ} (hs : 0 < s) (hrs : r.Coprime s)
    (m n : ℤ) (ε y : ℝ) : ℂ :=
  ∑' c : CrossCuspModulus r, crossCuspHeightArithmetic hs hrs m n c *
    ∫ x : ℝ, peterssonWeightTwoRegularizedKernel ε (Real.sqrt r * (s * c.val : ℕ)) m y x * cuspPhase (-n) x

theorem peterssonWeightTwoCuspPhase_eq (n : ℤ) (x : ℝ) :
    cuspPhase (-n) x = Complex.exp (((-2 * Real.pi * x * (n : ℝ) : ℝ) : ℂ) * I) := by
  unfold cuspPhase
  congr 1
  push_cast
  ring

theorem summable_int_petersson_exp_abs {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => Real.exp (-a * |(n : ℝ)|)) := by
  have hA : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  have h := summable_geometric_of_lt_one (Real.exp_nonneg _) hA
  have hNat (n : ℕ) : Real.exp (-a * (n : ℝ)) = Real.exp (-a) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨h.congr (fun n => by
    simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using (hNat n).symm),
    h.congr (fun n => by
      simpa only [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using (hNat n).symm)⟩

set_option maxHeartbeats 1000000 in
 
 
theorem peterssonWeightTwoCrossCuspMode_level_majorant {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r.Coprime s) {m : ℤ} (hm : 0 < m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y > 0, ∀ ε ∈ Icc (0 : ℝ) 1, ∀ n : ℤ,
      ‖peterssonWeightTwoCrossCuspMode hs hrs m n ε y‖ ≤
        (peterssonWeightTwoContourConstant y * B) * Real.exp (-Real.pi * y * |(n : ℝ)|) := by
  obtain ⟨U, hU, hU₀, hBound⟩ := petersson_crossCusp_uniform_weil_majorant hr hs hrs hm.ne'
  refine ⟨∑' c, U c, tsum_nonneg hU₀, fun y hy ε hε n => ?_⟩
  let C := peterssonWeightTwoContourConstant y
  have hC : 0 ≤ C := by
    unfold C peterssonWeightTwoContourConstant
    exact mul_nonneg (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (inv_nonneg.mpr (le_min zero_le_one (sq_nonneg _))))
      (integral_nonneg fun _ => by positivity)
  let q (c : CrossCuspModulus r) := Real.sqrt r * (s * c.val : ℕ)
  let F (c : CrossCuspModulus r) := crossCuspHeightArithmetic hs hrs m n c *
    ∫ x : ℝ, peterssonWeightTwoRegularizedKernel ε (q c) m y x * cuspPhase (-n) x
  let A := Real.exp (-Real.pi * y * |(n : ℝ)|) * C
  have hA : 0 ≤ A := mul_nonneg (Real.exp_nonneg _) hC
  have hq (c : CrossCuspModulus r) : 1 ≤ q c := by
    have hR : 1 ≤ Real.sqrt (r : ℝ) := by
      simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ r by exact_mod_cast hr)
    exact one_le_mul_of_one_le_of_one_le hR (by exact_mod_cast (Nat.mul_pos hs c.property.1))
  have hF (c : CrossCuspModulus r) : ‖F c‖ ≤ A * U c := by
    dsimp only [F]
    simp_rw [peterssonWeightTwoCuspPhase_eq, norm_mul]
    have hm' : 0 ≤ (m : ℝ) := by exact_mod_cast hm.le
    refine (mul_le_mul_of_nonneg_left (norm_integral_peterssonWeightTwoRegularizedKernel_exp_le
      (hq c) hm' hy hε (n : ℝ)) (norm_nonneg _)).trans ?_
    change ‖crossCuspHeightArithmetic hs hrs m n c‖ * (A / (q c) ^ 2) ≤ A * U c
    rw [show ‖crossCuspHeightArithmetic hs hrs m n c‖ * (A / (q c) ^ 2) =
      A * (‖crossCuspHeightArithmetic hs hrs m n c‖ / (q c) ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left (hBound n c) hA
  have hAS := hU.mul_left A
  have hfS : Summable (fun c => ‖F c‖) := hAS.of_nonneg_of_le (fun _ => norm_nonneg _) hF
  change ‖∑' c, F c‖ ≤ _
  exact (norm_tsum_le_tsum_norm hfS).trans ((hfS.tsum_le_tsum hF hAS).trans_eq (by
    rw [tsum_mul_left]
    unfold A
    ring))

  
theorem peterssonWeightTwoCrossCuspMode_uniform_majorant {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r.Coprime s) {m : ℤ} (hm : 0 < m) {y : ℝ} (hy : 0 < y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ), ε ∈ Icc (0 : ℝ) 1 → ∀ n : ℤ,
      ‖peterssonWeightTwoCrossCuspMode hs hrs m n ε y‖ ≤ C * Real.exp (-Real.pi * y * |(n : ℝ)|) := by
  obtain ⟨B, hB, h⟩ := peterssonWeightTwoCrossCuspMode_level_majorant hr hs hrs hm
  have hC : 0 ≤ peterssonWeightTwoContourConstant y := by
    unfold peterssonWeightTwoContourConstant
    exact mul_nonneg (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (inv_nonneg.mpr (le_min zero_le_one (sq_nonneg _))))
      (integral_nonneg fun _ => by positivity)
  exact ⟨peterssonWeightTwoContourConstant y * B, mul_nonneg hC hB, h y hy⟩

theorem summable_peterssonWeightTwoCrossCuspMode {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r.Coprime s) {m : ℤ} (hm : 0 < m) {y : ℝ} (hy : 0 < y) {ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) 1) : Summable (fun n : ℤ => peterssonWeightTwoCrossCuspMode hs hrs m n ε y) := by
  obtain ⟨C, _, hB⟩ := peterssonWeightTwoCrossCuspMode_uniform_majorant hr hs hrs hm hy
  apply Summable.of_norm_bounded ((summable_int_petersson_exp_abs (mul_pos Real.pi_pos hy)).mul_left C)
  exact fun n => by simpa only [neg_mul] using hB ε hε n

theorem peterssonWeightTwoContourConstant_antitone {a y : ℝ} (ha : 0 < a) (h : a ≤ y) :
    peterssonWeightTwoContourConstant y ≤ peterssonWeightTwoContourConstant a := by
  unfold peterssonWeightTwoContourConstant
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => by positivity)
  refine mul_le_mul (max_le_max le_rfl (div_le_div_of_nonneg_left (by norm_num) ha h)) ?_ (by positivity) (by positivity)
  apply inv_anti₀ (lt_min zero_lt_one (sq_pos_of_pos (half_pos ha)))
  exact min_le_min le_rfl (pow_le_pow_left₀ (half_pos ha).le (div_le_div_of_nonneg_right h (by norm_num)) 2)

set_option maxHeartbeats 1000000 in
 
 
theorem peterssonWeightTwoCrossCuspFourier_uniform_bound {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r.Coprime s) {m : ℤ} (hm : 0 < m) {Y : ℝ} (hY : 0 < Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ≥ Y, ∀ ε ∈ Icc (0 : ℝ) 1, ∀ x : ℝ,
      ‖∑' n : ℤ, peterssonWeightTwoCrossCuspMode hs hrs m n ε y * cuspPhase n x‖ ≤ C := by
  obtain ⟨B, hB, h⟩ := peterssonWeightTwoCrossCuspMode_level_majorant hr hs hrs hm
  let A := peterssonWeightTwoContourConstant Y * B
  have hT (t : ℝ) : 0 ≤ peterssonWeightTwoContourConstant t := by
    unfold peterssonWeightTwoContourConstant
    exact mul_nonneg (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (inv_nonneg.mpr (le_min zero_le_one (sq_nonneg _))))
      (integral_nonneg fun _ => by positivity)
  have hA : 0 ≤ A := mul_nonneg (hT Y) hB
  let U (n : ℤ) := A * Real.exp (-(Real.pi * Y) * |(n : ℝ)|)
  have hU : Summable U := (summable_int_petersson_exp_abs (mul_pos Real.pi_pos hY)).mul_left A
  have hU₀ (n : ℤ) : 0 ≤ U n := mul_nonneg hA (Real.exp_nonneg _)
  refine ⟨∑' n, U n, tsum_nonneg hU₀, fun y hy ε hε x => ?_⟩
  let F (n : ℤ) := peterssonWeightTwoCrossCuspMode hs hrs m n ε y * cuspPhase n x
  have hF (n : ℤ) : ‖F n‖ ≤ U n := by
    unfold F
    rw [norm_mul, cuspPhase_norm, mul_one]
    refine (h y (hY.trans_le hy) ε hε n).trans ?_
    refine mul_le_mul (mul_le_mul_of_nonneg_right (peterssonWeightTwoContourConstant_antitone hY hy) hB)
      (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) hA
    nlinarith [mul_le_mul_of_nonneg_left hy (show 0 ≤ Real.pi * |(n : ℝ)| by positivity)]
  have hF' : Summable (fun n => ‖F n‖) := hU.of_nonneg_of_le (fun _ => norm_nonneg _) hF
  exact (norm_tsum_le_tsum_norm hF').trans (hF'.tsum_le_tsum hF hU)

theorem tendsto_peterssonWeightTwoCrossCuspMode_zero {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r.Coprime s) {m : ℤ} (hm : 0 < m) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun ε => peterssonWeightTwoCrossCuspMode hs hrs m n ε y) (𝓝[>] (0 : ℝ))
      (𝓝 (peterssonWeightTwoCrossCuspMode hs hrs m n 0 y)) := by
  have h := tendsto_peterssonWeightTwo_crossCusp_fourier_tsum hr hs hrs hm n hy
  simpa only [peterssonWeightTwoCrossCuspMode, peterssonWeightTwoCuspPhase_eq,
    peterssonWeightTwoRegularizedKernel, Real.rpow_zero, Complex.ofReal_one, one_mul,
    peterssonOrbitalIntegrand, peterssonLineKernel] using h

set_option maxHeartbeats 1000000 in
theorem peterssonWeightTwoCrossCuspMode_zero_nonpositive {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r.Coprime s) {m : ℤ} (_hm : 0 < m) {n : ℤ} (hn : n ≤ 0) {y : ℝ} (hy : 0 < y) :
    peterssonWeightTwoCrossCuspMode hs hrs m n 0 y = 0 := by
  unfold peterssonWeightTwoCrossCuspMode
  calc
    _ = ∑' c : CrossCuspModulus r, (0 : ℂ) := by
      apply tsum_congr
      intro c
      let q := Real.sqrt r * (s * c.val : ℕ)
      have hq : 0 < q := mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast hr)) (by exact_mod_cast Nat.mul_pos hs c.property.1)
      simp_rw [peterssonWeightTwoCuspPhase_eq, peterssonWeightTwoRegularizedKernel,
        Real.rpow_zero, Complex.ofReal_one, one_mul]
      change _ * (∫ x : ℝ, peterssonOrbitalIntegrand 2 q m n y x) = 0
      rw [integral_peterssonOrbitalIntegrand_nonpositive (j := 1) (by decide) hq (by exact_mod_cast hn) hy, mul_zero]
    _ = 0 := tsum_zero

set_option maxHeartbeats 900000 in
theorem peterssonWeightTwoCrossCuspMode_zero_positive_height {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r.Coprime s) {m n : ℤ} (hm : 0 < m) (hn : 0 < n) {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    peterssonWeightTwoCrossCuspMode hs hrs m n 0 y = (Real.exp (-(2 * Real.pi * (n : ℝ) * (y - a))) : ℂ) *
      peterssonWeightTwoCrossCuspMode hs hrs m n 0 a := by
  let q (c : CrossCuspModulus r) := Real.sqrt r * (s * c.val : ℕ)
  let C := (Real.exp (-(2 * Real.pi * (n : ℝ) * (y - a))) : ℂ)
  have hq (c : CrossCuspModulus r) : 0 < q c :=
    mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast hr)) (by exact_mod_cast Nat.mul_pos hs c.property.1)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold peterssonWeightTwoCrossCuspMode
  rw [← tsum_mul_left]
  apply tsum_congr
  intro c
  simp_rw [peterssonWeightTwoRegularizedKernel, Real.rpow_zero, Complex.ofReal_one, one_mul,
    peterssonWeightTwoCuspPhase_eq]
  change _ * (∫ x : ℝ, peterssonOrbitalIntegrand 2 (q c) m n y x) =
    C * (_ * ∫ x : ℝ, peterssonOrbitalIntegrand 2 (q c) m n a x)
  rw [integral_peterssonOrbitalIntegrand (j := 1) (by decide) (hq c) hm' hn' hy,
    integral_peterssonOrbitalIntegrand (j := 1) (by decide) (hq c) hm' hn' ha]
  have hE : Complex.exp (-((2 * Real.pi * y * (n : ℝ) : ℝ) : ℂ)) =
      C * Complex.exp (-((2 * Real.pi * a * (n : ℝ) : ℝ) : ℂ)) := by
    unfold C
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hE]
  ring

 
 
theorem tendsto_peterssonWeightTwoCrossCuspFourier_zero {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r.Coprime s) {m : ℤ} (hm : 0 < m) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    Tendsto (fun ε => ∑' n : ℤ, peterssonWeightTwoCrossCuspMode hs hrs m n ε y * cuspPhase n x)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑' n : ℤ, peterssonWeightTwoCrossCuspMode hs hrs m n 0 y * cuspPhase n x)) := by
  obtain ⟨C, _, hB⟩ := peterssonWeightTwoCrossCuspMode_uniform_majorant hr hs hrs hm hy
  have he := (summable_int_petersson_exp_abs (mul_pos Real.pi_pos hy)).mul_left C
  apply tendsto_tsum_of_dominated_convergence (bound := fun n : ℤ => C * Real.exp (-Real.pi * y * |(n : ℝ)|))
    (by simpa only [neg_mul] using he)
  · exact fun n => (tendsto_peterssonWeightTwoCrossCuspMode_zero hr hs hrs hm n hy).mul_const (cuspPhase n x)
  · have hI : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT_of_mem ⟨le_rfl, zero_lt_one⟩
    filter_upwards [hI] with ε hε
    intro n
    rw [norm_mul, cuspPhase_norm, mul_one]
    exact hB ε ⟨hε.1.le, hε.2.le⟩ n

def peterssonWeightTwoCrossCuspEndpoint {r s : ℕ} (hs : 0 < s) (hrs : r.Coprime s)
    (m : ℤ) (z : ℂ) : ℂ :=
  ∑' n : ℤ, peterssonWeightTwoCrossCuspMode hs hrs m n 0 z.im * cuspPhase n z.re

set_option maxHeartbeats 1400000 in
 
 
theorem differentiableOn_peterssonWeightTwoCrossCuspEndpoint {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r.Coprime s) {m : ℤ} (hm : 0 < m) :
    DifferentiableOn ℂ (peterssonWeightTwoCrossCuspEndpoint hs hrs m) {z : ℂ | 0 < z.im} := by
  intro z hz
  let a := z.im / 2
  have ha : 0 < a := half_pos hz
  let U : Set ℂ := {w : ℂ | a < w.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hzU : z ∈ U := by
    change z.im / 2 < z.im
    exact half_lt_self hz
  let A (n : ℤ) := peterssonWeightTwoCrossCuspMode hs hrs m n 0 a
  let E (n : ℤ) (w : ℂ) := Complex.exp (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * I * (w - (a : ℂ) * I))
  let F (n : ℤ) (w : ℂ) := if 0 < n then A n * E n w else 0
  have hEq (w : ℂ) (hw : w ∈ U) : peterssonWeightTwoCrossCuspEndpoint hs hrs m w = ∑' n : ℤ, F n w := by
    unfold peterssonWeightTwoCrossCuspEndpoint
    apply tsum_congr
    intro n
    by_cases hn : 0 < n
    · rw [peterssonWeightTwoCrossCuspMode_zero_positive_height hr hs hrs hm hn ha (ha.trans hw)]
      simp only [F, ite_eq_left hn, A]
      have hE : E n w = (Real.exp (-(2 * Real.pi * (n : ℝ) * (w.im - a))) : ℂ) * cuspPhase n w.re := by
        unfold E cuspPhase
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        apply Complex.ext <;>
          simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]
      rw [hE]
      ring
    · rw [peterssonWeightTwoCrossCuspMode_zero_nonpositive hr hs hrs hm (le_of_not_gt hn) (ha.trans hw),
        zero_mul]
      simp only [F, ite_eq_right hn]
  obtain ⟨C, _, hB⟩ := peterssonWeightTwoCrossCuspMode_uniform_majorant hr hs hrs hm ha
  have he := (summable_int_petersson_exp_abs (mul_pos Real.pi_pos ha)).mul_left C
  have hS : Summable (fun n : ℤ => ‖A n‖) := by
    apply he.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    have hb := hB 0 (by norm_num : (0 : ℝ) ∈ Icc (0 : ℝ) 1) n
    change ‖A n‖ ≤ C * Real.exp (-(Real.pi * a) * |(n : ℝ)|)
    simpa only [neg_mul] using hb
  have hF (n : ℤ) : Differentiable ℂ (F n) := by
    by_cases hn : 0 < n
    · simp only [F, ite_eq_left hn, E]
      fun_prop
    · simp only [F, ite_eq_right hn]
      exact differentiable_const _
  have hDom (n : ℤ) (w : ℂ) (hw : w ∈ U) : ‖F n w‖ ≤ ‖A n‖ := by
    by_cases hn : 0 < n
    · simp only [F, ite_eq_left hn, norm_mul]
      apply mul_le_of_le_one_right (norm_nonneg _)
      unfold E
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      have hn' : 0 ≤ (n : ℝ) := by exact_mod_cast hn.le
      have hw' : 0 ≤ w.im - a := sub_nonneg.mpr (le_of_lt hw)
      simpa [Complex.mul_re, Complex.mul_im] using
        (neg_nonpos.mpr (mul_nonneg (by positivity : 0 ≤ 2 * Real.pi * (n : ℝ)) hw'))
    · simp only [F, ite_eq_right hn, norm_zero, norm_nonneg]
  have hDiff := Complex.differentiableOn_tsum_of_summable_norm hS (fun n => (hF n).differentiableOn) hU hDom
  exact ((hDiff.congr hEq).differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt

set_option maxHeartbeats 1000000 in
 
 
theorem norm_peterssonWeightTwoCrossCuspEndpoint_le {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r.Coprime s) {m : ℤ} (hm : 0 < m) {z : ℂ} (hz : 1 ≤ z.im) :
    ‖peterssonWeightTwoCrossCuspEndpoint hs hrs m z‖ ≤
      Real.exp (-(2 * Real.pi * (z.im - 1))) * ∑' n : ℤ, ‖peterssonWeightTwoCrossCuspMode hs hrs m n 0 1‖ := by
  let A (n : ℤ) := peterssonWeightTwoCrossCuspMode hs hrs m n 0 1
  let F (n : ℤ) := peterssonWeightTwoCrossCuspMode hs hrs m n 0 z.im * cuspPhase n z.re
  let C := Real.exp (-(2 * Real.pi * (z.im - 1)))
  have hy : 0 < z.im := zero_lt_one.trans_le hz
  have hAS : Summable (fun n : ℤ => C * ‖A n‖) :=
    (summable_peterssonWeightTwoCrossCuspMode hr hs hrs hm zero_lt_one
      (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)).norm.mul_left C
  have hF (n : ℤ) : ‖F n‖ ≤ C * ‖A n‖ := by
    unfold F
    rw [norm_mul, cuspPhase_norm, mul_one]
    by_cases hn : 0 < n
    · rw [peterssonWeightTwoCrossCuspMode_zero_positive_height hr hs hrs hm hn zero_lt_one hy,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      unfold C
      apply Real.exp_le_exp.mpr
      have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
      have hY : 0 ≤ z.im - 1 := sub_nonneg.mpr hz
      nlinarith [mul_le_mul_of_nonneg_right hn₁ (show 0 ≤ 2 * Real.pi * (z.im - 1) by positivity)]
    · rw [peterssonWeightTwoCrossCuspMode_zero_nonpositive hr hs hrs hm (le_of_not_gt hn) hy, norm_zero]
      exact mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hFS : Summable (fun n => ‖F n‖) := hAS.of_nonneg_of_le (fun _ => norm_nonneg _) hF
  change ‖∑' n, F n‖ ≤ _
  exact (norm_tsum_le_tsum_norm hFS).trans ((hFS.tsum_le_tsum hF hAS).trans_eq (by rw [tsum_mul_left]))

open UpperHalfPlane in
theorem peterssonWeightTwoCrossCuspEndpoint_zero_atImInfty {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r.Coprime s) {m : ℤ} (hm : 0 < m) :
    IsZeroAtImInfty (fun z : ℍ => peterssonWeightTwoCrossCuspEndpoint hs hrs m (z : ℂ)) := by
  let C := ∑' n : ℤ, ‖peterssonWeightTwoCrossCuspMode hs hrs m n 0 1‖
  have hIm : Tendsto UpperHalfPlane.im atImInfty atTop := tendsto_comap
  have hY : ∀ᶠ z : ℍ in atImInfty, 1 ≤ z.im := hIm.eventually (eventually_ge_atTop 1)
  have hExp : Tendsto (fun z : ℍ => Real.exp (-(2 * Real.pi * (z.im - 1)))) atImInfty (𝓝 0) := by
    have hb := (tendsto_atTop_add_const_right _ (-1 : ℝ) hIm).const_mul_atTop_of_neg
      (by linarith [Real.pi_pos] : -(2 * Real.pi) < 0)
    simpa only [Function.comp_def, neg_mul, sub_eq_add_neg] using Real.tendsto_exp_atBot.comp hb
  change Tendsto (fun z : ℍ => peterssonWeightTwoCrossCuspEndpoint hs hrs m (z : ℂ)) _ _
  apply squeeze_zero_norm' (a := fun z : ℍ => Real.exp (-(2 * Real.pi * (z.im - 1))) * C)
  · filter_upwards [hY] with z hz
    exact norm_peterssonWeightTwoCrossCuspEndpoint_le hr hs hrs hm hz
  · simpa only [zero_mul] using hExp.mul_const C

end
end Goldbach.Dyadic2k.HighModulus.R10Petersson
end

/- Source module R11OrthoChartMode

-/
section
open Complex Matrix Set MeasureTheory
open UpperHalfPlane hiding I
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm Pointwise
namespace Goldbach.Dyadic2k.HighModulus.R10Petersson
open BilateralLocal.Petersson
noncomputable section

 
 
open Filter
open scoped ENNReal Topology FourierTransform
abbrev PeterssonPositiveModulus := {c : ℕ // 0 < c}

instance (c : PeterssonPositiveModulus) : NeZero c.val := ⟨c.property.ne'⟩

def peterssonGeneralCuspModulus (N : ℕ) (c : PeterssonPositiveModulus) : ℝ := (c.val : ℝ) * Real.sqrt N

theorem peterssonGeneralCuspModulus_one_le (N : ℕ) [NeZero N] (c : PeterssonPositiveModulus) :
    1 ≤ peterssonGeneralCuspModulus N c := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have h' : 1 ≤ Real.sqrt (N : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast c.property) h'

def peterssonGeneralCuspFibers (N : ℕ) (a b m : ℤ) (ε y x : ℝ) : ℂ :=
  ∑' c : PeterssonPositiveModulus, peterssonGeneralCuspFiber N c.val a b m
    (peterssonWeightTwoRegularizedKernel ε (peterssonGeneralCuspModulus N c) m y) x

def peterssonGeneralCuspMode (N : ℕ) (a b m n : ℤ) (ε y : ℝ) : ℂ :=
  ∑' c : PeterssonPositiveModulus, peterssonGeneralCuspArithmetic N c.val a b m n *
    ∫ x : ℝ, peterssonWeightTwoRegularizedKernel ε (peterssonGeneralCuspModulus N c) m y x * cuspPhase (-n) x

set_option maxHeartbeats 1250000 in
theorem integral_peterssonGeneralCuspFibers (N : ℕ) [NeZero N] (a b : ℤ) {m : ℤ} (hm : 0 < m)
    (n : ℤ) {ε y : ℝ} (hy : 0 < y) (hε : ε ∈ Ioc (0 : ℝ) 1) :
    (∫ x in Ico (0 : ℝ) 1, peterssonGeneralCuspFibers N a b m ε y x * cuspPhase (-n) x) =
      peterssonGeneralCuspMode N a b m n ε y := by
  let D := Ico (0 : ℝ) 1
  let q := peterssonGeneralCuspModulus N
  let K (c : PeterssonPositiveModulus) := peterssonWeightTwoRegularizedKernel ε (q c) m y
  let U (c : PeterssonPositiveModulus) := peterssonGeneralCuspFiber N c.val a b m (K c)
  let F (c : PeterssonPositiveModulus) (x : ℝ) := U c x * cuspPhase (-n) x
  let B := max 1 y⁻¹ * ∫ x : ℝ, ‖(((y : ℂ) + (x : ℂ) * I) ^ 2)⁻¹‖
  have hB : 0 ≤ B := mul_nonneg (zero_le_one.trans (le_max_left _ _)) (integral_nonneg fun x ↦ norm_nonneg _)
  have hm' : 0 ≤ (m : ℝ) := by exact_mod_cast hm.le
  have hq (c : PeterssonPositiveModulus) : 1 ≤ q c := peterssonGeneralCuspModulus_one_le N c
  have hK (c : PeterssonPositiveModulus) : Integrable (K c) :=
    integrable_peterssonWeightTwoRegularizedKernel (hq c) hm' hy ⟨hε.1.le, hε.2⟩
  have hL (c : PeterssonPositiveModulus) : (c.val : ℝ) ≤ q c := by
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
    have hN' : 1 ≤ Real.sqrt (N : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN
    exact le_mul_of_one_le_right (by positivity) hN'
  have hFiber (c : PeterssonPositiveModulus) := peterssonGeneralCuspFiber_integrable_norm_le N c.val a b m (hK c)
  have hPhase : Continuous (cuspPhase (-n)) := by unfold cuspPhase; fun_prop
  have hInt (c : PeterssonPositiveModulus) : IntegrableOn (F c) D volume := by
    simpa only [IntegrableOn, F, mul_comm (cuspPhase (-n) _)] using (hFiber c).1.bdd_mul
      (c := 1) hPhase.aestronglyMeasurable (Eventually.of_forall fun x ↦ (cuspPhase_norm (-n) x).le)
  have hBnd (c : PeterssonPositiveModulus) : (∫ x in D, ‖F c x‖) ≤
      (N : ℝ) * B * (c.val : ℝ) ^ (-(1 + 2 * ε)) := by
    have hq' : 0 < q c := zero_lt_one.trans_le (hq c)
    have hc' : 0 < (c.val : ℝ) := by exact_mod_cast c.property
    have hK' : (∫ x : ℝ, ‖K c x‖) ≤ (q c) ^ (-(2 + 2 * ε)) * B := by
      unfold B
      rw [← mul_assoc, mul_comm ((q c) ^ (-(2 + 2 * ε))), ← integral_const_mul]
      exact integral_mono (hK c).norm ((integrable_peterssonLinePower (by decide : 2 ≤ 2) hy).norm.const_mul _)
        (norm_peterssonWeightTwoRegularizedKernel_le_decay (hq c) hm' hy ⟨hε.1.le, hε.2⟩)
    have hPower : (c.val : ℝ) * (q c) ^ (-(2 + 2 * ε)) ≤ (c.val : ℝ) ^ (-(1 + 2 * ε)) := by
      calc
        _ ≤ q c * (q c) ^ (-(2 + 2 * ε)) := mul_le_mul_of_nonneg_right (hL c) (by positivity)
        _ = (q c) ^ (1 : ℝ) * (q c) ^ (-(2 + 2 * ε)) := by rw [Real.rpow_one]
        _ = (q c) ^ (-(1 + 2 * ε)) := by rw [← Real.rpow_add hq']; congr 1; ring
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos hc' (hL c) (by linarith [hε.1])
    simp only [F, norm_mul, cuspPhase_norm, mul_one]
    calc
      _ ≤ (↑(N * c.val) : ℝ) * ∫ x : ℝ, ‖K c x‖ := (hFiber c).2
      _ ≤ (↑(N * c.val) : ℝ) * ((q c) ^ (-(2 + 2 * ε)) * B) := mul_le_mul_of_nonneg_left hK' (by positivity)
      _ = (N : ℝ) * B * ((c.val : ℝ) * (q c) ^ (-(2 + 2 * ε))) := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPower (by positivity)
  have hSum : Summable (fun c : PeterssonPositiveModulus ↦ ∫ x in D, ‖F c x‖) :=
    (((Real.summable_nat_rpow.mpr (show -(1 + 2 * ε) < -1 by linarith [hε.1])).comp_injective
      Subtype.val_injective).mul_left ((N : ℝ) * B)).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hBnd
  change (∫ x in D, (∑' c : PeterssonPositiveModulus, U c x) * cuspPhase (-n) x) = _
  simp_rw [← tsum_mul_right]
  rw [← integral_tsum_of_summable_integral_norm hInt hSum]
  exact tsum_congr (fun c ↦ integral_peterssonGeneralCuspFiber N c.val a b m n (hK c))

private theorem peterssonGeneralCuspMode_envelope (N : ℕ) [NeZero N] (a b m n : ℤ) (hm : 0 < m)
    {y ε : ℝ} (hy : 0 < y) (hε : ε ∈ Icc (0 : ℝ) 1) (c : PeterssonPositiveModulus) :
    ‖peterssonGeneralCuspArithmetic N c.val a b m n *
      ∫ x : ℝ, peterssonWeightTwoRegularizedKernel ε (peterssonGeneralCuspModulus N c) m y x * cuspPhase (-n) x‖ ≤
    (Real.exp (-Real.pi * y * |(n : ℝ)|) * peterssonWeightTwoContourConstant y *
      ((N : ℝ) * Real.sqrt m.natAbs)) * ((c.val.divisors.card : ℝ) / (c.val : ℝ) ^ (3 / 2 : ℝ)) := by
  let q := peterssonGeneralCuspModulus N c
  let B := Real.exp (-Real.pi * y * |(n : ℝ)|) * peterssonWeightTwoContourConstant y
  have hB : 0 ≤ B := by
    unfold B peterssonWeightTwoContourConstant
    have hM : 0 ≤ min 1 ((y / 2) ^ 2) := le_min zero_le_one (sq_nonneg _)
    have hI : 0 ≤ ∫ x : ℝ, (1 + x ^ 2)⁻¹ := integral_nonneg fun _ ↦ by positivity
    positivity
  have hc : 0 < (c.val : ℝ) := by exact_mod_cast c.property
  have hq : 1 ≤ q := peterssonGeneralCuspModulus_one_le N c
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hN' : 1 ≤ Real.sqrt (N : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN
  have hL : (c.val : ℝ) ≤ q := le_mul_of_one_le_right hc.le hN'
  have hh := norm_integral_peterssonWeightTwoRegularizedKernel_exp_le (m := (m : ℝ)) hq
    (by exact_mod_cast hm.le) hy hε (n : ℝ)
  simp_rw [norm_mul, peterssonWeightTwoCuspPhase_eq]
  have hRatio : Real.sqrt (c.val : ℝ) / ((c.val : ℝ) ^ 2) = ((c.val : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (c.val : ℝ) 2,
      ← Real.rpow_sub hc, ← Real.rpow_neg hc.le]
    norm_num
  refine (mul_le_mul (norm_peterssonGeneralCuspArithmetic_le N c.val a b hm.ne' n)
    (hh.trans (div_le_div_of_nonneg_left hB (by positivity) (pow_le_pow_left₀ hc.le hL 2)))
    (norm_nonneg _) (by positivity)).trans_eq ?_
  change (N : ℝ) * ((c.val.divisors.card : ℝ) * Real.sqrt m.natAbs * Real.sqrt (c.val : ℝ)) *
    (B / (c.val : ℝ) ^ 2) = B * ((N : ℝ) * Real.sqrt m.natAbs) * _
  rw [show (N : ℝ) * ((c.val.divisors.card : ℝ) * Real.sqrt m.natAbs * Real.sqrt (c.val : ℝ)) *
    (B / (c.val : ℝ) ^ 2) = B * ((N : ℝ) * Real.sqrt m.natAbs) *
      ((c.val.divisors.card : ℝ) * (Real.sqrt (c.val : ℝ) / ((c.val : ℝ) ^ 2))) by ring, hRatio]
  simp only [div_eq_mul_inv]

def peterssonGeneralCuspModeDivisorMajorant (c : PeterssonPositiveModulus) : ℝ :=
  (c.val.divisors.card : ℝ) / (c.val : ℝ) ^ (3 / 2 : ℝ)

private theorem summable_peterssonGeneralCuspModeDivisorMajorant : Summable peterssonGeneralCuspModeDivisorMajorant :=
  (summable_divisorCard_div_rpow (s := 3 / 2) (by norm_num)).comp_injective Subtype.val_injective

theorem norm_peterssonGeneralCuspMode_le (N : ℕ) [NeZero N] (a b : ℤ) {m : ℤ} (hm : 0 < m)
    {y ε : ℝ} (hy : 0 < y) (hε : ε ∈ Icc (0 : ℝ) 1) (n : ℤ) :
    ‖peterssonGeneralCuspMode N a b m n ε y‖ ≤
      (peterssonWeightTwoContourConstant y * ((N : ℝ) * Real.sqrt m.natAbs) *
        (∑' c, peterssonGeneralCuspModeDivisorMajorant c)) * Real.exp (-Real.pi * y * |(n : ℝ)|) := by
  let C := Real.exp (-Real.pi * y * |(n : ℝ)|) * peterssonWeightTwoContourConstant y *
    ((N : ℝ) * Real.sqrt m.natAbs)
  have hF := summable_peterssonGeneralCuspModeDivisorMajorant.mul_left C
  have hBound (c : PeterssonPositiveModulus) := peterssonGeneralCuspMode_envelope N a b m n hm hy hε c
  have hNorm := hF.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hBound
  exact (norm_tsum_le_tsum_norm hNorm).trans ((hNorm.tsum_le_tsum hBound hF).trans_eq (by
    rw [tsum_mul_left]
    simp only [peterssonGeneralCuspModeDivisorMajorant]
    ring))

theorem tendsto_peterssonGeneralCuspMode_zero (N : ℕ) [NeZero N] (a b : ℤ) {m : ℤ} (hm : 0 < m)
    (n : ℤ) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun ε ↦ peterssonGeneralCuspMode N a b m n ε y) (𝓝[>] 0)
      (𝓝 (peterssonGeneralCuspMode N a b m n 0 y)) := by
  let C := Real.exp (-Real.pi * y * |(n : ℝ)|) * peterssonWeightTwoContourConstant y *
    ((N : ℝ) * Real.sqrt m.natAbs)
  unfold peterssonGeneralCuspMode
  apply tendsto_tsum_of_dominated_convergence (bound := fun c ↦ C * peterssonGeneralCuspModeDivisorMajorant c)
    (summable_peterssonGeneralCuspModeDivisorMajorant.mul_left C)
  · intro c
    simp_rw [peterssonWeightTwoCuspPhase_eq]
    have h := tendsto_integral_peterssonWeightTwoRegularizedKernel_zero (m := (m : ℝ)) (peterssonGeneralCuspModulus_one_le N c)
      (by exact_mod_cast hm.le) hy (n : ℝ)
    simpa only [peterssonWeightTwoRegularizedKernel, Real.rpow_zero, Complex.ofReal_one, one_mul,
      peterssonOrbitalIntegrand, peterssonLineKernel] using h.const_mul (peterssonGeneralCuspArithmetic N c.val a b m n)
  · have hε : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT_of_mem ⟨le_rfl, zero_lt_one⟩
    filter_upwards [hε] with ε hε'
    exact fun c ↦ peterssonGeneralCuspMode_envelope N a b m n hm hy ⟨hε'.1.le, hε'.2.le⟩ c

theorem peterssonGeneralCuspMode_zero_nonpositive (N : ℕ) [NeZero N] (a b m : ℤ)
    {n : ℤ} (hn : n ≤ 0) {y : ℝ} (hy : 0 < y) : peterssonGeneralCuspMode N a b m n 0 y = 0 := by
  unfold peterssonGeneralCuspMode
  calc
    _ = ∑' _ : PeterssonPositiveModulus, (0 : ℂ) := by
      refine tsum_congr fun c ↦ ?_
      simp_rw [peterssonWeightTwoCuspPhase_eq, peterssonWeightTwoRegularizedKernel,
        Real.rpow_zero, Complex.ofReal_one, one_mul]
      change _ * (∫ x : ℝ, peterssonOrbitalIntegrand 2 (peterssonGeneralCuspModulus N c) m n y x) = 0
      rw [integral_peterssonOrbitalIntegrand_nonpositive (j := 1) (by decide)
        (zero_lt_one.trans_le (peterssonGeneralCuspModulus_one_le N c)) (by exact_mod_cast hn) hy, mul_zero]
    _ = 0 := tsum_zero

end
end Goldbach.Dyadic2k.HighModulus.R10Petersson
end

/- Source module R11OrthoChartPeriodized

-/
section
open Complex Matrix Set MeasureTheory
open UpperHalfPlane hiding I
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm Pointwise
namespace Goldbach.Dyadic2k.HighModulus.R10Petersson
open BilateralLocal.Petersson
noncomputable section

 
 
open Filter
open scoped ENNReal Topology FourierTransform
abbrev PeterssonGeneralCuspPositiveLabel (N : ℕ) (A : SL(2, ℤ)) :=
  Σ c : PeterssonPositiveModulus, PeterssonGeneralCuspFiniteLabel N c.val (A 1 1) (A 1 0) × ℤ

private def peterssonChartRowOfLabel (N : ℕ) [NeZero N] (A : SL(2, ℤ))
    (p : PeterssonGeneralCuspPositiveLabel N A) : {row : CuspTileNormalizedRow N 1 A // 0 < row.val.1} := by
  let d := peterssonGeneralCuspRowPeriodEquiv N p.1.val (A 1 1) (A 1 0) p.2
  have hc : (0 : ℤ) < p.1.val := by exact_mod_cast p.1.property
  exact ⟨⟨((p.1.val : ℤ), d.val), Or.inl hc, (peterssonGeneralCuspRow_admissible_iff N A _ _).2 d.property⟩, hc⟩

def peterssonGeneralCuspPositiveRowEquiv (N : ℕ) [NeZero N] (A : SL(2, ℤ)) :
    PeterssonGeneralCuspPositiveLabel N A ≃ {row : CuspTileNormalizedRow N 1 A // 0 < row.val.1} := by
  refine Equiv.ofBijective (peterssonChartRowOfLabel N A) ⟨?_, ?_⟩
  · rintro ⟨c, p⟩ ⟨d, q⟩ h
    have hcd : (c.val : ℤ) = (d.val : ℤ) := congrArg (fun v : {row : CuspTileNormalizedRow N 1 A // 0 < row.val.1} ↦
      v.val.val.1) h
    obtain rfl : c = d := Subtype.ext (by exact_mod_cast hcd)
    have hd := congrArg (fun v : {row : CuspTileNormalizedRow N 1 A // 0 < row.val.1} ↦ v.val.val.2) h
    change (peterssonGeneralCuspRowPeriodEquiv N c.val (A 1 1) (A 1 0) p).val =
      (peterssonGeneralCuspRowPeriodEquiv N c.val (A 1 1) (A 1 0) q).val at hd
    exact congrArg (Sigma.mk c) ((peterssonGeneralCuspRowPeriodEquiv N c.val (A 1 1) (A 1 0)).injective (Subtype.ext hd))
  · intro p
    have hP := (peterssonGeneralCuspRow_admissible_iff N A _ _).1 p.val.property.2
    have hpNat : ((p.val.val.1.toNat : ℕ) : ℤ) = p.val.val.1 := Int.toNat_of_nonneg p.property.le
    let c : PeterssonPositiveModulus := ⟨p.val.val.1.toNat, by exact_mod_cast hpNat ▸ p.property⟩
    let : NeZero c.val := ⟨c.property.ne'⟩
    have hc : (c.val : ℤ) = p.val.val.1 := hpNat
    have hP' : IsCoprime (c.val : ℤ) p.val.val.2 ∧ (N : ℤ) ∣ A 1 1 * c.val - A 1 0 * p.val.val.2 := by
      rw [hc]; exact hP
    obtain ⟨d, hd⟩ := (peterssonGeneralCuspRowPeriodEquiv N c.val (A 1 1) (A 1 0)).surjective ⟨p.val.val.2, hP'⟩
    refine ⟨⟨c, d⟩, Subtype.ext (Subtype.ext (Prod.ext hc ?_))⟩
    exact congrArg Subtype.val hd

theorem peterssonGeneralCuspPositiveRowEquiv_bottom (N : ℕ) [NeZero N] (A : SL(2, ℤ))
    (p : PeterssonGeneralCuspPositiveLabel N A) :
    let M := peterssonGeneralCuspRowMatrix (peterssonGeneralCuspPositiveRowEquiv N A p).val
    M 1 0 = (p.1.val : ℤ) ∧ M 1 1 =
      peterssonGeneralCuspBaseBottom p.1.val p.2.1.val.1 p.2.1.val.2 + (p.1.val : ℤ) * N * p.2.2 := by
  dsimp only
  have h := peterssonGeneralCuspRowMatrix_bottom (peterssonGeneralCuspPositiveRowEquiv N A p).val
  refine ⟨h.1, h.2.trans ?_⟩
  exact peterssonGeneralCuspRowPeriodEquiv_apply N p.1.val (A 1 1) (A 1 0) p.2.1 p.2.2

private theorem peterssonGeneralCusp_top_phase {N : ℕ} [NeZero N] (A : SL(2, ℤ))
    (p : PeterssonGeneralCuspPositiveLabel N A) (m : ℤ) :
    let M := peterssonGeneralCuspRowMatrix (peterssonGeneralCuspPositiveRowEquiv N A p).val
    cuspPhase m ((M 0 0 : ℝ) / p.1.val) = cuspPhase m
      (((↑p.2.1.val.1⁻¹ : ZMod p.1.val).val : ℝ) / p.1.val) := by
  intro M
  let c := p.1.val
  let u := p.2.1.val.1
  have hRows := peterssonGeneralCuspPositiveRowEquiv_bottom N A p
  have hDet := (Matrix.det_fin_two M.val).symm.trans M.property
  rw [hRows.1, hRows.2] at hDet
  have hh := congrArg (fun x : ℤ ↦ (x : ZMod c)) hDet
  have hU : (M 0 0 : ZMod c) * (u : ZMod c) = 1 := by
    simpa only [peterssonGeneralCuspBaseBottom, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, ZMod.natCast_zmod_val, zero_mul, mul_zero, add_zero, sub_zero, Int.cast_one] using hh
  have hTop : (M 0 0 : ZMod c) = (↑u⁻¹ : ZMod c) := by
    calc
      _ = ((M 0 0 : ZMod c) * (u : ZMod c)) * (↑u⁻¹ : ZMod c) := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = _ := by rw [hU, one_mul]
  rw [cuspPhase_int_div_eq_stdAddChar, cuspPhase_rep_eq_stdAddChar, hTop]

theorem peterssonWeightTwoRegularizedChart_positiveRow (N : ℕ) [NeZero N] (A : SL(2, ℤ))
    (p : PeterssonGeneralCuspPositiveLabel N A) (ε : ℝ) (m : ℤ) {x y : ℝ} (hy : 0 < y) :
    let z := horocyclePoint ((N : ℝ) * x) ((N : ℝ) * y) (mul_pos (by exact_mod_cast NeZero.pos N) hy)
    (N : ℂ) * peterssonPositiveSlash 2 (peterssonSL (peterssonGeneralCuspRowMatrix
      (peterssonGeneralCuspPositiveRowEquiv N A p).val)) (peterssonWeightTwoRegularizedSeed ε m) z =
    cuspPhase m (((↑p.2.1.val.1⁻¹ : ZMod p.1.val).val : ℝ) / p.1.val) *
      peterssonWeightTwoRegularizedKernel ε (peterssonGeneralCuspModulus N p.1) m y
        (x + (peterssonGeneralCuspShift N p.1.val p.2.1.val.1 p.2.1.val.2.val + (p.2.2 : ℝ))) := by
  intro z
  let M := peterssonGeneralCuspRowMatrix (peterssonGeneralCuspPositiveRowEquiv N A p).val
  have hRows := peterssonGeneralCuspPositiveRowEquiv_bottom N A p
  have h := peterssonGeneralCuspSeed_eq_kernel (NeZero.pos N) p.1.property M hRows.1 ε m (x := x) hy
  dsimp only at h
  rw [peterssonGeneralCusp_top_phase A p m] at h
  change (N : ℂ) * peterssonPositiveSlash 2 (peterssonSL M) (peterssonWeightTwoRegularizedSeed ε m) z = _
  rw [h]
  congr 2
  rw [hRows.2]
  unfold peterssonGeneralCuspShift peterssonGeneralCuspBaseBottom
  push_cast
  have hc : (p.1.val : ℝ) ≠ 0 := by exact_mod_cast p.1.property.ne'
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp [hc, hN]

private theorem peterssonGeneralCuspFiber_eq_labels (N c : ℕ) [NeZero c] (a b m : ℤ)
    (K : ℝ → ℂ) (x : ℝ) :
    (∑ p : PeterssonGeneralCuspFiniteLabel N c a b,
      cuspPhase m (((↑p.val.1⁻¹ : ZMod c).val : ℝ) / c) *
        ∑' l : ℤ, K (x + (peterssonGeneralCuspShift N c p.val.1 p.val.2.val + (l : ℝ)))) =
      peterssonGeneralCuspFiber N c a b m K x := by
  classical
  let P (u : (ZMod c)ˣ) (j : ℕ) : ℂ := cuspPhase m (((↑u⁻¹ : ZMod c).val : ℝ) / c) *
    ∑' l : ℤ, K (x + (peterssonGeneralCuspShift N c u j + (l : ℝ)))
  let T (p : (ZMod c)ˣ × Fin N) : Prop := (N : ℤ) ∣ a * c - b * peterssonGeneralCuspBaseBottom c p.1 p.2
  change (∑ p : {p // T p}, P p.val.1 p.val.2.val) = _
  rw [← Finset.sum_subtype (Finset.univ.filter T) (fun p ↦ by simp) (fun p ↦ P p.1 p.2.val),
    Finset.sum_filter, Fintype.sum_prod_type]
  unfold peterssonGeneralCuspFiber
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  let L (j : ℕ) := if (N : ℤ) ∣ a * c - b * ((u : ZMod c).val + (c : ℤ) * j) then P u j else 0
  change (∑ j : Fin N, L j.val) = _
  rw [Fin.sum_univ_eq_sum_range L N]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [L, P]
  split <;> simp

set_option maxHeartbeats 1800000 in
 

 
theorem peterssonWeightTwoRegularizedChart_eq_fibers (N : ℕ) [NeZero N] (A : SL(2, ℤ))
    {m : ℤ} (hm : 0 < m) {ε x y : ℝ} (hε : 0 < ε) (hy : 0 < y) :
    let z := horocyclePoint ((N : ℝ) * x) ((N : ℝ) * y) (mul_pos (by exact_mod_cast NeZero.pos N) hy)
    (N : ℂ) * peterssonPositiveSlash 2 (peterssonSL A) (peterssonWeightTwoRegularizedSeries N m ε) z =
      (if (N : ℤ) ∣ A 1 0 then (N : ℂ) * peterssonWeightTwoRegularizedSeed ε m z else 0) +
        peterssonGeneralCuspFibers N (A 1 1) (A 1 0) m ε y x := by
  classical
  intro z
  let P := CuspTileNormalizedRow N 1 A
  let Q := {p : P | 0 < p.val.1}
  let R (p : P) := (N : ℂ) * peterssonPositiveSlash 2 (peterssonSL (peterssonGeneralCuspRowMatrix p))
    (peterssonWeightTwoRegularizedSeed ε m) z
  have hR : Summable (fun p ↦ ‖R p‖) := by
    simp only [R, norm_mul]
    exact (summable_norm_peterssonWeightTwoRegularizedChartRows A hm hε z).mul_left _
  have hSplit : (∑' p, R p) = (∑' p : ↑(Qᶜ), R p.val) + (∑' p : Q, R p.val) := by
    rw [tsum_subtype Qᶜ R, tsum_subtype Q R, ← (hR.of_norm.indicator Qᶜ).tsum_add (hR.of_norm.indicator Q)]
    refine tsum_congr fun p ↦ ?_
    by_cases hp : p ∈ Q <;> simp [hp]
  have hZero (p : P) (hp : p ∉ Q) : p.val = (0, 1) := p.property.1.resolve_left hp
  have hGamma (p : P) (hp : p ∉ Q) : (N : ℤ) ∣ A 1 0 := by
    have h := (peterssonGeneralCuspRow_admissible_iff N A _ _).1 p.property.2
    have h₀ := hZero p hp
    rw [h₀] at h
    exact dvd_neg.mp (by simpa using h.2)
  have hZ : (∑' p : ↑(Qᶜ), R p.val) =
      if (N : ℤ) ∣ A 1 0 then (N : ℂ) * peterssonWeightTwoRegularizedSeed ε m z else 0 := by
    rw [tsum_subtype Qᶜ R]
    by_cases hDiv : (N : ℤ) ∣ A 1 0
    · let p₀ : P := ⟨(0, 1), Or.inr rfl, (peterssonGeneralCuspRow_admissible_iff N A _ _).2
        ⟨⟨0, 1, by norm_num⟩, by simpa using dvd_neg.mpr hDiv⟩⟩
      have hp₀ : p₀ ∈ Qᶜ := by change ¬ (0 : ℤ) < 0; exact lt_irrefl _
      rw [tsum_eq_single p₀, indicator_of_mem hp₀, ite_eq_left hDiv]
      · have hRow := peterssonGeneralCuspRowMatrix_bottom p₀
        have hSeed := peterssonWeightTwoRegularizedSeed_same_bottom ε m (peterssonGeneralCuspRowMatrix p₀)
          (1 : SL(2, ℤ)) (by simpa [p₀] using hRow.1) (by simpa [p₀] using hRow.2) z
        unfold R
        rw [hSeed, peterssonPositiveSlash_SL]
        simp
      · intro p hne
        by_cases hqp : p ∈ Q
        · exact indicator_of_notMem (show p ∉ Qᶜ by simpa using hqp) _
        · exact False.elim (hne (Subtype.ext (hZero p hqp)))
    · rw [ite_eq_right hDiv]
      calc
        _ = ∑' _ : P, (0 : ℂ) := tsum_congr (fun p ↦ indicator_of_notMem (fun hp ↦ hDiv (hGamma p hp)) _)
        _ = 0 := tsum_zero
  let E := peterssonGeneralCuspPositiveRowEquiv N A
  let F (p : PeterssonGeneralCuspPositiveLabel N A) := R (E p).val
  have hF : Summable (fun p ↦ ‖F p‖) := hR.comp_injective (Subtype.val_injective.comp E.injective)
  have hFib (c : PeterssonPositiveModulus) : Summable (fun p ↦ ‖F ⟨c, p⟩‖) :=
    hF.comp_injective (fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  have hP : (∑' p : Q, R p.val) = peterssonGeneralCuspFibers N (A 1 1) (A 1 0) m ε y x := by
    change (∑' p : {row : CuspTileNormalizedRow N 1 A // 0 < row.val.1}, R p.val) = _
    rw [← E.tsum_eq (fun p ↦ R p.val)]
    change (∑' p, F p) = _
    rw [hF.of_norm.tsum_sigma' (fun c ↦ (hFib c).of_norm)]
    unfold peterssonGeneralCuspFibers
    apply tsum_congr
    intro c
    rw [(hFib c).of_norm.tsum_prod' (fun p ↦ ((hFib c).comp_injective (Prod.mk_right_injective p)).of_norm), tsum_fintype]
    rw [← peterssonGeneralCuspFiber_eq_labels]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← tsum_mul_left]
    exact tsum_congr (fun l ↦ peterssonWeightTwoRegularizedChart_positiveRow N A ⟨c, (p, l)⟩ ε m hy)
  rw [peterssonWeightTwoRegularizedSeries_chart_rows, ← tsum_mul_left]
  change (∑' p, R p) = _
  rw [hSplit, hZ, hP]

end
end Goldbach.Dyadic2k.HighModulus.R10Petersson
end

/- Source module R11OrthoTwoEndpoint

-/
section
open Complex Matrix Set MeasureTheory
open UpperHalfPlane hiding I
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm Pointwise
namespace Goldbach.Dyadic2k.HighModulus.R10Petersson
open BilateralLocal.Petersson
noncomputable section

 
 
open Filter
open scoped ENNReal Topology FourierTransform

theorem peterssonWidthOneFourier_eq {f : ℝ → ℂ} (hfc : Continuous f) (hfper : Function.Periodic f 1)
    (A : ℤ → ℂ) (hS : Summable A)
    (hA : ∀ n, (∫ t in Ico (0 : ℝ) 1, f t * cuspPhase (-n) t) = A n) (x : ℝ) :
    f x = ∑' n : ℤ, A n * cuspPhase n x := by
  let F : C(UnitAddCircle, ℂ) :=
    ⟨AddCircle.liftIco (1 : ℝ) 0 f,
      AddCircle.liftIco_zero_continuous (by simpa using (hfper 0).symm) hfc.continuousOn⟩
  have hFAt (t : ℝ) : F (t : UnitAddCircle) = f t := by
    have hFEq : (F : UnitAddCircle → ℂ) = hfper.lift := by
      funext p
      obtain ⟨u, hu, rfl⟩ := AddCircle.eq_coe_Ico p
      rw [Function.Periodic.lift_coe]
      change AddCircle.liftIco (1 : ℝ) 0 f (u : UnitAddCircle) = f u
      exact AddCircle.liftIco_zero_coe_apply hu
    rw [hFEq, Function.Periodic.lift_coe]
  have hFcoeff (m : ℤ) : fourierCoeff F m = A m := by
    rw [← hA m, fourierCoeff_eq_intervalIntegral (F : UnitAddCircle → ℂ) m 0]
    simp only [zero_add, div_one, one_smul]
    rw [intervalIntegral.integral_of_le zero_le_one,
      Measure.restrict_congr_set (Ico_ae_eq_Ioc (μ := (volume : Measure ℝ))).symm]
    refine setIntegral_congr_fun measurableSet_Ico fun t _ => ?_
    rw [hFAt, fourier_eq_cuspPhase, smul_eq_mul, mul_comm]
  have h := has_pointwise_sum_fourier_series_of_summable (hS.congr fun n => (hFcoeff n).symm) (x : UnitAddCircle)
  have h' : HasSum (fun n : ℤ => A n * cuspPhase n x) (f x) := by
    simpa only [hFAt, hFcoeff, smul_eq_mul, fourier_eq_cuspPhase] using h
  exact h'.tsum_eq.symm

theorem peterssonPeriodizedOne (f : ℝ → ℂ) (t x : ℝ) :
    (∑' j : ℤ, f ((x + 1) + (t + (j : ℝ)))) = ∑' j : ℤ, f (x + (t + (j : ℝ))) := by
  let e := Equiv.addRight (1 : ℤ)
  let F (j : ℤ) := f (x + (t + (j : ℝ)))
  calc
    _ = ∑' j : ℤ, F (e j) := by
      apply tsum_congr
      intro j
      change f _ = f (x + (t + ((j + 1 : ℤ) : ℝ)))
      congr 1
      push_cast
      ring
    _ = _ := e.tsum_eq F

set_option maxHeartbeats 900000 in
private theorem peterssonWeightTwoRegularizedFibers_periodic {r s : ℕ} (hs : 0 < s) (hrs : r.Coprime s)
    {b d : ℤ} (hBez : (r : ℤ) * d - (s : ℤ) * b = 1) (m : ℤ) (ε y : ℝ) :
    Function.Periodic (peterssonWeightTwoRegularizedFibers hs hrs hBez m ε y) 1 := by
  intro x
  unfold peterssonWeightTwoRegularizedFibers
  apply tsum_congr
  intro c
  let : NeZero (s * c.val) := ⟨(Nat.mul_pos hs c.property.1).ne'⟩
  rw [peterssonWeightTwoRegularizedFiber, peterssonWeightTwoRegularizedFiber]
  apply Finset.sum_congr rfl
  intro u _
  let shift := ((b : ℝ) + ((crossCuspCanonicalCell hs hrs hBez c u).bottom : ℝ) / (s * c.val : ℕ)) / r
  let F := peterssonWeightTwoRegularizedKernel ε (Real.sqrt r * (s * c.val : ℕ)) m y
  exact congrArg (cuspPhase m (((crossCuspCanonicalCell hs hrs hBez c u).top : ℝ) / (s * c.val : ℕ)) * ·)
    (peterssonPeriodizedOne F shift x)

private theorem continuous_peterssonWeightTwoHorocycle {y : ℝ} (hy : 0 < y) :
    Continuous (fun x : ℝ => horocyclePoint x y hy) := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  change Continuous (fun x : ℝ => (⟨x, y⟩ : ℂ))
  exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)

set_option maxHeartbeats 1300000 in
theorem peterssonWeightTwoRegularizedSeries_atkinLehner_eq_fourier {r s : ℕ}
    (hr : 1 < r) (hs : 0 < s) (hrs : r.Coprime s) {b d : ℤ}
    (hBez : (r : ℤ) * d - (s : ℤ) * b = 1) {m : ℤ} (hm : 0 < m) {ε x y : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) (hy : 0 < y) :
    let W := dyadicAtkinLehnerGL (r := (r : ℤ)) (s := (s : ℤ)) (a := 1) (b := b) (c := 1) (d := d)
      (by exact_mod_cast (Nat.zero_lt_of_lt hr).ne') (by simpa using hBez)
    peterssonPositiveSlash 2 W (peterssonWeightTwoRegularizedSeries (r * s) m ε) (horocyclePoint x y hy) =
      ∑' n : ℤ, peterssonWeightTwoCrossCuspMode hs hrs m n ε y * cuspPhase n x := by
  let W := dyadicAtkinLehnerGL (r := (r : ℤ)) (s := (s : ℤ)) (a := 1) (b := b) (c := 1) (d := d)
    (by exact_mod_cast (Nat.zero_lt_of_lt hr).ne') (by simpa using hBez)
  let P := peterssonWeightTwoRegularizedSeries (r * s) m ε
  let G := peterssonPositiveSlash 2 W P
  have hG : Continuous G := by
    have hDen : Continuous (fun z : ℍ => UpperHalfPlane.denom W z) :=
      (continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const
    have hP : Continuous P := continuous_peterssonWeightTwoRegularizedSeries _ hm hε.1
    unfold G peterssonPositiveSlash
    exact ((continuous_const.div hDen (UpperHalfPlane.denom_ne_zero _)).pow 2).mul
      (hP.comp (continuous_const_smul _))
  have hEq (t : ℝ) : G (horocyclePoint t y hy) = peterssonWeightTwoRegularizedFibers hs hrs hBez m ε y t :=
    peterssonWeightTwoRegularizedSeries_atkinLehner_eq_fibers hr hs hrs hBez hm hε.1 hy
  have hFc : Continuous (peterssonWeightTwoRegularizedFibers hs hrs hBez m ε y) := by
    simpa only [Function.comp_def, hEq] using hG.comp (continuous_peterssonWeightTwoHorocycle hy)
  change G (horocyclePoint x y hy) = _
  rw [hEq]
  apply peterssonWidthOneFourier_eq hFc (peterssonWeightTwoRegularizedFibers_periodic hs hrs hBez m ε y)
  · exact summable_peterssonWeightTwoCrossCuspMode (Nat.zero_lt_of_lt hr) hs hrs hm hy ⟨hε.1.le, hε.2⟩
  · exact fun n => integral_peterssonWeightTwoRegularizedFibers (Nat.zero_lt_of_lt hr) hs hrs hBez hm n hy hε

set_option maxHeartbeats 900000 in
 
 
theorem tendsto_peterssonWeightTwoRegularizedSeries_atkinLehner_zero {r s : ℕ}
    (hr : 1 < r) (hs : 0 < s) (hrs : r.Coprime s) {b d : ℤ}
    (hBez : (r : ℤ) * d - (s : ℤ) * b = 1) {m : ℤ} (hm : 0 < m) (z : ℍ) :
    let W := dyadicAtkinLehnerGL (r := (r : ℤ)) (s := (s : ℤ)) (a := 1) (b := b) (c := 1) (d := d)
      (by exact_mod_cast (Nat.zero_lt_of_lt hr).ne') (by simpa using hBez)
    Tendsto (fun ε => peterssonPositiveSlash 2 W (peterssonWeightTwoRegularizedSeries (r * s) m ε) z)
      (𝓝[>] (0 : ℝ)) (𝓝 (peterssonWeightTwoCrossCuspEndpoint hs hrs m z)) := by
  let W := dyadicAtkinLehnerGL (r := (r : ℤ)) (s := (s : ℤ)) (a := 1) (b := b) (c := 1) (d := d)
    (by exact_mod_cast (Nat.zero_lt_of_lt hr).ne') (by simpa using hBez)
  have h := tendsto_peterssonWeightTwoCrossCuspFourier_zero (Nat.zero_lt_of_lt hr) hs hrs hm z.im_pos z.re
  have hI : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT_of_mem ⟨le_rfl, zero_lt_one⟩
  refine h.congr' ?_
  filter_upwards [hI] with ε hε
  have ht := peterssonWeightTwoRegularizedSeries_atkinLehner_eq_fourier (x := z.re) hr hs hrs hBez hm
    ⟨hε.1, hε.2.le⟩ z.im_pos
  have hZ : horocyclePoint z.re z.im z.im_pos = z := UpperHalfPlane.ext_re_im rfl rfl
  rw [hZ] at ht
  exact ht.symm

 
 
def peterssonWeightTwoEndpoint {N : ℕ} (hN : 0 < N) (m : ℤ) (z : ℍ) : ℂ :=
  peterssonHolomorphicSeed m z + peterssonWeightTwoCrossCuspEndpoint hN (Nat.coprime_one_left N) m (z : ℂ)

set_option maxHeartbeats 1250000 in
theorem peterssonWeightTwoRegularizedSeries_infinity_eq_fourier {N : ℕ} (hN : 0 < N)
    {m : ℤ} (hm : 0 < m) {ε x y : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (hy : 0 < y) :
    peterssonWeightTwoRegularizedSeries N m ε (horocyclePoint x y hy) =
      peterssonWeightTwoRegularizedSeed ε m (horocyclePoint x y hy) +
      ∑' n : ℤ, peterssonWeightTwoCrossCuspMode hN (Nat.coprime_one_left N) m n ε y * cuspPhase n x := by
  let f (t : ℝ) := peterssonWeightTwoRegularizedFibers hN (Nat.coprime_one_left N) (b := 0) (d := 1)
    (by norm_num) m ε y t
  have hP : Continuous (peterssonWeightTwoRegularizedSeries N m ε) :=
    continuous_peterssonWeightTwoRegularizedSeries _ hm hε.1
  have hS : Continuous (peterssonWeightTwoRegularizedSeed ε m) := by
    unfold peterssonWeightTwoRegularizedSeed
    have hC : Continuous (fun z : ℍ => z.im ^ ε) := continuous_im.rpow_const fun z => Or.inl z.im_pos.ne'
    apply (Complex.continuous_ofReal.comp hC).mul
    show Continuous (fun z : ℍ => peterssonHolomorphicSeed m z)
    simp_rw [peterssonHolomorphicSeed_eq_exp]
    fun_prop
  have hF (t : ℝ) : f t = peterssonWeightTwoRegularizedSeries N m ε (horocyclePoint t y hy) -
      peterssonWeightTwoRegularizedSeed ε m (horocyclePoint t y hy) := by
    rw [peterssonWeightTwoRegularizedSeries_infinity_eq_fibers hN hm hε.1 hy]
    change _ = _ + f t - _
    ring
  have hf : Continuous f := by
    simpa only [Function.comp_def, Pi.sub_apply, ← hF] using (hP.sub hS).comp (continuous_peterssonWeightTwoHorocycle hy)
  rw [peterssonWeightTwoRegularizedSeries_infinity_eq_fibers hN hm hε.1 hy]
  congr 1
  apply peterssonWidthOneFourier_eq hf (peterssonWeightTwoRegularizedFibers_periodic hN (Nat.coprime_one_left N)
    (by norm_num) m ε y)
  · exact summable_peterssonWeightTwoCrossCuspMode zero_lt_one hN (Nat.coprime_one_left N) hm hy ⟨hε.1.le, hε.2⟩
  · intro n
    exact integral_peterssonWeightTwoRegularizedFibers zero_lt_one hN (Nat.coprime_one_left N)
      (b := 0) (d := 1) (by norm_num) hm n hy hε

set_option maxHeartbeats 1100000 in
theorem tendsto_peterssonWeightTwoRegularizedSeries_zero {N : ℕ} (hN : 0 < N) {m : ℤ} (hm : 0 < m) (z : ℍ) :
    Tendsto (fun ε => peterssonWeightTwoRegularizedSeries N m ε z) (𝓝[>] (0 : ℝ))
      (𝓝 (peterssonWeightTwoEndpoint hN m z)) := by
  have hC := ((Real.continuous_const_rpow z.im_pos.ne').tendsto (0 : ℝ)).mono_left
    (nhdsWithin_le_nhds : (𝓝[>] (0 : ℝ)) ≤ 𝓝 0)
  simp only [Real.rpow_zero] at hC
  have hSeed : Tendsto (fun ε => peterssonWeightTwoRegularizedSeed ε m z) (𝓝[>] (0 : ℝ))
      (𝓝 (peterssonHolomorphicSeed m z)) := by
    have h := ((Complex.continuous_ofReal.tendsto 1).comp hC).mul_const (peterssonHolomorphicSeed m z)
    simpa only [peterssonWeightTwoRegularizedSeed, Function.comp_def, Complex.ofReal_one, one_mul] using h
  have hFourier := tendsto_peterssonWeightTwoCrossCuspFourier_zero zero_lt_one hN (Nat.coprime_one_left N)
    hm z.im_pos z.re
  have hI : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT_of_mem ⟨le_rfl, zero_lt_one⟩
  have h := hSeed.add hFourier
  change Tendsto (fun ε => peterssonWeightTwoRegularizedSeries N m ε z) _
    (𝓝 (peterssonHolomorphicSeed m z + ∑' n : ℤ,
      peterssonWeightTwoCrossCuspMode hN (Nat.coprime_one_left N) m n 0 z.im * cuspPhase n z.re))
  refine h.congr' ?_
  filter_upwards [hI] with ε hε
  have ht := peterssonWeightTwoRegularizedSeries_infinity_eq_fourier (x := z.re) hN hm ⟨hε.1, hε.2.le⟩ z.im_pos
  have hZ : horocyclePoint z.re z.im z.im_pos = z := UpperHalfPlane.ext_re_im rfl rfl
  rw [hZ] at ht
  exact ht.symm

open scoped Manifold
set_option maxHeartbeats 1000000 in
theorem peterssonPositiveSlash_two_eq_classical (A : GL (Fin 2) ℝ) (hA : 0 < A.val.det)
    (f : ℍ → ℂ) : peterssonPositiveSlash 2 A f = f ∣[(2 : ℤ)] A := by
  funext z
  have hA' : 0 < (A.det : ℝ) := hA
  rw [peterssonPositiveSlash, ModularForm.slash_apply, UpperHalfPlane.σ, ite_eq_left hA',
    ContinuousAlgEquiv.refl_apply, abs_of_pos hA', show (2 : ℤ) - 1 = 1 by decide, zpow_one,
    div_pow, ← Complex.ofReal_pow, Real.sq_sqrt hA.le]
  rw [show (-(2 : ℤ)) = -((2 : ℕ) : ℤ) by decide, dyadicClosureGlobalZpowNeg, zpow_natCast, div_eq_mul_inv]
  change _ = f (A • z) * ((A.val.det : ℝ) : ℂ) * _
  ring

private theorem tendsto_peterssonPositiveSlash_two {N : ℕ} (hN : 0 < N) {m : ℤ} (hm : 0 < m)
    (A : GL (Fin 2) ℝ) (z : ℍ) :
    Tendsto (fun ε => peterssonPositiveSlash 2 A (peterssonWeightTwoRegularizedSeries N m ε) z)
      (𝓝[>] (0 : ℝ)) (𝓝 (peterssonPositiveSlash 2 A (peterssonWeightTwoEndpoint hN m) z)) := by
  unfold peterssonPositiveSlash
  exact (tendsto_peterssonWeightTwoRegularizedSeries_zero hN hm (A • z)).const_mul _

theorem peterssonWeightTwoEndpoint_slash {N : ℕ} (hN : 0 < N) {m : ℤ} (hm : 0 < m)
    (g : CongruenceSubgroup.Gamma0 N) :
    peterssonPositiveSlash 2 (peterssonSL g.val) (peterssonWeightTwoEndpoint hN m) =
      peterssonWeightTwoEndpoint hN m := by
  funext z
  have h₁ := tendsto_peterssonPositiveSlash_two hN hm (peterssonSL g.val) z
  have h₂ := tendsto_peterssonWeightTwoRegularizedSeries_zero hN hm z
  simp_rw [peterssonWeightTwoRegularizedSeries_slash N m _ g z] at h₁
  exact tendsto_nhds_unique h₁ h₂

theorem peterssonWeightTwoEndpoint_atkinLehner {r s : ℕ} (hr : 1 < r) (hs : 0 < s) (hrs : r.Coprime s)
    {b d : ℤ} (hBez : (r : ℤ) * d - (s : ℤ) * b = 1) {m : ℤ} (hm : 0 < m) :
    let W := dyadicAtkinLehnerGL (r := (r : ℤ)) (s := (s : ℤ)) (a := 1) (b := b) (c := 1) (d := d)
      (by exact_mod_cast (Nat.zero_lt_of_lt hr).ne') (by simpa using hBez)
    peterssonPositiveSlash 2 W (peterssonWeightTwoEndpoint (Nat.mul_pos (Nat.zero_lt_of_lt hr) hs) m) =
      fun z : ℍ => peterssonWeightTwoCrossCuspEndpoint hs hrs m (z : ℂ) := by
  intro W
  funext z
  exact tendsto_nhds_unique
    (tendsto_peterssonPositiveSlash_two (Nat.mul_pos (Nat.zero_lt_of_lt hr) hs) hm W z)
    (tendsto_peterssonWeightTwoRegularizedSeries_atkinLehner_zero hr hs hrs hBez hm z)

set_option maxHeartbeats 950000 in
theorem peterssonWeightTwoEndpoint_mdifferentiable {N : ℕ} (hN : 0 < N) {m : ℤ} (hm : 0 < m) :
    MDiff (peterssonWeightTwoEndpoint hN m) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  let F (z : ℂ) := Complex.exp (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I * z) +
    peterssonWeightTwoCrossCuspEndpoint hN (Nat.coprime_one_left N) m z
  have hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im} := by
    apply DifferentiableOn.add
    · exact (show Differentiable ℂ (fun z : ℂ => Complex.exp (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I * z)) by
        fun_prop).differentiableOn
    · exact differentiableOn_peterssonWeightTwoCrossCuspEndpoint zero_lt_one hN (Nat.coprime_one_left N) hm
  refine hF.congr fun z hz => ?_
  have hz' : 0 < z.im := hz
  rw [Function.comp_apply, peterssonWeightTwoEndpoint, peterssonHolomorphicSeed_eq_exp,
    UpperHalfPlane.ofComplex_apply_of_im_pos hz']
  dsimp only [F]
  push_cast
  rfl

theorem peterssonWeightTwoEndpoint_zero_atImInfty {N : ℕ} (hN : 0 < N) {m : ℤ} (hm : 0 < m) :
    IsZeroAtImInfty (peterssonWeightTwoEndpoint hN m) := by
  have hIm : Tendsto UpperHalfPlane.im atImInfty atTop := tendsto_comap
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hExp := Real.tendsto_exp_atBot.comp
    (hIm.const_mul_atTop_of_neg (neg_lt_zero.mpr (show 0 < 2 * Real.pi * (m : ℝ) by positivity)))
  have hSeed : IsZeroAtImInfty (peterssonHolomorphicSeed m) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply hExp.congr
    intro z
    rw [peterssonHolomorphicSeed_eq_exp, Complex.norm_exp]
    change Real.exp (-(2 * Real.pi * (m : ℝ)) * z.im) = _
    simp [Complex.mul_re, Complex.mul_im]
  exact hSeed.add (peterssonWeightTwoCrossCuspEndpoint_zero_atImInfty zero_lt_one hN (Nat.coprime_one_left N) hm)

end
end Goldbach.Dyadic2k.HighModulus.R10Petersson
end

