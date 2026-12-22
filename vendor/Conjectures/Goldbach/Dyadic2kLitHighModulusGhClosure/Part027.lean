import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part026


/- Source module R11OrthoGeometry

-/
section
open Complex Matrix Set MeasureTheory UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm Pointwise
namespace Goldbach.Dyadic2k.HighModulus
open R10Petersson
open BilateralLocal.Petersson hiding oldformAffine oldformAffine_im oldform_realGL_upperTriangular
noncomputable section

 
 
theorem R10Petersson.modular_denominator (g : SL(2, ℤ)) (z : ℍ) :
    UpperHalfPlane.denom (g : GL (Fin 2) ℝ) z = (g 1 0 : ℂ) * z + (g 1 1 : ℂ) := by
  simp [UpperHalfPlane.denom, SpecialLinearGroup.toGL]

private theorem R10Petersson.modular_numerator (g : SL(2, ℤ)) (z : ℍ) :
    UpperHalfPlane.num (g : GL (Fin 2) ℝ) z = (g 0 0 : ℂ) * z + (g 0 1 : ℂ) := by
  simp [UpperHalfPlane.num, SpecialLinearGroup.toGL]

theorem R10Petersson.coe_sl_smul_eq_shifted_inverse (g : SL(2, ℤ)) (z : ℍ) (hc : g 1 0 ≠ 0) :
    ((g • z : ℍ) : ℂ) = (g 0 0 : ℂ) / (g 1 0 : ℂ) -
      ((g 1 0 : ℂ) ^ 2 * ((z : ℂ) + (g 1 1 : ℂ) / (g 1 0 : ℂ)))⁻¹ := by
  have hc' : (g 1 0 : ℂ) ≠ 0 := by exact_mod_cast hc
  have hdet : (g 0 0 : ℂ) * (g 1 1 : ℂ) - (g 0 1 : ℂ) * (g 1 0 : ℂ) = 1 := by
    exact_mod_cast (show g 0 0 * g 1 1 - g 0 1 * g 1 0 = (1 : ℤ) from
      (Matrix.det_fin_two g.val).symm.trans g.property)
  have hD : (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
    rw [← modular_denominator g z]
    exact UpperHalfPlane.denom_ne_zero _ _
  rw [ModularGroup.sl_moeb, UpperHalfPlane.coe_smul_of_det_pos (by simp), modular_numerator, modular_denominator]
  have hshift : (g 1 0 : ℂ) ^ 2 * ((z : ℂ) + (g 1 1 : ℂ) / (g 1 0 : ℂ)) =
      (g 1 0 : ℂ) * ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) := by field_simp
  rw [hshift]
  let D : ℂ := (g 1 0 : ℂ) * z + (g 1 1 : ℂ)
  apply (div_eq_iff hD).mpr
  calc
    _ = ((g 0 0 : ℂ) * D - 1) / (g 1 0 : ℂ) := by
      apply (eq_div_iff hc').mpr
      dsimp only [D]
      linear_combination -hdet
    _ = _ := by
      have hDD : D ≠ 0 := hD
      have hi : ((g 1 0 : ℂ) * D)⁻¹ * D = 1 / (g 1 0 : ℂ) := by field_simp [hc', hDD]
      rw [sub_mul, hi, div_mul_eq_mul_div, ← sub_div]

 
 
theorem R10Petersson.sl_smul_cusp_coordinates (g : SL(2, ℤ)) (z : ℍ) (hc : g 1 0 ≠ 0) :
    let u : ℝ := z.re + (g 1 1 : ℝ) / (g 1 0 : ℝ)
    let D := (g 1 0 : ℝ) ^ 2 * (u ^ 2 + z.im ^ 2)
    (g • z).re = (g 0 0 : ℝ) / (g 1 0 : ℝ) - u / D ∧ (g • z).im = z.im / D := by
  let A : ℂ := (g 0 0 : ℂ) / (g 1 0 : ℂ)
  let u : ℝ := z.re + (g 1 1 : ℝ) / (g 1 0 : ℝ)
  have hU : (z : ℂ) + (g 1 1 : ℂ) / (g 1 0 : ℂ) = (⟨u, z.im⟩ : ℂ) := by
    have h := (Complex.ofReal_div (g 1 1 : ℝ) (g 1 0 : ℝ))
    simp only [Complex.ofReal_intCast] at h
    rw [← h]
    apply Complex.ext <;> simp [u]
  have hA : A = ((g 0 0 : ℝ) / (g 1 0 : ℝ) : ℝ) := by simp [A, Complex.ofReal_div]
  have hInv : ((((g 1 0 : ℂ) ^ 2 * (⟨u, z.im⟩ : ℂ)))⁻¹) =
      (⟨u / ((g 1 0 : ℝ) ^ 2 * (u ^ 2 + z.im ^ 2)),
        -z.im / ((g 1 0 : ℝ) ^ 2 * (u ^ 2 + z.im ^ 2))⟩ : ℂ) := by
    rw [dyadicClosureGlobalMulInvRev]
    have hcast : (g 1 0 : ℂ) ^ 2 = ((g 1 0 : ℝ) ^ 2 : ℝ) := by simp
    rw [hcast, ← Complex.ofReal_inv]
    apply Complex.ext <;>
      simp only [Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add,
        div_eq_mul_inv, dyadicClosureGlobalMulInvRev, pow_two] <;> ring
  have hMob := coe_sl_smul_eq_shifted_inverse g z hc
  change ((g • z : ℍ) : ℂ) = A - _ at hMob
  rw [hA, hU, hInv] at hMob
  constructor
  · exact congrArg Complex.re hMob
  · change (↑(g • z : ℍ) : ℂ).im = z.im / ((g 1 0 : ℝ) ^ 2 * (u ^ 2 + z.im ^ 2))
    simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_div, neg_neg] using congrArg Complex.im hMob

def R10Petersson.oldformAffine (r b : ℝ) (hr : 0 < r) (z : ℍ) : ℍ :=
  ⟨(r : ℂ) * z + (b : ℂ), by
    rw [Complex.add_im, Complex.ofReal_im, add_zero, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos hr z.im_pos⟩

@[simp] theorem oldformAffine_im (r b : ℝ) (hr : 0 < r) (z : ℍ) : (oldformAffine r b hr z).im = r * z.im := by
  change ((r : ℂ) * (z : ℂ) + (b : ℂ)).im = _
  rw [Complex.add_im, Complex.ofReal_im, add_zero, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rfl

theorem R10Petersson.oldform_realGL_upperTriangular (a b d : ℤ) (ha : 0 < a) (hd : 0 < d) (z : ℍ) :
    oldform_realGL !![a, b; 0, d] (by rw [Matrix.det_fin_two]; simpa using mul_ne_zero ha.ne' hd.ne') • z =
      oldformAffine ((a : ℝ) / d) ((b : ℝ) / d) (by positivity) z := by
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; 0, d]
  have hM : 0 < M.det := by
    rw [Matrix.det_fin_two]
    simpa only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one,
      mul_zero, sub_zero] using mul_pos ha hd
  let G := oldform_realGL M hM.ne'
  have hG : 0 < G.det.val := by
    change (0 : ℝ) < ((Int.castRingHom ℝ).mapMatrix M).det
    rw [← RingHom.map_det]
    change (0 : ℝ) < (M.det : ℝ)
    exact_mod_cast hM
  change G • z = _
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul_of_det_pos hG]
  change ((a : ℂ) * (z : ℂ) + (b : ℂ)) / (0 * (z : ℂ) + (d : ℂ)) = _
  change _ = (((a : ℝ) / d : ℝ) : ℂ) * (z : ℂ) + (((b : ℝ) / d : ℝ) : ℂ)
  simp only [zero_mul, zero_add, div_eq_mul_inv]
  push_cast
  ring

def R10Petersson.realCuspPoincareKernel (q : ℝ) (m : ℤ) (V : ℝ → ℂ) (y x : ℝ) : ℂ :=
  let D := q ^ 2 * (x ^ 2 + y ^ 2)
  V (y / D) * cuspPhase m (-(x / D))
theorem R10Petersson.cuspPoincareSeed_affine_sl (g : SL(2, ℤ)) (hg : g 1 0 ≠ 0) (m : ℤ) (V : ℝ → ℂ)
    {R b x y : ℝ} (hR : 0 < R) (hy : 0 < y) :
    let q := Real.sqrt R * (g 1 0 : ℝ)
    let X := x + (b + (g 1 1 : ℝ) / (g 1 0 : ℝ)) / R
    cuspPoincareSeed m V (g • oldformAffine R b hR (horocyclePoint x y hy)) =
      cuspPhase m ((g 0 0 : ℝ) / (g 1 0 : ℝ)) * realCuspPoincareKernel q m V y X := by
  let z := oldformAffine R b hR (horocyclePoint x y hy)
  let q := Real.sqrt R * (g 1 0 : ℝ)
  let X := x + (b + (g 1 1 : ℝ) / (g 1 0 : ℝ)) / R
  have hRe : z.re + (g 1 1 : ℝ) / (g 1 0 : ℝ) = R * X := by
    change (((R : ℂ) * (horocyclePoint x y hy : ℂ)) + (b : ℂ)).re + _ = _
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change R * x + b + _ = _
    dsimp [X]
    field_simp
    ring
  have hIm : z.im = R * y := oldformAffine_im R b hR _
  have hD : ((g 1 0 : ℝ) ^ 2) * ((R * X) ^ 2 + (R * y) ^ 2) = R * (q ^ 2 * (X ^ 2 + y ^ 2)) := by
    dsimp only [q]
    simp only [mul_pow, Real.sq_sqrt hR.le]
    ring
  obtain ⟨hRe', hIm'⟩ := sl_smul_cusp_coordinates g z hg
  rw [hRe, hIm, hD, mul_div_mul_left _ _ hR.ne'] at hRe' hIm'
  change cuspPoincareSeed m V (g • z) = cuspPhase m _ * realCuspPoincareKernel q m V y X
  rw [cuspPoincareSeed, fourier_eq_cuspPhase, hIm', hRe', sub_eq_add_neg, cuspPhase_add]
  unfold realCuspPoincareKernel
  ring

theorem CrossCuspCell.toSL_mul_cuspOneOver_inv_mem {r s c : ℕ} (P : CrossCuspCell r s c) :
    P.toSL * (cuspOneOverMatrix (s : ℤ))⁻¹ ∈ CongruenceSubgroup.Gamma0 (r * s) := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp P.bottom_congr
  apply CongruenceSubgroup.Gamma0_mem.mpr
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
  refine ⟨k, ?_⟩
  change (P.toSL.val * ((cuspOneOverMatrix (s : ℤ))⁻¹ : SL(2, ℤ)).val) 1 0 = _
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply]
  simp [cuspOneOverMatrix, CrossCuspCell.toSL, Fin.sum_univ_two]
  linear_combination (s : ℤ) * hk

  
theorem CrossCuspCell.seed_normalized {r s c : ℕ} (P : CrossCuspCell r s c)
    (hsc : 0 < s * c) (hr : 0 < r) {b d : ℤ} (hBez : (r : ℤ) * d - (s : ℤ) * b = 1)
    (m : ℤ) (V : ℝ → ℂ) {x y : ℝ} (hy : 0 < y) :
    let W := dyadicAtkinLehnerGL (r := (r : ℤ)) (s := (s : ℤ)) (a := 1) (b := b) (c := 1) (d := d)
      (by exact_mod_cast hr.ne') (by simpa using hBez)
    let γ := P.toSL * (cuspOneOverMatrix (s : ℤ))⁻¹
    cuspPoincareSeed m V (γ • (W • horocyclePoint x y hy)) =
      cuspPhase m ((P.top : ℝ) / (s * c : ℕ)) *
        realCuspPoincareKernel (Real.sqrt r * (s * c : ℕ)) m V y
          (x + ((b : ℝ) + (P.bottom : ℝ) / (s * c : ℕ)) / r) := by
  let A := cuspOneOverMatrix (s : ℤ)
  have hDet : (r : ℤ) * 1 * d - (s : ℤ) * b * 1 = 1 := by simpa using hBez
  let W := dyadicAtkinLehnerGL (by exact_mod_cast hr.ne') hDet
  have hW (z : ℍ) : W • z = A • oldformAffine (r : ℝ) (b : ℝ) (by exact_mod_cast hr) z := by
    let D : Matrix (Fin 2) (Fin 2) ℤ := !![(r : ℤ), b; 0, 1]
    let M := dyadicAtkinLehnerMatrix r s 1 b 1 d
    have hD : D.det ≠ 0 := by rw [Matrix.det_fin_two]; simpa [D] using hr.ne'
    have hM : M.det ≠ 0 := by rw [show M.det = (r : ℤ) from det_dyadicAtkinLehnerMatrix hDet]; exact_mod_cast hr.ne'
    have hMat : M = A.val * D := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M, A, D, dyadicAtkinLehnerMatrix, cuspOneOverMatrix,
        Matrix.mul_apply, Fin.sum_univ_two] <;> first | omega | ring
    have hGL : W = oldform_realGL A.val (A.property.symm ▸ one_ne_zero) * oldform_realGL D hD := by
      rw [← oldform_realGL_mul]
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      exact congrArg (fun Q : Matrix (Fin 2) (Fin 2) ℤ => (Q i j : ℝ)) hMat
    rw [hGL, mul_smul, oldform_realGL_SL, oldform_realGL_upperTriangular (r : ℤ) b 1 (by exact_mod_cast hr) (by norm_num)]
    simp
  change cuspPoincareSeed m V ((P.toSL * A⁻¹) • (W • horocyclePoint x y hy)) = _
  rw [hW, ← mul_smul, inv_mul_cancel_right]
  have hBot : P.toSL 1 0 ≠ 0 := by
    change ((s * c : ℕ) : ℤ) ≠ 0
    exact_mod_cast hsc.ne'
  exact cuspPoincareSeed_affine_sl P.toSL hBot m V (by exact_mod_cast hr) hy

private theorem R10Petersson.realCuspPoincareKernel_peterssonSeed {q x y : ℝ} (hq : 0 < q) (hy : 0 < y) (m : ℤ) :
    realCuspPoincareKernel q m (peterssonSeedProfile m) y x =
      Complex.exp (-(((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) /
        ((q : ℂ) ^ 2 * ((x : ℂ) + (y : ℂ) * Complex.I))) := by
  let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  let T : ℂ := -(((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I)
  let D : ℂ := ((q ^ 2 : ℝ) : ℂ) * z
  let R := q ^ 2 * (x ^ 2 + y ^ 2)
  have hR : 0 < R := by dsimp [R]; positivity
  have hTre : T.re = 0 := by simp [T, Complex.mul_re]
  have hTim : T.im = -(2 * Real.pi * (m : ℝ)) := by simp [T, Complex.mul_im]
  have hDre : D.re = q ^ 2 * x := by
    simp only [D, z, Complex.mul_re, Complex.add_im, Complex.add_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, add_zero, zero_add, sub_zero, mul_one]
  have hDim : D.im = q ^ 2 * y := by
    simp only [D, z, Complex.mul_im, Complex.add_im, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, add_zero, zero_add, sub_zero, mul_one]
  have hNormD : Complex.normSq D = q ^ 2 * R := by
    rw [Complex.normSq_apply, hDre, hDim]
    dsimp only [R]
    ring
  have hExp : cexp (T / D) =
      Complex.exp (-(((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) /
        ((q : ℂ) ^ 2 * ((x : ℂ) + (y : ℂ) * Complex.I))) := by
    simp only [T, D, z, Complex.ofReal_pow]
  rw [← hExp, realCuspPoincareKernel, peterssonSeedProfile, cuspPhase, ← Complex.exp_add]
  congr 1
  apply Complex.ext
  · rw [Complex.div_re, hTre, hTim, hDim, hNormD]
    change _ = _
    simp only [Complex.add_re, Complex.ofReal_re, Complex.neg_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, zero_div]
    norm_num
    change -(2 * Real.pi * (m : ℝ) * (y / R)) = -(2 * Real.pi * (m : ℝ) * (q ^ 2 * y)) / (q ^ 2 * R)
    field_simp [hq.ne', hR.ne']
  · rw [Complex.div_im, hTre, hTim, hDre, hNormD]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero]
    norm_num
    change -(2 * Real.pi * (m : ℝ) * (x / R)) =
      -(2 * Real.pi * (m : ℝ) * (q ^ 2 * x)) / (q ^ 2 * R)
    field_simp [hq.ne', hR.ne']

set_option maxHeartbeats 1000000 in
 
 
theorem CrossCuspCell.peterssonPositiveSlash_normalized {r s c : ℕ} (P : CrossCuspCell r s c)
    (hsc : 0 < s * c) (hr : 0 < r) {b d : ℤ} (hBez : (r : ℤ) * d - (s : ℤ) * b = 1)
    (k : ℕ) (m : ℤ) {x y : ℝ} (hy : 0 < y) :
    let W := dyadicAtkinLehnerGL (r := (r : ℤ)) (s := (s : ℤ)) (a := 1) (b := b) (c := 1) (d := d)
      (by exact_mod_cast hr.ne') (by simpa using hBez)
    let γ := P.toSL * (cuspOneOverMatrix (s : ℤ))⁻¹
    peterssonPositiveSlash k (oldform_realGL γ.val (γ.property.symm ▸ one_ne_zero) * W)
      (peterssonHolomorphicSeed m) (horocyclePoint x y hy) =
      cuspPhase m ((P.top : ℝ) / (s * c : ℕ)) *
        peterssonLineKernel k (Real.sqrt r * (s * c : ℕ)) m y
          (x + ((b : ℝ) + (P.bottom : ℝ) / (s * c : ℕ)) / r) := by
  let A := cuspOneOverMatrix (s : ℤ)
  let γ := P.toSL * A⁻¹
  let M := dyadicAtkinLehnerMatrix r s 1 b 1 d
  let W := dyadicAtkinLehnerGL (r := (r : ℤ)) (s := (s : ℤ)) (a := 1) (b := b) (c := 1) (d := d)
    (by exact_mod_cast hr.ne') (by simpa using hBez)
  let G := oldform_realGL γ.val (γ.property.symm ▸ one_ne_zero) * W
  let T : Matrix (Fin 2) (Fin 2) ℤ := !![(r : ℤ), b; 0, 1]
  let z := horocyclePoint x y hy
  let q := Real.sqrt r * (s * c : ℕ)
  let X := x + ((b : ℝ) + (P.bottom : ℝ) / (s * c : ℕ)) / r
  have hR : 0 < (r : ℝ) := by exact_mod_cast hr
  have hQ : 0 < q := mul_pos (Real.sqrt_pos.2 hR) (by exact_mod_cast hsc)
  have hT : T.det = (r : ℤ) := by rw [Matrix.det_fin_two]; simp [T]
  have hW : M = A.val * T := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, A, T, dyadicAtkinLehnerMatrix, cuspOneOverMatrix,
      Matrix.mul_apply, Fin.sum_univ_two] <;> first | omega | ring
  have hMat : γ.val * M = P.toSL.val * T := by
    rw [hW, ← Matrix.mul_assoc]
    change ((P.toSL * A⁻¹) * A).val * T = _
    rw [inv_mul_cancel_right]
  have hT' : T.det ≠ 0 := by rw [hT]; exact_mod_cast hr.ne'
  have hM : M.det ≠ 0 := by rw [hW, Matrix.det_mul, A.property, one_mul]; exact hT'
  have hG : G = oldform_realGL (P.toSL.val * T)
      (by rw [Matrix.det_mul, P.toSL.property, one_mul]; exact hT') := by
    change oldform_realGL γ.val _ * oldform_realGL M hM = _
    rw [← oldform_realGL_mul]
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    exact congrArg (fun H : Matrix (Fin 2) (Fin 2) ℤ => (H i j : ℝ)) hMat
  have hDet : G.val.det = (r : ℝ) := by
    rw [hG]
    change ((Int.castRingHom ℝ).mapMatrix (P.toSL.val * T)).det = _
    rw [← RingHom.map_det, Matrix.det_mul, P.toSL.property, one_mul, hT]
    rfl
  have hG0 : G.val 1 0 = (r : ℝ) * (s * c : ℕ) := by
    rw [hG]
    change (((P.toSL.val * T) 1 0 : ℤ) : ℝ) = _
    norm_cast
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [CrossCuspCell.toSL, T, mul_comm]
  have hG1 : G.val 1 1 = (s * c : ℕ) * (b : ℝ) + (P.bottom : ℝ) := by
    rw [hG]
    change (((P.toSL.val * T) 1 1 : ℤ) : ℝ) = _
    norm_cast
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [CrossCuspCell.toSL, T]
  have hZ : (z : ℂ) = (x : ℂ) + (y : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [z, horocyclePoint, Complex.mul_re, Complex.mul_im]
  have hD : UpperHalfPlane.denom G z =
      (Real.sqrt r : ℂ) * ((q : ℂ) * ((X : ℂ) + (y : ℂ) * Complex.I)) := by
    unfold UpperHalfPlane.denom
    change ((G.val 1 0 : ℝ) : ℂ) * (z : ℂ) + ((G.val 1 1 : ℝ) : ℂ) = _
    rw [hG0, hG1, hZ]
    have hSq : (Real.sqrt (r : ℝ) : ℂ) ^ 2 = (r : ℂ) := by exact_mod_cast Real.sq_sqrt hR.le
    have hPref : (Real.sqrt (r : ℝ) : ℂ) * (q : ℂ) = (r : ℂ) * ((s * c : ℕ) : ℂ) := by
      dsimp only [q]
      rw [Complex.ofReal_mul, ← mul_assoc, ← sq, hSq]
      push_cast
      rfl
    rw [← mul_assoc, hPref]
    have hsc₀ : (s : ℂ) * (c : ℂ) ≠ 0 := by exact_mod_cast hsc.ne'
    have hs₀ : (s : ℂ) ≠ 0 := fun h => hsc₀ (by rw [h, zero_mul])
    have hc₀ : (c : ℂ) ≠ 0 := fun h => hsc₀ (by rw [h, mul_zero])
    have hr₀ : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    dsimp only [X]
    push_cast
    field_simp [hr₀, hs₀, hc₀]
    ring
  have hAct : G • z = γ • (W • z) := by
    change (oldform_realGL γ.val _ * W) • z = _
    rw [mul_smul, oldform_realGL_SL]
  have hS := P.seed_normalized hsc hr hBez m (peterssonSeedProfile m) hy (x := x)
  change peterssonPositiveSlash k G (peterssonHolomorphicSeed m) z = _
  unfold peterssonPositiveSlash peterssonHolomorphicSeed
  rw [hDet, hD, hAct, hS]
  change _ = cuspPhase m ((P.top : ℝ) / (s * c : ℕ)) * peterssonLineKernel k q m y X
  rw [div_mul_eq_div_div, div_self (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hR).ne'),
    one_div, inv_pow, realCuspPoincareKernel_peterssonSeed hQ hy]
  unfold peterssonLineKernel
  dsimp only
  ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11OrthoCross

-/
section
open Complex Matrix Set MeasureTheory UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm Pointwise
namespace Goldbach.Dyadic2k.HighModulus
open R10Petersson
open BilateralLocal.Petersson
noncomputable section

 
 
theorem R10Petersson.peterssonSL_mul (g h : SL(2, ℤ)) :
    peterssonSL (g * h) = peterssonSL g * peterssonSL h := by
  unfold peterssonSL
  exact oldform_realGL_mul g.val h.val (g.property.symm ▸ one_ne_zero) (h.property.symm ▸ one_ne_zero)
private def R10Petersson.optionUnitSum (A : Type*) : PUnit.{1} ⊕ A ≃ Option A where
  toFun := Sum.elim (fun _ => none) some
  invFun
    | none => Sum.inl PUnit.unit
    | some p => Sum.inr p
  left_inv x := by cases x with | inl i => cases i; rfl | inr _ => rfl
  right_inv x := by cases x <;> rfl

theorem R10Petersson.tsum_option_split {A : Type*} (f : Option A → ℂ) (hSum : Summable (fun p => f (some p))) :
    (∑' p, f p) = f none + ∑' p, f (some p) := by
  let G (_ : PUnit.{1}) := f none
  let H (p : A) := f (some p)
  have hG : Summable G := (hasSum_fintype G).summable
  calc
    _ = ∑' v : PUnit.{1} ⊕ A, f (optionUnitSum A v) := ((optionUnitSum A).tsum_eq f).symm
    _ = ∑' v : PUnit.{1} ⊕ A, Sum.elim G H v := tsum_congr fun v => by cases v <;> rfl
    _ = (∑' v, G v) + ∑' p, H p := Summable.tsum_sum hG hSum
    _ = _ := by rw [tsum_fintype (f := G)]; simp [G, H]
theorem R10Petersson.peterssonAtkinLehner_det {r s : ℕ} (hr : 0 < r) {b d : ℤ}
    (hBez : (r : ℤ) * d - (s : ℤ) * b = 1) :
    let W := dyadicAtkinLehnerGL (r := (r : ℤ)) (s := (s : ℤ)) (a := 1) (b := b) (c := 1) (d := d)
      (by exact_mod_cast hr.ne') (by simpa using hBez)
    W.val.det = (r : ℝ) := by
  have hDet : (r : ℤ) * 1 * d - (s : ℤ) * b * 1 = 1 := by simpa using hBez
  change ((Int.castRingHom ℝ).mapMatrix (dyadicAtkinLehnerMatrix r s 1 b 1 d)).det = (r : ℝ)
  rw [← RingHom.map_det, det_dyadicAtkinLehnerMatrix hDet]
  rfl

set_option maxHeartbeats 1000000 in
private theorem CrossCuspCell.petersson_eq_rowRepresentative {r s c k : ℕ} (hr : 1 < r) (hs : 0 < s)
    (hsc : 0 < s * c) (hk : Even k) (P : CrossCuspCell r s c) (m : ℤ) {W : GL (Fin 2) ℝ}
    (hW : 0 < W.val.det) (z : ℍ) :
    peterssonPositiveSlash k (peterssonSL (orientedPrimitiveRowRepresentative (r * s)
      ((crossPoincareRowEquiv hr hs).symm (P.toCrossRow hsc))).val * W)
        (peterssonHolomorphicSeed m) z =
    peterssonPositiveSlash k (peterssonSL (P.toSL * (cuspOneOverMatrix (s : ℤ))⁻¹) * W)
        (peterssonHolomorphicSeed m) z := by
  let g := P.toSL * (cuspOneOverMatrix (s : ℤ))⁻¹
  let G := (orientedPrimitiveRowRepresentative (r * s)
    ((crossPoincareRowEquiv hr hs).symm (P.toCrossRow hsc))).val
  have hSL (v : SL(2, ℤ)) : 0 < (peterssonSL v).val.det := (peterssonSL_det v).symm ▸ zero_lt_one
  change peterssonPositiveSlash k (peterssonSL G * W) (peterssonHolomorphicSeed m) z =
    peterssonPositiveSlash k (peterssonSL g * W) (peterssonHolomorphicSeed m) z
  rw [← peterssonPositiveSlash_mul k (hSL G) hW, ← peterssonPositiveSlash_mul k (hSL g) hW]
  have hItem : peterssonPositiveSlash k (peterssonSL G) (peterssonHolomorphicSeed m) (W • z) =
      peterssonPositiveSlash k (peterssonSL g) (peterssonHolomorphicSeed m) (W • z) := by
    rcases P.rowRepresentative_bottom_choices hr hs hsc with h | h
    · exact peterssonHolomorphicSeed_SL_eq_of_same_bottom_row k m G g
        (congrArg Prod.fst h) (congrArg Prod.snd h) (W • z)
    · rw [← peterssonHolomorphicSeed_SL_neg hk m g]
      exact peterssonHolomorphicSeed_SL_eq_of_same_bottom_row k m G (-g)
        (congrArg Prod.fst h) (congrArg Prod.snd h) (W • z)
  exact congrArg ((((Real.sqrt W.val.det : ℝ) : ℂ) / UpperHalfPlane.denom W z) ^ k * ·) hItem

theorem CrossCuspCell.translated_peterssonPositiveSlash {r s c : ℕ} (P : CrossCuspCell r s c)
    (hr : 0 < r) (hsc : 0 < s * c) {b d : ℤ} (hBez : (r : ℤ) * d - (s : ℤ) * b = 1)
    (k : ℕ) (m : ℤ) {x y : ℝ} (hy : 0 < y) (l : ℤ) :
    let W := dyadicAtkinLehnerGL (r := (r : ℤ)) (s := (s : ℤ)) (a := 1) (b := b) (c := 1) (d := d)
      (by exact_mod_cast hr.ne') (by simpa using hBez)
    let γ := (P.translate 0 l).toSL * (cuspOneOverMatrix (s : ℤ))⁻¹
    peterssonPositiveSlash k (peterssonSL γ * W) (peterssonHolomorphicSeed m) (horocyclePoint x y hy) =
      cuspPhase m ((P.top : ℝ) / (s * c : ℕ)) *
        peterssonLineKernel k (Real.sqrt r * (s * c : ℕ)) m y
          (x + ((((b : ℝ) + (P.bottom : ℝ) / (s * c : ℕ)) / r) + (l : ℝ))) := by
  dsimp only [peterssonSL]
  rw [(P.translate 0 l).peterssonPositiveSlash_normalized hsc hr hBez k m hy]
  simp only [CrossCuspCell.translate, zero_mul, add_zero, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  congr 2
  have hq : ((s * c : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hsc.ne'
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp
  ring

set_option maxHeartbeats 1400000 in
 
 
theorem R10Petersson.peterssonPoincareSeries_atkinLehner_eq_fibers {r s : ℕ} (hr : 1 < r) (hs : 0 < s) (hrs : r.Coprime s)
    {b d : ℤ} (hBez : (r : ℤ) * d - (s : ℤ) * b = 1) {l : ℕ} (hl : 2 ≤ l)
    {m : ℤ} (hm : 0 < m) {x y : ℝ} (hy : 0 < y) :
    let W := dyadicAtkinLehnerGL (r := (r : ℤ)) (s := (s : ℤ)) (a := 1) (b := b) (c := 1) (d := d)
      (by exact_mod_cast (Nat.zero_lt_of_lt hr).ne') (by simpa using hBez)
    peterssonPositiveSlash (2 * l) W (peterssonPoincareSeries (r * s) (2 * l) m)
        (horocyclePoint x y hy) =
      peterssonAllCrossCuspFibers hs hrs hBez m (2 * l) y x := by
  let hr' := Nat.zero_lt_of_lt hr
  let W := dyadicAtkinLehnerGL (r := (r : ℤ)) (s := (s : ℤ)) (a := 1) (b := b) (c := 1) (d := d)
    (by exact_mod_cast hr'.ne') (by simpa using hBez)
  let z := horocyclePoint x y hy
  let e := (crossCuspDoubleCosetsEquiv hr' hs hrs hBez).trans (crossPoincareRowEquiv hr hs).symm
  let F (p : EisensteinOrientedPrimitiveRow (r * s)) :=
    peterssonPositiveSlash (2 * l) (peterssonSL (orientedPrimitiveRowRepresentative (r * s) p).val * W)
      (peterssonHolomorphicSeed m) z
  have hW : 0 < W.val.det := by
    rw [show W.val.det = r from peterssonAtkinLehner_det hr' hBez]
    exact_mod_cast hr'
  have hN : Even (2 * l) := by exact ⟨l, by omega⟩
  have hLeft : peterssonPositiveSlash (2 * l) W (peterssonPoincareSeries (r * s) (2 * l) m) z = ∑' p, F p := by
    let C := (((Real.sqrt W.val.det : ℝ) : ℂ) / UpperHalfPlane.denom W z) ^ (2 * l)
    change C * (∑' p : EisensteinOrientedPrimitiveRow (r * s),
      peterssonPositiveSlash (2 * l) (peterssonSL (orientedPrimitiveRowRepresentative (r * s) p).val)
        (peterssonHolomorphicSeed m) (W • z)) = _
    rw [← tsum_mul_left]
    apply tsum_congr
    intro p
    have hG : 0 < (peterssonSL (orientedPrimitiveRowRepresentative (r * s) p).val).val.det :=
      (peterssonSL_det _).symm ▸ zero_lt_one
    exact peterssonPositiveSlash_mul (2 * l) hG hW (peterssonHolomorphicSeed m) z
  have habs : Summable (fun j => ‖F (e j)‖) :=
    (summable_norm_peterssonPoincareRows hl hm z hW).comp_injective e.injective
  have hsub (c : CrossCuspModulus r) : Summable (fun j : (ZMod (s * c.val))ˣ × ℤ => ‖F (e ⟨c, j⟩)‖) :=
    habs.comp_injective (fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  change peterssonPositiveSlash (2 * l) W (peterssonPoincareSeries (r * s) (2 * l) m) z = _
  rw [hLeft, ← e.tsum_eq F, habs.of_norm.tsum_sigma' fun c => (hsub c).of_norm]
  unfold peterssonAllCrossCuspFibers
  apply tsum_congr
  intro c
  let : NeZero (s * c.val) := ⟨(Nat.mul_pos hs c.property.1).ne'⟩
  let cell := crossCuspCanonicalCell hs hrs hBez c
  rw [(hsub c).of_norm.tsum_prod', tsum_fintype, peterssonCrossCuspFiber]
  · apply Finset.sum_congr rfl
    intro u _
    rw [← tsum_mul_left]
    apply tsum_congr
    intro j
    change peterssonPositiveSlash (2 * l) (peterssonSL (orientedPrimitiveRowRepresentative (r * s)
      ((crossPoincareRowEquiv hr hs).symm (((cell u).translate 0 j).toCrossRow
        (Nat.mul_pos hs c.property.1)))).val * W) (peterssonHolomorphicSeed m) z = _
    rw [((cell u).translate 0 j).petersson_eq_rowRepresentative hr hs (Nat.mul_pos hs c.property.1) hN m hW z]
    exact (cell u).translated_peterssonPositiveSlash hr' (Nat.mul_pos hs c.property.1) hBez (2 * l) m hy j
  · intro u
    exact ((hsub c).comp_injective (Prod.mk_right_injective u)).of_norm
private def R10Petersson.peterssonPositiveRows (N : ℕ) : EisensteinPrimitiveRow N ≃ CrossPoincareRow 1 N where
  toFun p := ⟨p.val, p.property.1, p.property.2.1, by
    simpa only [Nat.cast_one, one_mul] using dvd_sub p.property.2.1 (dvd_mul_right (N : ℤ) p.val.2), p.property.2.2⟩
  invFun p := ⟨p.val, p.property.1, p.property.2.1, p.property.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

set_option maxHeartbeats 1400000 in
 
 
theorem R10Petersson.peterssonPoincareSeries_infinity_eq_fibers {N l : ℕ} (hN : 0 < N) (hl : 2 ≤ l)
    {m : ℤ} (hm : 0 < m) {x y : ℝ} (hy : 0 < y) :
    peterssonPoincareSeries N (2 * l) m (horocyclePoint x y hy) =
      peterssonHolomorphicSeed m (horocyclePoint x y hy) +
        peterssonAllCrossCuspFibers hN (Nat.coprime_one_left N) (b := 0) (d := 1) (by norm_num)
          m (2 * l) y x := by
  let z := horocyclePoint x y hy
  let hBez : (1 : ℤ) * 1 - (N : ℤ) * 0 = 1 := by norm_num
  let e := (crossCuspDoubleCosetsEquiv zero_lt_one hN (Nat.coprime_one_left N) hBez).trans
    (peterssonPositiveRows N).symm
  let R (p : EisensteinOrientedPrimitiveRow N) := peterssonPositiveSlash (2 * l)
    (peterssonSL (orientedPrimitiveRowRepresentative N p).val) (peterssonHolomorphicSeed m) z
  have hR : Summable (fun p => ‖R p‖) := summable_norm_peterssonPoincareRows_infinity hl hm z
  let E := orientedPrimitiveRowOptionEquiv N
  have hRsome : Summable (fun p : EisensteinPrimitiveRow N => ‖R (E (some p))‖) :=
    hR.comp_injective (E.injective.comp (Option.some_injective _))
  have hId : R (E none) = peterssonHolomorphicSeed m z := by
    have hRep : (orientedPrimitiveRowRepresentative N (E none)).val = (1 : SL(2, ℤ)) := by
      change (normalizedCuspRepresentative N (E.symm (E none))).val = _
      rw [Equiv.symm_apply_apply]
      rfl
    dsimp only [R]
    rw [hRep, peterssonPositiveSlash_SL]
    simp
  change (∑' p, R p) = _
  rw [← E.tsum_eq R, tsum_option_split _ hRsome.of_norm, hId]
  congr 1
  let T (p : EisensteinPrimitiveRow N) := R (E (some p))
  have habs : Summable (fun j => ‖T (e j)‖) := hRsome.comp_injective e.injective
  have hsub (c : CrossCuspModulus 1) : Summable (fun j : (ZMod (N * c.val))ˣ × ℤ => ‖T (e ⟨c, j⟩)‖) :=
    habs.comp_injective (fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  change (∑' p, T p) = _
  rw [← e.tsum_eq T, habs.of_norm.tsum_sigma' fun c => (hsub c).of_norm]
  unfold peterssonAllCrossCuspFibers
  apply tsum_congr
  intro c
  let : NeZero (N * c.val) := ⟨(Nat.mul_pos hN c.property.1).ne'⟩
  let cell := crossCuspCanonicalCell hN (Nat.coprime_one_left N) hBez c
  rw [(hsub c).of_norm.tsum_prod', tsum_fintype, peterssonCrossCuspFiber]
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
    change peterssonPositiveSlash (2 * l) (peterssonSL v) (peterssonHolomorphicSeed m) z = _
    rw [peterssonHolomorphicSeed_SL_congr_bottom (2 * l) m v P.toSL
      (congrArg Prod.fst hv) (congrArg Prod.snd hv) z]
    have h := (cell u).translated_peterssonPositiveSlash zero_lt_one
      (Nat.mul_pos hN c.property.1) hBez (2 * l) m (x := x) hy j
    let W := dyadicAtkinLehnerGL (r := 1) (s := (N : ℤ)) (a := 1) (b := 0) (c := 1) (d := 1)
      (by decide) (by norm_num)
    have hW : W = peterssonSL (cuspOneOverMatrix (N : ℤ)) := by
      have hM : dyadicAtkinLehnerMatrix 1 (N : ℤ) 1 0 1 1 = (cuspOneOverMatrix (N : ℤ)).val := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [dyadicAtkinLehnerMatrix, cuspOneOverMatrix]
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      exact congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ => (A i j : ℝ)) hM
    change peterssonPositiveSlash (2 * l) (peterssonSL (P.toSL * (cuspOneOverMatrix (N : ℤ))⁻¹) * W)
      (peterssonHolomorphicSeed m) z = _ at h
    rw [hW, ← peterssonSL_mul, inv_mul_cancel_right] at h
    exact h
  · intro u
    exact ((hsub c).comp_injective (Prod.mk_right_injective u)).of_norm

private theorem R10Petersson.shift_period (F : ℝ → ℂ) (b t : ℤ) (u x : ℝ) :
    (∑' l : ℤ, F (x + ((b + (u+(t:ℝ))) + (l:ℝ)))) =
    (∑' l : ℤ, F (x + (u+l))) := by
  rw [← (Equiv.addRight (b+t)).tsum_eq (fun l : ℤ => F (x+(u+l)))]
  apply tsum_congr
  intro l
  apply congrArg F
  change _ = x + (u + ((l+(b+t):ℤ):ℝ))
  push_cast
  ring

private theorem R10Petersson.shift_cell {N c : ℕ} [NeZero (N*c)] (P Q : CrossCuspCell 1 N c)
    (hp : (↑(1:ℕ):ZMod (N*c)) * (P.top : ZMod (N*c)) =
      (↑(1:ℕ):ZMod (N*c)) * (Q.top : ZMod (N*c))) (m b : ℤ) (F : ℝ → ℂ) (x : ℝ) :
    cuspPhase m ((Q.top:ℝ)/(N*c:ℕ)) *
      (∑' l : ℤ, F (x + (((b + (Q.bottom:ℝ)/(N*c:ℕ)) / (↑(1:ℕ):ℝ)) + (l:ℝ)))) =
    cuspPhase m ((P.top:ℝ)/(N*c:ℕ)) *
      (∑' l : ℤ, F (x + (((((0:ℤ):ℝ) + (P.bottom:ℝ)/(N*c:ℕ)) / (↑(1:ℕ):ℝ)) + (l:ℝ)))) := by
  obtain ⟨a,t,h⟩ := (crossCuspCell_same_label_iff_exists_translate (Nat.coprime_one_left _) P Q).mp hp
  have hq : ((N*c:ℕ):ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (N*c)
  have h1 : (Q.top:ℝ)/(N*c:ℕ) = (P.top:ℝ)/(N*c:ℕ) + a := by
    rw [← h,CrossCuspCell.translate,Int.cast_add,Int.cast_mul,Int.cast_natCast, add_div,mul_div_cancel_right₀ _ hq]
  have h2 : (Q.bottom:ℝ)/(N*c:ℕ) = (P.bottom:ℝ)/(N*c:ℕ) + t := by
    rw [← h]; dsimp only [CrossCuspCell.translate]; rw [Nat.cast_one,one_mul,Int.cast_add,Int.cast_mul,Int.cast_natCast, add_div,mul_div_cancel_right₀ _ hq]
  rw [h1,cuspPhase_add,cuspPhase_int,mul_one]
  apply congrArg (fun w : ℂ => cuspPhase m ((P.top:ℝ)/(N*c:ℕ)) * w)
  simp only [h2, Nat.cast_one, Int.cast_zero, zero_add, div_one]
  exact shift_period _ _ _ _ _

theorem R10Petersson.infinity_fibers_eq {N : ℕ} (hN : 0 < N)
    {b d : ℤ} (hBez : (↑(1:ℕ):ℤ)*d-(N:ℤ)*b=1)
    (m : ℤ) (k : ℕ) (y x : ℝ) :
    peterssonAllCrossCuspFibers hN (Nat.coprime_one_left N) hBez m k y x =
    peterssonAllCrossCuspFibers hN (Nat.coprime_one_left N) (b:=0) (d:=1) (by norm_num) m k y x := by
  unfold peterssonAllCrossCuspFibers
  apply tsum_congr
  intro c
  haveI : NeZero (N*c.val) := ⟨(Nat.mul_pos hN c.property.1).ne'⟩
  unfold peterssonCrossCuspFiber
  apply Finset.sum_congr rfl
  intro u _
  have h0 : (↑(1:ℕ):ℤ)*1-(N:ℤ)*0=1 := by norm_num
  exact shift_cell _ _ ((crossCuspCanonicalCell_label hN (Nat.coprime_one_left N) h0 c u).trans
    (crossCuspCanonicalCell_label hN (Nat.coprime_one_left N) hBez c u).symm) m b
    (peterssonLineKernel k (Real.sqrt 1 * (N*c.val:ℕ)) m y) x

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11OrthoHigh

-/
section
open Complex Matrix Set MeasureTheory UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm Pointwise
namespace Goldbach.Dyadic2k.HighModulus.R10Petersson
open BilateralLocal.Petersson
noncomputable section

  

variable {r s : ℕ} [NeZero (r*s)] {b d : ℤ}
  (hr : (r:ℤ) ≠ 0) (hw : (r:ℤ)*1*d-(s:ℤ)*b*1 = 1)
  (hs : 0 < s) (hrs : r.Coprime s)

theorem seed_one (m : ℕ) (x : ℝ) :
    peterssonHolomorphicSeed (m:ℤ) (horocyclePoint x 1 one_pos) = seed m x := by
  rw [peterssonHolomorphicSeed,cuspPoincareSeed, fourier_eq_cuspPhase,peterssonSeedProfile]
  change Complex.exp (-((2*Real.pi*((m:ℤ):ℝ)*1:ℝ):ℂ)) * cuspPhase m x = _
  rw [Int.cast_natCast,mul_one]
  rfl

theorem high_profile {l m : ℕ} (hl : 2 ≤ l) (hm : 0 < m) :
    ∃ P : PeterssonCuspSpace (r*s) (2*l),
      (∀ f, innerCosets P f =
        (peterssonCoefficientWeight (2*l) m:ℂ) * peterssonInfinityCoefficient f m) ∧
      ∀ x, peterssonPositiveSlash (2*l) (dyadicAtkinLehnerGL hr hw) P (horocyclePoint x 1 one_pos) =
        (if r=1 then seed m x else 0) +
          profile hs hrs (by simpa using hw : (r:ℤ)*d-(s:ℤ)*b=1) m (2*l) 1 x := by
  have hk₀ : 3 ≤ 2*l := by omega
  have hk : Even (2*l) := ⟨l,by omega⟩
  have hm' : 0 < (m:ℤ) := by exact_mod_cast hm
  refine ⟨peterssonClassicalCuspForm _ hk₀ hk hm',fun f =>
    peterssonInnerCosets_poincare hk₀ hk hm f,fun x => ?_⟩
  have hBez : (r:ℤ)*d-(s:ℤ)*b=1 := by simpa using hw
  have hr' : 0 < r := Nat.pos_of_ne_zero (by exact_mod_cast hr)
  rw [profile,ite_eq_right (show 2*l ≠ 2 by omega)]
  by_cases he : r=1
  · subst r
    have ha : 0 < (dyadicAtkinLehnerGL hr hw).det.val := by
      rw [r9_atkin_det];norm_num
    rw [positive_eq_slash _ ha, one_slash hr hw, peterssonClassicalCuspForm_apply,
      ite_eq_left rfl,one_mul,infinity_fibers_eq hs hBez,
      peterssonPoincareSeries_infinity_eq_fibers hs hl hm' one_pos,seed_one]
  · rw [ite_eq_right he,zero_add]
    have hp : (peterssonClassicalCuspForm (r*s) hk₀ hk hm' : ℍ → ℂ) =
        peterssonPoincareSeries (r*s) (2*l) m :=
      funext (peterssonClassicalCuspForm_apply _ _ _ _)
    rw [hp]
    exact peterssonPoincareSeries_atkinLehner_eq_fibers (by omega) hs hrs hBez hl hm' one_pos

theorem poincare_of_two
    (h : ∀ m : ℕ, 0 < m →
      ∃ P : PeterssonCuspSpace (r*s) 2,
        (∀ f, innerCosets P f =
          (peterssonCoefficientWeight 2 m:ℂ) * peterssonInfinityCoefficient f m) ∧
        ∀ x, peterssonPositiveSlash 2 (dyadicAtkinLehnerGL hr hw) P (horocyclePoint x 1 one_pos) =
          (if r=1 then seed m x else 0) + twoProfile hs hrs m 1 x) :
    PoincareInput hr hw hs hrs := by
  intro j m hm
  dsimp only
  by_cases hj : j=0
  · subst j
    simpa only [mul_zero,zero_add,profile,↓reduceIte] using h m hm
  · rw [show 2*j+2 = 2*(j+1) by ring]
    exact high_profile hr hw hs hrs (by omega) hm

end
end Goldbach.Dyadic2k.HighModulus.R10Petersson
end

/- Source module R11OrthoDomain

-/
section
open Complex Matrix Set MeasureTheory UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm Pointwise
namespace Goldbach.Dyadic2k.HighModulus.R10Petersson
open BilateralLocal.Petersson
noncomputable section

 

 
open Filter Measure
open scoped ENNReal Topology

private theorem integrableOn_zpow_neg_two_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (· ^ (-2 : ℤ)) (Ioi c) (volume : Measure ℝ) := by
  have h := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hc
  have h_eq : (· ^ (-2 : ℝ) : ℝ → ℝ) = (· ^ (-2 : ℤ)) := by
    funext x
    rw [← Real.rpow_intCast]
    norm_num
  rwa [h_eq] at h

private theorem strip_lintegral_lt_top {c : ℝ} (hc : 0 < c) :
    ∫⁻ p in Icc (-1/2 : ℝ) (1/2) ×ˢ Ioi c,
      ENNReal.ofReal (p.2 ^ (-2 : ℤ)) ∂(volume : Measure (ℝ × ℝ)) < ⊤ := by
  rw [volume_eq_prod ℝ ℝ, setLIntegral_prod_symm _ (by fun_prop)]
  simp_rw [setLIntegral_const]
  calc ∫⁻ y in Ioi c, ENNReal.ofReal (y ^ (-2 : ℤ)) *
        volume (Icc (-1/2 : ℝ) (1/2)) ∂volume
      ≤ ∫⁻ y in Ioi c, ENNReal.ofReal (y ^ (-2 : ℤ)) * 1 ∂volume := by
        gcongr with y; rw [Real.volume_Icc]; norm_num
    _ = _ := by simp
    _ < ⊤ := lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi
        fun y _ ↦ Real.ofReal_le_eNorm _)
        (integrableOn_zpow_neg_two_Ioi hc).hasFiniteIntegral

theorem petersson_half_le_im_of_mem_fdo {z : ℍ} (hz : z ∈ ModularGroup.fdo) : (1 : ℝ) / 2 ≤ z.im := by
  obtain ⟨hSq, hRe⟩ := hz
  have hRe' := (abs_lt.mp hRe)
  have hx : z.re ^ 2 ≤ ((1 : ℝ) / 2) ^ 2 := sq_le_sq' hRe'.1.le hRe'.2.le
  by_contra! hIm
  have hy : z.im ^ 2 ≤ ((1 : ℝ) / 2) ^ 2 := sq_le_sq' (by linarith [z.im_pos]) hIm.le
  rw [Complex.normSq_apply] at hSq
  change 1 < z.re * z.re + z.im * z.im at hSq
  nlinarith [hx, hy]

theorem fdo_finite : (volume : Measure ℍ) ModularGroup.fdo < ⊤ := by
  rw [← setLIntegral_one,hyperbolic_setLIntegral_coordinates ModularGroup.isOpen_fdo.measurableSet _
    measurable_const]
  simp only [mul_one]
  refine lt_of_le_of_lt ?_ (strip_lintegral_lt_top (c:=1/4) (by norm_num))
  simp only [show (-2:ℤ) = -(↑(2:ℕ):ℤ) by decide,dyadicClosureGlobalZpowNeg,zpow_natCast]
  apply lintegral_mono_set
  rintro _ ⟨z,hz,rfl⟩
  rcases abs_lt.mp hz.2 with ⟨h₁,h₂⟩
  exact ⟨⟨by change -1/2 ≤ z.re;linarith,h₂.le⟩,by
    change (1:ℝ)/4 < z.im
    linarith [petersson_half_le_im_of_mem_fdo hz]⟩

def peterssonClassicalDomain (N : ℕ) : Set ℍ := ⋃ q : Cosets N, rep q • ModularGroup.fdo

theorem classical_FD (N : ℕ) [NeZero N] :
    IsFundamentalDomain (Gamma0Perm N) (peterssonClassicalDomain N) volume :=
  coset_tiles_isFundamentalDomain modular_isFundamentalDomain _ rep (rep_bijective N)

local instance (N₀ : ℕ) [NeZero N₀] : Fintype (Cosets N₀) := cosetFintype N₀

theorem classical_measurable (N : ℕ) [NeZero N] : MeasurableSet (peterssonClassicalDomain N) :=
  MeasurableSet.iUnion fun q => (ModularGroup.isOpen_fdo.smul (rep q)).measurableSet

theorem peterssonClassicalDomain_finiteMeasure (N : ℕ) [NeZero N] :
    IsFiniteMeasure ((volume : Measure ℍ).restrict (peterssonClassicalDomain N)) := by
  constructor
  rw [Measure.restrict_apply_univ]
  apply (measure_iUnion_fintype_le _ _).trans_lt
  exact ENNReal.sum_lt_top.mpr fun q _ => by
    rw [← setLIntegral_one,modular_lintegral_smul_set,setLIntegral_one]
    exact fdo_finite

theorem classical_integral {N k : ℕ} [NeZero N] (f g : PeterssonCuspSpace N k) :
    innerCosets f g = ∫ z in peterssonClassicalDomain N, petersson (k:ℤ) f g z := by
  letI : IsFiniteMeasure ((volume:Measure ℍ).restrict (peterssonClassicalDomain N)) :=
    peterssonClassicalDomain_finiteMeasure N
  obtain ⟨C,hC⟩ := CuspFormClass.petersson_bounded_left (k:ℤ)
      ((CongruenceSubgroup.Gamma0 N).map (SpecialLinearGroup.mapGL ℝ)) f g
  have hi : IntegrableOn (petersson (k:ℤ) f g) (peterssonClassicalDomain N) :=
    (integrable_const C).mono'
      (petersson_continuous _ (ModularFormClass.continuous f)
        (ModularFormClass.continuous g)).aestronglyMeasurable (Eventually.of_forall hC)
  rw [innerCosets_of_integrable f g (((classical_FD N).integrableOn_iff
    (gamma0_isFundamentalDomain N) (r9_petersson_level f g)).mp hi)]
  exact (gamma0_isFundamentalDomain N).setIntegral_eq (classical_FD N) (r9_petersson_level f g)

end
end Goldbach.Dyadic2k.HighModulus.R10Petersson
end

/- Source module R11OrthoChartCosets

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
 
 
def incompleteCuspRowAdmissible (N : ℕ) (A B : SL(2, ℤ)) (c d : ℤ) : Prop :=
  ∃ M : SL(2, ℤ), M 1 0 = c ∧ M 1 1 = d ∧ A * M * B⁻¹ ∈ CongruenceSubgroup.Gamma0 N

theorem incompleteCuspRowAdmissible_primitive {N : ℕ} {A B : SL(2, ℤ)} {c d : ℤ}
    (h : incompleteCuspRowAdmissible N A B c d) : IsCoprime c d := by
  obtain ⟨M, hc, hd, _⟩ := h
  refine ⟨-M 0 1, M 0 0, ?_⟩
  have he := (Matrix.det_fin_two M.val).symm.trans M.property
  rw [hc, hd] at he
  linear_combination he

private theorem sl_same_lower_row_iff (M L : SL(2, ℤ)) :
    (L * M⁻¹ : SL(2, ℤ)) 1 0 = 0 ↔
      (L 1 0 = M 1 0 ∧ L 1 1 = M 1 1) ∨
        (L 1 0 = -M 1 0 ∧ L 1 1 = -M 1 1) := by
  let K := L * M⁻¹
  constructor
  · intro h
    have hK : K 1 0 = 0 := h
    have hD := (Matrix.det_fin_two K.val).symm.trans K.property
    rw [hK, mul_zero, sub_zero] at hD
    have hUnit : IsUnit (K 1 1) := isUnit_iff_dvd_one.mpr ⟨K 0 0, by rw [mul_comm, hD]⟩
    have he (i : Fin 2) : L 1 i = K 1 1 * M 1 i := by
      have h : L = K * M := by dsimp only [K]; group
      nth_rw 1 [h]
      change ((K.val * M.val) 1 i) = _
      simp [Matrix.mul_apply, Fin.sum_univ_two, hK]
    rcases Int.isUnit_iff.mp hUnit with hu | hu
    · exact Or.inl ⟨(he 0).trans (by rw [hu, one_mul]), (he 1).trans (by rw [hu, one_mul])⟩
    · exact Or.inr ⟨(he 0).trans (by rw [hu, neg_one_mul]), (he 1).trans (by rw [hu, neg_one_mul])⟩
  · intro h
    change ((L.val * (M⁻¹).val) 1 0) = 0
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases h with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;> rw [hc, hd] <;> ring

theorem incompleteCuspRow_coset_eq_iff {N : ℕ} (B M L : SL(2, ℤ))
    (hM : 1 * M * B⁻¹ ∈ CongruenceSubgroup.Gamma0 N) (hL : 1 * L * B⁻¹ ∈ CongruenceSubgroup.Gamma0 N) :
    Quotient.mk (QuotientGroup.rightRel (gamma0Infinity N)) (gamma0PermHom N ⟨1 * M * B⁻¹, hM⟩) =
      Quotient.mk _ (gamma0PermHom N ⟨1 * L * B⁻¹, hL⟩) ↔
      (L 1 0 = M 1 0 ∧ L 1 1 = M 1 1) ∨ (L 1 0 = -M 1 0 ∧ L 1 1 = -M 1 1) := by
  rw [Quotient.eq, QuotientGroup.rightRel_apply, ← map_inv, ← map_mul,
    gamma0Infinity_mem_iff_lower_left_zero, ← sl_same_lower_row_iff]
  change ((1 * L * B⁻¹) * (1 * M * B⁻¹)⁻¹) 1 0 = 0 ↔ _
  rw [show (1 * L * B⁻¹) * (1 * M * B⁻¹)⁻¹ = L * M⁻¹ by group]
 
 
def CuspTileNormalizedRow (N : ℕ) (U V : SL(2, ℤ)) :=
  {p : ℤ × ℤ // (0 < p.1 ∨ p = (0, 1)) ∧ incompleteCuspRowAdmissible N U V p.1 p.2}

private def cuspTileRowMatrix {N : ℕ} {U V : SL(2, ℤ)} (p : CuspTileNormalizedRow N U V) : SL(2, ℤ) :=
  p.property.2.choose

private theorem cuspTileRowMatrix_bottom {N : ℕ} {U V : SL(2, ℤ)} (p : CuspTileNormalizedRow N U V) :
    (cuspTileRowMatrix p) 1 0 = p.val.1 ∧ (cuspTileRowMatrix p) 1 1 = p.val.2 :=
  ⟨p.property.2.choose_spec.1, p.property.2.choose_spec.2.1⟩

private def cuspTileRowGamma {N : ℕ} {U V : SL(2, ℤ)} (p : CuspTileNormalizedRow N U V) :
    CongruenceSubgroup.Gamma0 N :=
  ⟨U * cuspTileRowMatrix p * V⁻¹, p.property.2.choose_spec.2.2⟩

private def cuspTileRowClass (N : ℕ) [NeZero N] (V : SL(2, ℤ)) (p : CuspTileNormalizedRow N 1 V) :
    Quotient (QuotientGroup.rightRel (gamma0Infinity N)) :=
  Quotient.mk _ (gamma0PermHom N (cuspTileRowGamma p))

private theorem cuspTileNormalizedRow_signUnique {p q : ℤ × ℤ}
    (hp : 0 < p.1 ∨ p = (0, 1)) (hq : 0 < q.1 ∨ q = (0, 1)) :
    ¬(q.1 = -p.1 ∧ q.2 = -p.2) := by
  intro h
  obtain hp | rfl := hp <;> obtain hq | rfl := hq
  · omega
  · simp_all
  · simp_all
  · simp_all

private theorem cuspTileZeroBottomRight {M : SL(2, ℤ)} (hc : M 1 0 = 0) :
    M 1 1 = 1 ∨ M 1 1 = -1 := by
  have hd := (Matrix.det_fin_two M.val).symm.trans M.property
  rw [hc, mul_zero, sub_zero] at hd
  exact Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr ⟨M 0 0, by rw [mul_comm, hd]⟩)

private theorem cuspTileNeg_mem {N : ℕ} {G : SL(2, ℤ)} (hG : G ∈ CongruenceSubgroup.Gamma0 N) :
    -G ∈ CongruenceSubgroup.Gamma0 N := by
  apply CongruenceSubgroup.Gamma0_mem.mpr
  simpa only [SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg, neg_eq_zero] using
    CongruenceSubgroup.Gamma0_mem.mp hG

private theorem cuspTileNeg_product (U V M : SL(2, ℤ)) :
    U * (-M) * V⁻¹ = -(U * M * V⁻¹) := by
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_neg, mul_neg, neg_mul]

private theorem cuspTileNormalizedClass_bijective (N : ℕ) [NeZero N] (V : SL(2, ℤ)) :
    Function.Bijective (cuspTileRowClass N V) := by
  constructor
  · intro p q hpq
    have h := (incompleteCuspRow_coset_eq_iff V (cuspTileRowMatrix p) (cuspTileRowMatrix q)
      (cuspTileRowGamma p).property (cuspTileRowGamma q).property).mp hpq
    rw [(cuspTileRowMatrix_bottom p).1, (cuspTileRowMatrix_bottom p).2,
      (cuspTileRowMatrix_bottom q).1, (cuspTileRowMatrix_bottom q).2] at h
    rcases h with ⟨h₀,h₁⟩ | hn
    · exact Subtype.ext ((Prod.ext h₀ h₁).symm)
    · exact False.elim (cuspTileNormalizedRow_signUnique p.property.1 q.property.1 hn)
  · intro q
    obtain ⟨g, hg⟩ := gamma0PermHom_surjective N q.out
    let M := (1:SL(2, ℤ))⁻¹ * g.val * V
    have hM : (1:SL(2, ℤ)) * M * V⁻¹ = g.val := by dsimp only [M]; group
    have hM' : (1:SL(2, ℤ)) * M * V⁻¹ ∈ CongruenceSubgroup.Gamma0 N := hM.symm ▸ g.property
    have hq : Quotient.mk (QuotientGroup.rightRel (gamma0Infinity N))
        (gamma0PermHom N ⟨(1:SL(2, ℤ)) * M * V⁻¹, hM'⟩) = q := by
      have he : (⟨(1:SL(2, ℤ)) * M * V⁻¹, hM'⟩ : CongruenceSubgroup.Gamma0 N) = g := Subtype.ext hM
      rw [he, hg, Quotient.out_eq]
    have hPos (h : 0 < M 1 0 ∨ (M 1 0, M 1 1) = (0, 1)) :
        ∃ p, cuspTileRowClass N V p = q := by
      let p : CuspTileNormalizedRow N (1:SL(2, ℤ)) V := ⟨(M 1 0, M 1 1), h, M, rfl, rfl, hM'⟩
      refine ⟨p, Eq.trans ?_ hq⟩
      apply (incompleteCuspRow_coset_eq_iff V (cuspTileRowMatrix p) M (cuspTileRowGamma p).property hM').mpr
      exact Or.inl ⟨(cuspTileRowMatrix_bottom p).1.symm, (cuspTileRowMatrix_bottom p).2.symm⟩
    have hNeg (h : 0 < -(M 1 0) ∨ (-(M 1 0), -(M 1 1)) = (0, 1)) :
        ∃ p, cuspTileRowClass N V p = q := by
      have hnegM : (1:SL(2, ℤ)) * (-M) * V⁻¹ ∈ CongruenceSubgroup.Gamma0 N :=
        cuspTileNeg_product (1:SL(2, ℤ)) V M ▸ cuspTileNeg_mem hM'
      let p : CuspTileNormalizedRow N (1:SL(2, ℤ)) V := ⟨(-(M 1 0), -(M 1 1)), h, -M, rfl, rfl, hnegM⟩
      refine ⟨p, Eq.trans ?_ hq⟩
      apply (incompleteCuspRow_coset_eq_iff V (cuspTileRowMatrix p) M (cuspTileRowGamma p).property hM').mpr
      refine Or.inr ⟨?_, ?_⟩
      · rw [(cuspTileRowMatrix_bottom p).1]
        exact (neg_neg _).symm
      · rw [(cuspTileRowMatrix_bottom p).2]
        exact (neg_neg _).symm
    rcases lt_trichotomy 0 (M 1 0) with h | h | h
    · exact hPos (Or.inl h)
    · rcases cuspTileZeroBottomRight h.symm with h₁ | h₁
      · exact hPos (Or.inr (Prod.ext h.symm h₁))
      · exact hNeg (Or.inr (by simp [← h, h₁]))
    · exact hNeg (Or.inl (neg_pos.mpr h))

 
 
def cuspTileCosetRowEquiv (N : ℕ) [NeZero N] (V : SL(2, ℤ)) :
    CuspTileNormalizedRow N (1:SL(2, ℤ)) V ≃ Quotient (QuotientGroup.rightRel (gamma0Infinity N)) :=
  Equiv.ofBijective (cuspTileRowClass N V) (cuspTileNormalizedClass_bijective N V)

end
end Goldbach.Dyadic2k.HighModulus.R10Petersson
end

/- Source module R11OrthoTwoRegularizer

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
 
 
def peterssonRowHeight (q y x : ℝ) : ℝ := y / (q ^ 2 * (x ^ 2 + y ^ 2))

def peterssonWeightTwoRegularizedKernel (ε q m y x : ℝ) : ℂ :=
  ((peterssonRowHeight q y x ^ ε : ℝ) : ℂ) * peterssonLineKernel 2 q m y x

private theorem peterssonRowHeight_pos {q y : ℝ} (hq : 0 < q) (hy : 0 < y) (x : ℝ) :
    0 < peterssonRowHeight q y x := by unfold peterssonRowHeight; positivity

private theorem peterssonRowHeight_le {q y : ℝ} (hq : 1 ≤ q) (hy : 0 < y) (x : ℝ) :
    peterssonRowHeight q y x ≤ y⁻¹ := by
  have hq₂ : 1 ≤ q ^ 2 := by nlinarith
  have hqY : y ^ 2 ≤ q ^ 2 * (x ^ 2 + y ^ 2) := by
    calc
      y ^ 2 ≤ x ^ 2 + y ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
      _ ≤ q ^ 2 * (x ^ 2 + y ^ 2) := le_mul_of_one_le_left (by positivity) hq₂
  unfold peterssonRowHeight
  convert div_le_div_of_nonneg_left hy.le (sq_pos_of_pos hy) hqY using 1
  field_simp [hy.ne']

private theorem peterssonRowHeight_rpow_le {q y ε : ℝ} (hq : 1 ≤ q) (hy : 0 < y)
    (hε : ε ∈ Icc (0 : ℝ) 1) (x : ℝ) : peterssonRowHeight q y x ^ ε ≤ max 1 y⁻¹ := by
  let H := peterssonRowHeight q y x
  have hH : 0 < H := peterssonRowHeight_pos (zero_lt_one.trans_le hq) hy x
  by_cases h : 1 ≤ H
  · exact ((Real.rpow_le_rpow_of_exponent_le h hε.2).trans_eq (Real.rpow_one H)).trans
      ((peterssonRowHeight_le hq hy x).trans (le_max_right _ _))
  · exact (Real.rpow_le_one hH.le (le_of_not_ge h) hε.1).trans (le_max_left _ _)

 
 
theorem norm_peterssonWeightTwoRegularizedKernel_le {q m y ε : ℝ} (hq : 1 ≤ q) (hm : 0 ≤ m)
    (hy : 0 < y) (hε : ε ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    ‖peterssonWeightTwoRegularizedKernel ε q m y x‖ ≤
      (max 1 y⁻¹ * (q ^ 2)⁻¹) * ‖(((y : ℂ) + (x : ℂ) * I) ^ 2)⁻¹‖ := by
  unfold peterssonWeightTwoRegularizedKernel
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg
    (peterssonRowHeight_pos (zero_lt_one.trans_le hq) hy x).le _), mul_assoc]
  refine mul_le_mul (peterssonRowHeight_rpow_le hq hy hε x)
    (norm_peterssonLineKernel_le 2 (zero_lt_one.trans_le hq) hm hy x) (norm_nonneg _) ?_
  exact zero_le_one.trans (le_max_left _ _)

 
 
theorem norm_peterssonWeightTwoRegularizedKernel_le_decay {q m y ε : ℝ} (hq : 1 ≤ q)
    (hm : 0 ≤ m) (hy : 0 < y) (hε : ε ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    ‖peterssonWeightTwoRegularizedKernel ε q m y x‖ ≤
      (max 1 y⁻¹ * q ^ (-(2 + 2 * ε))) * ‖(((y : ℂ) + (x : ℂ) * I) ^ 2)⁻¹‖ := by
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hHeight : peterssonRowHeight q y x = (q ^ 2)⁻¹ * peterssonRowHeight 1 y x := by
    unfold peterssonRowHeight
    rw [one_pow, one_mul, div_eq_mul_inv, mul_inv]
    ring
  have hPow : (q ^ 2)⁻¹ ^ ε * (q ^ 2)⁻¹ = q ^ (-(2 + 2 * ε)) := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast q 2, ← Real.rpow_mul hq₀.le]
    rw [Real.rpow_neg hq₀.le, ← mul_inv, ← Real.rpow_add hq₀]
    congr 2
    norm_num
    ring
  unfold peterssonWeightTwoRegularizedKernel
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg
    (peterssonRowHeight_pos hq₀ hy x).le _), hHeight, Real.mul_rpow (by positivity)
      (peterssonRowHeight_pos zero_lt_one hy x).le]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (peterssonRowHeight_rpow_le le_rfl hy hε x)
    (Real.rpow_nonneg (by positivity) _)) (norm_peterssonLineKernel_le 2 hq₀ hm hy x)
    (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [← hPow]
  ring

theorem continuous_peterssonWeightTwoRegularizedKernel (ε : ℝ) {q m y : ℝ}
    (hq : 0 < q) (hy : 0 < y) : Continuous (peterssonWeightTwoRegularizedKernel ε q m y) := by
  have hH : Continuous (peterssonRowHeight q y) := by
    unfold peterssonRowHeight
    exact continuous_const.div (continuous_const.mul ((continuous_id.pow 2).add continuous_const))
      (fun x => by exact (show 0 < q ^ 2 * (x ^ 2 + y ^ 2) by positivity).ne')
  exact (Complex.continuous_ofReal.comp (hH.rpow_const fun x =>
    Or.inl (peterssonRowHeight_pos hq hy x).ne')).mul (continuous_peterssonLineKernel 2 hq hy)

theorem integrable_peterssonWeightTwoRegularizedKernel {q m y ε : ℝ} (hq : 1 ≤ q)
    (hm : 0 ≤ m) (hy : 0 < y) (hε : ε ∈ Icc (0 : ℝ) 1) :
    Integrable (peterssonWeightTwoRegularizedKernel ε q m y) :=
  ((integrable_peterssonLinePower (by decide : 2 ≤ 2) hy).norm.const_mul _).mono'
    (continuous_peterssonWeightTwoRegularizedKernel ε (zero_lt_one.trans_le hq) hy).aestronglyMeasurable
    (Eventually.of_forall (norm_peterssonWeightTwoRegularizedKernel_le hq hm hy hε))

theorem norm_integral_peterssonWeightTwoRegularizedKernel_le {q m y ε : ℝ}
    (hq : 1 ≤ q) (hm : 0 ≤ m) (hy : 0 < y) (hε : ε ∈ Icc (0 : ℝ) 1) (n : ℝ) :
    ‖∫ x : ℝ, peterssonWeightTwoRegularizedKernel ε q m y x *
      Complex.exp (((-2 * Real.pi * x * n : ℝ) : ℂ) * I)‖ ≤
        (max 1 y⁻¹ * ∫ x : ℝ, ‖(((y : ℂ) + (x : ℂ) * I) ^ 2)⁻¹‖) / (q ^ 2) := by
  let E (x : ℝ) := Complex.exp (((-2 * Real.pi * x * n : ℝ) : ℂ) * I)
  have hE : Continuous E := by unfold E; fun_prop
  have hEn (x : ℝ) : ‖E x‖ = 1 := by simp [E, Complex.norm_exp, Complex.mul_re]
  let B (x : ℝ) := (max 1 y⁻¹ * (q ^ 2)⁻¹) * ‖(((y : ℂ) + (x : ℂ) * I) ^ 2)⁻¹‖
  have hB : Integrable B := (integrable_peterssonLinePower (by decide : 2 ≤ 2) hy).norm.const_mul _
  have hBound (x : ℝ) : ‖peterssonWeightTwoRegularizedKernel ε q m y x * E x‖ ≤ B x := by
    rw [norm_mul, hEn, mul_one]
    exact norm_peterssonWeightTwoRegularizedKernel_le hq hm hy hε x
  change ‖∫ x : ℝ, peterssonWeightTwoRegularizedKernel ε q m y x * E x‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans ?_
  have hC := (continuous_peterssonWeightTwoRegularizedKernel ε (m := m) (zero_lt_one.trans_le hq) hy).mul hE
  refine (integral_mono (hB.mono' hC.aestronglyMeasurable (Eventually.of_forall hBound)).norm hB hBound).trans_eq ?_
  unfold B
  rw [integral_const_mul, div_eq_mul_inv]
  ring

theorem tendsto_peterssonWeightTwoRegularizedKernel_zero {q y : ℝ} (hq : 0 < q) (hy : 0 < y)
    (m x : ℝ) : Tendsto (fun ε => peterssonWeightTwoRegularizedKernel ε q m y x) (𝓝 0)
      (𝓝 (peterssonLineKernel 2 q m y x)) := by
  have h := ((Real.continuous_const_rpow (peterssonRowHeight_pos hq hy x).ne').tendsto (0 : ℝ))
  have hC := (Complex.continuous_ofReal.tendsto (peterssonRowHeight q y x ^ (0 : ℝ))).comp h
  simpa only [Function.comp_def, Real.rpow_zero, Complex.ofReal_one, one_mul,
    peterssonWeightTwoRegularizedKernel] using hC.mul_const (peterssonLineKernel 2 q m y x)

set_option maxHeartbeats 700000 in
 
 
theorem tendsto_integral_peterssonWeightTwoRegularizedKernel_zero {q m y : ℝ}
    (hq : 1 ≤ q) (hm : 0 ≤ m) (hy : 0 < y) (n : ℝ) :
    Tendsto (fun ε => ∫ x : ℝ, peterssonWeightTwoRegularizedKernel ε q m y x *
      Complex.exp (((-2 * Real.pi * x * n : ℝ) : ℂ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x : ℝ, peterssonOrbitalIntegrand 2 q m n y x)) := by
  let E (x : ℝ) := Complex.exp (((-2 * Real.pi * x * n : ℝ) : ℂ) * I)
  have hE : Continuous E := by unfold E; fun_prop
  have hEn (x : ℝ) : ‖E x‖ = 1 := by simp [E, Complex.norm_exp, Complex.mul_re]
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Icc (0 : ℝ) 1 := by
    have h'I : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT_of_mem ⟨le_rfl, zero_lt_one⟩
    filter_upwards [h'I] with ε hε'
    exact ⟨hε'.1.le, hε'.2.le⟩
  change Tendsto (fun ε => ∫ x : ℝ, peterssonWeightTwoRegularizedKernel ε q m y x * E x) _
    (𝓝 (∫ x : ℝ, peterssonLineKernel 2 q m y x * E x))
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ => (max 1 y⁻¹ * (q ^ 2)⁻¹) * ‖(((y : ℂ) + (x : ℂ) * I) ^ 2)⁻¹‖)
  · exact Eventually.of_forall fun ε => ((continuous_peterssonWeightTwoRegularizedKernel ε
      (zero_lt_one.trans_le hq) hy).mul hE).aestronglyMeasurable
  · filter_upwards [hε] with ε hε'
    exact Eventually.of_forall fun x => by
      rw [norm_mul, hEn, mul_one]
      exact norm_peterssonWeightTwoRegularizedKernel_le hq hm hy hε' x
  · exact (integrable_peterssonLinePower (by decide : 2 ≤ 2) hy).norm.const_mul _
  · exact Eventually.of_forall fun x => (tendsto_peterssonWeightTwoRegularizedKernel_zero
      (zero_lt_one.trans_le hq) hy m x).mul_const (E x) |>.mono_left nhdsWithin_le_nhds

private theorem peterssonKloosterman_swap (q : ℕ) [NeZero q] (a b : ZMod q) :
    kloostermanSum q a b = kloostermanSum q b a := by
  unfold kloostermanSum
  calc
    _ = ∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a * (↑u⁻¹ : ZMod q) + b * (↑(u⁻¹)⁻¹ : ZMod q)) :=
      (Equiv.sum_comp (Equiv.inv ((ZMod q)ˣ)) _).symm
    _ = _ := by simp only [inv_inv, add_comm]

theorem petersson_kloosterman_crossCuspHeightArithmetic {r s : ℕ} (hs : 0 < s) (hrs : r.Coprime s)
    (m n : ℤ) (c : CrossCuspModulus r) :
    letI : NeZero (s * c.val) := ⟨(Nat.mul_pos hs c.property.1).ne'⟩
    kloostermanSum (s * c.val)
      ((↑(ZMod.unitOfCoprime r (hrs.mul_right c.property.2))⁻¹ : ZMod (s * c.val)) * m) n =
      crossCuspHeightArithmetic hs hrs m n c := by
  let : NeZero (s * c.val) := ⟨(Nat.mul_pos hs c.property.1).ne'⟩
  let u := (ZMod.unitOfCoprime r (hrs.mul_right c.property.2))⁻¹
  change kloostermanSum (s * c.val) ((u : ZMod (s * c.val)) * m) n =
    kloostermanSum (s * c.val) ((u : ZMod (s * c.val)) * n) m
  rw [← kloostermanSum_transfer_unit (s * c.val) _ _ u]
  exact peterssonKloosterman_swap _ _ _

 
 
theorem petersson_crossCusp_uniform_weil_majorant {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r.Coprime s) {m : ℤ} (hm : m ≠ 0) :
    ∃ U : CrossCuspModulus r → ℝ, Summable U ∧ (∀ c, 0 ≤ U c) ∧
      ∀ (n : ℤ) (c : CrossCuspModulus r),
        ‖crossCuspHeightArithmetic hs hrs m n c‖ / (Real.sqrt r * (s * c.val : ℕ)) ^ 2 ≤ U c := by

  obtain ⟨U,hU,h⟩ := uniform_majorant hr hs hrs hm
  exact ⟨U,hU,fun c => le_trans (by positivity) (h 0 c),h⟩
set_option maxHeartbeats 1000000 in
 
 
theorem tendsto_peterssonWeightTwo_crossCusp_fourier_tsum {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r.Coprime s) {m : ℤ} (hm : 0 < m) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    let q (c : CrossCuspModulus r) := Real.sqrt r * (s * c.val : ℕ)
    Tendsto (fun ε => ∑' c : CrossCuspModulus r, crossCuspHeightArithmetic hs hrs m n c *
      ∫ x : ℝ, peterssonWeightTwoRegularizedKernel ε (q c) m y x *
        Complex.exp (((-2 * Real.pi * x * (n : ℝ) : ℝ) : ℂ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 (∑' c : CrossCuspModulus r, crossCuspHeightArithmetic hs hrs m n c *
        ∫ x : ℝ, peterssonOrbitalIntegrand 2 (q c) m n y x)) := by
  let q (c : CrossCuspModulus r) := Real.sqrt r * (s * c.val : ℕ)
  have hq (c : CrossCuspModulus r) : 1 ≤ q c := by
    unfold q
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hR : 1 ≤ Real.sqrt (r : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hr'
    have hS : (1 : ℝ) ≤ (s * c.val : ℕ) := by exact_mod_cast (Nat.mul_pos hs c.property.1)
    exact one_le_mul_of_one_le_of_one_le hR hS
  have hm' : 0 ≤ (m : ℝ) := by exact_mod_cast hm.le
  obtain ⟨U, hU, _, hB⟩ := petersson_crossCusp_uniform_weil_majorant hr hs hrs hm.ne'
  let C := max 1 y⁻¹ * ∫ x : ℝ, ‖(((y : ℂ) + (x : ℂ) * I) ^ 2)⁻¹‖
  apply tendsto_tsum_of_dominated_convergence (bound := fun c => C * U c) (hU.mul_left C)
  · intro c
    exact (tendsto_integral_peterssonWeightTwoRegularizedKernel_zero (hq c) hm' hy n).const_mul _
  · have hε : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT_of_mem ⟨le_rfl, zero_lt_one⟩
    filter_upwards [hε] with ε hε'
    intro c
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left
      (norm_integral_peterssonWeightTwoRegularizedKernel_le (hq c) hm' hy ⟨hε'.1.le, hε'.2.le⟩ n)
      (norm_nonneg _)).trans ?_
    change ‖crossCuspHeightArithmetic hs hrs m n c‖ * (C / (q c) ^ 2) ≤ C * U c
    rw [show ‖crossCuspHeightArithmetic hs hrs m n c‖ * (C / (q c) ^ 2) =
      C * (‖crossCuspHeightArithmetic hs hrs m n c‖ / (q c) ^ 2) by ring]
    have hC : 0 ≤ C := mul_nonneg (zero_le_one.trans (le_max_left _ _)) (integral_nonneg fun _ => norm_nonneg _)
    exact mul_le_mul_of_nonneg_left (hB n c) hC

theorem tendsto_peterssonWeightTwo_crossCusp_fourier_tsum_nonpositive {r s : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hrs : r.Coprime s) {m : ℤ} (hm : 0 < m)
    {n : ℤ} (hn : n ≤ 0) {y : ℝ} (hy : 0 < y) :
    let q (c : CrossCuspModulus r) := Real.sqrt r * (s * c.val : ℕ)
    Tendsto (fun ε => ∑' c : CrossCuspModulus r, crossCuspHeightArithmetic hs hrs m n c *
      ∫ x : ℝ, peterssonWeightTwoRegularizedKernel ε (q c) m y x *
        Complex.exp (((-2 * Real.pi * x * (n : ℝ) : ℝ) : ℂ) * I)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := tendsto_peterssonWeightTwo_crossCusp_fourier_tsum hr hs hrs hm n hy
  have hq (c : CrossCuspModulus r) : 0 < Real.sqrt r * (s * c.val : ℕ) :=
    mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast hr)) (by exact_mod_cast Nat.mul_pos hs c.property.1)
  have hz (c : CrossCuspModulus r) :
      (∫ x : ℝ, peterssonOrbitalIntegrand 2 (Real.sqrt r * (s * c.val : ℕ)) m n y x) = 0 :=
    integral_peterssonOrbitalIntegrand_nonpositive (j := 1) (by decide) (hq c) (by exact_mod_cast hn) hy
  simp_rw [hz, mul_zero, tsum_zero] at h
  exact h

end
end Goldbach.Dyadic2k.HighModulus.R10Petersson
end

/- Source module R11OrthoChartArithmetic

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
theorem cuspPhase_int_div_eq_stdAddChar (q : ℕ) [NeZero q] (m a : ℤ) :
    cuspPhase m ((a : ℝ) / (q : ℝ)) = ZMod.stdAddChar ((m : ZMod q) * (a : ZMod q)) := by
  rw [← Int.cast_mul, ZMod.stdAddChar_coe]
  unfold cuspPhase
  congr 1
  push_cast
  ring

theorem cuspPhase_rep_eq_stdAddChar {q : ℕ} [NeZero q] (m : ℤ) (u : ZMod q) :
    cuspPhase m ((u.val : ℝ) / (q : ℝ)) = ZMod.stdAddChar ((m : ZMod q) * u) := by
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using
    cuspPhase_int_div_eq_stdAddChar q m (u.val : ℤ)

open Finset
private theorem cuspPhase_mul_argument (a : ℤ) (x : ℝ) :
    cuspPhase a x = cuspPhase 1 ((a : ℝ) * x) := by
  unfold cuspPhase
  push_cast
  ring_nf

private theorem sum_cuspPhase_range {N : ℕ} [NeZero N] (k : ℤ) :
    (∑ j ∈ Finset.range N, cuspPhase k ((j : ℝ) / N)) = if (N : ℤ) ∣ k then (N : ℂ) else 0 := by
  have hZ : (∑ j ∈ Finset.range N, cuspPhase k ((j : ℝ) / N)) =
      ∑ u : ZMod N, ZMod.stdAddChar (u * (k : ZMod N)) := by
    symm
    refine sum_bij (fun u _ ↦ u.val) ?_ ?_ ?_ ?_
    · exact fun u _ ↦ mem_range.mpr (ZMod.val_lt u)
    · intro u _ v _ h
      simpa only [ZMod.natCast_zmod_val] using congrArg (fun a : ℕ ↦ (a : ZMod N)) h
    · intro j hj
      exact ⟨(j : ZMod N), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hj)⟩
    · intro u _
      rw [cuspPhase_rep_eq_stdAddChar, mul_comm]
  rw [hZ, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N), ZMod.card]
  simp [ZMod.intCast_zmod_eq_zero_iff_dvd]

private theorem peterssonCongruenceProjector {N : ℕ} [NeZero N] (k : ℤ) :
    (if (N : ℤ) ∣ k then (1 : ℂ) else 0) =
      (N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, cuspPhase k ((j : ℝ) / N) := by
  rw [sum_cuspPhase_range k]
  split
  · exact (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N))).symm
  · rw [mul_zero]

 

 
def peterssonGeneralCuspArithmetic (N c : ℕ) [NeZero c] (a b m n : ℤ) : ℂ :=
  ∑ u : (ZMod c)ˣ, ∑ j ∈ Finset.range N,
    let d : ℤ := (u : ZMod c).val + (c : ℤ) * j
    (if (N : ℤ) ∣ a * c - b * d then (1 : ℂ) else 0) *
      (cuspPhase m (((↑u⁻¹ : ZMod c).val : ℝ) / c) * cuspPhase n ((d : ℝ) / (c * N : ℕ)))

set_option maxHeartbeats 1200000 in
 
 
theorem peterssonGeneralCuspArithmetic_eq_kloosterman (N c : ℕ) [NeZero N] [NeZero c] (a b m n : ℤ) :
    peterssonGeneralCuspArithmetic N c a b m n =
      ∑ h ∈ Finset.range N,
        let k := n - (h : ℤ) * b * c
        if (N : ℤ) ∣ k then cuspPhase (a * c) ((h : ℝ) / N) *
          kloostermanSum c ((k / (N : ℤ) : ℤ) : ZMod c) (m : ZMod c) else 0 := by
  classical
  let d (u : (ZMod c)ˣ) (j : ℕ) : ℤ := (u : ZMod c).val + (c : ℤ) * j
  let k (h : ℕ) : ℤ := n - (h : ℤ) * b * c
  let P (u : (ZMod c)ˣ) := cuspPhase m (((↑u⁻¹ : ZMod c).val : ℝ) / c)
  let Q (u : (ZMod c)ˣ) (h : ℕ) :=
    cuspPhase (a * c) ((h : ℝ) / N) * cuspPhase (k h) (((u : ZMod c).val : ℝ) / (c * N : ℕ))
  have hc : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hSplit (u : (ZMod c)ˣ) (j h : ℕ) :
      cuspPhase (a * c - b * d u j) ((h : ℝ) / N) * cuspPhase n ((d u j : ℝ) / (c * N : ℕ)) =
        Q u h * cuspPhase (k h) ((j : ℝ) / N) := by
    dsimp only [Q, d, k, cuspPhase]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp [hcC, hNc]
    ring
  have hTerm (u : (ZMod c)ˣ) (j : ℕ) :
      (if (N : ℤ) ∣ a * c - b * d u j then (1 : ℂ) else 0) *
        (P u * cuspPhase n ((d u j : ℝ) / (c * N : ℕ))) =
          (N : ℂ)⁻¹ * ∑ h ∈ Finset.range N, (P u * Q u h) * cuspPhase (k h) ((j : ℝ) / N) := by
    rw [peterssonCongruenceProjector]
    simp only [Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    calc
      _ = (N : ℂ)⁻¹ * P u *
          (cuspPhase (a * c - b * d u j) ((h : ℝ) / N) * cuspPhase n ((d u j : ℝ) / (c * N : ℕ))) := by ring
      _ = _ := by rw [hSplit]; ring
  have hRow (u : (ZMod c)ˣ) :
      (∑ j ∈ Finset.range N, (if (N : ℤ) ∣ a * c - b * d u j then (1 : ℂ) else 0) *
        (P u * cuspPhase n ((d u j : ℝ) / (c * N : ℕ)))) =
      ∑ h ∈ Finset.range N, if (N : ℤ) ∣ k h then P u * Q u h else 0 := by
    simp_rw [hTerm, ← Finset.mul_sum]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← Finset.mul_sum, sum_cuspPhase_range]
    split
    · field_simp [hNc]
    · simp
  unfold peterssonGeneralCuspArithmetic
  change (∑ u, ∑ j ∈ Finset.range N, (if (N : ℤ) ∣ a * c - b * d u j then (1 : ℂ) else 0) *
    (P u * cuspPhase n ((d u j : ℝ) / (c * N : ℕ)))) = _
  simp_rw [hRow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  change (∑ u, if (N : ℤ) ∣ k h then P u * Q u h else 0) = _
  by_cases hd : (N : ℤ) ∣ k h
  · simp only [ite_eq_left hd, k]
    rw [kloostermanSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hK : ((k h / (N : ℤ) : ℤ) : ℝ) * N = (k h : ℝ) := by exact_mod_cast Int.ediv_mul_cancel hd
    have hPhase : cuspPhase (k h) (((u : ZMod c).val : ℝ) / (c * N : ℕ)) =
        cuspPhase (k h / (N : ℤ)) (((u : ZMod c).val : ℝ) / c) := by
      rw [cuspPhase_mul_argument (k h), cuspPhase_mul_argument (k h / (N : ℤ))]
      congr 1
      push_cast
      field_simp [hc, hN]
      linear_combination -(↑(u : ZMod c).val : ℝ) * hK
    simp only [P, Q, hPhase, cuspPhase_rep_eq_stdAddChar]
    dsimp only [k]
    rw [AddChar.map_add_eq_mul]
    ring
  · simp [hd, k] at *

 
 
theorem norm_peterssonGeneralCuspArithmetic_le (N c : ℕ) [NeZero N] [NeZero c]
    (a b : ℤ) {m : ℤ} (hm : m ≠ 0) (n : ℤ) :
    ‖peterssonGeneralCuspArithmetic N c a b m n‖ ≤
      (N : ℝ) * ((c.divisors.card : ℝ) * Real.sqrt (m.natAbs : ℝ) * Real.sqrt (c : ℝ)) := by
  classical
  let B := (c.divisors.card : ℝ) * Real.sqrt (m.natAbs : ℝ) * Real.sqrt (c : ℝ)
  let L (h : ℕ) :=
    let k := n - (h : ℤ) * b * c
    if (N : ℤ) ∣ k then cuspPhase (a * c) ((h : ℝ) / N) *
      kloostermanSum c ((k / (N : ℤ) : ℤ) : ZMod c) (m : ZMod c) else 0
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hNorm (j : ℕ) : ‖L j‖ ≤ B := by
    dsimp only [L]
    split
    · rw [norm_mul, cuspPhase_norm, one_mul]
      let u : ZMod c := ((n - (j : ℤ) * b * c) / (N : ℤ) : ℤ)
      have hG : c.gcd (u.val.gcd m.natAbs) ≤ m.natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hm) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
      exact (norm_kloostermanSum_le_weil c u m).trans (by dsimp only [B]; gcongr)
    · simpa only [norm_zero] using hB
  rw [peterssonGeneralCuspArithmetic_eq_kloosterman]
  change ‖∑ j ∈ Finset.range N, L j‖ ≤ (N : ℝ) * B
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hNorm j).trans_eq ?_)
  simp

end
end Goldbach.Dyadic2k.HighModulus.R10Petersson
end

/- Source module R11OrthoChartRows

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
private theorem peterssonGeneralCuspRow_entry (A M : SL(2, ℤ)) :
    (M * A⁻¹ : SL(2, ℤ)) 1 0 = A 1 1 * M 1 0 - A 1 0 * M 1 1 := by
  change (M.val * (A⁻¹ : SL(2, ℤ)).val) 1 0 = _
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

 
 
theorem peterssonGeneralCuspRow_admissible_iff (N : ℕ) (A : SL(2, ℤ)) (c d : ℤ) :
    incompleteCuspRowAdmissible N 1 A c d ↔ IsCoprime c d ∧ (N : ℤ) ∣ A 1 1 * c - A 1 0 * d := by
  constructor
  · intro h
    refine ⟨incompleteCuspRowAdmissible_primitive h, ?_⟩
    obtain ⟨M, hM₀, hM₁, hM⟩ := h
    rw [one_mul, CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd,
      peterssonGeneralCuspRow_entry, hM₀, hM₁] at hM
    exact hM
  · rintro ⟨⟨u, v, hUV⟩, hDiv⟩
    let M : Matrix (Fin 2) (Fin 2) ℤ := !![v, -u; c, d]
    have hM : M.det = 1 := by
      rw [Matrix.det_fin_two]
      change v * d - (-u) * c = 1
      linear_combination hUV
    let M' : SL(2, ℤ) := ⟨M, hM⟩
    refine ⟨M', rfl, rfl, ?_⟩
    rw [one_mul, CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd, peterssonGeneralCuspRow_entry]
    exact hDiv

private theorem peterssonRow_coprime_iff_unit (c : ℕ) [NeZero c] (d : ℤ) :
    IsCoprime (c : ℤ) d ↔ IsUnit (d : ZMod c) := by
  constructor
  · rintro ⟨u, v, h⟩
    have he := congrArg (fun x : ℤ ↦ (x : ZMod c)) h
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, zero_add, Int.cast_one] at he
    have hv : (d : ZMod c) * (v : ZMod c) = 1 := by rw [mul_comm]; exact he
    exact ⟨⟨(d : ZMod c), (v : ZMod c), hv, he⟩, rfl⟩
  · rintro ⟨u, h⟩
    have hu : ((((↑u⁻¹ : ZMod c).val : ℤ) * d - 1 : ℤ) : ZMod c) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val, ← h, Units.inv_mul, sub_self]
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hu
    exact ⟨-k, (↑u⁻¹ : ZMod c).val, by linear_combination hk⟩

private def peterssonCoprimeRowOfLabel (c : ℕ) [NeZero c] (p : (ZMod c)ˣ × ℤ) :
    {d : ℤ // IsCoprime (c : ℤ) d} := by
  let d : ℤ := (p.1 : ZMod c).val + (c : ℤ) * p.2
  have hd : (d : ZMod c) = (p.1 : ZMod c) := by
    simp [d]
  exact ⟨d, (peterssonRow_coprime_iff_unit c d).2 (hd ▸ p.1.isUnit)⟩

 
 
def peterssonCoprimeRowLabelEquiv (c : ℕ) [NeZero c] : (ZMod c)ˣ × ℤ ≃ {d : ℤ // IsCoprime (c : ℤ) d} := by
  refine Equiv.ofBijective (peterssonCoprimeRowOfLabel c) ⟨?_, ?_⟩
  · rintro ⟨u, j⟩ ⟨v, k⟩ h
    have hRow : ((u : ZMod c).val : ℤ) + (c : ℤ) * j = (v : ZMod c).val + (c : ℤ) * k := congrArg Subtype.val h
    have huv := congrArg (fun d : ℤ ↦ (d : ZMod c)) hRow
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val] at huv
    have hv : u = v := Units.ext huv
    subst v
    rw [add_left_cancel_iff] at hRow
    exact Prod.ext rfl (mul_left_cancel₀ (by exact_mod_cast NeZero.ne c) hRow)
  · intro d
    obtain ⟨u, hu⟩ := (peterssonRow_coprime_iff_unit c d.val).1 d.property
    have hu' : (((u : ZMod c).val : ℤ) : ZMod c) = (d.val : ZMod c) := by simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hu
    obtain ⟨j, hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hu'
    exact ⟨(u, j), Subtype.ext (by change ((u : ZMod c).val : ℤ) + (c : ℤ) * j = d.val; linarith)⟩

theorem peterssonCoprimeRowLabelEquiv_apply (c : ℕ) [NeZero c] (u : (ZMod c)ˣ) (j : ℤ) :
    (peterssonCoprimeRowLabelEquiv c (u, j)).val = ((u : ZMod c).val : ℤ) + (c : ℤ) * j := rfl

  
theorem peterssonGeneralCuspCongruence_period (N c : ℕ) (a b d j : ℤ) :
    ((N : ℤ) ∣ a * c - b * (d + (c : ℤ) * N * j)) ↔ (N : ℤ) ∣ a * c - b * d := by
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_add,
    Int.cast_natCast, ZMod.natCast_self, mul_zero, zero_mul, add_zero]

private def peterssonIntegerPeriodEquiv (N : ℕ) [NeZero N] : Fin N × ℤ ≃ ℤ := by
  refine Equiv.ofBijective (fun p : Fin N × ℤ ↦ (p.1.val : ℤ) + (N : ℤ) * p.2) ⟨?_, ?_⟩
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have hMod := congrArg (fun z : ℤ ↦ (z : ZMod N)) h
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero] at hMod
    have hi : i = i' := Fin.ext (by
      simpa only [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt i'.isLt] using congrArg ZMod.val hMod)
    subst i'
    exact Prod.ext rfl (mul_left_cancel₀ (by exact_mod_cast NeZero.ne N) (add_left_cancel h))
  · intro t
    have hN : (0 : ℤ) < N := by exact_mod_cast NeZero.pos N
    have ht₀ := Int.emod_nonneg t hN.ne'
    have htN := Int.emod_lt_of_pos t hN
    let i : Fin N := ⟨(t % (N : ℤ)).toNat, by exact_mod_cast (Int.toNat_of_nonneg ht₀ ▸ htN)⟩
    refine ⟨(i, t / (N : ℤ)), ?_⟩
    change (((t % (N : ℤ)).toNat : ℕ) : ℤ) + (N : ℤ) * (t / (N : ℤ)) = t
    rw [Int.toNat_of_nonneg ht₀]
    exact Int.emod_add_mul_ediv t (N : ℤ)

private theorem peterssonIntegerPeriodEquiv_apply (N : ℕ) [NeZero N] (j : Fin N) (k : ℤ) :
    peterssonIntegerPeriodEquiv N (j, k) = (j.val : ℤ) + (N : ℤ) * k := rfl

def peterssonGeneralCuspBaseBottom (c : ℕ) [NeZero c] {N : ℕ} (u : (ZMod c)ˣ) (j : Fin N) : ℤ :=
  (u : ZMod c).val + (c : ℤ) * j.val

abbrev PeterssonGeneralCuspFiniteLabel (N c : ℕ) [NeZero c] (a b : ℤ) :=
  {p : (ZMod c)ˣ × Fin N // (N : ℤ) ∣ a * c - b * peterssonGeneralCuspBaseBottom c p.1 p.2}

private def peterssonGeneralCuspRowOfPeriodLabel (N c : ℕ) [NeZero N] [NeZero c] (a b : ℤ)
    (p : PeterssonGeneralCuspFiniteLabel N c a b × ℤ) :
    {d : ℤ // IsCoprime (c : ℤ) d ∧ (N : ℤ) ∣ a * c - b * d} := by
  let row := peterssonCoprimeRowLabelEquiv c (p.1.val.1, peterssonIntegerPeriodEquiv N (p.1.val.2, p.2))
  have hRow : row.val = peterssonGeneralCuspBaseBottom c p.1.val.1 p.1.val.2 + (c : ℤ) * N * p.2 := by
    rw [show row.val = _ from peterssonCoprimeRowLabelEquiv_apply c _ _, peterssonIntegerPeriodEquiv_apply]
    unfold peterssonGeneralCuspBaseBottom
    ring
  exact ⟨row.val, row.property, hRow ▸ (peterssonGeneralCuspCongruence_period N c a b _ _).2 p.1.property⟩

 
 
def peterssonGeneralCuspRowPeriodEquiv (N c : ℕ) [NeZero N] [NeZero c] (a b : ℤ) :
    PeterssonGeneralCuspFiniteLabel N c a b × ℤ ≃
      {d : ℤ // IsCoprime (c : ℤ) d ∧ (N : ℤ) ∣ a * c - b * d} := by
  refine Equiv.ofBijective (peterssonGeneralCuspRowOfPeriodLabel N c a b) ⟨?_, ?_⟩
  · rintro ⟨⟨⟨u, j⟩, hj⟩, k⟩ ⟨⟨⟨u', j'⟩, hj'⟩, k'⟩ h
    have hEq := congrArg (fun v : {d : ℤ // IsCoprime (c : ℤ) d ∧ (N : ℤ) ∣ a * c - b * d} ↦
      (⟨v.val, v.property.1⟩ : {d : ℤ // IsCoprime (c : ℤ) d})) h
    have h₁ := (peterssonCoprimeRowLabelEquiv c).injective hEq
    have hu : u = u' := congrArg Prod.fst h₁
    have hjk : (j, k) = (j', k') := (peterssonIntegerPeriodEquiv N).injective (congrArg Prod.snd h₁)
    have hk : k = k' := congrArg (fun p : Fin N × ℤ ↦ p.2) hjk
    exact Prod.ext (Subtype.ext (Prod.ext hu (congrArg Prod.fst hjk))) hk
  · intro d
    obtain ⟨⟨u, t⟩, hut⟩ := (peterssonCoprimeRowLabelEquiv c).surjective ⟨d.val, d.property.1⟩
    obtain ⟨⟨j, k⟩, hjk⟩ := (peterssonIntegerPeriodEquiv N).surjective t
    have hh : peterssonGeneralCuspBaseBottom c u j + (c : ℤ) * N * k = d.val := by
      have h := congrArg Subtype.val hut
      rw [peterssonCoprimeRowLabelEquiv_apply] at h
      rw [peterssonIntegerPeriodEquiv_apply] at hjk
      unfold peterssonGeneralCuspBaseBottom
      linear_combination h + (c : ℤ) * hjk
    have hj : (N : ℤ) ∣ a * c - b * peterssonGeneralCuspBaseBottom c u j :=
      (peterssonGeneralCuspCongruence_period N c a b _ k).1 (hh.symm ▸ d.property.2)
    exact ⟨(⟨(u, j), hj⟩, k), Subtype.ext (by
      change (peterssonCoprimeRowLabelEquiv c (u, peterssonIntegerPeriodEquiv N (j, k))).val = d.val
      rw [hjk, hut])⟩

theorem peterssonGeneralCuspRowPeriodEquiv_apply (N c : ℕ) [NeZero N] [NeZero c] (a b : ℤ)
    (p : PeterssonGeneralCuspFiniteLabel N c a b) (k : ℤ) :
    (peterssonGeneralCuspRowPeriodEquiv N c a b (p, k)).val =
      peterssonGeneralCuspBaseBottom c p.val.1 p.val.2 + (c : ℤ) * N * k := by
  change (peterssonCoprimeRowLabelEquiv c (p.val.1, peterssonIntegerPeriodEquiv N (p.val.2, k))).val = _
  rw [peterssonCoprimeRowLabelEquiv_apply, peterssonIntegerPeriodEquiv_apply]
  unfold peterssonGeneralCuspBaseBottom
  ring

end
end Goldbach.Dyadic2k.HighModulus.R10Petersson
end

/- Source module R11OrthoTwoNorms

-/
section
open Complex Matrix Set MeasureTheory UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm Pointwise
namespace Goldbach.Dyadic2k.HighModulus.R10Petersson
open BilateralLocal.Petersson
noncomputable section

 
 
open Filter
open scoped ENNReal Topology FourierTransform
def latticeDenominator (z : ℍ) (p : ℤ × ℤ) : ℂ := (p.1 : ℂ) * z + p.2

def eisensteinLatticeTerm (z : ℍ) (s : ℂ) (p : ℤ × ℤ) : ℂ :=
  ((z.im / Complex.normSq (latticeDenominator z p) : ℝ) : ℂ) ^ s

private theorem summable_int_one_add_abs_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun d : ℤ => (1 + |(d : ℝ)|) ^ (-σ)) := by
  have h := (Real.summable_nat_rpow.mpr (show -σ < -1 by linarith)).comp_injective Nat.succ_injective
  have h' : Summable (fun d : ℕ => (1 + (d : ℝ)) ^ (-σ)) := by
    simpa only [Function.comp_def, Nat.cast_succ, add_comm] using h
  apply Summable.of_nat_of_neg_add_one
  · simpa using h'
  · convert h'.comp_injective Nat.succ_injective using 1
    funext d
    push_cast
    simp only [abs_neg, abs_of_nonneg (show 0 ≤ (d : ℝ) + 1 by positivity), Function.comp_def, Nat.cast_succ]

def eisensteinLatticeBoundConstant (y M : ℝ) : ℝ :=
  ((min y 1)⁻¹ + y⁻¹) * ((min y 1)⁻¹ + (1 + y⁻¹ * M))

theorem eisensteinLatticeBoundConstant_pos {y M : ℝ} (hy : 0 < y) (hM : 0 ≤ M) :
    0 < eisensteinLatticeBoundConstant y M := by
  have hm := lt_min hy zero_lt_one
  dsimp only [eisensteinLatticeBoundConstant]
  positivity

theorem eisensteinLatticeBoundConstant_antitone {x y M : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hM : 0 ≤ M) :
    eisensteinLatticeBoundConstant y M ≤ eisensteinLatticeBoundConstant x M := by
  have hy := hx.trans_le hxy
  have hmin : 0 < min x 1 := lt_min hx zero_lt_one
  have hmin' : 0 < min y 1 := lt_min hy zero_lt_one
  have h₁ := inv_anti₀ hmin (min_le_min hxy (le_refl (1 : ℝ)))
  have h₂ := inv_anti₀ hx hxy
  unfold eisensteinLatticeBoundConstant
  exact mul_le_mul (add_le_add h₁ h₂) (add_le_add h₁ (add_le_add_right (mul_le_mul_of_nonneg_right h₂ hM) _))
    (by positivity) (by positivity)

theorem latticeDenominator_abs_mul_bound (z : ℍ) {M : ℝ} (hM : ‖(z : ℂ)‖ ≤ M)
    (p : ℤ × ℤ) (hp : p ≠ 0) :
    (1 + |(p.1 : ℝ)|) * (1 + |(p.2 : ℝ)|) ≤
      eisensteinLatticeBoundConstant z.im M * Complex.normSq (latticeDenominator z p) := by
  let b := (min z.im 1)⁻¹
  let e := z.im⁻¹
  have hb : 0 < b := inv_pos.mpr (lt_min z.im_pos zero_lt_one)
  have he : 0 < e := inv_pos.mpr z.im_pos
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans hM
  obtain ⟨c, d⟩ := p
  let D := latticeDenominator z (c, d)
  have hC : |(c : ℝ)| * z.im ≤ ‖D‖ := by
    have h := Complex.abs_im_le_norm D
    dsimp only [D, latticeDenominator] at h
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_im, Complex.intCast_re,
      zero_mul, add_zero, abs_mul] at h
    change |(c : ℝ)| * |z.im| ≤ ‖D‖ at h
    rw [abs_of_pos z.im_pos] at h
    exact h
  have hc : |(c : ℝ)| ≤ e * ‖D‖ := by
    rw [show e * ‖D‖ = ‖D‖ / z.im by dsimp only [e]; ring]
    exact (le_div_iff₀ z.im_pos).mpr hC
  have hd : |(d : ℝ)| ≤ (1 + e * M) * ‖D‖ := by
    calc
      _ = ‖(d : ℂ)‖ := by rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
      _ = ‖D - (c : ℂ) * z‖ := by congr 1; dsimp [D, latticeDenominator]; ring
      _ ≤ ‖D‖ + ‖(c : ℂ) * z‖ := norm_sub_le _ _
      _ ≤ ‖D‖ + (e * ‖D‖) * ‖(z : ℂ)‖ := by
        rw [norm_mul, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
        gcongr
      _ ≤ ‖D‖ + (e * ‖D‖) * M := by gcongr
      _ = _ := by ring
  have hone (k : ℤ) (hk : k ≠ 0) : (1 : ℝ) ≤ |(k : ℝ)| := by
    have h : 0 < |k| := abs_pos.mpr hk
    exact_mod_cast (show (1 : ℤ) ≤ |k| by omega)
  have hbD : min z.im 1 ≤ ‖D‖ := by
    by_cases hc0 : c = 0
    · have hd0 : d ≠ 0 := fun h => hp (by simp [hc0, h])
      have h : ‖D‖ = |(d : ℝ)| := by simp [D, latticeDenominator, hc0, ← Complex.ofReal_intCast, Real.norm_eq_abs]
      exact (min_le_right _ _).trans ((hone d hd0).trans_eq h.symm)
    · exact (min_le_left _ _).trans ((by nlinarith [mul_le_mul_of_nonneg_right (hone c hc0) z.im_pos.le] :
        z.im ≤ |(c : ℝ)| * z.im).trans hC)
  have hOne : (1 : ℝ) ≤ b * ‖D‖ := by
    rw [show b * ‖D‖ = ‖D‖ / min z.im 1 by dsimp only [b]; ring]
    exact (le_div_iff₀ (lt_min z.im_pos zero_lt_one)).mpr (by simpa only [one_mul] using hbD)
  change (1 + |(c : ℝ)|) * (1 + |(d : ℝ)|) ≤ _ * Complex.normSq D
  rw [Complex.normSq_eq_norm_sq]
  calc
    _ ≤ ((b + e) * ‖D‖) * ((b + (1 + e * M)) * ‖D‖) := by
      refine mul_le_mul ?_ ?_ (by positivity) (by positivity) <;>
        rw [add_mul] <;> apply add_le_add hOne <;> assumption
    _ = _ := by unfold eisensteinLatticeBoundConstant; change _ = (b + e) * (b + (1 + e * M)) * ‖D‖ ^ 2; ring

def eisensteinLatticeMajorant (y M σ : ℝ) (p : ℤ × ℤ) : ℝ :=
  (y * eisensteinLatticeBoundConstant y M) ^ σ * ((1 + |(p.1 : ℝ)|) ^ (-σ) * (1 + |(p.2 : ℝ)|) ^ (-σ))

theorem summable_eisensteinLatticeMajorant (y M : ℝ) {σ : ℝ} (hσ : 1 < σ) :
    Summable (eisensteinLatticeMajorant y M σ) := by
  have hp := summable_int_one_add_abs_rpow hσ
  have hpos (d : ℤ) : 0 ≤ (1 + |(d : ℝ)|) ^ (-σ) := by positivity
  exact (hp.mul_of_nonneg hp hpos hpos).mul_left _

theorem norm_eisensteinLatticeTerm_le (z : ℍ) {M : ℝ} (hM : ‖(z : ℂ)‖ ≤ M)
    {s : ℂ} (hs : 1 < s.re) (p : ℤ × ℤ) :
    ‖eisensteinLatticeTerm z s p‖ ≤ eisensteinLatticeMajorant z.im M s.re p := by
  let C := eisensteinLatticeBoundConstant z.im M
  have hC : 0 < C := eisensteinLatticeBoundConstant_pos z.im_pos ((norm_nonneg _).trans hM)
  have hs₀ : 0 < s.re := by linarith
  change _ ≤ (z.im * C) ^ s.re * _
  by_cases h0 : p = 0
  · subst p
    have hs' : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at hs; linarith
    simp [eisensteinLatticeTerm, latticeDenominator, zero_cpow hs']
    positivity
  · let A := 1 + |(p.1 : ℝ)|
    let B := 1 + |(p.2 : ℝ)|
    let D := Complex.normSq (latticeDenominator z p)
    have hA : 0 < A := by dsimp only [A]; positivity
    have hB : 0 < B := by dsimp only [B]; positivity
    have hCD : A * B ≤ C * D := latticeDenominator_abs_mul_bound z hM p h0
    have hD : 0 < D := pos_of_mul_pos_right ((mul_pos hA hB).trans_le hCD) hC.le
    have hquot : z.im / D ≤ z.im * C / (A * B) := by
      apply (div_le_div_iff₀ hD (mul_pos hA hB)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hCD z.im_pos.le]
    rw [eisensteinLatticeTerm, Complex.norm_cpow_eq_rpow_re_of_pos (div_pos z.im_pos hD)]
    exact (Real.rpow_le_rpow (by positivity) hquot hs₀.le).trans_eq (by
      change (z.im * C / (A * B)) ^ s.re = (z.im * C) ^ s.re * (A ^ (-s.re) * B ^ (-s.re))
      rw [Real.div_rpow (by positivity) (mul_nonneg hA.le hB.le), Real.mul_rpow hA.le hB.le,
        Real.rpow_neg hA.le, Real.rpow_neg hB.le]
      field_simp [Real.rpow_pos_of_pos hA _, Real.rpow_pos_of_pos hB _])

theorem summable_norm_eisensteinLatticeTerm (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : ℤ × ℤ => ‖eisensteinLatticeTerm z s p‖) :=
  (summable_eisensteinLatticeMajorant z.im ‖(z : ℂ)‖ hs).of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_eisensteinLatticeTerm_le z le_rfl hs)

def peterssonPowerProfile (m : ℤ) (l : ℕ) (y : ℝ) : ℂ :=
  ((y : ℂ) ^ l) * Complex.exp (-((2 * Real.pi * (m : ℝ) * y : ℝ) : ℂ))
theorem norm_peterssonPositiveSlash_even (l : ℕ) (m : ℤ) {G : GL (Fin 2) ℝ}
    (hG : 0 < G.val.det) (z : ℍ) :
    ‖peterssonPositiveSlash (2 * l) G (peterssonHolomorphicSeed m) z‖ =
      (z.im ^ l)⁻¹ * ‖cuspPoincareSeed m (peterssonPowerProfile m l) (G • z)‖ := by
  have hI : (G • z).im = G.val.det * z.im / Complex.normSq (UpperHalfPlane.denom G z) := by
    rw [UpperHalfPlane.im_smul_eq_div_normSq]
    change |G.val.det| * z.im / _ = _
    rw [abs_of_pos hG]
  have hRat : G.val.det / Complex.normSq (UpperHalfPlane.denom G z) = (G • z).im / z.im := by
    rw [hI]
    field_simp [z.im_pos.ne']
  have hPow : ‖(((Real.sqrt G.val.det : ℝ) : ℂ) / UpperHalfPlane.denom G z) ^ (2 * l)‖ =
      (z.im ^ l)⁻¹ * (G • z).im ^ l := by
    rw [norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), pow_mul, div_pow,
      Real.sq_sqrt hG.le, ← Complex.normSq_eq_norm_sq, hRat, div_pow, div_eq_mul_inv, mul_comm]
  rw [peterssonPositiveSlash, norm_mul, hPow]
  have hSeed : peterssonHolomorphicSeed m (G • z) =
      Complex.exp (-((2 * Real.pi * (m : ℝ) * (G • z).im : ℝ) : ℂ)) * fourier m ((G • z).re : UnitAddCircle) := rfl
  rw [hSeed]
  unfold cuspPoincareSeed peterssonPowerProfile
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (G • z).im_pos.le]
  ring

theorem peterssonWeightTwoRegularizedSeed_stabilizer (N : ℕ) (ε : ℝ) (m : ℤ)
    (g : peterssonLevelStabilizer N) (z : ℍ) :
    peterssonPositiveSlash 2 (peterssonSL g.val.val) (peterssonWeightTwoRegularizedSeed ε m) z =
      peterssonWeightTwoRegularizedSeed ε m z := by
  have hg := (peterssonGamma0_stabilizer_mem_iff N g.val).mp g.property
  have hC := (gamma0Infinity_mem_iff_lower_left_zero N g.val).mp hg
  have hP := peterssonGamma0_stabilizer_weight (k := 2) (by decide) g.val g.property
  simp only [inv_one, one_mul, mul_one] at hP
  have hP' : ((g.val.val 1 1 : ℤ) : ℂ) ^ (2 : ℕ) = 1 := by
    exact_mod_cast hP
  have hSeed := cuspPoincareSeed_invariant N m
    (fun y : ℝ => ((y ^ ε : ℝ) : ℂ) * Complex.exp (-((2 * Real.pi * (m : ℝ) * y : ℝ) : ℂ)))
    ⟨gamma0PermHom N g.val, hg⟩ z
  change cuspPoincareSeed m _ (g.val.val • z) = _ at hSeed
  have hs (w : ℍ) : cuspPoincareSeed m
      (fun y : ℝ => ((y ^ ε : ℝ) : ℂ) * Complex.exp (-((2 * Real.pi * (m : ℝ) * y : ℝ) : ℂ))) w =
        peterssonWeightTwoRegularizedSeed ε m w := by
    exact mul_assoc _ _ _
  rw [hs, hs] at hSeed
  rw [peterssonPositiveSlash_SL, hC, Int.cast_zero, zero_mul, zero_add, hP', inv_one, one_mul, hSeed]

private theorem peterssonWeightTwoRegularizedSeed_same_coset (N : ℕ) (ε : ℝ) (m : ℤ)
    (g h : CongruenceSubgroup.Gamma0 N)
    (hEq : Quotient.mk (QuotientGroup.rightRel (peterssonLevelStabilizer N)) g = Quotient.mk _ h)
    (z : ℍ) : peterssonPositiveSlash 2 (peterssonSL g.val) (peterssonWeightTwoRegularizedSeed ε m) z =
      peterssonPositiveSlash 2 (peterssonSL h.val) (peterssonWeightTwoRegularizedSeed ε m) z := by
  have hMem : (QuotientGroup.rightRel (peterssonLevelStabilizer N)) g h := Quotient.exact hEq
  rw [QuotientGroup.rightRel_apply] at hMem
  let a : peterssonLevelStabilizer N := ⟨h * g⁻¹, hMem⟩
  have hA : a.val.val * g.val = h.val := by
    change (h.val * g.val⁻¹) * g.val = h.val
    group
  conv_rhs => rw [← hA, peterssonSL_mul, ← peterssonPositiveSlash_mul 2
    (peterssonSL_det a.val.val |>.symm ▸ zero_lt_one) (peterssonSL_det g.val |>.symm ▸ zero_lt_one)]
  have hFix : peterssonPositiveSlash 2 (peterssonSL a.val.val) (peterssonWeightTwoRegularizedSeed ε m) =
      peterssonWeightTwoRegularizedSeed ε m :=
    funext (peterssonWeightTwoRegularizedSeed_stabilizer N ε m a)
  rw [hFix]

private def peterssonRightCosetMul (N : ℕ) (g : CongruenceSubgroup.Gamma0 N) :
    PeterssonInfinityQuotient N → PeterssonInfinityQuotient N :=
  Quotient.map (fun h => h * g) (by
    intro a b h
    simp only [QuotientGroup.rightRel_apply, dyadicClosureGlobalMulInvRev, mul_assoc, mul_inv_cancel_left] at h ⊢
    exact h)

private def peterssonRightCosetMulEquiv (N : ℕ) (g : CongruenceSubgroup.Gamma0 N) :
    PeterssonInfinityQuotient N ≃ PeterssonInfinityQuotient N where
  toFun := peterssonRightCosetMul N g
  invFun := peterssonRightCosetMul N g⁻¹
  left_inv i := Quotient.inductionOn i (fun h => by
    change Quotient.mk _ ((h * g) * g⁻¹) = Quotient.mk _ h
    rw [mul_assoc, mul_inv_cancel, mul_one])
  right_inv i := Quotient.inductionOn i (fun h => by
    change Quotient.mk _ ((h * g⁻¹) * g) = Quotient.mk _ h
    rw [mul_assoc, inv_mul_cancel, mul_one])

set_option maxHeartbeats 1200000 in
 
 
theorem peterssonWeightTwoRegularizedSeries_slash (N : ℕ) (m : ℤ) (ε : ℝ)
    (g : CongruenceSubgroup.Gamma0 N) (z : ℍ) :
    peterssonPositiveSlash 2 (peterssonSL g.val) (peterssonWeightTwoRegularizedSeries N m ε) z =
      peterssonWeightTwoRegularizedSeries N m ε z := by
  let e := peterssonOrientedInfinityEquiv N
  let ψ := (e.trans (peterssonRightCosetMulEquiv N g)).trans e.symm
  let F (p : EisensteinOrientedPrimitiveRow N) (w : ℍ) :=
    peterssonPositiveSlash 2 (peterssonSL (orientedPrimitiveRowRepresentative N p).val)
      (peterssonWeightTwoRegularizedSeed ε m) w
  let A := (((Real.sqrt (peterssonSL g.val).val.det : ℝ) : ℂ) / UpperHalfPlane.denom (peterssonSL g.val) z) ^ 2
  change A * (∑' p, F p (peterssonSL g.val • z)) = ∑' p, F p z
  rw [← tsum_mul_left, ← ψ.tsum_eq (fun p => F p z)]
  apply tsum_congr
  intro p
  let h := orientedPrimitiveRowRepresentative N p
  let h' := orientedPrimitiveRowRepresentative N (ψ p)
  change peterssonPositiveSlash 2 (peterssonSL g.val) (peterssonPositiveSlash 2 (peterssonSL h.val)
    (peterssonWeightTwoRegularizedSeed ε m)) z = peterssonPositiveSlash 2 (peterssonSL h'.val)
    (peterssonWeightTwoRegularizedSeed ε m) z
  rw [peterssonPositiveSlash_mul 2 (peterssonSL_det h.val |>.symm ▸ zero_lt_one)
    (peterssonSL_det g.val |>.symm ▸ zero_lt_one), ← peterssonSL_mul]
  apply peterssonWeightTwoRegularizedSeed_same_coset N ε m (h * g) h' _ z
  have h₀ : e (ψ p) = peterssonRightCosetMulEquiv N g (e p) := by simp [ψ]
  have h₁ : e p = Quotient.mk _ h := peterssonOrientedInfinityEquiv_apply N p
  have h₂ : e (ψ p) = Quotient.mk _ h' := peterssonOrientedInfinityEquiv_apply N (ψ p)
  exact (h₀.trans (congrArg (peterssonRightCosetMulEquiv N g) h₁)).symm.trans h₂

end
end Goldbach.Dyadic2k.HighModulus.R10Petersson
end

/- Source module R11OrthoChartKernel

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
set_option maxHeartbeats 1000000 in
 

 
theorem peterssonGeneralCuspSeed_eq_kernel {N c : ℕ} (hN : 0 < N) (hc : 0 < c)
    (A : SL(2, ℤ)) (hcA : A 1 0 = (c : ℤ)) (ε : ℝ) (m : ℤ) {x y : ℝ} (hy : 0 < y) :
    let z := horocyclePoint ((N : ℝ) * x) ((N : ℝ) * y) (mul_pos (by exact_mod_cast hN) hy)
    let q := (c : ℝ) * Real.sqrt N
    let u := x + (A 1 1 : ℝ) / ((c * N : ℕ) : ℝ)
    (N : ℂ) * peterssonPositiveSlash 2 (peterssonSL A) (peterssonWeightTwoRegularizedSeed ε m) z =
      cuspPhase m ((A 0 0 : ℝ) / c) * peterssonWeightTwoRegularizedKernel ε q m y u := by
  intro z q u
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hcA' : A 1 0 ≠ 0 := hcA ▸ (by exact_mod_cast hc.ne')
  let U : ℂ := (u : ℂ) + (y : ℂ) * Complex.I
  have hQ : (q : ℂ) ^ 2 = (c : ℂ) ^ 2 * (N : ℂ) := by
    rw [← Complex.ofReal_pow]
    change (↑(((c : ℝ) * Real.sqrt N) ^ 2) : ℂ) = _
    rw [mul_pow, Real.sq_sqrt hN'.le, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_natCast]
  have hz : (z : ℂ) = (N : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp [z, horocyclePoint, Complex.mul_re, Complex.mul_im]
  have hCoord : (z : ℂ) + (A 1 1 : ℂ) / c = (N : ℂ) * U := by
    rw [hz]
    dsimp only [U, u]
    push_cast
    field_simp [hNc, hcC]
    ring
  have hMob := coe_sl_smul_eq_shifted_inverse A z hcA'
  rw [hcA, Int.cast_natCast, hCoord] at hMob
  have hMob' : ((A • z : ℍ) : ℂ) = (A 0 0 : ℂ) / c - ((q : ℂ) ^ 2 * U)⁻¹ := by
    rw [hMob, hQ, mul_assoc]
  have hHeight : (A • z : ℍ).im = peterssonRowHeight q y u := by
    have he := (sl_smul_cusp_coordinates A z hcA').2
    change (A • z : ℍ).im = (N : ℝ) * y /
      ((A 1 0 : ℝ) ^ 2 * (((N : ℝ) * x + (A 1 1 : ℝ) / (A 1 0 : ℝ)) ^ 2 + ((N : ℝ) * y) ^ 2)) at he
    rw [he, hcA, Int.cast_natCast]
    have hArg : (N : ℝ) * x + (A 1 1 : ℝ) / c = (N : ℝ) * u := by
      dsimp only [u]
      push_cast
      field_simp [hN'.ne', hc'.ne']
    have hQr : q ^ 2 = (c : ℝ) ^ 2 * N := by dsimp only [q]; rw [mul_pow, Real.sq_sqrt hN'.le]
    rw [hArg, peterssonRowHeight, hQr]
    have hU : 0 < u ^ 2 + y ^ 2 := by positivity
    field_simp [hN'.ne', hc'.ne', hU.ne']
  have hDen : (c : ℂ) * z + (A 1 1 : ℂ) = ((c : ℂ) * N) * U := by
    calc
      _ = (c : ℂ) * ((z : ℂ) + (A 1 1 : ℂ) / c) := by field_simp [hcC]
      _ = _ := by rw [hCoord]; ring
  have hPref : (N : ℂ) * ((((c : ℂ) * z + (A 1 1 : ℂ)) ^ 2)⁻¹) = (((q : ℂ) * U) ^ 2)⁻¹ := by
    rw [hDen, mul_pow, mul_pow, mul_pow, hQ]
    simp only [mul_inv]
    have hnInv : (N : ℂ) * ((N : ℂ) ^ 2)⁻¹ = (N : ℂ)⁻¹ := by field_simp [hNc]
    linear_combination (((c : ℂ) ^ 2)⁻¹ * (U ^ 2)⁻¹) * hnInv
  have hExp : peterssonHolomorphicSeed m (A • z) = cuspPhase m ((A 0 0 : ℝ) / c) *
      Complex.exp (-(((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) / ((q : ℂ) ^ 2 * U)) := by
    rw [peterssonHolomorphicSeed_eq_exp, hMob', cuspPhase, ← Complex.exp_add]
    congr 1
    push_cast
    simp only [div_eq_mul_inv]
    ring
  rw [peterssonPositiveSlash_SL, peterssonWeightTwoRegularizedSeed, hcA, Int.cast_natCast, hHeight, hExp]
  change _ = _ * (((peterssonRowHeight q y u ^ ε : ℝ) : ℂ) *
    ((((q : ℂ) * U) ^ 2)⁻¹ * Complex.exp (-(((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) / ((q : ℂ) ^ 2 * U))))
  linear_combination (((peterssonRowHeight q y u ^ ε : ℝ) : ℂ) * cuspPhase m ((A 0 0 : ℝ) / c) *
    Complex.exp (-(((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) / ((q : ℂ) ^ 2 * U))) * hPref

end
end Goldbach.Dyadic2k.HighModulus.R10Petersson
end

/- Source module R11OrthoTwoFiber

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

def peterssonWeightTwoRegularizedFiber {r s c : ℕ} [NeZero (s * c)]
    (cell : (ZMod (s * c))ˣ → CrossCuspCell r s c) (b m : ℤ) (ε y x : ℝ) : ℂ :=
  ∑ u, cuspPhase m (((cell u).top : ℝ) / (s * c : ℕ)) *
    ∑' l : ℤ, peterssonWeightTwoRegularizedKernel ε (Real.sqrt r * (s * c : ℕ)) m y
      (x + ((((b : ℝ) + ((cell u).bottom : ℝ) / (s * c : ℕ)) / r) + (l : ℝ)))

def peterssonWeightTwoRegularizedFibers {r s : ℕ} (hs : 0 < s) (hrs : r.Coprime s)
    {b d : ℤ} (hBez : (r : ℤ) * d - (s : ℤ) * b = 1) (m : ℤ) (ε y x : ℝ) : ℂ :=
  ∑' c : CrossCuspModulus r,
    letI : NeZero (s * c.val) := ⟨(Nat.mul_pos hs c.property.1).ne'⟩
    peterssonWeightTwoRegularizedFiber (crossCuspCanonicalCell hs hrs hBez c) b m ε y x

private theorem peterssonWeightTwoRegularizedFiber_integrable_norm_le {r s c : ℕ} [NeZero (s * c)]
    {b m : ℤ} (cell : (ZMod (s * c))ˣ → CrossCuspCell r s c) {ε y : ℝ}
    (hK : Integrable (peterssonWeightTwoRegularizedKernel ε (Real.sqrt r * (s * c : ℕ)) m y)) :
    IntegrableOn (peterssonWeightTwoRegularizedFiber cell b m ε y) (Ico (0 : ℝ) 1) volume ∧
      (∫ x in Ico (0 : ℝ) 1, ‖peterssonWeightTwoRegularizedFiber cell b m ε y x‖) ≤
        ((s * c : ℕ) : ℝ) * ∫ x : ℝ, ‖peterssonWeightTwoRegularizedKernel ε (Real.sqrt r * (s * c : ℕ)) m y x‖ := by
  let K := peterssonWeightTwoRegularizedKernel ε (Real.sqrt r * (s * c : ℕ)) m y
  let shift (u : (ZMod (s * c))ˣ) := ((b : ℝ) + ((cell u).bottom : ℝ) / (s * c : ℕ)) / r
  let T (u : (ZMod (s * c))ˣ) (x : ℝ) := cuspPhase m (((cell u).top : ℝ) / (s * c : ℕ)) *
    ∑' l : ℤ, K (x + (shift u + (l : ℝ)))
  have hI (u : (ZMod (s * c))ˣ) : IntegrableOn (T u) (Ico (0 : ℝ) 1) volume :=
    (integrable_periodized_shift K hK (shift u)).const_mul _
  have hNorm (u : (ZMod (s * c))ˣ) :
      (∫ x in Ico (0 : ℝ) 1, ‖T u x‖) ≤ ∫ x : ℝ, ‖K x‖ := by
    simpa only [T, norm_mul, cuspPhase_norm, one_mul] using
      (periodized_shift_integrable_integral_norm K hK (shift u)).2.2
  have hFiber : IntegrableOn (peterssonWeightTwoRegularizedFiber cell b m ε y) (Ico (0 : ℝ) 1) volume :=
    integrable_finsetSum Finset.univ (fun u _ => hI u)
  refine ⟨hFiber, ?_⟩
  have hFin : IntegrableOn (fun x : ℝ => ∑ u, ‖T u x‖) (Ico (0 : ℝ) 1) volume :=
    integrable_finsetSum Finset.univ (fun u _ => (hI u).norm)
  calc
    _ ≤ ∫ x in Ico (0 : ℝ) 1, ∑ u, ‖T u x‖ :=
      integral_mono hFiber.norm hFin (fun x => norm_sum_le _ _)
    _ = ∑ u, ∫ x in Ico (0 : ℝ) 1, ‖T u x‖ := integral_finsetSum _ (fun u _ => (hI u).norm)
    _ ≤ ∑ _u : (ZMod (s * c))ˣ, ∫ x : ℝ, ‖K x‖ := Finset.sum_le_sum (fun u _ => hNorm u)
    _ = ((s * c).totient : ℝ) * ∫ x : ℝ, ‖K x‖ := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
    _ ≤ ((s * c : ℕ) : ℝ) * ∫ x : ℝ, ‖K x‖ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le (s * c))
        (integral_nonneg fun x => norm_nonneg (K x))

private theorem peterssonWeightTwoRegularizedModulus_mass_le {r s c : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hc : 0 < c) {ε : ℝ} (hε : 0 ≤ ε) :
    ((s * c : ℕ) : ℝ) * (Real.sqrt r * (s * c : ℕ)) ^ (-(2 + 2 * ε)) ≤
      (c : ℝ) ^ (-(1 + 2 * ε)) := by
  let q := Real.sqrt r * (s * c : ℕ)
  have hRoot : 1 ≤ Real.sqrt (r : ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ r by exact_mod_cast hr)
  have hscq : ((s * c : ℕ) : ℝ) ≤ q := by
    simpa only [q, one_mul] using mul_le_mul_of_nonneg_right hRoot (show 0 ≤ ((s * c : ℕ) : ℝ) by positivity)
  have hcs : (c : ℝ) ≤ ((s * c : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ s by exact_mod_cast hs)
      (show 0 ≤ ((c : ℕ) : ℝ) by positivity)
  have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
  have hq : 0 < q := hc'.trans_le (hcs.trans hscq)
  change _ * q ^ (-(2 + 2 * ε)) ≤ _
  calc
    _ ≤ q * q ^ (-(2 + 2 * ε)) := mul_le_mul_of_nonneg_right hscq (Real.rpow_nonneg hq.le _)
    _ = q ^ (1 : ℝ) * q ^ (-(2 + 2 * ε)) := by rw [Real.rpow_one]
    _ = q ^ (-(1 + 2 * ε)) := by
      rw [← Real.rpow_add hq]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos hc' (hcs.trans hscq) (by linarith)

set_option maxHeartbeats 1300000 in
 
 
theorem integral_peterssonWeightTwoRegularizedFibers {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r.Coprime s) {b d : ℤ} (hBez : (r : ℤ) * d - (s : ℤ) * b = 1)
    {m : ℤ} (hm : 0 < m) (n : ℤ) {ε y : ℝ} (hy : 0 < y) (hε : ε ∈ Ioc (0 : ℝ) 1) :
    let q (c : CrossCuspModulus r) := Real.sqrt r * (s * c.val : ℕ)
    (∫ x in Ico (0 : ℝ) 1, peterssonWeightTwoRegularizedFibers hs hrs hBez m ε y x * cuspPhase (-n) x) =
      ∑' c : CrossCuspModulus r, crossCuspHeightArithmetic hs hrs m n c *
        ∫ x : ℝ, peterssonWeightTwoRegularizedKernel ε (q c) m y x * cuspPhase (-n) x := by
  let q (c : CrossCuspModulus r) := Real.sqrt r * (s * c.val : ℕ)
  let K (c : CrossCuspModulus r) := peterssonWeightTwoRegularizedKernel ε (q c) m y
  let U (c : CrossCuspModulus r) : ℝ → ℂ :=
    letI : NeZero (s * c.val) := ⟨(Nat.mul_pos hs c.property.1).ne'⟩
    peterssonWeightTwoRegularizedFiber (crossCuspCanonicalCell hs hrs hBez c) b m ε y
  let F (c : CrossCuspModulus r) (x : ℝ) := U c x * cuspPhase (-n) x
  let B := max 1 y⁻¹ * ∫ x : ℝ, ‖(((y : ℂ) + (x : ℂ) * I) ^ 2)⁻¹‖
  let D := Ico (0 : ℝ) 1
  have hq (c : CrossCuspModulus r) : 1 ≤ q c := by
    have hR : 1 ≤ Real.sqrt (r : ℝ) := by
      simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ r by exact_mod_cast hr)
    exact one_le_mul_of_one_le_of_one_le hR (by exact_mod_cast (Nat.mul_pos hs c.property.1))
  have hm' : 0 ≤ (m : ℝ) := by exact_mod_cast hm.le
  have hK (c : CrossCuspModulus r) : Integrable (K c) :=
    integrable_peterssonWeightTwoRegularizedKernel (hq c) hm' hy ⟨hε.1.le, hε.2⟩
  have hB : 0 ≤ B := mul_nonneg (zero_le_one.trans (le_max_left _ _)) (integral_nonneg fun _ => norm_nonneg _)
  have hBounds (c : CrossCuspModulus r) : IntegrableOn (U c) D volume ∧
      (∫ x in D, ‖U c x‖) ≤ (c.val : ℝ) ^ (-(1 + 2 * ε)) * B := by
    let : NeZero (s * c.val) := ⟨(Nat.mul_pos hs c.property.1).ne'⟩
    obtain ⟨hI, hJ⟩ := peterssonWeightTwoRegularizedFiber_integrable_norm_le
      (b := b) (crossCuspCanonicalCell hs hrs hBez c) (hK c)
    refine ⟨hI, hJ.trans ?_⟩
    have hKernel : (∫ x : ℝ, ‖K c x‖) ≤ (q c) ^ (-(2 + 2 * ε)) * B := by
      unfold B
      rw [← mul_assoc, mul_comm ((q c) ^ (-(2 + 2 * ε))), ← integral_const_mul]
      exact integral_mono (hK c).norm ((integrable_peterssonLinePower (by decide : 2 ≤ 2) hy).norm.const_mul _)
        (norm_peterssonWeightTwoRegularizedKernel_le_decay (hq c) hm' hy ⟨hε.1.le, hε.2⟩)
    change ((s * c.val : ℕ) : ℝ) * (∫ x : ℝ, ‖K c x‖) ≤ _
    calc
      _ ≤ ((s * c.val : ℕ) : ℝ) * ((q c) ^ (-(2 + 2 * ε)) * B) :=
        mul_le_mul_of_nonneg_left hKernel (by positivity)
      _ = (((s * c.val : ℕ) : ℝ) * (q c) ^ (-(2 + 2 * ε))) * B := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (peterssonWeightTwoRegularizedModulus_mass_le hr hs c.property.1 hε.1.le) hB
  have hPhase : Continuous (cuspPhase (-n)) := by unfold cuspPhase; fun_prop
  have hInt (c : CrossCuspModulus r) : IntegrableOn (F c) D volume := by
    simpa only [IntegrableOn, F, mul_comm (cuspPhase (-n) _)] using (hBounds c).1.bdd_mul
      (c := 1) hPhase.aestronglyMeasurable (Eventually.of_forall fun x => (cuspPhase_norm (-n) x).le)
  have hSum : Summable (fun c : CrossCuspModulus r => ∫ x in D, ‖F c x‖) := by
    refine Summable.of_nonneg_of_le (fun c => integral_nonneg fun x => norm_nonneg (F c x)) (fun c => ?_)
      (((Real.summable_nat_rpow.mpr (show -(1 + 2 * ε) < -1 by linarith [hε.1])).comp_injective
        Subtype.val_injective).mul_right B)
    simpa only [F, norm_mul, cuspPhase_norm, mul_one, Function.comp_apply] using (hBounds c).2
  change (∫ x in D, (∑' c : CrossCuspModulus r, U c x) * cuspPhase (-n) x) = _
  simp_rw [← tsum_mul_right]
  rw [← integral_tsum_of_summable_integral_norm hInt hSum]
  apply tsum_congr
  intro c
  let : NeZero (s * c.val) := ⟨(Nat.mul_pos hs c.property.1).ne'⟩
  have h := integral_crossCuspKernelFiber hr (hrs.mul_right c.property.2) hBez
    (crossCuspCanonicalCell hs hrs hBez c) (crossCuspCanonicalCell_label hs hrs hBez c) m n (hK c)
  exact h.trans (congrArg (· * _) (petersson_kloosterman_crossCuspHeightArithmetic hs hrs m n c))

end
end Goldbach.Dyadic2k.HighModulus.R10Petersson
end

