import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part040


/- Source module R11SpecCosets

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Set Complex MeasureTheory Filter
open scoped SchwartzMap UpperHalfPlane MatrixGroups
open BilateralLocal.Petersson R10Petersson
noncomputable section

def r11SpecW {r s : ℕ} (hr : 0 < r) {b d : ℤ} (hBez : (r:ℤ)*d - (s:ℤ)*b = 1) :=
  dyadicAtkinLehnerGL (r := (r : ℤ)) (s := (s : ℤ)) (a := 1) (b := b) (c := 1) (d := d)
    (by exact_mod_cast hr.ne') (by simpa using hBez)

def r11SpecAtCell {r s c : ℕ} (hr : 0 < r) {b d : ℤ} (hBez : (r:ℤ)*d - (s:ℤ)*b = 1)
    (m : ℤ) (V : ℝ → ℂ) (z : ℍ) (P : CrossCuspCell r s c) :=
  cuspPoincareSeed m V ((P.toSL * (cuspOneOverMatrix (s:ℤ))⁻¹) • (r11SpecW hr hBez • z))

theorem r11_spec_at_cell {r s c : ℕ} (P : CrossCuspCell r s c)
    (hr : 0 < r) (hsc : 0 < s*c) {b d : ℤ} (hBez : (r:ℤ)*d - (s:ℤ)*b = 1)
    (m : ℤ) (V : ℝ → ℂ) {x y : ℝ} (hy : 0 < y) (j : ℤ) :
    r11SpecAtCell hr hBez m V (horocyclePoint x y hy) (P.translate 0 j) =
      cuspPhase m ((P.top : ℝ) / (s * c : ℕ)) *
        realCuspPoincareKernel (Real.sqrt r * (s*c:ℕ)) m V y
          (x + ((((b : ℝ) + (P.bottom : ℝ) / (s*c:ℕ)) / r) + (j:ℝ))) := by
  unfold r11SpecAtCell r11SpecW
  rw [(P.translate 0 j).seed_normalized hsc hr hBez m V hy]
  simp only [CrossCuspCell.translate,zero_mul,add_zero,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  congr 2
  have hq : ((s * c : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hsc.ne'
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp
  ring

def r11SpecAtIndex {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (hrs : r.Coprime s)
    {b d : ℤ} (hBez : (r:ℤ)*d - (s:ℤ)*b = 1) (m : ℤ) (V : ℝ → ℂ) (z : ℍ)
    (i : CrossCuspDoubleCosets r s) :=
  r11SpecAtCell hr hBez m V z ((crossCuspCanonicalCell hs hrs hBez i.1 i.2.1).translate 0 i.2.2)

theorem r11_spec_reindex {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (hrs : r.Coprime s)
    {b d : ℤ} (hBez : (r:ℤ)*d - (s:ℤ)*b = 1)
    (m : ℤ) (V : ℝ → ℂ) {x y : ℝ} (hy : 0 < y)
    {A : Type} (e : CrossCuspDoubleCosets r s ≃ A) (F : A → ℂ)
    (hF : Summable (fun a => ‖F a‖))
    (hEq : ∀ i, F (e i) = r11SpecAtIndex hr hs hrs hBez m V (horocyclePoint x y hy) i) :
    (∑' a, F a) = r11SpecFibers hs hrs hBez m V y x := by
  have habs : Summable (fun j => ‖F (e j)‖) := hF.comp_injective e.injective
  have hsub (c : CrossCuspModulus r) : Summable (fun j : (ZMod (s * c.val))ˣ × ℤ => ‖F (e ⟨c, j⟩)‖) :=
    habs.comp_injective (fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  rw [← e.tsum_eq F, habs.of_norm.tsum_sigma' fun c => (hsub c).of_norm]
  unfold r11SpecFibers
  apply tsum_congr
  intro c
  let : NeZero (s*c.val) := ⟨(Nat.mul_pos hs c.property.1).ne'⟩
  rw [(hsub c).of_norm.tsum_prod',tsum_fintype,r11SpecFiber]
  · apply Finset.sum_congr rfl
    intro u _
    rw [← tsum_mul_left]
    apply tsum_congr
    intro j
    rw [hEq]
    exact r11_spec_at_cell (crossCuspCanonicalCell hs hrs hBez c u) hr
      (Nat.mul_pos hs c.property.1) hBez m V hy j
  · intro u
    exact ((hsub c).comp_injective (Prod.mk_right_injective u)).of_norm

theorem r11_spec_atkin {r s : ℕ} (hr : 1 < r) (hs : 0 < s) (hrs : r.Coprime s)
    {b d : ℤ} (hBez : (r:ℤ)*d - (s:ℤ)*b = 1)
    (m : ℤ) {V : ℝ → ℂ} (hV : R11QuadProfile V) {x y : ℝ} (hy : 0 < y) :
    r11SpecSeries (r*s) m V (r11SpecW (Nat.zero_lt_of_lt hr) hBez • horocyclePoint x y hy) =
      r11SpecFibers hs hrs hBez m V y x := by
  let hr' := Nat.zero_lt_of_lt hr
  let z := r11SpecW hr' hBez • horocyclePoint x y hy
  let e := (crossCuspDoubleCosetsEquiv hr' hs hrs hBez).trans (crossPoincareRowEquiv hr hs).symm
  refine r11_spec_reindex hr' hs hrs hBez m V hy e _ (r11_spec_summable (r*s) m hV z) ?_
  intro i
  let P := (crossCuspCanonicalCell hs hrs hBez i.1 i.2.1).translate 0 i.2.2
  let G := (orientedPrimitiveRowRepresentative (r*s) (e i)).val
  let g := P.toSL * (cuspOneOverMatrix (s:ℤ))⁻¹
  change cuspPoincareSeed m V (G • z) = cuspPoincareSeed m V (g • z)
  rcases P.rowRepresentative_bottom_choices hr hs (Nat.mul_pos hs i.1.property.1) with h|h
  · exact cuspPoincareSeed_eq_of_same_bottom_row G g (congrArg Prod.fst h) (congrArg Prod.snd h) m V z
  · rw [← cuspPoincareSeed_neg_SL g]
    exact cuspPoincareSeed_eq_of_same_bottom_row G (-g) (congrArg Prod.fst h) (congrArg Prod.snd h) m V z

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11SpecInfinity

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Set Complex MeasureTheory Filter
open scoped SchwartzMap UpperHalfPlane MatrixGroups
open BilateralLocal.Petersson R10Petersson
noncomputable section

private def r11PositiveRows (N : ℕ) : EisensteinPrimitiveRow N ≃ CrossPoincareRow 1 N where
  toFun p := ⟨p.val, p.property.1, p.property.2.1, by
    simpa only [Nat.cast_one, one_mul] using dvd_sub p.property.2.1 (dvd_mul_right (N : ℤ) p.val.2), p.property.2.2⟩
  invFun p := ⟨p.val, p.property.1, p.property.2.1, p.property.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem r11_spec_W_one (N : ℕ) :
    r11SpecW (r:=1) (s:=N) (b:=0) (d:=1) zero_lt_one (by norm_num) =
      peterssonSL (cuspOneOverMatrix (N:ℤ)) := by
  have hM : dyadicAtkinLehnerMatrix 1 (N : ℤ) 1 0 1 1 = (cuspOneOverMatrix (N : ℤ)).val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [dyadicAtkinLehnerMatrix, cuspOneOverMatrix]
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  exact congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ => (A i j : ℝ)) hM

theorem r11_spec_infinity {N : ℕ} (hN : 0 < N)
    (m : ℤ) {V : ℝ → ℂ} (hV : R11QuadProfile V) {x y : ℝ} (hy : 0 < y) :
    r11SpecSeries N m V (horocyclePoint x y hy) =
      cuspPoincareSeed m V (horocyclePoint x y hy) +
      r11SpecFibers hN (Nat.coprime_one_left N) (b:=0) (d:=1) (by norm_num) m V y x := by
  let z := horocyclePoint x y hy
  let hBez : (1 : ℤ) * 1 - (N : ℤ) * 0 = 1 := by norm_num
  let e := (crossCuspDoubleCosetsEquiv zero_lt_one hN (Nat.coprime_one_left N) hBez).trans
    (r11PositiveRows N).symm
  let R (p : EisensteinOrientedPrimitiveRow N) := cuspPoincareSeed m V (r11SpecPoint N p z)
  have hR : Summable (fun p => ‖R p‖) := r11_spec_summable N m hV z
  let E := orientedPrimitiveRowOptionEquiv N
  have hRsome : Summable (fun p : EisensteinPrimitiveRow N => ‖R (E (some p))‖) :=
    hR.comp_injective (E.injective.comp (Option.some_injective _))
  have hId : R (E none) = cuspPoincareSeed m V z := by
    have hRep : (orientedPrimitiveRowRepresentative N (E none)).val = (1 : SL(2, ℤ)) := by
      change (normalizedCuspRepresentative N (E.symm (E none))).val = _
      rw [Equiv.symm_apply_apply]
      rfl
    dsimp only [R,r11SpecPoint]
    rw [hRep,one_smul]
  change (∑' p, R p) = _
  rw [← E.tsum_eq R,tsum_option_split _ hRsome.of_norm,hId]
  congr 1
  refine r11_spec_reindex zero_lt_one hN (Nat.coprime_one_left N) hBez m V hy e _ hRsome ?_
  intro i
  let P := (crossCuspCanonicalCell hN (Nat.coprime_one_left N) hBez i.1 i.2.1).translate 0 i.2.2
  let g := (orientedPrimitiveRowRepresentative N (E (some (e i)))).val
  have hv : (g 1 0,g 1 1) = (P.toSL 1 0,P.toSL 1 1) := by
    rw [show (g 1 0,g 1 1) = (E (some (e i))).val from orientedPrimitiveRowRepresentative_bottom N _]
    rfl
  change cuspPoincareSeed m V (g • z) = r11SpecAtCell zero_lt_one hBez m V z P
  unfold r11SpecAtCell
  rw [r11_spec_W_one,show peterssonSL (cuspOneOverMatrix (N:ℤ)) • z =
    (cuspOneOverMatrix (N:ℤ)) • z from oldform_realGL_SL _ _,← mul_smul,inv_mul_cancel_right]
  exact cuspPoincareSeed_eq_of_same_bottom_row g P.toSL (congrArg Prod.fst hv) (congrArg Prod.snd hv) m V z

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11SpecQuotient

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Set Complex MeasureTheory Filter
open scoped SchwartzMap UpperHalfPlane MatrixGroups
open BilateralLocal.Petersson R10Petersson
noncomputable section

private theorem seed_eq_normalizedRepresentative (N : ℕ) (m : ℤ) (V : ℝ → ℂ)
    (r : Option (EisensteinPrimitiveRow N)) (z : ℍ) :
    cuspPoincareSeed m V (rightCosetRep (gamma0Infinity N) (normalizedCuspClass N r) • z) =
      cuspPoincareSeed m V ((normalizedCuspRepresentative N r).val • z) := by
  let L := gamma0Infinity N
  let q := normalizedCuspClass N r
  let a := rightCosetRep L q
  let b := gamma0PermHom N (normalizedCuspRepresentative N r)
  have hab : Quotient.mk (QuotientGroup.rightRel L) a = Quotient.mk (QuotientGroup.rightRel L) b :=
    Quotient.out_eq q
  let h : L := ⟨b * a⁻¹, QuotientGroup.rightRel_apply.mp (Quotient.exact hab)⟩
  have hh : (h : Gamma0Perm N) * a = b := by
    change (b * a⁻¹) * a = b
    group
  change cuspPoincareSeed m V (a • z) = cuspPoincareSeed m V (b • z)
  rw [← hh, mul_smul]
  exact (cuspPoincareSeed_invariant N m V h (a • z)).symm

theorem cuspPoincareSeries_eq_normalizedRepresentative_tsum (N : ℕ) (m : ℤ) (V : ℝ → ℂ) (z : ℍ) :
    cuspPoincareSeries N m V z = ∑' r : Option (EisensteinPrimitiveRow N),
      cuspPoincareSeed m V ((normalizedCuspRepresentative N r).val • z) := by
  let G (q : Quotient (QuotientGroup.rightRel (gamma0Infinity N))) :=
    cuspPoincareSeed m V (rightCosetRep (gamma0Infinity N) q • z)
  let e := normalizedCuspClassEquiv N
  calc
    _ = ∑' r, G (e r) := (e.tsum_eq G).symm
    _ = _ := tsum_congr fun r => seed_eq_normalizedRepresentative N m V r z

theorem r11_spec_quotient (N : ℕ) (m : ℤ) (V : ℝ → ℂ) (z : ℍ) :
    cuspPoincareSeries N m V z = r11SpecSeries N m V z := by
  unfold r11SpecSeries r11SpecPoint
  rw [← (orientedPrimitiveRowOptionEquiv N).tsum_eq]
  simp only [orientedPrimitiveRowRepresentative, Equiv.symm_apply_apply]
  exact cuspPoincareSeries_eq_normalizedRepresentative_tsum N m V z

theorem r11_spec_one (N : ℕ) {b d : ℤ} (hBez : (1:ℤ)*d - (N:ℤ)*b = 1)
    (m : ℤ) (V : ℝ → ℂ) (z : ℍ) :
    cuspPoincareSeries N m V (r11SpecW (r:=1) zero_lt_one hBez • z) =
      cuspPoincareSeries N m V z := by
  have hd : (1:ℤ)*1*d-(N:ℤ)*b*1 = 1 := by simpa using hBez
  let g : SL(2,ℤ) := ⟨dyadicAtkinLehnerMatrix 1 N 1 b 1 d,det_dyadicAtkinLehnerMatrix hd⟩
  have hg : g ∈ CongruenceSubgroup.Gamma0 N := by
    apply CongruenceSubgroup.Gamma0_mem.mpr
    simp [g,dyadicAtkinLehnerMatrix]
  have hw : r11SpecW (r:=1) zero_lt_one hBez • z = g • z := oldform_realGL_SL g z
  rw [hw]
  exact R9MS.poincare_series_invariant _ _ (cuspPoincareSeed_invariant N m V)
    (gamma0PermHom N ⟨g,hg⟩) z

theorem r11_spec_raw_quotient (P : 𝓢(ℂ,ℂ)) (hp : IsKuzRadial (P : ℂ → ℂ))
    (ε m : ℤ) {y : ℝ} (hy : 0 < y) (N : ℕ) (z : ℍ) :
    (∑' i, ∫ X in Ico (0:ℝ) 1,
      r11SpecRaw (r11SpecKernel P ε) (rightCosetRep (gamma0Infinity N) i • z) y X *
        cuspPhase m X) =
    cuspPoincareSeries N m (r11SpecProfile P ε m y) z := by
  unfold cuspPoincareSeries
  apply tsum_congr
  intro i
  rw [r11_spec_inner P hp ε m _ hy,r11_spec_seed P hp ε m hy]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11SpecFourier

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Set Complex MeasureTheory Filter
open scoped SchwartzMap UpperHalfPlane MatrixGroups
open BilateralLocal.Petersson R10Petersson
noncomputable section

theorem r11_spec_arithmetic {r s : ℕ} (hs : 0 < s) (hrs : r.Coprime s)
    (m n : ℤ) (c : CrossCuspModulus r) [NeZero (s*c.val)] :
    kloostermanSum (s*c.val)
      ((↑(ZMod.unitOfCoprime r (hrs.mul_right c.property.2))⁻¹ : ZMod (s*c.val)) * m) n =
      crossCuspHeightArithmetic hs hrs m n c := by
  unfold crossCuspHeightArithmetic
  rw [← kloostermanSum_transfer_unit,kloostermanSum_swap_args]

theorem r11_spec_modulus_pos {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (c : CrossCuspModulus r) : 0 < r9Modulus s c :=
  mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast hr)) (by exact_mod_cast Nat.mul_pos hs c.property.1)

set_option maxHeartbeats 500000 in
theorem r11_spec_fourier {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (hrs : r.Coprime s)
    {b d : ℤ} (hBez : (r:ℤ)*d - (s:ℤ)*b = 1)
    (m n : ℤ) {V : ℝ → ℂ} (hV : R11QuadProfile V) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun x => r11SpecFibers hs hrs hBez m V y x * cuspPhase (-n) x) (Ico (0:ℝ) 1) ∧
    HasSum (fun c : CrossCuspModulus r => crossCuspHeightArithmetic hs hrs m n c *
      ∫ x : ℝ, realCuspPoincareKernel (r9Modulus s c) m V y x * cuspPhase (-n) x)
      (∫ x in Ico (0:ℝ) 1, r11SpecFibers hs hrs hBez m V y x * cuspPhase (-n) x) := by
  obtain ⟨B,hB,hbound⟩ := r11_spec_line m hV hy
  let U (c : CrossCuspModulus r) : ℝ → ℂ :=
    letI : NeZero (s * c.val) := ⟨(Nat.mul_pos hs c.property.1).ne'⟩
    r11SpecFiber (crossCuspCanonicalCell hs hrs hBez c) b m V y
  let F (c : CrossCuspModulus r) (x : ℝ) := U c x * cuspPhase (-n) x
  let D := Ico (0 : ℝ) 1
  have hBounds (c : CrossCuspModulus r) : IntegrableOn (U c) D volume ∧
      (∫ x in D, ‖U c x‖) ≤ ((c.val : ℝ) ^ 2)⁻¹ * B := by
    let : NeZero (s * c.val) := ⟨(Nat.mul_pos hs c.property.1).ne'⟩
    obtain ⟨hi,hj⟩ := hbound _ (r11_spec_modulus_pos hr hs c)
    obtain ⟨hI,hJ⟩ := r11_spec_fiber_bound (crossCuspCanonicalCell hs hrs hBez c) b m V y hi
    refine ⟨hI,hJ.trans ?_⟩
    refine (mul_le_mul_of_nonneg_left hj (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (r11_spec_modulus_mass_le hr hs c.property.1 (by decide : 3 ≤ 4)) hB
  have hPhase : Continuous (cuspPhase (-n)) := by unfold cuspPhase; fun_prop
  have hInt (c : CrossCuspModulus r) : IntegrableOn (F c) D volume := by
    simpa only [IntegrableOn, F, mul_comm (cuspPhase (-n) _)] using (hBounds c).1.bdd_mul
      (c := 1) hPhase.aestronglyMeasurable (Eventually.of_forall fun x => (cuspPhase_norm (-n) x).le)
  have hSum : Summable (fun c : CrossCuspModulus r => ∫ x in D, ‖F c x‖) := by
    refine Summable.of_nonneg_of_le (fun c => integral_nonneg fun x => norm_nonneg (F c x)) (fun c => ?_)
      (((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Subtype.val_injective).mul_right B)
    simpa only [F, norm_mul, cuspPhase_norm, mul_one, Function.comp_apply] using (hBounds c).2
  have he (x : ℝ) :
      r11SpecFibers hs hrs hBez m V y x * cuspPhase (-n) x = ∑' c, F c x :=
    (tsum_mul_right).symm
  simp_rw [he]
  constructor
  · apply integrable_tsum_of_finite_sum_eNorm (fun c => (hInt c).aestronglyMeasurable)
    simp_rw [← fun i => ofReal_integral_norm_eq_lintegral_eNorm (hInt i)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hSum]
    exact ENNReal.ofReal_lt_top
  · refine (hasSum_integral_of_summable_integral_norm hInt hSum).congr_fun ?_
    intro c
    let : NeZero (s * c.val) := ⟨(Nat.mul_pos hs c.property.1).ne'⟩
    rw [← r11_spec_arithmetic]
    symm
    exact integral_crossCuspKernelFiber hr (hrs.mul_right c.property.2) hBez
      (crossCuspCanonicalCell hs hrs hBez c) (crossCuspCanonicalCell_label hs hrs hBez c) m n
      (hbound _ (r11_spec_modulus_pos hr hs c)).1

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11SpecHorizontal

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Set Complex MeasureTheory Filter
open scoped SchwartzMap UpperHalfPlane MatrixGroups
open BilateralLocal.Petersson R10Petersson
noncomputable section

def r11SpecMeasureTerm {r s : ℕ} (hr : 0 < r)
    {b d : ℤ} (hBez : (r:ℤ)*d - (s:ℤ)*b = 1)
    (m n : ℤ) (V : ℝ → ℂ) {y : ℝ} (hy : 0 < y) (x : ℝ) :=
  cuspPoincareSeries (r*s) m V (r11SpecW hr hBez • horocyclePoint x y hy) *
    cuspPhase (-n) x

def r11SpecOff {r s : ℕ} (hs : 0 < s) (hrs : r.Coprime s)
    (m n : ℤ) (V : ℝ → ℂ) (y : ℝ) (c : CrossCuspModulus r) :=
  crossCuspHeightArithmetic hs hrs m n c *
    ∫ x : ℝ, realCuspPoincareKernel (r9Modulus s c) m V y x * cuspPhase (-n) x

theorem r11_spec_identity (m n : ℤ) (V : ℝ → ℂ) {y : ℝ} (hy : 0 < y) :
    let F (x : ℝ) := cuspPoincareSeed m V (horocyclePoint x y hy) * cuspPhase (-n) x
    IntegrableOn F (Ico (0:ℝ) 1) ∧ (∫ x in Ico (0:ℝ) 1, F x) =
      if m=n then V y else 0 := by
  let F (x : ℝ) := cuspPoincareSeed m V (horocyclePoint x y hy) * cuspPhase (-n) x
  have he : F = fun x => V y * cuspPhase (m-n) x := by
    funext x
    unfold F cuspPoincareSeed
    rw [fourier_eq_cuspPhase,mul_assoc]
    change V y * (cuspPhase m x * cuspPhase (-n) x) = _
    unfold cuspPhase
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  change IntegrableOn F _ ∧ (∫ x in Ico (0:ℝ) 1, F x) = _
  rw [he]
  constructor
  · have h : Continuous (fun x => V y * cuspPhase (m-n) x) := by unfold cuspPhase; fun_prop
    exact (h.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  · simp only [integral_const_mul,integral_cuspPhase,sub_eq_zero]
    split <;> simp

theorem r11_spec_horizontal {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (hrs : r.Coprime s)
    {b d : ℤ} (hBez : (r:ℤ)*d - (s:ℤ)*b = 1)
    (m n : ℤ) {V : ℝ → ℂ} (hV : R11QuadProfile V) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (r11SpecMeasureTerm hr hBez m n V hy) (Ico (0:ℝ) 1) ∧
      HasSum (r11SpecOff hs hrs m n V y)
        ((∫ x in Ico (0:ℝ) 1, r11SpecMeasureTerm hr hBez m n V hy x) -
        if r=1 ∧ m=n then V y else 0) := by
  rcases eq_or_lt_of_le (show 1 ≤ r from hr) with h|h
  · subst r
    rw [show hrs = Nat.coprime_one_left s from Subsingleton.elim _ _]
    have hoff := r11_spec_fourier zero_lt_one hs (Nat.coprime_one_left s) (b:=0) (d:=1)
      (by norm_num) m n hV hy
    have hid := r11_spec_identity m n V hy
    unfold r11SpecMeasureTerm
    simp only [one_mul,r11_spec_one s hBez,r11_spec_quotient,r11_spec_infinity hs m hV hy, add_mul,true_and]
    refine ⟨hid.1.add hoff.1,?_⟩
    rw [integral_add hid.1 hoff.1,hid.2,add_sub_cancel_left]
    exact hoff.2
  · have hoff := r11_spec_fourier hr hs hrs hBez m n hV hy
    unfold r11SpecMeasureTerm
    simp only [r11_spec_quotient,r11_spec_atkin h hs hrs hBez m hV hy,
      (show r ≠ 1 from h.ne'),false_and,ite_false,sub_zero]
    exact hoff

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11SpecDiagHeight

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Set Complex MeasureTheory Filter
open scoped SchwartzMap UpperHalfPlane
open BilateralLocal.Petersson R10Petersson
noncomputable section

def r11DiagRaw (P : 𝓢(ℂ,ℂ)) (ε : ℤ) (r m n : ℕ) (u : ℝ) : ℂ :=
  if r = 1 then
    ∫ x in Ico (0:ℝ) 1, (∫ X in Ico (0:ℝ) 1,
      (∑' j : ℤ, r11DiagProfile P (if ε=1 then 1 else 0) (u/m) (u/n)
        (X + (-x + (j:ℝ)))) * cuspPhase m X) * cuspPhase (-(ε*n)) x
  else 0

theorem r11_diag_raw_eq (P : 𝓢(ℂ,ℂ)) (hp : IsKuzRadial (P : ℂ → ℂ)) (ε : ℤ)
    (r : ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {u : ℝ} (hu : 0 < u)
    (he : |ε| = 1) :
    2 * (Real.sqrt ((m:ℝ)*n):ℂ) / (u:ℂ) * r11DiagRaw P ε r m n u =
      r11Diagonal P r m n ε u := by
  have h := r11_diag_profile_int P hp (d:=if ε=1 then 1 else 0)
    (by split <;> norm_num) (div_pos hu (Nat.cast_pos.mpr hm)) (div_pos hu (Nat.cast_pos.mpr hn))
  unfold r11DiagRaw r11Diagonal R8Spectrum.r9Delta
  rw [r11_periodic_diagonal _ h]
  rcases abs_eq (show (0:ℤ) ≤ 1 by decide) |>.mp he with h|h
  · subst ε
    by_cases hr : r = 1
    · subst r
      by_cases hmn : m = n
      · subst n
        have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
        have hu' : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
        simp only [one_mul,ite_true,and_self,r11_diag_scaled P hm hu,
          Real.sqrt_mul_self (Nat.cast_nonneg _)]
        push_cast
        field_simp
      · simp [hmn]
    · simp [hr]
  · subst ε
    have h' : (m:ℤ) ≠ -n := by omega
    simp [h']

theorem r11_diag_raw (P : 𝓢(ℂ,ℂ)) (hp : IsKuzRadial (P : ℂ → ℂ)) (ε : ℤ)
    (r : ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (he : |ε| = 1) :
    IntegrableOn (fun u : ℝ => 2 * (Real.sqrt ((m:ℝ)*n):ℂ) / (u:ℂ) *
      r11DiagRaw P ε r m n u) (Ioi (0:ℝ)) ∧
    (∫ u in Ioi (0:ℝ), 2 * (Real.sqrt ((m:ℝ)*n):ℂ) / (u:ℂ) *
      r11DiagRaw P ε r m n u) =
      if ε = 1 then R8Spectrum.r9Delta r m n * kuzRadialFromPlane (P : ℂ → ℂ) 1 else 0 := by
  have h := r11_diagonal P hp r m n ε
  have H : (fun u : ℝ => 2 * (Real.sqrt ((m:ℝ)*n):ℂ) / (u:ℂ) *
      r11DiagRaw P ε r m n u) =ᵐ[volume.restrict (Ioi (0:ℝ))] r11Diagonal P r m n ε := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact r11_diag_raw_eq P hp ε r hm hn hu he
  exact ⟨h.1.congr H.symm,(integral_congr_ae H).trans h.2⟩

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11SpecHeight

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Set Complex MeasureTheory Filter
open scoped SchwartzMap UpperHalfPlane MatrixGroups
open BilateralLocal.Petersson R10Petersson
noncomputable section

variable {r s m n : ℕ} {b d : ℤ} {ε : ℤ}
    (hr : 0 < r) (hs : 0 < s) (hrs : r.Coprime s) (hBez : (r:ℤ)*d - (s:ℤ)*b = 1)
    (P : 𝓢(ℂ,ℂ)) (hp : IsKuzRadial (P : ℂ → ℂ))
    (he : |ε| = 1) (hm : 0 < m) (hn : 0 < n) {u : ℝ} (hu : 0 < u)

def r11SpecGeometric (ε : ℤ) (m : ℕ) (hn : 0 < n) (u : ℝ) :=
  if hu : 0 < u then
    2 * (Real.sqrt ((m:ℝ)*n):ℂ) / (u:ℂ) * ∫ x in Ico (0:ℝ) 1,
      r11SpecMeasureTerm hr hBez m (ε*n) (r11SpecProfile P ε m (u/m))
        (div_pos hu (Nat.cast_pos.mpr hn)) x
  else 0

include hp hm hn hu in
theorem r11_spec_diag_profile (ε : ℤ) (r : ℕ) :
    (if r=1 ∧ (m:ℤ)=ε*n then r11SpecProfile P ε m (u/m) (u/n) else 0) =
      r11DiagRaw P ε r m n u := by
  have h := r11_diag_profile_int P hp (d:=if ε=1 then 1 else 0)
    (by split <;> norm_num) (div_pos hu (Nat.cast_pos.mpr hm)) (div_pos hu (Nat.cast_pos.mpr hn))
  unfold r11DiagRaw r11SpecProfile
  rw [r11_periodic_diagonal _ h]
  simp only [ite_and]

include hp hm hu in
theorem r11_spec_row (ε : ℤ) (c : CrossCuspModulus r) :
    r11SpecOff hs hrs m (ε*n) (r11SpecProfile P ε m (u/m)) (u/n) c =
      crossCuspHeightArithmetic hs hrs m (ε*n) c * r11Row hr hs P ε m hn c u := by
  unfold r11SpecOff r11Row
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  unfold crossCuspCommonHeightRow
  rw [dite_eq_left hu]
  let z := kuzInversionPoint (x:=x) (r11Qpos hr hs c) (div_pos hu (Nat.cast_pos.mpr hn))
  change _ = r11SpecMode (r11SpecKernel P ε) m z (u/m) * cuspPhase (-(ε*n)) x
  rw [r11_spec_seed P hp ε m (div_pos hu (Nat.cast_pos.mpr hm)),cuspPoincareSeed,fourier_eq_cuspPhase]
  rfl

include hp he hm hu in
theorem r11_spec_geometric :
    r11SpecGeometric hr hBez P ε m hn u =
      r11Off hr hs hrs P ε m hn u + r11Diagonal P r m n ε u := by
  have hV := r11_spec_profile_quad P hp ε m (div_pos hu (Nat.cast_pos.mpr hm))
  have h := (r11_spec_horizontal hr hs hrs hBez m (ε*n) hV (div_pos hu (Nat.cast_pos.mpr hn))).2.tsum_eq
  rw [r11_spec_diag_profile P hp hm hn hu ε r] at h
  have heq := (eq_sub_iff_add_eq.mp h).symm
  unfold r11SpecGeometric
  rw [dite_eq_left hu,heq,mul_add,r11_diag_raw_eq P hp ε r hm hn hu he]
  unfold r11Off
  congr 2
  apply tsum_congr
  exact r11_spec_row hr hs hrs P hp hm hn hu ε

include hp he hm in
theorem r11_spec_integral :
    IntegrableOn (r11SpecGeometric hr hBez P ε m hn) (Ioi (0:ℝ)) ∧
    (∫ u in Ioi (0:ℝ), r11SpecGeometric hr hBez P ε m hn u) =
      (∑' c, r10Orbital hs hrs ε P m n c) +
        if ε=1 then R8Spectrum.r9Delta r m n * kuzRadialFromPlane (P : ℂ → ℂ) 1 else 0 := by
  have hD := r11_diagonal P hp r m n ε
  have hO := r11_geo_sum hr hs hrs P he hm hn
  have h : r11SpecGeometric hr hBez P ε m hn =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (fun u => r11Off hr hs hrs P ε m hn u + r11Diagonal P r m n ε u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact r11_spec_geometric hr hs hrs hBez P hp he hm hn hu
  refine ⟨(hO.1.add hD.1).congr h.symm,?_⟩
  rw [integral_congr_ae h,integral_add hO.1 hD.1,hO.2,hD.2]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11LocalStrip

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open MeasureTheory Complex
open scoped Topology Asymptotics

def R11Bound (f : ℝ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, (1+t^2)*‖f t‖ ≤ C

theorem R11Bound.mul {f g : ℝ → ℂ} (h : R11Bound f) {D : ℝ} (hp : 0 ≤ D)
    (hg : ∀ t, ‖g t‖ ≤ D) : R11Bound (fun t => f t * g t) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C*D,by positivity,?_⟩
  intro t
  rw [norm_mul,← mul_assoc]
  exact mul_le_mul (h t) (hg t) (norm_nonneg _) hC

theorem R11Bound.left_mul {f g : ℝ → ℂ} (h : R11Bound f) {D : ℝ} (hp : 0 ≤ D)
    (hg : ∀ t, ‖g t‖ ≤ D) : R11Bound (fun t => g t * f t) := by
  simpa only [mul_comm] using h.mul hp hg

def r11Weighted (Φ : ℂ → ℂ) (z : ℂ) := (2+z)^2 * Φ z

def R11Growth (δ : ℝ) (Φ : ℂ → ℂ) : Prop :=
  ∃ c < Real.pi / (5 - -δ), ∃ B : ℝ, r11Weighted Φ
    =O[comap (abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo (-δ) 5)]
    (fun z => Real.exp (B * Real.exp (c*|z.im|)))

theorem r11_weighted_eq (Φ : ℂ → ℂ) (σ t : ℝ) :
    ‖r11Weighted Φ (r9Line σ t)‖ = ((2+σ)^2+t^2)*‖Φ (r9Line σ t)‖ := by
  rw [r11Weighted,norm_mul,norm_pow,Complex.sq_norm,Complex.normSq_apply]
  simp [pow_two]

theorem r11_weighted_bound {σ : ℝ} {Φ : ℂ → ℂ}
    (h : R11Bound (fun t => Φ (r9Line σ t))) :
    ∃ C ≥ 0, ∀ z : ℂ, z.re = σ → ‖r11Weighted Φ z‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨((2+σ)^2+1)*C,by positivity,?_⟩
  intro z hz
  have he : r9Line σ z.im = z := by rw [← hz]; exact Complex.re_add_im _
  calc
    _ = ((2+σ)^2+z.im^2)*‖Φ (r9Line σ z.im)‖ := by rw [← r11_weighted_eq,he]
    _ ≤ ((2+σ)^2+1)*((1+z.im^2)*‖Φ (r9Line σ z.im)‖) := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      nlinarith [mul_nonneg (sq_nonneg (2+σ)) (sq_nonneg z.im)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (h _) (by positivity)

theorem r11_regular {δ : ℝ} (hδ : δ < 1/2) {Φ : ℂ → ℂ}
    (hd : DifferentiableOn ℂ Φ {z : ℂ | z.re ∈ Set.Icc (-δ) 5}) (hg : R11Growth δ Φ)
    (hl : R11Bound (fun t => Φ (r9Line (-δ) t))) (hr : R11Bound (fun t => Φ (r9Line 5 t))) :
    R9Regular δ Φ := by
  obtain ⟨A,hA,ha⟩ := r11_weighted_bound hl
  obtain ⟨B,hB,hb⟩ := r11_weighted_bound hr
  have hw : DiffContOnCl ℂ (r11Weighted Φ) (Complex.re ⁻¹' Set.Ioo (-δ) 5) := by
    apply DifferentiableOn.diffContOnCl
    have h : DifferentiableOn ℂ (r11Weighted Φ) (Complex.re ⁻¹' Set.Icc (-δ) 5) :=
      DifferentiableOn.mul (by fun_prop) hd
    exact h.mono (closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
      (isClosed_Icc.preimage Complex.continuous_re))
  let C := max A B
  have hc : Tendsto (fun t : ℝ => C*(1+t^2)⁻¹) atTop (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => 1+t^2) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
        (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))
    simpa using (tendsto_inv_atTop_zero.comp ht).const_mul C
  refine ⟨hd,_,integrable_inv_one_add_sq.const_mul C,hc,?_,?_⟩
  · simpa only [Function.comp_def,neg_sq] using hc.comp tendsto_neg_atBot_atTop
  intro t σ hσ
  have hz := PhragmenLindelof.vertical_strip hw hg
    (fun z he => (ha z he).trans (le_max_left _ B))
    (fun z he => (hb z he).trans (le_max_right A _))
    (z := r9Line σ t) (by simpa using hσ.1) (by simpa using hσ.2)
  rw [r11_weighted_eq] at hz
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_right
    (by nlinarith [hσ.1] : 1+t^2 ≤ (2+σ)^2+t^2) (norm_nonneg _)) hz

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11LocalGamma

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open MeasureTheory Complex
open scoped FourierTransform

theorem r11_gamma_transform {a : ℝ} (ha : a < 5/2) (t : ℝ) :
    (∫ z : ℝ, r9Gamma (a-5/2) z * r9Phase (-z) (t/2)) =
      Gammaℝ (r9Line 5 t + -2*(a:ℂ)) := by
  let s := (r9Line 5 t + -2*(a:ℂ))/2
  have hs : 0 < s.re := by
    simp [s,Complex.mul_re]
    linarith
  let f (v : ℝ) := (v:ℂ)^(s-1) * Complex.exp (-((Real.pi:ℂ)*v))
  have hsub (z : ℝ) : r9Gamma (a-5/2) (-z) * r9Phase (- -z) (t/2) =
      Real.exp z • f (Real.exp z) := by
    have hh : ((Real.exp z:ℝ):ℂ)^(s-1) = Complex.exp ((z:ℂ)*(s-1)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos z).ne'),
        ← Complex.ofReal_log (Real.exp_pos z).le,Real.log_exp]
    unfold f
    rw [Complex.real_smul,hh]
    simp only [r9Gamma,r8GammaLog,r9Phase,neg_neg,
      Complex.ofReal_exp,← Complex.exp_add]
    unfold s r9Line
    congr 1
    push_cast
    ring
  rw [← integral_neg_eq_self _ volume]
  simp_rw [hsub]
  rw [integral_comp_exp]
  have harg : (Real.pi:ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
    exact Real.pi_pos.ne
  have hh := integral_cpow_mul_exp_neg_mul_Ioi hs Real.pi_pos
  unfold f
  rw [hh,Gammaℝ_def,one_div,Complex.inv_cpow _ _ harg,← Complex.cpow_neg]
  unfold s
  rw [neg_div]

theorem r11_gamma_main {a : ℝ} (ha : a < 5/2) (t : ℝ) :
    r9DensityKernel (r9Gamma (a-5/2)) (t/2) =
      (1/(2*Real.pi):ℂ) * Gammaℝ (r9Line 5 t + -2*(a:ℂ)) := by
  rw [r9DensityKernel,r9Dilate,Real.fourier_real_eq_integral_exp_smul,
    ← r11_gamma_transform ha]
  rw [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_ofNat]
  apply congrArg (fun x : ℂ => (1/(2*Real.pi):ℂ) * x)
  apply integral_congr_ae
  apply ae_of_all
  intro z
  dsimp only
  rw [smul_eq_mul,mul_comm,r9Phase]
  rw [show -2*Real.pi*z*(1/(2*Real.pi)*(t/2)) = -z*(t/2) by field_simp [Real.pi_ne_zero]]

variable {ι : Type} [Fintype ι]

theorem r11_gamma_tail {b : ι → ℝ} (hb : ∀ i, b i < 5/2) (t : ℝ) :
    (∫ z : ι → ℝ, r9GammaTail b z * r9Phase (-(∑ i, z i)) (t/2)) =
      ∏ i, Gammaℝ (r9Line 5 t + -2*(b i:ℂ)) := by
  let f (i : ι) (z : ℝ) := r9Gamma (b i-5/2) z * r9Phase (-z) (t/2)
  have he (z : ι → ℝ) :
      r9GammaTail b z * r9Phase (-(∑ i, z i)) (t/2) = ∏ i, f i (z i) := by
    simp only [f,r9GammaTail,r9Phase,prod_mul_distrib,← Complex.exp_sum,
      ← Finset.sum_mul,← Complex.ofReal_sum,sum_neg_distrib]
  simp_rw [he]
  rw [volume_pi,integral_fintype_prod_eq_prod]
  exact prod_congr rfl fun i _ => r11_gamma_transform (hb i) t

theorem r11_arch_kernel {a : ℝ} {b : ι → ℝ} (ha : a < 5/2) (hb : ∀ i, b i < 5/2) (t : ℝ) :
    r9ArchKernel a b t = (1/(8*Real.pi):ℂ) * (Gammaℝ (r9Line 5 t + -2*(a:ℂ)) *
      ∏ i, Gammaℝ (r9Line 5 t + -2*(b i:ℂ))) := by
  rw [r9ArchKernel,r9Dilate,show (1:ℝ)/2*t = t/2 by ring,r9ConvKernel]
  simp_rw [mul_comm (r9GammaTail b _) (r9DensityKernel _ _),mul_assoc]
  rw [integral_const_mul,r11_gamma_main ha,r11_gamma_tail hb]
  push_cast
  ring

theorem r11_real_mellin {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1/2) (w : Finset (Fin 5))
    (t : ℝ) :
    r9ArchKernel (4*u) (r8ArchRoot u w) t = (1/(8*Real.pi):ℂ) *
      ∏ i, Gammaℝ (r9Line 5 t + r10ArchParameters u w i) := by
  have ha : 4*u < 5/2 := by linarith
  have hb (i : r8ArchTail w) : r8ArchRoot u w i < 5/2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hu) ha
  rw [r11_arch_kernel ha hb,Fintype.prod_option]
  simp only [r10ArchParameters]
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat,show -(2:ℂ)*(4*(u:ℂ)) = -8*u by ring]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11LocalEdges

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open MeasureTheory Complex

theorem r11_schwartz_edge (σ : ℝ) (n : ℕ) :
    ∃ C ≥ 0, ∀ t : ℝ, (1+|t|)^n * ‖r10FiniteKernel σ t‖ ≤ C := by
  obtain ⟨f,hf⟩ := r10_finite_schwartz σ
  let A := SchwartzMap.seminorm ℝ 0 0 f
  let B := SchwartzMap.seminorm ℝ n 0 f
  have ha : 0 ≤ A := (norm_nonneg _).trans (SchwartzMap.norm_le_seminorm ℝ f 0)
  have hb : 0 ≤ B := (by positivity : 0 ≤ ‖(0:ℝ)‖^n*‖f 0‖).trans
      (SchwartzMap.norm_pow_mul_le_seminorm ℝ f n 0)
  refine ⟨2^n * (A+B),by positivity,?_⟩
  intro t
  rw [← hf]
  rcases le_total |t| 1 with h|h
  · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (show 1+|t| ≤ 2 by linarith) n) (norm_nonneg _)).trans ?_
    exact mul_le_mul_of_nonneg_left ((SchwartzMap.norm_le_seminorm ℝ f t).trans
      (le_add_of_nonneg_right hb)) (by positivity)
  · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (show 1+|t| ≤ 2*|t| by linarith) n) (norm_nonneg _)).trans ?_
    rw [mul_pow,mul_assoc,← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((SchwartzMap.norm_pow_mul_le_seminorm ℝ f n t).trans
      (le_add_of_nonneg_left ha)) (by positivity)

theorem r11_finite_right : R11Bound r9FiniteKernel := by
  obtain ⟨C,hC,h⟩ := r11_schwartz_edge 5 2
  refine ⟨C,hC,fun t => ?_⟩
  have ht : 1+t^2 ≤ (1+|t|)^2 := by nlinarith [sq_abs t,abs_nonneg t]
  exact (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans (h t)

variable {ι : Type} [Fintype ι]

theorem r11_compact_left {ρ : ι → ℂ} (hρ : ∀ i, -1 ≤ (ρ i).re)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1/2) :
    R11Bound (r10CompactFactor ρ δ) := by
  choose C hC h using fun i => r10_gamma_ratio_bound (hρ i) hd hd'
  let n := Fintype.card ι
  have hc := prod_nonneg (s := univ) (fun i _ => hC i)
  obtain ⟨B,hB,hb⟩ := r11_schwartz_edge (-δ) (n+2)
  refine ⟨(∏ i, C i) * B,by positivity,?_⟩
  intro t
  rw [r10CompactFactor,norm_mul,norm_prod]
  have hp := Finset.prod_le_prod₀ (s := univ) (fun _ _ => norm_nonneg _)
    (fun i _ => h i t)
  rw [prod_mul_distrib,prod_const,card_univ] at hp
  have ht : 1+t^2 ≤ (1+|t|)^2 := by nlinarith [sq_abs t,abs_nonneg t]
  refine (mul_le_mul ht (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
    (by positivity) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb t) hc)
  rw [pow_add]
  unfold n
  exact le_of_eq (by ring)

theorem r11_real_left [Nonempty ι] {ρ : ι → ℂ} {δ : ℝ}
    (hp : ∀ i, R10NoPole (ρ i) δ) : R11Bound (r10ScaledReal ρ δ) := by
  choose C hC h using fun i => r10_dual_envelope (hp i)
  let α := (1/(8*Real.pi):ℂ)
  have hc := prod_nonneg (s := univ) (fun i _ => hC i)
  refine ⟨‖α‖ * (∏ i, C i),by positivity,?_⟩
  intro t
  rw [r10ScaledReal,r10RealFactor,norm_mul,norm_prod]
  have hf := Finset.prod_le_prod₀ (s := univ) (fun _ _ => norm_nonneg _)
    (fun i _ => h i t)
  rw [prod_mul_distrib,prod_const,card_univ] at hf
  have hb : ((1+t^2)⁻¹)^Fintype.card ι ≤ (1+t^2)⁻¹ := by
    simpa using pow_le_pow_of_le_one (show 0 ≤ (1+t^2)⁻¹ by positivity)
      (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg t))) (Fintype.card_pos (α := ι))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf.trans
    (mul_le_mul_of_nonneg_left hb hc)) (norm_nonneg _)) (by positivity)).trans_eq ?_
  unfold α
  field_simp

theorem r11_right_no_pole {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1/2) (w : Finset (Fin 5))
    (i : Option (r8ArchTail w)) : R10NoPole (r10ArchParameters u w i) 4 := by
  have hp : -4 < (r10ArchParameters u w i).re := by
    cases i with
    | none => simp [r10ArchParameters]; linarith
    | some j =>
      have hb : r8ArchRoot u w j ≤ 4*u := mul_le_mul_of_nonneg_right
        (sub_le_self _ (by positivity)) hu
      simp [r10ArchParameters]
      linarith
  intro m
  linarith [Nat.cast_nonneg (α := ℝ) m]

theorem r11_real_right {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1/2) (w : Finset (Fin 5)) :
    R11Bound (r9ArchKernel (4*u) (r8ArchRoot u w)) := by
  obtain ⟨C,hC,h⟩ := r11_real_left (r11_right_no_pole hu hu' w)
  refine ⟨C,hC,?_⟩
  intro t
  have ht := h t
  simp only [r10ScaledReal,r10RealFactor,norm_mul,norm_prod,r10DualGamma,
    r10_gamma_real_dual] at ht
  rw [show (1:ℝ)+4 = 5 by norm_num] at ht
  rw [r11_real_mellin hu hu',norm_mul,norm_prod]
  simpa only [add_comm (r9Line 5 t)] using ht

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11LocalFunctional

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r11_choose_gap (ρ : ℂ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ε → R10NoPole ρ δ := by
  let b := -(ρ.re+1)/2
  by_cases hb : b < 0
  · refine ⟨1,zero_lt_one,?_⟩
    intro δ hd h m
    unfold b at hb
    linarith [Nat.cast_nonneg (α := ℝ) m]
  let n := ⌊b⌋₊
  have hn : (n:ℝ) ≤ b := Nat.floor_le (le_of_not_gt hb)
  rcases hn.eq_or_lt with he|he
  · refine ⟨1,zero_lt_one,?_⟩
    intro δ hd h m hm
    unfold b at he
    have h₁ : (m:ℝ) < n := by linarith
    have h₂ : (m:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp h₁)
    linarith
  · refine ⟨b-n,sub_pos.mpr he,?_⟩
    intro δ hd h m hm
    have hm' : (m:ℝ) ≤ b := by unfold b; linarith
    have hmn : (m:ℝ) ≤ n := by exact_mod_cast Nat.le_floor hm'
    unfold b at h
    linarith

theorem r11_choice {ι : Type} [Fintype ι] (ρ : ι → ℂ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ε → ∀ i, R10NoPole (ρ i) δ := by
  classical
  have h (s : Finset ι) : ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ε →
      ∀ i ∈ s, R10NoPole (ρ i) δ := by
    induction s using Finset.induction with
    | empty => exact ⟨1,zero_lt_one,fun _ _ _ i hi => (notMem_empty i hi).elim⟩
    | insert i s hi ih =>
      obtain ⟨u,hu,hu'⟩ := ih
      obtain ⟨v,hv,hv'⟩ := r11_choose_gap (ρ i)
      refine ⟨min u v,lt_min hu hv,?_⟩
      intro δ hd hδ j hj
      rcases mem_insert.mp hj with hji|hjs
      · exact hji.symm ▸ hv' _ hd (le_min_iff.mp hδ).2
      · exact hu' _ hd (le_min_iff.mp hδ).1 _ hjs
  obtain ⟨u,hu,h'⟩ := h univ
  exact ⟨u,hu,fun _ hd hδ i => h' _ hd hδ i (mem_univ _)⟩

variable {q N A M : ℕ} {a : ℕ → R8Pair → ℂ} {K G : ℝ → ℂ}

theorem R11Bound.multiplier (hg : R11Bound G) {δ : ℝ} (hd : 0 < δ)
    (b : R10Bad) (χ : DirichletCharacter ℂ q) {M : ℕ} (hm : 0 < M) (w : ℂ) :
    R11Bound (r10Multiplier G δ b χ M w) := by
  obtain ⟨B,hB,hb⟩ := r10_euler_bound b hd
  let A := ‖w‖ * (M:ℝ)^(1/2+δ) * B
  apply R11Bound.left_mul (g := fun t => w * r9Exp M (r9Line (1/2+δ) (-t)) *
    r10Euler b χ δ t) hg (show 0 ≤ A by unfold A; positivity)
  intro t
  rw [norm_mul,norm_mul,r9_exp_norm hm,r9_line_re]
  exact mul_le_mul_of_nonneg_left (hb _ _ _) (by positivity)

def R11Functional (N : ℕ) (a : ℕ → R8Pair → ℂ) (K G : ℝ → ℂ) (δ : ℝ)
    (b : R10Bad) (A : ℕ) (χ : DirichletCharacter ℂ q) : Prop :=
  ∃ (Φ : ℂ → ℂ) (M : ℕ) (w : ℂ), DifferentiableOn ℂ Φ {z : ℂ | z.re ∈ Set.Icc (-δ) 5} ∧
    R11Growth δ Φ ∧ 0 < M ∧ M ≤ A*q^15 ∧ ‖w‖ ≤ 1 ∧
    (∀ t : ℝ, Φ (r9Line 5 t) = K t * r9L N a χ (r9Line 5 t)) ∧
    (∀ t : ℝ, Φ (r9Line (-δ) t) = r10Multiplier G δ b χ M w t *
      conj (r9L N a χ (r9Line (1+δ) t)))

def R11Equations (N : ℕ) (a : ℕ → R8Pair → ℂ) (K : ℝ → ℂ)
    (G : ℝ → ℝ → ℂ) : Prop :=
  ∃ (b : R10Bad) (A : ℕ), ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    δ ≤ ε ∧ ∀ᶠ q : ℕ in atTop, q.Prime → ∀ χ : DirichletCharacter ℂ q, χ^4 ≠ 1 →
      R11Functional N a K (G δ) δ b A (χ^4)

theorem R11Functional.out {δ : ℝ} {b : R10Bad} {χ : DirichletCharacter ℂ q}
    (h : R11Functional N a K G δ b A χ) (hd : 0 < δ) (hd' : δ < 1/2)
    (ha : R8Absolute N a) (hk : R11Bound K) (hg : R11Bound G) :
    R10Functional N a K G δ b A χ := by
  obtain ⟨Φ,M,w,hΦ,hgr,hM,hM',hw,hr,hl⟩ := h
  refine ⟨Φ,M,w,r11_regular hd' hΦ hgr ?_ ?_,hM,hM',hw,hr,hl⟩
  · simp_rw [hl]
    refine (hg.multiplier hd b χ hM w).mul (r9_abs_pos N a (1+δ)) ?_
    intro t
    rw [Complex.norm_conj]
    exact r9_l_bound ha χ (by linarith) _
  · simp_rw [hr]
    exact hk.mul (r9_abs_pos N a 5) (r9_l_bound ha χ (by norm_num))

theorem R11Equations.out {G : ℝ → ℝ → ℂ} {S : ℝ → Prop}
    (h : R11Equations N a K G) (ha : R8Absolute N a) (hk : R11Bound K)
    (hg : ∀ δ : ℝ, 0 < δ → δ < 1/2 → S δ → R11Bound (G δ))
    (hS : ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ε → S δ) :
    R10Equations N a K G S := by
  obtain ⟨b,A,h⟩ := h
  obtain ⟨u,hu,hu'⟩ := hS
  refine ⟨b,A,?_⟩
  intro ε hε
  obtain ⟨δ,hd,he,hq⟩ := h (min (1/4) (min u ε)) (by positivity)
  have hd' : δ < 1/2 := (le_min_iff.mp he).1.trans_lt (by norm_num)
  obtain ⟨hdu,hdε⟩ := le_min_iff.mp (le_min_iff.mp he).2
  have hs := hu' _ hd hdu
  refine ⟨δ,hd,hd',hdε,hs,?_⟩
  filter_upwards [hq] with q hq
  exact fun hp χ hχ => (hq hp χ hχ).out hd hd' ha hk (hg δ hd hd' hs)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11Local

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open scoped UpperHalfPlane
open BilateralLocal BilateralLocal.Petersson

def r11RealKernel {ι : Type} [Fintype ι] (ρ : ι → ℂ) (t : ℝ) :=
  (1/(8*Real.pi):ℂ) * ∏ i, Complex.Gammaℝ (r9Line 5 t + ρ i)

def R11FiniteTransfer (N : ℕ) (t : ℝ) : Prop :=
  2 < |t| → ∃ (x : R10FourthSystem N t) (s : ℕ → Finset (Fin 5))
    (m : ℕ) (ρ : Fin m → ℂ),
    r8Extreme (x.α 2) (x.β 2) ∈ s 2 ∧ (∀ i, -1 ≤ (ρ i).re) ∧
    (R8Absolute N (x.out.second s) → R8LogAbsolute N (x.out.second s) →
      R11Equations N (x.out.second s) r9FiniteKernel (r10CompactFactor ρ))

def R11ArchTransfer (N : ℕ) (t u : ℝ) : Prop :=
  0 < u → ∃ (x : R10FourthSystem N t) (s : ℕ → Finset (Fin 5)) (w : Finset (Fin 5)),
    0 ∈ w ∧ (R8Absolute N (x.out.second s) → R8LogAbsolute N (x.out.second s) →
      R11Equations N (x.out.second s) (r11RealKernel (r10ArchParameters u w))
        (r10ScaledReal (r10ArchParameters u w)))

structure R11Transfer : Prop where
  hol : ∀ N k : ℕ, Odd N → 2 ≤ k → ∀ f : PeterssonCuspSpace N k, f ≠ 0 →
    ∀ t : ℝ, holEigen f t → R11FiniteTransfer N t
  maass : ∀ N : ℕ, Odd N → ∀ (f : ℍ → ℂ) (t u s : ℝ),
    R7Cusp N f t u s → R11FiniteTransfer N t ∧ R11ArchTransfer N t s

theorem R11FiniteTransfer.out {N : ℕ} {t : ℝ} (h : R11FiniteTransfer N t) :
    R10FiniteTransfer N t := by
  intro ht
  obtain ⟨x,s,m,ρ,hi,hρ,h'⟩ := h ht
  exact ⟨x,s,m,ρ,hi,hρ,fun ha hl => (h' ha hl).out ha r11_finite_right
    (fun _ hd hd' _ => r11_compact_left hρ hd hd') ⟨1,zero_lt_one,fun _ _ _ => trivial⟩⟩

theorem R11ArchTransfer.out {N : ℕ} {t u : ℝ} (h : R11ArchTransfer N t u) (hu' : u < 1/2) :
    R10ArchTransfer N t u := by
  intro hu
  obtain ⟨x,s,w,hw,h'⟩ := h hu
  refine ⟨x,s,w,hw,?_⟩
  intro ha hl
  have he := h' ha hl
  have heq : r9ArchKernel (4*u) (r8ArchRoot u w) = r11RealKernel (r10ArchParameters u w) :=
    funext (r11_real_mellin hu.le hu' w)
  rw [← heq] at he
  exact he.out ha (r11_real_right hu.le hu' w) (fun _ _ _ hp => r11_real_left hp)
    (r11_choice (r10ArchParameters u w))

theorem R11Transfer.out (h : R11Transfer) : R10Transfer where
  hol N k hn hk f hf t he := (h.hol N k hn hk f hf t he).out
  maass N hn f t u s h' := by
    obtain ⟨h₁,h₂⟩ := h.maass N hn f t u s h'
    exact ⟨h₁.out,h₂.out h'.range.2⟩

theorem r11_local_of_transfer (h : R11Transfer) : R9Local :=
  r10_local_of_transfer h.out

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R12LocalOrder

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open Complex Asymptotics
open scoped Topology

def r12Tail : Filter ℂ :=
  comap (abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo (-1) 5)

theorem r12_im : Tendsto (fun z : ℂ => |z.im|) r12Tail atTop :=
  tendsto_inf_left tendsto_comap

theorem r12_re : ∀ᶠ z in r12Tail, -1 < z.re ∧ z.re < 5 :=
  Eventually.filter_mono inf_le_right (eventually_principal.mpr (fun _ h => h))

def R12Order (f : ℂ → ℂ) : Prop :=
  ∃ (n : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ᶠ z in r12Tail, ‖f z‖ ≤ Real.exp (A*|z.im|^n)

variable {f g : ℂ → ℂ}

theorem R12Order.mul (hf : R12Order f) (hg : R12Order g) :
    R12Order (fun z => f z * g z) := by
  obtain ⟨n,A,hA,ha⟩ := hf
  obtain ⟨m,B,hB,hb⟩ := hg
  refine ⟨max n m,A+B,by positivity,?_⟩
  filter_upwards [ha,hb,r12_im.eventually (eventually_ge_atTop 1)] with z hf hg hz
  rw [norm_mul]
  refine (mul_le_mul hf hg (norm_nonneg _) (by positivity)).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (le_max_left _ _)) hA)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (le_max_right _ _)) hB)

theorem R12Order.mono (hg : R12Order g) (h : ∀ᶠ z in r12Tail, ‖f z‖ ≤ ‖g z‖) : R12Order f := by
  obtain ⟨n,A,hA,ha⟩ := hg
  exact ⟨n,A,hA,(h.and ha).mono (fun _ h => h.1.trans h.2)⟩

theorem r12_order_bound (B : ℝ) (h : ∀ᶠ z in r12Tail, ‖f z‖ ≤ B) : R12Order f := by
  refine ⟨0,|B|,abs_nonneg _,?_⟩
  filter_upwards [h] with z hz
  rw [pow_zero,mul_one]
  exact hz.trans ((le_abs_self _).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))

theorem r12_order_const (a : ℂ) : R12Order (fun _ => a) :=
  r12_order_bound ‖a‖ (Eventually.of_forall fun _ => le_rfl)

theorem R12Order.prod {ι : Type} {F : ι → ℂ → ℂ} (s : Finset ι)
    (hf : ∀ i ∈ s, R12Order (F i)) : R12Order (fun z => ∏ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using r12_order_const 1
  | insert i s h ih =>
    simp only [prod_insert h]
    exact (hf i (mem_insert_self _ _)).mul (ih (fun j hj => hf j (mem_insert_of_mem hj)))

theorem r12_order_weight : R12Order (fun z => 2+z) := by
  refine ⟨1,8,by norm_num,?_⟩
  filter_upwards [r12_re,r12_im.eventually (eventually_ge_atTop 1)] with z h hz
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  norm_num
  rw [abs_of_pos (show 0 < 2+z.re by linarith [h.1])]
  exact le_trans (by linarith [h.2]) (Real.add_one_le_exp _)

theorem R12Order.growth {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1/2) (hf : R12Order f) :
    R11Growth δ f := by
  have hw : R12Order (r11Weighted f) := by
    unfold r11Weighted; simp only [sq]
    exact (r12_order_weight.mul r12_order_weight).mul hf
  obtain ⟨n,A,hA,ha⟩ := hw
  obtain ⟨c,hc,hc'⟩ := exists_between
    (show 0 < Real.pi/(5 - -δ) by exact div_pos Real.pi_pos (by linarith))
  refine ⟨c,hc',A,IsBigO.of_bound 1 ?_⟩
  have hl : comap (abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo (-δ) 5) ≤ r12Tail := by
    exact inf_le_inf le_rfl (principal_mono.mpr (Set.preimage_mono
      (Set.Ioo_subset_Ioo (by linarith) le_rfl)))
  apply Eventually.filter_mono hl
  filter_upwards [ha,r12_im.eventually
    ((isLittleO_pow_exp_pos_mul_atTop n hc).bound zero_lt_one)] with z hz ht
  rw [Real.norm_of_nonneg (by positivity),one_mul,Real.norm_of_nonneg (by positivity)] at ht
  rw [one_mul,Real.norm_of_nonneg (by positivity)]
  exact hz.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hA))

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R12LocalGamma

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open Complex

theorem r12_sin_bound (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin,norm_div,norm_mul,norm_I,mul_one,norm_ofNat,div_le_iff₀ (by norm_num)]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_exp,mul_I_re,neg_im,neg_neg]
  linarith [Real.exp_le_exp.mpr (le_abs_self z.im),Real.exp_le_exp.mpr (neg_le_abs z.im)]

theorem r12_reflection {z : ℂ} (hz : 1 ≤ |z.im|) :
    (Gamma z)⁻¹ = Gamma (1-z) * Complex.sin (Real.pi*z) / Real.pi := by
  have hn : Complex.sin (Real.pi*z) ≠ 0 := by
    refine Complex.sin_ne_zero_iff.mpr ?_
    intro k hk
    have hi := congrArg Complex.im hk
    simp [mul_im] at hi
    have hm : z.im ≠ 0 := abs_pos.mp (lt_of_lt_of_le zero_lt_one hz)
    simp [hm] at hi
  have he := (div_eq_iff hn).mp (Gamma_mul_Gamma_one_sub z).symm
  apply inv_eq_of_mul_eq_one_right
  rw [← mul_div_assoc,← mul_assoc,← he,div_self (by exact_mod_cast Real.pi_ne_zero)]

theorem r12_gamma_up {z : ℂ} (hz : 1 ≤ |z.im|) (n : ℕ) :
    ‖Gamma z‖ ≤ ‖Gamma (z+n)‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc]
    exact ih.trans (norm_Gamma_le_norm_Gamma_add_one
      (le_trans (by simpa using hz) (abs_im_le_norm (z+n))))

theorem r12_gamma_strip (a b : ℝ) :
    ∃ C ≥ 0, ∀ z : ℂ, a ≤ z.re → z.re ≤ b → 1 ≤ |z.im| → ‖Gamma z‖ ≤ C := by
  obtain ⟨n,hn⟩ := exists_nat_gt (-a)
  have hs : Set.Icc (a+n) (b+n) ⊆ Set.Ioi 0 :=
    fun x hx => (show 0 < a+n by linarith).trans_le hx.1
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Real.differentiableOn_Gamma_Ioi.continuousOn.mono hs)
  refine ⟨|C|,abs_nonneg _,?_⟩
  intro z ha hb hi
  have hm : (z+n).re ∈ Set.Icc (a+n) (b+n) := by simpa using And.intro ha hb
  exact (r12_gamma_up hi n).trans ((r10_gamma_upper (hs hm)).trans
    ((Real.le_norm_self _).trans ((hC _ hm).trans (le_abs_self _))))

theorem r12_order_inverse (ρ : ℂ) : R12Order (fun s => (Gamma ((s+ρ)/2))⁻¹) := by
  obtain ⟨C,hC,h⟩ := r12_gamma_strip (1-(5+ρ.re)/2) (1-(-1+ρ.re)/2)
  have hp : 0 ≤ C / Real.pi := by positivity
  have he : R12Order (fun s : ℂ => (Real.exp (Real.pi*|s.im|):ℂ)) := by
    refine ⟨1,Real.pi,Real.pi_pos.le,Eventually.of_forall fun s => ?_⟩
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,pow_one]
  apply ((r12_order_const (C/Real.pi:ℝ)).mul he).mono
  filter_upwards [r12_re,r12_im.eventually (eventually_ge_atTop (2+|ρ.im|))] with s hs hi
  let z := (s+ρ)/2
  have him : z.im = (s.im+ρ.im)/2 := by simp [z]
  have hz : 1 ≤ |z.im| := by
    rw [him,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [abs_sub_abs_le_abs_add s.im ρ.im]
  have hu : |z.im| ≤ |s.im| := by
    rw [him,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [abs_add_le s.im ρ.im]
  have hr : (1-z).re = 1-(s.re+ρ.re)/2 := by simp [z]
  have hg := h (1-z) (by rw [hr]; linarith [hs.2]) (by rw [hr]; linarith [hs.1])
    (by simpa using hz)
  have hs' := r12_sin_bound (Real.pi*z)
  rw [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,abs_mul,abs_of_pos Real.pi_pos] at hs'
  have hss := hs'.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu Real.pi_pos.le))
  change ‖(Gamma z)⁻¹‖ ≤ _
  rw [r12_reflection hz,norm_div,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,Real.norm_of_nonneg hp,
    Real.norm_of_nonneg (Real.exp_pos _).le,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul hg hss (norm_nonneg _) hC) Real.pi_pos.le

theorem r12_order_real_inverse (ρ : ℂ) : R12Order (fun s => (Gammaℝ (s+ρ))⁻¹) := by
  have hf : R12Order (fun s : ℂ => ((Real.pi:ℂ)^(-(s+ρ)/2))⁻¹) := by
    apply r12_order_bound (Real.pi^((5+ρ.re)/2))
    filter_upwards [r12_re] with z hz
    rw [← Complex.cpow_neg,Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    apply Real.rpow_le_rpow_of_exponent_le (show 1 ≤ Real.pi by linarith [Real.pi_gt_three])
    simp only [neg_re,div_ofNat_re,add_re]
    linarith [hz.2]
  simp only [Gammaℝ_def,mul_inv]
  exact hf.mul (r12_order_inverse ρ)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R12LocalFactors

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open Complex

variable {q : ℕ} {ι : Type} [Fintype ι]

def r12Euler (b : R10Bad) (χ : DirichletCharacter ℂ q) (s : ℂ) :=
  ∏ i ∈ b.I, (1-b.α i*χ (b.p i)*r9Exp (b.p i) (-s))

def r12Gamma (ρ : ι → ℂ) (s : ℂ) := ∏ i, Gammaℝ (s+ρ i)

theorem r12_euler_diff (b : R10Bad) (χ : DirichletCharacter ℂ q) :
    Differentiable ℂ (r12Euler b χ) := by
  unfold r12Euler r9Exp
  fun_prop

theorem r12_euler_order (b : R10Bad) (χ : DirichletCharacter ℂ q) :
    R12Order (r12Euler b χ) := by
  refine R12Order.prod (F := fun i s => 1-b.α i*χ (b.p i)*r9Exp (b.p i) (-s)) b.I ?_
  intro i hi
  have hp : (1:ℝ) < b.p i := by exact_mod_cast b.hp i hi
  apply r12_order_bound (1+‖b.α i*χ (b.p i)‖ * (b.p i:ℝ)^(1:ℝ))
  filter_upwards [r12_re] with s hs
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one,norm_mul,r9_exp_norm (zero_lt_one.trans (b.hp i hi)),neg_re]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hp.le (by linarith [hs.1])) (norm_nonneg _))

theorem r12_euler_ne (b : R10Bad) (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    r12Euler b χ s ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i hi
  have hp : (1:ℝ) < b.p i := by exact_mod_cast b.hp i hi
  have ha : ‖b.α i*χ (b.p i)‖ ≤ b.p i := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans (b.ha i hi)
  have ht : ‖b.α i*χ (b.p i)*r9Exp (b.p i) (-s)‖ < 1 := by
    rw [norm_mul,r9_exp_norm (zero_lt_one.trans (b.hp i hi)),neg_re]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ha (by positivity)) ?_
    rw [mul_comm,← Real.rpow_add_one (by positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith)
  intro he
  rw [← sub_eq_zero.mp he,norm_one] at ht
  exact lt_irrefl _ ht

theorem r12_gamma_diff (ρ : ι → ℂ) :
    Differentiable ℂ (fun s => (r12Gamma ρ s)⁻¹) := by
  simp only [r12Gamma,← prod_inv_distrib]
  exact Differentiable.fun_finsetProd (fun i _ =>
    differentiable_Gammaℝ_inv.comp (differentiable_id.add (differentiable_const (ρ i))))

theorem r12_gamma_order (ρ : ι → ℂ) :
    R12Order (fun s => (r12Gamma ρ s)⁻¹) := by
  simp only [r12Gamma,← prod_inv_distrib]
  exact R12Order.prod (F := fun i s => (Gammaℝ (s+ρ i))⁻¹) univ fun _ _ => r12_order_real_inverse _

theorem r12_gamma_ne {ρ : ι → ℂ} {δ : ℝ} (h : ∀ i, R10NoPole (ρ i) δ)
    (t : ℝ) : r12Gamma ρ (r9Line (1+δ) t) ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _ hi
  obtain ⟨n,hn⟩ := Gammaℝ_eq_zero_iff.mp hi
  have he := congrArg Complex.re hn
  simp only [add_re,r9_line_re,neg_re,mul_re,natCast_re,natCast_im] at he
  norm_num at he
  exact h i n (by linarith)

theorem r12_conj_line (σ t : ℝ) : conj (r9Line σ t) = r9Line σ (-t) := by
  simp [r9Line]

theorem r12_conj_exp (n : ℕ) (z : ℂ) : conj (r9Exp n z) = r9Exp n (conj z) := by
  rw [r9Exp,← Complex.exp_conj,map_mul,conj_ofReal,r9Exp]

theorem r12_euler_ratio (b : R10Bad) (χ : DirichletCharacter ℂ q) (δ t : ℝ) :
    r12Euler b χ (r9Line (-δ) t) / conj (r12Euler b χ (r9Line (1+δ) t)) =
      r10Euler b χ δ t := by
  rw [r12Euler,r12Euler,map_prod,← prod_div_distrib]
  apply prod_congr rfl
  intro i _
  rw [map_sub,map_one,map_mul,r12_conj_exp,map_neg,r12_conj_line,r10Removed]
  rw [show -r9Line (-δ) t = r9Line δ (-t) by simp [r9Line,add_comm],
    show -r9Line (1+δ) (-t) = r9Line (-1-δ) t by unfold r9Line; push_cast;ring]

theorem r12_gamma_dual (ρ : ι → ℂ) (δ t : ℝ) :
    conj (r12Gamma ρ (r9Line (1+δ) t)) = r10RealFactor ρ δ t := by
  rw [r12Gamma,map_prod]
  apply prod_congr rfl
  intro i _
  rw [← Gammaℝ_conj,map_add,r12_conj_line,add_comm,r10DualGamma]

theorem r12_gamma_ratio (ρ : ι → ℂ) (δ t : ℝ) :
    r10RealFactor ρ δ t * (r12Gamma ρ (r9Line (-δ) t))⁻¹ =
      ∏ i, r10GammaRatio (ρ i) δ t := by
  rw [← div_eq_mul_inv,r10RealFactor,r12Gamma,← prod_div_distrib]
  apply prod_congr rfl
  intro i _
  rw [r10GammaRatio,add_comm (ρ i)]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R12LocalSeries

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open Complex
open scoped Topology

variable {q N : ℕ} {a : ℕ → R8Pair → ℂ}

theorem r12_series_diff (ha : R8Absolute N a) (χ : DirichletCharacter ℂ q) :
    DifferentiableOn ℂ (r9L N a χ) {s : ℂ | 1 < s.re} := by
  intro s hs
  obtain ⟨u,hu,hu'⟩ := exists_between (show 1 < s.re from hs)
  have ho : IsOpen {z : ℂ | u < z.re} := isOpen_lt continuous_const continuous_re
  have hd : DifferentiableOn ℂ (r9L N a χ) {z : ℂ | u < z.re} := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (F := fun v : R8Factors N => fun z => r9LTerm a χ z v) (ha.global hu) ?_ ho ?_
    · intro v
      unfold r9LTerm r9Exp
      fun_prop
    intro v z hz
    have hn : (1:ℝ) ≤ r8Number v := by exact_mod_cast r8_number_pos v
    have hb := r9_term_norm a χ z.re z.im v
    rw [show r9Line z.re z.im = z from re_add_im z] at hb
    exact hb.trans (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hn (le_of_lt hz)))
  exact (hd.differentiableAt (ho.mem_nhds hu')).differentiableWithinAt

theorem r12_series_ext (ha : R8Absolute N a) (χ : DirichletCharacter ℂ q) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {c : ℝ} (he : ∀ z : ℂ, c < z.re → f z = r9L N a χ z) :
    ∀ z : ℂ, 1 < z.re → f z = r9L N a χ z := by
  have ho : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
  have hc : IsOpen {z : ℂ | c < z.re} := isOpen_lt continuous_const continuous_re
  let s := r9Line (max c 1 + 1) 0
  have hs : 1 < s.re := by unfold s; rw [r9_line_re]; linarith [le_max_right c 1]
  have hs' : c < s.re := by unfold s; rw [r9_line_re]; linarith [le_max_left c 1]
  have he' : f =ᶠ[𝓝 s] r9L N a χ :=
    (eventually_mem_set.mpr (hc.mem_nhds hs')).mono he
  have ht := (hf.differentiableOn.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    ((r12_series_diff ha χ).analyticOnNhd ho) (convex_halfSpace_re_gt 1).isPreconnected hs he'
  exact fun _ hz => ht hz

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R12LocalWindow

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open Complex MeasureTheory
open scoped FourierTransform Topology

def r12Base (y : ℝ) := (r5DispersionTest (Real.exp (-y)):ℂ)
def r12Integrand (s : ℂ) (y : ℝ) := r12Base y * Complex.exp ((-(y:ℂ))*s)
def r12Major (A y : ℝ) := ‖r12Base y‖ * Real.exp (|y| * A)
def r12Window (s : ℂ) := (1/(2*Real.pi):ℂ)*(∫ y : ℝ, r12Integrand s y)

theorem r12_base_cont : Continuous r12Base :=
  Complex.continuous_ofReal.comp (r5DispersionTest_contDiff.continuous.comp
    (show Continuous fun y : ℝ => Real.exp (-y) by fun_prop))

theorem r12_base_compact {E : Type} [Zero E] {f : ℝ → E}
    (h : ∀ y, r12Base y = 0 → f y = 0) : HasCompactSupport f := by
  apply HasCompactSupport.of_support_subset_isCompact r9_finite_log_compact
  intro y hy
  apply subset_tsupport r9FiniteLog
  exact mul_ne_zero (show r12Base y ≠ 0 from fun he => hy (h _ he))
    (by exact_mod_cast (Real.exp_pos (-(5*y))).ne')

theorem r12_integrand_cont (s : ℂ) : Continuous (r12Integrand s) :=
  r12_base_cont.mul (by fun_prop)

theorem r12_integrand_int (s : ℂ) : Integrable (r12Integrand s) :=
  (r12_integrand_cont s).integrable_of_hasCompactSupport
    (r12_base_compact fun _ h => by simp [r12Integrand,h])

theorem r12_major_cont (A : ℝ) : Continuous (r12Major A) :=
  r12_base_cont.norm.mul (by fun_prop)

theorem r12_integrand_bound {s : ℂ} {A : ℝ} (hs : |s.re| ≤ A) (y : ℝ) :
    ‖r12Integrand s y‖ ≤ r12Major A y := by
  rw [r12Integrand,r12Major,norm_mul,norm_exp]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  simp only [Complex.mul_re,neg_re,neg_im,ofReal_re,ofReal_im,neg_zero,zero_mul,sub_zero]
  refine le_trans (le_abs_self _) ?_
  rw [abs_mul,abs_neg]
  exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)

theorem r12_window_diff : Differentiable ℂ r12Window := by
  apply Differentiable.const_mul
  intro s
  let D (z : ℂ) (y : ℝ) := r12Integrand z y * (-(y:ℂ))
  let B (y : ℝ) := r12Major (‖s‖+1) y * |y|
  have hD : Continuous (D s) := (r12_integrand_cont s).mul (by fun_prop)
  have hB : Continuous B := (r12_major_cont _).mul continuous_abs
  have hi : Integrable B := hB.integrable_of_hasCompactSupport
    (r12_base_compact fun _ h => by simp [B,r12Major,h])
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := r12Integrand) (F' := D)
    (Metric.ball_mem_nhds s zero_lt_one) (Eventually.of_forall fun z =>
      (r12_integrand_cont z).aestronglyMeasurable) (r12_integrand_int s)
    hD.aestronglyMeasurable (ae_of_all _ ?_) hi (ae_of_all _ ?_)).2.differentiableAt
  · intro y z hz
    have hh := (abs_re_le_norm z).trans (norm_lt_of_mem_ball hz).le
    unfold D; rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (r12_integrand_bound hh y) (abs_nonneg _)
  · intro y z _
    have hd : HasDerivAt (fun x : ℂ => (-(y:ℂ))*x) (-(y:ℂ)) z := by
      simpa using (hasDerivAt_id' z).const_mul (-(y:ℂ))
    simpa only [r12Integrand,D,mul_assoc] using hd.cexp.const_mul (r12Base y)

theorem r12_window_order : R12Order r12Window := by
  have hi : Integrable (r12Major 5) :=
    (r12_major_cont _).integrable_of_hasCompactSupport
      (r12_base_compact fun _ h => by simp [r12Major,h])
  apply r12_order_bound (‖(1/(2*Real.pi):ℂ)‖*(∫ y : ℝ, r12Major 5 y))
  filter_upwards [r12_re] with s hs
  rw [r12Window,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact norm_integral_le_of_norm_le hi (ae_of_all _ (r12_integrand_bound
    (abs_le.mpr ⟨by linarith [hs.1],hs.2.le⟩)))

theorem r12_window_line (σ t : ℝ) :
    r12Window (r9Line σ t) = r10FiniteKernel σ t := by
  rw [r12Window,r10FiniteKernel,r9DensityKernel,r9Dilate,
    Real.fourier_real_eq_integral_exp_smul]
  rw [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_ofNat]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro y
  dsimp only
  rw [smul_eq_mul,mul_comm,r12Integrand,r10FiniteLog,mul_assoc,
    Complex.ofReal_exp,← Complex.exp_add]
  rw [show -2*Real.pi*y*(1/(2*Real.pi)*t) = -y*t by field_simp [Real.pi_ne_zero]]
  unfold r12Base r9Line
  congr 2
  push_cast
  ring

theorem r12_window_five (t : ℝ) : r12Window (r9Line 5 t) = r9FiniteKernel t := by
  rw [r12_window_line]
  rfl

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R12LocalComplete

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open Complex
variable {q N A : ℕ} {a : ℕ → R8Pair → ℂ} {ι : Type} [Fintype ι]
  {ρ : ι → ℂ} {χ : DirichletCharacter ℂ q} {b : R10Bad}

structure R12Completed (N : ℕ) (a : ℕ → R8Pair → ℂ) (ρ : ι → ℂ)
    (b : R10Bad) (A : ℕ) (χ : DirichletCharacter ℂ q) where
  H : ℂ → ℂ
  M : ℕ
  w : ℂ
  entire : Differentiable ℂ H
  order : R12Order H
  pos : 0 < M
  conductor : M ≤ A*q^15
  root : ‖w‖ ≤ 1
  series : ∃ c : ℝ, ∀ z : ℂ, c < z.re →
    H z * r12Euler b χ z * (r12Gamma ρ z)⁻¹ = r9L N a χ z
  fe : ∀ z : ℂ, H z = w * r9Exp M (1/2-z) * conj (H (1-conj z))

namespace R12Completed
variable (x : R12Completed N a ρ b A χ)

def partialH (z : ℂ) := x.H z * r12Euler b χ z
def ordinary (z : ℂ) := x.partialH z * (r12Gamma ρ z)⁻¹

theorem partial_diff : Differentiable ℂ x.partialH :=
  x.entire.mul (r12_euler_diff b χ)

theorem partial_order : R12Order x.partialH :=
  x.order.mul (r12_euler_order b χ)

theorem ordinary_diff : Differentiable ℂ x.ordinary :=
  x.partial_diff.mul (r12_gamma_diff ρ)

theorem ordinary_order : R12Order x.ordinary :=
  x.partial_order.mul (r12_gamma_order ρ)

theorem series_right (ha : R8Absolute N a) (z : ℂ) (hz : 1 < z.re) :
    x.ordinary z = r9L N a χ z := by
  obtain ⟨c,hc⟩ := x.series
  exact r12_series_ext ha χ x.ordinary_diff hc z hz

theorem right (ha : R8Absolute N a) {z : ℂ} (hz : 1 < z.re)
    (hρ : r12Gamma ρ z ≠ 0) :
    x.partialH z = r12Gamma ρ z * r9L N a χ z := by
  rw [← x.series_right ha z hz,ordinary]
  field_simp

theorem dual (ha : R8Absolute N a) {δ : ℝ} (hd : 0 < δ)
    (hp : ∀ i, R10NoPole (ρ i) δ) (t : ℝ) :
    x.partialH (r9Line (-δ) t) = r10Multiplier (r10RealFactor ρ δ) δ b χ x.M x.w t *
      conj (r9L N a χ (r9Line (1+δ) t)) := by
  have hre : 1 < (r9Line (1+δ) t).re := by simp [hd]
  have hH := (eq_div_iff (r12_euler_ne b χ hre)).mpr
    (x.right ha hre (r12_gamma_ne hp t))
  have h₁ : (1:ℂ)-conj (r9Line (-δ) t) = r9Line (1+δ) t := by
    rw [r12_conj_line]
    unfold r9Line
    push_cast
    ring
  have h₂ : (1:ℂ)/2-r9Line (-δ) t = r9Line (1/2+δ) (-t) := by
    unfold r9Line
    push_cast
    ring
  rw [partialH,x.fe,h₁,h₂,hH,map_div₀,map_mul,r12_gamma_dual,
    r10Multiplier,← r12_euler_ratio]
  ring

include x

theorem finite (ha : R8Absolute N a) {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1/2)
    (hp : ∀ i, R10NoPole (ρ i) δ) :
    R11Functional N a r9FiniteKernel (r10CompactFactor ρ δ) δ b A χ := by
  refine ⟨fun z => r12Window z * x.ordinary z,x.M,x.w,
    (r12_window_diff.mul x.ordinary_diff).differentiableOn,
    (r12_window_order.mul x.ordinary_order).growth hd hd',x.pos,x.conductor,x.root,?_,?_⟩
  · intro t
    dsimp only
    rw [r12_window_five,x.series_right ha _ (by norm_num)]
  intro t
  dsimp only
  rw [r12_window_line,ordinary,x.dual ha hd hp,r10Multiplier,r10Multiplier,
    r10CompactFactor,← r12_gamma_ratio]
  ring

theorem real (ha : R8Absolute N a) {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1/2)
    (hp : ∀ i, R10NoPole (ρ i) δ) (hp' : ∀ i, R10NoPole (ρ i) 4) :
    R11Functional N a (r11RealKernel ρ) (r10ScaledReal ρ δ) δ b A χ := by
  let C := (1/(8*Real.pi):ℂ)
  refine ⟨fun z => C * x.partialH z,x.M,x.w,(x.partial_diff.const_mul C).differentiableOn,
    ((r12_order_const C).mul x.partial_order).growth hd hd',x.pos,x.conductor,x.root,?_,?_⟩
  · intro t
    have hΓ := r12_gamma_ne hp' t
    rw [show (1:ℝ)+4 = 5 by norm_num] at hΓ
    dsimp only
    rw [x.right ha (by norm_num) hΓ,r11RealKernel,← mul_assoc]
    rfl
  intro t
  dsimp only
  rw [x.dual ha hd hp,r10Multiplier,r10Multiplier,r10ScaledReal]
  unfold C
  ring

end R12Completed

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R12Local

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open scoped UpperHalfPlane
open BilateralLocal BilateralLocal.Petersson

def R12Twists {ι : Type} [Fintype ι] (N : ℕ) (a : ℕ → R8Pair → ℂ) (ρ : ι → ℂ) : Prop :=
  ∃ (b : R10Bad) (A : ℕ), ∀ᶠ q : ℕ in atTop, q.Prime → ∀ χ : DirichletCharacter ℂ q,
    χ^4 ≠ 1 → Nonempty (R12Completed N a ρ b A (χ^4))

variable {N : ℕ} {t u : ℝ} {a : ℕ → R8Pair → ℂ} {ι : Type} [Fintype ι] {ρ : ι → ℂ}

theorem R12Twists.equations (h : R12Twists N a ρ) {K : ℝ → ℂ} {G : ℝ → ℝ → ℂ}
    (he : ∀ {q A : ℕ} {χ : DirichletCharacter ℂ q} {b : R10Bad},
      R12Completed N a ρ b A χ → ∀ {δ : ℝ}, 0 < δ → δ < 1/2 → (∀ i, R10NoPole (ρ i) δ) →
        R11Functional N a K (G δ) δ b A χ) :
    R11Equations N a K G := by
  obtain ⟨b,A,hq⟩ := h
  obtain ⟨u,hu,hu'⟩ := r11_choice ρ
  refine ⟨b,A,?_⟩
  intro ε hε
  let δ := min ε (min u (1/4))
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ < 1/2 := (min_le_of_right_le (min_le_right u (1/4:ℝ))).trans_lt (by norm_num)
  have hp := hu' δ hd (min_le_of_right_le (min_le_left _ _))
  refine ⟨δ,hd,min_le_left _ _,?_⟩
  filter_upwards [hq] with q hq
  intro hq' χ hχ
  obtain ⟨x⟩ := hq hq' χ hχ
  exact he x hd hd' hp

theorem R12Twists.finite (h : R12Twists N a ρ) (ha : R8Absolute N a) :
    R11Equations N a r9FiniteKernel (r10CompactFactor ρ) :=
  h.equations fun {_ _ _ _} x {_} hd hd' hp => x.finite ha hd hd' hp

theorem R12Twists.real (h : R12Twists N a ρ) (ha : R8Absolute N a)
    (hp' : ∀ i, R10NoPole (ρ i) 4) :
    R11Equations N a (r11RealKernel ρ) (r10ScaledReal ρ) :=
  h.equations fun {_ _ _ _} x {_} hd hd' hp => x.real ha hd hd' hp hp'

def R12FiniteTransfer (N : ℕ) (t : ℝ) : Prop :=
  2 < |t| → ∃ (x : R10FourthSystem N t) (s : ℕ → Finset (Fin 5))
    (m : ℕ) (ρ : Fin m → ℂ),
    r8Extreme (x.α 2) (x.β 2) ∈ s 2 ∧ (∀ i, -1 ≤ (ρ i).re) ∧ R12Twists N (x.out.second s) ρ

def R12ArchTransfer (N : ℕ) (t u : ℝ) : Prop :=
  0 < u → ∃ (x : R10FourthSystem N t) (s : ℕ → Finset (Fin 5)) (w : Finset (Fin 5)),
    0 ∈ w ∧ R12Twists N (x.out.second s) (r10ArchParameters u w)

structure R12Transfer : Prop where
  hol : ∀ N k : ℕ, Odd N → 2 ≤ k → ∀ f : PeterssonCuspSpace N k, f ≠ 0 →
    ∀ t : ℝ, holEigen f t → R12FiniteTransfer N t
  maass : ∀ N : ℕ, Odd N → ∀ (f : ℍ → ℂ) (t u s : ℝ),
    R7Cusp N f t u s → R12FiniteTransfer N t ∧ R12ArchTransfer N t s

theorem R12FiniteTransfer.out (h : R12FiniteTransfer N t) : R11FiniteTransfer N t := by
  intro ht
  obtain ⟨x,s,m,ρ,hi,hρ,h'⟩ := h ht
  exact ⟨x,s,m,ρ,hi,hρ,fun ha _ => h'.finite ha⟩

theorem R12ArchTransfer.out (h : R12ArchTransfer N t u) (hu' : u < 1/2) :
    R11ArchTransfer N t u := by
  intro hu
  obtain ⟨x,s,w,hw,h'⟩ := h hu
  exact ⟨x,s,w,hw,fun ha _ => h'.real ha (r11_right_no_pole hu.le hu' w)⟩

theorem R12Transfer.out (h : R12Transfer) : R11Transfer where
  hol N k hn hk f hf t he := (h.hol N k hn hk f hf t he).out
  maass N hn f t u s h' := by
    obtain ⟨h₁,h₂⟩ := h.maass N hn f t u s h'
    exact ⟨h₁.out,h₂.out h'.range.2⟩

theorem r12_local_of_transfer (h : R12Transfer) : R9Local :=
  r11_local_of_transfer h.out

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11Assemble

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set R9MS

def R11Horizontal {r s : ℕ} {ε : ℤ} (D : R9System r s ε) (hr : 0 < r) : Prop :=
  let _ := D.mΩ
  ∀ P : 𝓢(ℂ,ℂ), IsKuzRadial (P : ℂ → ℂ) →
    ∀ m n : ℕ, 0 < m → ∀ hn : 0 < n, ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)),
    D.p.r11Common D.B D.B' P ε m n u =
      r11SpecGeometric hr (b:=D.w.b) (d:=D.w.d) (s:=s) (by simpa using D.w.hw) P ε m hn u

theorem R11Horizontal.common {r s : ℕ} {ε : ℤ} {D : R9System r s ε}
    {hr : 0 < r} (hs : 0 < s) (hrs : r.Coprime s) (he : |ε| = 1)
    (h : R11Horizontal D hr) :
    let _ := D.mΩ
    D.p.CommonTrace D.B D.B' hr hs hrs ε := by
  let _ := D.mΩ
  dsimp only
  intro P hp m n hm hn
  filter_upwards [h P hp m n hm hn, ae_restrict_mem measurableSet_Ioi] with u hx hu
  exact hx.trans (r11_spec_geometric hr hs hrs (b:=D.w.b) (d:=D.w.d)
    (by simpa using D.w.hw) P hp he hm hn hu)

def R11HeightInputs : Prop :=
  ∀ r s : ℕ, ∀ hr : Odd r, Odd s → r.Coprime s → ∀ ε : ℤ, |ε| = 1 →
    ∀ [NeZero (r*s)], ∃ D : R9System r s ε, let _ := D.mΩ; D.w.PairInput PhysicalPair ∧
      (ε = 1 → D.e.HolComplete) ∧ R11Horizontal D hr.pos

set_option maxHeartbeats 1300000 in
theorem R11HeightInputs.classical (hl : R9Local) (ht : R11HeightInputs) : R7ClassicalTrace := by
  intro r s hr hs hc ε he h0
  obtain ⟨D,hg,hcpl,hi⟩ := ht r s hr hs hc ε he
  let _ := D.mΩ
  let _ := D.mS
  have hh : D.w.PairInput GreenPair := fun b d => PhysicalPair.greenPair (hg b d)
  let a := D.w.incoming (D.w.family hh)
  let j := D.e.joint he
  have hn : Odd (r*s) := hr.mul hs
  obtain ⟨t,hm⟩ := a.channels.modes he j a.modes
  obtain ⟨⟨wL⟩,⟨wR⟩⟩ := a.synthesis he (D.w.plancherel hh)
  have hD : ε ≠ 0 := by intro h; simp [h] at he
  refine ⟨D.p.classicalWeak hn hl hm j.d (j.right he) one_ne_zero hD wL wR ?_⟩
  exact (hi.common hs.pos hc he).formula he j (D.p.parameter_weak hn hl hm) wL wR D.w.q
    (fun h => D.e.complete_petersson he (hcpl h))

theorem frozen_of_height_local (hl : R9Local) (ht : R11HeightInputs) : Frozen :=
  r9_local_and_trace hl (r7_kuznetsov_of_classical (ht.classical hl))

theorem frozen_of_height (hl : R12Transfer) (ht : R11HeightInputs) : Frozen :=
  frozen_of_height_local (r12_local_of_transfer hl) ht
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R15SpecWave

-/
section
open MeasureTheory Set
open scoped UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section
namespace R8Spectrum

variable {Ω : Type} [MeasurableSpace Ω] {p : R8Spectrum Ω}
  {N : ℕ} {ε : ℤ} {B : Ω → ℕ → ℂ}

local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.H k₀) := p₀.fH k₀
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) : Fintype p₀.E := p₀.fE
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.shell k₀) := p₀.shellFintype k₀

theorem exc_rangeQuarter (p : R8Spectrum Ω) (h : ∀ i, p.a i ≤ 1/4) (i : p.E) :
    0 ≤ p.a (p.exc i) ∧ p.a (p.exc i) ≤ 1/3 :=
  ⟨(p.excData i).2.2,(h _).trans (by norm_num)⟩

theorem Expansion.discreteQuarter (d : p.Expansion N ε B) (he : ε ≠ 0)
    (h : ∀ i, p.a i ≤ 1/4) (j : ℕ) :
    discreteBand N j B (p.μd j) := by
  unfold μd
  split
  · exact .mk p.hol (fun i : p.shell j => p.ord i) p.exc d.F
      (fun i => d.f i) d.g d.holOrtho (d.ordOrtho _) d.excOrtho
      (fun i => p.u (p.ord i)) (fun i => p.a (p.exc i))
      (p.ord_range j) (p.exc_rangeQuarter h) ε he d.holTable (fun i => d.ordTable i) d.excTable
  · let e : Empty → Ω := Empty.elim
    let g : Empty → ℍ → ℂ := Empty.elim
    have hg : maassFamily N g := by
      refine ⟨fun i => i.elim,fun i => i.elim,fun c => ?_⟩
      simp [maassPacket]
    have hzero : maassBand e = 0 := by simp [maassBand]
    have hD : discreteBand N j B
        (holBand p.hol j + maassBand (fun i : p.shell j => p.ord i) + maassBand e) :=
      .mk p.hol (fun i : p.shell j => p.ord i) e d.F
        (fun i => d.f i) g d.holOrtho (d.ordOrtho _) hg
        (fun i => p.u (p.ord i)) (fun _ => 0) (p.ord_range j) (fun i => i.elim)
        ε he d.holTable (fun i => d.ordTable i) (fun i => i.elim)
    rwa [hzero] at hD

end R8Spectrum
end
end Goldbach.Dyadic2k.HighModulus

open MeasureTheory Set
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section
namespace R8Spectrum

variable {Ω : Type} [MeasurableSpace Ω] (p : R8Spectrum Ω)

theorem K_excQuarter (ε : ℤ) (h : ∀ i, p.a i ≤ 1/4) (i : p.E) :
    R7BesselBand 0 (p.a (p.exc i)) (p.K ε (p.exc i)) := by
  obtain ⟨hw,hu,hl⟩ := p.excData i
  have hh := (h (p.exc i)).trans (by norm_num : (1:ℝ)/4 ≤ 1/4)
  unfold K
  by_cases he : ε = 1
  · simpa only [he,hw,order,hu,Complex.ofReal_zero,zero_add,↓reduceIte]
      using r7_wave_band (R7BesselBand.exceptionalJ _ hl hh rfl)
  · simpa only [K,he,hw,order,hu,Complex.ofReal_zero,zero_add,↓reduceIte]
      using r7_wave_band (R7BesselBand.exceptionalK _ hl hh rfl)

end R8Spectrum
end
end Goldbach.Dyadic2k.HighModulus

open MeasureTheory Set
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section
namespace R8Spectrum

variable {Ω : Type} [MeasurableSpace Ω] (p : R8Spectrum Ω)

local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.H k₀) := p₀.fH k₀
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) : Fintype p₀.E := p₀.fE
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.shell k₀) := p₀.shellFintype k₀

theorem kernel_discQuarter [MeasurableSingletonClass Ω] (ε : ℤ) (h : ∀ i, p.a i ≤ 1/4) (j : ℕ) :
    ∀ᵐ i ∂p.μd j, R7BesselBand j (p.a i) (p.K ε i) := by
  unfold μd
  rw [ae_add_measure_iff,ae_add_measure_iff]
  refine ⟨⟨?_,?_⟩,?_⟩
  · unfold holBand
    refine ae_finsetSum_measure_iff.mpr (fun k hk =>
      ae_finsetSum_measure_iff.mpr (fun i _ => ?_))
    rw [ae_dirac_eq]
    exact Filter.eventually_pure.mpr (p.K_hol ε hk i)
  · unfold maassBand
    refine ae_finsetSum_measure_iff.mpr (fun i _ => ?_)
    rw [ae_dirac_eq]
    exact Filter.eventually_pure.mpr (p.K_ord ε (p.ordData i).1 (p.ordData i).2 i.property)
  · by_cases hj : j = 0
    · subst j
      rw [ite_eq_left rfl]
      unfold maassBand
      refine ae_finsetSum_measure_iff.mpr (fun i _ => ?_)
      rw [ae_dirac_eq]
      exact Filter.eventually_pure.mpr (p.K_excQuarter ε h i)
    · simp [hj]

theorem kernelQuarter [MeasurableSingletonClass Ω] (ε : ℤ) (h : ∀ i, p.a i ≤ 1/4) (j : ℕ) :
    ∀ᵐ i ∂(p.μd j + p.μc j), R7BesselBand j (p.a i) (p.K ε i) :=
  ae_add_measure_iff.mpr ⟨p.kernel_discQuarter ε h j,p.kernel_wave ε j⟩

end R8Spectrum
end
end Goldbach.Dyadic2k.HighModulus

open MeasureTheory Set
open scoped ComplexConjugate ContDiff
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

variable {φ : ℝ → ℂ} {X : ℝ}

theorem r8_spectral_decayQuarter (hx : 0 < X) (hφ : ContDiff ℝ ∞ φ)
    (hs : Function.support φ ⊆ Icc (-8:ℝ) 8) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ (j : ℕ) (a : ℝ) (K : ℝ → ℂ), R7BesselBand j a K →
      a ≤ 1/4 → ‖r7SpectralIntegral X φ K‖ ≤ W / ((2:ℝ)^j)^6 := by
  obtain ⟨C,hC,hb⟩ := r8_four_derivatives hφ 4
  obtain ⟨A,hA,ha⟩ := r7_kernel_bands
  let Z := max 1 ((4*Real.pi/X)^2)
  have hZ : 1 ≤ Z := le_max_left _ _
  have hconst : 0 ≤ r7KernelConstant := (by norm_num : (0:ℝ) ≤ 1024).trans r7_kernel_constant
  refine ⟨r7KernelConstant*C*(A*(1+|Real.log X|)^1*Z^(1/4:ℝ))*(1+X)^4,by positivity,?_⟩
  intro j a K hk hθ
  unfold r7SpectralIntegral
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · apply (r7_kernel_decay hx.le hC (by positivity) hφ hs hb (ha j a K hk X hx)).trans
    have ht := Real.rpow_le_rpow_of_exponent_le hZ hθ
    gcongr
  · intro u hu
    have h : φ u = 0 := not_ne_iff.mp (fun he => hu (hs he))
    rw [h,zero_mul]

namespace R8Spectrum
variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {p : R8Spectrum Ω}
  {N : ℕ} [NeZero N] {ε εD : ℤ} {B : Ω → ℕ → ℂ}

theorem sieveQuarter (ha : ∀ i, p.a i ≤ 1/4) (d : p.Expansion N εD B)
    (hd : εD ≠ 0) (w : R7Synthesis N ε p.ν p.u B)
    {M Y : ℝ} (hM : 1 ≤ M) (hY : Y ≤ M*N) (j : ℕ) :
    spectralSieve (p.μd j + p.μc j) B (2^j * (discreteCost M + continuousCore*(1+M)))
      (2^(2*j)) N Y := by
  rw [mul_add]
  have he : ε ≠ 0 := by intro h; simpa [h] using w.sign
  exact ((d.discreteQuarter hd ha j).sieve hM hY).add
    ((w.analysis.cut (r7_wave_cut_le p.ν p.u j)).sieve he
      (r7_wave_cut_upper p.ν p.mu j) hM hY)

end R8Spectrum
end
end Goldbach.Dyadic2k.HighModulus

open MeasureTheory Set
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section
namespace R8Spectrum

variable {Ω : Type} [MeasurableSpace Ω] (p : R8Spectrum Ω)
  {N m n : ℕ} {εD εD' : ℤ} {B B' : Ω → ℕ → ℂ} {X : ℝ} {φ : ℝ → ℂ}
  {T : (ℝ → ℂ) → ℂ}

theorem term_exceptionalQuarter (B B' : Ω → ℕ → ℂ) (ε : ℤ) (hm : 0 < m) (hn : 0 < n)
    (hT : ∀ K, T K = r7SpectralIntegral X φ K) (ha : ∀ i, p.a i ≤ 1/4) (i : p.E) :
    p.term B B' ε X φ m n (p.exc i) = p.exceptionalTerm B B' T ε m n (p.exc i) := by
  obtain ⟨hw,hu,hl⟩ := p.excData i
  have h : p.K ε (p.exc i) =
      r7WaveKernel (r8WaveBessel ε ((p.a (p.exc i):ℂ)*Complex.I)) := by
    funext x
    simp [K,hw,order,hu,r8WaveBessel]
  have hp : 0 < Real.cos (Real.pi*p.a (p.exc i)) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos],by nlinarith [Real.pi_pos,ha (p.exc i)]⟩
  unfold term exceptionalTerm r8RhoTerm
  rw [h,r7_wave_factor hm hn (hp := hp)]
  simp only [hT]

end R8Spectrum
end
end Goldbach.Dyadic2k.HighModulus

open MeasureTheory Set
open scoped ComplexConjugate ContDiff
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section
namespace R8Spectrum

variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (p : R8Spectrum Ω)
  {N : ℕ} [NeZero N] {εL εR εD εD' : ℤ} {B B' : Ω → ℕ → ℂ}

theorem absoluteQuarter (ha : ∀ i, p.a i ≤ 1/4)
    (dL : p.Expansion N εD B) (dR : p.Expansion N εD' B')
    (hD : εD ≠ 0) (hD' : εD' ≠ 0)
    (wL : R7Synthesis N εL p.ν p.u B) (wR : R7Synthesis N εR p.ν p.u B')
    (ε : ℤ) {X : ℝ} (hx : 0 < X) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : Function.support φ ⊆ Icc (-8:ℝ) 8) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Integrable (p.term B B' ε X φ m n) p.mass := by
  obtain ⟨W,hW,hb⟩ := r8_spectral_decayQuarter hx hφ hs
  let M := (m:ℝ) + n
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmM : (m:ℝ) ≤ M := by dsimp [M]; simp
  have hnM : (n:ℝ) ≤ M := by dsimp [M]; simp
  have hM : 1 ≤ M := hm'.trans hmM
  have hp : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hY : M ≤ M*N := le_mul_of_one_le_right (by positivity) hp
  let D := discreteCost M + continuousCore*(1+M)
  have h₀ := discreteCost_pos hM
  have h₁ := continuousCore_pos
  have hδ : 0 ≤ D := by unfold D; positivity
  have hK := r7_spectral_integral_measurable (p.K_meas ε) hφ.continuous.measurable X
  rw [← p.total]
  refine (integral_norm_dyadic (Q := 2*W*D*(1+M/N)) ?_).1
  intro j
  refine r8_pair_l1 hW hδ (zero_lt_one.trans_le hp) hm hn hmM hnM
    (sieveQuarter ha dL hD wL hM hY j) (sieveQuarter ha dR hD' wR hM hY j) hK.aestronglyMeasurable ?_
  exact (p.kernelQuarter ε ha j).mono (fun i hi => hb j _ _ hi (ha i))

end R8Spectrum
end
end Goldbach.Dyadic2k.HighModulus

open MeasureTheory Set
open scoped ComplexConjugate ContDiff
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section
namespace R8Spectrum

variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (p : R8Spectrum Ω)
  {N : ℕ} [NeZero N] {εL εR εD εD' : ℤ} {B B' : Ω → ℕ → ℂ}

local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.H k₀) := p₀.fH k₀
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) : Fintype p₀.E := p₀.fE

theorem series_eqQuarter (ha : ∀ i, p.a i ≤ 1/4)
    (dL : p.Expansion N εD B) (dR : p.Expansion N εD' B')
    (hD : εD ≠ 0) (hD' : εD' ≠ 0)
    (wL : R7Synthesis N εL p.ν p.u B) (wR : R7Synthesis N εR p.ν p.u B')
    (ε : ℤ) {X : ℝ} (hx : 0 < X) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : Function.support φ ⊆ Icc (-8:ℝ) 8) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {T : (ℝ → ℂ) → ℂ} (hT : ∀ K, T K = r7SpectralIntegral X φ K) :
    series dL dR T ε m n =
      ∫ i, r7SpectralIntegral X φ (p.K ε i) * (conj (B i m)*B' i n) ∂p.mass := by
  have hi := p.absoluteQuarter ha dL dR hD hD' wL wR ε hx hφ hs hm hn
  refine Eq.trans ?_ (p.mass_integral hi).symm
  unfold series
  refine congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg₂ (·+·) ?_ ?_) ?_) ?_
  · by_cases he : ε = 1
    · rw [ite_eq_left he]
      refine tsum_congr (fun k => Finset.sum_congr rfl (fun i _ => ?_))
      rw [p.term_hol dL dR ε hm hn hT _ k.property,ite_eq_left he]
    · rw [ite_eq_right he]
      symm
      refine (tsum_congr ?_).trans (show (∑' _ : {k : ℕ | 2 ≤ k}, (0:ℂ)) = 0 from tsum_zero)
      intro k
      exact Finset.sum_eq_zero fun i _ =>
        (p.term_hol dL dR ε hm hn hT _ k.property i).trans (ite_eq_right he)
  · refine tsum_congr fun i => ?_
    exact (p.term_regular B B' ε hm hn hT (p.ordData i).1 (p.ordData i).2).symm
  · exact Finset.sum_congr rfl fun i _ => (p.term_exceptionalQuarter B B' ε hm hn hT ha i).symm
  · exact integral_congr_ae (p.waveData.mono fun _ hi =>
      (p.term_regular B B' ε hm hn hT hi.1 hi.2).symm)

theorem series_absoluteQuarter (ha : ∀ i, p.a i ≤ 1/4)
    (dL : p.Expansion N εD B) (dR : p.Expansion N εD' B')
    (hD : εD ≠ 0) (hD' : εD' ≠ 0)
    (wL : R7Synthesis N εL p.ν p.u B) (wR : R7Synthesis N εR p.ν p.u B')
    (ε : ℤ) {X : ℝ} (hx : 0 < X) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : Function.support φ ⊆ Icc (-8:ℝ) 8) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {T : (ℝ → ℂ) → ℂ} (hT : ∀ K, T K = r7SpectralIntegral X φ K) :
    Summable (fun k : {k : ℕ | 2 ≤ k} => ∑ i, ‖holTerm dL dR T m n k i‖) ∧
    Summable (fun i => ‖p.regularTerm B B' T ε m n (p.ord i)‖) ∧
    Integrable (p.regularTerm B B' T ε m n) p.ν := by
  obtain ⟨hh,_,_⟩ := p.mass_summable (p.absoluteQuarter ha dL dR hD hD' wL wR 1 hx hφ hs hm hn)
  obtain ⟨_,ho,hw⟩ := p.mass_summable (p.absoluteQuarter ha dL dR hD hD' wL wR ε hx hφ hs hm hn)
  refine ⟨hh.congr (fun k => Finset.sum_congr rfl (fun i _ => ?_)),
    ho.congr (fun i => ?_),hw.congr (p.waveData.mono (fun i hi => ?_))⟩
  · rw [p.term_hol dL dR 1 hm hn hT _ k.property,ite_eq_left rfl]
  · rw [p.term_regular B B' ε hm hn hT (p.ordData i).1 (p.ordData i).2]
  · exact p.term_regular B B' ε hm hn hT hi.1 hi.2

end R8Spectrum
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R15SpecCommon

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set R9MS
open scoped ContDiff
namespace R8Spectrum
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.H k₀) := p₀.fH k₀
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) : Fintype p₀.E := p₀.fE
variable {Ω : Type} [MeasurableSpace Ω] {p : R8Spectrum Ω}
  {r s : ℕ} {ε : ℤ} {B B' : Ω → ℕ → ℂ}

theorem r11_log_absQuarter [MeasurableSingletonClass Ω] [NeZero (r*s)] {εL εR : ℤ}
    (he : |ε| = 1) (j : p.Joint (r*s) ε B B') (ha : ∀ i, p.a i ≤ 1/4)
    (wL : R7Synthesis (r*s) εL p.ν p.u B) (wR : R7Synthesis (r*s) εR p.ν p.u B')
    {X : ℝ} (hx : 0 < X) {φ : ℝ → ℂ} (hd : ContDiff ℝ ∞ φ)
    (hφ : Function.support φ ⊆ Icc (-8:ℝ) 8)
    {g : ℝ → ℂ} {a b : ℝ} (hg : ContDiff ℝ ∞ g) (h0 : 0 < a) (hab : a ≤ b)
    (hg₀ : ∀ x ∉ Icc a b, g x = 0) (heq : ∀ x > 0, φ (Real.log (x/X)) = r9Profile g x)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    p.R11Abs B B' (kuzRadialTestInverse g hg h0 hg₀) ε m n := by
  have hD : ε ≠ 0 := by intro h; simp [h] at he
  have ht (K : ℝ → ℂ) : (∫ x in Icc a b, g x * K x) = r7SpectralIntegral X φ K := by
    rw [← r9_profile_transform h0 hg₀,← r9_transform_agree
      (Φ:=fun x => φ (Real.log (x/X))) heq, r8_transform_log hx hφ]
  obtain ⟨_,hh,hi⟩ := p.series_absoluteQuarter ha j.d (j.right he) one_ne_zero hD wL wR ε hx hd hφ hm hn
    (T:=fun K => ∫ x in Icc a b, g x * K x) ht
  have ho (i : Ω) := r10_product r10_positive ε B B' hg h0 hab hg₀ hm hn (p.u i:ℂ)
    (by simp) i (Real.cosh_pos (Real.pi*p.u i))
  exact ⟨hh.congr fun i => congrArg norm (ho (p.ord i)).symm,
    hi.congr (Eventually.of_forall fun i => (ho i).symm)⟩

end R8Spectrum
end
end Goldbach.Dyadic2k.HighModulus

open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set R9MS
open scoped ContDiff
namespace R8Spectrum
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.H k₀) := p₀.fH k₀
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) : Fintype p₀.E := p₀.fE
variable {Ω : Type} [MeasurableSpace Ω] {p : R8Spectrum Ω}
  {r s : ℕ} {ε : ℤ} {B B' : Ω → ℕ → ℂ}

set_option maxHeartbeats 1300000 in
theorem CommonTrace.formulaQuarter [MeasurableSingletonClass Ω] [NeZero (r*s)] {εL εR : ℤ}
    {hr : 0 < r} {hs : 0 < s} {hrs : r.Coprime s}
    (he : |ε| = 1) (j : p.Joint (r*s) ε B B') (ha : ∀ i, p.a i ≤ 1/4)
    (wL : R7Synthesis (r*s) εL p.ν p.u B) (wR : R7Synthesis (r*s) εR p.ν p.u B')
    (q : R9Plane p.ν)
    (hpet : ε = 1 → R9Petersson j.d (j.right he) hs hrs)
    (h : p.CommonTrace B B' hr hs hrs ε) :
    p.Formula r s ε B B' := by
  have hD : ε ≠ 0 := by intro h; simp [h] at he
  have hex (i : p.E) : p.a (p.exc i) < 1/2 := (ha _).trans_lt (by norm_num)
  intro X hx φ hd hφ m n hm hn
  rw [← r8_matrix_geom,← p.series_eqQuarter ha j.d (j.right he) one_ne_zero hD wL wR ε hx hd hφ hm hn
    (r8_transform_log hx hφ)]
  obtain ⟨g,a,b,hg,h0,hab,hg₀,heq⟩ := (r8_test_log hx hd hφ).inverse
  have hP : IsKuzRadial (kuzRadialTestInverse g hg h0 hg₀ : ℂ → ℂ) := by
    unfold kuzRadialTestInverse
    rw [SchwartzMap.fourierInv_coe]
    exact (isKuzRadial_frequency _ _ _ _).fourierInv
  have hat := r11_log_absQuarter he j ha wL wR hx hd hφ hg h0 hab hg₀ heq hm hn
  have hw := h.integrate he hex q hP hm hn hat
  rw [r10_series r10_positive ε B B' hg h0 hab hg₀ hm hn hex,
    (r10_orbital_sum hs hrs hr ε hm hn hg h0 hab hg₀).2,r10_center hg h0 hg₀] at hw
  rw [r9_geom_agree heq hr ε hm hn,r9_transform_agree heq]
  rw [← show r8Transform (r9Profile g) = _ from funext (r9_profile_transform h0 hg₀)] at hw
  unfold series
  rw [add_assoc,add_assoc,← add_assoc (∑' i : p.I, _)]
  change _ = _ + p.waveSeries B B' (r8Transform (r9Profile g)) ε m n
  rw [hw]
  by_cases hp : ε = 1
  · simp only [hp,ite_true]
    have hh := r9_hol_disk j.d (j.right he) hs hrs hr (hpet hp) hm hn h0 hab hg.continuous hg₀
    unfold r9Profile
    rw [hh]
    ring
  · simp [hp]

end R8Spectrum
end
end Goldbach.Dyadic2k.HighModulus

open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

namespace R8Spectrum

variable {Ω : Type} [MeasurableSpace Ω] (p : R8Spectrum Ω)
  {r s : ℕ} [NeZero (r*s)] {ε εL εR εD εD' : ℤ}
  {B B' : Ω → ℕ → ℂ} {t : Ω → ℝ}

def classicalQuarter [MeasurableSingletonClass Ω] (ha : ∀ i, p.a i ≤ 1/4)
    (hm : ∀ i, R7ModePair (r*s) (B i) (B' i) (t i) (p.a i))
    (dL : p.Expansion (r*s) εD B) (dR : p.Expansion (r*s) εD' B')
    (hD : εD ≠ 0) (hD' : εD' ≠ 0)
    (wL : R7Synthesis (r*s) εL p.ν p.u B) (wR : R7Synthesis (r*s) εR p.ν p.u B')
    (hf : p.Formula r s ε B B') : R7Classical r s ε := by
  refine ⟨Ω,inferInstance,inferInstance,p.μd,p.μc,p.ν,B,B',t,p.a,p.u,εL,εR,p.K ε,hm,
    dL.discreteQuarter hD ha,dR.discreteQuarter hD' ha,r7_wave_cut_le p.ν p.u,
    r7_wave_cut_upper p.ν p.mu,wL,wR,p.K_meas_exp ε,p.kernelQuarter ε ha,?_⟩
  intro _ X hx φ hφ hs m n hm' hn'
  rw [p.total]
  exact hf X hx φ hφ hs m n hm' hn'

end R8Spectrum

open Set R9MS

def R15ClassicalTrace : Prop :=
  ∀ r s : ℕ, Odd r → Odd s → r.Coprime s →
    ∀ ε : ℤ, |ε| = 1 → ∀ [NeZero (r*s)], ∃ P : R7Classical r s ε, ∀ i, P.a i ≤ 1/4

theorem R15ClassicalTrace.classical (h : R15ClassicalTrace) : R7ClassicalTrace := by
  intro r s hr hs hc ε he h0
  obtain ⟨P,_⟩ := h r s hr hs hc ε he
  exact ⟨P⟩

set_option maxHeartbeats 1300000 in
theorem R9System.classicalQuarter {r s : ℕ} {ε : ℤ} [NeZero (r*s)] (D : R9System r s ε)
    (hr : Odd r) (hs : Odd s) (hc : r.Coprime s) (he : |ε| = 1)
    (ha : let _ := D.mΩ; ∀ i, D.p.a i ≤ 1/4)
    (hg : let _ := D.mΩ; D.w.PairInput PhysicalPair)
    (hcpl : let _ := D.mΩ; ε = 1 → D.e.HolComplete) (hi : R11Horizontal D hr.pos) :
    ∃ P : R7Classical r s ε, ∀ i, P.a i ≤ 1/4 := by
  let _ := D.mΩ
  let _ := D.mS
  have hh : D.w.PairInput GreenPair := fun b d => PhysicalPair.greenPair (hg b d)
  let a := D.w.incoming (D.w.family hh)
  let j := D.e.joint he
  obtain ⟨t,hm⟩ := a.channels.modes he j a.modes
  obtain ⟨⟨wL⟩,⟨wR⟩⟩ := a.synthesis he (D.w.plancherel hh)
  have hD : ε ≠ 0 := by intro h; simp [h] at he
  refine ⟨D.p.classicalQuarter ha hm j.d (j.right he) one_ne_zero hD wL wR ?_,ha⟩
  exact (hi.common hs.pos hc he).formulaQuarter he j ha wL wR D.w.q
    (fun h => D.e.complete_petersson he (hcpl h))

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R14Rows

-/
section
open Complex Filter MeasureTheory Set
open scoped UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus.R14
open R10Petersson BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

abbrev Weight (N : ℕ) := ZMod N → ZMod N → ℂ
variable {N : ℕ} [NeZero N]

def Even (Φ : Weight N) := ∀ c d, Φ (-c) (-d) = Φ c d

def term (Φ : Weight N) (z : ℍ) (s : ℂ) (p : ℤ × ℤ) : ℂ :=
  Φ p.1 p.2 * eisensteinLatticeTerm z s p

def full (Φ : Weight N) (z : ℍ) (s : ℂ) : ℂ :=
  (1/2:ℂ) * ∑' p : ℤ × ℤ, term Φ z s p

def coeff (Φ : Weight N) (c : ZMod N) (m : ℤ) : ℂ :=
  (∑ d : ZMod N, Φ c d * ZMod.stdAddChar ((m:ZMod N)*d)) / N

def avg (Φ : Weight N) (c : ZMod N) := (∑ d : ZMod N, Φ c d) / N

def inTerm (Φ : Weight N) (s : ℂ) := ZMod.completedLFunction (Φ 0) (2*s)
def outTerm (Φ : Weight N) (s : ℂ) := ZMod.completedLFunction (avg Φ) (2*s-1)

abbrev Index := ℕ+ × {m : ℤ // m ≠ 0}

def freq (N : ℕ) (p : Index) : ℝ := (p.1.val:ℝ) * |(p.2.val:ℝ)| / N

def factor (Φ : Weight N) (s : ℂ) (p : Index) : ℂ :=
  2 * coeff Φ p.1.val p.2.val *
    ((|(p.2.val:ℝ)| / ((N:ℝ)*p.1.val) : ℝ):ℂ)^(s-1/2)

def mode (Φ : Weight N) (z : ℍ) (s : ℂ) (p : Index) : ℂ :=
  factor Φ s p * (Real.sqrt z.im : ℂ) *
    eisensteinBesselK (s-1/2) (2*Real.pi*freq N p*z.im) *
    cuspPhase (p.1.val * p.2.val) (z.re / N)

def tail (Φ : Weight N) (z : ℍ) (s : ℂ) := ∑' p : Index, mode Φ z s p

def completed (Φ : Weight N) (z : ℍ) (s : ℂ) : ℂ :=
  inTerm Φ s * (z.im:ℂ)^s + outTerm Φ s * (z.im:ℂ)^(1-s) + tail Φ z s

theorem weight_bound (Φ : Weight N) : ∃ B : ℝ, 0 ≤ B ∧ ∀ c d, ‖Φ c d‖ ≤ B := by
  let f : ZMod N × ZMod N → ℝ := fun p => ‖Φ p.1 p.2‖
  obtain ⟨p,_,h⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨_,norm_nonneg (Φ p.1 p.2),fun c d => h (c,d) (Finset.mem_univ _)⟩

theorem summable_term (Φ : Weight N) (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p => ‖term Φ z s p‖) := by
  obtain ⟨B,_,h⟩ := weight_bound Φ
  refine ((summable_norm_eisensteinLatticeTerm z hs).mul_left B).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun p => ?_)
  rw [term,norm_mul]
  exact mul_le_mul_of_nonneg_right (h _ _) (norm_nonneg _)

end
end Goldbach.Dyadic2k.HighModulus.R14
end

/- Source module R14TwoIndex

-/
section
open Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate MatrixGroups Topology
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson R10Petersson
noncomputable section
namespace R14
namespace Two

abbrev Row := ℤ × ℤ

def A (p : Row) : Row := (2*p.1,p.2)
def B (p : Row) : Row := (p.1,2*p.2)
def C (p : Row) : Row := (p.1,p.1+2*p.2)
def D (p : Row) : Row := (2*p.1,2*p.2)

theorem via {g : Row → Row} (hg : Function.Injective g) (f : Row → ℂ) :
    (∑' p, f (g p)) = ∑' p, (range g).indicator f p := by
  refine Eq.trans ?_ (hg.tsum_eq (f:=(range g).indicator f) Set.support_indicator_subset)
  exact tsum_congr fun i => (indicator_of_mem (mem_range_self i) f).symm

theorem parity (f : Row → ℂ) (p : Row) :
    (range A).indicator f p + (range B).indicator f p + (range C).indicator f p =
      f p + (range D).indicator f p + (range D).indicator f p := by
  classical
  have ha : p ∈ range A ↔ 2 ∣ p.1 := by
    constructor
    · rintro ⟨x,rfl⟩; exact dvd_mul_right _ _
    · rintro ⟨i,hi⟩; exact ⟨(i,p.2),Prod.ext hi.symm rfl⟩
  have hb : p ∈ range B ↔ 2 ∣ p.2 := by
    constructor
    · rintro ⟨x,rfl⟩; exact dvd_mul_right _ _
    · rintro ⟨i,hi⟩; exact ⟨(p.1,i),Prod.ext rfl hi.symm⟩
  have hc : p ∈ range C ↔ 2 ∣ p.2-p.1 := by
    constructor
    · rintro ⟨x,rfl⟩; exact ⟨x.2,by simp [C]⟩
    · rintro ⟨i,hi⟩; exact ⟨(p.1,i),Prod.ext rfl (by simp [C];omega)⟩
  have hd : p ∈ range D ↔ 2 ∣ p.1 ∧ 2 ∣ p.2 := by
    constructor
    · rintro ⟨x,rfl⟩; exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩
    · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩; exact ⟨(i,j),Prod.ext hi.symm hj.symm⟩
  simp only [Set.indicator,ha,hb,hc,hd]
  split_ifs <;> first | omega | simp

theorem count (f : Row → ℂ) (hf : Summable f) :
    (∑' p, f (A p)) + (∑' p, f (B p)) + (∑' p, f (C p)) =
      (∑' p, f p) + (∑' p, f (D p)) + (∑' p, f (D p)) := by
  have ha : Function.Injective A := by rintro ⟨a,b⟩ ⟨c,d⟩; simp [A]
  have hb : Function.Injective B := by rintro ⟨a,b⟩ ⟨c,d⟩; simp [B]
  have hc : Function.Injective C := by rintro ⟨a,b⟩ ⟨c,d⟩; simp [C]; omega
  have hd : Function.Injective D := by rintro ⟨a,b⟩ ⟨c,d⟩; simp [D]
  rw [via ha,via hb,via hc,via hd,← (hf.indicator _).tsum_add (hf.indicator _),
    ← ((hf.indicator _).add (hf.indicator _)).tsum_add (hf.indicator _),
    ← hf.tsum_add (hf.indicator _),← (hf.add (hf.indicator _)).tsum_add (hf.indicator _)]
  exact tsum_congr (parity f)
end Two
end R14
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R14TwoKernel

-/
section
open Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate MatrixGroups Topology
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson R10Petersson
noncomputable section
namespace R14
namespace Two

  
private theorem dyadicHeckeGL_det_pos (i : Fin 3) : 0 < ((dyadicHeckeGL i).det : ℝ) := by
  change 0 < ((Int.castRingHom ℝ).mapMatrix (dyadicHeckeMatrix i)).det
  rw [← RingHom.map_det, det_dyadicHeckeMatrix]
  norm_num

private theorem dyadicHeckeGL_coe_smul (i : Fin 3) (z : UpperHalfPlane) :
    ((dyadicHeckeGL i • z : UpperHalfPlane) : ℂ) =
      ![2 * (z : ℂ), (z : ℂ) / 2, ((z : ℂ) + 1) / 2] i := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (dyadicHeckeGL_det_pos i)]
  fin_cases i
  · change (2 * (z : ℂ) + 0) / (0 * (z : ℂ) + 1) = 2 * (z : ℂ)
    simp
  · change (1 * (z : ℂ) + 0) / (0 * (z : ℂ) + 2) = (z : ℂ) / 2
    simp
  · change (1 * (z : ℂ) + 1) / (0 * (z : ℂ) + 2) = ((z : ℂ) + 1) / 2
    simp

theorem lattice_scale {z w : ℍ} {p q : Row} (s : ℂ)
    (h : w.im / Complex.normSq (R10Petersson.latticeDenominator w p) =
      2 * (z.im / Complex.normSq (R10Petersson.latticeDenominator z q))) :
    eisensteinLatticeTerm w s p = (2:ℂ)^s * eisensteinLatticeTerm z s q := by
  unfold eisensteinLatticeTerm
  rw [h,Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (by norm_num)
    (div_nonneg z.im_pos.le (Complex.normSq_nonneg _)),Complex.ofReal_ofNat]

theorem first (s : ℂ) (z : ℍ) (p : Row) :
    eisensteinLatticeTerm (dyadicHeckeGL 0 • z) s p = (2:ℂ)^s * eisensteinLatticeTerm z s (A p) := by
  apply lattice_scale
  have he : ((dyadicHeckeGL 0 • z : ℍ) : ℂ) = 2 * (z:ℂ) := dyadicHeckeGL_coe_smul _ _
  have hi : (dyadicHeckeGL 0 • z).im = 2*z.im := by
    change (((dyadicHeckeGL 0 • z : ℍ) : ℂ)).im = _
    rw [he]; simp [Complex.mul_im]
  rw [hi,← mul_div_assoc]
  have hd : R10Petersson.latticeDenominator (dyadicHeckeGL 0 • z) p = R10Petersson.latticeDenominator z (A p) := by
    simp only [R10Petersson.latticeDenominator,he,A,Int.cast_mul,Int.cast_ofNat]; ring
  rw [hd]

theorem half (s : ℂ) {z w : ℍ} {p q : Row} (hi : w.im = z.im/2)
    (hd : R10Petersson.latticeDenominator w p = R10Petersson.latticeDenominator z q / 2) :
    eisensteinLatticeTerm w s p = (2:ℂ)^s * eisensteinLatticeTerm z s q := by
  apply lattice_scale
  rw [hi,hd,Complex.normSq_div,Complex.normSq_ofNat,div_div_eq_mul_div,← mul_div_assoc]
  ring

theorem second (s : ℂ) (z : ℍ) (p : Row) :
    eisensteinLatticeTerm (dyadicHeckeGL 1 • z) s p = (2:ℂ)^s * eisensteinLatticeTerm z s (B p) := by
  have he : ((dyadicHeckeGL 1 • z : ℍ) : ℂ) = (z:ℂ)/2 := dyadicHeckeGL_coe_smul _ _
  apply half
  · change (((dyadicHeckeGL 1 • z : ℍ) : ℂ)).im = _
    rw [he]; norm_num [Complex.div_im,Complex.normSq_apply]
  simp only [R10Petersson.latticeDenominator,he,B,Int.cast_mul,Int.cast_ofNat];ring

theorem third (s : ℂ) (z : ℍ) (p : Row) :
    eisensteinLatticeTerm (dyadicHeckeGL 2 • z) s p = (2:ℂ)^s * eisensteinLatticeTerm z s (C p) := by
  have he : ((dyadicHeckeGL 2 • z : ℍ) : ℂ) = ((z:ℂ)+1)/2 := dyadicHeckeGL_coe_smul _ _
  apply half
  · change (((dyadicHeckeGL 2 • z : ℍ) : ℂ)).im = _
    rw [he]; norm_num [Complex.div_im,Complex.normSq_apply]
  simp only [R10Petersson.latticeDenominator,he,C,Int.cast_add,Int.cast_mul,Int.cast_ofNat];ring

theorem double (s : ℂ) (z : ℍ) (p : Row) :
    eisensteinLatticeTerm z s p = (2:ℂ)^s * ((2:ℂ)^s * eisensteinLatticeTerm z s (D p)) := by
  have he : R10Petersson.latticeDenominator z (D p) = 2 * R10Petersson.latticeDenominator z p := by
    simp only [R10Petersson.latticeDenominator,D,Int.cast_mul,Int.cast_ofNat];ring
  have he' : z.im / Complex.normSq (R10Petersson.latticeDenominator z p) =
      2*(2*(z.im / Complex.normSq (R10Petersson.latticeDenominator z (D p)))) := by
    rw [he,Complex.normSq_mul,Complex.normSq_ofNat,div_mul_eq_div_div];ring
  unfold eisensteinLatticeTerm
  have hx : 0 ≤ z.im / Complex.normSq (R10Petersson.latticeDenominator z (D p)) :=
    div_nonneg z.im_pos.le (Complex.normSq_nonneg _)
  rw [he',Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (by norm_num) (by positivity),
    Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (by norm_num) hx,Complex.ofReal_ofNat]
end Two
end R14
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R14TwoAction

-/
section
open Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate MatrixGroups Topology
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson R10Petersson
noncomputable section
namespace R14
namespace Two

variable {N : ℕ} [NeZero N] {Φ : Weight N} {a : ℂ}

structure Axis (Φ : Weight N) (a : ℂ) : Prop where
  unit : ‖a‖ = 1
  left : ∀ x y, Φ (2*x) y = a * Φ x y
  right : ∀ x y, Φ x (2*y) = a * Φ x y
  shift : ∀ x y, Φ x (x+y) = Φ x y

omit [NeZero N] in
theorem Axis.ne (h : Axis Φ a) : a ≠ 0 := by
  intro hh
  simpa [hh] using h.unit

theorem Axis.all (h : Axis Φ a) (z : ℍ) (s : ℂ) :
    a * full Φ (dyadicHeckeGL 0 • z) s =
      1/2 * ((2:ℂ)^s * ∑' p, term Φ z s (A p)) ∧
    a * full Φ (dyadicHeckeGL 1 • z) s =
      1/2 * ((2:ℂ)^s * ∑' p, term Φ z s (B p)) ∧
    a * full Φ (dyadicHeckeGL 2 • z) s =
      1/2 * ((2:ℂ)^s * ∑' p, term Φ z s (C p)) ∧
    a^2 * full Φ z s = 1/2 * (((2:ℂ)^s)^2 * ∑' p, term Φ z s (D p)) := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold full
    rw [mul_left_comm]
    refine congrArg (fun v : ℂ => 1/2*v) ?_
    rw [← tsum_mul_left,← tsum_mul_left]
    refine tsum_congr fun p => ?_
  · simp only [term,first,A,Int.cast_mul,Int.cast_ofNat,h.left]; ring
  · simp only [term,second,B,Int.cast_mul,Int.cast_ofNat,h.right]; ring
  · simp only [term,third,C,Int.cast_mul,Int.cast_ofNat,Int.cast_add,h.shift,h.right]; ring
  · unfold term
    rw [double s z p]
    simp only [D,Int.cast_mul,Int.cast_ofNat,h.left,h.right];ring

theorem three_mul {x b a f g w : ℂ} (hb : b^2 = 2) (ha : a ≠ 0)
    (hx : x ≠ 0) (hf : a*f = x*(g+w+w)) (hg : a^2*g = x^2*w) :
    b⁻¹ * f = (x/(b*a) + (x/(b*a))⁻¹)*g := by
  have hn : b ≠ 0 := by intro h; simp [h] at hb
  field_simp
  rw [hb]
  linear_combination x*hf - 2*hg

def localRoot (a s : ℂ) := (2:ℂ)^s / ((Real.sqrt 2:ℂ) * a)

theorem Axis.hecke (h : Axis Φ a) {s : ℂ} (hs : 1 < s.re) (z : ℍ) :
    dyadicHeckeOnHalfPlane (fun w => full Φ w s) z =
      (localRoot a s + (localRoot a s)⁻¹)*full Φ z s := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h.all z s
  have hc := count _ (summable_term Φ z hs).of_norm
  rw [dyadicHeckeOnHalfPlane,Fin.sum_univ_three]
  refine three_mul (by norm_cast;exact Real.sq_sqrt (by norm_num)) h.ne
    (Complex.cpow_ne_zero_iff.mpr (.inl (by norm_num)))
    (w:=1/2 * ∑' p, term Φ z s (D p)) ?_ ?_
  · rw [mul_add,mul_add,h₀,h₁,h₂,full]
    linear_combination ((2:ℂ)^s/2)*hc
  · rw [h₃];ring
end Two
end R14
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R14TwoLine

-/
section
open Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate MatrixGroups Topology
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson R10Petersson
noncomputable section
namespace R14
namespace Two

variable {a s : ℂ}

theorem root_unit (ha : ‖a‖ = 1) (hs : s.re = 1/2) : ‖localRoot a s‖ = 1 := by
  have hx : ‖(2:ℂ)^s‖ = Real.sqrt 2 := by
    have h := Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ) < 2) s
    rw [Complex.ofReal_ofNat,hs,← Real.sqrt_eq_rpow] at h
    exact h
  rw [localRoot,norm_div,hx,norm_mul,ha,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),div_self (by positivity)]

theorem eigen_real (ha : ‖a‖ = 1) (hs : s.re = 1/2) :
    ∃ l : ℝ, |l| ≤ 2 ∧ localRoot a s + (localRoot a s)⁻¹ = (l:ℂ) := by
  refine ⟨2*(localRoot a s).re,?_,?_⟩
  · rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num : (0:ℝ) ≤ 2)).trans
      (by rw [root_unit ha hs,mul_one])
  rw [Complex.inv_eq_conj (root_unit ha hs),Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]

def upper : Set ℂ := {s : ℂ | 0 < s.im}

theorem transfer {P Q X : ℂ → ℂ} (hp : DifferentiableOn ℂ P upper)
    (hq : DifferentiableOn ℂ Q upper) (hx : DifferentiableOn ℂ X upper)
    (he : ∀ s : ℂ, 1 < s.re → P s = X s * Q s)
    (hs : 0 < s.im) : P s = X s * Q s := by
  have ho : IsOpen upper := isOpen_lt continuous_const Complex.continuous_im
  have hc : Convex ℝ upper := convex_halfSpace_gt (Complex.imLm.isLinear) _
  let z := (2:ℂ) + Complex.I
  have hz : z ∈ upper := by simp [z,upper]
  have h₁ : 1 < z.re := by norm_num [z]
  have he' : P =ᶠ[𝓝 z] fun v => X v * Q v :=
    (Complex.continuous_re.continuousAt.eventually (lt_mem_nhds h₁)).mono fun v hv => he v hv
  exact (hp.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    ((hx.mul hq).analyticOnNhd ho) hc.isPreconnected hz he' hs

theorem root_diff (ha : a ≠ 0) :
    Differentiable ℂ (fun s => localRoot a s + (localRoot a s)⁻¹) := by
  have hh : Differentiable ℂ (localRoot a) := by
    unfold localRoot
    exact (differentiable_id.const_cpow (.inl (by norm_num : (2:ℂ) ≠ 0))).div_const _
  exact hh.add (hh.inv (fun s => div_ne_zero
    (Complex.cpow_ne_zero_iff.mpr (.inl (by norm_num))) (mul_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne') ha)))

theorem hecke_scale (f : ℍ → ℂ) (z : ℍ) (b : ℂ) :
    dyadicHeckeOnHalfPlane (fun w => b * f w) z = b * dyadicHeckeOnHalfPlane f z := by
  rw [dyadicHeckeOnHalfPlane,dyadicHeckeOnHalfPlane,← Finset.mul_sum,mul_left_comm]

theorem hecke_diff (F : ℍ → ℂ → ℂ) (hf : ∀ z, DifferentiableOn ℂ (F z) upper) (z : ℍ) :
    DifferentiableOn ℂ (fun s => dyadicHeckeOnHalfPlane (fun w => F w s) z) upper := by
  simp only [dyadicHeckeOnHalfPlane,Fin.sum_univ_three]
  exact (((hf _).add (hf _)).add (hf _)).const_mul _
end Two
end R14
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R14Translate

-/
section
open Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate MatrixGroups Topology
namespace Goldbach.Dyadic2k.HighModulus
open R10Petersson
noncomputable section
namespace R14

variable {N : ℕ}

def rowAct (g : SL(2, ℤ)) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1*g 0 0 + p.2*g 1 0,p.1*g 0 1 + p.2*g 1 1)

def translate (Φ : Weight N) (g : SL(2, ℤ)) : Weight N :=
  fun x y => Φ (x*g⁻¹ 0 0 + y*g⁻¹ 1 0) (x*g⁻¹ 0 1 + y*g⁻¹ 1 1)

theorem act_mul (g h : SL(2, ℤ)) (p : ℤ × ℤ) :
    rowAct h (rowAct g p) = rowAct (g*h) p := by
  apply Prod.ext <;> simp only [rowAct,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,
    Fin.sum_univ_two] <;> ring

@[simp] theorem act_one (p : ℤ × ℤ) : rowAct 1 p = p := by
  ext <;> simp [rowAct]

def rowEquivSL (g : SL(2, ℤ)) : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun := rowAct g
  invFun := rowAct g⁻¹
  left_inv p := by rw [act_mul,mul_inv_cancel,act_one]
  right_inv p := by rw [act_mul,inv_mul_cancel,act_one]

theorem translate_cast (Φ : Weight N) (g : SL(2, ℤ)) (p : ℤ × ℤ) :
    translate Φ g p.1 p.2 = Φ (rowAct g⁻¹ p).1 (rowAct g⁻¹ p).2 := by
  simp only [translate,rowAct,Int.cast_add,Int.cast_mul]

theorem Even.translate {Φ : Weight N} (he : Even Φ) (g : SL(2, ℤ)) :
    Even (R14.translate Φ g) := by
  intro x y
  simp only [R14.translate,neg_mul,← neg_add]
  exact he _ _

theorem denom_act (g : SL(2, ℤ)) (z : ℍ) (p : ℤ × ℤ) :
    latticeDenominator (g • z) p * UpperHalfPlane.denom (g : GL (Fin 2) ℝ) z =
    latticeDenominator z (rowAct g p) := by
  have hn : UpperHalfPlane.num (g : GL (Fin 2) ℝ) z = (g 0 0 : ℂ) * z + (g 0 1 : ℂ) := by
    simp [UpperHalfPlane.num, Matrix.SpecialLinearGroup.toGL]
  have hd := UpperHalfPlane.denom_ne_zero (g : GL (Fin 2) ℝ) z
  rw [latticeDenominator,ModularGroup.sl_moeb,UpperHalfPlane.coe_smul_of_det_pos (by simp),hn]
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ hd,modular_denominator,latticeDenominator]
  simp only [rowAct,Int.cast_add,Int.cast_mul];ring

theorem lattice_act (g : SL(2, ℤ)) (z : ℍ) (s : ℂ) (p : ℤ × ℤ) :
    eisensteinLatticeTerm (g • z) s p = eisensteinLatticeTerm z s (rowAct g p) := by
  rw [eisensteinLatticeTerm,eisensteinLatticeTerm,ModularGroup.im_smul_eq_div_normSq,
    ← denom_act,Complex.normSq_mul,div_div, mul_comm (Complex.normSq (UpperHalfPlane.denom _ _))]

theorem full_act [NeZero N] (Φ : Weight N) (g : SL(2, ℤ)) (z : ℍ) (s : ℂ) :
    full Φ (g • z) s = full (translate Φ g) z s := by
  unfold full
  rw [← (rowEquivSL g).tsum_eq (term (translate Φ g) z s)]
  refine congrArg (fun x : ℂ => 1/2*x) (tsum_congr fun p => ?_)
  change term Φ (g • z) s p = term (translate Φ g) z s (rowAct g p)
  rw [term,term,translate_cast,act_mul,mul_inv_cancel,act_one,lattice_act]
end R14
end
end Goldbach.Dyadic2k.HighModulus
end

