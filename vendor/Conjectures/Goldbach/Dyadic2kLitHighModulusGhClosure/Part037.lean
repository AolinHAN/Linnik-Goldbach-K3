import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part036


/- Source module R13MassMean

-/
section
open Matrix MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R13Mass
open BilateralLocal.Petersson
noncomputable section

 

 
theorem oldform_matrix_upperTriangular (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : 0 < M.det) :
    ∃ (U : SL(2, ℤ)) (b d : ℤ), 0 < (Int.gcd (M 0 0) (M 1 0) : ℤ) ∧ 0 < d ∧
      M = U.val * !![(Int.gcd (M 0 0) (M 1 0) : ℤ), b; 0, d] := by
  let g := Int.gcd (M 0 0) (M 1 0)
  have hg : 0 < g := by
    by_contra h
    have h0 : g = 0 := Nat.eq_zero_of_not_pos h
    have h1 := Int.gcd_dvd_left (M 0 0) (M 1 0)
    have h2 := Int.gcd_dvd_right (M 0 0) (M 1 0)
    change (g : ℤ) ∣ M 0 0 at h1
    change (g : ℤ) ∣ M 1 0 at h2
    rw [h0, Nat.cast_zero, zero_dvd_iff] at h1 h2
    rw [Matrix.det_fin_two, h1, h2, zero_mul, mul_zero, sub_self] at hM
    exact (lt_irrefl 0) hM
  obtain ⟨c, d, hcd, hc, hd⟩ := Int.exists_gcd_one hg
  obtain ⟨a, b, hBez⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcd
  let U : SL(2, ℤ) := ⟨!![c, -b; d, a], by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination hBez⟩
  let H := (U⁻¹ : SL(2, ℤ)).val * M
  have hH00 : H 0 0 = (g : ℤ) := by
    dsimp only [H]
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    change a * M 0 0 + -(-b) * M 1 0 = _
    rw [neg_neg]
    linear_combination a * hc + b * hd + (g : ℤ) * hBez
  have hH10 : H 1 0 = 0 := by
    dsimp only [H]
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    change -d * M 0 0 + c * M 1 0 = _
    linear_combination -d * hc + c * hd
  have hDet : H.det = M.det := by dsimp only [H]; rw [Matrix.det_mul, (U⁻¹ : SL(2, ℤ)).property, one_mul]
  have hDiag : (g : ℤ) * H 1 1 = M.det := by
    simpa only [Matrix.det_fin_two, hH00, hH10, mul_zero, sub_zero] using hDet
  have hg' : (0 : ℤ) < g := by exact_mod_cast hg
  have hPos : 0 < H 1 1 := (mul_pos_iff_of_pos_left hg').mp (hDiag.symm ▸ hM)
  have hShape : H = !![(g : ℤ), H 0 1; 0, H 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hH00, hH10]
  refine ⟨U, H 0 1, H 1 1, hg', hPos, ?_⟩
  rw [← hShape]
  change M = U.val * ((U⁻¹ : SL(2, ℤ)).val * M)
  rw [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, one_mul]

theorem horocycle_periodic (N : ℕ) {f : ℍ → ℂ}
    (hf : ∀ (g : Gamma0Perm N) z, f (g • z) = f z) (g : ModularPermGroup) {y : ℝ} (hy : 0 < y) :
    Function.Periodic (fun x => f (g • upperFromCoordinates (x, y))) (N : ℝ) := by
  obtain ⟨a, rfl⟩ := modularPerm_surjective g
  intro x
  simp only [modularPerm_smul]
  have hT : ModularGroup.T ^ (N : ℤ) • upperFromCoordinates (x, y) = upperFromCoordinates (x + (N : ℝ), y) := by
    have hxy (t : ℝ) : upperFromCoordinates (t, y) = ⟨⟨t, y⟩, hy⟩ :=
      UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨t, y⟩) hy
    rw [hxy, hxy]
    apply UpperHalfPlane.ext_re_im
    · rw [ModularGroup.re_T_zpow_smul]
      simp
    · rw [ModularGroup.im_T_zpow_smul]
      rfl
  rw [← hT]
  exact gamma0_pullback_invariant_T_pow N a hf _

variable {N r s : ℕ} {a b c d : ℤ} {f : ℍ → ℂ}

private theorem affine_coord (r b x : ℝ) (hr : 0 < r) {y : ℝ} (hy : 0 < y) :
    oldformAffine r b hr (upperFromCoordinates (x, y)) = upperFromCoordinates (r*x+b, r*y) := by
  have hxy (t v : ℝ) (h : 0 < v) : upperFromCoordinates (t, v) = ⟨⟨t, v⟩, h⟩ :=
    UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨t, v⟩) h
  rw [hxy _ _ hy, hxy _ _ (mul_pos hr hy)]
  apply UpperHalfPlane.ext_re_im
  · change ((r : ℂ) * (⟨x,y⟩ : ℂ) + (b : ℂ)).re = _
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rfl
  · exact oldformAffine_im r b hr _

private theorem affine_mean {F : ℝ → ℂ} {S T u : ℝ}
    (hc : Continuous F) (hp : Function.Periodic F T)
    (hz : (∫ x in (-(1/2):ℝ)..(-(1/2)+T), F x) = 0)
    (hu : 0 < u) (v : ℝ) (m : ℤ) (h : u*S=(m:ℝ)*T) :
    (∫ x in (0:ℝ)..S, F (u*x+v)) = 0 := by
  have h₁ := hp.intervalIntegral_add_zsmul_eq m v (fun a b => hc.intervalIntegrable a b)
  rw [hp.intervalIntegral_add_eq v (-(1/2)),hz,smul_zero,zsmul_eq_mul] at h₁
  have h₂ := intervalIntegral.smul_integral_comp_mul_left (fun x => F (x+v))
    (a := (0:ℝ)) (b := S) u
  rw [Complex.real_smul,mul_zero,intervalIntegral.integral_comp_add_right,
    zero_add, h, add_comm _ v, h₁] at h₂
  exact (mul_eq_zero.mp h₂).resolve_left (Complex.ofReal_ne_zero.mpr hu.ne')

 
 
theorem Basic.matrix_mean_aux (hf : Basic N f) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hM : 0 < M.det) {y : ℝ} (hy : 0 < y) :
    (∫ x in (0:ℝ)..((M.det:ℝ)*N),
      f (oldform_realGL M hM.ne' • upperFromCoordinates (x,y))) = 0 := by
  obtain ⟨U,b,d,hg,hd,hfact⟩ := oldform_matrix_upperTriangular M hM
  let g : ℤ := Int.gcd (M 0 0) (M 1 0)
  change 0 < g at hg
  let H : Matrix (Fin 2) (Fin 2) ℤ := !![g,b;0,d]
  have hH : H.det = g*d := by rw [Matrix.det_fin_two]; simp [H]
  have hH' : H.det ≠ 0 := by rw [hH]; exact mul_ne_zero hg.ne' hd.ne'
  change M = U.val * H at hfact
  have hdet : M.det = g*d := by
    have h := congrArg Matrix.det hfact
    rwa [Matrix.det_mul,U.property,one_mul,hH] at h
  have hGL : oldform_realGL M hM.ne' =
      oldform_realGL U.val (U.property.symm ▸ one_ne_zero) * oldform_realGL H hH' := by
    rw [← oldform_realGL_mul]
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change M.map (Int.castRingHom ℝ) i j = (U.val*H).map (Int.castRingHom ℝ) i j
    rw [hfact]
  let u : ℝ := (g:ℝ)/d
  let v : ℝ := (b:ℝ)/d
  have hu : 0 < u := by dsimp [u]; positivity
  let F (x : ℝ) := f (modularPerm U • upperFromCoordinates (x,u*y))
  have hyp := mul_pos hu hy
  have hF : Continuous F := hf.continuous.comp
    ((continuous_const_smul (modularPerm U)).comp (continuous_horocycle hyp))
  have hact (x : ℝ) : f (oldform_realGL M hM.ne' • upperFromCoordinates (x,y)) =
      F (u*x+v) := by
    rw [hGL, mul_smul, oldform_realGL_SL, oldform_realGL_upperTriangular g b d hg hd,
      affine_coord _ _ _ _ hy]
    rfl
  simp_rw [hact]
  apply affine_mean hF (horocycle_periodic N hf.invariant (modularPerm U) hyp)
    (hf.cuspMean _ _ hyp) hu v (g^2)
  dsimp only [u]
  rw [hdet]
  push_cast
  field_simp [Int.cast_ne_zero.mpr hd.ne']

theorem Basic.matrix_mean (hf : Basic N f) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hM : 0 < M.det) (g : ModularPermGroup) {y : ℝ} (hy : 0 < y) :
    (∫ x in (0:ℝ)..((M.det:ℝ)*N),
      f (oldform_realGL M hM.ne' • (g • upperFromCoordinates (x,y)))) = 0 := by
  obtain ⟨U,rfl⟩ := modularPerm_surjective g
  have hdet : (M * U.val).det = M.det := by rw [Matrix.det_mul,U.property,mul_one]
  have hz := hf.matrix_mean_aux (M * U.val) (by rwa [hdet]) hy
  simp_rw [oldform_realGL_mul M U.val hM.ne' (U.property.symm ▸ one_ne_zero),
    mul_smul,oldform_realGL_SL,hdet] at hz
  exact hz

private theorem mean_of_multiple (hc : Continuous f)
    (hf : ∀ (g : Gamma0Perm N) z, f (g • z) = f z) (g : ModularPermGroup)
    {y : ℝ} (hy : 0 < y) (k : ℤ) (hk : k ≠ 0)
    (hz : (∫ x in (0:ℝ)..((k:ℝ)*N), f (g • upperFromCoordinates (x,y))) = 0) :
    (∫ x in (-(1/2):ℝ)..(-(1/2)+(N:ℝ)), f (g • upperFromCoordinates (x,y))) = 0 := by
  have hp := horocycle_periodic N hf g hy
  have h := hp.intervalIntegral_add_zsmul_eq k 0
    (fun a b => (hc.comp ((continuous_const_smul g).comp
      (continuous_horocycle hy))).intervalIntegrable a b)
  rw [hp.intervalIntegral_add_eq 0 (-(1/2)), zsmul_eq_mul, zero_add, hz] at h
  exact (smul_eq_zero.mp h.symm).resolve_left hk

theorem Basic.Tmean [NeZero N] (hf : Basic N f) (hN : Odd N) :
    ∀ (g : ModularPermGroup) y, 0 < y →
      (∫ x in (-(1/2):ℝ)..(-(1/2)+(N:ℝ)),
        dyadicHeckeOnHalfPlane f (g • upperFromCoordinates (x,y))) = 0 := by
  intro g y hy
  have hc : Continuous (dyadicHeckeOnHalfPlane f) := by
    unfold dyadicHeckeOnHalfPlane
    exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
      hf.continuous.comp (continuous_const_smul (dyadicHeckeGL i)))
  apply mean_of_multiple hc (hf.Tinv hN) g hy 2 (by decide)
  unfold dyadicHeckeOnHalfPlane
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum]
  · suffices (∑ i : Fin 3, ∫ x in (0:ℝ)..(((2:ℤ):ℝ)*N),
        f (dyadicHeckeGL i • (g • upperFromCoordinates (x,y)))) = 0 by rw [this,mul_zero]
    apply Finset.sum_eq_zero
    intro i _
    have hz := hf.matrix_mean (dyadicHeckeMatrix i)
      (by rw [det_dyadicHeckeMatrix]; decide) g hy
    simp only [det_dyadicHeckeMatrix] at hz
    exact hz
  · intro i _
    exact (hf.continuous.comp ((continuous_const_smul (dyadicHeckeGL i)).comp
      ((continuous_const_smul g).comp (continuous_horocycle hy)))).intervalIntegrable _ _

theorem Basic.Wmean [NeZero (r*s)] (hf : Basic (r*s) f)
    (hr : (r:ℤ) ≠ 0) (hw : (r:ℤ)*a*d-(s:ℤ)*b*c=1) :
    ∀ (g : ModularPermGroup) y, 0 < y →
      (∫ x in (-(1/2):ℝ)..(-(1/2)+((r*s:ℕ):ℝ)),
        f (dyadicAtkinLehnerGL hr hw • (g • upperFromCoordinates (x,y)))) = 0 := by
  intro g y hy
  apply mean_of_multiple (f := fun z => f (dyadicAtkinLehnerGL hr hw • z))
    (hf.continuous.comp (continuous_const_smul _)) (hf.Winv hr hw) g hy r hr
  have hz := hf.matrix_mean (dyadicAtkinLehnerMatrix r s a b c d)
    (by rw [det_dyadicAtkinLehnerMatrix hw]; omega) g hy
  simp only [det_dyadicAtkinLehnerMatrix hw] at hz
  exact hz

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassOpTransport

-/
section
open Filter MeasureTheory Set
open scoped ComplexConjugate UpperHalfPlane MatrixGroups Pointwise InnerProductSpace Topology
namespace Goldbach.Dyadic2k.HighModulus.R13Mass
open BilateralLocal.Petersson
noncomputable section

theorem Basic.zero_mean {N : ℕ} {f : ℍ → ℂ} (hf : Basic N f)
    (g : ModularPermGroup) (y : ℝ) (hy : 0 < y) :
    (∫ x in Set.Ico (0:ℝ) (N:ℝ), f (g • upperFromCoordinates (x,y))) = 0 := by
  have hp := horocycle_periodic N hf.invariant g hy
  have he := hp.intervalIntegral_add_eq 0 (-(1/2))
  rw [zero_add,hf.cuspMean g y hy,intervalIntegral.integral_of_le (Nat.cast_nonneg N)] at he
  rwa [integral_Ico_eq_integral_Ioc]

theorem Hecke.transports {N : ℕ} [NeZero N] (hN : Odd N) : Transports N Hecke where
  commutes := hecke_commutes
  basic f hf := by
    obtain ⟨u,hu⟩ := (show Odd (N:ℤ) by exact_mod_cast hN)
    exact ⟨continuous_const.mul (continuous_finsetSum _ fun i _ =>
      hf.continuous.comp (continuous_const_smul (dyadicHeckeGL i))),hf.Tinv hN,hf.Tmean hN,
      (dyadicHeckeOnHalfPlane_L2_bound u hu hf.continuous.measurable hf.invariant hf.memLp).1⟩

theorem atkin_transports {r s : ℕ} [NeZero (r*s)] {a b c d : ℤ}
    (hr : (r:ℤ) ≠ 0) (hw : (r:ℤ)*a*d-(s:ℤ)*b*c=1) :
    Transports (r*s) (pull (dyadicAtkinLehnerGL hr hw)) where
  commutes := pull_commutes _ (by
    change 0 < ((Int.castRingHom ℝ).mapMatrix (dyadicAtkinLehnerMatrix r s a b c d)).det
    rw [← RingHom.map_det,det_dyadicAtkinLehnerMatrix hw]
    change 0 < ((r:ℤ):ℝ)
    exact_mod_cast (by omega : 0 < r))
  basic f hf :=
    ⟨hf.continuous.comp (continuous_const_smul (dyadicAtkinLehnerGL hr hw)),
      hf.Winv hr hw,hf.Wmean hr hw,memLp_atkinLehner_pullback (by exact_mod_cast hr) hw
        hf.continuous.measurable hf.invariant hf.memLp⟩

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassReal

-/
set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1000000 in
section
open Complex Filter MeasureTheory Set
open scoped ComplexConjugate UpperHalfPlane MatrixGroups Pointwise InnerProductSpace Topology
namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (φ : E →ₗ[ℂ] (ℍ → ℂ))

local instance realAmbient : InnerProductSpace ℝ E :=
  InnerProductSpace.rclikeToReal ℂ E

def realSpace : Submodule ℝ E :=
  { carrier := {v | ∀ z, conj (φ v z) = φ v z}
  , zero_mem' := by intro z; simp
  , add_mem' := by intro v u hv hu z; simp [hv z,hu z]
  , smul_mem' := by
      intro c v hv z
      rw [← IsScalarTower.algebraMap_smul ℂ c v,map_smul]
      simp [hv z]
  }

instance realFinite [FiniteDimensional ℂ E] : FiniteDimensional ℝ (realSpace φ) := by
  let : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  exact inferInstance

def realPhysical : realSpace φ →ₗ[ℝ] (ℍ → ℂ) :=
  (φ.restrictScalars ℝ).comp (realSpace φ).subtype

theorem realPhysical_inj (hinj : Function.Injective φ) : Function.Injective (realPhysical φ) := fun _ _ h =>
  Subtype.ext (hinj h)

variable {N : ℕ} (hgram : ∀ x y : E, (∫ z, conj (φ x z) * φ y z ∂cuspDomainMeasure N) =
    ⟪x,y⟫_ℂ) (hconj : ∀ v : E, conjugation (φ v) ∈ LinearMap.range φ)

include hgram in
theorem real_inner (v u : realSpace φ) :
    ⟪v.val,u.val⟫_ℂ = (⟪v,u⟫_ℝ:ℂ) := by
  change ⟪v.val,u.val⟫_ℂ = ((⟪v.val,u.val⟫_ℂ).re:ℂ)
  apply Eq.symm
  apply Complex.conj_eq_iff_re.mp
  rw [← hgram,← integral_conj]
  apply integral_congr_ae
  filter_upwards with z
  simp only [map_mul,v.property z,u.property z]

include hgram in
theorem real_gram (v u : realSpace φ) :
    (∫ z, conj (realPhysical φ v z) * realPhysical φ u z ∂cuspDomainMeasure N) =
      (⟪v,u⟫_ℝ:ℂ) :=
  (hgram v.val u.val).trans (real_inner φ hgram v u)

include hconj in
theorem real_decomposition (v : E) :
    ∃ x y : realSpace φ, v = x.val + I • y.val := by
  obtain ⟨u,hu⟩ := hconj v
  have he (z : ℍ) : φ u z = conj (φ v z) := congrFun hu z
  let x := (1/2:ℂ) • (v+u)
  let y := (-I/2) • (v-u)
  have hx : x ∈ realSpace φ := by
    intro z
    simp [x,he,map_ofNat]; ring
  have hy : y ∈ realSpace φ := by
    intro z
    simp [y,map_sub,he,map_ofNat]
    ring
  refine ⟨⟨x,hx⟩,⟨y,hy⟩,?_⟩
  change v = x + I • y
  rw [show I • y = (1/2:ℂ) • (v-u) by
    dsimp only [y]
    rw [smul_smul,show I * (-I/2) = 1/2 by rw [mul_div_assoc',mul_neg,I_mul_I];ring]]
  unfold x
  module

include hconj in
theorem real_basis_spanning {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (realSpace φ)) :
    Submodule.span ℂ (Set.range (fun i => (b i).val)) = ⊤ := by
  let S := Submodule.span ℂ (Set.range (fun i => (b i).val))
  have h (x : realSpace φ) : x.val ∈ S := by
    have hh := congrArg (realSpace φ).subtype (b.sum_repr' x)
    change (realSpace φ).subtype x ∈ S
    rw [← hh,map_sum]
    refine S.sum_mem (fun i _ => ?_)
    rw [map_smul,← IsScalarTower.algebraMap_smul ℂ]
    exact S.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  apply top_unique
  intro v _
  obtain ⟨x,y,rfl⟩ := real_decomposition φ hconj v
  exact S.add_mem (h x) (S.smul_mem _ (h y))

include hgram in
theorem real_basis_orthonormal {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (realSpace φ)) :
    Orthonormal ℂ (fun i => (b i).val) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro i j
  simp [real_inner φ hgram,orthonormal_iff_ite.mp b.orthonormal,apply_ite Complex.ofReal]

include hgram hconj in
theorem complex_basis {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ (realSpace φ))
    (P : (ℍ → ℂ) → Prop) (hP : ∀ i, P (realPhysical φ (b i))) :
    ∃ B : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E, ∀ i, P (φ (B i)) := by
  let ho := real_basis_orthonormal φ hgram b
  let hs := (real_basis_spanning φ hconj b).ge
  let u := OrthonormalBasis.mk ho hs
  let e : ι ≃ Fin (Module.finrank ℂ E) :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis u.toBasis).symm
  refine ⟨u.reindex e,fun i => ?_⟩
  rw [OrthonormalBasis.reindex_apply,show u (e.symm i) = (b (e.symm i)).val from
      congrFun (OrthonormalBasis.coe_mk ho hs) (e.symm i)]
  exact hP (e.symm i)

variable (hi : Function.Injective φ) (U : FunctionOp) (hr : PreservesReal U)
    (h : ∀ v, U (φ v) ∈ LinearMap.range φ)

include hr h in
theorem real_stable (x : realSpace φ) :
    ∃ y : realSpace φ, realPhysical φ y = U (realPhysical φ x) := by
  obtain ⟨u,hu⟩ := h x.val
  have hu' : u ∈ realSpace φ := by
    intro z
    rw [hu]
    exact hr _ x.property z
  exact ⟨⟨u,hu'⟩,hu⟩

def induced (hi : Function.Injective φ) : Module.End ℝ (realSpace φ) where
  toFun x := (real_stable φ U hr h x).choose
  map_add' x y := by
    apply realPhysical_inj φ hi
    rw [(real_stable φ U hr h (x+y)).choose_spec,map_add,map_add,map_add,
        (real_stable φ U hr h x).choose_spec,(real_stable φ U hr h y).choose_spec]
  map_smul' c x := by
    apply realPhysical_inj φ hi
    rw [(real_stable φ U hr h (c • x)).choose_spec,map_smul,map_smul,map_smul,
        (real_stable φ U hr h x).choose_spec]
    rfl

theorem induced_eq (x : realSpace φ) :
    realPhysical φ (induced φ U hr h hi x) = U (realPhysical φ x) :=
  (real_stable φ U hr h x).choose_spec

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassBlock

-/
section
open Filter MeasureTheory Set
open scoped ComplexConjugate UpperHalfPlane MatrixGroups Pointwise InnerProductSpace Topology
namespace Goldbach.Dyadic2k.HighModulus.R13Mass
open BilateralLocal.Petersson
noncomputable section
section RealAmbient
local instance {E₀ : Type} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] : InnerProductSpace ℝ E₀ := realAmbient

variable {r s : ℕ} {a b c d : ℤ} (hr : (r:ℤ) ≠ 0) (hw : (r:ℤ)*a*d-(s:ℤ)*b*c=1)

def Joint (f : ℍ → ℂ) : Prop :=
  R8Eigen (r*s) f ∧ ∃ δ : ℂ, ‖δ‖ = 1 ∧ ∀ z, f (dyadicAtkinLehnerGL hr hw • z) = δ * f z

theorem joint_form (hr₀ : Odd r) (hs : Odd s) {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (φ : E →ₗ[ℂ] (ℍ → ℂ))
    (hi : Function.Injective φ)
    (hg : ∀ x y : E, (∫ z, conj (φ x z) * φ y z ∂cuspDomainMeasure (r*s)) = ⟪x,y⟫_ℂ)
    (hb : ∀ v, Basic (r*s) (φ v))
    (hc : ∀ v, conjugation (φ v) ∈ LinearMap.range φ)
    (ht : ∀ v, Hecke (φ v) ∈ LinearMap.range φ)
    (hu : ∀ v, pull (dyadicAtkinLehnerGL hr hw) (φ v) ∈ LinearMap.range φ) :
    ∃ B : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E, ∀ i, Joint hr hw (φ (B i)) := by
  let p : R8MaassBlock r s (realSpace φ) := {
    a := a
    b := b
    c := c
    d := d
    hr := hr
    hw := hw
    F := realPhysical φ
    T := induced φ Hecke Hecke.real ht hi
    W := induced φ _ (pull.real _) hu hi
    gram := real_gram φ hg
    cont := fun v => (hb v.val).continuous
    inv := fun v => (hb v.val).invariant
    real := fun v => v.property
    cusp := fun v => (hb v.val).zero_mean
    Tact := fun v => congrFun (induced_eq φ hi Hecke Hecke.real ht v)
    Wact := fun v => congrFun (induced_eq φ hi _ (pull.real _) hu v)
  }
  obtain ⟨B,_,hB⟩ := p.basis hr₀ hs
  exact complex_basis φ hg hc B (Joint hr hw) hB

end RealAmbient
variable {r s : ℕ} {a b c d : ℤ} (hr : (r:ℤ) ≠ 0) (hw : (r:ℤ)*a*d-(s:ℤ)*b*c=1)
theorem joint_submodule (hr₀ : Odd r) (hs : Odd s) {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (E : Submodule ℂ K) [FiniteDimensional ℂ E]
    (φ : E →ₗ[ℂ] (ℍ → ℂ)) (hi : Function.Injective φ)
    (hg : ∀ x y : E, (∫ z, conj (φ x z) * φ y z ∂cuspDomainMeasure (r*s)) = ⟪x.val,y.val⟫_ℂ)
    (hb : ∀ v, Basic (r*s) (φ v))
    (hc : ∀ v, conjugation (φ v) ∈ LinearMap.range φ)
    (ht : ∀ v, Hecke (φ v) ∈ LinearMap.range φ)
    (hu : ∀ v, pull (dyadicAtkinLehnerGL hr hw) (φ v) ∈ LinearMap.range φ) :
    ∃ B : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E, ∀ i, Joint hr hw (φ (B i)) :=
  joint_form hr hw hr₀ hs φ hi hg hb hc ht hu

set_option maxHeartbeats 300000 in
theorem local_basis [NeZero (r*s)] (hr₀ : Odd r) (hs : Odd s) {w : ℂ} (h : w ≠ 0) :
    ∃ B : OrthonormalBasis (Fin (Module.finrank ℂ (cuspResolventEigenspace (r*s) w)))
        ℂ (cuspResolventEigenspace (r*s) w), ∀ i, Joint hr hw (physical (N:=r*s) h (B i)) := by
  let := cuspResolventEigenspace_finiteDimensional (r*s) h
  refine joint_submodule hr hw hr₀ hs (cuspResolventEigenspace (r*s) w) (physical (N:=r*s) h) ?_ ?_ ?_ ?_ ?_ ?_
  · exact physical_inj (N:=r*s) h
  · intro x y
    change _ = ⟪x.val,y.val⟫_ℂ
    exact physical_inner (N:=r*s) h h x y
  · intro v
    exact (point (N:=r*s) h v).smooth.basic
  · exact (conj_transports (N:=r*s)).stable h
  · exact (Hecke.transports (hr₀.mul hs)).stable h
  · exact (atkin_transports hr hw).stable h

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspMaassPositive

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Mass

open Complex Filter MeasureTheory Set UpperHalfPlane
open scoped ComplexConjugate InnerProductSpace Interval MatrixGroups Topology

noncomputable section

private theorem smoothCuspidal_zero_of_partials {N : ℕ} [NeZero N] {F : ℍ → ℂ}
    (hF : SmoothCuspidal N F)
    (hX : weightedCuspPartial F 1 =ᵐ[cuspDomainMeasure N] 0)
    (hY : weightedCuspPartial F Complex.I =ᵐ[cuspDomainMeasure N] 0) :
    F = 0 := by
  let D (z : ℍ) := hyperbolicDirichletPair F F z
  have hContinuous : Continuous D := by
    unfold D hyperbolicDirichletPair
    have hDX := hF.continuousFderiv.clm_apply (continuous_const (y := (1 : ℂ)))
    have hDY := hF.continuousFderiv.clm_apply (continuous_const (y := Complex.I))
    exact (UpperHalfPlane.continuous_im.pow 2).smul ((hDX.mul (Complex.continuous_conj.comp hDX)).add
      (hDY.mul (Complex.continuous_conj.comp hDY)))
  have hInvariant (γ : Gamma0Perm N) (z : ℍ) : D (γ • z) = D z := by
    obtain ⟨a, _, ha⟩ := γ.property
    change modularPerm a = (γ : ModularPermGroup) at ha
    let A : GL (Fin 2) ℝ := (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) a)
    have hA (w : ℍ) : A • w = γ • w := by
      change A • w = γ.val • w
      rw [← ha, modularPerm_smul, ModularGroup.sl_moeb]
    have hPos : 0 < A.val.det := by
      change 0 < ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) a).val).det
      rw [(Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) a).property]
      exact zero_lt_one
    have hPull : (fun w : ℍ => F (A • w)) = F := funext fun w =>
      (congrArg F (hA w)).trans (hF.invariant γ w)
    have h := (hyperbolicDirichletPair_smul F F A hPos z
      (hF.differentiable (A • z)) (hF.differentiable (A • z))).symm
    rw [hPull, hA] at h
    exact h
  have hDensity (z : ℍ) : D z =
      ((z.im ^ 2 * (‖fderiv ℝ (F ∘ UpperHalfPlane.ofComplex) z 1‖ ^ 2 +
        ‖fderiv ℝ (F ∘ UpperHalfPlane.ofComplex) z Complex.I‖ ^ 2) : ℝ) : ℂ) := by
    simp only [D, hyperbolicDirichletPair, Function.comp_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow]
  have hDeriv (z : ℍ) {v : ℂ} (hv : weightedCuspPartial F v z = 0) :
      fderiv ℝ (F ∘ UpperHalfPlane.ofComplex) z v = 0 := by
    exact (smul_eq_zero.mp hv).resolve_left z.im_pos.ne'
  have hzAE : D =ᵐ[cuspDomainMeasure N] 0 := by
    filter_upwards [hX, hY] with z hzX hzY
    rw [hDensity, hDeriv z hzX, hDeriv z hzY]
    simp
  have hD : D = 0 := automorphic_continuous_eq_of_restrict_ae N hContinuous continuous_const hInvariant
    (fun _ _ => rfl) hzAE
  let H : Set ℂ := {z | 0 < z.im}
  have hOpen : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hConnected : IsPreconnected H :=
    ((convex_Ioi (0 : ℝ)).linear_preimage Complex.imCLM.toLinearMap).isPreconnected
  have hDiff : DifferentiableOn ℝ (F ∘ UpperHalfPlane.ofComplex) H := fun z hz =>
    (hF.differentiable (⟨z, hz⟩ : ℍ)).differentiableWithinAt
  have hDF : H.EqOn (fderiv ℝ (F ∘ UpperHalfPlane.ofComplex)) 0 := by
    intro z hz
    let w : ℍ := ⟨z, hz⟩
    have h := congrFun hD w
    rw [hDensity] at h
    have hSq : w.im ^ 2 * (‖fderiv ℝ (F ∘ UpperHalfPlane.ofComplex) z 1‖ ^ 2 +
        ‖fderiv ℝ (F ∘ UpperHalfPlane.ofComplex) z Complex.I‖ ^ 2) = 0 := by
      exact congrArg Complex.re h
    have hZero := (mul_eq_zero.mp hSq).resolve_left (pow_ne_zero _ w.im_pos.ne')
    have h1 : fderiv ℝ (F ∘ UpperHalfPlane.ofComplex) z 1 = 0 :=
      norm_eq_zero.mp (by nlinarith [sq_nonneg ‖fderiv ℝ (F ∘ UpperHalfPlane.ofComplex) z Complex.I‖])
    have hI : fderiv ℝ (F ∘ UpperHalfPlane.ofComplex) z Complex.I = 0 :=
      norm_eq_zero.mp (by nlinarith [sq_nonneg ‖fderiv ℝ (F ∘ UpperHalfPlane.ofComplex) z 1‖])
    apply ContinuousLinearMap.ext
    intro v
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
      apply Complex.ext <;> simp [Complex.real_smul]
    calc
      _ = fderiv ℝ (F ∘ UpperHalfPlane.ofComplex) z (v.re • (1 : ℂ) + v.im • Complex.I) :=
        congrArg (fderiv ℝ (F ∘ UpperHalfPlane.ofComplex) z) hv
      _ = _ := by simp only [map_add, map_smul, h1, hI, smul_zero, add_zero, Pi.zero_apply, zero_apply]
  obtain ⟨C, hC⟩ := hOpen.exists_is_const_of_fderiv_eq_zero hConnected hDiff hDF
  have hFConst (z : ℍ) : F z = C := by
    simpa only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos z.im_pos] using
      hC (z : ℂ) z.im_pos
  have hz := hF.cuspMean 1 1 zero_lt_one
  simp_rw [hFConst] at hz
  rw [intervalIntegral.integral_const] at hz
  have hN : ((N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have hCN : (N : ℝ) • C = 0 := by simpa only [add_sub_cancel_left] using hz
  exact funext fun z => (hFConst z).trans ((smul_eq_zero.mp hCN).resolve_left hN)

set_option maxHeartbeats 1500000 in
private theorem cuspRadial_zero_at_resolvent_one (N : ℕ) [NeZero N] (k : ℝ → ℝ) (hk : ContDiff ℝ 3 k)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) (u : cuspMassSubmodule N)
    (hu : cuspEnergyResolvent (cuspEnergyEmbedding N) u = u) :
    smoothCuspidalRadialMass N k (hk.of_le (by norm_num)) hr hCut u = 0 := by
  let i := cuspEnergyEmbedding N
  let R := cuspEnergyResolvent i
  let B := smoothCuspidalRadialMass N k (hk.of_le (by norm_num)) hr hCut
  let C := smoothCuspidalRadialMass N (cuspRadialPositiveLaplacian k)
    (cuspRadialPositiveLaplacian_contDiff_one k hk) hr (cuspRadialPositiveLaplacian_zero k hCut)
  let A := smoothCuspidalRadialEnergy N k hk hr hCut u
  have hB : R (B u) = B u := by
    simpa only [one_smul] using smoothCuspidalRadialMass_preserves_eigenvalue N k hk hr hCut (w := 1)
      (by simpa only [one_smul] using hu)
  have hBC : B u = R (B u + C u) := smoothCuspidalRadialMass_resolvent_factor N k hk hr hCut u
  have hInj : Function.Injective R := LinearMap.ker_eq_bot.mp
    (cuspEnergyResolvent_ker i (cuspEnergyEmbedding_denseRange N))
  have hSum : B u + C u = B u := hInj (hBC.symm.trans hB.symm)
  have hA : A = i.adjoint (B u) := by
    change i.adjoint (B u + C u) = i.adjoint (B u)
    rw [hSum]
  have hImg : i A = B u := by
    rw [hA]
    exact hB
  have hNorm : ⟪A, A⟫_ℂ = ⟪i A, i A⟫_ℂ := by
    rw [← hImg] at hA
    calc
      _ = ⟪i.adjoint (i A), A⟫_ℂ := congrArg (fun v => ⟪v, A⟫_ℂ) hA
      _ = _ := i.adjoint_inner_left A (i A)
  rw [Submodule.coe_inner, PiLp.inner_apply, Fin.sum_univ_three, Submodule.coe_inner] at hNorm
  change (⟪A.val.ofLp 0, A.val.ofLp 0⟫_ℂ + ⟪A.val.ofLp 1, A.val.ofLp 1⟫_ℂ +
      ⟪A.val.ofLp 2, A.val.ofLp 2⟫_ℂ) = ⟪A.val.ofLp 0, A.val.ofLp 0⟫_ℂ at hNorm
  have hCoordinate (j : Fin 3) : (⟪A.val.ofLp j, A.val.ofLp j⟫_ℂ).re = ‖A.val.ofLp j‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) (A.val.ofLp j)).symm
  have hRe := congrArg Complex.re hNorm
  rw [Complex.add_re, Complex.add_re, hCoordinate 0, hCoordinate 1, hCoordinate 2] at hRe
  have h1 : A.val.ofLp 1 = 0 := norm_eq_zero.mp (by
    nlinarith [norm_nonneg (A.val.ofLp 1), sq_nonneg ‖A.val.ofLp 2‖])
  have h2 : A.val.ofLp 2 = 0 := norm_eq_zero.mp (by
    nlinarith [norm_nonneg (A.val.ofLp 2), sq_nonneg ‖A.val.ofLp 1‖])
  let F := cuspMassRadialFunction N k r u
  have hF : SmoothCuspidal N F := smoothCuspidal_cuspMassRadialFunction N k hk hr hCut u
  have hX := cuspMassRadialFunction_partial_ae_eq_energy N k hk hr hCut u (v := 1) (Or.inl rfl)
  have hY := cuspMassRadialFunction_partial_ae_eq_energy N k hk hr hCut u (v := Complex.I) (Or.inr rfl)
  have hI : Complex.I ≠ (1 : ℂ) := by
    intro h
    simpa using congrArg Complex.im h
  have hF1 : weightedCuspPartial F 1 =ᵐ[cuspDomainMeasure N] 0 := by
    have hP : (fun z : ℍ => (A.val.ofLp 1) z) =ᵐ[cuspDomainMeasure N] weightedCuspPartial F 1 := by
      simpa only [ite_true, eq_self] using hX
    exact hP.symm.trans (h1 ▸ Lp.coeFn_zero _ _ _)
  have hF2 : weightedCuspPartial F Complex.I =ᵐ[cuspDomainMeasure N] 0 := by
    have hP : (fun z : ℍ => (A.val.ofLp 2) z) =ᵐ[cuspDomainMeasure N] weightedCuspPartial F Complex.I := by
      simpa only [ite_eq_right hI] using hY
    exact hP.symm.trans (h2 ▸ Lp.coeFn_zero _ _ _)
  have hZero := smoothCuspidal_zero_of_partials hF hF1 hF2
  apply Subtype.ext
  apply Lp.ext
  have hMass := cuspMassRadialFunction_ae_eq_domain N k (hk.of_le (by norm_num)) hr hCut u
  change (fun z : ℍ => (B u : cuspDomainLp N) z) =ᵐ[cuspDomainMeasure N] F at hMass
  rw [hZero] at hMass
  exact hMass.trans (Lp.coeFn_zero _ _ _).symm

  
theorem cuspResolvent_eq_one_forces_zero (N : ℕ) [NeZero N] {u : cuspMassSubmodule N}
    (hu : cuspEnergyResolvent (cuspEnergyEmbedding N) u = u) : u = 0 := by
  let E := cuspResolventEigenspace N (1 : ℂ)
  let z : E := ⟨u, Module.End.mem_eigenspace_iff.mpr (by
    change cuspEnergyResolvent (cuspEnergyEmbedding N) u = (1 : ℂ) • u
    rwa [one_smul])⟩
  obtain ⟨S, b, hb⟩ := exists_cuspResolventRadial_basis N (show (1 : ℂ) ≠ 0 from one_ne_zero)
  have hB (j : S) : b j = 0 := by
    obtain ⟨k, hk, r, hr, hCut, v, hv⟩ := hb j
    have hV : cuspEnergyResolvent (cuspEnergyEmbedding N) v.val = v.val := by
      have h := Module.End.mem_eigenspace_iff.mp v.property
      change cuspEnergyResolvent (cuspEnergyEmbedding N) v.val = (1 : ℂ) • v.val at h
      rwa [one_smul] at h
    rw [hv]
    apply Subtype.ext
    exact cuspRadial_zero_at_resolvent_one N k hk hr hCut v.val hV
  have hSpan : Submodule.span ℂ (range b) ≤ (⊥ : Submodule ℂ E) :=
    Submodule.span_le.mpr (range_subset_iff.mpr fun j => by simp [hB j])
  have hz : z ∈ (⊥ : Submodule ℂ E) := hSpan (by rw [b.span_eq]; trivial)
  have hz0 : z = 0 := by simpa using hz
  exact congrArg Subtype.val hz0

  
theorem cuspResolvent_eigenvalue_re_pos (N : ℕ) [NeZero N] {w : ℂ} (hw : w ≠ 0)
    {u : cuspMassSubmodule N} (hu₀ : u ≠ 0)
    (hu : cuspEnergyResolvent (cuspEnergyEmbedding N) u = w • u) :
    0 < (w⁻¹ - 1).re := by
  obtain ⟨hIm, hIoc⟩ := cuspEnergyEmbedding_resolvent_eigenvalue_mem_Ioc N hw hu₀ hu
  have hReal : w = (w.re : ℂ) := by apply Complex.ext <;> simp [hIm]
  have hStrict : w.re < 1 := lt_of_le_of_ne hIoc.2 fun h => by
    have hwOne : w = 1 := hReal.trans (by rw [h, Complex.ofReal_one])
    rw [hwOne, one_smul] at hu
    exact hu₀ (cuspResolvent_eq_one_forces_zero N hu)
  rw [hReal, ← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_re]
  exact sub_pos.mpr (by rw [← one_div]; exact (lt_div_iff₀ hIoc.1).mpr (by simpa only [one_mul] using hStrict))

  
theorem cuspResolvent_exceptional_parameter_abs_lt_half (N : ℕ) [NeZero N] {w : ℂ} (hw : w ≠ 0)
    {u : cuspMassSubmodule N} (hu₀ : u ≠ 0)
    (hu : cuspEnergyResolvent (cuspEnergyEmbedding N) u = w • u)
    {σ : ℝ} (hEig : w⁻¹ - 1 = 1 / 4 - (σ : ℂ) ^ 2) :
    |σ| < 1 / 2 := by
  have hp := cuspResolvent_eigenvalue_re_pos N hw hu₀ hu
  have hEq : (1 / 4 : ℂ) - (σ : ℂ) ^ 2 = ((1 / 4 - σ ^ 2 : ℝ) : ℂ) := by
    push_cast
    norm_num
  rw [hEig, hEq, Complex.ofReal_re] at hp
  by_contra! h
  exact (not_lt_of_ge (pow_le_pow_left₀ (by norm_num : 0 ≤ (1 / 2 : ℝ)) h 2))
    (by rw [sq_abs]; linarith : |σ| ^ 2 < (1 / 2 : ℝ) ^ 2)

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspMaassHilbertBasis

-/
section
open Complex Filter MeasureTheory Set
open scoped InnerProductSpace Topology UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

abbrev CuspMaassIndex (N : ℕ) :=
  Σ w : {w : ℂ // w ≠ 0}, Fin (Module.finrank ℂ (cuspResolventEigenspace N w.val))

set_option maxHeartbeats 1000000 in
 
 
theorem exists_cuspMaassHilbertBasis (N : ℕ) [NeZero N] :
    ∃ b : HilbertBasis (CuspMaassIndex N) ℂ (cuspMassSubmodule N),
      ∀ i, b i ∈ cuspResolventEigenspace N i.1.val := by
  let K := cuspMassSubmodule N
  let E (w : {w : ℂ // w ≠ 0}) := cuspResolventEigenspace N w.val
  let B (w : {w : ℂ // w ≠ 0}) : OrthonormalBasis (Fin (Module.finrank ℂ (E w))) ℂ (E w) :=
    letI : FiniteDimensional ℂ (E w) := cuspResolventEigenspace_finiteDimensional N w.property
    stdOrthonormalBasis ℂ (E w)
  let v (i : CuspMaassIndex N) : K := B i.1 i.2
  have hHilbert := cuspEnergyResolvent_isHilbertSum (cuspEnergyEmbedding N)
    (cuspEnergyEmbedding_denseRange N) (cuspEnergyEmbedding_compact N)
  have hOrtho : Orthonormal ℂ v :=
    hHilbert.OrthogonalFamily.orthonormal_sigma_orthonormal (v_family := fun w i => B w i)
      (fun w => (B w).orthonormal)
  let S := Submodule.span ℂ (range v)
  have hE (w : {w : ℂ // w ≠ 0}) (u : E w) : (u : K) ∈ S := by
    have h := congrArg (E w).subtype ((B w).sum_repr' u)
    rw [map_sum] at h
    change (E w).subtype u ∈ S
    rw [← h]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul]
    apply S.smul_mem
    exact Submodule.subset_span ⟨⟨w, j⟩, rfl⟩
  have hdense : ⊤ ≤ S.topologicalClosure := by
    intro f _
    obtain ⟨u, hu⟩ := cuspEnergyEmbedding_resolvent_hasSum N f
    apply mem_closure_of_tendsto hu
    exact Eventually.of_forall fun s => S.sum_mem (fun w _ => hE w (u w))
  refine ⟨HilbertBasis.mk hOrtho hdense, fun i => ?_⟩
  rw [show (HilbertBasis.mk hOrtho hdense) i = v i from congrFun (HilbertBasis.coe_mk hOrtho hdense) i]
  exact (B i.1 i.2).property

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassCuspMaassExceptionalFinite

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Mass

open Set
open scoped InnerProductSpace

noncomputable section

 
 
theorem cuspMaassIndex_finite_resolvent_norm_ge {N : ℕ} [NeZero N]
    (B : HilbertBasis (CuspMaassIndex N) ℂ (cuspMassSubmodule N))
    (hB : ∀ j, B j ∈ cuspResolventEigenspace N j.1.val) {a : ℝ} (ha : 0 < a) :
    Finite {j : CuspMaassIndex N // a ≤ ‖j.1.val‖} := by
  classical
  let H := cuspMassSubmodule N
  let R := cuspEnergyResolvent (cuspEnergyEmbedding N)
  let J := {j : CuspMaassIndex N // a ≤ ‖j.1.val‖}
  have hR : IsCompactOperator R := (cuspEnergyEmbedding_compact N).comp_clm (cuspEnergyEmbedding N).adjoint
  obtain ⟨K, hK, hRK⟩ := hR.image_closedBall_subset_compact 1
  obtain ⟨S, hS, hKS⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded (a / 3) (by positivity)
  have hD (j : J) : ∃ z ∈ S, R (B j.val) ∈ Metric.ball z (a / 3) := by
    have hBall : B j.val ∈ Metric.closedBall (0 : H) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, B.orthonormal.norm_eq_one]
    have hmem : R (B j.val) ∈ K := hRK ⟨B j.val, hBall, rfl⟩
    obtain ⟨c, hc, hbc⟩ := mem_iUnion₂.mp (hKS hmem)
    exact ⟨c, hc, hbc⟩
  choose z hz hzD using hD
  have hEig (j : J) : R (B j.val) = j.val.1.val • B j.val := Module.End.mem_eigenspace_iff.mp (hB j.val)
  let c (j : J) : S := ⟨z j, hz j⟩
  let : Finite S := hS
  refine Finite.of_injective c (fun i j hij => ?_)
  by_contra hne
  have hne' : i.val ≠ j.val := fun h => hne (Subtype.ext h)
  have hOrtho := orthonormal_iff_ite.mp B.orthonormal
  have hI (j : J) : ⟪B i.val, R (B j.val)⟫_ℂ = j.val.1.val * ⟪B i.val, B j.val⟫_ℂ :=
    (congrArg (fun x : H => ⟪B i.val, x⟫_ℂ) (hEig j)).trans
      (inner_smul_right (𝕜 := ℂ) (B i.val) (B j.val) j.val.1.val)
  have hInn : ⟪B i.val, R (B i.val) - R (B j.val)⟫_ℂ = i.val.1.val := by
    rw [inner_sub_right, hI, hI]
    simp only [hOrtho, ite_true, ite_eq_right hne', mul_one, mul_zero, sub_zero]
  have hDist : a ≤ dist (R (B i.val)) (R (B j.val)) := by
    have hNorm := norm_inner_le_norm (𝕜 := ℂ) (B i.val) (R (B i.val) - R (B j.val))
    rw [hInn, B.orthonormal.norm_eq_one, one_mul] at hNorm
    exact i.property.trans (by simpa only [dist_eq_norm] using hNorm)
  have hij' : z i = z j := congrArg Subtype.val hij
  have hi₀ := Metric.mem_ball.mp (hzD i)
  have hj₀ := Metric.mem_ball.mp (hzD j)
  have hTriangle := dist_triangle (R (B i.val)) (z i) (R (B j.val))
  rw [hij', dist_comm (z j)] at hTriangle
  rw [hij'] at hi₀
  linarith

 
 
theorem cuspMaassIndex_finite_exceptional {N : ℕ} [NeZero N]
    (B : HilbertBasis (CuspMaassIndex N) ℂ (cuspMassSubmodule N))
    (hB : ∀ j, B j ∈ cuspResolventEigenspace N j.1.val) :
    Finite {j : CuspMaassIndex N // ¬ ∃ t : ℝ, j.1.val⁻¹ - 1 = 1 / 4 + (t : ℂ) ^ 2} := by
  classical
  let J := {j : CuspMaassIndex N // ¬ ∃ t : ℝ, j.1.val⁻¹ - 1 = 1 / 4 + (t : ℂ) ^ 2}
  let : Finite {j : CuspMaassIndex N // 4 / 5 ≤ ‖j.1.val‖} :=
    cuspMaassIndex_finite_resolvent_norm_ge B hB (by norm_num)
  have hBound (j : J) : 4 / 5 ≤ ‖j.val.1.val‖ := by
    have hw := j.val.1.property
    rcases cuspResolvent_eigenvalue_parameters N hw (B.orthonormal.ne_zero j.val)
      (Module.End.mem_eigenspace_iff.mp (hB j.val)) with ⟨t, ht⟩ | ⟨σ, hσ₀, hσ₁, hs⟩
    · exact (j.property ⟨t, ht⟩).elim
    · have hσ : σ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hσ₀ hσ₁ 2
      have hn : 0 ≤ (5 / 4 : ℝ) - σ ^ 2 := by linarith
      have hinv : (j.val.1.val)⁻¹ = ((5 / 4 - σ ^ 2 : ℝ) : ℂ) := by
        push_cast
        linear_combination hs
      have h := calc
        ‖(j.val.1.val)⁻¹‖ = 5 / 4 - σ ^ 2 := by rw [hinv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
        _ ≤ 5 / 4 := sub_le_self _ (sq_nonneg _)
      rw [norm_inv, inv_le_comm₀ (norm_pos_iff.mpr hw) (by norm_num : (0 : ℝ) < 5 / 4)] at h
      simpa using h
  let f (j : J) : {j : CuspMaassIndex N // 4 / 5 ≤ ‖j.1.val‖} := ⟨j.val, hBound j⟩
  exact Finite.of_injective f (fun _ _ h => Subtype.ext
    (congrArg (fun j : {j : CuspMaassIndex N // 4 / 5 ≤ ‖j.1.val‖} => j.val) h))

 
abbrev OrdinaryCuspMaassIndex (N : ℕ) := {j : CuspMaassIndex N // ∃ t : ℝ, j.1.val⁻¹ - 1 = 1 / 4 + (t : ℂ) ^ 2}
 
 
theorem cuspMaassIndex_summable_norm_of_ordinary {N : ℕ} [NeZero N]
    (B : HilbertBasis (CuspMaassIndex N) ℂ (cuspMassSubmodule N))
    (hB : ∀ j, B j ∈ cuspResolventEigenspace N j.1.val) (F : CuspMaassIndex N → ℂ)
    (hOrd : Summable (fun j : OrdinaryCuspMaassIndex N => ‖F j.val‖)) :
    Summable (fun j => ‖F j‖) := by
  let s : Set (CuspMaassIndex N) := {j | ∃ t : ℝ, j.1.val⁻¹ - 1 = 1 / 4 + (t : ℂ) ^ 2}
  let : Finite (↑sᶜ) := cuspMaassIndex_finite_exceptional B hB
  exact (summable_subtype_and_compl (s := s)).mp ⟨hOrd, Summable.of_finite⟩

 
 
theorem cuspMaassIndex_hasSum_ordinary_add_exceptional {N : ℕ} [NeZero N]
    (B : HilbertBasis (CuspMaassIndex N) ℂ (cuspMassSubmodule N))
    (hB : ∀ j, B j ∈ cuspResolventEigenspace N j.1.val) (F : CuspMaassIndex N → ℂ)
    (hOrd : Summable (fun j : OrdinaryCuspMaassIndex N => ‖F j.val‖)) :
    HasSum F ((∑' j : OrdinaryCuspMaassIndex N, F j.val) +
      ∑' j : {j : CuspMaassIndex N // ¬ ∃ t : ℝ, j.1.val⁻¹ - 1 = 1 / 4 + (t : ℂ) ^ 2}, F j.val) := by
  let s : Set (CuspMaassIndex N) := {j | ∃ t : ℝ, j.1.val⁻¹ - 1 = 1 / 4 + (t : ℂ) ^ 2}
  have h : Summable F := (cuspMaassIndex_summable_norm_of_ordinary B hB F hOrd).of_norm
  change HasSum F ((∑' j : s, F j.val) + ∑' j : ↑sᶜ, F j.val)
  rw [h.tsum_subtype_add_tsum_subtype_compl s]
  exact h.hasSum

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassDiscrete

-/
section
open Filter MeasureTheory Set
open scoped ComplexConjugate UpperHalfPlane MatrixGroups Pointwise InnerProductSpace Topology
namespace Goldbach.Dyadic2k.HighModulus.R13Mass
open BilateralLocal.Petersson
noncomputable section

variable {r s : ℕ} [NeZero (r*s)] {a b c d : ℤ} (hr : (r:ℤ) ≠ 0) (hw : (r:ℤ)*a*d-(s:ℤ)*b*c=1)

structure Discrete where
  B : HilbertBasis (CuspMaassIndex (r*s)) ℂ (cuspMassSubmodule (r*s))
  hB : ∀ i, B i ∈ cuspResolventEigenspace (r*s) i.1.val
  joint : ∀ i, Joint hr hw (physical (N:=r*s) i.1.property ⟨B i,hB i⟩)

set_option maxHeartbeats 1000000 in
theorem discrete_exists (hr₀ : Odd r) (hs : Odd s) : Nonempty (Discrete hr hw) := by
  let N := r*s
  let K := cuspMassSubmodule N
  let E (w : {w : ℂ // w ≠ 0}) := cuspResolventEigenspace N w.val
  let B (w : {w : ℂ // w ≠ 0}) : OrthonormalBasis (Fin (Module.finrank ℂ (E w))) ℂ (E w) :=
    (local_basis hr hw hr₀ hs w.property).choose
  let v (i : CuspMaassIndex N) : K := B i.1 i.2
  have hHilbert := cuspEnergyResolvent_isHilbertSum (cuspEnergyEmbedding N)
    (cuspEnergyEmbedding_denseRange N) (cuspEnergyEmbedding_compact N)
  have hOrtho : Orthonormal ℂ v :=
    hHilbert.OrthogonalFamily.orthonormal_sigma_orthonormal (v_family := fun w i => B w i)
      (fun w => (B w).orthonormal)
  let S := Submodule.span ℂ (range v)
  have hE (w : {w : ℂ // w ≠ 0}) (u : E w) : (u : K) ∈ S := by
    have h := congrArg (E w).subtype ((B w).sum_repr' u)
    rw [map_sum] at h
    change (E w).subtype u ∈ S
    rw [← h]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul]
    apply S.smul_mem
    exact Submodule.subset_span ⟨⟨w, j⟩, rfl⟩
  have hdense : ⊤ ≤ S.topologicalClosure := by
    intro f _
    obtain ⟨u, hu⟩ := cuspEnergyEmbedding_resolvent_hasSum N f
    apply mem_closure_of_tendsto hu
    exact Eventually.of_forall fun s => S.sum_mem (fun w _ => hE w (u w))
  let b₀ := HilbertBasis.mk hOrtho hdense
  have hb₀ (i) : b₀ i = v i := congrFun (HilbertBasis.coe_mk hOrtho hdense) i
  have hmem (i) : b₀ i ∈ cuspResolventEigenspace N i.1.val := by
    rw [hb₀]
    exact (B i.1 i.2).property
  refine ⟨⟨b₀,hmem,fun i => ?_⟩⟩
  have hEq : (⟨b₀ i,hmem i⟩ : E i.1) = B i.1 i.2 := Subtype.ext (hb₀ i)
  rw [hEq]
  exact (local_basis hr hw hr₀ hs i.1.property).choose_spec i.2

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassWhittaker

-/
section
open Filter MeasureTheory Set
open scoped ComplexConjugate UpperHalfPlane MatrixGroups Pointwise InnerProductSpace Topology
namespace Goldbach.Dyadic2k.HighModulus.R13Mass
open BilateralLocal.Petersson
noncomputable section

theorem whittaker_of_mode (F : ℍ → ℂ) (a : ℝ) (K : ℝ → ℝ) (ha : 0 < a)
    (h : ∀ n : ℕ, 0 < n → ∃ ρ : ℂ, ∀ y : ℝ, 0 < y →
      orbitFourier (fun x => F (upperFromCoordinates (x,y))) n =
        ρ * ((Real.sqrt y * K (2 * Real.pi * |((n:ℤ):ℝ)| * y) : ℝ):ℂ)) :
    ∃ B, whittakerTable F 1 B (fun x => a * K x) := by
  classical
  let B (n : ℕ) := if hn : 0 < n then (h n hn).choose / (a : ℂ) else 0
  refine ⟨B,fun n hn y hy => ?_⟩
  rw [one_mul,horizontal_orbit]
  have he := (h n hn).choose_spec y hy
  change orbitFourier (fun x => F (upperFromCoordinates (x,y))) n = _
  rw [he,show B n = (h n hn).choose / (a:ℂ) from dite_eq_left hn]
  generalize (h n hn).choose = ρ
  simp only [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),Complex.ofReal_mul]
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  field_simp <;> ring

variable {N : ℕ} {w : ℂ} {u : cuspMassSubmodule N} (f : CuspMaassRepresentative N w u)

theorem CuspMaassRepresentative.ordinary_table {t : ℝ} (ht : w = 1/4 + (t:ℂ)^2) :
    ∃ B, whittakerTable f.value 1 B (ordinaryK t) :=
  whittaker_of_mode f.value (Real.sqrt (Real.cosh (Real.pi*t))) (maassBesselKDerivative t 0)
    (Real.sqrt_pos.mpr (Real.cosh_pos _)) (fun n hn =>
      f.orbitFourier_regular (by exact_mod_cast hn.ne' : (n:ℤ) ≠ 0) ht)

theorem CuspMaassRepresentative.exceptional_table {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1/2)
    (ht : w = 1/4 - (σ:ℂ)^2) : ∃ B, whittakerTable f.value 1 B (exceptionalK σ) := by
  have hc : 0 < Real.cos (Real.pi * σ) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos],by nlinarith [Real.pi_pos]⟩
  exact whittaker_of_mode f.value (Real.sqrt (Real.cos (Real.pi*σ))) (realOrderBesselKDerivative σ 0)
    (Real.sqrt_pos.mpr hc) (fun n hn =>
      f.orbitFourier_exceptional (by exact_mod_cast hn.ne' : (n:ℤ) ≠ 0)
        (by rw [abs_of_pos hσ];linarith) ht)

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassParameters

-/
section
open Set
open scoped InnerProductSpace
namespace Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

abbrev ExcIndex (N : ℕ) :=
  {j : CuspMaassIndex N // ¬ ∃ t : ℝ, j.1.val⁻¹ - 1 = 1/4 + (t:ℂ)^2}

variable {N : ℕ} [NeZero N] (B : HilbertBasis (CuspMaassIndex N) ℂ (cuspMassSubmodule N))
    (hB : ∀ j, B j ∈ cuspResolventEigenspace N j.1.val)

def ordParam (j : OrdinaryCuspMaassIndex N) : ℝ := j.property.choose

omit [NeZero N] in
theorem ordParam_eq (j : OrdinaryCuspMaassIndex N) :
    j.val.1.val⁻¹ - 1 = 1/4 + (ordParam j : ℂ)^2 := j.property.choose_spec

include hB in
theorem bounded_ordinary (T : ℝ) : Set.Finite {j : OrdinaryCuspMaassIndex N | |ordParam j| ≤ T} := by
  let a := 5/4 + T^2
  have ha : 0 < a := by unfold a; positivity
  let J := {j : OrdinaryCuspMaassIndex N // |ordParam j| ≤ T}
  let I := {j : CuspMaassIndex N // a⁻¹ ≤ ‖j.1.val‖}
  let : Finite I := cuspMaassIndex_finite_resolvent_norm_ge B hB (inv_pos.mpr ha)
  have h (j : J) : a⁻¹ ≤ ‖j.val.val.1.val‖ := by
    rw [inv_le_comm₀ ha (norm_pos_iff.mpr j.val.val.1.property),← norm_inv]
    have he : j.val.val.1.val⁻¹ = ((5/4 + (ordParam j.val)^2 : ℝ):ℂ) := by
      push_cast
      linear_combination ordParam_eq j.val
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have hs := pow_le_pow_left₀ (abs_nonneg _) j.property 2
    rw [sq_abs] at hs
    exact add_le_add_right hs _
  let ι (j : J) : I := ⟨j.val.val,h j⟩
  exact Finite.of_injective ι (fun _ _ hij => Subtype.ext (Subtype.ext (congrArg (fun x : I => x.val) hij)))

include hB in
theorem exceptional_parameter (j : ExcIndex N) :
    ∃ σ : ℝ, (0 < σ ∧ σ < 1/2) ∧ j.val.1.val⁻¹ - 1 = 1/4 - (σ:ℂ)^2 := by
  have h := Module.End.mem_eigenspace_iff.mp (hB j.val)
  have hz := B.orthonormal.ne_zero j.val
  have hw := j.val.1.property
  obtain ⟨σ,hσ,_,he⟩ := (cuspResolvent_eigenvalue_parameters N hw hz h).resolve_left j.property
  have hs := cuspResolvent_exceptional_parameter_abs_lt_half N hw hz h he
  rw [abs_of_nonneg hσ] at hs
  refine ⟨σ,⟨lt_of_le_of_ne hσ ?_,hs⟩,he⟩
  rintro rfl
  exact j.property ⟨0,by simpa using he⟩

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R13MassGram

-/
section
open Filter MeasureTheory Set
open scoped ComplexConjugate UpperHalfPlane MatrixGroups Pointwise InnerProductSpace Topology
namespace Goldbach.Dyadic2k.HighModulus.R13Mass.Discrete
open BilateralLocal.Petersson
noncomputable section

variable {r s : ℕ} [NeZero (r*s)] {a b c d : ℤ} {hr : (r:ℤ) ≠ 0} {hw : (r:ℤ)*a*d-(s:ℤ)*b*c=1}
    (D : Discrete hr hw)

def rep (j : CuspMaassIndex (r*s)) :
    CuspMaassRepresentative (r*s) (j.1.val⁻¹-1) (D.B j) :=
  point (N:=r*s) j.1.property ⟨D.B j,D.hB j⟩

def fn (j : CuspMaassIndex (r*s)) : ℍ → ℂ := (D.rep j).value

theorem has_joint (j : CuspMaassIndex (r*s)) : Joint hr hw (D.fn j) := D.joint j

theorem prod (i j : CuspMaassIndex (r*s)) :
    (∫ z, UpperHalfPlane.petersson ((0:ℕ):ℤ) (D.fn i) (D.fn j) z ∂levelMeasure (r*s)) =
      ⟪D.B i,D.B j⟫_ℂ := by
  simp only [UpperHalfPlane.petersson,Int.natCast_zero,zpow_zero,mul_one]
  exact physical_inner (N:=r*s) i.1.property j.1.property ⟨D.B i,D.hB i⟩ ⟨D.B j,D.hB j⟩

theorem gram : R8MaassGram (r*s) D.fn := by
  classical
  refine ⟨⟨fun i => ?_,fun i j hij => ?_⟩,fun i => (D.rep i).smooth.continuous,
    fun i => (D.rep i).smooth.invariant⟩
  · rw [D.prod,orthonormal_iff_ite.mp D.B.orthonormal,ite_eq_left rfl]
  · rw [D.prod,D.B.orthonormal.2 hij]

theorem gram_sub {I : Type} (e : I → CuspMaassIndex (r*s)) (he : Function.Injective e) :
    R8MaassGram (r*s) (fun i => D.fn (e i)) :=
  ⟨D.gram.toR8Gram.comp he,fun i => D.gram.cont (e i),fun i => D.gram.inv (e i)⟩

def excParam (j : ExcIndex (r*s)) : ℝ := (exceptional_parameter D.B D.hB j).choose

theorem excParam_bounds (j : ExcIndex (r*s)) : 0 < D.excParam j ∧ D.excParam j < 1/2 :=
  (exceptional_parameter D.B D.hB j).choose_spec.1

theorem excParam_eq (j : ExcIndex (r*s)) :
    j.val.1.val⁻¹ - 1 = 1/4 - (D.excParam j:ℂ)^2 :=
  (exceptional_parameter D.B D.hB j).choose_spec.2

theorem ord_table (j : OrdinaryCuspMaassIndex (r*s)) :
    ∃ B, whittakerTable (D.fn j.val) 1 B (ordinaryK (ordParam j)) :=
  (D.rep j.val).ordinary_table (ordParam_eq j)

theorem exc_table (j : ExcIndex (r*s)) :
    ∃ B, whittakerTable (D.fn j.val) 1 B (exceptionalK (D.excParam j)) :=
  (D.rep j.val).exceptional_table (D.excParam_bounds j).1 (D.excParam_bounds j).2 (D.excParam_eq j)

end
end Goldbach.Dyadic2k.HighModulus.R13Mass.Discrete
end

/- Source module R13MassWaves

-/
section
open Filter Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ComplexConjugate Pointwise InnerProductSpace
namespace Goldbach.Dyadic2k.HighModulus.R13Mass
open BilateralLocal.Petersson R8Spectrum R9MS
noncomputable section
open scoped Classical

variable {r s : ℕ} {b d : ℤ}
structure Waves (hr : (r:ℤ) ≠ 0) (hw : (r:ℤ)*1*d-(s:ℤ)*b*1=1) where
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

namespace Waves
variable {hr : (r:ℤ) ≠ 0} {hw : (r:ℤ)*1*d-(s:ℤ)*b*1=1} (V : Waves hr hw)
    [NeZero (r*s)] (hr₀ : Odd r) (hs : Odd s)

def assemble (D : Discrete hr hw) : R12Ortho.Maass r s where
  hr := hr
  b := b
  d := d
  hw := hw
  I := OrdinaryCuspMaassIndex (r*s)
  E := ExcIndex (r*s)
  finiteE := by
    let := cuspMaassIndex_finite_exceptional D.B D.hB
    exact Fintype.ofFinite _
  u := ordParam
  a := D.excParam
  discrete := bounded_ordinary D.B D.hB
  exceptional := D.excParam_bounds
  f i := D.fn i.val
  g i := D.fn i.val
  ordGram := D.gram_sub _ Subtype.val_injective
  excGram := D.gram_sub _ Subtype.val_injective
  ordEigen i := (D.has_joint i.val).1
  excEigen i := (D.has_joint i.val).1
  δ i := (D.has_joint i.val).2.choose
  δx i := (D.has_joint i.val).2.choose
  unitδ i := (D.has_joint i.val).2.choose_spec.1
  unitδx i := (D.has_joint i.val).2.choose_spec.1
  ordAtkin i := (D.has_joint i.val).2.choose_spec.2
  excAtkin i := (D.has_joint i.val).2.choose_spec.2
  o i := (D.ord_table i).choose
  x i := (D.exc_table i).choose
  ordTable i := (D.ord_table i).choose_spec
  excTable i := (D.exc_table i).choose_spec
  C := V.C
  finiteC := V.finiteC
  nonempty := V.nonempty
  F := V.F
  A := V.A
  A' := V.A'
  base := V.base
  left := V.left
  right := V.right
  physical := V.physical

def maass : R12Ortho.Maass r s := V.assemble (Classical.choice (discrete_exists hr hw hr₀ hs))

theorem ord_lap (i : (V.maass hr₀ hs).I) :
    ContDiffOn ℝ 2 ((V.maass hr₀ hs).f i ∘ UpperHalfPlane.ofComplex) {x : ℂ | 0 < x.im} ∧
    ∀ z, cuspPositiveLaplacianAt ((V.maass hr₀ hs).f i) z =
      (1/4 + ((V.maass hr₀ hs).u i:ℂ)^2) * (V.maass hr₀ hs).f i z := by
  let D := Classical.choice (discrete_exists hr hw hr₀ hs)
  let j : OrdinaryCuspMaassIndex (r*s) := i
  refine ⟨(D.rep j.val).contDiff_chart,fun z => ?_⟩
  have h := (D.rep j.val).laplacian z
  exact h.trans (congrArg (fun c : ℂ => c * D.fn j.val z) (ordParam_eq j))

theorem exc_lap (i : (V.maass hr₀ hs).E) :
    ContDiffOn ℝ 2 ((V.maass hr₀ hs).g i ∘ UpperHalfPlane.ofComplex) {x : ℂ | 0 < x.im} ∧
    ∀ z, cuspPositiveLaplacianAt ((V.maass hr₀ hs).g i) z =
      (1/4 - ((V.maass hr₀ hs).a i:ℂ)^2) * (V.maass hr₀ hs).g i z := by
  let D := Classical.choice (discrete_exists hr hw hr₀ hs)
  let j : ExcIndex (r*s) := i
  refine ⟨(D.rep j.val).contDiff_chart,fun z => ?_⟩
  have h := (D.rep j.val).laplacian z
  exact h.trans (congrArg (fun c : ℂ => c * D.fn j.val z) (D.excParam_eq j))

end Waves
end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

/- Source module R15SpecParameter

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Mass.Waves
noncomputable section
variable {r s : ℕ} {b d : ℤ}
    {hr : (r:ℤ) ≠ 0} {hw : (r:ℤ)*1*d-(s:ℤ)*b*1=1} (V : Waves hr hw)
    [NeZero (r*s)] (hr₀ : Odd r) (hs : Odd s)

theorem exc_quarter (i : (V.maass hr₀ hs).E) : (V.maass hr₀ hs).a i ≤ 1/4 := by
  let D := Classical.choice (discrete_exists hr hw hr₀ hs)
  let j : ExcIndex (r*s) := i
  have f := D.rep j.val
  rw [D.excParam_eq j] at f
  exact CuspMaassRepresentative.exceptionalParameter_le_quarter (D.B.orthonormal.ne_zero j.val)
    (D.excParam_bounds j).1.le ((D.excParam_bounds j).2.le.trans (by norm_num)) f

local instance {r₀ s₀ : ℕ} (M₀ : R12Ortho.Maass r₀ s₀) : MeasurableSpace M₀.Label := M₀.labelMeas
local instance {r₀ s₀ : ℕ} (M₀ : R12Ortho.Maass r₀ s₀) : MeasurableSpace M₀.C := M₀.channelMeas

theorem spectrum_quarter : ∀ i, (V.maass hr₀ hs).spectrum.a i ≤ 1/4 := by
  rintro (i | i)
  · cases i with
    | exc j => exact V.exc_quarter hr₀ hs j
    | _ => exact show (0 : ℝ) ≤ 1/4 by norm_num
  · exact show (0 : ℝ) ≤ 1/4 by norm_num

end
end Goldbach.Dyadic2k.HighModulus.R13Mass.Waves
end

/- Source module R11SpecRow

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Set Complex MeasureTheory BilateralLocal.Petersson
open scoped UpperHalfPlane
noncomputable section

def cuspRadialArgument (x y u v : ℝ) : ℝ := ((x - u) ^ 2 + y ^ 2 + v ^ 2) / (2 * y * v)

def cuspRadialHorizontalProfile (k : ℝ → ℂ) (m : ℤ) (z : ℍ) (y : ℝ) : ℂ :=
  ∫ x : ℝ, k (cuspRadialArgument z.re z.im x y) * cuspPhase m x

def kuzInversionPoint {q x y : ℝ} (hq : 0 < q) (hy : 0 < y) : ℍ :=
  let D := q ^ 2 * (x ^ 2 + y ^ 2)
  ⟨⟨-(x / D), y / D⟩, div_pos hy (by positivity)⟩

def crossCuspCommonHeightRow (k : ℝ → ℂ) (m n : ℤ) {M q : ℝ}
    (hM : 0 < M) (hq : 0 < q) (N u x : ℝ) : ℂ :=
  if hu : 0 < u then
    cuspRadialHorizontalProfile (fun r => k ((r - 1) / 2)) n
      (kuzInversionPoint (x := x) hq (div_pos hu hM)) (u / N) * cuspPhase (-m) x
  else 0

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module KuznetsovFourierSlice

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Complex MeasureTheory
open scoped FourierTransform RealInnerProductSpace SchwartzMap Topology

noncomputable section

def kuzComplexSlice (F : ℂ → ℂ) (x : ℝ) : ℂ :=
  ∫ y : ℝ, F (⟨x, y⟩ : ℂ)

private theorem kuzComplex_inner_real (z : ℂ) (t : ℝ) :
    ⟪z, (t : ℂ)⟫ = z.re * t := by
  rw [real_inner_eq_re_inner ℂ]
  rw [RCLike.inner_apply]
  change ((t : ℂ) * (starRingEnd ℂ) z).re = _
  simp [Complex.mul_re, mul_comm]

private theorem integral_mul_kuzComplexSlice (F : ℂ → ℂ) (hF : Integrable F)
    {G : ℝ → ℂ} (hG : Continuous G) (hB : ∀ x, ‖G x‖ ≤ 1) :
    (∫ x : ℝ, G x * kuzComplexSlice F x) = ∫ z : ℂ, G z.re * F z := by
  let e := Complex.measurableEquivRealProd.symm
  let U (z : ℂ) := G z.re * F z
  let V (p : ℝ × ℝ) := U (e p)
  have hMP := Complex.volume_preserving_equiv_real_prod.symm
  have hI : Integrable U := by
    refine hF.norm.mono' ?_ ?_
    · exact (hG.comp Complex.continuous_re).aestronglyMeasurable.mul hF.aestronglyMeasurable
    · filter_upwards [] with z
      change ‖G z.re * F z‖ ≤ ‖F z‖
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hB _)
  have hV₀ : Integrable V := hMP.integrable_comp_of_integrable hI
  have hV : Integrable V ((volume : Measure ℝ).prod volume) := by
    simpa only [Measure.volume_eq_prod] using hV₀
  have hP : (∫ z : ℂ, U z) = ∫ p : ℝ × ℝ, V p :=
    (hMP.integral_comp e.measurableEmbedding U).symm
  change (∫ x : ℝ, G x * kuzComplexSlice F x) = ∫ z : ℂ, U z
  rw [hP, Measure.volume_eq_prod, integral_prod _ hV]
  apply integral_congr_ae
  filter_upwards [] with x
  unfold kuzComplexSlice
  rw [← integral_const_mul]
  rfl

theorem fourier_kuzComplexSlice (F : ℂ → ℂ) (hF : Integrable F) (t : ℝ) :
    𝓕 (kuzComplexSlice F) t = 𝓕 F (t : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul (kuzComplexSlice F) t, Real.fourier_eq' F (t : ℂ)]
  simp_rw [kuzComplex_inner_real, smul_eq_mul, ← mul_assoc]
  let G (x : ℝ) := Complex.exp (((-2 * Real.pi * x * t : ℝ) : ℂ) * I)
  have hG : Continuous G := by unfold G; fun_prop
  have hB (x : ℝ) : ‖G x‖ ≤ 1 := by
    simp only [G, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, Real.exp_zero, le_refl]
  exact integral_mul_kuzComplexSlice F hF hG hB

theorem integrable_kuzComplexSlice {F : ℂ → ℂ} (hF : Integrable F) :
    Integrable (kuzComplexSlice F) := by
  have h := Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_of_integrable hF
  have h' : Integrable (fun p : ℝ × ℝ => F (⟨p.1, p.2⟩ : ℂ)) ((volume : Measure ℝ).prod volume) := by
    change Integrable (fun p : ℝ × ℝ => F (⟨p.1, p.2⟩ : ℂ)) volume at h
    rwa [Measure.volume_eq_prod] at h
  exact h'.integral_prod_left

theorem continuous_kuzComplexSlice (F : 𝓢(ℂ, ℂ)) : Continuous (kuzComplexSlice F) := by
  rw [continuous_iff_continuousAt]
  intro x
  let M := SchwartzMap.seminorm ℝ 0 0 F + SchwartzMap.seminorm ℝ 2 0 F
  let B (y : ℝ) := M * (1 + y ^ 2)⁻¹
  have hBi : Integrable B := integrable_inv_one_add_sq.const_mul M
  have hBound (u y : ℝ) : ‖F (⟨u, y⟩ : ℂ)‖ ≤ B y := by
    let z : ℂ := ⟨u, y⟩
    have hy : |y| ≤ ‖z‖ := Complex.abs_im_le_norm z
    have hy' : y ^ 2 ≤ ‖z‖ ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) hy 2
    have h0 : ‖F z‖ ≤ SchwartzMap.seminorm ℝ 0 0 F := by
      simpa only [pow_zero, one_mul] using SchwartzMap.norm_pow_mul_le_seminorm ℝ F 0 z
    have h2 := SchwartzMap.norm_pow_mul_le_seminorm ℝ F 2 z
    have hSum := add_le_add h0 ((mul_le_mul_of_nonneg_right hy' (norm_nonneg (F z))).trans h2)
    change ‖F z‖ ≤ M * (1 + y ^ 2)⁻¹
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    dsimp only [M]
    nlinarith only [hSum]
  have hC : Continuous (fun p : ℝ × ℝ => F (⟨p.1, p.2⟩ : ℂ)) :=
    F.continuous.comp Complex.equivRealProdCLM.symm.continuous
  apply continuousAt_of_dominated (bound := B)
  · exact Filter.Eventually.of_forall (fun u =>
      (hC.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · exact Filter.Eventually.of_forall (fun u => Filter.Eventually.of_forall (hBound u))
  · exact hBi
  · exact Filter.Eventually.of_forall (fun y =>
      (hC.comp (continuous_id.prodMk continuous_const)).continuousAt)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10AngularSeries

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Complex MeasureTheory Set
open scoped Topology

noncomputable section

theorem integral_kuz_even_cos_power (n : ℕ) :
    (∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ (2 * n)) =
      2 * Real.pi * (Nat.factorial (2 * n) : ℝ) / (4 ^ n * (Nat.factorial n : ℝ) ^ 2) := by
  induction n with
  | zero => simp [intervalIntegral.integral_const, two_mul]
  | succ n ih =>
      rw [Nat.mul_succ, integral_cos_pow, Real.sin_pi, Real.sin_neg, Real.sin_pi, neg_zero,
        mul_zero, mul_zero, sub_self, zero_div, zero_add, ih]
      push_cast
      rw [Nat.factorial_succ (2 * n + 1), Nat.factorial_succ (2 * n), Nat.factorial_succ n, pow_succ (4 : ℝ)]
      push_cast
      have hF : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
      have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
      have h₂ : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hF, h₁, h₂]
      ring

theorem integral_kuz_angular_cosine_series (x : ℝ) :
    (∫ θ in (-Real.pi)..Real.pi, Real.cos (x * Real.cos θ)) =
      2 * Real.pi * ∑' n : ℕ, (-1 : ℝ) ^ n * (x ^ 2 / 4) ^ n / (Nat.factorial n : ℝ) ^ 2 := by
  let K := Ioc (-Real.pi) Real.pi
  let μ := (volume : Measure ℝ).restrict K
  let : IsFiniteMeasure μ := ⟨by
    rw [show μ univ = volume K from Measure.restrict_apply_univ K]
    exact lt_of_le_of_lt (measure_mono Ioc_subset_Icc_self) isCompact_Icc.measure_lt_top⟩
  let F (n : ℕ) (θ : ℝ) : ℝ := (-1) ^ n * (x * Real.cos θ) ^ (2 * n) / (Nat.factorial (2 * n) : ℝ)
  have hI (n : ℕ) : Integrable (F n) μ := by
    have hC : Continuous (F n) := by dsimp only [F]; fun_prop
    exact ((hC.intervalIntegrable (-Real.pi) Real.pi).1 : Integrable (F n) μ)
  have hBound (n : ℕ) (θ : ℝ) : ‖F n θ‖ ≤ |x| ^ (2 * n) / (Nat.factorial (2 * n) : ℝ) := by
    rw [Real.norm_eq_abs]
    simp only [F, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Nat.abs_cast]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) _
  have hS : Summable (fun n => ∫ θ, ‖F n θ‖ ∂μ) := by
    have hs := (Real.hasSum_cosh |x|).summable.mul_left (2 * Real.pi)
    apply hs.of_nonneg_of_le (fun n => integral_nonneg (fun θ => norm_nonneg _))
    intro n
    have hM : Integrable (fun _ : ℝ => |x| ^ (2 * n) / (Nat.factorial (2 * n) : ℝ)) μ := integrable_const _
    refine (integral_mono (hI n).norm hM (hBound n)).trans_eq ?_
    rw [integral_const, measureReal_def, show μ univ = volume K from Measure.restrict_apply_univ K,
      smul_eq_mul, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  change (∫ θ, Real.cos (x * Real.cos θ) ∂μ) = _
  have hcos (θ : ℝ) : Real.cos (x * Real.cos θ) = ∑' n : ℕ, F n θ := (Real.hasSum_cos _).tsum_eq.symm
  simp_rw [hcos]
  rw [← integral_tsum_of_summable_integral_norm hI hS, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hF (θ : ℝ) : F n θ = (((-1 : ℝ) ^ n * x ^ (2 * n)) / (Nat.factorial (2 * n) : ℝ)) *
      Real.cos θ ^ (2 * n) := by dsimp only [F]; rw [mul_pow]; ring
  simp_rw [hF, integral_const_mul]
  change _ * (∫ θ in K, Real.cos θ ^ (2 * n)) = _
  rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_kuz_even_cos_power,
    div_pow, pow_mul]
  have h₁ : (Nat.factorial (2 * n) : ℝ) ≠ 0 := by positivity
  have h₂ : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  have h₃ : (4 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h₁, h₂, h₃]

theorem besselJ_zero_order_series (z : ℂ) :
    besselJ 0 z = ∑' n : ℕ, (-1 : ℂ) ^ n * (z ^ 2 / 4) ^ n / (Nat.factorial n : ℂ) ^ 2 := by
  rw [besselJ_def]
  simp only [Complex.cpow_zero, zero_add, one_mul]
  have hS (w : ℂ) : regularizedHGFun 0 ({1} : Multiset ℂ) w =
      ∑' n : ℕ, w ^ n * regularizedHGFunCoeff 0 ({1} : Multiset ℂ) n := by
    unfold regularizedHGFun regularizedHGFunSeries
    rw [← FormalMultilinearSeries.ofScalarsSum, FormalMultilinearSeries.ofScalars_sum_eq]
    apply tsum_congr
    intro j
    rw [smul_eq_mul, mul_comm]
  rw [hS]
  apply tsum_congr
  intro n
  have hG : Gamma (1 + (n : ℂ)) = (Nat.factorial n : ℂ) := by
    rw [add_comm, Complex.Gamma_nat_eq_factorial]
  simp only [regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
    Multiset.map_singleton, Multiset.prod_singleton, hG]
  rw [show -((z / 2) ^ 2) = (-1 : ℂ) * (z ^ 2 / 4) by ring, mul_pow]
  ring

theorem r10_full_circle (x : ℝ) :
    (∫ θ in Ioo (-Real.pi) Real.pi, (Real.cos (x * Real.cos θ + 0 * Real.sin θ) : ℂ)) =
      (2 * Real.pi : ℝ) • r9J0 x := by
  simp only [zero_mul,add_zero]
  rw [← integral_Ioc_eq_integral_Ioo, integral_complex_ofReal,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_kuz_angular_cosine_series]
  let S : ℝ := ∑' n : ℕ, (-1 : ℝ) ^ n * (x ^ 2 / 4) ^ n / (Nat.factorial n : ℝ) ^ 2
  have hJ : (S : ℂ) = besselJ 0 (x : ℂ) := by
    dsimp only [S]
    rw [besselJ_zero_order_series, Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    push_cast
    rfl

  rw [Complex.ofReal_mul, hJ, Complex.real_smul]
  rfl

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10PlanarRadial

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Complex MeasureTheory Set

noncomputable section

private theorem radialSq_pair_integrable {H : ℝ → ℂ} (hH : Continuous H)
    {R : ℝ} (_hR : 0 ≤ R) (hCut : ∀ t > R, H t = 0) :
    Integrable (fun p : ℝ × ℝ => H (p.1 ^ 2 + p.2 ^ 2)) ((volume : Measure ℝ).prod volume) := by
  rw [← Measure.volume_eq_prod]
  apply (hH.comp (by fun_prop : Continuous (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2))).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (K := Icc (-(Real.sqrt R)) (Real.sqrt R) ×ˢ Icc (-(Real.sqrt R)) (Real.sqrt R))
    (isCompact_Icc.prod isCompact_Icc)
  intro p hp
  apply hCut
  by_contra! h
  have h1 : p.1 ^ 2 ≤ R := by nlinarith [sq_nonneg p.2]
  have h2 : p.2 ^ 2 ≤ R := by nlinarith [sq_nonneg p.1]
  exact hp ⟨abs_le.mp (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1),
    abs_le.mp (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h2)⟩

private theorem integral_rpow_two_substitute (H : ℝ → ℂ) :
    (∫ r in Ioi (0 : ℝ), H r) = (2 : ℝ) • ∫ r in Ioi (0 : ℝ), r • H (r ^ 2) := by
  let f (r : ℝ) := r ^ 2
  have hD (r : ℝ) : HasDerivAt f (2 * r) r := by
    convert (hasDerivAt_id r).pow 2 using 1
    · rfl
    · norm_num [Pi.pow_apply]
  have hMono : MonotoneOn f (Ioi (0 : ℝ)) :=
    fun _ hx _ _ hxy => pow_le_pow_left₀ (le_of_lt hx) hxy 2
  have hImage : f '' Ioi (0 : ℝ) = Ioi 0 := by
    ext r
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact pow_pos (show 0 < x from hx) 2
    · intro hr
      exact ⟨Real.sqrt r, Real.sqrt_pos.mpr hr, Real.sq_sqrt hr.le⟩
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
    (fun r _ => (hD r).hasDerivWithinAt) hMono H
  rw [hImage] at h
  simp_rw [mul_smul] at h
  rw [integral_smul] at h
  exact h

theorem integral_kuzPlanarRadial {H : ℝ → ℂ} (hH : Continuous H) {R : ℝ} (hR : 0 ≤ R)
    (hCut : ∀ t > R, H t = 0) :
    (∫ s : ℝ, ∫ w : ℝ, H (s ^ 2 + w ^ 2)) = (Real.pi : ℝ) • ∫ r in Ioi (0 : ℝ), H r := by
  let F (p : ℝ × ℝ) := H (p.1 ^ 2 + p.2 ^ 2)
  have hInt := radialSq_pair_integrable hH hR hCut
  have hP (p : ℝ × ℝ) : F (dyadicClosureGlobalPolarCoord.symm p) = H (p.1 ^ 2) := by
    have hEq : ((dyadicClosureGlobalPolarCoord.symm p).1) ^ 2 + ((dyadicClosureGlobalPolarCoord.symm p).2) ^ 2 = p.1 ^ 2 := by
      change (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2
      rw [mul_pow, mul_pow, ← mul_add, add_comm (Real.cos p.2 ^ 2), Real.sin_sq_add_cos_sq, mul_one]
    exact congrArg H hEq
  rw [integral_integral hInt, ← Measure.volume_eq_prod]
  change (∫ p, F p) = _
  rw [← integral_comp_polarCoord_symm F, dyadicClosureGlobalPolarCoordTarget]
  simp_rw [hP]
  have hNorm : (∫ θ in Ioo (-Real.pi) Real.pi, (1 : ℂ)) = (2 * Real.pi : ℝ) := by
    rw [integral_const, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), Complex.real_smul, mul_one]
    congr 1
    ring
  rw [Measure.volume_eq_prod]
  calc
    _ = (∫ r in Ioi (0 : ℝ), r • H (r ^ 2)) * ∫ θ in Ioo (-Real.pi) Real.pi, (1 : ℂ) := by
      simpa only [mul_one] using setIntegral_prod_mul (fun r : ℝ => r • H (r ^ 2))
        (fun _ : ℝ => (1 : ℂ)) (Ioi 0) (Ioo (-Real.pi) Real.pi)
    _ = _ := by
      rw [hNorm, integral_rpow_two_substitute H, smul_smul, Complex.real_smul, mul_comm Real.pi]
      exact mul_comm _ _

theorem integral_kuzPlanarRadial_cosine_of_integrable {k : ℝ → ℂ}
    (hRad : Integrable (fun p : ℝ × ℝ => k (p.1 ^ 2 + p.2 ^ 2)) ((volume : Measure ℝ).prod volume))
    {a : ℝ} (ha : 0 ≤ a) :
    (∫ x : ℝ, ∫ y : ℝ, k (x ^ 2 + y ^ 2) * (Real.cos (a * x) : ℂ)) =
      (Real.pi : ℝ) • ∫ t in Ioi (0 : ℝ), k t * r9J0 (a * Real.sqrt t) := by
  let F (p : ℝ × ℝ) := k (p.1 ^ 2 + p.2 ^ 2) * (Real.cos (a * p.1) : ℂ)
  have hI : Integrable F ((volume : Measure ℝ).prod volume) := by
    have hCos : Continuous (fun p : ℝ × ℝ => (Real.cos (a * p.1) : ℂ)) :=
      Complex.continuous_ofReal.comp (by fun_prop)
    have hBound : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), ‖(Real.cos (a * p.1) : ℂ)‖ ≤ 1 := by
      filter_upwards [] with p
      simpa only [Complex.norm_real, Real.norm_eq_abs] using Real.abs_cos_le_one (a * p.1)
    simpa only [F, mul_comm] using hRad.bdd_mul (c := 1) hCos.aestronglyMeasurable hBound
  rw [integral_integral hI, ← Measure.volume_eq_prod]
  change (∫ p, F p) = _
  rw [← integral_comp_polarCoord_symm F, dyadicClosureGlobalPolarCoordTarget, Measure.volume_eq_prod,
    ← Measure.prod_restrict]
  let A := Ioi (0 : ℝ)
  let B := Ioo (-Real.pi) Real.pi
  have hFI : Integrable (fun p : ℝ × ℝ => p.1 • F (dyadicClosureGlobalPolarCoord.symm p))
      (((volume : Measure ℝ).restrict A).prod ((volume : Measure ℝ).restrict B)) := by
    have hDom := dyadicClosureGlobalPolarCoord.open_target.measurableSet
    have hSrc : IntegrableOn F (dyadicClosureGlobalPolarCoord.symm '' dyadicClosureGlobalPolarCoord.target) volume :=
      (show Integrable F volume by rwa [Measure.volume_eq_prod]).integrableOn
    have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hDom
      (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt) dyadicClosureGlobalPolarCoord.symm.injOn F).mp hSrc
    have hg : IntegrableOn (fun p : ℝ × ℝ => p.1 • F (dyadicClosureGlobalPolarCoord.symm p))
        dyadicClosureGlobalPolarCoord.target volume := by
      refine h.congr_fun ?_ hDom
      intro p hp
      have hp' : 0 < p.1 := hp.1
      dsimp only
      rw [det_fderivPolarCoordSymm, abs_of_pos hp']
    unfold IntegrableOn at hg
    rwa [dyadicClosureGlobalPolarCoordTarget, Measure.volume_eq_prod, ← Measure.prod_restrict] at hg
  rw [integral_prod _ hFI]
  have hRow (u : ℝ) (hu : u ∈ A) :
      (∫ θ in B, u • F (dyadicClosureGlobalPolarCoord.symm (u, θ))) =
        (2 * Real.pi : ℝ) • (u • (k (u ^ 2) * r9J0 (a * u))) := by
    have hv : 0 ≤ a * u := mul_nonneg ha (le_of_lt hu)
    have hθ (θ : ℝ) : F (dyadicClosureGlobalPolarCoord.symm (u, θ)) =
        k (u ^ 2) * (Real.cos ((a * u) * Real.cos θ + 0 * Real.sin θ) : ℂ) := by
      change k ((u * Real.cos θ) ^ 2 + (u * Real.sin θ) ^ 2) * (Real.cos (a * (u * Real.cos θ)) : ℂ) = _
      rw [mul_pow, mul_pow, ← mul_add, add_comm (Real.cos θ ^ 2), Real.sin_sq_add_cos_sq, mul_one,
        zero_mul, add_zero, mul_assoc]
    simp_rw [hθ, integral_smul, integral_const_mul]
    rw [r10_full_circle]
    simp only [Complex.real_smul, Complex.ofReal_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hRow, integral_smul]
  let G (t : ℝ) := k t * r9J0 (a * Real.sqrt t)
  have hG (u : ℝ) (hu : 0 < u) : u • (k (u ^ 2) * r9J0 (a * u)) = u • G (u ^ 2) := by
    dsimp only [G]
    rw [Real.sqrt_sq hu.le]
  rw [setIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))) (fun u hu => hG u hu)]
  change (2 * Real.pi : ℝ) • (∫ u in Ioi (0 : ℝ), u • G (u ^ 2)) =
    (Real.pi : ℝ) • ∫ t in Ioi (0 : ℝ), G t
  rw [integral_rpow_two_substitute G, smul_smul]
  congr 1
  ring

theorem integral_kuzPlanarRadial_cosine {k : ℝ → ℂ} (hk : Continuous k)
    {R : ℝ} (hR : 0 ≤ R) (hCut : ∀ t > R, k t = 0) {a : ℝ} (ha : 0 ≤ a) :
    (∫ x : ℝ, ∫ y : ℝ, k (x ^ 2 + y ^ 2) * (Real.cos (a * x) : ℂ)) =
      (Real.pi : ℝ) • ∫ t in Ioi (0 : ℝ), k t * r9J0 (a * Real.sqrt t) :=
  integral_kuzPlanarRadial_cosine_of_integrable (radialSq_pair_integrable hk hR hCut) ha
def kuzAbelSlice (k : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y : ℝ, k (x ^ 2 + y ^ 2)

theorem integral_kuzAbelSlice_cosine {k : ℝ → ℂ} (hk : Continuous k)
    {R : ℝ} (hR : 0 ≤ R) (hCut : ∀ t > R, k t = 0) {a : ℝ} (ha : 0 ≤ a) :
    (∫ x : ℝ, kuzAbelSlice k x * (Real.cos (a * x) : ℂ)) =
      (Real.pi : ℝ) • ∫ t in Ioi (0 : ℝ), k t * r9J0 (a * Real.sqrt t) := by
  unfold kuzAbelSlice
  simp_rw [← integral_mul_const]
  exact integral_kuzPlanarRadial_cosine hk hR hCut ha

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10FourierRadial

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Complex MeasureTheory
open Set
open scoped ContDiff FourierTransform SchwartzMap

noncomputable section

def IsKuzRadial (F : ℂ → ℂ) : Prop :=
  ∀ z w : ℂ, ‖z‖ = ‖w‖ → F z = F w

private def kuzComplexRotation (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := u * z
  invFun z := u⁻¹ * z
  left_inv z := by
    have hNe : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
    change u⁻¹ * (u * z) = _
    rw [← mul_assoc, inv_mul_cancel₀ hNe, one_mul]
  right_inv z := by
    have hNe : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
    change u * (u⁻¹ * z) = _
    rw [← mul_assoc, mul_inv_cancel₀ hNe, one_mul]
  map_add' z w := mul_add _ _ _
  map_smul' a z := by
    simp only [RingHom.id_apply, Complex.real_smul]
    ring
  norm_map' z := by
    change ‖u * z‖ = _
    rw [norm_mul, hu, one_mul]

theorem IsKuzRadial.fourier {F : ℂ → ℂ} (hF : IsKuzRadial F) : IsKuzRadial (𝓕 F) := by
  intro z w hzw
  by_cases hz : z = 0
  · have hw : w = 0 := norm_eq_zero.mp (by simpa only [hz, norm_zero] using hzw.symm)
    rw [hz, hw]
  · let u := w / z
    have hu : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_div, ← hzw, div_self (norm_ne_zero_iff.mpr hz)]
    let A := kuzComplexRotation u hu
    have hAz : A z = w := by
      change w / z * z = w
      exact div_mul_cancel₀ w hz
    have hInv : F ∘ A = F := funext fun t => hF (A t) t (A.norm_map t)
    have h := Real.fourier_comp_linearIsometry A F z
    simpa only [hInv, hAz] using h

theorem IsKuzRadial.fourierInv {F : ℂ → ℂ} (hF : IsKuzRadial F) :
    IsKuzRadial (𝓕⁻ F) := by
  intro z w hzw
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg]
  exact hF.fourier (-z) (-w) (by simpa only [norm_neg] using hzw)

def kuzRadialFromPlane (F : ℂ → ℂ) (t : ℝ) : ℂ := F (Real.sqrt t : ℂ)

theorem kuzAbelSlice_kuzRadialFromPlane {F : ℂ → ℂ} (hF : IsKuzRadial F) (x : ℝ) :
    kuzAbelSlice (kuzRadialFromPlane F) x = kuzComplexSlice F x := by
  unfold kuzAbelSlice kuzComplexSlice kuzRadialFromPlane
  apply integral_congr_ae
  filter_upwards [] with y
  apply hF
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_def, Complex.normSq_apply, ← pow_two, ← pow_two]

def kuzRadialFrequency (f : ℝ → ℂ) {R : ℝ} (_hR : 0 ≤ R) (hf : ContDiff ℝ ∞ f)
    (hCut : ∀ t > R, f t = 0) : 𝓢(ℂ, ℂ) := by
  let F (z : ℂ) := f (Complex.normSq z)
  have hS : ContDiff ℝ ∞ (Complex.normSq : ℂ → ℝ) := by
    have hRe : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
    have hIm : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
    have hEq : (Complex.normSq : ℂ → ℝ) = fun z => z.re * z.re + z.im * z.im :=
      funext Complex.normSq_apply
    rw [hEq]
    exact (hRe.mul hRe).add (hIm.mul hIm)
  have hF : ContDiff ℝ ∞ F := hf.comp hS
  have hFs : HasCompactSupport F := by
    apply HasCompactSupport.intro (K := Metric.closedBall (0 : ℂ) (Real.sqrt R)) (isCompact_closedBall _ _)
    intro z hz
    apply hCut
    by_contra! h
    apply hz
    rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg z)]
    apply Real.sqrt_le_sqrt
    simpa only [Complex.normSq_eq_norm_sq] using h
  exact hFs.toSchwartzMap hF

theorem isKuzRadial_frequency (f : ℝ → ℂ) {R : ℝ} (hR : 0 ≤ R) (hf : ContDiff ℝ ∞ f)
    (hCut : ∀ t > R, f t = 0) : IsKuzRadial (kuzRadialFrequency f hR hf hCut) := by
  intro z w h
  change f (Complex.normSq z) = f (Complex.normSq w)
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h]

theorem fourier_kuzAbelSlice_inverseRadial (f : ℝ → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hf : ContDiff ℝ ∞ f) (hCut : ∀ t > R, f t = 0) (t : ℝ) :
    let P : 𝓢(ℂ, ℂ) := 𝓕⁻ (kuzRadialFrequency f hR hf hCut)
    𝓕 (kuzAbelSlice (kuzRadialFromPlane (P : ℂ → ℂ))) t = f (t ^ 2) := by
  let F := kuzRadialFrequency f hR hf hCut
  let P : 𝓢(ℂ, ℂ) := 𝓕⁻ F
  have hInv : IsKuzRadial (P : ℂ → ℂ) := by
    rw [SchwartzMap.fourierInv_coe]
    exact (isKuzRadial_frequency f hR hf hCut).fourierInv
  have hA : kuzAbelSlice (kuzRadialFromPlane (P : ℂ → ℂ)) = kuzComplexSlice P :=
    funext (kuzAbelSlice_kuzRadialFromPlane hInv)
  change 𝓕 (kuzAbelSlice (kuzRadialFromPlane (P : ℂ → ℂ))) t = f (t ^ 2)
  rw [hA, fourier_kuzComplexSlice _ P.integrable]
  have hFourier : 𝓕 (P : ℂ → ℂ) = F := by
    rw [← SchwartzMap.fourier_coe]
    simp [P]
  rw [hFourier]
  change f (Complex.normSq (t : ℂ)) = f (t ^ 2)
  rw [Complex.normSq_ofReal, pow_two]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10FourierCosine

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Complex MeasureTheory Filter Set
open scoped ContDiff FourierTransform SchwartzMap

noncomputable section

theorem fourierInv_eq_cosine_of_even {G : ℝ → ℂ} (hG : Integrable G)
    (he : Function.Even G) (x : ℝ) :
    (𝓕⁻ G) x = 2 * ∫ t in Ioi (0 : ℝ), G t * (Real.cos (2 * Real.pi * t * x) : ℂ) := by
  let W (t : ℝ) := Complex.exp (((2 * Real.pi * t * x : ℝ) : ℂ) * I) * G t
  have hW : Integrable W := by
    refine hG.norm.mono' ?_ ?_
    · have hC : Continuous (fun t : ℝ => Complex.exp (((2 * Real.pi * t * x : ℝ) : ℂ) * I)) := by
        fun_prop
      exact hC.aestronglyMeasurable.mul hG.aestronglyMeasurable
    · filter_upwards [] with t
      simp only [W, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, Real.exp_zero, one_mul, le_refl]
  have hInv : (𝓕⁻ G) x = ∫ t : ℝ, W t := by
    rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae (Eventually.of_forall fun t => ?_)
    rw [smul_eq_mul]
    dsimp only [W]
    congr 3
    ring_nf
  have hReflect : (∫ t in Iic (0 : ℝ), W t) = ∫ t in Ioi (0 : ℝ), W (-t) := by simp
  have hPair (t : ℝ) : W t + W (-t) = 2 * (G t * (Real.cos (2 * Real.pi * t * x) : ℂ)) := by
    simp only [W, he t, mul_neg, Complex.ofReal_neg, neg_mul, Complex.ofReal_cos, Complex.cos]
    ring_nf
  rw [hInv, ← integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hW, compl_Ioi, hReflect,
    ← integral_add hW.integrableOn hW.comp_neg.integrableOn]
  simp_rw [hPair, integral_const_mul]

theorem fourier_eq_cosine_integral_of_even {G : ℝ → ℂ} (hG : Integrable G)
    (he : Function.Even G) (x : ℝ) :
    𝓕 G x = ∫ t : ℝ, G t * (Real.cos (2 * Real.pi * t * x) : ℂ) := by
  let W (t : ℝ) := G t * (Real.cos (2 * Real.pi * t * x) : ℂ)
  have hW : Integrable W := by
    have hC : Continuous (fun t : ℝ => (Real.cos (2 * Real.pi * t * x) : ℂ)) :=
      Complex.continuous_ofReal.comp (by fun_prop)
    apply hG.norm.mono' (hG.aestronglyMeasurable.mul hC.aestronglyMeasurable)
    filter_upwards [] with t
    change ‖G t * (Real.cos (2 * Real.pi * t * x) : ℂ)‖ ≤ ‖G t‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  have hEven (t : ℝ) : W (-t) = W t := by
    simp only [W, he t, mul_neg, neg_mul, Real.cos_neg]
  have hRe : (∫ t in Iic (0 : ℝ), W t) = ∫ t in Ioi (0 : ℝ), W (-t) := by simp
  have hInv := fourierInv_eq_cosine_of_even hG he (-x)
  rw [Real.fourierInv_eq_fourier_neg, neg_neg] at hInv
  simp only [mul_neg, Real.cos_neg] at hInv
  change 𝓕 G x = ∫ t : ℝ, W t
  rw [hInv]
  change 2 * (∫ t in Ioi (0 : ℝ), W t) = ∫ t : ℝ, W t
  rw [← integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hW, compl_Ioi, hRe]
  simp_rw [hEven]
  exact two_mul _

theorem kuzAbelSlice_inverseRadial_cosine (f : ℝ → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hf : ContDiff ℝ ∞ f) (hCut : ∀ t > R, f t = 0) (x : ℝ) :
    let P : 𝓢(ℂ, ℂ) := 𝓕⁻ (kuzRadialFrequency f hR hf hCut)
    kuzAbelSlice (kuzRadialFromPlane (P : ℂ → ℂ)) x =
      2 * ∫ t in Ioi (0 : ℝ), f (t ^ 2) * (Real.cos (2 * Real.pi * t * x) : ℂ) := by
  let F := kuzRadialFrequency f hR hf hCut
  let P : 𝓢(ℂ, ℂ) := 𝓕⁻ F
  let A := kuzAbelSlice (kuzRadialFromPlane (P : ℂ → ℂ))
  let G (t : ℝ) := f (t ^ 2)
  have hRad : IsKuzRadial (P : ℂ → ℂ) := by
    rw [SchwartzMap.fourierInv_coe]
    exact (isKuzRadial_frequency f hR hf hCut).fourierInv
  have hA : A = kuzComplexSlice P := funext (kuzAbelSlice_kuzRadialFromPlane hRad)
  have hAC : Continuous A := by rw [hA]; exact continuous_kuzComplexSlice P
  have hAI : Integrable A := by rw [hA]; exact integrable_kuzComplexSlice P.integrable
  have hAG : 𝓕 A = G := funext (fourier_kuzAbelSlice_inverseRadial f hR hf hCut)
  have hG : Integrable G := by
    have hCont : Continuous G := hf.continuous.comp (continuous_id.pow 2)
    apply hCont.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (K := Icc (-(Real.sqrt R)) (Real.sqrt R)) isCompact_Icc
    intro t ht
    apply hCut
    by_contra! h
    apply ht
    apply abs_le.mp
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt h
  have hEq := hAC.fourierInv_fourier_eq hAI (hAG.symm ▸ hG)
  rw [hAG] at hEq
  change A x = _
  rw [← hEq, fourierInv_eq_cosine_of_even hG]
  intro t
  simp only [G, neg_sq]

theorem kuzAbelSlice_inverseRadial_cosine_interval (f : ℝ → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hf : ContDiff ℝ ∞ f) (hCut : ∀ t > R, f t = 0) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hSupp : ∀ v ∈ Ioi (0 : ℝ), v ∉ Icc a b → f ((v / (2 * Real.pi)) ^ 2) = 0) (x : ℝ) :
    let P : 𝓢(ℂ, ℂ) := 𝓕⁻ (kuzRadialFrequency f hR hf hCut)
    kuzAbelSlice (kuzRadialFromPlane (P : ℂ → ℂ)) x =
      ((Real.pi : ℂ)⁻¹) * ∫ v in a..b, f ((v / (2 * Real.pi)) ^ 2) * (Real.cos (v * x) : ℂ) := by
  let G (v : ℝ) := f ((v / (2 * Real.pi)) ^ 2) * (Real.cos (v * x) : ℂ)
  have hArg (t : ℝ) : G ((2 * Real.pi) * t) = f (t ^ 2) * (Real.cos (2 * Real.pi * t * x) : ℂ) := by
    dsimp only [G]
    rw [mul_div_cancel_left₀ _ (by positivity : 2 * Real.pi ≠ 0)]
  have hSet : (∫ v in Ioi (0 : ℝ), G v) = ∫ v in a..b, G v := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    calc
      _ = ∫ v in Ioi (0 : ℝ), (Icc a b).indicator G v := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro v hv
        by_cases h : v ∈ Icc a b
        · rw [indicator_of_mem h]
        · rw [indicator_of_notMem h]
          exact mul_eq_zero_of_left (hSupp v hv h) _
      _ = _ := by
        have hSub : Icc a b ⊆ Ioi (0 : ℝ) := fun _ h => ha.trans_le h.1
        rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hSub]
  let P : 𝓢(ℂ, ℂ) := 𝓕⁻ (kuzRadialFrequency f hR hf hCut)
  change kuzAbelSlice (kuzRadialFromPlane (P : ℂ → ℂ)) x =
    ((Real.pi : ℂ)⁻¹) * ∫ v in a..b, G v
  rw [show kuzAbelSlice (kuzRadialFromPlane (P : ℂ → ℂ)) x = _ from
    kuzAbelSlice_inverseRadial_cosine f hR hf hCut x, ← hSet]
  simp_rw [← hArg]
  rw [integral_comp_mul_left_Ioi G 0 (by positivity : 0 < 2 * Real.pi), mul_zero,
    Complex.real_smul, Complex.ofReal_inv]
  push_cast
  field_simp [Real.pi_ne_zero]

theorem integral_kuzRadialFromPlane_j0_inverse (f : ℝ → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hf : ContDiff ℝ ∞ f) (hCut : ∀ r > R, f r = 0) {a : ℝ} (ha : 0 ≤ a) :
    let P : 𝓢(ℂ, ℂ) := 𝓕⁻ (kuzRadialFrequency f hR hf hCut)
    (Real.pi : ℝ) • (∫ r in Ioi (0 : ℝ), kuzRadialFromPlane (P : ℂ → ℂ) r *
      r9J0 (a * Real.sqrt r)) = f ((a / (2 * Real.pi)) ^ 2) := by
  let F := kuzRadialFrequency f hR hf hCut
  let P : 𝓢(ℂ, ℂ) := 𝓕⁻ F
  let k := kuzRadialFromPlane (P : ℂ → ℂ)
  let A := kuzAbelSlice k
  have hRad : IsKuzRadial (P : ℂ → ℂ) := by
    rw [SchwartzMap.fourierInv_coe]
    exact (isKuzRadial_frequency f hR hf hCut).fourierInv
  have hA : A = kuzComplexSlice P := funext (kuzAbelSlice_kuzRadialFromPlane hRad)
  have hAI : Integrable A := by rw [hA]; exact integrable_kuzComplexSlice P.integrable
  have hEven : Function.Even A := by
    intro x
    unfold A kuzAbelSlice
    simp only [neg_sq]
  have hFreq := fourier_kuzAbelSlice_inverseRadial f hR hf hCut (a / (2 * Real.pi))
  change 𝓕 A (a / (2 * Real.pi)) = _ at hFreq
  rw [fourier_eq_cosine_integral_of_even hAI hEven] at hFreq
  have hP (p : ℝ × ℝ) : k (p.1 ^ 2 + p.2 ^ 2) = P (⟨p.1, p.2⟩ : ℂ) := by
    apply hRad
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_def, Complex.normSq_apply, ← pow_two, ← pow_two]
  have hIP : Integrable (fun p : ℝ × ℝ => k (p.1 ^ 2 + p.2 ^ 2)) ((volume : Measure ℝ).prod volume) := by
    simp_rw [hP]
    have h := Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_of_integrable P.integrable
    change Integrable (fun p : ℝ × ℝ => P (⟨p.1, p.2⟩ : ℂ)) volume at h
    rwa [Measure.volume_eq_prod] at h
  have hArg (t : ℝ) : 2 * Real.pi * t * (a / (2 * Real.pi)) = a * t := by
    field_simp [Real.pi_ne_zero]
  simp_rw [hArg, A, kuzAbelSlice, ← integral_mul_const] at hFreq
  exact (integral_kuzPlanarRadial_cosine_of_integrable hIP ha).symm.trans hFreq

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10InverseHankel

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Complex MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap

noncomputable section

theorem kuzRadialFromPlane_inverse_eq_hankel (f : ℝ → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hf : ContDiff ℝ ∞ f) (hCut : ∀ t > R, f t = 0) (r : ℝ) :
    let P : 𝓢(ℂ, ℂ) := 𝓕⁻ (kuzRadialFrequency f hR hf hCut)
    kuzRadialFromPlane (P : ℂ → ℂ) r =
      (Real.pi : ℝ) • ∫ s in Ioi (0 : ℝ), f s * r9J0 ((2 * Real.pi * Real.sqrt r) * Real.sqrt s) := by
  let G := kuzRadialFrequency f hR hf hCut
  let H : ℝ → ℂ := kuzComplexSlice G
  have hH : Integrable H := integrable_kuzComplexSlice G.integrable
  have hS : H = kuzAbelSlice f := by
    funext t
    unfold H kuzComplexSlice kuzAbelSlice
    apply integral_congr_ae
    filter_upwards [] with y
    change f (normSq (⟨t, y⟩ : ℂ)) = f (t ^ 2 + y ^ 2)
    rw [Complex.normSq_apply, pow_two, pow_two]
  have hEven : Function.Even H := by
    intro t
    rw [hS]
    simp only [kuzAbelSlice, neg_sq]
  have hP (p : ℝ × ℝ) : f (p.1 ^ 2 + p.2 ^ 2) = G (⟨p.1, p.2⟩ : ℂ) := by
    change f (p.1 ^ 2 + p.2 ^ 2) = f (normSq (⟨p.1, p.2⟩ : ℂ))
    rw [Complex.normSq_apply, pow_two, pow_two]
  have hIP : Integrable (fun p : ℝ × ℝ => f (p.1 ^ 2 + p.2 ^ 2)) ((volume : Measure ℝ).prod volume) := by
    simp_rw [hP]
    have h := Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_of_integrable G.integrable
    change Integrable (fun p : ℝ × ℝ => G (⟨p.1, p.2⟩ : ℂ)) volume at h
    rwa [Measure.volume_eq_prod] at h
  change ((𝓕⁻ G : 𝓢(ℂ, ℂ)) : ℂ → ℂ) (↑(Real.sqrt r) : ℂ) = _
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, ← Complex.ofReal_neg,
    ← fourier_kuzComplexSlice (G : ℂ → ℂ) G.integrable]
  change 𝓕 H (-Real.sqrt r) = _
  rw [fourier_eq_cosine_integral_of_even hH hEven, hS]
  simp only [mul_neg, Real.cos_neg]
  have hArg (x : ℝ) : 2 * Real.pi * x * Real.sqrt r = (2 * Real.pi * Real.sqrt r) * x := by ring
  simp_rw [hArg, kuzAbelSlice, ← integral_mul_const]
  exact integral_kuzPlanarRadial_cosine_of_integrable hIP (by positivity)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10SchwartzArea

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Complex Filter MeasureTheory Set
open scoped SchwartzMap

noncomputable section

private theorem norm_radialFromPlane_cubic (P : 𝓢(ℂ, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≥ 1, r ^ 3 * ‖kuzRadialFromPlane (P : ℂ → ℂ) ((r - 1) / 2)‖ ≤ C := by
  let C₀ := SchwartzMap.seminorm ℝ 0 0 P
  let C₆ := SchwartzMap.seminorm ℝ 6 0 P
  have hC₀ : 0 ≤ C₀ := apply_nonneg _ _
  have hC₆ : 0 ≤ C₆ := apply_nonneg _ _
  refine ⟨8 * C₀ + 64 * C₆, by positivity, fun r hr => ?_⟩
  let z : ℂ := (Real.sqrt ((r - 1) / 2) : ℂ)
  change r ^ 3 * ‖P z‖ ≤ _
  have h0 : ‖P z‖ ≤ C₀ := by
    simpa only [C₀, pow_zero, one_mul] using SchwartzMap.norm_pow_mul_le_seminorm ℝ P 0 z
  have h6 : (((r - 1) / 2) ^ 3) * ‖P z‖ ≤ C₆ := by
    have h := SchwartzMap.norm_pow_mul_le_seminorm ℝ P 6 z
    have hEq : ‖z‖ ^ 6 = ((r - 1) / 2) ^ 3 := by
      dsimp only [z]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt (by linarith)]
    simpa only [C₆, hEq] using h
  by_cases hR : r ≤ 2
  · have h := mul_le_mul (pow_le_pow_left₀ (by linarith : 0 ≤ r) hR 3) h0 (norm_nonneg _) (by norm_num)
    exact h.trans (by norm_num; linarith)
  · have h4 : r ≤ 4 * ((r - 1) / 2) := by linarith
    have hR' := pow_le_pow_left₀ (by linarith : 0 ≤ r) h4 3
    rw [mul_pow] at hR'
    have hC' : 4 ^ 3 * (((r - 1) / 2) ^ 3) * ‖P z‖ ≤ 4 ^ 3 * C₆ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h6 (by norm_num)
    have h := (mul_le_mul_of_nonneg_right hR' (norm_nonneg (P z))).trans hC'
    exact h.trans (by norm_num; linarith)

theorem integrableOn_kuzRadialFromPlane (P : 𝓢(ℂ, ℂ)) :
    IntegrableOn (kuzRadialFromPlane (P : ℂ → ℂ)) (Ioi (0 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := norm_radialFromPlane_cubic P
  have hI : Integrable (fun r : ℝ => C * (1 + r ^ 2)⁻¹) := integrable_inv_one_add_sq.const_mul C
  have hCont : Continuous (kuzRadialFromPlane (P : ℂ → ℂ)) :=
    P.continuous.comp (Complex.continuous_ofReal.comp Real.continuous_sqrt)
  apply hI.integrableOn.mono' hCont.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr' : 0 < r := hr
  have h' := h (1 + 2 * r) (by linarith)
  rw [show (1 + 2 * r - 1) / 2 = r by ring] at h'
  change ‖kuzRadialFromPlane (P : ℂ → ℂ) r‖ ≤ C * (1 + r ^ 2)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hPow : 1 + r ^ 2 ≤ (1 + 2 * r) ^ 3 := by
    nlinarith [sq_nonneg r, pow_nonneg hr'.le 3]
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right hPow (norm_nonneg _)).trans h'

theorem continuous_r9J0 : Continuous r9J0 := by
  unfold r9J0; simpa only [Nat.cast_zero,Function.comp_def] using (continuous_besselJ_nat_argument 0).comp Complex.continuous_ofReal

theorem norm_r9J0_le_one {x : ℝ} (hx : 0 ≤ x) : ‖r9J0 x‖ ≤ 1 := by
  let P := Ioo (-Real.pi) Real.pi
  let F (θ : ℝ) := (Real.cos (x * Real.cos θ) : ℂ)
  have hP : MeasurableSet P := measurableSet_Ioo
  have hC : Continuous F := Complex.continuous_ofReal.comp (by fun_prop)
  have hInt : IntegrableOn F P volume :=
    (hC.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hOne : IntegrableOn (fun _ : ℝ => (1 : ℝ)) P volume :=
    (continuous_const.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hPoint (θ : ℝ) : ‖F θ‖ ≤ 1 := by
    simpa only [F, Complex.norm_real, Real.norm_eq_abs] using Real.abs_cos_le_one (x * Real.cos θ)
  have h := (norm_integral_le_integral_norm (μ := volume.restrict P) F).trans
    (setIntegral_mono_on hInt.norm hOne hP (fun θ _ => hPoint θ))
  have hEq := r10_full_circle x
  simp only [zero_mul,add_zero] at hEq
  change (∫ θ in P, F θ) = _ at hEq
  rw [hEq, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), integral_const,
    smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos]),
    show Real.pi - -Real.pi = 2 * Real.pi by ring] at h
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * Real.pi)).mp (h.trans_eq (mul_one _).symm)

open scoped ContDiff FourierTransform
theorem integral_kuzRadialFromPlane_positive_tail (f : ℝ → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hf : ContDiff ℝ ∞ f) (hCut : ∀ r > R, f r = 0) {a : ℝ} (ha : 0 ≤ a) :
    let P : 𝓢(ℂ, ℂ) := 𝓕⁻ (kuzRadialFrequency f hR hf hCut)
    let F (r : ℝ) := kuzRadialFromPlane (P : ℂ → ℂ) r * r9J0 (a * Real.sqrt r)
    (Real.pi : ℝ) • (∫ r in Ioi (1 : ℝ), F r) =
      f ((a / (2 * Real.pi)) ^ 2) - (Real.pi : ℝ) • ∫ r in Ioc (0 : ℝ) 1, F r := by
  let P : 𝓢(ℂ, ℂ) := 𝓕⁻ (kuzRadialFrequency f hR hf hCut)
  let k := kuzRadialFromPlane (P : ℂ → ℂ)
  let F (r : ℝ) := k r * r9J0 (a * Real.sqrt r)
  have hInt : IntegrableOn F (Ioi 0) := by
    have h := integrableOn_kuzRadialFromPlane P
    have hJ : Continuous (fun r => r9J0 (a * Real.sqrt r)) := continuous_r9J0.comp (by fun_prop)
    have hB : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), ‖r9J0 (a * Real.sqrt r)‖ ≤ 1 :=
      Eventually.of_forall (fun r => norm_r9J0_le_one (by positivity))
    simpa only [IntegrableOn, F, k, mul_comm] using h.bdd_mul (c := 1) hJ.aestronglyMeasurable hB
  have hSplit : (∫ r in Ioc (0 : ℝ) 1, F r) + ∫ r in Ioi (1 : ℝ), F r = ∫ r in Ioi (0 : ℝ), F r := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi (by rfl)) measurableSet_Ioi
      (hInt.mono_set Ioc_subset_Ioi_self) (hInt.mono_set (Ioi_subset_Ioi (by norm_num)))]
    rw [Ioc_union_Ioi_eq_Ioi (by norm_num)]
  have h := integral_kuzRadialFromPlane_j0_inverse f hR hf hCut ha
  change (Real.pi : ℝ) • (∫ r in Ioi (0 : ℝ), F r) = _ at h
  rw [← hSplit, smul_add] at h
  change (Real.pi : ℝ) • (∫ r in Ioi (1 : ℝ), F r) =
    f ((a / (2 * Real.pi)) ^ 2) - (Real.pi : ℝ) • ∫ r in Ioc (0 : ℝ) 1, F r
  rw [← h, add_sub_cancel_left]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9Parity

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Matrix UpperHalfPlane SlashInvariantFormClass
open scoped MatrixGroups

theorem r9_hol_odd {N k : ℕ} (hk : Odd k) (f : PeterssonCuspSpace N k) : f = 0 := by
  have hm : (-1 : GL (Fin 2) ℝ) ∈
      (CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ) := by
    refine ⟨-1,?_,by ext; simp⟩
    change ((-1:SL(2,ℤ)).val 1 0 : ZMod N) = 0
    simp
  apply DFunLike.ext
  intro z
  have hf := SlashInvariantForm.slash_action_eqn'' f hm z
  rw [neg_smul,one_smul,denom_neg,denom_one,(hk.natCast (R:=ℤ)).neg_one_zpow] at hf
  have h2 : (2:ℂ)*f z = 0 := by linear_combination hf
  exact (mul_eq_zero.mp h2).resolve_left (by simp)

def r9WeightIndex (j : ℕ) : {k : ℕ | 2 ≤ k} := ⟨2*j+2,Nat.le_add_left 2 _⟩

theorem r9_even_weights {Ω : Type} [MeasurableSpace Ω] {p : R8Spectrum Ω}
    {N : ℕ} {ε : ℤ} {B : Ω → ℕ → ℂ} (d : p.Expansion N ε B)
    (f : ∀ k, p.H k → ℂ) :
    let _ := p.fH
    (∑' k : {k : ℕ | 2 ≤ k}, ∑ i, f k i) = ∑' j : ℕ, ∑ i, f (r9WeightIndex j) i := by
  let _ := p.fH
  have hi : Function.Injective r9WeightIndex := by
    intro i j h
    have h' : 2*i+2 = 2*j+2 := congrArg Subtype.val h
    omega
  dsimp only
  symm
  apply hi.tsum_eq (f:=fun k : {k : ℕ | 2 ≤ k} => ∑ i, f k i)
  intro k hk
  rcases Nat.even_or_odd k.val with ⟨t,ht⟩|ho
  · have hk' : 2 ≤ k.val := k.property
    exact ⟨t-1,Subtype.ext (show 2*(t-1)+2 = k.val by omega)⟩
  · have hempty : IsEmpty (p.H k) :=
      ⟨fun i => r8_hol_ne (d.holOrtho k k.property) i (r9_hol_odd ho _)⟩
    exact False.elim (hk (by simp))

theorem r9_hol_transform {g : ℝ → ℂ} {a b : ℝ} (ha : 0 < a)
    (hg : ∀ x ∉ Set.Icc a b, g x = 0) (k : ℕ) :
    r8Transform (fun x => (x:ℂ)*g x) (r8HolBessel k) =
      (4*Complex.I^k) * r9J g a b (k-1) := by
  let G := fun x : ℝ => g x * Complex.besselJ (↑(k-1:ℕ):ℂ) (x:ℂ)
  have hs (x) (hx : x ∉ Set.Icc a b) : G x = 0 := by simp [G,hg x hx]
  have hi (x) (hx : x ∉ Set.Ioi (0:ℝ)) : G x = 0 :=
    hs x (fun h => hx (ha.trans_le h.1))
  change _ = _ * ∫ x in Set.Icc a b, G x
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hs,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hi,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' := Complex.ofReal_ne_zero.mpr (show (0:ℝ)<x from hx).ne'
  unfold G r8HolBessel
  field_simp

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9WeightSum

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Complex Set
namespace R8Spectrum
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.H k₀) := p₀.fH k₀
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) : Fintype p₀.E := p₀.fE
variable {Ω : Type} [MeasurableSpace Ω] {p : R8Spectrum Ω}
  {r s : ℕ} {εD εD' : ℤ} {B B' : Ω → ℕ → ℂ} 
  (dL : p.Expansion (r*s) εD B) (dR : p.Expansion (r*s) εD' B')
  (hs : 0 < s) (hrs : r.Coprime s)

variable {a b : ℝ} {m n : ℕ} {g : ℝ → ℂ}

theorem r9_hol_once (hm : 0 < m) (hn : 0 < n) (ha : 0 < a)
    (hg : ∀ x ∉ Icc a b, g x = 0)
    (k : ℕ) (hk : 2 ≤ k) (i : p.H k) :
    holTerm dL dR (r8Transform (fun x => (x:ℂ)*g x)) m n k i =
      ((Complex.I^k / (Real.pi:ℂ)) * r9J g a b (k-1)) *
        (conj (holCoeff (dL.F k i) m) * holCoeff (dR.F k i) n) := by
  unfold holTerm
  rw [r9_hol_transform ha hg,r7_hol_pair hk hm hn]
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

def r9Delta (r m n : ℕ) : ℂ := if r=1 ∧ m=n then 1 else 0

def r9DiagonalTerm (g : ℝ → ℂ) (a b : ℝ) (j : ℕ) :=
  Complex.I^(2*j+2) * ((↑(2*j+1:ℕ):ℂ) * r9J g a b (2*j+1))

theorem r9_hol_level (h : R9Petersson dL dR hs hrs)
    (hm : 0 < m) (hn : 0 < n) (ha : 0 < a) (hg : ∀ x ∉ Icc a b, g x = 0) (j : ℕ) :
    ∑ i, holTerm dL dR (r8Transform (fun x => (x:ℂ)*g x)) m n (2*j+2) i =
      2*r9Off hs hrs g a b m n j + (r9Delta r m n / (Real.pi:ℂ))*r9DiagonalTerm g a b j := by
  have he := h m n hm hn j
  dsimp only at he
  simp_rw [r9_hol_once dL dR hm hn ha hg _ (show 2 ≤ 2*j+2 by omega),← Finset.mul_sum]
  rw [he,show 2*j+2-1=2*j+1 by omega]
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hu : Complex.I^(2*j+2) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  unfold r9Delta r9DiagonalTerm r9Off
  field_simp
  ring

theorem r9_hol_disk (hr : 0 < r) (h : R9Petersson dL dR hs hrs)
    (hm : 0 < m) (hn : 0 < n) (ha : 0 < a) (hab : a ≤ b) (hg : Continuous g)
    (h₀ : ∀ x ∉ Icc a b, g x = 0) :
    (∑' k : {k : ℕ | 2 ≤ k}, ∑ i, holTerm dL dR (r8Transform (fun x => (x:ℂ)*g x)) m n k i)
      = 2*r9Correction hs hrs g a b m n -
        (r9Delta r m n / (Real.pi:ℂ)) * r9J (fun x => g x * (x:ℂ)/2) a b 0 := by
  have hD : Summable (r9DiagonalTerm g a b) := by
    have hv := r9_even_summable hg ha hab
    exact (((summable_nat_add_iff 1).mpr hv).sub hv).congr
      (fun j => r9_even_sub hg a b j)
  have hi := r9_off_disk (b:=b) hs hrs hr hg ha hm hn
  rw [r9_even_weights dL (holTerm dL dR (r8Transform (fun x => (x:ℂ)*g x)) m n)]
  refine (tsum_congr (fun j => r9_hol_level dL dR hs hrs h hm hn ha h₀ j)).trans ?_
  rw [(hi.1.mul_left 2).tsum_add (hD.mul_left _),tsum_mul_left,hi.2,tsum_mul_left]
  unfold r9DiagonalTerm
  rw [r9_diagonal_sum hg ha hab,mul_neg,sub_eq_add_neg]
end R8Spectrum

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9Profile

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set
open scoped ContDiff Topology

def r9Profile (g : ℝ → ℂ) (x : ℝ) := (x:ℂ)*g x

theorem R8Test.inverse {Φ : ℝ → ℂ} (h : R8Test Φ) :
    ∃ (g : ℝ → ℂ) (a b : ℝ), ContDiff ℝ ∞ g ∧ 0 < a ∧ a ≤ b ∧ (∀ x ∉ Icc a b, g x = 0) ∧
    (∀ x > 0, Φ x = r9Profile g x) := by
  obtain ⟨hc,a,b,ha,hab,hΦ⟩ := h
  let g : ℝ → ℂ := fun x => if 0 < x then Φ x / (x:ℂ) else 0
  have hs (x) (hx : x ∉ Icc a b) : g x = 0 := by
    by_cases hp : 0 < x
    · have h₀ : Φ x = 0 := by by_contra h'; exact hx (hΦ x hp h')
      simp [g,h₀]
    · simp [g,hp]
  refine ⟨g,a,b,?_,ha,hab,hs,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    rcases lt_or_ge x a with hl|hl
    · apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds hl] with y hy
      exact hs y (fun h => hy.not_ge h.1)
    have hx := ha.trans_le hl
    have he : ContDiffAt ℝ ∞ (fun y => Φ y / (y:ℂ)) x := by
      simp only [div_eq_mul_inv]
      exact (hc.contDiffAt (Ioi_mem_nhds hx)).mul
        ((show ContDiffAt ℝ ∞ (fun y : ℝ => (y:ℂ)) x from Complex.ofRealCLM.contDiff.contDiffAt).inv
          (Complex.ofReal_ne_zero.mpr hx.ne'))
    apply he.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact ite_eq_left hy
  intro x hx
  simp only [r9Profile,g,ite_eq_left hx]
  field_simp [Complex.ofReal_ne_zero.mpr hx.ne']

theorem r9_transform_agree {Φ Ψ : ℝ → ℂ} (h : ∀ x > 0, Φ x = Ψ x) :
    r8Transform Φ = r8Transform Ψ := by
  funext K
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [h x hx]

theorem r9_geom_agree {Φ Ψ : ℝ → ℂ} (h : ∀ x > 0, Φ x = Ψ x)
    {r s m n : ℕ} (hr : 0 < r) (ε : ℤ) (hm : 0 < m) (hn : 0 < n) :
    r8MatrixSum r s ε Φ m n = r8MatrixSum r s ε Ψ m n := by
  apply tsum_congr
  intro c
  unfold r8MatrixTerm
  split
  next hsc =>
    have h₀ : 0 < s*c := Nat.pos_of_ne_zero hsc
    dsimp only
    rw [h _ (by positivity)]
  · rfl

theorem r9_profile_transform {a b : ℝ} {g : ℝ → ℂ} (ha : 0 < a)
    (hg : ∀ x ∉ Set.Icc a b, g x = 0) (K : ℝ → ℂ) :
    r8Transform (r9Profile g) K = ∫ x in Icc a b, g x*K x := by
  have hs (x) (hx : x ∉ Set.Icc a b) : g x*K x = 0 := by rw [hg x hx,zero_mul]
  have hi (x) (hx : x ∉ Set.Ioi (0:ℝ)) : g x*K x = 0 :=
    hs x (fun h => hx (ha.trans_le h.1))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hs,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' := Complex.ofReal_ne_zero.mpr (show (0:ℝ)<x from hx).ne'
  unfold r9Profile
  field_simp

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9LocalBalance

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r9Index (j : ℕ) := 17*((j+1)/2)
def r9Height (j : ℕ) : ℕ := 2^(r9Index j)

theorem r9_height_pos (j : ℕ) : 0 < r9Height j := by unfold r9Height; positivity

def R9Mean (N : ℕ) (a : ℕ → R8Pair → ℂ) (W : ℕ → ℕ → ℝ) (T : ℝ) (d : ℕ → ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop,
    ‖r8Amplifier N a W j (r9Height j) (d (r9Height j))‖ ≤ C*(r9Height j:ℝ)^(T+η)

theorem r9_height_balance (T ε : ℝ) (hε : 0 < ε) (j : ℕ) :
    (r9Height j:ℝ)^(T+3*(5*ε/17)) ≤
      ((2:ℝ)^(1-ε:ℝ))^j * (2 * ((2:ℝ)^(2*(T/2-1/17)+ε:ℝ))^(r9Index j)) := by
  have hp : (0:ℝ) < 2 := by norm_num
  rw [r9Height,Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast_mul hp.le,
    ← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,
    mul_comm 2,← Real.rpow_add_one hp.ne',← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h₁ : (17:ℝ)*j ≤ 2*(r9Index j:ℝ) := by
    exact_mod_cast (show 17*j ≤ 2*(r9Index j) by unfold r9Index; omega)
  have h₂ : 2*(r9Index j:ℝ) ≤ 17*((j:ℝ)+1) := by
    exact_mod_cast (show 2*(r9Index j) ≤ 17*(j+1) by unfold r9Index; omega)
  nlinarith only [h₂,mul_le_mul_of_nonneg_right h₁ hε.le]

theorem r9_power_of_count {T : ℝ} {f : ℕ → ℝ}
    (h : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop,
      ((r8Primes j).card:ℝ) * f (r9Index j) ≤ C*(r9Height j:ℝ)^(T+3*η)) :
    R8PowerEstimate f (T/2-1/17) := by
  intro ε hε
  obtain ⟨C,hC,hj⟩ := h (5*ε/17) (by positivity)
  refine ⟨2*C,frequently_atTop.mpr ?_⟩
  intro m
  obtain ⟨j,hj₁,hj₂,hj₃⟩ := ((r8_rich_blocks hε).and_eventually
    (hj.and (eventually_ge_atTop m))).exists
  refine ⟨r9Index j,by unfold r9Index; omega,?_⟩
  have hp : 0 < ((r8Primes j).card:ℝ) := lt_of_lt_of_le (by positivity) hj₁
  apply le_of_mul_le_mul_left _ hp
  refine hj₂.trans ((mul_le_mul_of_nonneg_left (r9_height_balance T ε hε j) hC).trans ?_)
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj₁ (by positivity)) hC) ?_
  exact le_of_eq (by ring)

variable {N : ℕ} {a : ℕ → R8Pair → ℂ} {W : ℕ → ℕ → ℝ} {T : ℝ} {d : ℕ → ℕ}

theorem R9Mean.power (h : R9Mean N a W T d) (ha : R8Absolute N a)
    (hW : R8Window T W) (hT : 1 ≤ T) {f : ℕ → ℝ}
    (hdiag : ∀ j : ℕ, 0 < j → d (r9Height j) ≤ r9Height j ∧
      ∃ v : R8Factors N, (∀ w : R8Factors N, r8Number w = d (r9Height j) → w = v) ∧
        ((r8Primes j).card:ℝ) * f (r9Index j) ≤
          ‖r8AmpRow a W j (r9Height j) (d (r9Height j)) v‖) :
    R8PowerEstimate f (T/2-1/17) := by
  apply r9_power_of_count
  intro η hη
  obtain ⟨A,hA,hmean⟩ := h (3*η) (by positivity)
  obtain ⟨B,hB,hlow⟩ := r8_amp_lower ha hW hT hη
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [hmean,eventually_gt_atTop 0] with j hj hj'
  obtain ⟨hd,v,hv,hv'⟩ := hdiag j hj'
  rw [add_mul]
  exact hv'.trans ((hlow j _ _ (r9_height_pos _) hd v hv).trans (add_le_add hj le_rfl))

theorem r9_finite_mean (hN : Odd N) (h : R9Mean N a r5Weight 1 id) (ha : R8Absolute N a) :
    R8PowerEstimate (fun l => ‖r8Coeff (a 2) l‖) (15/34) := by
  rw [show (15/34:ℝ) = 1/2-1/17 by norm_num]
  apply h.power ha r8_finite_window le_rfl
  intro j hj
  have hp : 0 < r9Index j := by unfold r9Index; omega
  refine ⟨le_rfl,r8TwoPower hN (r9Index j),fun w hw => r8_number_eq_two hN hp w hw,?_⟩
  change _ ≤ ‖r8AmpRow a r5Weight j (r9Height j) (r9Height j) _‖
  have he : r8Number (r8TwoPower hN (r9Index j)) = r9Height j := r8_number_two hN hp
  have hw : r5Weight (r9Height j) (r9Height j) = 1 := by
    apply r5DispersionTest_eq_one
    rw [div_self (by exact_mod_cast (r9_height_pos j).ne')]
    norm_num
  rw [r8AmpRow,he,r8_hits_diag,hw,Complex.ofReal_one,mul_one,norm_mul,Complex.norm_natCast]
  simp [r8Dirichlet,r8TwoPower,r8Two,Nat.sub_add_cancel hp]

theorem r9_arch_mean {u : ℝ} (hu : 0 ≤ u) {w : Finset (Fin 5)}
    (h : R9Mean N a (r8RealWindow u w) (max 1 (8*u)) (fun _ => 1))
    (ha : R8Absolute N a) : u ≤ 15/136 := by
  have hx : R8PowerEstimate (r8ArchTerm (4*u) (r8ArchRoot u w))
      (max 1 (8*u)/2-1/17) := by
    apply h.power ha (r8_real_window hu w) (le_max_left _ _)
    intro j hj
    refine ⟨r9_height_pos j,r8One N,fun v hv => r8_number_eq_one v hv,?_⟩
    have he : r8RealWindow u w (r9Height j) 1 = r8ArchTerm (4*u) (r8ArchRoot u w) (r9Index j) := by
      simp only [r8RealWindow,r9Height,Nat.cast_one,div_one,Nat.cast_pow,Nat.cast_ofNat,
        Real.log_pow,r8ArchTerm,mul_assoc]
    have hdir : r8Dirichlet a (r8One N) = 1 := by simp [r8Dirichlet,r8One]
    rw [r8AmpRow,r8_number_one,r8_hits_diag,he,hdir,mul_one,norm_mul,Complex.norm_natCast,
      Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  have hb := r8_arch_of_power (by positivity) _ hx
  rcases le_total (8*u) 1 with h₁|h₁
  · rw [max_eq_left h₁] at hb
    linarith
  · rw [max_eq_right h₁] at hb
    linarith

end
end Goldbach.Dyadic2k.HighModulus
end

