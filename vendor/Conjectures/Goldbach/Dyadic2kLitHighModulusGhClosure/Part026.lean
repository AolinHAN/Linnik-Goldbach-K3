import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part025


/- Source module R10OrthoSeed

-/
section
open Complex Filter MeasureTheory Set
open scoped MatrixGroups UpperHalfPlane ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus.R10Petersson
open BilateralLocal.Petersson
noncomputable section

variable {r s j m n : ℕ} {b d : ℤ}
    (hs : 0 < s) (hrs : r.Coprime s) (hBez : (r:ℤ)*d-(s:ℤ)*b=1)

def ratio (m n : ℕ) : ℂ := (↑(Real.sqrt ((m:ℝ)*n)/n : ℝ):ℂ)

theorem normalize_orbital (hm : 0 < m) (hn : 0 < n) (j : ℕ) :
    (ratio m n)^j * (Real.exp (2*Real.pi*n*1):ℂ) * outCoeff hs hrs m n j 1 =
      2*(Real.pi:ℂ)*(I^(j+1))⁻¹*rawGeom hs hrs m n (j+1) := by
  have he : (Real.exp (2*Real.pi*n*1):ℂ) *
      Complex.exp (-((2*Real.pi*1*(n:ℝ):ℝ):ℂ)) = 1 := by
    rw [Complex.ofReal_exp,← Complex.exp_add]
    simp
  have hr : (ratio m n)^j * ((↑((n:ℝ) / Real.sqrt ((m:ℝ)*n) : ℝ):ℂ)^j) = 1 := by
    rw [← mul_pow,ratio,← Complex.ofReal_mul,mul_comm,div_mul_div_cancel₀
      (by positivity : Real.sqrt ((m:ℝ)*n) ≠ 0),div_self (by positivity : (n:ℝ) ≠ 0),
      Complex.ofReal_one,one_pow]
  unfold outCoeff rawGeom
  simp only [Int.cast_natCast,Nat.add_sub_cancel]
  rw [← tsum_mul_left,← tsum_mul_left]
  apply tsum_congr
  intro c
  rw [div_eq_mul_inv ((↑(2*Real.pi:ℝ):ℂ)*_),Complex.ofReal_mul (2:ℝ) Real.pi,Complex.ofReal_ofNat]
  conv_rhs => rw [← mul_one (_ * _ * _),← he]
  conv_rhs => rw [← mul_one (_ * _),← hr]
  ring

def seed (m : ℕ) (x : ℝ) :=
  Complex.exp (-((2*Real.pi*m:ℝ):ℂ)) * cuspPhase m x

theorem seed_character (m n : ℕ) :
    (∫ x in Ico (0:ℝ) 1, seed m x * cuspPhase (-(n:ℤ)) x) =
      if m=n then Complex.exp (-((2*Real.pi*m:ℝ):ℂ)) else 0 := by
  have he (x : ℝ) : cuspPhase m x * cuspPhase (-(n:ℤ)) x = cuspPhase ((m:ℤ)-n) x := by
    simp only [cuspPhase,← Complex.exp_add,Int.cast_neg,Int.cast_sub]
    congr 1
    ring
  unfold seed
  simp_rw [mul_assoc,he]
  rw [integral_const_mul,integral_cuspPhase]
  simp [sub_eq_zero]

theorem normalized_profile (hr : 0 < r) (hm : 0 < m) (hn : 0 < n) (hj : 0 < j)
    {f : ℝ → ℂ} (hf : Continuous f)
    (he : ∀ x, f x = (if r=1 then seed m x else 0) + profile hs hrs hBez m (j+1) 1 x) :
    (ratio m n)^j * (Real.exp (2*Real.pi*n*1):ℂ) *
      (∫ x in Ico (0:ℝ) 1, f x * cuspPhase (-(n:ℤ)) x) =
      (if r=1 ∧ m=n then 1 else 0) + 2*(Real.pi:ℂ)*(I^(j+1))⁻¹*rawGeom hs hrs m n (j+1) := by
  have hp : Continuous (cuspPhase (-(n:ℤ))) := by unfold cuspPhase; fun_prop
  have hs' : Continuous (seed m) := by unfold seed cuspPhase; fun_prop
  have hi (g : ℝ → ℂ) (hg : Continuous g) :
      IntegrableOn (fun x => g x * cuspPhase (-(n:ℤ)) x) (Ico (0:ℝ) 1) :=
    ((hg.mul hp).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  have hProf := profile_fourier hs hrs hBez hr hj (by exact_mod_cast hm : 0 < (m:ℤ))
    (by exact_mod_cast hn : 0 < (n:ℤ)) one_pos
  rw [← normalize_orbital hs hrs hm hn,← hProf]
  by_cases h : r=1
  · simp only [ite_eq_left h] at he
    have hc : Continuous (profile hs hrs hBez m (j+1) 1) := by
      rw [show profile hs hrs hBez m (j+1) 1 = fun x => f x - seed m x by
        funext x;rw [he];ring]
      exact hf.sub hs'
    simp_rw [he,add_mul]
    rw [integral_add (hi _ hs') (hi _ hc),seed_character,mul_add]
    congr 1
    by_cases hm' : m=n
    · subst n
      simp only [ratio,Real.sqrt_mul_self (Nat.cast_nonneg m),div_self (by positivity : (m:ℝ) ≠ 0),
        Complex.ofReal_one,one_pow,one_mul,h,↓reduceIte,true_and,mul_one,
        Complex.ofReal_exp,← Complex.exp_add,add_neg_cancel,Complex.exp_zero]
    · simp [hm']
  · simp only [ite_eq_right h,zero_add] at he
    simp only [he,h,false_and,↓reduceIte,zero_add]

end
end Goldbach.Dyadic2k.HighModulus.R10Petersson
end

/- Source module R10OrthoPoincare

-/
section
open Filter MeasureTheory Set UpperHalfPlane Finset
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section
namespace R10Petersson

variable {r s : ℕ} [NeZero (r*s)] {b d : ℤ}
  (hr : (r:ℤ) ≠ 0) (hw : (r:ℤ)*1*d-(s:ℤ)*b*1 = 1)
  (hs : 0 < s) (hrs : r.Coprime s)

 
 
def PoincareInput : Prop :=
  ∀ j m : ℕ, 0 < m →
    let k := 2*j+2
    ∃ P : PeterssonCuspSpace (r*s) k,
      (∀ f, innerCosets P f =
        (peterssonCoefficientWeight k m:ℂ) * peterssonInfinityCoefficient f m) ∧
      ∀ x, peterssonPositiveSlash k (dyadicAtkinLehnerGL hr hw) P (horocyclePoint x 1 one_pos) =
        (if r=1 then seed m x else 0) +
          profile hs hrs (by simpa using hw : (r:ℤ)*d-(s:ℤ)*b=1) m k 1 x

theorem poincare_value {j m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : PoincareInput hr hw hs hrs) :
    let k := 2*j+2
    ∃ P : PeterssonCuspSpace (r*s) k,
      (∀ f, innerCosets P f =
        (peterssonCoefficientWeight k m:ℂ) * peterssonInfinityCoefficient f m) ∧
      (ratio m n)^(2*j+1) *
        peterssonHeightFourierMap (r*s) k (dyadicAtkinLehnerGL hr hw) n one_pos P =
        (if r=1 ∧ m=n then 1 else 0) +
        2*(Real.pi:ℂ)*(Complex.I^k)⁻¹*r9PeterssonGeom hs hrs m n j := by
  obtain ⟨P,hP,he⟩ := h j m hm
  let W := dyadicAtkinLehnerGL hr hw
  let k := 2*j+2
  have hc : Continuous (peterssonPositiveSlash k W P) := by
    have hDen : Continuous (fun z : ℍ => UpperHalfPlane.denom W z) :=
      (continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const
    exact ((continuous_const.div hDen (UpperHalfPlane.denom_ne_zero W)).pow k).mul
      ((ModularFormClass.continuous P).comp (continuous_const_smul W))
  refine ⟨P,hP,?_⟩
  rw [peterssonHeightFourierMap_apply,Int.cast_natCast,← mul_assoc,← raw_geom]
  exact normalized_profile hs hrs (by simpa using hw : (r:ℤ)*d-(s:ℤ)*b=1)
    (Nat.pos_of_ne_zero (by exact_mod_cast hr)) hm hn (j:=2*j+1) (by omega)
    (hc.comp (show Continuous (fun x => horocyclePoint x 1 one_pos) by
      apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
      exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const))) he

theorem poincare_trace {ι : Type*} [Fintype ι] (j : ℕ)
    (F G : ι → PeterssonCuspSpace (r*s) (2*j+2))
    (hf : R8Gram (r*s) (2*j+2) (fun i => (F i : ℍ → ℂ)))
    (hF : Submodule.span ℂ (Set.range F) = ⊤)
    (hG : ∀ i, (G i : ℍ → ℂ) = r9Slash (2*j+2) (dyadicAtkinLehnerGL hr hw) (F i))
    (h : PoincareInput hr hw hs hrs)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ∑ i, conj (holCoeff (F i) m) * holCoeff (G i) n =
      (↑(2*j+1:ℕ):ℂ)*((if r=1 ∧ m=n then 1 else 0) +
        2*(Real.pi:ℂ)*(Complex.I^(2*j+2))⁻¹*r9PeterssonGeom hs hrs m n j) := by
  obtain ⟨P,hP,he⟩ := poincare_value hr hw hs hrs (j:=j) hm hn h
  let M := peterssonHeightFourierMap (r*s) (2*j+2) (dyadicAtkinLehnerGL hr hw) n one_pos
  have hp : 0 < (dyadicAtkinLehnerGL hr hw).det.val := by
    rw [r9_atkin_det]
    exact_mod_cast Nat.pos_of_ne_zero (by exact_mod_cast hr : r ≠ 0)
  have hc (i) : r10Pair (F i) P = (peterssonCoefficientWeight (2*j+2) m:ℂ) *
      conj (peterssonInfinityCoefficient (F i) m) := by
    rw [← r10_pair_swap,← innerCosets_eq hf hF,hP,map_mul,Complex.conj_ofReal]
  have ht (i) : M (F i) = peterssonInfinityCoefficient (G i) n :=
    height_eq hp (hG i) n one_pos
  rw [← he,r10_pair_expand hf hF M P,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_eq (j:=j) rfl hm hn,hc,ht]
  unfold peterssonCrossCoefficientWeight ratio
  rw [show 2*j+2-1 = 2*j+1 by omega,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

end R10Petersson
open R10Petersson
namespace R9EigenData

local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.H k₀) := p₀.fH k₀
variable {Ω : Type} [MeasurableSpace Ω] {p : R8Spectrum Ω}
    {r s : ℕ} [NeZero (r*s)] {b d : ℤ} {hr : (r:ℤ) ≠ 0}
    {hw : (r:ℤ)*1*d-(s:ℤ)*b*1 = 1}
    {ε : ℤ} {B B' : Ω → ℕ → ℂ}
    (e : R9EigenData p (r*s) (dyadicAtkinLehnerGL hr hw) ε B B')

theorem poincare_petersson (he : |ε| = 1) {hs : 0 < s} {hrs : r.Coprime s}
    (hf : e.HolComplete) (h : PoincareInput hr hw hs hrs) :
    R8Spectrum.R9Petersson (e.joint he).d ((e.joint he).right he) hs hrs := by
  intro m n hm hn j
  exact poincare_trace hr hw hs hrs j _ _ (e.d.holGram _ (by omega)) (hf j)
    (fun i => (e.hol _ (by omega) i).2.symm) h m n hm hn

end R9EigenData
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11OrthoRows

-/
section
open Complex Matrix Set MeasureTheory UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm Pointwise
namespace Goldbach.Dyadic2k.HighModulus
open R10Petersson
open BilateralLocal.Petersson
noncomputable section

 
 
abbrev R10Petersson.EisensteinDenominator (N : ℕ) := {q : ℕ // 0 < q ∧ N ∣ q}

abbrev R10Petersson.EisensteinPrimitiveRow (N : ℕ) := {p : ℤ × ℤ // 0 < p.1 ∧ (N : ℤ) ∣ p.1 ∧ IsCoprime p.1 p.2}

instance {N : ℕ} (q : EisensteinDenominator N) : NeZero q.val := ⟨q.property.1.ne'⟩

theorem R10Petersson.isCoprime_int_iff_isUnit_zmod (q : ℕ) [NeZero q] (d : ℤ) :
    IsCoprime (q : ℤ) d ↔ IsUnit (d : ZMod q) := by
  constructor
  · rintro ⟨u, v, h⟩
    have hprod : (v : ZMod q) * (d : ZMod q) = 1 := by
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one,
        ZMod.natCast_self, mul_zero, zero_add] using congrArg (Int.cast : ℤ → ZMod q) h
    exact ⟨⟨d, v, by simpa only [mul_comm] using hprod, hprod⟩, rfl⟩
  · rintro ⟨u, hu⟩
    let v : ℤ := (↑u⁻¹ : ZMod q).val
    have hv : (d : ZMod q) * (v : ZMod q) = 1 := by
      rw [← hu, show (v : ZMod q) = (↑u⁻¹ : ZMod q) by
        dsimp only [v]; rw [Int.cast_natCast, ZMod.natCast_zmod_val], ← Units.val_mul,
        mul_inv_cancel, Units.val_one]
    have hdv : (q : ℤ) ∣ d * v - 1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_one, hv, sub_self]
    obtain ⟨k, hk⟩ := hdv
    exact ⟨-k, v, by linear_combination hk⟩

def R10Petersson.eisensteinUnitRepresentative (q : ℕ) [NeZero q] (u : (ZMod q)ˣ) (k : ℤ) : ℤ :=
  ((u : ZMod q).val : ℤ) + (q : ℤ) * k

theorem R10Petersson.cast_eisensteinUnitRepresentative (q : ℕ) [NeZero q] (u : (ZMod q)ˣ) (k : ℤ) :
    (eisensteinUnitRepresentative q u k : ZMod q) = (u : ZMod q) := by
  simp only [eisensteinUnitRepresentative, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero]

theorem R10Petersson.exists_eisensteinUnitRepresentative (q : ℕ) [NeZero q] (u : (ZMod q)ˣ) {d : ℤ}
    (hd : (d : ZMod q) = (u : ZMod q)) : ∃ k : ℤ, eisensteinUnitRepresentative q u k = d := by
  have h : (q : ℤ) ∣ d - ((u : ZMod q).val : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [Int.cast_sub, hd, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by simp only [eisensteinUnitRepresentative]; linarith only [hk]⟩

def R10Petersson.eisensteinRowOfFiber (N : ℕ) (a : Σ q : EisensteinDenominator N, (ZMod q.val)ˣ × ℤ) :
    EisensteinPrimitiveRow N := by
  let q := a.1
  let d := eisensteinUnitRepresentative q.val a.2.1 a.2.2
  have hp : (0 : ℤ) < q.val := by exact_mod_cast q.property.1
  have hdiv : (N : ℤ) ∣ (q.val : ℤ) := by exact_mod_cast q.property.2
  have hcop : IsCoprime (q.val : ℤ) d := by
    apply (isCoprime_int_iff_isUnit_zmod _ _).mpr
    rw [show (d : ZMod q.val) = (a.2.1 : ZMod q.val) by exact cast_eisensteinUnitRepresentative _ _ _]
    exact a.2.1.isUnit
  exact ⟨(q.val, d), hp, hdiv, hcop⟩

theorem R10Petersson.eisensteinRowOfFiber_bijective (N : ℕ) : Function.Bijective (eisensteinRowOfFiber N) := by
  constructor
  · rintro ⟨q, u, k⟩ ⟨q', u', k'⟩ h
    have hFirst := congrArg (fun a : EisensteinPrimitiveRow N => a.val.1) h
    change (q.val : ℤ) = (q'.val : ℤ) at hFirst
    have hq : q = q' := Subtype.ext (by exact_mod_cast hFirst)
    subst q'
    have hd := congrArg (fun a : EisensteinPrimitiveRow N => a.val.2) h
    change eisensteinUnitRepresentative q.val u k = eisensteinUnitRepresentative q.val u' k' at hd
    have hu : u = u' := by
      apply Units.ext
      simpa only [cast_eisensteinUnitRepresentative] using congrArg (Int.cast : ℤ → ZMod q.val) hd
    subst u'
    have hk : k = k' := by
      apply mul_left_cancel₀ (show (q.val : ℤ) ≠ 0 by exact_mod_cast q.property.1.ne')
      exact add_left_cancel hd
    subst k'
    rfl
  · rintro ⟨⟨c, d⟩, hc, hN, hcd⟩
    have hq : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hc.le
    change (N : ℤ) ∣ c at hN
    rw [← hq] at hN
    let q : EisensteinDenominator N := ⟨c.toNat, by omega, by exact_mod_cast hN⟩
    let hNe : NeZero q.val := ⟨q.property.1.ne'⟩
    have hU : IsUnit (d : ZMod q.val) := (isCoprime_int_iff_isUnit_zmod _ _).mp (by simpa only [q, hq] using hcd)
    obtain ⟨u, hu⟩ := hU
    obtain ⟨k, hk⟩ := exists_eisensteinUnitRepresentative q.val u hu.symm
    exact ⟨⟨q, u, k⟩, Subtype.ext (Prod.ext hq hk)⟩

def R10Petersson.eisensteinRowEquiv (N : ℕ) : (Σ q : EisensteinDenominator N, (ZMod q.val)ˣ × ℤ) ≃ EisensteinPrimitiveRow N :=
  Equiv.ofBijective (eisensteinRowOfFiber N) (eisensteinRowOfFiber_bijective N)

 
 
theorem R10Petersson.gamma0_rightCoset_eq_of_same_bottom_row (N : ℕ) (a b : CongruenceSubgroup.Gamma0 N)
    (h0 : a.val 1 0 = b.val 1 0) (h1 : a.val 1 1 = b.val 1 1) :
    Quotient.mk (QuotientGroup.rightRel (gamma0Infinity N)) (gamma0PermHom N a) =
    Quotient.mk (QuotientGroup.rightRel (gamma0Infinity N)) (gamma0PermHom N b) := by
  let g := b * a⁻¹
  have hg : g.val * a.val = b.val := by change (b.val * a.val⁻¹) * a.val = b.val; group
  have haDet : a.val 0 0 * a.val 1 1 - a.val 0 1 * a.val 1 0 = 1 :=
    (Matrix.det_fin_two a.val.val).symm.trans a.val.property
  have hh0 := congrArg (fun A : SL(2, ℤ) => A 1 0) hg
  have hh1 := congrArg (fun A : SL(2, ℤ) => A 1 1) hg
  change (g.val.val * a.val.val) 1 0 = b.val 1 0 at hh0
  change (g.val.val * a.val.val) 1 1 = b.val 1 1 at hh1
  rw [Matrix.mul_apply, Fin.sum_univ_two, ← h0] at hh0
  rw [Matrix.mul_apply, Fin.sum_univ_two, ← h1] at hh1
  have hC : g.val 1 0 = 0 := by
    linear_combination a.val 1 1 * hh0 - a.val 1 0 * hh1 - g.val 1 0 * haDet
  apply Quotient.sound
  change (QuotientGroup.rightRel (gamma0Infinity N)) (gamma0PermHom N a) (gamma0PermHom N b)
  rw [QuotientGroup.rightRel_apply, ← map_inv, ← map_mul, gamma0Infinity_mem_iff_lower_left_zero]
  exact hC

private theorem R10Petersson.bottom_row_T_mul (j : ℤ) (g : SL(2, ℤ)) (i : Fin 2) :
    (ModularGroup.T ^ j * g : SL(2, ℤ)) 1 i = g 1 i := by
  change ((ModularGroup.T ^ j : SL(2, ℤ)).val * g.val) 1 i = _
  rw [ModularGroup.coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]
  simp

theorem R10Petersson.gamma0_bottom_row_of_rightCoset_eq (N : ℕ) (a b : CongruenceSubgroup.Gamma0 N)
    (h : Quotient.mk (QuotientGroup.rightRel (gamma0Infinity N)) (gamma0PermHom N a) =
      Quotient.mk (QuotientGroup.rightRel (gamma0Infinity N)) (gamma0PermHom N b)) :
    (∀ i, b.val 1 i = a.val 1 i) ∨ (∀ i, b.val 1 i = -a.val 1 i) := by
  have hrel := QuotientGroup.rightRel_apply.mp (Quotient.exact h)
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hrel
  have hp := congrArg (fun t : Gamma0Perm N => (t * gamma0PermHom N a).val) hj.symm
  simp only [mul_assoc, inv_mul_cancel, mul_one, Subgroup.coe_mul, Subgroup.coe_zpow] at hp
  change modularPerm b.val = (modularPerm ModularGroup.T) ^ j * modularPerm a.val at hp
  rw [modularPerm_zpow] at hp
  have h : modularPerm b.val = modularPerm (ModularGroup.T ^ j * a.val) :=
    hp.trans (map_mul modularPermHom _ _).symm
  rcases (modularPerm_eq_iff ..).mp h with ht | ht
  · exact Or.inl fun i => by rw [ht, bottom_row_T_mul]
  · refine Or.inr fun i => ?_
    rw [ht]
    change -((ModularGroup.T ^ j * a.val : SL(2, ℤ)) 1 i) = _
    rw [bottom_row_T_mul]

theorem R10Petersson.gamma0_exists_primitive_bottom_row (N : ℕ) (p : EisensteinPrimitiveRow N) :
    ∃ g : CongruenceSubgroup.Gamma0 N, g.val 1 0 = p.val.1 ∧ g.val 1 1 = p.val.2 := by
  have h : ![p.val.1, p.val.2] ∈ {cd : Fin 2 → ℤ | IsCoprime (cd 0) (cd 1)} := p.property.2.2
  obtain ⟨g, _, hg⟩ := ModularGroup.bottom_row_surj h
  have h0 : g 1 0 = p.val.1 := congrFun hg 0
  have h1 : g 1 1 = p.val.2 := congrFun hg 1
  refine ⟨⟨g, CongruenceSubgroup.Gamma0_mem.mpr ?_⟩, h0, h1⟩
  rw [h0]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr p.property.2.1

def R10Petersson.normalizedCuspRepresentative (N : ℕ) : Option (EisensteinPrimitiveRow N) → CongruenceSubgroup.Gamma0 N
  | none => 1
  | some p => (gamma0_exists_primitive_bottom_row N p).choose

theorem R10Petersson.normalizedCuspRepresentative_bottom (N : ℕ) (p : EisensteinPrimitiveRow N) :
    (normalizedCuspRepresentative N (some p)).val 1 0 = p.val.1 ∧
      (normalizedCuspRepresentative N (some p)).val 1 1 = p.val.2 :=
  (gamma0_exists_primitive_bottom_row N p).choose_spec

def R10Petersson.normalizedCuspClass (N : ℕ) (r : Option (EisensteinPrimitiveRow N)) :
    Quotient (QuotientGroup.rightRel (gamma0Infinity N)) :=
  Quotient.mk _ (gamma0PermHom N (normalizedCuspRepresentative N r))

theorem R10Petersson.normalizedCuspClass_bijective (N : ℕ) : Function.Bijective (normalizedCuspClass N) := by
  constructor
  · intro a b hab
    have hrows := gamma0_bottom_row_of_rightCoset_eq N _ _ hab
    have hNone : (normalizedCuspRepresentative N none).val 1 0 = 0 := rfl
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b =>
        have hb := (normalizedCuspRepresentative_bottom N b).1
        rcases hrows with he | he <;> have h := he 0 <;>
          rw [hNone, hb] at h <;> exfalso <;> linarith [b.property.1]
    | some a =>
      cases b with
      | none =>
        have ha := (normalizedCuspRepresentative_bottom N a).1
        rcases hrows with he | he <;> have h := he 0 <;>
          rw [hNone, ha] at h <;> exfalso <;> linarith [a.property.1]
      | some b =>
        obtain ⟨ha0, ha1⟩ := normalizedCuspRepresentative_bottom N a
        obtain ⟨hb0, hb1⟩ := normalizedCuspRepresentative_bottom N b
        rcases hrows with he | he
        · congr 1
          exact Subtype.ext (Prod.ext (ha0.symm.trans ((he 0).symm.trans hb0))
            (ha1.symm.trans ((he 1).symm.trans hb1)))
        · have hc := he 0
          rw [ha0, hb0] at hc
          exact False.elim (by linarith [a.property.1, b.property.1])
  · intro r
    obtain ⟨g, hg⟩ := gamma0PermHom_surjective N r.out
    have hrc : Quotient.mk (QuotientGroup.rightRel (gamma0Infinity N)) (gamma0PermHom N g) = r :=
      (congrArg (Quotient.mk _) hg).trans (Quotient.out_eq r)
    rcases lt_trichotomy 0 (g.val 1 0) with hc | hc | hc
    · let p : EisensteinPrimitiveRow N := ⟨(g.val 1 0, g.val 1 1), hc,
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp g.property),
        ModularGroup.bottom_row_coprime g.val⟩
      obtain ⟨h0, h1⟩ := normalizedCuspRepresentative_bottom N p
      exact ⟨some p, (gamma0_rightCoset_eq_of_same_bottom_row N _ g h0 h1).trans hrc⟩
    · have h := (gamma0Infinity_mem_iff_lower_left_zero N g).mpr hc.symm
      have hh : Quotient.mk (QuotientGroup.rightRel (gamma0Infinity N)) (gamma0PermHom N 1) =
          Quotient.mk (QuotientGroup.rightRel (gamma0Infinity N)) (gamma0PermHom N g) := by
        apply Quotient.sound
        change (QuotientGroup.rightRel (gamma0Infinity N)) (gamma0PermHom N 1) (gamma0PermHom N g)
        simpa [QuotientGroup.rightRel_apply] using h
      exact ⟨none, hh.trans hrc⟩
    · have hNeg : -g.val ∈ CongruenceSubgroup.Gamma0 N := by
        apply CongruenceSubgroup.Gamma0_mem.mpr
        simpa only [SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg, neg_eq_zero] using
          CongruenceSubgroup.Gamma0_mem.mp g.property
      let g' : CongruenceSubgroup.Gamma0 N := ⟨-g.val, hNeg⟩
      have hc' : 0 < g'.val 1 0 := by change 0 < -(g.val 1 0); linarith
      let p : EisensteinPrimitiveRow N := ⟨(g'.val 1 0, g'.val 1 1), hc',
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp g'.property),
        ModularGroup.bottom_row_coprime g'.val⟩
      have hg'eq : gamma0PermHom N g' = gamma0PermHom N g := by
        apply Subtype.ext
        exact (modularPerm_eq_iff _ _).mpr (Or.inr rfl)
      obtain ⟨h0, h1⟩ := normalizedCuspRepresentative_bottom N p
      have hp := gamma0_rightCoset_eq_of_same_bottom_row N _ g' h0 h1
      rw [hg'eq] at hp
      exact ⟨some p, hp.trans hrc⟩

def R10Petersson.normalizedCuspClassEquiv (N : ℕ) : Option (EisensteinPrimitiveRow N) ≃
    Quotient (QuotientGroup.rightRel (gamma0Infinity N)) :=
  Equiv.ofBijective (normalizedCuspClass N) (normalizedCuspClass_bijective N)

 
 
def R10Petersson.EisensteinRowOriented (p : ℤ × ℤ) : Prop := 0 < p.1 ∨ p.1 = 0 ∧ 0 < p.2

abbrev R10Petersson.EisensteinOrientedLatticeRow (N : ℕ) :=
  {p : ℤ × ℤ // EisensteinRowOriented p ∧ (N : ℤ) ∣ p.1}

abbrev R10Petersson.EisensteinOrientedPrimitiveRow (N : ℕ) :=
  {p : ℤ × ℤ // EisensteinRowOriented p ∧ (N : ℤ) ∣ p.1 ∧ IsCoprime p.1 p.2}
def R10Petersson.cuspOneOverMatrix (s : ℤ) : SL(2, ℤ) :=
  ⟨!![1, 0; s, 1], by rw [Matrix.det_fin_two]; simp⟩
def CrossCuspCell.toSL {r s c : ℕ} (P : CrossCuspCell r s c) : SL(2, ℤ) :=
  ⟨!![P.top, P.upperRight; (s * c : ℕ), P.bottom], by
    rw [Matrix.det_fin_two]
    exact P.det⟩

open scoped Classical MatrixGroups UpperHalfPlane

private def R10Petersson.negateRow (p : ℤ × ℤ) : ℤ × ℤ := (-p.1, -p.2)

private def R10Petersson.orientRow (p : ℤ × ℤ) : ℤ × ℤ := if EisensteinRowOriented p then p else negateRow p

private theorem R10Petersson.orientRow_eq (p : ℤ × ℤ) (h : EisensteinRowOriented p) : orientRow p = p := by
  simp [orientRow, h]

private theorem R10Petersson.orientRow_oriented (p : ℤ × ℤ) (hp : p ≠ (0, 0)) : EisensteinRowOriented (orientRow p) := by
  by_cases h : EisensteinRowOriented p
  · rwa [orientRow_eq p h]
  rw [orientRow, ite_eq_right h]
  obtain ⟨x, y⟩ := p
  unfold EisensteinRowOriented at h ⊢
  unfold negateRow
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact Or.inl (neg_pos.mpr hx)
  · exact Or.inr ⟨neg_zero, neg_pos.mpr (by
      have hy : y ≠ 0 := fun he => hp (by simp [he])
      by_contra! hn
      exact h (Or.inr ⟨rfl, lt_of_le_of_ne hn fun e => hy e.symm⟩))⟩
  · exact (h (Or.inl hx)).elim

private theorem R10Petersson.orientRow_neg (p : ℤ × ℤ) : orientRow (negateRow p) = orientRow p := by
  by_cases hz : p = (0, 0)
  · simp [hz, negateRow]
  by_cases h : EisensteinRowOriented p
  · have hn : ¬ EisensteinRowOriented (negateRow p) := by
      unfold EisensteinRowOriented at h ⊢
      unfold negateRow
      rcases h with hp | ⟨ha, hb⟩
      · rintro (hp' | ⟨hzero, _⟩) <;> omega
      · rintro (ha' | ⟨_, hb'⟩) <;> omega
    rw [orientRow_eq _ h, orientRow, ite_eq_right hn]
    exact Prod.ext (neg_neg _) (neg_neg _)
  · have hp : EisensteinRowOriented (negateRow p) := by
      simpa only [orientRow, ite_eq_right h] using orientRow_oriented p hz
    rw [orientRow_eq _ hp, orientRow, ite_eq_right h]

  
abbrev R10Petersson.CrossPoincareRow (r s : ℕ) :=
  {p : ℤ × ℤ // 0 < p.1 ∧ (s : ℤ) ∣ p.1 ∧ (r * s : ℤ) ∣ p.1 - (s : ℤ) * p.2 ∧ IsCoprime p.1 p.2}

private def R10Petersson.crossRowTransform (s : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + (s : ℤ) * p.2, p.2)

private def R10Petersson.crossRowTransformInv (s : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := (p.1 - (s : ℤ) * p.2, p.2)

private theorem R10Petersson.crossRowTransform_leftInverse (s : ℕ) : Function.LeftInverse (crossRowTransformInv s) (crossRowTransform s) :=
  fun _ => Prod.ext (add_sub_cancel_right _ _) rfl

private theorem R10Petersson.crossRowTransform_rightInverse (s : ℕ) : Function.RightInverse (crossRowTransformInv s) (crossRowTransform s) :=
  fun _ => Prod.ext (sub_add_cancel _ _) rfl

private theorem R10Petersson.orientRow_preserves {p : ℤ × ℤ} {Q : ℤ × ℤ → Prop}
    (hQ : Q p) (hNeg : Q (negateRow p)) : Q (orientRow p) := by
  by_cases h : EisensteinRowOriented p <;> simp [orientRow, h, hQ, hNeg]

private theorem R10Petersson.crossRowTransform_first_ne_zero {r s : ℕ} (hr : 1 < r) (hs : 0 < s)
    (p : EisensteinOrientedPrimitiveRow (r * s)) : (crossRowTransform s p.val).1 ≠ 0 := by
  intro hz
  obtain ⟨k, hk⟩ := p.property.2.1
  have hS : (s : ℤ) ≠ 0 := by exact_mod_cast hs.ne'
  have hp₂ : p.val.2 = -(r : ℤ) * k := by
    apply mul_left_cancel₀ hS
    change p.val.1 + (s : ℤ) * p.val.2 = 0 at hz
    push_cast at hk
    linear_combination hz - hk
  have h₁ : (r : ℤ) ∣ p.val.1 := (dvd_mul_right (r : ℤ) (s : ℤ)).trans (by
    simpa only [Nat.cast_mul] using p.property.2.1)
  have h₂ : (r : ℤ) ∣ p.val.2 := ⟨-k, by rw [hp₂]; ring⟩
  obtain ⟨u, v, huv⟩ := p.property.2.2
  have hOne : (r : ℤ) ∣ 1 := huv ▸ dvd_add (dvd_mul_of_dvd_right h₁ u) (dvd_mul_of_dvd_right h₂ v)
  exact (not_le_of_gt hr) (Nat.le_of_dvd (by decide) (Int.natCast_dvd_natCast.mp hOne))

private theorem R10Petersson.crossRowTransform_coprime (s : ℕ) {p : ℤ × ℤ} (h : IsCoprime p.1 p.2) :
    IsCoprime (crossRowTransform s p).1 (crossRowTransform s p).2 := by
  obtain ⟨u, v, huv⟩ := h
  refine ⟨u, v - u * (s : ℤ), ?_⟩
  dsimp only [crossRowTransform]
  linear_combination huv

private theorem R10Petersson.crossRowTransformInv_coprime (s : ℕ) {p : ℤ × ℤ} (h : IsCoprime p.1 p.2) :
    IsCoprime (crossRowTransformInv s p).1 (crossRowTransformInv s p).2 := by
  obtain ⟨u, v, huv⟩ := h
  refine ⟨u, v + u * (s : ℤ), ?_⟩
  dsimp only [crossRowTransformInv]
  linear_combination huv

private def R10Petersson.crossRowToPositive {r s : ℕ} (hr : 1 < r) (hs : 0 < s) (p : EisensteinOrientedPrimitiveRow (r * s)) :
    CrossPoincareRow r s := by
  let q := crossRowTransform s p.val
  have hq₀ : q.1 ≠ 0 := crossRowTransform_first_ne_zero hr hs p
  have hq : q ≠ (0, 0) := fun he => hq₀ (congrArg Prod.fst he)
  have hPos : 0 < (orientRow q).1 := by
    rcases orientRow_oriented q hq with h | ⟨h, _⟩
    · exact h
    · exact (orientRow_preserves (Q := fun p => p.1 ≠ 0) hq₀ (neg_ne_zero.mpr hq₀) h).elim
  have hDiv₁ : (s : ℤ) ∣ q.1 := dvd_add ((dvd_mul_left (s : ℤ) (r : ℤ)).trans (by
    simpa only [Nat.cast_mul] using p.property.2.1)) (dvd_mul_right _ _)
  have hDiv₂ : (r * s : ℤ) ∣ q.1 - (s : ℤ) * q.2 := by
    dsimp only [q, crossRowTransform]
    simpa only [add_sub_cancel_right, Nat.cast_mul] using p.property.2.1
  have hC : IsCoprime q.1 q.2 := crossRowTransform_coprime s p.property.2.2
  refine ⟨orientRow q, hPos, ?_, ?_, ?_⟩
  · exact orientRow_preserves (Q := fun p => (s : ℤ) ∣ p.1) hDiv₁ (dvd_neg.mpr hDiv₁)
  · apply orientRow_preserves (Q := fun p => (r * s : ℤ) ∣ p.1 - (s : ℤ) * p.2) hDiv₂
    change (r * s : ℤ) ∣ -q.1 - (s : ℤ) * -q.2
    rw [show -q.1 - (s : ℤ) * -q.2 = -(q.1 - (s : ℤ) * q.2) by ring]
    exact dvd_neg.mpr hDiv₂
  · exact orientRow_preserves (Q := fun p => IsCoprime p.1 p.2) hC hC.neg_left.neg_right

private def R10Petersson.crossRowFromPositive {r s : ℕ} (p : CrossPoincareRow r s) : EisensteinOrientedPrimitiveRow (r * s) := by
  let q := crossRowTransformInv s p.val
  have hq : q ≠ (0, 0) := by
    intro h
    have h₀ := congrArg (crossRowTransform s) h
    rw [crossRowTransform_rightInverse] at h₀
    exact p.property.1.ne' (congrArg Prod.fst h₀)
  have hDiv : ((r * s : ℕ) : ℤ) ∣ q.1 := by
    change ((r * s : ℕ) : ℤ) ∣ p.val.1 - (s : ℤ) * p.val.2
    simpa only [Nat.cast_mul] using p.property.2.2.1
  have hC : IsCoprime q.1 q.2 := crossRowTransformInv_coprime s p.property.2.2.2
  refine ⟨orientRow q, orientRow_oriented q hq, ?_, ?_⟩
  · exact orientRow_preserves (Q := fun p => ((r * s : ℕ) : ℤ) ∣ p.1) hDiv (dvd_neg.mpr hDiv)
  · exact orientRow_preserves (Q := fun p => IsCoprime p.1 p.2) hC hC.neg_left.neg_right

private theorem R10Petersson.crossRowTransform_neg (s : ℕ) (p : ℤ × ℤ) :
    crossRowTransform s (negateRow p) = negateRow (crossRowTransform s p) := by
  apply Prod.ext <;> simp [crossRowTransform, negateRow]; ring

private theorem R10Petersson.crossRowTransformInv_neg (s : ℕ) (p : ℤ × ℤ) :
    crossRowTransformInv s (negateRow p) = negateRow (crossRowTransformInv s p) := by
  apply Prod.ext <;> simp [crossRowTransformInv, negateRow]; ring

def R10Petersson.crossPoincareRowEquiv {r s : ℕ} (hr : 1 < r) (hs : 0 < s) :
    EisensteinOrientedPrimitiveRow (r * s) ≃ CrossPoincareRow r s where
  toFun := crossRowToPositive hr hs
  invFun := crossRowFromPositive
  left_inv p := by
    apply Subtype.ext
    change orientRow (crossRowTransformInv s (orientRow (crossRowTransform s p.val))) = p.val
    by_cases h : EisensteinRowOriented (crossRowTransform s p.val)
    · rw [orientRow_eq _ h, crossRowTransform_leftInverse, orientRow_eq _ p.property.1]
    · rw [show orientRow (crossRowTransform s p.val) = negateRow (crossRowTransform s p.val) by simp [orientRow, h],
        crossRowTransformInv_neg, orientRow_neg, crossRowTransform_leftInverse, orientRow_eq _ p.property.1]
  right_inv p := by
    apply Subtype.ext
    change orientRow (crossRowTransform s (orientRow (crossRowTransformInv s p.val))) = p.val
    have hp : EisensteinRowOriented p.val := Or.inl p.property.1
    by_cases h : EisensteinRowOriented (crossRowTransformInv s p.val)
    · rw [orientRow_eq _ h, crossRowTransform_rightInverse, orientRow_eq _ hp]
    · rw [show orientRow (crossRowTransformInv s p.val) = negateRow (crossRowTransformInv s p.val) by simp [orientRow, h],
        crossRowTransform_neg, orientRow_neg, crossRowTransform_rightInverse, orientRow_eq _ hp]

def R10Petersson.orientedPrimitiveRowOfOption (N : ℕ) : Option (EisensteinPrimitiveRow N) → EisensteinOrientedPrimitiveRow N
  | none => ⟨(0, 1), Or.inr ⟨rfl, zero_lt_one⟩, dvd_zero _, ⟨0, 1, by norm_num⟩⟩
  | some p => ⟨p.val, Or.inl p.property.1, p.property.2⟩

def R10Petersson.orientedPrimitiveRowOptionEquiv (N : ℕ) : Option (EisensteinPrimitiveRow N) ≃ EisensteinOrientedPrimitiveRow N := by
  refine Equiv.ofBijective (orientedPrimitiveRowOfOption N) ⟨?_, ?_⟩
  · intro a b hab
    cases a <;> cases b
    · rfl
    · rename_i p
      exact (p.property.1.ne' ((congrArg (fun q : EisensteinOrientedPrimitiveRow N => q.val.1) hab).symm)).elim
    · rename_i p
      exact (p.property.1.ne' (congrArg (fun q : EisensteinOrientedPrimitiveRow N => q.val.1) hab)).elim
    · exact congrArg some (Subtype.ext (congrArg (fun q : EisensteinOrientedPrimitiveRow N => q.val) hab))
  · intro p
    rcases p.property.1 with h | ⟨h₀, h₁⟩
    · exact ⟨some ⟨p.val, h, p.property.2⟩, Subtype.ext rfl⟩
    · obtain ⟨u, v, huv⟩ := p.property.2.2
      have hU : p.val.2 ∣ 1 := by
        rw [h₀, mul_zero, zero_add] at huv
        exact huv ▸ dvd_mul_left _ _
      have he : p.val.2 = 1 := by
        have hle := Int.le_of_dvd (show 0 < (1 : ℤ) by decide) hU
        omega
      exact ⟨none, Subtype.ext (Prod.ext h₀.symm he.symm)⟩

def R10Petersson.orientedPrimitiveRowRepresentative (N : ℕ) (p : EisensteinOrientedPrimitiveRow N) :
    CongruenceSubgroup.Gamma0 N :=
  normalizedCuspRepresentative N ((orientedPrimitiveRowOptionEquiv N).symm p)

theorem R10Petersson.orientedPrimitiveRowRepresentative_bottom (N : ℕ) (p : EisensteinOrientedPrimitiveRow N) :
    let g := (orientedPrimitiveRowRepresentative N p).val
    (g 1 0, g 1 1) = p.val := by
  let e := orientedPrimitiveRowOptionEquiv N
  have h : (orientedPrimitiveRowOfOption N (e.symm p)).val = p.val :=
    congrArg Subtype.val (e.apply_symm_apply p)
  unfold orientedPrimitiveRowRepresentative
  change (((normalizedCuspRepresentative N (e.symm p)).val) 1 0,
    ((normalizedCuspRepresentative N (e.symm p)).val) 1 1) = p.val
  cases hh : e.symm p with
  | none =>
    rw [hh] at h
    exact h
  | some q =>
    rw [hh] at h
    exact (Prod.ext (normalizedCuspRepresentative_bottom N q).1
      (normalizedCuspRepresentative_bottom N q).2).trans h

theorem R10Petersson.cuspPoincareSeed_eq_of_same_bottom_row (g h : SL(2, ℤ)) (h₀ : g 1 0 = h 1 0) (h₁ : g 1 1 = h 1 1)
    (m : ℤ) (V : ℝ → ℂ) (z : ℍ) : cuspPoincareSeed m V (g • z) = cuspPoincareSeed m V (h • z) := by
  let M := g * h⁻¹
  have hm : M 1 0 = 0 := by
    change (g.val * (h⁻¹ : SL(2, ℤ)).val) 1 0 = 0
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one, Matrix.of_apply]
    rw [show g.val 1 0 = h.val 1 0 from h₀, show g.val 1 1 = h.val 1 1 from h₁]
    ring
  obtain ⟨k, hk⟩ := ModularGroup.exists_eq_T_zpow_of_c_eq_zero hm
  rw [← show M • (h • z) = g • z by rw [← mul_smul]; simp [M], hk]
  unfold cuspPoincareSeed
  rw [ModularGroup.im_T_zpow_smul, ModularGroup.re_T_zpow_smul]
  congr 2
  rw [AddCircle.coe_add]
  simp

theorem R10Petersson.cuspPoincareSeed_neg_SL (g : SL(2, ℤ)) (m : ℤ) (V : ℝ → ℂ) (z : ℍ) :
    cuspPoincareSeed m V ((-g) • z) = cuspPoincareSeed m V (g • z) := by
  simp only [← modularPerm_smul]
  rw [(modularPerm_eq_iff (-g) g).mpr (Or.inr rfl)]

def R10Petersson.CrossPoincareRow.modulus {r s : ℕ} (p : CrossPoincareRow r s) : ℕ := p.val.1.natAbs / s

theorem R10Petersson.CrossPoincareRow.modulus_spec {r s : ℕ} (p : CrossPoincareRow r s) :
    ((s * p.modulus : ℕ) : ℤ) = p.val.1 := by
  have hdiv : s ∣ p.val.1.natAbs := by
    exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr p.property.2.1)
  rw [CrossPoincareRow.modulus, Nat.mul_div_cancel' hdiv, Int.natAbs_of_nonneg p.property.1.le]

theorem R10Petersson.CrossPoincareRow.modulus_pos {r s : ℕ} (p : CrossPoincareRow r s) : 0 < p.modulus := by
  have h := p.modulus_spec
  by_contra! hnp
  rw [Nat.eq_zero_of_le_zero hnp, mul_zero, Nat.cast_zero] at h
  exact p.property.1.ne' h.symm

def R10Petersson.CrossPoincareRow.toCell {r s : ℕ} (hs : 0 < s) (p : CrossPoincareRow r s) :
    CrossCuspCell r s p.modulus := by
  let u := Classical.choose p.property.2.2.2
  let v := Classical.choose (Classical.choose_spec p.property.2.2.2)
  have huv : u * p.val.1 + v * p.val.2 = 1 :=
    Classical.choose_spec (Classical.choose_spec p.property.2.2.2)
  refine ⟨v, -u, p.val.2, ?_, ?_⟩
  · rw [p.modulus_spec]
    linear_combination huv
  · obtain ⟨k, hk⟩ := p.property.2.2.1
    apply Int.modEq_iff_dvd.mpr
    refine ⟨k, ?_⟩
    apply mul_left_cancel₀ (show (s : ℤ) ≠ 0 by exact_mod_cast hs.ne')
    rw [← p.modulus_spec] at hk
    push_cast at hk
    linear_combination hk

def CrossCuspCell.toCrossRow {r s c : ℕ} (hsc : 0 < s * c) (P : CrossCuspCell r s c) :
    CrossPoincareRow r s := by
  refine ⟨(((s * c : ℕ) : ℤ), P.bottom), (show (0 : ℤ) < ((s * c : ℕ) : ℤ) by exact_mod_cast hsc), ?_, ?_, ?_⟩
  · exact ⟨c, by push_cast; rfl⟩
  · obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp P.bottom_congr
    refine ⟨k, ?_⟩
    push_cast
    linear_combination (s : ℤ) * hk
  · exact ⟨-P.upperRight, P.top, by linear_combination P.det⟩

theorem CrossCuspCell.toCrossRow_modulus {r s c : ℕ} (hsc : 0 < s * c) (P : CrossCuspCell r s c) :
    (P.toCrossRow hsc).modulus = c := by
  have h := (P.toCrossRow hsc).modulus_spec
  change ((s * (P.toCrossRow hsc).modulus : ℕ) : ℤ) = ((s * c : ℕ) : ℤ) at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mul_pos_right hsc) (by exact_mod_cast h)

theorem CrossCuspCell.level_bottom {r s c : ℕ} (P : CrossCuspCell r s c) :
    let g := P.toSL * (cuspOneOverMatrix (s : ℤ))⁻¹
    (g 1 0, g 1 1) = (((s * c : ℕ) : ℤ) - (s : ℤ) * P.bottom, P.bottom) := by
  change ((P.toSL.val * ((cuspOneOverMatrix (s : ℤ))⁻¹ : SL(2, ℤ)).val) 1 0,
    (P.toSL.val * ((cuspOneOverMatrix (s : ℤ))⁻¹ : SL(2, ℤ)).val) 1 1) = _
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  apply Prod.ext <;> simp [CrossCuspCell.toSL, cuspOneOverMatrix, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem CrossCuspCell.rowRepresentative_bottom_choices {r s c : ℕ} (hr : 1 < r) (hs : 0 < s)
    (hsc : 0 < s * c) (P : CrossCuspCell r s c) :
    let g := P.toSL * (cuspOneOverMatrix (s : ℤ))⁻¹
    let G := (orientedPrimitiveRowRepresentative (r * s)
      ((crossPoincareRowEquiv hr hs).symm (P.toCrossRow hsc))).val
    (G 1 0, G 1 1) = (g 1 0, g 1 1) ∨ (G 1 0, G 1 1) = ((-g) 1 0, (-g) 1 1) := by
  let g := P.toSL * (cuspOneOverMatrix (s : ℤ))⁻¹
  let p := (crossPoincareRowEquiv hr hs).symm (P.toCrossRow hsc)
  let G := (orientedPrimitiveRowRepresentative (r * s) p).val
  let q := crossRowTransformInv s (P.toCrossRow hsc).val
  have hg : (g 1 0, g 1 1) = q := P.level_bottom
  have hG : (G 1 0, G 1 1) = orientRow q := orientedPrimitiveRowRepresentative_bottom _ p
  change (G 1 0, G 1 1) = (g 1 0, g 1 1) ∨ (G 1 0, G 1 1) = ((-g) 1 0, (-g) 1 1)
  by_cases hq : EisensteinRowOriented q
  · rw [orientRow_eq q hq, ← hg] at hG
    exact Or.inl hG
  · rw [orientRow, ite_eq_right hq, ← hg] at hG
    exact Or.inr hG

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R11OrthoPoincare

-/
section
section
  

 

 

open scoped MatrixGroups

namespace UpperHalfPlane

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] (z : ℍ)

lemma denom_coe_mul (γ δ : Γ) :
    denom ↑(γ * δ) z = denom γ ↑((δ : GL (Fin 2) ℝ) • z) * denom δ z := by
  rw [Subgroup.coe_mul, denom_cocycle_σ]
  simp [σ, Subgroup.HasDetOne.det_eq δ.2]

lemma denom_mul_SL (A B : SL(2, ℤ)) :
    denom (A * B : SL(2, ℤ)) z = denom A ↑(B • z) * denom B z := by
  rw [map_mul, map_mul]
  exact denom_coe_mul (Γ := 𝒮ℒ) z ⟨_, A, rfl⟩ ⟨_, B, rfl⟩

end UpperHalfPlane

end

section
  

 

 

open UpperHalfPlane OnePoint Subgroup

open scoped ModularForm Manifold

namespace ModularForm

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] {k : ℤ} {f : ℍ → ℂ}

variable (k) in
 

 
def multiplierSpace (v : Γ →* Circle) : Submodule ℂ (ℍ → ℂ) :=
  { carrier := {f | MDiff f ∧ (∀ γ : Γ, f ∣[k] (γ : GL (Fin 2) ℝ) = (v γ : ℂ) • f) ∧
      ∀ {c : OnePoint ℝ}, IsCusp c Γ → c.IsBoundedAt f k}
  , add_mem' hf hg := ⟨hf.1.add hg.1, fun γ ↦ by rw [SlashAction.add_slash, hf.2.1, hg.2.1, smul_add],
      fun hc ↦ (hf.2.2 hc).add (hg.2.2 hc)⟩
  , zero_mem' := ⟨mdifferentiable_const, fun γ ↦ by simp, fun _ g _ ↦ by
      simpa using zero_form_isBoundedAtImInfty⟩
  , smul_mem' a f hf := by
      refine ⟨hf.1.const_smul a, fun γ ↦ ?_, fun hc g hg ↦ ?_⟩
      · rw [smul_slash, hf.2.1, smul_comm]
        simp [σ, HasDetOne.det_eq γ.2]
      · simp_rw [IsBoundedAtImInfty, Filter.BoundedAtFilter, smul_slash]
        exact (hf.2.2 hc g hg).const_smul_left (σ g a)
  }

lemma mem_multiplierSpace_one_iff : f ∈ multiplierSpace k (1 : Γ →* Circle) ↔
    ∃ g : ModularForm Γ k, ⇑g = f := by
  refine ⟨fun hf ↦ ⟨⟨⟨f, fun γ hγ ↦ by simpa using hf.2.1 ⟨γ, hγ⟩⟩, hf.1, hf.2.2⟩, rfl⟩, ?_⟩
  rintro ⟨g, rfl⟩
  exact ⟨g.holo', fun γ ↦ by simpa using g.slash_action_eq' γ γ.2, g.bdd_at_cusps'⟩

end ModularForm

end

section
  

 

 

open UpperHalfPlane OnePoint Subgroup Matrix SpecialLinearGroup

open scoped ModularForm Manifold MatrixGroups

namespace ModularForm

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] {k : ℤ} {f : ℍ → ℂ}

variable (k) in
 

 
def multiplierCuspSpace (v : Γ →* Circle) : Submodule ℂ (ℍ → ℂ) :=
  { carrier := {f | f ∈ multiplierSpace k v ∧ ∀ {c : OnePoint ℝ}, IsCusp c Γ → c.IsZeroAt f k}
  , add_mem' hf hg := ⟨add_mem hf.1 hg.1, fun hc ↦ (hf.2 hc).add (hg.2 hc)⟩
  , zero_mem' := ⟨zero_mem _, fun _ g _ ↦ by
      rw [SlashAction.zero_slash]
      exact Filter.zero_zeroAtFilter _⟩
  , smul_mem' a f hf := ⟨Submodule.smul_mem _ a hf.1, fun hc g hg ↦ by
      simpa only [IsZeroAtImInfty, smul_slash] using (hf.2 hc g hg).smul (σ g a)⟩
  }

lemma mem_multiplierCuspSpace_one_iff : f ∈ multiplierCuspSpace k (1 : Γ →* Circle) ↔
    ∃ g : CuspForm Γ k, ⇑g = f := by
  refine ⟨fun hf ↦ ⟨⟨⟨f, fun γ hγ ↦ by simpa using hf.1.2.1 ⟨γ, hγ⟩⟩, hf.1.1, hf.2⟩, rfl⟩, ?_⟩
  rintro ⟨g, rfl⟩
  exact ⟨⟨g.holo', fun γ ↦ by simpa using g.slash_action_eq' γ γ.2,
    fun hc h hh ↦ (g.zero_at_cusps' hc h hh).boundedAtFilter⟩, g.zero_at_cusps'⟩

variable {G : Subgroup SL(2, ℤ)} (v : G →* Circle)

 

 
noncomputable def multiplierMapGL : G.map (mapGL ℝ) →* Circle :=
  v.comp (G.equivMapOfInjective (mapGL ℝ) mapGL_injective).symm.toMonoidHom

lemma multiplierMapGL_apply_mapGL (g : G) :
    multiplierMapGL v ⟨mapGL ℝ (g : SL(2, ℤ)), Subgroup.mem_map_of_mem _ g.2⟩ = v g :=
  congrArg v <| (G.equivMapOfInjective (mapGL ℝ) mapGL_injective).symm_apply_apply g

variable {v} in
lemma slash_eq_smul_of_mem_multiplierCuspSpace (hf : f ∈ multiplierCuspSpace k (multiplierMapGL v))
    (g : G) : f ∣[k] (g : SL(2, ℤ)) = (v g : ℂ) • f :=
  multiplierMapGL_apply_mapGL v g ▸ hf.1.2.1 ⟨_, Subgroup.mem_map_of_mem _ g.2⟩

end ModularForm

end

section
  

 

 

open QuotientGroup UpperHalfPlane

open scoped MatrixGroups

namespace ModularGroup

variable {γ γ' : SL(2, ℤ)}

lemma mem_zpowers_T_iff : γ ∈ Subgroup.zpowers T ↔ γ 1 0 = 0 ∧ γ 1 1 = 1 := by
  refine ⟨?_, fun ⟨h10, h11⟩ ↦ ⟨γ 0 1, ?_⟩⟩
  · rintro ⟨m, rfl⟩
    simp [coe_T_zpow]
  · have h00 : γ 0 0 = 1 := by
      simpa [h10, h11] using ((Matrix.det_fin_two γ.val).symm.trans γ.property)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coe_T_zpow, h00, h10, h11]

lemma rightRel_zpowers_T_iff : rightRel (Subgroup.zpowers T) γ γ' ↔ γ' 1 = γ 1 := by
  rw [rightRel_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases Subgroup.mem_zpowers_iff.mp h with ⟨m, hm⟩
    rw [← T_pow_mul_apply_one m γ, hm, inv_mul_cancel_right]
  · have h1 : (γ' * γ⁻¹) 1 = (1 : SL(2, ℤ)) 1 := by
      rw [← mul_inv_cancel γ, γ'.coe_mul, γ.coe_mul, Matrix.mul_apply_eq_vecMul,
        Matrix.mul_apply_eq_vecMul, h]
    exact mem_zpowers_T_iff.mpr ⟨by simpa using congrFun h1 0, by simpa using congrFun h1 1⟩

lemma mem_zpowers_T_or_neg_mem (hγ : γ 1 0 = 0) :
    γ ∈ Subgroup.zpowers T ∨ -γ ∈ Subgroup.zpowers T := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := ((Matrix.det_fin_two γ.val).symm.trans γ.property)
  rw [hγ, mul_zero, sub_zero] at hdet
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨-, h11⟩ | ⟨-, h11⟩
  · exact .inl (mem_zpowers_T_iff.mpr ⟨hγ, h11⟩)
  · exact .inr (mem_zpowers_T_iff.mpr ⟨by simp [hγ], by simp [h11]⟩)

lemma eq_T_zpow_or_eq_neg_T_zpow (hγ : γ 1 0 = 0) :
    γ = T ^ (γ 0 0 * γ 0 1) ∨ γ = -T ^ (γ 0 0 * γ 0 1) := by
  rcases mem_zpowers_T_or_neg_mem hγ with ⟨m, rfl⟩ | ⟨m, hm⟩
  · simp [coe_T_zpow]
  · rw [neg_eq_iff_eq_neg.mp hm.symm]
    simp [coe_T_zpow]

lemma injective_T_zpow : Function.Injective fun m : ℤ ↦ T ^ m := by
  intro m m' hm
  simpa [coe_T_zpow] using congrArg (fun g : SL(2, ℤ) ↦ g 0 1) hm

variable (γ)

lemma S_mul_apply_zero : (S * γ) 0 = -γ 1 := by
  ext j
  simp [Matrix.mul_apply]

lemma S_mul_apply_one : (S * γ) 1 = γ 0 := by
  ext j
  simp [Matrix.mul_apply]

lemma denom_T_zpow_mul (m : ℤ) (z : ℍ) : denom (T ^ m * γ : SL(2, ℤ)) z = denom γ z := by
  rw [denom_apply, denom_apply, T_pow_mul_apply_one]

lemma SL_denom_neg (z : ℍ) : denom (-γ : SL(2, ℤ)) z = -denom γ z := by
  rw [denom_apply, denom_apply, γ.coe_neg, Matrix.neg_apply, Matrix.neg_apply, Int.cast_neg,
    Int.cast_neg, neg_mul, ← neg_add]

end ModularGroup

end

section
  

 

 

open UpperHalfPlane Matrix SpecialLinearGroup OnePoint

open scoped MatrixGroups ComplexConjugate

namespace ModularForm

variable {G : Subgroup SL(2, ℤ)} (γ : SL(2, ℤ))

variable (G) in
  
noncomputable def cuspStabilizer : Subgroup G :=
  (MulAction.stabilizer (GL (Fin 2) ℝ) (mapGL ℝ γ • (OnePoint.infty : OnePoint ℝ))).comap
    ((mapGL ℝ).comp G.subtype)

 
 
noncomputable def poincareTerm (v : G →* Circle) (k n : ℤ) (w : ℕ) (z : ℍ) (g : G) : ℂ :=
  conj (v g : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (n / w) * ↑((γ⁻¹ * g) • z)) *
    denom (γ⁻¹ * g) z ^ (-k)

 

 
noncomputable def poincareSeries (v : G →* Circle) (k n : ℤ) (w : ℕ) (z : ℍ) : ℂ :=
  ∑' q : Quotient (QuotientGroup.rightRel (cuspStabilizer G γ)), poincareTerm γ v k n w z q.out

end ModularForm

end

section
  

 

 

open UpperHalfPlane Matrix SpecialLinearGroup OnePoint EisensteinSeries ModularGroup

open scoped MatrixGroups ComplexConjugate Manifold

namespace ModularForm

variable {G : Subgroup SL(2, ℤ)} (γ : SL(2, ℤ)) (v : G →* Circle) (k n : ℤ) (w : ℕ) (z : ℍ)
    (m : ℤ) {h : G} (g : G)

 
 
lemma mem_cuspStabilizer_iff : h ∈ cuspStabilizer G γ ↔ (γ⁻¹ * (h : SL(2, ℤ)) * γ) 1 0 = 0 := by
  have hM (M : SL(2, ℤ)) : (mapGL ℝ M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = (M 1 0 : ℝ) :=
    rfl
  rw [cuspStabilizer, Subgroup.mem_comap, MulAction.mem_stabilizer_iff, MonoidHom.comp_apply,
    Subgroup.coe_subtype, ← inv_smul_eq_iff, smul_smul, smul_smul, ← map_inv, ← map_mul,
    ← map_mul, smul_infty_eq_self_iff, hM, Int.cast_eq_zero]

lemma injective_poincareBottomRow :
    Function.Injective fun q : Quotient (QuotientGroup.rightRel (cuspStabilizer G γ)) ↦
      ![(γ⁻¹ * (q.out : SL(2, ℤ))) 1 0, (γ⁻¹ * (q.out : SL(2, ℤ))) 1 1] := by
  intro q q' hqq
  have h₀ : (γ⁻¹ * (q.out : SL(2, ℤ))) 1 0 = (γ⁻¹ * (q'.out : SL(2, ℤ))) 1 0 := congrFun hqq 0
  have h₁ : (γ⁻¹ * (q.out : SL(2, ℤ))) 1 1 = (γ⁻¹ * (q'.out : SL(2, ℤ))) 1 1 := congrFun hqq 1
  refine Quotient.out_equiv_out.mp (QuotientGroup.rightRel_apply.mpr ?_)
  rw [mem_cuspStabilizer_iff, Subgroup.coe_mul, Subgroup.coe_inv,
    show γ⁻¹ * ((q'.out : SL(2, ℤ)) * (q.out : SL(2, ℤ))⁻¹) * γ =
      γ⁻¹ * (q'.out : SL(2, ℤ)) * (γ⁻¹ * (q.out : SL(2, ℤ)))⁻¹ by group]
  generalize γ⁻¹ * (q.out : SL(2, ℤ)) = A at h₀ h₁
  generalize γ⁻¹ * (q'.out : SL(2, ℤ)) = B at h₀ h₁
  simp [Matrix.mul_apply, Matrix.adjugate_fin_two, ← h₀, ← h₁]
  ring1

variable {k n} in
lemma norm_poincareTerm_le (hn : 0 ≤ n) : ‖poincareTerm γ v k n w z g‖ ≤
    ‖eisSummand k ![(γ⁻¹ * (g : SL(2, ℤ))) 1 0, (γ⁻¹ * (g : SL(2, ℤ))) 1 1] z‖ := by
  have hden : denom (γ⁻¹ * (g : SL(2, ℤ))) z ^ (-k) =
      eisSummand k ![(γ⁻¹ * (g : SL(2, ℤ))) 1 0, (γ⁻¹ * (g : SL(2, ℤ))) 1 1] z := by
    rw [← map_mul, ← map_mul, ModularGroup.denom_apply]
    simp [eisSummand]
  rw [poincareTerm, norm_mul, norm_mul, Complex.norm_conj, Circle.norm_coe, one_mul, hden]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simp
  exact mul_nonneg (mul_nonneg (by positivity) (div_nonneg (Int.cast_nonneg hn)
    (Nat.cast_nonneg w))) (UpperHalfPlane.im_pos _).le

variable {k n} in
 

 
lemma summable_norm_poincareTerm (hk : 3 ≤ k) (hn : 0 ≤ n) :
    Summable fun q : Quotient (QuotientGroup.rightRel (cuspStabilizer G γ)) ↦
      ‖poincareTerm γ v k n w z q.out‖ :=
  (summable_norm_eisSummand hk z).comp_injective (injective_poincareBottomRow γ)
  |>.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun q ↦ norm_poincareTerm_le γ v w z q.out hn

variable {k n} in
 
 
lemma summable_poincareTerm (hk : 3 ≤ k) (hn : 0 ≤ n) :
    Summable fun q : Quotient (QuotientGroup.rightRel (cuspStabilizer G γ)) ↦
      poincareTerm γ v k n w z q.out :=
  (summable_norm_poincareTerm γ v w z hk hn).of_norm

lemma poincareTerm_eq_denom : poincareTerm γ v k n w z g = conj (v g : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (n / w) * ↑((γ⁻¹ * (g : SL(2, ℤ))) • z)) *
    denom (γ⁻¹ * (g : SL(2, ℤ)) : SL(2, ℤ)) z ^ (-k) := by
  rw [poincareTerm, map_mul, map_mul]

 
 
lemma poincareTerm_mul_of_mem_cuspStabilizer (hh : h ∈ cuspStabilizer G γ)
    (hw : (w : ℤ) ∣ (γ⁻¹ * (h : SL(2, ℤ)) * γ) 0 1)
    (hv : (v h : ℂ) = ((γ⁻¹ * (h : SL(2, ℤ)) * γ) 1 1 : ℂ) ^ k) :
    poincareTerm γ v k n w z (h * g) = poincareTerm γ v k n w z g := by
  rw [poincareTerm_eq_denom, poincareTerm_eq_denom, map_mul, Circle.coe_mul, map_mul, hv,
    Subgroup.coe_mul, show γ⁻¹ * ((h : SL(2, ℤ)) * g) = γ⁻¹ * h * γ * (γ⁻¹ * g) by group,
    mul_smul]
  rw [mem_cuspStabilizer_iff] at hh
  generalize γ⁻¹ * (h : SL(2, ℤ)) * γ = P at hh hw ⊢
  generalize γ⁻¹ * (g : SL(2, ℤ)) = A
  have hdet : P 0 0 * P 1 1 = 1 := by
    have hP : (P : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := P.det_coe
    rw [Matrix.det_fin_two, hh, mul_zero, sub_zero] at hP
    exact hP
  have hden : denom (P * A : SL(2, ℤ)) z = P 1 1 * denom (A : SL(2, ℤ)) z := by
    rw [ModularGroup.denom_apply, ModularGroup.denom_apply]
    simp [Matrix.mul_apply, hh]
    ring1
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (n / w) * (P 0 0 * P 0 1 : ℤ)) = 1 := by
    rcases hw with ⟨c, hc⟩
    rcases eq_or_ne w 0 with rfl | hw0
    · simp
    · rw [hc, ← Complex.exp_int_mul_two_pi_mul_I (n * P 0 0 * c)]
      congr 1
      push_cast
      field_simp
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hsmul : (↑(P • (A • z)) : ℂ) = ↑(A • z) + (P 0 0 * P 0 1 : ℤ) := by
      rw [coe_specialLinearGroup_apply]
      simp [hh, h0, h1]
    rw [hsmul, hden, mul_add, Complex.exp_add, hexp, h1]
    simp
  · have hsmul : (↑(P • (A • z)) : ℂ) = ↑(A • z) + (P 0 0 * P 0 1 : ℤ) := by
      rw [coe_specialLinearGroup_apply]
      simp [hh, h0, h1]
      ring1
    rw [hsmul, hden, mul_add, Complex.exp_add, hexp, h1]
    simp
    rw [neg_eq_neg_one_mul (denom _ _), mul_zpow, mul_inv]
    field_simp

variable {g} in
 

 
lemma poincareTerm_eq_of_rightRel
    (hw : ∀ h ∈ cuspStabilizer G γ, (w : ℤ) ∣ (γ⁻¹ * (h : SL(2, ℤ)) * γ) 0 1)
    (hv : ∀ h ∈ cuspStabilizer G γ, (v h : ℂ) = ((γ⁻¹ * (h : SL(2, ℤ)) * γ) 1 1 : ℂ) ^ k) {g' : G}
    (hgg : QuotientGroup.rightRel (cuspStabilizer G γ) g g') :
    poincareTerm γ v k n w z g' = poincareTerm γ v k n w z g := by
  have hmem : g' * g⁻¹ ∈ cuspStabilizer G γ := QuotientGroup.rightRel_apply.mp hgg
  simpa using poincareTerm_mul_of_mem_cuspStabilizer γ v k n w z g hmem (hw _ hmem) (hv _ hmem)

 
 
lemma poincareSeries_eq_tsum_of_section
    (hw : ∀ h ∈ cuspStabilizer G γ, (w : ℤ) ∣ (γ⁻¹ * (h : SL(2, ℤ)) * γ) 0 1)
    (hv : ∀ h ∈ cuspStabilizer G γ, (v h : ℂ) = ((γ⁻¹ * (h : SL(2, ℤ)) * γ) 1 1 : ℂ) ^ k)
    (σ : Quotient (QuotientGroup.rightRel (cuspStabilizer G γ)) → G)
    (hσ : ∀ q, Quotient.mk (QuotientGroup.rightRel (cuspStabilizer G γ)) (σ q) = q) :
    poincareSeries γ v k n w z = ∑' q, poincareTerm γ v k n w z (σ q) :=
  tsum_congr fun q ↦ poincareTerm_eq_of_rightRel γ v k n w z hw hv
    (Quotient.exact ((hσ q).trans (Quotient.out_eq q).symm))

 
 
lemma cuspStabilizer_mul_T_zpow : cuspStabilizer G (γ * T ^ m) = cuspStabilizer G γ := by
  ext h
  rw [mem_cuspStabilizer_iff, mem_cuspStabilizer_iff,
    show (γ * T ^ m)⁻¹ * (h : SL(2, ℤ)) * (γ * T ^ m) = T ^ (-m) * (γ⁻¹ * h * γ) * T ^ m by
      group]
  generalize γ⁻¹ * (h : SL(2, ℤ)) * γ = P
  simp [Matrix.mul_apply, coe_T_zpow, Matrix.vecMul, dotProduct]

 

 
lemma poincareTerm_mul_T_zpow : poincareTerm (γ * T ^ m) v k n w z g =
    Complex.exp (-(2 * Real.pi * Complex.I * (n / w) * m)) * poincareTerm γ v k n w z g := by
  rw [poincareTerm_eq_denom, poincareTerm_eq_denom,
    show (γ * T ^ m)⁻¹ * (g : SL(2, ℤ)) = T ^ (-m) * (γ⁻¹ * g) by group, mul_smul,
    coe_T_zpow_smul_eq, denom_T_zpow_mul, mul_add, Complex.exp_add, Int.cast_neg, mul_neg]
  ring1

 

 
lemma poincareTerm_mul_T_zpow_of_dvd (hwn : (w : ℤ) ∣ n) :
    poincareTerm (γ * T ^ m) v k n w z g = poincareTerm γ v k n w z g := by
  rw [poincareTerm_mul_T_zpow]
  rcases hwn with ⟨j, rfl⟩
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  · have hexp : Complex.exp (-(2 * Real.pi * Complex.I * (((w * j : ℤ) : ℂ) / w) * m)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I (-(j * m))]
      congr 1
      push_cast
      field_simp
    rw [hexp, one_mul]

  
lemma cuspStabilizer_neg : cuspStabilizer G (-γ) = cuspStabilizer G γ := by
  ext h
  rw [mem_cuspStabilizer_iff, mem_cuspStabilizer_iff, inv_neg, neg_mul, mul_neg, neg_mul, neg_neg]

 

 
lemma poincareTerm_neg : poincareTerm (-γ) v k n w z g = (-1) ^ k * poincareTerm γ v k n w z g := by
  rw [poincareTerm_eq_denom, poincareTerm_eq_denom, inv_neg, neg_mul, SL_neg_smul, SL_denom_neg,
    neg_eq_neg_one_mul (denom _ _), mul_zpow, ← inv_zpow' (-1 : ℂ), inv_neg_one]
  ring1

variable {k n} in
 
 
lemma tendstoLocallyUniformly_poincareSeries (hk : 3 ≤ k) (hn : 0 ≤ n) : TendstoLocallyUniformly
    (fun s : Finset (Quotient (QuotientGroup.rightRel (cuspStabilizer G γ))) ↦
      (∑ q ∈ s, poincareTerm γ v k n w · q.out)) (poincareSeries γ v k n w ·) Filter.atTop := by
  have hk' : (2 : ℝ) < k := by
    norm_cast
  have p_sum : Summable fun q : Quotient (QuotientGroup.rightRel (cuspStabilizer G γ)) ↦
      ‖![(γ⁻¹ * (q.out : SL(2, ℤ))) 1 0, (γ⁻¹ * (q.out : SL(2, ℤ))) 1 1]‖ ^ (-k : ℝ) :=
    (summable_one_div_norm_rpow hk').comp_injective (injective_poincareBottomRow γ)
  simp only [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  rcases subset_verticalStrip_of_isCompact hK with ⟨A, B, hB, HABK⟩
  refine (tendstoUniformlyOn_tsum (hu := p_sum.mul_left <| r ⟨⟨A, B⟩, hB⟩ ^ (-k : ℝ))
    (fun q z hz ↦ (norm_poincareTerm_le γ v w z q.out hn).trans ?_)).mono HABK
  simpa only [eisSummand, norm_zpow, ← Real.rpow_intCast, Int.cast_neg] using
    summand_bound_of_mem_verticalStrip (by positivity) _ hB hz

lemma mdifferentiable_poincareTerm : MDiff fun z : ℍ ↦ poincareTerm γ v k n w z g := by
  have hdet : 0 < ((γ⁻¹ * (g : SL(2, ℤ)) : SL(2, ℤ)) : GL (Fin 2) ℝ).det.val := by
    simp
  refine MDifferentiable.mul (MDifferentiable.mul mdifferentiable_const ?_)
    (mdifferentiable_denom_zpow _ _)
  exact Complex.differentiable_exp.comp_mdifferentiable <| MDifferentiable.mul mdifferentiable_const
    (mdifferentiable_coe.comp (mdifferentiable_smul hdet))

variable {k n} in
 
 
lemma mdifferentiable_poincareSeries (hk : 3 ≤ k) (hn : 0 ≤ n) :
    MDiff (poincareSeries γ v k n w) := by
  have h : TendstoLocallyUniformlyOn
      (fun s : Finset (Quotient (QuotientGroup.rightRel (cuspStabilizer G γ))) ↦
        ↑ₕ(fun z : ℍ ↦ ∑ q ∈ s, poincareTerm γ v k n w z q.out))
      (↑ₕ(poincareSeries γ v k n w)) Filter.atTop {z : ℂ | 0 < z.im} := by
    rw [← upperHalfPlaneSet, ← range_coe, ← Set.image_univ]
    refine TendstoLocallyUniformlyOn.comp (s := ⊤) ?_ _ ?_
      (OpenPartialHomeomorph.continuousOn_symm _)
    · simp only [Set.top_eq_univ, tendstoLocallyUniformlyOn_univ]
      exact tendstoLocallyUniformly_poincareSeries γ v w hk hn
    · exact Set.mapsTo_univ _ _
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact h.differentiableOn (.of_forall fun s ↦ DifferentiableOn.fun_sum
    fun q _ ↦ UpperHalfPlane.mdifferentiable_iff.mp <|
      mdifferentiable_poincareTerm γ v k n w q.out) isOpen_upperHalfPlaneSet

end ModularForm

end

section
  

 

 

open UpperHalfPlane Matrix SpecialLinearGroup OnePoint EisensteinSeries ModularGroup Filter

open scoped MatrixGroups ComplexConjugate Manifold ModularForm Topology

namespace ModularForm

variable {G : Subgroup SL(2, ℤ)} (γ : SL(2, ℤ)) (v : G →* Circle) (k n : ℤ) (w : ℕ) (z : ℍ)
    (δ : SL(2, ℤ)) (g g₀ : G)

lemma poincareTerm_smul_mul_denom : poincareTerm γ v k n w (δ • z) g * denom δ z ^ (-k) =
    conj (v g : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (n / w) * ↑((γ⁻¹ * (g : SL(2, ℤ)) * δ) • z)) *
        denom (γ⁻¹ * (g : SL(2, ℤ)) * δ : SL(2, ℤ)) z ^ (-k) := by
  rw [poincareTerm_eq_denom, mul_smul (γ⁻¹ * (g : SL(2, ℤ))), denom_mul_SL _ (γ⁻¹ * g), mul_zpow,
    mul_assoc]

lemma conj_mul_mul : conj (v (g * g₀) : ℂ) * v g₀ = conj (v g : ℂ) := by
  rw [map_mul, Circle.coe_mul, map_mul, mul_assoc, Complex.conj_mul']
  simp

lemma poincareTerm_smul_mul_denom_of_mem :
    poincareTerm γ v k n w ((g₀ : SL(2, ℤ)) • z) g * denom (g₀ : SL(2, ℤ)) z ^ (-k) =
      v g₀ * poincareTerm γ v k n w z (g * g₀) := by
  rw [poincareTerm_smul_mul_denom, poincareTerm_eq_denom, Subgroup.coe_mul, ← mul_assoc γ⁻¹,
    ← mul_assoc (v g₀ : ℂ), ← mul_assoc (v g₀ : ℂ), mul_comm (v g₀ : ℂ), conj_mul_mul]

lemma tsum_poincareTerm_mul
    (hw : ∀ h ∈ cuspStabilizer G γ, (w : ℤ) ∣ (γ⁻¹ * (h : SL(2, ℤ)) * γ) 0 1)
    (hv : ∀ h ∈ cuspStabilizer G γ, (v h : ℂ) = ((γ⁻¹ * (h : SL(2, ℤ)) * γ) 1 1 : ℂ) ^ k) :
    ∑' q : Quotient (QuotientGroup.rightRel (cuspStabilizer G γ)),
      poincareTerm γ v k n w z (q.out * g) = poincareSeries γ v k n w z := by
  let e : Quotient (QuotientGroup.rightRel (cuspStabilizer G γ)) ≃
      Quotient (QuotientGroup.rightRel (cuspStabilizer G γ)) :=
    Quotient.congr (Equiv.mulRight g) fun a b ↦ by
      simp [QuotientGroup.rightRel_apply]
  rw [poincareSeries, ← e.tsum_eq fun q ↦ poincareTerm γ v k n w z q.out]
  exact tsum_congr fun q ↦ (poincareTerm_eq_of_rightRel γ v k n w z hw hv <|
    Quotient.exact ((congrArg e q.out_eq).trans (Quotient.out_eq (e q)).symm)).symm

 

 
lemma poincareSeries_slash (hw : ∀ h ∈ cuspStabilizer G γ, (w : ℤ) ∣ (γ⁻¹ * (h : SL(2, ℤ)) * γ) 0 1)
    (hv : ∀ h ∈ cuspStabilizer G γ, (v h : ℂ) = ((γ⁻¹ * (h : SL(2, ℤ)) * γ) 1 1 : ℂ) ^ k) :
    poincareSeries γ v k n w ∣[k] (g : SL(2, ℤ)) = (v g : ℂ) • poincareSeries γ v k n w := by
  ext z
  rw [SL_slash_apply, Pi.smul_apply, smul_eq_mul, poincareSeries, ← tsum_mul_right]
  simp_rw [poincareTerm_smul_mul_denom_of_mem]
  rw [tsum_mul_left, tsum_poincareTerm_mul γ v k n w z g hw hv]

lemma injective_poincareBottomRow_mul :
    Function.Injective fun q : Quotient (QuotientGroup.rightRel (cuspStabilizer G γ)) ↦
      ![(γ⁻¹ * (q.out : SL(2, ℤ)) * δ) 1 0, (γ⁻¹ * (q.out : SL(2, ℤ)) * δ) 1 1] := by
  intro q q' hqq
  have hrow (A : SL(2, ℤ)) (j : Fin 2) : A 1 j = (A * δ) 1 0 * δ⁻¹ 0 j + (A * δ) 1 1 * δ⁻¹ 1 j := by
    have h : (A * δ * δ⁻¹ : SL(2, ℤ)) 1 j = (A * δ) 1 0 * δ⁻¹ 0 j + (A * δ) 1 1 * δ⁻¹ 1 j := by
      rw [(A * δ).coe_mul δ⁻¹, Matrix.mul_apply, Fin.sum_univ_two]
    rwa [mul_inv_cancel_right] at h
  have h₀ : (γ⁻¹ * (q.out : SL(2, ℤ)) * δ) 1 0 = (γ⁻¹ * (q'.out : SL(2, ℤ)) * δ) 1 0 :=
    congrFun hqq 0
  have h₁ : (γ⁻¹ * (q.out : SL(2, ℤ)) * δ) 1 1 = (γ⁻¹ * (q'.out : SL(2, ℤ)) * δ) 1 1 :=
    congrFun hqq 1
  refine injective_poincareBottomRow γ ?_
  beta_reduce
  rw [hrow (γ⁻¹ * q.out) 0, hrow (γ⁻¹ * q.out) 1, hrow (γ⁻¹ * q'.out) 0, hrow (γ⁻¹ * q'.out) 1,
    h₀, h₁]

variable {k n w z} in
lemma norm_exp_mul_norm_denom_zpow_le (hk : 3 ≤ k) (hn : 0 ≤ n) (hz : z ∈ verticalStrip (1 / 2) 1) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (n / w) * ↑(δ • z))‖ * ‖denom δ z‖ ^ (-k) ≤
      (Real.exp (-(2 * Real.pi * (n / w) * z.im)) +
        z.im ^ (-(1 / 2 : ℝ)) * r ⟨⟨1 / 2, 1⟩, one_pos⟩ ^ (-(k - 1 / 2 : ℝ))) *
          ‖![δ 1 0, δ 1 1]‖ ^ (-(k - 1 / 2 : ℝ)) := by
  have hy : 0 < z.im := z.im_pos
  have hexp (u : ℍ) : ‖Complex.exp (2 * Real.pi * Complex.I * (n / w) * u)‖ =
      Real.exp (-(2 * Real.pi * (n / w) * u.im)) := by
    rw [Complex.norm_exp]
    simp
  rw [hexp]
  rcases eq_or_ne (δ 1 0) 0 with hc | hc
  · have hdet : δ 0 0 * δ 1 1 = 1 := by
      have hδ : (δ : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := δ.det_coe
      rwa [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hδ
    have hd : |(δ 1 1 : ℝ)| = 1 := by
      exact_mod_cast Int.isUnit_iff_abs_eq.mp (IsUnit.of_mul_eq_one_right _ hdet)
    have hden : ‖denom δ z‖ = 1 := by
      rw [ModularGroup.denom_apply, hc]
      simpa using hd
    have hnorm : ‖![δ 1 0, δ 1 1]‖ = 1 := by
      rw [norm_eq_max_natAbs]
      simpa [hc] using hd
    have him : (δ • z).im = z.im := by
      rw [ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq, hden]
      simp
    rw [hden, him, hnorm, (one_zpow (-k) : (1 : ℝ) ^ (-k) = 1), mul_one, Real.one_rpow, mul_one]
    exact le_add_of_nonneg_right <| mul_nonneg (Real.rpow_nonneg hy.le _)
      (Real.rpow_nonneg (r_pos _).le _)
  · have hexp1 : Real.exp (-(2 * Real.pi * (n / w) * (δ • z).im)) ≤ 1 := by
      have hδz : 0 < (δ • z).im := (δ • z).im_pos
      exact Real.exp_le_one_iff.mpr <| neg_nonpos.mpr <| by positivity
    have hyden : z.im ≤ ‖denom δ z‖ := by
      rw [ModularGroup.denom_apply]
      refine le_trans ?_ (Complex.abs_im_le_norm _)
      have h1 : (1 : ℝ) ≤ |(δ 1 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hc
      simpa [abs_of_pos hy] using le_mul_of_one_le_left hy.le h1
    have hsplit : ‖denom δ z‖ ^ (-k) =
        ‖denom δ z‖ ^ (-(1 / 2 : ℝ)) * ‖denom δ z‖ ^ (-(k - 1 / 2 : ℝ)) := by
      rw [← Real.rpow_intCast, ← Real.rpow_add (hy.trans_le hyden)]
      congr 1
      push_cast
      ring1
    have h1 : ‖denom δ z‖ ^ (-(1 / 2 : ℝ)) ≤ z.im ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hy hyden (by norm_num)
    have h2 : ‖denom δ z‖ ^ (-(k - 1 / 2 : ℝ)) ≤
        r ⟨⟨1 / 2, 1⟩, one_pos⟩ ^ (-(k - 1 / 2 : ℝ)) * ‖![δ 1 0, δ 1 1]‖ ^ (-(k - 1 / 2 : ℝ)) := by
      have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
      simpa [ModularGroup.denom_apply] using
        summand_bound_of_mem_verticalStrip (k := (k - 1 / 2 : ℝ)) (by linarith) ![δ 1 0, δ 1 1]
          one_pos hz
    rw [hsplit]
    refine (mul_le_mul hexp1 (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity)
      zero_le_one).trans ?_
    rw [one_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Real.exp_pos _).le) (by positivity)

variable {k n z} in
lemma norm_poincareSeries_slash_le (hk : 3 ≤ k) (hn : 0 ≤ n) (hz : z ∈ verticalStrip (1 / 2) 1) :
    ‖(poincareSeries γ v k n w ∣[k] δ) z‖ ≤ (Real.exp (-(2 * Real.pi * (n / w) * z.im)) +
      z.im ^ (-(1 / 2 : ℝ)) * r ⟨⟨1 / 2, 1⟩, one_pos⟩ ^ (-(k - 1 / 2 : ℝ))) *
        ∑' x : Fin 2 → ℤ, ‖x‖ ^ (-(k - 1 / 2 : ℝ)) := by
  have hk' : (2 : ℝ) < k - 1 / 2 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hB : 0 ≤ Real.exp (-(2 * Real.pi * (n / w) * z.im)) +
      z.im ^ (-(1 / 2 : ℝ)) * r ⟨⟨1 / 2, 1⟩, one_pos⟩ ^ (-(k - 1 / 2 : ℝ)) := add_nonneg (Real.exp_pos _).le <| mul_nonneg (Real.rpow_nonneg z.im_pos.le _)
      (Real.rpow_nonneg (r_pos _).le _)
  have hs : Summable fun q : Quotient (QuotientGroup.rightRel (cuspStabilizer G γ)) ↦
      ‖![(γ⁻¹ * (q.out : SL(2, ℤ)) * δ) 1 0, (γ⁻¹ * (q.out : SL(2, ℤ)) * δ) 1 1]‖ ^
        (-(k - 1 / 2 : ℝ)) :=
    (summable_one_div_norm_rpow hk').comp_injective (injective_poincareBottomRow_mul γ δ)
  have hb (q : Quotient (QuotientGroup.rightRel (cuspStabilizer G γ))) :
      ‖poincareTerm γ v k n w (δ • z) q.out * denom δ z ^ (-k)‖ ≤
        (Real.exp (-(2 * Real.pi * (n / w) * z.im)) +
          z.im ^ (-(1 / 2 : ℝ)) * r ⟨⟨1 / 2, 1⟩, one_pos⟩ ^ (-(k - 1 / 2 : ℝ))) *
            ‖![(γ⁻¹ * (q.out : SL(2, ℤ)) * δ) 1 0, (γ⁻¹ * (q.out : SL(2, ℤ)) * δ) 1 1]‖ ^
              (-(k - 1 / 2 : ℝ)) := by
    rw [poincareTerm_smul_mul_denom, norm_mul, norm_mul, Complex.norm_conj, Circle.norm_coe,
      one_mul, norm_zpow]
    exact norm_exp_mul_norm_denom_zpow_le _ hk hn hz
  have hs' : Summable fun q : Quotient (QuotientGroup.rightRel (cuspStabilizer G γ)) ↦
      ‖poincareTerm γ v k n w (δ • z) q.out * denom δ z ^ (-k)‖ :=
    (hs.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb
  rw [SL_slash_apply, poincareSeries, ← tsum_mul_right]
  refine (norm_tsum_le_tsum_norm hs').trans <| (hs'.tsum_le_tsum hb (hs.mul_left _)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (tsum_comp_le_tsum_of_inj (summable_one_div_norm_rpow hk')
    (fun _ ↦ by positivity) (injective_poincareBottomRow_mul γ δ)) hB

variable {k n w} in
 

 
lemma isZeroAtImInfty_poincareSeries_slash (hk : 3 ≤ k) (hn : 0 < n) (hw : 0 < w) :
    IsZeroAtImInfty (poincareSeries γ v k n w ∣[k] δ) := by
  have hbound (z : ℍ) (hz : 1 ≤ z.im) : ‖(poincareSeries γ v k n w ∣[k] δ) z‖ ≤
      (Real.exp (-(2 * Real.pi * (n / w) * z.im)) +
        z.im ^ (-(1 / 2 : ℝ)) * r ⟨⟨1 / 2, 1⟩, one_pos⟩ ^ (-(k - 1 / 2 : ℝ))) *
          ∑' x : Fin 2 → ℤ, ‖x‖ ^ (-(k - 1 / 2 : ℝ)) := by
    have hz' : ((T ^ (-round z.re) • z : ℍ) : ℂ) = z + ↑(-round z.re) := coe_T_zpow_smul_eq z
    have him : (T ^ (-round z.re) • z).im = z.im := by
      rw [← UpperHalfPlane.coe_im, hz']
      simp
    have hstrip : T ^ (-round z.re) • z ∈ verticalStrip (1 / 2) 1 := by
      refine ⟨?_, him ▸ hz⟩
      rw [← UpperHalfPlane.coe_re, hz']
      simpa [← sub_eq_add_neg] using abs_sub_round z.re
    have hslash : (poincareSeries γ v k n w ∣[k] δ) z =
        (poincareSeries γ v k n w ∣[k] (δ * T ^ round z.re)) (T ^ (-round z.re) • z) := by
      rw [SlashAction.slash_mul, SL_slash_apply _ (T ^ round z.re), ← mul_smul, ← zpow_add T, add_neg_cancel, zpow_zero, one_smul, ModularGroup.denom_apply]
      simp [coe_T_zpow]
    rw [hslash, ← him]
    exact norm_poincareSeries_slash_le γ v w _ hk hn.le hstrip
  have hc : 0 < 2 * Real.pi * (n / w) := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hw' : (0 : ℝ) < w := by exact_mod_cast hw
    positivity
  have hlim : Tendsto (fun t : ℝ ↦ (Real.exp (-(2 * Real.pi * (n / w) * t)) +
      t ^ (-(1 / 2 : ℝ)) * r ⟨⟨1 / 2, 1⟩, one_pos⟩ ^ (-(k - 1 / 2 : ℝ))) *
        ∑' x : Fin 2 → ℤ, ‖x‖ ^ (-(k - 1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)).add
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).mul_const _)).mul_const _
  exact squeeze_zero_norm' ((atImInfty_mem _).mpr ⟨1, hbound⟩) (hlim.comp tendsto_comap)

variable {k n w} in
 
 
lemma isZeroAt_poincareSeries (hk : 3 ≤ k) (hn : 0 < n) (hw : 0 < w) {c : OnePoint ℝ}
    (hc : IsCusp c (G.map (mapGL ℝ))) : c.IsZeroAt (poincareSeries γ v k n w) k :=
  (isZeroAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))).mpr fun δ _ ↦
    isZeroAtImInfty_poincareSeries_slash γ v δ hk hn hw

variable {k n w} in
 

 
lemma poincareSeries_mem_multiplierCuspSpace (hk : 3 ≤ k) (hn : 0 < n) (hw₀ : 0 < w)
    (hw : ∀ h ∈ cuspStabilizer G γ, (w : ℤ) ∣ (γ⁻¹ * (h : SL(2, ℤ)) * γ) 0 1)
    (hv : ∀ h ∈ cuspStabilizer G γ, (v h : ℂ) = ((γ⁻¹ * (h : SL(2, ℤ)) * γ) 1 1 : ℂ) ^ k) :
    poincareSeries γ v k n w ∈ multiplierCuspSpace k (multiplierMapGL v) := by
  refine ⟨⟨mdifferentiable_poincareSeries γ v w hk hn.le, fun g' ↦ ?_,
    fun hc g hg ↦ (isZeroAt_poincareSeries γ v hk hn hw₀ hc g hg).boundedAtFilter⟩,
      fun hc ↦ isZeroAt_poincareSeries γ v hk hn hw₀ hc⟩
  rcases g' with ⟨_, g, hg, rfl⟩
  rw [multiplierMapGL_apply_mapGL v ⟨g, hg⟩]
  exact poincareSeries_slash γ v k n w ⟨g, hg⟩ hw hv

variable {k n w} in
 

 
noncomputable def poincareCuspForm (hk : 3 ≤ k) (hn : 0 < n) (hw₀ : 0 < w)
    (hw : ∀ h ∈ cuspStabilizer G γ, (w : ℤ) ∣ (γ⁻¹ * (h : SL(2, ℤ)) * γ) 0 1)
    (hv : ∀ h ∈ cuspStabilizer G γ, ((γ⁻¹ * (h : SL(2, ℤ)) * γ) 1 1 : ℂ) ^ k = 1) :
    CuspForm (G.map (mapGL ℝ)) k :=
  haveI hP : poincareSeries γ 1 k n w ∈ multiplierCuspSpace k (multiplierMapGL (1 : G →* Circle)) :=
    poincareSeries_mem_multiplierCuspSpace γ 1 hk hn hw₀ hw fun h hh ↦ (hv h hh).symm ▸ rfl
  { toFun := poincareSeries γ 1 k n w
    slash_action_eq' := fun g hg ↦ by simpa [multiplierMapGL] using hP.1.2.1 ⟨g, hg⟩
    holo' := hP.1.1
    zero_at_cusps' := hP.2 }

end ModularForm

end
end

/- Source module R11OrthoClassical

-/
section
open Complex Matrix Set MeasureTheory UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm Pointwise
namespace Goldbach.Dyadic2k.HighModulus.R10Petersson
open BilateralLocal.Petersson
noncomputable section

 

 
theorem fourier_eq_cuspPhase (m : ℤ) (x : ℝ) : fourier m (x : UnitAddCircle) = cuspPhase m x := by
  rw [fourier_coe_apply, cuspPhase]
  congr 1
  push_cast
  ring
def peterssonSeedProfile (m : ℤ) (y : ℝ) : ℂ :=
  Complex.exp (-((2 * Real.pi * (m : ℝ) * y : ℝ) : ℂ))

  
def peterssonHolomorphicSeed (m : ℤ) (z : ℍ) : ℂ :=
  cuspPoincareSeed m (peterssonSeedProfile m) z

theorem peterssonHolomorphicSeed_eq_exp (m : ℤ) (z : ℍ) :
    peterssonHolomorphicSeed m z =
      Complex.exp (2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I * (z : ℂ)) := by
  rw [peterssonHolomorphicSeed, cuspPoincareSeed, fourier_eq_cuspPhase, peterssonSeedProfile, cuspPhase,
    ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

def peterssonSL (g : SL(2, ℤ)) : GL (Fin 2) ℝ :=
  oldform_realGL g.val (g.property.symm ▸ one_ne_zero)

theorem peterssonSL_det (g : SL(2, ℤ)) : (peterssonSL g).val.det = 1 := by
  change ((Int.castRingHom ℝ).mapMatrix g.val).det = 1
  rw [← RingHom.map_det, g.property, map_one]

theorem peterssonPositiveSlash_mul (k : ℕ) {A B : GL (Fin 2) ℝ}
    (hA : 0 < A.val.det) (hB : 0 < B.val.det) (f : ℍ → ℂ) (z : ℍ) :
    peterssonPositiveSlash k B (peterssonPositiveSlash k A f) z =
      peterssonPositiveSlash k (A * B) f z := by
  unfold peterssonPositiveSlash
  have hDet : (A * B).val.det = A.val.det * B.val.det := Matrix.det_mul _ _
  have hB' : 0 < (B.det : ℝ) := hB
  rw [hDet, Real.sqrt_mul hA.le, Complex.ofReal_mul,
    UpperHalfPlane.denom_cocycle_σ, UpperHalfPlane.σ, ite_eq_left hB', ContinuousAlgEquiv.refl_apply,
    mul_smul, ← div_mul_div_comm, mul_pow]
  ring

theorem peterssonPositiveSlash_SL (k : ℕ) (g : SL(2, ℤ)) (f : ℍ → ℂ) (z : ℍ) :
    peterssonPositiveSlash k (peterssonSL g) f z =
      (((g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ)) ^ k)⁻¹ * f (g • z) := by
  unfold peterssonPositiveSlash
  rw [peterssonSL_det, Real.sqrt_one, Complex.ofReal_one, one_div, inv_pow]
  change ((UpperHalfPlane.denom (peterssonSL g) z) ^ k)⁻¹ * f (oldform_realGL g.val _ • z) = _
  rw [oldform_realGL_SL]
  rfl

set_option maxHeartbeats 900000 in
theorem peterssonHolomorphicSeed_SL_eq_of_same_bottom_row (k : ℕ) (m : ℤ) (g h : SL(2, ℤ))
    (h₀ : g 1 0 = h 1 0) (h₁ : g 1 1 = h 1 1) (z : ℍ) :
    peterssonPositiveSlash k (peterssonSL g) (peterssonHolomorphicSeed m) z =
      peterssonPositiveSlash k (peterssonSL h) (peterssonHolomorphicSeed m) z := by
  rw [peterssonPositiveSlash_SL, peterssonPositiveSlash_SL, h₀, h₁]
  have hSeed := cuspPoincareSeed_eq_of_same_bottom_row g h h₀ h₁ m
    (fun y => Complex.exp (-((2 * Real.pi * (m : ℝ) * y : ℝ) : ℂ))) z
  change peterssonHolomorphicSeed m (g • z) = peterssonHolomorphicSeed m (h • z) at hSeed
  rw [hSeed]

  
theorem peterssonHolomorphicSeed_SL_congr_bottom (k : ℕ) (m : ℤ) (g h : SL(2, ℤ))
    (h₀ : g 1 0 = h 1 0) (h₁ : g 1 1 = h 1 1) (z : ℍ) :
    peterssonPositiveSlash k (peterssonSL g) (peterssonHolomorphicSeed m) z =
      peterssonPositiveSlash k (peterssonSL h) (peterssonHolomorphicSeed m) z :=
  peterssonHolomorphicSeed_SL_eq_of_same_bottom_row k m g h h₀ h₁ z

theorem peterssonHolomorphicSeed_SL_neg {k : ℕ} (hk : Even k) (m : ℤ) (g : SL(2, ℤ)) (z : ℍ) :
    peterssonPositiveSlash k (peterssonSL (-g)) (peterssonHolomorphicSeed m) z =
      peterssonPositiveSlash k (peterssonSL g) (peterssonHolomorphicSeed m) z := by
  rw [peterssonPositiveSlash_SL, peterssonPositiveSlash_SL]
  have hSeed : peterssonHolomorphicSeed m ((-g) • z) = peterssonHolomorphicSeed m (g • z) :=
    cuspPoincareSeed_neg_SL g m _ z
  rw [hSeed]
  have hD : ((-g) 1 0 : ℂ) * (z : ℂ) + ((-g) 1 1 : ℂ) =
      -((g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ)) := by
    change ((-(g 1 0) : ℤ) : ℂ) * (z : ℂ) + ((-(g 1 1) : ℤ) : ℂ) = _
    push_cast
    ring
  rw [hD, hk.neg_pow]

 
 
def peterssonPoincareSeries (N k : ℕ) (m : ℤ) (z : ℍ) : ℂ :=
  ∑' p : EisensteinOrientedPrimitiveRow N,
    peterssonPositiveSlash k (peterssonSL (orientedPrimitiveRowRepresentative N p).val)
      (peterssonHolomorphicSeed m) z

theorem peterssonGamma0_stabilizer_mem_iff (N : ℕ) (g : CongruenceSubgroup.Gamma0 N) :
    g ∈ ModularForm.cuspStabilizer (CongruenceSubgroup.Gamma0 N) (1 : SL(2, ℤ)) ↔
      gamma0PermHom N g ∈ gamma0Infinity N := by
  rw [ModularForm.mem_cuspStabilizer_iff, gamma0Infinity_mem_iff_lower_left_zero, inv_one, one_mul, mul_one]

private theorem peterssonGamma0_rightRel_iff (N : ℕ) (g h : CongruenceSubgroup.Gamma0 N) :
    QuotientGroup.rightRel (ModularForm.cuspStabilizer (CongruenceSubgroup.Gamma0 N) (1 : SL(2, ℤ))) g h ↔
      QuotientGroup.rightRel (gamma0Infinity N) (gamma0PermHom N g) (gamma0PermHom N h) := by
  rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply, ← map_inv, ← map_mul]
  exact peterssonGamma0_stabilizer_mem_iff N (h * g⁻¹)

abbrev PeterssonInfinityQuotient (N : ℕ) :=
  Quotient (QuotientGroup.rightRel (ModularForm.cuspStabilizer (CongruenceSubgroup.Gamma0 N) (1 : SL(2, ℤ))))

private def peterssonInfinityQuotientMap (N : ℕ) :
    PeterssonInfinityQuotient N → Quotient (QuotientGroup.rightRel (gamma0Infinity N)) :=
  Quotient.lift (fun g => Quotient.mk _ (gamma0PermHom N g))
    (fun g h hr => Quotient.sound ((peterssonGamma0_rightRel_iff N g h).mp hr))

private theorem peterssonInfinityQuotientMap_bijective (N : ℕ) :
    Function.Bijective (peterssonInfinityQuotientMap N) := by
  constructor
  · intro q q'
    refine Quotient.inductionOn₂ q q' (fun g h heq => ?_)
    exact Quotient.sound ((peterssonGamma0_rightRel_iff N g h).mpr (Quotient.exact heq))
  · intro q
    refine Quotient.inductionOn q (fun g => ?_)
    obtain ⟨h, rfl⟩ := gamma0PermHom_surjective N g
    exact ⟨Quotient.mk _ h, rfl⟩

private def peterssonInfinityQuotientEquiv (N : ℕ) :
    PeterssonInfinityQuotient N ≃ Quotient (QuotientGroup.rightRel (gamma0Infinity N)) :=
  Equiv.ofBijective (peterssonInfinityQuotientMap N) (peterssonInfinityQuotientMap_bijective N)

def peterssonOrientedInfinityEquiv (N : ℕ) :
    EisensteinOrientedPrimitiveRow N ≃ PeterssonInfinityQuotient N :=
  ((orientedPrimitiveRowOptionEquiv N).symm.trans (normalizedCuspClassEquiv N)).trans
    (peterssonInfinityQuotientEquiv N).symm

theorem peterssonOrientedInfinityEquiv_apply (N : ℕ) (p : EisensteinOrientedPrimitiveRow N) :
    peterssonOrientedInfinityEquiv N p = Quotient.mk _ (orientedPrimitiveRowRepresentative N p) := by
  apply (peterssonInfinityQuotientEquiv N).injective
  simp only [peterssonOrientedInfinityEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

theorem peterssonGamma0_stabilizer_weight {N k : ℕ} (hk : Even k) (g : CongruenceSubgroup.Gamma0 N)
    (hg : g ∈ ModularForm.cuspStabilizer (CongruenceSubgroup.Gamma0 N) (1 : SL(2, ℤ))) :
    (((1 : SL(2, ℤ))⁻¹ * g.val * 1) 1 1 : ℂ) ^ (k : ℤ) = 1 := by
  have hc := (gamma0Infinity_mem_iff_lower_left_zero N g).mp ((peterssonGamma0_stabilizer_mem_iff N g).mp hg)
  have hDet := g.val.property
  rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hDet
  have hDvd : g.val 1 1 ∣ (1 : ℤ) := ⟨g.val 0 0, by simpa only [mul_comm] using hDet.symm⟩
  have hUnit : IsUnit (g.val 1 1) := isUnit_iff_dvd_one.mpr hDvd
  have hAbs : |g.val 1 1| = 1 := Int.isUnit_iff_abs_eq.mp hUnit
  simp only [inv_one, one_mul, mul_one, zpow_natCast]
  by_cases h : 0 ≤ g.val 1 1
  · rw [abs_of_nonneg h] at hAbs
    rw [hAbs, Int.cast_one, one_pow]
  · rw [abs_of_neg (lt_of_not_ge h), neg_eq_iff_eq_neg] at hAbs
    rw [hAbs, Int.cast_neg, Int.cast_one, hk.neg_one_pow]

private theorem peterssonGamma0_term (N k : ℕ) (m : ℤ) (z : ℍ) (g : CongruenceSubgroup.Gamma0 N) :
    ModularForm.poincareTerm (1 : SL(2, ℤ)) (1 : CongruenceSubgroup.Gamma0 N →* Circle) (k : ℤ) m 1 z g =
      peterssonPositiveSlash k (peterssonSL g.val) (peterssonHolomorphicSeed m) z := by
  rw [ModularForm.poincareTerm_eq_denom, peterssonPositiveSlash_SL, peterssonHolomorphicSeed_eq_exp]
  simp only [MonoidHom.one_apply, Circle.coe_one, map_one, one_mul, inv_one, Nat.cast_one,
    div_one, dyadicClosureGlobalZpowNeg, zpow_natCast, ModularGroup.denom_apply]
  rw [mul_comm]
  congr 2
  ring

set_option maxHeartbeats 1000000 in
 
 
theorem peterssonPoincareSeries_eq_classical (N k : ℕ) (hk : Even k) (m : ℤ) (z : ℍ) :
    peterssonPoincareSeries N k m z =
      ModularForm.poincareSeries (1 : SL(2, ℤ)) (1 : CongruenceSubgroup.Gamma0 N →* Circle) (k : ℤ) m 1 z := by
  let e := peterssonOrientedInfinityEquiv N
  let σ (q : PeterssonInfinityQuotient N) := orientedPrimitiveRowRepresentative N (e.symm q)
  have hσ (q : PeterssonInfinityQuotient N) : Quotient.mk _ (σ q) = q := by
    rw [← peterssonOrientedInfinityEquiv_apply]
    exact e.apply_symm_apply q
  have h := ModularForm.poincareSeries_eq_tsum_of_section (1 : SL(2, ℤ))
    (1 : CongruenceSubgroup.Gamma0 N →* Circle) (k : ℤ) m 1 z
    (fun g _ => one_dvd _) (fun g hg => by simp only [MonoidHom.one_apply, Circle.coe_one]; exact
      (peterssonGamma0_stabilizer_weight hk g hg).symm) σ hσ
  rw [h, ← e.tsum_eq]
  unfold peterssonPoincareSeries
  apply tsum_congr
  intro p
  simpa only [σ, Equiv.symm_apply_apply] using
    (peterssonGamma0_term N k m z (orientedPrimitiveRowRepresentative N p)).symm

  
def peterssonClassicalCuspForm (N : ℕ) {k : ℕ} (hk₀ : 3 ≤ k) (hk : Even k) {m : ℤ} (hm : 0 < m) :
    CuspForm ((CongruenceSubgroup.Gamma0 N).map (SpecialLinearGroup.mapGL ℝ)) (k : ℤ) :=
  ModularForm.poincareCuspForm (γ := (1 : SL(2, ℤ))) (by exact_mod_cast hk₀) hm
    (by decide : 0 < (1 : ℕ)) (fun _ _ => one_dvd _) (peterssonGamma0_stabilizer_weight hk)

theorem peterssonClassicalCuspForm_apply (N : ℕ) {k : ℕ} (hk₀ : 3 ≤ k) (hk : Even k)
    {m : ℤ} (hm : 0 < m) (z : ℍ) :
    peterssonClassicalCuspForm N hk₀ hk hm z = peterssonPoincareSeries N k m z :=
  (peterssonPoincareSeries_eq_classical N k hk m z).symm

theorem summable_norm_peterssonPoincareRows_infinity {N l : ℕ} (hl : 2 ≤ l) {m : ℤ} (hm : 0 < m)
    (z : ℍ) : Summable (fun p : EisensteinOrientedPrimitiveRow N =>
      ‖peterssonPositiveSlash (2 * l) (peterssonSL (orientedPrimitiveRowRepresentative N p).val)
        (peterssonHolomorphicSeed m) z‖) := by
  have hk : Even (2*l) := ⟨l, by omega⟩
  have h := ModularForm.summable_norm_poincareTerm (1 : SL(2, ℤ))
    (1 : CongruenceSubgroup.Gamma0 N →* Circle) 1 z
    (show 3 ≤ (↑(2*l:ℕ):ℤ) by omega) hm.le
  refine (h.comp_injective (peterssonOrientedInfinityEquiv N).injective).congr fun p => ?_
  change ‖ModularForm.poincareTerm (1 : SL(2, ℤ)) _ _ _ _ _ (peterssonOrientedInfinityEquiv N p).out‖ = _
  rw [← peterssonGamma0_term]
  apply congrArg norm
  symm
  apply ModularForm.poincareTerm_eq_of_rightRel
  · exact fun _ _ => one_dvd _
  · intro g hg
    simp only [MonoidHom.one_apply, Circle.coe_one]
    exact (peterssonGamma0_stabilizer_weight hk g hg).symm
  · exact Quotient.exact ((Quotient.out_eq _).trans (peterssonOrientedInfinityEquiv_apply N p))

theorem summable_norm_peterssonPoincareRows {N l : ℕ} (hl : 2 ≤ l) {m : ℤ} (hm : 0 < m)
    (z : ℍ) {W : GL (Fin 2) ℝ} (hW : 0 < W.val.det) :
    Summable (fun p : EisensteinOrientedPrimitiveRow N =>
      ‖peterssonPositiveSlash (2 * l) (peterssonSL (orientedPrimitiveRowRepresentative N p).val * W)
        (peterssonHolomorphicSeed m) z‖) := by
  let C : ℂ := ((Real.sqrt W.val.det : ℂ) / UpperHalfPlane.denom W z) ^ (2*l)
  refine ((summable_norm_peterssonPoincareRows_infinity (N:=N) hl hm (W • z)).mul_left ‖C‖).congr ?_
  intro p
  rw [← peterssonPositiveSlash_mul _ (by rw [peterssonSL_det]; exact one_pos) hW, ← norm_mul]
  rfl

end
end Goldbach.Dyadic2k.HighModulus.R10Petersson
end

/- Source module R11OrthoStrip

-/
section
open Complex Matrix Set MeasureTheory UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm Pointwise
namespace Goldbach.Dyadic2k.HighModulus.R10Petersson
open BilateralLocal.Petersson
noncomputable section

 
 
open Filter
open scoped ENNReal Topology
def peterssonWeightTwoRegularizedSeed (ε : ℝ) (m : ℤ) (z : ℍ) : ℂ :=
  ((z.im ^ ε : ℝ) : ℂ) * peterssonHolomorphicSeed m z

def peterssonWeightTwoRegularizedSeries (N : ℕ) (m : ℤ) (ε : ℝ) (z : ℍ) : ℂ :=
  ∑' p : EisensteinOrientedPrimitiveRow N,
    peterssonPositiveSlash 2 (peterssonSL (orientedPrimitiveRowRepresentative N p).val)
      (peterssonWeightTwoRegularizedSeed ε m) z

abbrev peterssonLevelStabilizer (N : ℕ) :=
  ModularForm.cuspStabilizer (CongruenceSubgroup.Gamma0 N) (1 : SL(2, ℤ))
theorem peterssonWeightTwo_seed_norm (ε : ℝ) (m : ℤ) (z : ℍ) :
    ‖peterssonWeightTwoRegularizedSeed ε m z‖ = z.im ^ ε * Real.exp (-(2 * Real.pi * (m : ℝ) * z.im)) := by
  rw [peterssonWeightTwoRegularizedSeed, peterssonHolomorphicSeed_eq_exp, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg z.im_pos.le _), Complex.norm_exp]
  congr 2
  simp [Complex.mul_re, Complex.mul_im]

private theorem upperCoordinates_peterssonStrip :
    upperCoordinates '' cuspStrip = Ico 0 1 ×ˢ Ioi (0 : ℝ) := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, z.im_pos⟩
  · rintro ⟨hx, hy⟩
    exact ⟨horocyclePoint p.1 p.2 hy, hx, Prod.ext rfl rfl⟩

set_option maxHeartbeats 1400000 in

theorem strip_integrable {N k : ℕ} [NeZero N] (f : PeterssonCuspSpace N k)
    {m : ℤ} (hm : 0 < m) {ε : ℝ} (hε : 1 < ε + k/2) :
    IntegrableOn (petersson (k:ℤ) (peterssonWeightTwoRegularizedSeed ε m) f) cuspStrip volume := by
  let Φ := petersson (k:ℤ) (peterssonWeightTwoRegularizedSeed ε m) f
  have hSeed : Continuous (peterssonWeightTwoRegularizedSeed ε m) := by
    unfold peterssonWeightTwoRegularizedSeed
    have hR : Continuous (fun z : ℍ => z.im ^ ε) := continuous_im.rpow_const fun z => Or.inl z.im_pos.ne'
    apply (Complex.continuous_ofReal.comp hR).mul
    show Continuous (fun z : ℍ => peterssonHolomorphicSeed m z)
    simp_rw [peterssonHolomorphicSeed_eq_exp]
    fun_prop
  have hΦ : Continuous Φ := petersson_continuous (k:ℤ) hSeed (ModularFormClass.continuous f)
  obtain ⟨C, hC⟩ := CuspFormClass.exists_bound f

  have hC' (z : ℍ) : ‖f z‖ ≤ C / z.im ^ ((k:ℝ)/2) := by
    simpa only [Int.cast_natCast] using hC z
  let a := 2 * Real.pi * (m : ℝ)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have ha : 0 < a := by unfold a; positivity
  let Y (y : ℝ) := C * (y ^ (ε + k/2 - 2) * Real.exp (-(a * y)))
  have hY : IntegrableOn Y (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := ε + k/2 - 2) (p := 1) (b := a)
      (by linarith) (by norm_num) ha
    change Integrable _ (volume.restrict (Ioi (0 : ℝ)))
    simpa only [Y, Real.rpow_one, neg_mul] using h.const_mul C
  have hBound (z : ℍ) : (z.im ^ 2)⁻¹ * ‖Φ z‖ ≤ Y z.im := by
    let t := z.im
    have ht : 0 < t := z.im_pos
    unfold Φ petersson
    simp only [zpow_natCast, norm_mul, norm_pow, Complex.norm_conj, peterssonWeightTwo_seed_norm, Complex.norm_real,
      Real.norm_of_nonneg z.im_pos.le]

    change (t ^ 2)⁻¹ * (t ^ ε * Real.exp (-(a * t)) * ‖f z‖ * t ^ k) ≤ Y t
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hC' z) (by positivity)) (by positivity : 0 ≤ t^k))
      (by positivity : 0 ≤ (t^2)⁻¹)).trans (le_of_eq ?_)
    unfold Y
    change (t ^ 2)⁻¹ * (t ^ ε * _ * (C / t ^ ((k:ℝ)/2)) * t ^ k) = _
    rw [show ε+(k:ℝ)/2-2=ε+k-(k:ℝ)/2-2 by ring, Real.rpow_sub ht,
      Real.rpow_sub ht,Real.rpow_add ht, Real.rpow_natCast,Real.rpow_two]
    ring
  refine ⟨hΦ.aestronglyMeasurable, ?_⟩
  change (∫⁻ z in cuspStrip, ‖Φ z‖ₑ) < ∞
  simp_rw [← ofReal_norm]
  have hM : Measurable (fun z => ENNReal.ofReal ‖Φ z‖) := ENNReal.measurable_ofReal.comp hΦ.norm.measurable
  have hD : MeasurableSet cuspStrip := UpperHalfPlane.continuous_re.measurable measurableSet_Ico
  rw [hyperbolic_setLIntegral_coordinates hD _ hM, upperCoordinates_peterssonStrip,
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hMP : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ 2)⁻¹ *
      ENNReal.ofReal ‖Φ (upperFromCoordinates p)‖) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul (hM.comp measurable_upperFromCoordinates)
  rw [lintegral_prod_symm' _ hMP]
  refine lt_of_le_of_lt ?_ (hY.hasFiniteIntegral)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hy
  have hy₀ : 0 < y := hy
  calc
    _ ≤ ∫⁻ x in Ico (0 : ℝ) 1, ENNReal.ofReal (Y y) := by
      apply lintegral_mono
      intro x
      change ENNReal.ofReal (y ^ 2)⁻¹ * ENNReal.ofReal ‖Φ (upperFromCoordinates (x, y))‖ ≤ ENNReal.ofReal (Y y)
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (y ^ 2)⁻¹)]
      apply ENNReal.ofReal_le_ofReal
      have hZ : upperFromCoordinates (x, y) = horocyclePoint x y hy₀ :=
        UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨x, y⟩) hy₀
      have hH : (upperFromCoordinates (x, y)).im = y := by rw [hZ]; rfl
      simpa only [hH] using hBound (upperFromCoordinates (x, y))
    _ ≤ ‖Y y‖ₑ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico]
      simp only [sub_zero, ENNReal.ofReal_one, mul_one, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)

private theorem conj_peterssonHolomorphicSeed_eq (m : ℤ) (z : ℍ) :
    conj (peterssonHolomorphicSeed m z) = (Real.exp (-(2 * Real.pi * (m : ℝ) * z.im)) : ℂ) *
      cuspPhase (-m) z.re := by
  rw [peterssonHolomorphicSeed_eq_exp, cuspPhase, ← Complex.exp_conj,
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

private theorem peterssonWeightTwo_height_factors (a ε y : ℝ) (hy : 0 < y) (J : ℂ) :
    (y ^ 2)⁻¹ • ((↑(y ^ ε * Real.exp (-(a * y)) * y ^ 2) : ℂ) * J) =
      (↑(y ^ ε * Real.exp (-(2 * a * y))) : ℂ) * ((Real.exp (a * y) : ℂ) * J) := by
  have hExp : Complex.exp (-((a : ℂ) * (y : ℂ))) =
      Complex.exp (-(2 * (a : ℂ) * (y : ℂ))) * Complex.exp ((a : ℂ) * (y : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [Complex.real_smul]
  push_cast
  rw [hExp]
  field_simp [Complex.ofReal_ne_zero.mpr hy.ne']

private theorem peterssonWeightTwo_density_horocycle (f : ℍ → ℂ) (m : ℤ) (ε x : ℝ) {y : ℝ} (hy : 0 < y) :
    petersson 2 (peterssonWeightTwoRegularizedSeed ε m) f (horocyclePoint x y hy) =
      (↑(y ^ ε * Real.exp (-(2 * Real.pi * (m : ℝ) * y)) * y ^ 2) : ℂ) *
        (f (horocyclePoint x y hy) * cuspPhase (-m) x) := by
  unfold petersson peterssonWeightTwoRegularizedSeed
  rw [map_mul, Complex.conj_ofReal, conj_peterssonHolomorphicSeed_eq]
  change ((↑(y ^ ε) : ℂ) * ((Real.exp (-(2 * Real.pi * (m : ℝ) * y)) : ℂ) * cuspPhase (-m) x)) *
      f (horocyclePoint x y hy) * (y : ℂ) ^ (2 : ℤ) = _
  push_cast
  rw [zpow_ofNat]
  ring

set_option maxHeartbeats 1400000 in
theorem strip_eval {N k : ℕ} [NeZero N] (f : PeterssonCuspSpace N k)
    {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 1 < ε + k/2) :
    (∫ z in cuspStrip, petersson (k:ℤ) (peterssonWeightTwoRegularizedSeed ε (m : ℤ)) f z) =
      ((Real.Gamma (ε+k-1) / (4 * Real.pi * (m : ℝ)) ^ (ε+k-1:ℝ) : ℝ) : ℂ) * peterssonInfinityCoefficient f m := by
  let Φ := petersson (k:ℤ) (peterssonWeightTwoRegularizedSeed ε (m : ℤ)) f
  let E := ε + k - 1 - 1
  have hE (y : ℝ) (hy : 0 < y) : y^ε * y^k = y^E * y^2 := by
    rw [← Real.rpow_natCast,← Real.rpow_add hy,← Real.rpow_two,← Real.rpow_add hy]
    congr 1
    unfold E
    ring
  let a := 2 * Real.pi * (m : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have hInt : IntegrableOn Φ cuspStrip volume := strip_integrable f (by exact_mod_cast hm) hε
  rw [cuspStrip_setIntegral Φ hInt]
  have hH (y : ℝ) (hy : 0 < y) :
      (y ^ 2)⁻¹ • (∫ x in Ico (0 : ℝ) 1, Φ (upperFromCoordinates (x, y))) =
        ((y ^ E * Real.exp (-(4 * Real.pi * (m : ℝ) * y)) : ℝ) : ℂ) * peterssonInfinityCoefficient f m := by
    let A := ((y ^ E * Real.exp (-(a * y)) * y ^ 2 : ℝ) : ℂ)
    let J := ∫ x in Ico (0 : ℝ) 1, f (horocyclePoint x y hy) * cuspPhase (-(m : ℤ)) x
    have hΦ (x : ℝ) : Φ (upperFromCoordinates (x, y)) =
        A * (f (horocyclePoint x y hy) * cuspPhase (-(m : ℤ)) x) := by
      rw [show upperFromCoordinates (x, y) = horocyclePoint x y hy from
        UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨x, y⟩) hy]
      unfold Φ A petersson peterssonWeightTwoRegularizedSeed
      rw [map_mul, Complex.conj_ofReal,conj_peterssonHolomorphicSeed_eq,zpow_natCast]
      change ((↑(y ^ ε) : ℂ) * ((Real.exp (-(2 * Real.pi * ((m:ℤ) : ℝ) * y)) : ℂ) *
        cuspPhase (-(m:ℤ)) x)) * f (horocyclePoint x y hy) * (y : ℂ) ^ k = _
      rw [Int.cast_natCast,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_pow]
      have hcast := congrArg (fun t : ℝ => (t:ℂ)) (hE y hy)
      simp only [Complex.ofReal_mul,Complex.ofReal_pow] at hcast
      unfold a
      linear_combination ((Real.exp (-(2 * Real.pi * (m:ℝ) * y)) : ℂ) *
        cuspPhase (-(m:ℤ)) x * f (horocyclePoint x y hy)) * hcast
    have hLine : (∫ x in Ico (0 : ℝ) 1, Φ (upperFromCoordinates (x, y))) = A * J := by
      rw [show (fun x => Φ (upperFromCoordinates (x, y))) =
        (fun x => A * (f (horocyclePoint x y hy) * cuspPhase (-(m : ℤ)) x)) from funext hΦ, integral_const_mul]
    rw [hLine, peterssonInfinityCoefficient_eq_integral f m hy]
    unfold A
    rw [peterssonWeightTwo_height_factors a E y hy J]
    rw [show 2 * a * y = 4 * Real.pi * (m : ℝ) * y by unfold a; ring]
  calc
    _ = ∫ y in Ioi (0 : ℝ), ((y ^ E * Real.exp (-(4 * Real.pi * (m : ℝ) * y)) : ℝ) : ℂ) *
        peterssonInfinityCoefficient f m := setIntegral_congr_fun measurableSet_Ioi fun y hy => hH y hy
    _ = _ := by
      rw [integral_mul_const, integral_complex_ofReal]
      have hA : 0 < 4 * Real.pi * (m : ℝ) := by positivity
      have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := ε+k-1) (r := 4 * Real.pi * (m : ℝ))
        (by linarith [Nat.cast_nonneg (α:=ℝ) k]) hA
      unfold E
      rw [h, one_div, Real.inv_rpow hA.le, div_eq_mul_inv,
        mul_comm (((4 * Real.pi * (m : ℝ)) ^ (ε+k-1))⁻¹) (Real.Gamma (ε+k-1))]

end
end Goldbach.Dyadic2k.HighModulus.R10Petersson
end

/- Source module R11OrthoUnfold

-/
section
open Complex Matrix Set MeasureTheory UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm Pointwise
namespace Goldbach.Dyadic2k.HighModulus.R10Petersson
open BilateralLocal.Petersson
noncomputable section

 
 
open Filter

def regSeries (N k : ℕ) (m : ℤ) (ε : ℝ) (z : ℍ) : ℂ :=
  ∑' p : EisensteinOrientedPrimitiveRow N,
    peterssonPositiveSlash k (peterssonSL (orientedPrimitiveRowRepresentative N p).val)
      (peterssonWeightTwoRegularizedSeed ε m) z

theorem gamma0Infinity_isFundamentalDomain (N : ℕ) :
    IsFundamentalDomain (gamma0Infinity N) cuspStrip volume := by
  exact IsFundamentalDomain.mk' cuspStrip_measurable.nullMeasurableSet (unique_translate N)

theorem positive_eq_slash (k : ℕ) {A : GL (Fin 2) ℝ} (ha : 0 < A.det.val) (f : ℍ → ℂ) :
    peterssonPositiveSlash k A f = r9Slash k A f := by
  funext z
  rw [r9_slash_apply k ha,peterssonPositiveSlash,div_pow,div_eq_mul_inv,
    dyadicClosureGlobalZpowNeg,zpow_natCast]
  change (((Real.sqrt A.val.det:ℂ)^k) * _)*_ = _*((Real.sqrt A.val.det:ℂ)^k)*_
  ring

theorem peterssonSL_eq_mapGL (g : SL(2,ℤ)) :
    peterssonSL g = SpecialLinearGroup.mapGL ℝ g := by
  ext i j
  rfl

theorem seed_translate {N k : ℕ} (f : PeterssonCuspSpace N k)
    (g : CongruenceSubgroup.Gamma0 N) (m : ℤ) (ε : ℝ) (z : ℍ) :
    petersson (k:ℤ) (peterssonPositiveSlash k (peterssonSL g.val) (peterssonWeightTwoRegularizedSeed ε m)) f z =
      petersson (k:ℤ) (peterssonWeightTwoRegularizedSeed ε m) f (g.val • z) := by
  have hp : 0 < (peterssonSL g.val).det.val :=
    show 0 < (peterssonSL g.val).val.det from by rw [peterssonSL_det];exact one_pos
  have h := r9_petersson k hp (peterssonWeightTwoRegularizedSeed ε m) f z
  rw [positive_eq_slash _ hp, peterssonSL_eq_mapGL]
  rw [peterssonSL_eq_mapGL,r9_slash_level f g.property] at h
  exact h

theorem seed_stabilizer {k : ℕ} (hk : Even k) (N : ℕ) (ε : ℝ) (m : ℤ)
    (g : peterssonLevelStabilizer N) (z : ℍ) :
    peterssonPositiveSlash k (peterssonSL g.val.val) (peterssonWeightTwoRegularizedSeed ε m) z =
      peterssonWeightTwoRegularizedSeed ε m z := by
  have hg := (peterssonGamma0_stabilizer_mem_iff N g.val).mp g.property
  have hC := (gamma0Infinity_mem_iff_lower_left_zero N g.val).mp hg
  have hP := peterssonGamma0_stabilizer_weight hk g.val g.property
  simp only [inv_one, one_mul, mul_one] at hP
  have hP' : ((g.val.val 1 1 : ℤ) : ℂ) ^ k = 1 := by
    simpa only [zpow_natCast] using hP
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

set_option maxHeartbeats 1750000 in
theorem reg_unfold {N k : ℕ} [NeZero N] (hk : Even k)
    (f : PeterssonCuspSpace N k) {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 1 < ε + k/2)
    {D : Set ℍ} (hD : IsFundamentalDomain (Gamma0Perm N) D volume) :
    IntegrableOn (petersson (k:ℤ) (regSeries N k (m : ℤ) ε) f) D ∧
    (∫ z in D, petersson (k:ℤ) (regSeries N k (m : ℤ) ε) f z) =
      ((Real.Gamma (ε+k-1) / (4 * Real.pi * (m : ℝ)) ^ (ε+k-1:ℝ) : ℝ) : ℂ) * peterssonInfinityCoefficient f m := by
  let φ := petersson (k:ℤ) (peterssonWeightTwoRegularizedSeed ε (m : ℤ)) f
  let G := gamma0Infinity N
  let Q := Quotient (QuotientGroup.rightRel G)
  let rp := rightCosetRep G
  have hφ (g : G) (z : ℍ) : φ (g • z) = φ z := by
    obtain ⟨a, ha⟩ := gamma0PermHom_surjective N g.val
    have hg : a ∈ peterssonLevelStabilizer N := (peterssonGamma0_stabilizer_mem_iff N a).mpr (ha ▸ g.property)
    have hs := seed_stabilizer hk N ε (m : ℤ) ⟨a, hg⟩
    have hAct : (g • z : ℍ) = a.val • z := congrArg (fun u : Gamma0Perm N => u • z) ha |>.symm
    change φ (g • z) = φ z
    rw [hAct]
    unfold φ
    rw [← seed_translate f a (m : ℤ) ε z]
    unfold petersson
    rw [hs z]
  have hI : IntegrableOn φ cuspStrip volume := strip_integrable f (by exact_mod_cast hm) hε
  have hU := poincare_unfold_integrable_integral hD G
    (gamma0Infinity_isFundamentalDomain N) rp (rightCosetRep_bijective G) φ (fun _ => (1 : ℂ)) hφ
    (fun _ _ => rfl) (by simpa using hI)
  have hPoint (z : ℍ) : petersson (k:ℤ) (regSeries N k (m : ℤ) ε) f z =
      ∑' i : Q, φ (rp i • z) := by
    let e := (orientedPrimitiveRowOptionEquiv N).symm.trans (normalizedCuspClassEquiv N)
    let F (p : EisensteinOrientedPrimitiveRow N) := peterssonPositiveSlash k
      (peterssonSL (orientedPrimitiveRowRepresentative N p).val) (peterssonWeightTwoRegularizedSeed ε (m : ℤ)) z
    change conj (∑' p, F p) * f z * ((z.im : ℂ) ^ (k:ℤ)) = _
    have hc : conj (∑' p, F p) = ∑' p, conj (F p) := Complex.conjCLE.map_tsum
    rw [hc, ← tsum_mul_right, ← tsum_mul_right, ← e.tsum_eq (fun i : Q => φ (rp i • z))]
    apply tsum_congr
    intro p
    let a := orientedPrimitiveRowRepresentative N p
    have hp : e p = Quotient.mk (QuotientGroup.rightRel G) (gamma0PermHom N a) := rfl
    have hs : Quotient.mk (QuotientGroup.rightRel G) (rp (e p)) = e p := Quotient.out_eq _
    have hmem := QuotientGroup.rightRel_apply.mp (Quotient.exact (hs.trans hp))
    let b : G := ⟨gamma0PermHom N a * (rp (e p))⁻¹, hmem⟩
    have hMul : (b : Gamma0Perm N) * rp (e p) = gamma0PermHom N a := by
      change (gamma0PermHom N a * (rp (e p))⁻¹) * rp (e p) = _
      group
    have hval := hφ b (rp (e p) • z)
    change φ ((b : Gamma0Perm N) • (rp (e p) • z)) = _ at hval
    rw [← mul_smul, hMul] at hval
    change petersson (k:ℤ) (peterssonPositiveSlash k (peterssonSL a.val) (peterssonWeightTwoRegularizedSeed ε (m : ℤ))) f z = _
    exact (seed_translate f a (m : ℤ) ε z).trans hval
  have hFn : (fun z => petersson (k:ℤ) (regSeries N k (m : ℤ) ε) f z) =
      fun z => (∑' i : Q, φ (rp i • z)) * star (1 : ℂ) := by
    funext z
    simpa only [star_one, mul_one] using hPoint z
  refine ⟨hU.1.congr (Eventually.of_forall fun z => (congrFun hFn z).symm), ?_⟩
  calc
    _ = ∫ z in D, (∑' i : Q, φ (rp i • z)) * star (1 : ℂ) :=
      integral_congr_ae (Eventually.of_forall (congrFun hFn))
    _ = _ := hU.2.trans (by simpa only [star_one, mul_one] using strip_eval f hm hε)

end
end Goldbach.Dyadic2k.HighModulus.R10Petersson
end

/- Source module R11OrthoPair

-/
section
open Complex Matrix Set MeasureTheory UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm Pointwise
namespace Goldbach.Dyadic2k.HighModulus.R10Petersson
open BilateralLocal.Petersson
noncomputable section

  
open Filter
local instance (N₀ : ℕ) [NeZero N₀] : Fintype (Cosets N₀) := cosetFintype N₀

theorem innerCosets_of_integrable {N k : ℕ} [NeZero N] (f g : PeterssonCuspSpace N k)
    (hi : IntegrableOn (petersson (k:ℤ) f g) (gamma0FundamentalDomain N)) :
    innerCosets f g = r10Pair f g := by
  let P := petersson (k:ℤ) f g
  let U := ⋃ i : Cosets N, rep i • ModularGroup.fdo
  have hU : IsFundamentalDomain (Gamma0Perm N) U volume :=
    coset_tiles_isFundamentalDomain modular_isFundamentalDomain _ rep (rep_bijective N)
  have hiU : IntegrableOn P U :=
    ((gamma0_isFundamentalDomain N).integrableOn_iff hU (r9_petersson_level f g)).mp hi
  have ht (q : Cosets N) : IntegrableOn (fun z => P (rep q • z)) ModularGroup.fdo := by
    have hmp := (measurePreserving_smul (rep q) (volume:Measure ℍ)).restrict_image_emb
      (measurableEmbedding_const_smul _) ModularGroup.fdo
    exact hmp.integrable_comp_of_integrable (hiU.mono_set (Set.subset_iUnion (fun i : Cosets N => rep i • ModularGroup.fdo) q))
  have h := poincare_unfold modular_isFundamentalDomain (Gamma0Perm N)
    (gamma0_isFundamentalDomain N) rep (rep_bijective N)
    P (fun _ => 1) (r9_petersson_level f g) (fun _ _ => rfl) (by simpa only [star_one,mul_one] using hi)
  simp only [tsum_fintype,star_one,mul_one] at h
  refine Eq.trans ?_ h
  rw [integral_finsetSum _ (fun q _ => ht q)]
  apply Finset.sum_congr rfl
  intro q _
  rw [setIntegral_congr_set fd_eq_fdo]
  apply integral_congr_ae
  filter_upwards with z
  exact petersson_slash_SL (k:ℤ) f g q.out⁻¹ z

theorem peterssonInnerCosets_poincare {N k : ℕ} [NeZero N] (hk₀ : 3 ≤ k) (hk : Even k)
    {m : ℕ} (hm : 0 < m) (f : PeterssonCuspSpace N k) :
    innerCosets (peterssonClassicalCuspForm N hk₀ hk (m := (m:ℤ)) (by exact_mod_cast hm)) f =
      (peterssonCoefficientWeight k m:ℂ)*peterssonInfinityCoefficient f m := by
  have h := reg_unfold hk f hm (ε:=0)
    (by have : (3:ℝ) ≤ k := by exact_mod_cast hk₀
        linarith) (gamma0_isFundamentalDomain N)
  have he : regSeries N k m 0 =
      (peterssonClassicalCuspForm N hk₀ hk (m := (m:ℤ)) (by exact_mod_cast hm) : ℍ → ℂ) := by
    funext z
    have hs : peterssonWeightTwoRegularizedSeed 0 (m:ℤ) = peterssonHolomorphicSeed m := by
      funext w; simp only [peterssonWeightTwoRegularizedSeed, Real.rpow_zero, Complex.ofReal_one,one_mul]
    rw [regSeries,hs, peterssonClassicalCuspForm_apply]
    rfl
  rw [he, zero_add] at h
  rw [innerCosets_of_integrable _ _ h.1, r10Pair, levelMeasure, h.2]
  rw [peterssonCoefficientWeight,one_div,Real.inv_rpow (by positivity : 0 ≤ 4 * Real.pi * m),
    div_eq_mul_inv, mul_comm (Real.Gamma _)]

end
end Goldbach.Dyadic2k.HighModulus.R10Petersson
end

/- Source module R11OrthoDouble

-/
section
open Complex Matrix Set MeasureTheory UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm Pointwise
namespace Goldbach.Dyadic2k.HighModulus
open R10Petersson
open BilateralLocal.Petersson
noncomputable section

  
abbrev R10Petersson.CrossCuspDoubleCosets (r s : ℕ) := Σ c : CrossCuspModulus r, (ZMod (s * c.val))ˣ × ℤ

private theorem R10Petersson.crossCuspModulus_mul_pos {r s : ℕ} (hs : 0 < s) (c : CrossCuspModulus r) :
    0 < s * c.val := Nat.mul_pos hs c.property.1

theorem CrossCuspCell.det_mod {r s c : ℕ} (P : CrossCuspCell r s c) :
    (P.top : ZMod (s * c)) * (P.bottom : ZMod (s * c)) = 1 := by
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one, ZMod.natCast_self,
    mul_zero, sub_zero] using congrArg (Int.cast : ℤ → ZMod (s * c)) P.det

private theorem R10Petersson.same_label_of_same_bottom {r s c : ℕ} (P Q : CrossCuspCell r s c) (h : P.bottom = Q.bottom) :
    (r : ZMod (s * c)) * (P.top : ZMod (s * c)) = (r : ZMod (s * c)) * (Q.top : ZMod (s * c)) := by
  have hP := P.det_mod
  have hQ := Q.det_mod
  rw [h] at hP
  congr 1
  linear_combination (Q.top : ZMod (s * c)) * hP - (P.top : ZMod (s * c)) * hQ

private theorem R10Petersson.translate_label {r s c : ℕ} (P : CrossCuspCell r s c) (l t : ℤ) :
    ((P.translate l t).top : ZMod (s * c)) = (P.top : ZMod (s * c)) := by
  simp only [CrossCuspCell.translate, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_self, mul_zero, add_zero]

private def R10Petersson.crossCuspCellLabel {r s c : ℕ} (hR : r.Coprime (s * c)) (P : CrossCuspCell r s c) :
    (ZMod (s * c))ˣ :=
  ZMod.unitOfCoprime r hR * ⟨(P.top : ZMod (s * c)), (P.bottom : ZMod (s * c)),
    P.det_mod, by simpa only [mul_comm] using P.det_mod⟩

private theorem R10Petersson.crossCuspCellLabel_val {r s c : ℕ} (hR : r.Coprime (s * c)) (P : CrossCuspCell r s c) :
    (↑(crossCuspCellLabel hR P) : ZMod (s * c)) = (r : ZMod (s * c)) * (P.top : ZMod (s * c)) := by
  rw [crossCuspCellLabel, Units.val_mul, ZMod.coe_unitOfCoprime]

def R10Petersson.crossCuspDoubleCosetsRow {r s : ℕ} (hs : 0 < s) (hrs : r.Coprime s)
    {b d : ℤ} (hBez : (r : ℤ) * d - (s : ℤ) * b = 1) (j : CrossCuspDoubleCosets r s) :
    CrossPoincareRow r s :=
  ((crossCuspCanonicalCell hs hrs hBez j.1 j.2.1).translate 0 j.2.2).toCrossRow
    (crossCuspModulus_mul_pos hs j.1)

private theorem R10Petersson.crossCuspDoubleCosetsRow_fixed_injective {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r.Coprime s) {b d : ℤ} (hBez : (r : ℤ) * d - (s : ℤ) * b = 1) (c : CrossCuspModulus r)
    {v w : (ZMod (s * c.val))ˣ × ℤ}
    (h : crossCuspDoubleCosetsRow hs hrs hBez ⟨c, v⟩ = crossCuspDoubleCosetsRow hs hrs hBez ⟨c, w⟩) : v = w := by
  let C := crossCuspCanonicalCell hs hrs hBez c
  have hbot : ((C v.1).translate 0 v.2).bottom = ((C w.1).translate 0 w.2).bottom :=
    congrArg (fun p : CrossPoincareRow r s => p.val.2) h
  have huv := same_label_of_same_bottom _ _ hbot
  rw [translate_label, translate_label, crossCuspCanonicalCell_label, crossCuspCanonicalCell_label] at huv
  have hu : v.1 = w.1 := Units.ext huv
  refine Prod.ext hu ?_
  change (C v.1).bottom + ((r : ℤ) * v.2) * (s * c.val : ℕ) =
    (C w.1).bottom + ((r : ℤ) * w.2) * (s * c.val : ℕ) at hbot
  rw [hu] at hbot
  have hcancel := add_left_cancel hbot
  exact mul_left_cancel₀ (by exact_mod_cast hr.ne') (mul_right_cancel₀
    (by exact_mod_cast (crossCuspModulus_mul_pos hs c).ne') hcancel)

def R10Petersson.crossCuspDoubleCosetsEquiv {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (hrs : r.Coprime s)
    {b d : ℤ} (hBez : (r : ℤ) * d - (s : ℤ) * b = 1) : CrossCuspDoubleCosets r s ≃ CrossPoincareRow r s := by
  refine Equiv.ofBijective (crossCuspDoubleCosetsRow hs hrs hBez) ⟨?_, ?_⟩
  · rintro ⟨c, v⟩ ⟨c', w⟩ h
    have hm := congrArg CrossPoincareRow.modulus h
    simp only [crossCuspDoubleCosetsRow, CrossCuspCell.toCrossRow_modulus] at hm
    obtain rfl : c = c' := Subtype.ext hm
    exact congrArg (Sigma.mk c) (crossCuspDoubleCosetsRow_fixed_injective hr hs hrs hBez c h)
  · intro p
    let c : CrossCuspModulus r := ⟨p.modulus, p.modulus_pos, (p.toCell hs).coprime_width⟩
    haveI : NeZero (s * c.val) := ⟨(crossCuspModulus_mul_pos hs c).ne'⟩
    let P : CrossCuspCell r s c.val := p.toCell hs
    let u := crossCuspCellLabel (hrs.mul_right c.property.2) P
    let Q := crossCuspCanonicalCell hs hrs hBez c u
    have hlabel : (r : ZMod (s * c.val)) * (Q.top : ZMod (s * c.val)) =
        (r : ZMod (s * c.val)) * (P.top : ZMod (s * c.val)) :=
      (crossCuspCanonicalCell_label hs hrs hBez c u).trans (crossCuspCellLabel_val _ P)
    obtain ⟨l, t, ht⟩ := (crossCuspCell_same_label_iff_exists_translate
      (hrs.mul_right c.property.2) Q P).mp hlabel
    refine ⟨⟨c, u, t⟩, Subtype.ext (Prod.ext p.modulus_spec ?_)⟩
    exact congrArg CrossCuspCell.bottom ht

end
end Goldbach.Dyadic2k.HighModulus
end

