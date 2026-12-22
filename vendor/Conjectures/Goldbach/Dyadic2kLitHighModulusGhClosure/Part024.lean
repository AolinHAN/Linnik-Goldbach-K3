import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part023


/- Source module R8WaveSeries

-/
section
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

theorem series_eq (ha : ∀ i, p.a i ≤ 1/9)
    (dL : p.Expansion N εD B) (dR : p.Expansion N εD' B')
    (hD : εD ≠ 0) (hD' : εD' ≠ 0)
    (wL : R7Synthesis N εL p.ν p.u B) (wR : R7Synthesis N εR p.ν p.u B')
    (ε : ℤ) {X : ℝ} (hx : 0 < X) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : Function.support φ ⊆ Icc (-8:ℝ) 8) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {T : (ℝ → ℂ) → ℂ} (hT : ∀ K, T K = r7SpectralIntegral X φ K) :
    series dL dR T ε m n =
      ∫ i, r7SpectralIntegral X φ (p.K ε i) * (conj (B i m)*B' i n) ∂p.mass := by
  have hi := p.absolute ha dL dR hD hD' wL wR ε hx hφ hs hm hn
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
  · exact Finset.sum_congr rfl fun i _ => (p.term_exceptional B B' ε hm hn hT ha i).symm
  · exact integral_congr_ae (p.waveData.mono fun _ hi =>
      (p.term_regular B B' ε hm hn hT hi.1 hi.2).symm)

theorem series_absolute (ha : ∀ i, p.a i ≤ 1/9)
    (dL : p.Expansion N εD B) (dR : p.Expansion N εD' B')
    (hD : εD ≠ 0) (hD' : εD' ≠ 0)
    (wL : R7Synthesis N εL p.ν p.u B) (wR : R7Synthesis N εR p.ν p.u B')
    (ε : ℤ) {X : ℝ} (hx : 0 < X) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : Function.support φ ⊆ Icc (-8:ℝ) 8) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {T : (ℝ → ℂ) → ℂ} (hT : ∀ K, T K = r7SpectralIntegral X φ K) :
    Summable (fun k : {k : ℕ | 2 ≤ k} => ∑ i, ‖holTerm dL dR T m n k i‖) ∧
    Summable (fun i => ‖p.regularTerm B B' T ε m n (p.ord i)‖) ∧
    Integrable (p.regularTerm B B' T ε m n) p.ν := by
  obtain ⟨hh,_,_⟩ := p.mass_summable (p.absolute ha dL dR hD hD' wL wR 1 hx hφ hs hm hn)
  obtain ⟨_,ho,hw⟩ := p.mass_summable (p.absolute ha dL dR hD hD' wL wR ε hx hφ hs hm hn)
  refine ⟨hh.congr (fun k => Finset.sum_congr rfl (fun i _ => ?_)),
    ho.congr (fun i => ?_),hw.congr (p.waveData.mono (fun i hi => ?_))⟩
  · rw [p.term_hol dL dR 1 hm hn hT _ k.property,ite_eq_left rfl]
  · rw [p.term_regular B B' ε hm hn hT (p.ordData i).1 (p.ordData i).2]
  · exact p.term_regular B B' ε hm hn hT hi.1 hi.2

end R8Spectrum
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8Cell

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Matrix
 
 
structure R8Cell (r s c : ℕ) where
  A : ℤ
  B : ℤ
  D : ℤ
  det : ↑r * A * D - B * (s*c:ℕ) = 1

theorem R8Cell.ext {r s c : ℕ} {x y : R8Cell r s c}
    (h1 : x.A = y.A) (h2 : x.B = y.B) (h3 : x.D = y.D) : x = y := by
  cases x
  cases y
  cases h1
  cases h2
  cases h3
  rfl

variable {r s c : ℕ}

theorem r8_bezout (h : r.Coprime s) :
    ∃ b d : ℤ, (r:ℤ) * d - s * b = 1 := by
  obtain ⟨d,b,hb⟩ := (Int.isCoprime_iff_nat_coprime.mpr (by simpa using h) :
    IsCoprime (r:ℤ) (s:ℤ))
  exact ⟨-b,d,by linear_combination hb⟩

def R8Cell.mat (x : R8Cell r s c) := dyadicAtkinLehnerMatrix r s x.A x.B c x.D

theorem r8_cell_iff {b d : ℤ} (hw : (r:ℤ)*d-s*b=1) (A B D : ℤ) :
    ((r:ℤ)*A*D-B*(s*c:ℕ)=1) ↔
    ∃ a e g h : ℤ, a*h-e*((r:ℤ)*s*g)=1 ∧
      A=a+e*s ∧ B=a*b+e*r*d ∧ (c:ℤ)=r*g+h ∧ D=s*g*b+h*d := by
  push_cast
  constructor
  · intro hx
    refine ⟨A*r*d-B*s,B-A*b,c*d-D,r*D-s*c*b,?_,?_,?_,?_,?_⟩
    · linear_combination hx + ((r:ℤ)*A*D-B*(s*c:ℤ))*hw
    · linear_combination -A*hw
    · linear_combination -B*hw
    · linear_combination -(c:ℤ)*hw
    · linear_combination -D*hw
  · rintro ⟨a,e,g,h,he,rfl,rfl,hc,rfl⟩
    rw [hc]
    linear_combination he+(a*h-e*((r:ℤ)*s*g))*hw

theorem R8Cell.coset (x : R8Cell r s c) {b d : ℤ} (hw : (r:ℤ)*d-s*b=1) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, M.det = 1 ∧ (r:ℤ)*s ∣ M 1 0 ∧
      M * dyadicAtkinLehnerMatrix r s 1 b 1 d = x.mat := by
  obtain ⟨a,e,g,h,he,hA,hB,hc,hD⟩ := (r8_cell_iff (c:=c) hw _ _ _).mp x.det
  refine ⟨!![a,e; (r:ℤ)*s*g,h],?_,⟨g,rfl⟩,?_⟩
  · rw [Matrix.det_fin_two]
    exact he
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two,R8Cell.mat,dyadicAtkinLehnerMatrix,hA,hB,hD,hc] <;> ring

def R8Cell.shift (x : R8Cell r s c) (l t : ℤ) : R8Cell r s c where
  A := x.A + l*(s*c:ℕ)
  B := x.B + l*r*x.D + t*r*(x.A+l*(s*c:ℕ))
  D := x.D + t*(s*c:ℕ)
  det := by linear_combination x.det

theorem R8Cell.shift_mat (x : R8Cell r s c) (l t : ℤ) :
    (x.shift l t).mat = !![(1:ℤ),l;0,1] * x.mat * !![(1:ℤ),t;0,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,R8Cell.mat,dyadicAtkinLehnerMatrix,R8Cell.shift] <;> ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8Coset

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Matrix
variable {r s c : ℕ}

theorem r8_positive_entry {b d : ℤ} (hw : (r:ℤ)*d-s*b=1)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det = 1) (hl : (r:ℤ)*s ∣ M 1 0)
    (hr : 0 < r) (hs : 0 < s)
    (hp : 0 < (M * dyadicAtkinLehnerMatrix r s 1 b 1 d) 1 0) :
    ∃ c : ℕ, 0 < c ∧ ∃ x : R8Cell r s c,
      M * dyadicAtkinLehnerMatrix r s 1 b 1 d = x.mat := by
  obtain ⟨g,hg⟩ := hl
  rw [Matrix.det_fin_two,hg] at hM
  have he : 0 < (r:ℤ)*s * (r*g+M 1 1) := by
    convert hp using 1
    simp [Matrix.mul_apply,Fin.sum_univ_two,dyadicAtkinLehnerMatrix,hg]
    ring
  have hc := pos_of_mul_pos_right he (by positivity)
  let c := ((r:ℤ)*g+M 1 1).toNat
  have hv : (c:ℤ) = (r:ℤ)*g+M 1 1 := Int.toNat_of_nonneg hc.le
  have hdet := (r8_cell_iff (c:=c) hw (M 0 0+M 0 1*s) (M 0 0*b+M 0 1*r*d)
    (s*g*b+M 1 1*d)).mpr ⟨_,_,g,_,hM,rfl,rfl,hv,rfl⟩
  refine ⟨c,by exact_mod_cast (hv.symm ▸ hc : 0 < (c:ℤ)),⟨_,_,_,hdet⟩,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,R8Cell.mat,dyadicAtkinLehnerMatrix,hg,hv] <;> ring

theorem R8Cell.normalized (x : R8Cell r s c) (hr : 0 < r) :
    (Real.sqrt r)⁻¹ * (↑(x.mat 1 0):ℝ) = (s*c:ℕ) * Real.sqrt r ∧
    (Real.sqrt r)⁻¹ * (↑(x.mat 0 0):ℝ) = (x.A:ℝ) * Real.sqrt r ∧
    (Real.sqrt r)⁻¹ * (↑(x.mat 1 1):ℝ) = (x.D:ℝ) * Real.sqrt r := by
  have he : (Real.sqrt r)⁻¹ * (r:ℝ) = Real.sqrt r := by
    field_simp
    <;> nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (r:ℝ))]
  simp [R8Cell.mat,dyadicAtkinLehnerMatrix]
  exact ⟨by linear_combination (s:ℝ)*c*he, by linear_combination (x.A:ℝ)*he,
    by linear_combination (x.D:ℝ)*he⟩

theorem R8Cell.coprime (x : R8Cell r s c) : r.Coprime (s*c) := by
  have hi : IsCoprime (r:ℤ) ((s*c:ℕ):ℤ) := ⟨x.A*x.D,-x.B,by linear_combination x.det⟩
  simpa only [Int.natAbs_natCast] using Int.isCoprime_iff_nat_coprime.mp hi

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8Label

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

variable {r s c : ℕ} [NeZero (s*c)]

omit [NeZero (s*c)] in
theorem R8Cell.det_mod (x : R8Cell r s c) :
    (r : ZMod (s*c)) * x.A * (x.D : ZMod (s*c)) = 1 := by
  simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_one,
    ZMod.natCast_self,mul_zero,sub_zero] using congrArg (Int.cast : ℤ → ZMod (s*c)) x.det

def R8Cell.label (x : R8Cell r s c) : (ZMod (s*c))ˣ :=
  ⟨x.A,(r:ZMod (s*c))*x.D,by linear_combination x.det_mod,
    by linear_combination x.det_mod⟩

theorem r8_label_surj (h : r.Coprime (s*c)) :
    Function.Surjective (R8Cell.label (r:=r) (s:=s) (c:=c)) := by
  intro u
  let A : ℤ := (u.val.val:ℕ)
  let D : ℤ := (((ZMod.unitOfCoprime r h * u)⁻¹).val.val:ℕ)
  have ha : (A : ZMod (s*c)) = u.val := by
    simp only [A,Int.cast_natCast,ZMod.natCast_zmod_val]
  have hd : (D : ZMod (s*c)) = ((ZMod.unitOfCoprime r h * u)⁻¹).val := by
    simp only [D,Int.cast_natCast,ZMod.natCast_zmod_val]
  have hz : ((s*c:ℕ):ℤ) ∣ (r:ℤ)*A*D-1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_natCast,ha,hd,Int.cast_one,
      ← ZMod.coe_unitOfCoprime r h,← Units.val_mul,← Units.val_mul,mul_inv_cancel,Units.val_one,sub_self]
  obtain ⟨B,hB⟩ := hz
  exact ⟨⟨A,B,D,by linear_combination hB⟩,Units.ext ha⟩

theorem r8_label_iff (x y : R8Cell r s c) : x.label = y.label ↔
    ∃ l t : ℤ, x.shift l t = y := by
  constructor
  · intro h
    have ha : (x.A : ZMod (s*c)) = y.A := congrArg Units.val h
    have hd : (x.D : ZMod (s*c)) = y.D := by
      have hv := x.det_mod
      rw [ha] at hv
      linear_combination (y.D : ZMod (s*c))*hv - (x.D : ZMod (s*c))*y.det_mod
    obtain ⟨l,hl⟩ := ((ZMod.intCast_eq_intCast_iff _ _ _).mp ha).dvd
    obtain ⟨t,ht⟩ := ((ZMod.intCast_eq_intCast_iff _ _ _).mp hd).dvd
    have hA : (x.shift l t).A = y.A := by dsimp only [R8Cell.shift]; linear_combination -hl
    have hD : (x.shift l t).D = y.D := by dsimp only [R8Cell.shift]; linear_combination -ht
    refine ⟨l,t,R8Cell.ext hA ?_ hD⟩
    apply mul_right_cancel₀ (by exact_mod_cast NeZero.ne (s*c) : ((s*c:ℕ):ℤ) ≠ 0)
    have he := (x.shift l t).det
    rw [hA,hD] at he
    linear_combination y.det - he
  · rintro ⟨l,t,rfl⟩
    apply Units.ext
    change (x.A : ZMod (s*c)) = (↑(x.A + l*(s*c:ℕ):ℤ) : ZMod (s*c))
    rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,mul_zero,add_zero]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8Quotient

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

variable {r s c : ℕ} [NeZero (s*c)]

def r8DoubleRel (r s c : ℕ) [NeZero (s*c)] : Setoid (R8Cell r s c) where
  r x y := ∃ l t : ℤ, x.shift l t = y
  iseqv := by
    simp_rw [← r8_label_iff]
    exact ⟨fun _ => rfl,fun h => h.symm,fun h g => h.trans g⟩

abbrev R8Double (r s c : ℕ) [NeZero (s*c)] := Quotient (r8DoubleRel r s c)

def r8ClassLabel : R8Double r s c → (ZMod (s*c))ˣ :=
  Quotient.lift R8Cell.label (fun x y h => (r8_label_iff x y).mpr h)

theorem r8_class_bijective (h : r.Coprime (s*c)) :
    Function.Bijective (r8ClassLabel (r:=r) (s:=s) (c:=c)) := by
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | _ x =>
      induction b using Quotient.inductionOn with
      | _ y => exact fun he => Quotient.sound ((r8_label_iff x y).mp he)
  · intro u
    obtain ⟨x,hx⟩ := r8_label_surj h u
    exact ⟨Quotient.mk _ x,hx⟩

def r8Equiv (h : r.Coprime (s*c)) : R8Double r s c ≃ (ZMod (s*c))ˣ :=
  Equiv.ofBijective _ (r8_class_bijective h)

def R8Cell.phase (x : R8Cell r s c) (m n : ℤ) :=
  crossCuspExp (((m : ℝ)*x.A+(n:ℝ)*x.D)/(s*c:ℕ))

set_option maxHeartbeats 500000 in
theorem R8Cell.phase_label (x : R8Cell r s c) (h : r.Coprime (s*c)) (m n : ℤ) :
    x.phase m n = ZMod.stdAddChar ((m:ZMod (s*c)) * x.label.val +
      (((ZMod.unitOfCoprime r h)⁻¹).val * (n : ZMod (s*c))) * (x.label⁻¹).val) := by
  have hd : ((ZMod.unitOfCoprime r h)⁻¹).val * (x.label⁻¹).val = (x.D:ZMod (s*c)) := by
    change _ * ((r : ZMod (s*c)) * x.D) = _
    rw [← ZMod.coe_unitOfCoprime r h,← mul_assoc,Units.inv_mul,one_mul]
  rw [mul_right_comm _ (n:ZMod (s*c)),hd]
  change _ = ZMod.stdAddChar ((m:ZMod (s*c)) * (x.A:ZMod (s*c)) + (x.D:ZMod (s*c)) * (n:ZMod (s*c)))
  rw [mul_comm (x.D:ZMod (s*c)),← Int.cast_mul,← Int.cast_mul,← Int.cast_add,
    ZMod.stdAddChar_coe]
  unfold phase crossCuspExp
  push_cast
  congr 1
  ring

def r8Phase (h : r.Coprime (s*c)) (m n : ℤ) : R8Double r s c → ℂ :=
  Quotient.lift (fun x => x.phase m n) (by
    intro x y he
    rw [x.phase_label h,y.phase_label h,(r8_label_iff x y).mpr he])

theorem r8_double_sum (h : r.Coprime (s*c)) (m n : ℤ) :
    let _ : Fintype (R8Double r s c) := Fintype.ofEquiv _ (r8Equiv h).symm
    ∑ v : R8Double r s c, r8Phase h m n v =
      kloostermanSum (s*c) m (((ZMod.unitOfCoprime r h)⁻¹).val * (n : ZMod (s*c))) := by
  let _ := Fintype.ofEquiv _ (r8Equiv h).symm
  apply Fintype.sum_equiv (r8Equiv h)
  intro v
  induction v using Quotient.inductionOn with
  | _ x => exact x.phase_label h m n

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8Geometry

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

variable {r s c : ℕ} [NeZero (s*c)]

def r8MatrixPhase (m n : ℤ) : R8Double r s c → ℂ :=
  Quotient.lift (fun x => x.phase m n) (by
    intro x y he
    rw [x.phase_label x.coprime,y.phase_label x.coprime,(r8_label_iff x y).mpr he])

theorem r8_matrix_sum (h : r.Coprime (s*c)) (m n : ℤ) :
    ∑' v : R8Double r s c, r8MatrixPhase m n v =
      kloostermanSum (s*c) m (((ZMod.unitOfCoprime r h)⁻¹).val * (n:ZMod (s*c))) := by
  let _ := Fintype.ofEquiv _ (r8Equiv h).symm
  rw [tsum_fintype]
  exact r8_double_sum h m n

theorem r8_empty_sum (h : ¬r.Coprime (s*c)) (m n : ℤ) :
    ∑' v : R8Double r s c, r8MatrixPhase m n v = 0 := by
  have h0 : ∀ v : R8Double r s c, r8MatrixPhase m n v = 0 := by
    intro v
    induction v using Quotient.inductionOn with
    | _ x => exact (h x.coprime).elim
  simp [h0]

def r8MatrixTerm (r s c : ℕ) (ε : ℤ) (Φ : ℝ → ℂ) (m n : ℕ) : ℂ :=
  if h : s*c ≠ 0 then
    letI : NeZero (s*c) := ⟨h⟩
    let q := (s*c:ℕ) * Real.sqrt r
    Φ (4*Real.pi*Real.sqrt ((m:ℝ)*n)/q) *
      (∑' v : R8Double r s c, r8MatrixPhase m (ε*n) v) / q
  else 0

def r8MatrixSum (r s : ℕ) (ε : ℤ) (Φ : ℝ → ℂ) (m n : ℕ) : ℂ :=
  ∑' c : ℕ, r8MatrixTerm r s c ε Φ m n

omit [NeZero (s*c)] in
theorem r8_matrix_geom (r s : ℕ) (ε : ℤ) (Φ : ℝ → ℂ) (m n : ℕ) :
    r8MatrixSum r s ε Φ m n = geom r s ε Φ m n := by
  apply tsum_congr
  intro c
  unfold r8MatrixTerm geomTerm
  by_cases hn : s*c ≠ 0
  · letI : NeZero (s*c) := ⟨hn⟩
    rw [dif_pos hn]
    by_cases hc : r.Coprime (s*c)
    · rw [dif_pos ⟨hc,hn⟩]
      dsimp only
      rw [r8_matrix_sum hc,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
    · rw [dif_neg (fun h => hc h.1)]
      dsimp only
      rw [r8_empty_sum hc,mul_zero,zero_div]
  · rw [dif_neg hn,dif_neg (fun h => hn h.2)]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8Integral

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open scoped ContDiff
open Set

def R8Test (Φ : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ ∞ Φ (Set.Ioi 0) ∧
  ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ x > 0, Φ x ≠ 0 → x ∈ Set.Icc a b

def r8Transform (Φ K : ℝ → ℂ) : ℂ :=
  ∫ x in Set.Ioi (0:ℝ), Φ x * K x / (x:ℂ)

variable {X : ℝ} {φ : ℝ → ℂ}

theorem r8_test_log (hx : 0 < X) (hd : ContDiff ℝ ∞ φ)
    (hs : Function.support φ ⊆ Set.Icc (-8:ℝ) 8) :
    R8Test (fun w => φ (Real.log (w/X))) := by
  have he : ContDiffOn ℝ ∞ (fun x : ℝ => Real.log (x/X)) (Set.Ioi 0) :=
    (contDiffOn_id.div_const _).log fun x hx' => (div_pos hx' hx).ne'
  refine ⟨hd.comp_contDiffOn he,X*Real.exp (-8),X*Real.exp 8,by positivity,?_,?_⟩
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num)) hx.le
  · intro x hxp hφ
    have hy := div_pos hxp hx
    have hl := hs (show Real.log (x/X) ∈ Function.support φ from hφ)
    rw [Set.mem_Icc, mul_comm X, mul_comm X, ← le_div_iff₀ hx, ← div_le_iff₀ hx]
    exact ⟨(Real.le_log_iff_exp_le hy).mp hl.1,(Real.log_le_iff_le_exp hy).mp hl.2⟩

theorem r8_transform_log (hx : 0 < X) (hs : Function.support φ ⊆ Set.Icc (-8:ℝ) 8)
    (K : ℝ → ℂ) :
    r8Transform (fun w => φ (Real.log (w/X))) K = r7SpectralIntegral X φ K := by
  unfold r8Transform r7SpectralIntegral
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (f:=fun u : ℝ => φ u * K (X * Real.exp u)) (by
      intro u hu
      rw [show φ u = 0 by by_contra h; exact hu (hs h),zero_mul])]
  rw [← integral_comp_exp,← integral_add_right_eq_self _ (Real.log X)]
  apply integral_congr_ae
  filter_upwards with u
  have hp := Complex.ofReal_ne_zero.mpr (Real.exp_pos (u+Real.log X)).ne'
  rw [Complex.real_smul,mul_div_cancel₀ _ hp,Real.exp_add,Real.exp_log hx,
    mul_div_cancel_right₀ _ hx.ne',Real.log_exp,mul_comm X]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R7Closure

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

 
 
theorem r7_kuznetsov_of_classical (h : R7ClassicalTrace) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ L : ℕ, R7Kuznetsov A L := by
  obtain ⟨B,hB,hb⟩ := r7_bessel_bounds
  obtain ⟨A,hA,ha⟩ := r7_kernel_apply hB hb
  exact ⟨A,zero_le_one.trans hA,1,r7_resolution ha h⟩

 
 
theorem frozen_of_classical (hlocal : R7Local) (htrace : R7ClassicalTrace) : Frozen :=
  frozen_of_local_and_trace hlocal (r7_kuznetsov_of_classical htrace)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8Trace

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open scoped ContDiff

 

 
def R8Spectrum.Inversion {Ω : Type} [MeasurableSpace Ω] {p : R8Spectrum Ω}
    {r s : ℕ} [NeZero (r*s)] {ε : ℤ} {B B' : Ω → ℕ → ℂ}
    (j : p.Joint (r*s) ε B B') (he : |ε| = 1) : Prop :=
  ∀ Φ, R8Test Φ → ∀ m n : ℕ, 0 < m → 0 < n →
    r8MatrixSum r s ε Φ m n = R8Spectrum.series j.d (j.right he) (r8Transform Φ) ε m n

structure R8System (r s : ℕ) (ε : ℤ) where
  Ω : Type
  mΩ : MeasurableSpace Ω
  mS : @MeasurableSingletonClass Ω mΩ
  p : @R8Spectrum Ω mΩ
  B : Ω → ℕ → ℂ
  B' : Ω → ℕ → ℂ
  j : let _ := mΩ; p.Joint (r*s) ε B B'
  a : let _ := mΩ; p.Incoming r s ε B B'

def R8Trace : Prop :=
  ∀ r s : ℕ, Odd r → Odd s → r.Coprime s →
    ∀ ε : ℤ, ∀ he : |ε| = 1, ∀ [NeZero (r*s)],
      ∃ D : R8System r s ε, let _ := D.mΩ; D.a.c.Gram (r*s) D.a.F ∧ R8Spectrum.Inversion (r:=r) (s:=s) D.j he

theorem r8_to_classical (hl : R7Local) (ht : R8Trace) : R7ClassicalTrace := by
  intro r s hr hs hc ε he h0
  obtain ⟨D,hg,hi⟩ := ht r s hr hs hc ε he
  let _ := D.mΩ
  let _ := D.mS
  have hn : Odd (r*s) := hr.mul hs
  obtain ⟨t,hm⟩ := D.a.channels.modes he D.j D.a.modes
  obtain ⟨⟨wL⟩,⟨wR⟩⟩ := D.a.synthesis he hg
  have hD : ε ≠ 0 := by intro h; simp [h] at he
  refine ⟨D.p.classical hn hl hm D.j.d (D.j.right he) one_ne_zero hD wL wR ?_⟩
  intro X hx φ hd hφ m n hp hq
  rw [← r8_matrix_geom,hi _ (r8_test_log hx hd hφ) m n hp hq]
  exact D.p.series_eq (D.p.parameter_bound hn hl hm) D.j.d (D.j.right he)
    one_ne_zero hD wL wR ε hx hd hφ hp hq (r8_transform_log hx hφ)

theorem frozen_of_inversion (hl : R7Local) (ht : R8Trace) : Frozen :=
  frozen_of_classical hl (r8_to_classical hl ht)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9Weak

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

def R9Satake (t : ℝ) : Prop :=
  ∃ α β : ℂ, α*β = 1 ∧ α+β = (t:ℂ) ∧ ‖α‖ ≤ (2:ℝ)^(15/136:ℝ) ∧ ‖β‖ ≤ (2:ℝ)^(15/136:ℝ)

theorem R9Satake.bound {t : ℝ} (h : R9Satake t) : |t| ≤ r7Radius (1/9) := by
  obtain ⟨α,β,hp,ht,ha,hb⟩ := h
  have hx : (2:ℝ)^(15/136:ℝ) ≤ (2:ℝ)^(1/9:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  let r := (2:ℝ)^(1/9:ℝ)
  have hr : 0 < r := by unfold r;positivity
  have he : ‖α‖*‖β‖ = 1 := by rw [← norm_mul,hp,norm_one]
  rw [← Real.norm_eq_abs,← Complex.norm_real,← ht]
  refine (norm_add_le _ _).trans ?_
  change _ ≤ r+r⁻¹
  rw [← mul_le_mul_iff_right₀ hr,mul_add r r,mul_inv_cancel₀ hr.ne']
  have hz : 0 ≤ (r-‖α‖)*(r-‖β‖) := mul_nonneg (sub_nonneg.mpr (ha.trans hx))
    (sub_nonneg.mpr (hb.trans hx))
  nlinarith only [hz,he]

structure R9Local : Prop where
  hol : ∀ N k : ℕ, Odd N → 2 ≤ k → ∀ f : PeterssonCuspSpace N k, f ≠ 0 →
    ∀ t : ℝ, holEigen f t → R9Satake t
  maass : ∀ N : ℕ, Odd N → ∀ (f : ℍ → ℂ) (t u s : ℝ),
    R7Cusp N f t u s → R9Satake t ∧ s ≤ 15/136

theorem r9_kernel_nonzero {s u : ℝ} (hs : 0 ≤ s) (hu : s ≤ 15/136) :
    ∃ x > 0, r7K u s x ≠ 0 := by
  unfold r7K
  split
  · exact r7_ordinary_witness u
  · exact r7_exceptional_witness hs (by linarith)

theorem R7Mode.out_weak {N : ℕ} (hn : Odd N) (h : R9Local) {B : ℕ → ℂ} {t s : ℝ}
    (hm : R7Mode N B t s) :
    (0 ≤ s ∧ s ≤ 1/9) ∧ |t| ≤ r7Radius (1/9) ∧
      ∀ n, Odd n → ∀ j : ℕ, B (2^j*n) = (heckePrimePower t j : ℂ) * B n := by
  cases hm with
  | hol hk f hz t he =>
    exact ⟨by norm_num,(h.hol N _ hn hk f hz t he).bound,fun _ ho => holCoeff_shift hk ho f t he⟩
  | maass f t u s hc ε hε B hB =>
    obtain ⟨h₂,harch⟩ := h.maass N hn f t u s hc
    exact ⟨⟨hc.range.1,by linarith⟩,h₂.bound,fun n ho =>
      r7_whit_shift hc.cont hc.inv hc.eigen hB hε (r9_kernel_nonzero hc.range.1 harch) ho⟩
  | eis B t ht hB => exact ⟨by norm_num,ht.trans r7_tempered,hB⟩

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8LocalDefs

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

abbrev R8Pair := Fin 5 × Fin 5

def r8Fourth (α β : ℂ) : Fin 5 → ℂ := ![α^4, α^2, 1, β^2, β^4]

def r8Rankin (x : Fin 5 → ℂ) (i : R8Pair) := x i.1 * conj (x i.2)

 
 
def r8Second (s : Finset (Fin 5)) (x : Fin 5 → ℂ) (i : R8Pair) :=
  if i.1 ∈ s ∧ i.2 ∈ s ∧ i.1 ≤ i.2 then x i.1 * x i.2 else 0

  
def r8Coeff (x : R8Pair → ℂ) (l : ℕ) :=
  ∑ d ∈ (univ : Finset R8Pair).piAntidiag l, ∏ i, x i ^ d i

  
abbrev R8Good (N : ℕ) := {p : ℕ // p.Prime ∧ ¬ p ∣ N}

def R8Absolute (N : ℕ) (a : ℕ → R8Pair → ℂ) : Prop :=
  ∀ σ : ℝ, 1 < σ → Summable (fun z : R8Good N × ℕ =>
    ‖r8Coeff (a z.1.1) (z.2+1)‖ / ((z.1.1:ℝ)^σ)^(z.2+1))

def R8LogAbsolute (N : ℕ) (a : ℕ → R8Pair → ℂ) : Prop :=
  ∀ σ : ℝ, 1 < σ → Summable (fun z : R8Good N × ℕ =>
    ‖∑ i, a z.1.1 i ^ (z.2+1)‖ / ((z.2:ℝ)+1) / ((z.1.1:ℝ)^σ)^(z.2+1))

  
def r8Delta (n : ℕ) : ℝ := 1/2 - 1/((n:ℝ)*(n+1)/2 + 1)

theorem r8_delta_five : r8Delta 5 = 7/16 := by norm_num [r8Delta]

theorem r8_delta_mono : Monotone r8Delta := by
  intro n m h
  unfold r8Delta
  gcongr

theorem r8_delta_upper {n : ℕ} (hn : n ≤ 5) : r8Delta n ≤ 7/16 :=
  (r8_delta_mono hn).trans_eq r8_delta_five

theorem r8_delta_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ r8Delta n :=
  (by norm_num [r8Delta] : 0 ≤ r8Delta 1).trans (r8_delta_mono hn)

theorem r8_fourth_monomial {α β : ℂ} (h : α * β = 1) (i : Fin 5) :
    r8Fourth α β i = α ^ (4-i.val) * β ^ i.val := by
  fin_cases i <;> norm_num [r8Fourth]
  · linear_combination -α^2 * h
  · linear_combination -(α*β+1) * h
  · linear_combination -β^2 * h

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8LocalSign

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def R8Positive {ι : Type} (a : ι → ℂ) : Prop := ∀ i, a i = (‖a i‖:ℂ)

theorem r8_fourth_cases {α β : ℂ} (h : α*β = 1) (hr : conj (α+β) = α+β) :
    (‖α‖ = 1 ∧ ‖β‖ = 1) ∨ R8Positive (r8Fourth α β) := by
  have h₁ := congrArg (starRingEnd ℂ) h
  rw [map_mul,map_one] at h₁
  rw [map_add] at hr
  have h₂ : (conj α-α)*(conj α-β)=0 := by
    linear_combination conj α * hr - h₁ + h
  rcases mul_eq_zero.mp h₂ with ha|ha
  · right
    have ha' := sub_eq_zero.mp ha
    have hb' : conj β = β := by rw [ha'] at hr; exact add_left_cancel hr
    have hpow (x : ℂ) (hx : conj x = x) : x^2 = ((‖x‖:ℂ)^2) := by
      rw [sq,← Complex.ofReal_pow,Complex.sq_norm,← Complex.mul_conj,hx]
    have hp (x : ℂ) (hx : conj x = x) : x^4 = ((‖x‖:ℂ)^4) := by
      rw [show (4:ℕ) = 2*2 by decide,pow_mul,pow_mul,hpow x hx]
    intro i
    fin_cases i <;> simp [r8Fourth,norm_pow,hpow α ha',hpow β hb',hp α ha',hp β hb']
  · left
    have he : ‖β‖ = ‖α‖ := by rw [← sub_eq_zero.mp ha,Complex.norm_conj]
    have hn : ‖α‖*‖α‖ = 1 := by
      calc
        _ = ‖α‖*‖β‖ := by rw [he]
        _ = 1 := by rw [← norm_mul,h,norm_one]
    have hα : ‖α‖ = 1 := by nlinarith [norm_nonneg α]
    exact ⟨hα,he.trans hα⟩

theorem r8_fourth_unit {α β : ℂ} (ha : ‖α‖ = 1) (hb : ‖β‖ = 1) (i : Fin 5) :
    ‖r8Fourth α β i‖ = 1 := by
  fin_cases i <;> simp [r8Fourth,norm_pow,ha,hb]

variable {x : Fin 5 → ℂ} {a : R8Pair → ℂ}

theorem R8Positive.rankin (h : R8Positive x) : R8Positive (r8Rankin x) := by
  intro i
  rw [r8Rankin,norm_mul,Complex.norm_conj,Complex.ofReal_mul]
  exact congrArg₂ (· * ·) (h i.1) (by rw [h i.2,Complex.conj_ofReal]; simp)

theorem R8Positive.second (h : R8Positive x) (s : Finset (Fin 5)) :
    R8Positive (r8Second s x) := by
  intro i
  rw [r8Second]
  split
  · rw [norm_mul,Complex.ofReal_mul]
    exact congrArg₂ (· * ·) (h i.1) (h i.2)
  · simp

theorem r8_second_le (x : Fin 5 → ℂ) (s : Finset (Fin 5)) (i : R8Pair) :
    ‖r8Second s x i‖ ≤ ‖r8Rankin x i‖ := by
  rw [r8Second,r8Rankin,norm_mul,Complex.norm_conj]
  split <;> simp [mul_nonneg]

theorem R8Positive.coeff (h : R8Positive a) (l : ℕ) :
    ‖r8Coeff a l‖ = ∑ d ∈ (univ : Finset R8Pair).piAntidiag l, ∏ i, ‖a i‖ ^ d i := by
  have he : r8Coeff a l =
      ((∑ d ∈ (univ : Finset R8Pair).piAntidiag l, ∏ i, ‖a i‖ ^ d i : ℝ) : ℂ) := by
    rw [r8Coeff,Complex.ofReal_sum]
    apply sum_congr rfl
    intro d hd
    rw [Complex.ofReal_prod]
    exact prod_congr rfl fun i _ => by rw [Complex.ofReal_pow,← h i]
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

theorem r8_coeff_mono {b : R8Pair → ℂ} (hb : R8Positive b) (h : ∀ i, ‖a i‖ ≤ ‖b i‖) (l : ℕ) :
    ‖r8Coeff a l‖ ≤ ‖r8Coeff b l‖ := by
  rw [hb.coeff,r8Coeff]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro d hd
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h i) _)

theorem r8_entry_real {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i)
    (l : ℕ) (i : ι) :
    (v i)^l ≤ ∑ d ∈ (univ : Finset ι).piAntidiag l, ∏ i, (v i)^d i := by
  let d : ι → ℕ := fun z => if z = i then l else 0
  have hd : d ∈ (univ : Finset ι).piAntidiag l := by simp [d,mem_piAntidiag]
  have he : ∏ z, (v z) ^ d z = (v i)^l := by
    rw [prod_eq_single_of_mem i (mem_univ _)]
    · simp [d]
    · intro j _ hj
      simp [d,hj]
  rw [← he]
  exact single_le_sum (f := fun d : ι → ℕ => ∏ i, (v i)^d i)
    (fun _ _ => prod_nonneg fun i _ => pow_nonneg (hv i) _) hd

theorem R8Positive.entry (h : R8Positive a) (l : ℕ) (i : R8Pair) :
    ‖a i‖^l ≤ ‖r8Coeff a l‖ := by
  rw [h.coeff]
  exact r8_entry_real (fun i => ‖a i‖) (fun _ => norm_nonneg _) l i

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8LocalWeight

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r8_card_anti {ι : Type} [Fintype ι] [DecidableEq ι] (l : ℕ) :
    ((univ : Finset ι).piAntidiag l).card ≤ (l+1)^Fintype.card ι := by
  let S := (univ : Finset ι).piAntidiag l
  have hd (d : S) (i : ι) : d.val i ≤ l := by
    have he := (Finset.mem_piAntidiag.mp d.property).1
    exact (single_le_sum (f := d.val) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq he
  let F : S → ι → Fin (l+1) := fun d i => ⟨d.val i,Nat.lt_succ_of_le (hd d i)⟩
  have hi : Function.Injective F := by
    intro x y he
    apply Subtype.ext
    exact funext fun i => congrArg Fin.val (congrFun he i)
  have h := Fintype.card_le_of_injective F hi
  rwa [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at h

theorem r8_coeff_unit {a : R8Pair → ℂ} (h : ∀ i, ‖a i‖ ≤ 1) (l : ℕ) :
    ‖r8Coeff a l‖ ≤ ((l:ℝ)+1)^25 := by
  have hc := r8_card_anti (ι := R8Pair) l
  rw [show Fintype.card R8Pair = 25 by simp [R8Pair]] at hc
  rw [r8Coeff]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ (univ : Finset R8Pair).piAntidiag l, (1:ℝ) := by
      apply sum_le_sum
      intro d hd
      rw [norm_prod]
      exact prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (h i))
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul,mul_one]; exact_mod_cast hc

theorem r8_geometric_shift (m : ℕ) :
    Summable (fun j : ℕ => ((j:ℝ)+2)^m * (1/2:ℝ)^j) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one m (by norm_num : ‖(1/2:ℝ)‖ < 1)
  have hh := (h.comp_injective (show Function.Injective (fun n : ℕ => n+2) by
    intro a b h; exact Nat.add_right_cancel h)).mul_left 4
  convert hh using 1
  funext j
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_ofNat,pow_add]
  ring

theorem r8_tempered_summable (N m : ℕ) {σ : ℝ} (hs : 1 < σ) :
    Summable (fun z : R8Good N × ℕ =>
      ((z.2:ℝ)+2)^m / ((z.1.1:ℝ)^σ)^(z.2+1)) := by
  have ht : Summable (fun p : R8Good N => 1 / (p.1:ℝ)^σ) :=
    (Real.summable_one_div_nat_rpow.mpr hs).subtype _
  have hm := ht.mul_of_nonneg (r8_geometric_shift m) (fun _ => by positivity)
    (fun _ => by positivity)
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ hm
  rintro ⟨p,j⟩
  have hp : (2:ℝ) ≤ p.1 := by exact_mod_cast p.2.1.two_le
  have hpp : 2 ≤ (p.1:ℝ)^σ := hp.trans (Real.self_le_rpow_of_one_le (by linarith) hs.le)
  have hi : 1/(p.1:ℝ)^σ ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hpp
  change ((j:ℝ)+2)^m / ((p.1:ℝ)^σ)^(j+1) ≤
    1/(p.1:ℝ)^σ * (((j:ℝ)+2)^m * (1/2:ℝ)^j)
  calc
    _ = 1/(p.1:ℝ)^σ * (((j:ℝ)+2)^m * (1/(p.1:ℝ)^σ)^j) := by
      rw [pow_succ,one_div_pow,one_div,one_div,div_eq_mul_inv,mul_inv]
      ring
    _ ≤ _ := by gcongr

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8LocalEuler

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r8_second_majorant {α β : ℂ} (hp : α*β=1) (hr : conj (α+β) = α+β)
    (s : Finset (Fin 5)) (j : ℕ) :
    ‖r8Coeff (r8Second s (r8Fourth α β)) (j+1)‖ ≤
      ((j:ℝ)+2)^25 + ‖r8Coeff (r8Rankin (r8Fourth α β)) (j+1)‖ := by
  rcases r8_fourth_cases hp hr with ⟨ha,hb⟩ | hpos
  · refine le_add_of_le_of_nonneg ?_ (norm_nonneg _)
    have hu (i : R8Pair) : ‖r8Second s (r8Fourth α β) i‖ ≤ 1 := by
      refine (r8_second_le _ _ _).trans ?_
      simp [r8Rankin,r8_fourth_unit ha hb]
    simpa only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using
      r8_coeff_unit hu (j+1)
  · exact le_add_of_nonneg_of_le (by positivity) (r8_coeff_mono hpos.rankin (r8_second_le _ _) _)

theorem r8_second_log_majorant {α β : ℂ} (hp : α*β=1) (hr : conj (α+β) = α+β)
    (s : Finset (Fin 5)) (j : ℕ) :
    ‖∑ i, r8Second s (r8Fourth α β) i ^ (j+1)‖ / ((j:ℝ)+1) ≤
      25 * (1 + ‖r8Coeff (r8Rankin (r8Fourth α β)) (j+1)‖) := by
  refine (div_le_self (norm_nonneg _) (le_add_of_nonneg_left (by positivity))).trans ?_
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : R8Pair, (1 + ‖r8Coeff (r8Rankin (r8Fourth α β)) (j+1)‖) := by
      apply sum_le_sum
      intro i hi
      rw [norm_pow]
      refine (pow_le_pow_left₀ (norm_nonneg _) (r8_second_le _ _ _) _).trans ?_
      rcases r8_fourth_cases hp hr with ⟨ha,hb⟩ | hpos
      · simp [r8Rankin,r8_fourth_unit ha hb]
      · exact le_add_of_nonneg_of_le zero_le_one (hpos.rankin.entry _ i)
    _ = _ := by simp [R8Pair,mul_add]

structure R8FourthSystem (N : ℕ) (t : ℝ) where
  α : ℕ → ℂ
  β : ℕ → ℂ
  det : ∀ p : R8Good N, α p.1 * β p.1 = 1
  real : ∀ p : R8Good N, conj (α p.1+β p.1) = α p.1+β p.1
  trace : α 2+β 2 = (t:ℂ)
  rankin : R8Absolute N (fun p => r8Rankin (r8Fourth (α p) (β p)))

variable {N : ℕ} {t : ℝ} (x : R8FourthSystem N t)

def R8FourthSystem.second (s : ℕ → Finset (Fin 5)) (p : ℕ) :=
  r8Second (s p) (r8Fourth (x.α p) (x.β p))

theorem R8FourthSystem.absolute (s : ℕ → Finset (Fin 5)) :
    R8Absolute N (x.second s) := by
  intro σ hs
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _
    ((r8_tempered_summable N 25 hs).add (x.rankin σ hs))
  rintro ⟨p,j⟩
  simp only [second, ← add_div]
  exact div_le_div_of_nonneg_right
    (r8_second_majorant (x.det p) (x.real p) (s p.1) j) (by positivity)

theorem R8FourthSystem.log_absolute (s : ℕ → Finset (Fin 5)) :
    R8LogAbsolute N (x.second s) := by
  intro σ hs
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _
    (((r8_tempered_summable N 0 hs).add (x.rankin σ hs)).mul_left 25)
  rintro ⟨p,j⟩
  simp only [second,pow_zero, ← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (r8_second_log_majorant (x.det p) (x.real p) (s p.1) j) (by positivity)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8LocalPower

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

 
 
def R8PowerEstimate (f : ℕ → ℝ) (D : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∃ᶠ l : ℕ in atTop,
    f l ≤ C * ((2:ℝ)^(2*D+ε:ℝ))^l

theorem R8PowerEstimate.root {f : ℕ → ℝ} {D x c : ℝ}
    (h : R8PowerEstimate f D) (hc : 0 < c) (hlo : ∀ l : ℕ, c*x^l ≤ f l) :
    x ≤ (2:ℝ)^(2*D:ℝ) := by
  by_contra! hx
  have hx' : 0 < x := lt_trans (by positivity) hx
  have hlt := Real.log_lt_log (by positivity) hx
  rw [Real.log_rpow (by norm_num)] at hlt
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let ε := (Real.log x / Real.log 2 - 2*D)/2
  have hε : 0 < ε := half_pos (sub_pos.mpr ((lt_div_iff₀ hl).mpr hlt))
  have hεx : (2:ℝ)^(2*D+ε:ℝ) < x := by
    rw [← Real.log_lt_log_iff (by positivity) hx',Real.log_rpow (by norm_num)]
    apply (lt_div_iff₀ hl).mp
    dsimp [ε] at *
    linarith
  obtain ⟨C,hC⟩ := h ε hε
  have hr := (one_lt_div (by positivity)).mpr hεx
  have hE := (tendsto_pow_atTop_atTop_of_one_lt hr).eventually (eventually_gt_atTop (C/c))
  obtain ⟨l,h₁,h₂⟩ := (hC.and_eventually hE).exists
  rw [div_pow,div_lt_div_iff₀ hc (by positivity),mul_comm _ c] at h₂
  exact (not_lt_of_ge ((hlo l).trans h₁)) h₂

def r8Extreme (α β : ℂ) : Fin 5 := if ‖α‖ < ‖β‖ then 4 else 0

theorem r8_extreme_value (α β : ℂ) :
    ‖r8Fourth α β (r8Extreme α β)‖ = max ‖α‖ ‖β‖ ^ 4 := by
  unfold r8Extreme
  split
  · rename_i h
    simp [r8Fourth,max_eq_right h.le]
  · rename_i h
    simp [r8Fourth,max_eq_left (le_of_not_gt h)]

theorem r8_diagonal_power {s : Finset (Fin 5)} {x : Fin 5 → ℂ}
    (hx : R8Positive x) {i : Fin 5} (hi : i ∈ s) (l : ℕ) :
    (‖x i‖^2)^l ≤ ‖r8Coeff (r8Second s x) l‖ := by
  simpa [r8Second,hi,sq] using (hx.second s).entry l (i,i)

theorem r8_satake_of_power {α β : ℂ} {t : ℝ} (hp : α*β=1) (ht : α+β = (t:ℂ))
    {s : Finset (Fin 5)} (hi : r8Extreme α β ∈ s)
    (h : R8PowerEstimate (fun l => ‖r8Coeff (r8Second s (r8Fourth α β)) l‖)
      (r8Delta s.card)) : R7Satake t := by
  refine ⟨α,β,hp,ht,?_⟩
  apply max_le_iff.mp
  rcases r8_fourth_cases hp (by rw [ht,Complex.conj_ofReal]) with ⟨ha,hb⟩|hx
  · rw [ha,hb,max_self]
    exact Real.one_le_rpow (by norm_num) (by norm_num)
  have hc : s.card ≤ 5 := by simpa using s.card_le_univ
  have hpow := h.root (x := ‖r8Fourth α β (r8Extreme α β)‖^2) zero_lt_one
    (fun l => by rw [one_mul]; exact r8_diagonal_power hx hi l)
  rw [r8_extreme_value, ← pow_mul] at hpow
  apply le_of_pow_le_pow_left₀ (show (4*2:ℕ) ≠ 0 by decide) (by positivity)
  rw [← Real.rpow_mul_natCast (by norm_num)]
  exact hpow.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
    push_cast
    linarith [r8_delta_upper hc]))

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8LocalMellin

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open MeasureTheory Real

def r8GammaLog (b z : ℝ) := b*z - π*exp (-z)

variable {ι : Type} [Fintype ι]

def r8Integrand (a : ℝ) (b : ι → ℝ) (t : ℝ) (z : ι → ℝ) : ℝ :=
  exp (r8GammaLog a (t - ∑ i, z i) + ∑ i, r8GammaLog (b i) (z i))

def r8Mellin (a : ℝ) (b : ι → ℝ) (t : ℝ) : ℝ :=
  (∫ z : ι → ℝ, r8Integrand a b t z) / 2

theorem r8_gamma_majorant {b S : ℝ} (hs : b+1 ≤ S) (z : ℝ) :
    r8GammaLog b z ≤ S*z + (S+1-b)^2 - |z| := by
  unfold r8GammaLog
  rcases le_total 0 z with hz|hz
  · rw [abs_of_nonneg hz]
    nlinarith only [mul_le_mul_of_nonneg_right hs hz,sq_nonneg (S+1-b),
      mul_pos pi_pos (exp_pos (-z))]
  · rw [abs_of_nonpos hz]
    have h : (-z/2)^2 ≤ π * exp (-z) := by
      calc
        _ ≤ exp (-z/2)^2 := pow_le_pow_left₀ (by linarith)
          (by linarith [add_one_le_exp (-z/2)]) _
        _ = exp (-z) := by rw [sq,← Real.exp_add]; congr 1; ring
        _ ≤ _ := le_mul_of_one_le_left (exp_pos _).le (by linarith [pi_gt_three])
    nlinarith only [sq_nonneg (S+1-b+z/2), h]

theorem r8_decay_integrable : Integrable (fun z : ℝ => exp (-|z|)) := by
  rw [← integrableOn_univ,← Set.Iic_union_Ioi (a := (0:ℝ)),integrableOn_union]
  constructor
  · apply (integrableOn_exp_Iic 0).congr_fun _ measurableSet_Iic
    intro z hz
    dsimp
    rw [abs_of_nonpos (Set.mem_Iic.mp hz),neg_neg]
  · apply (integrableOn_exp_neg_Ioi 0).congr_fun _ measurableSet_Ioi
    intro z hz
    dsimp
    rw [abs_of_nonneg (Set.mem_Ioi.mp hz).le]

theorem r8_integrable (a : ℝ) (b : ι → ℝ) (t : ℝ) :
    Integrable (r8Integrand a b t) := by
  let S := |a|+1 + ∑ i, |b i|
  have hs : a+1 ≤ S := add_le_add_left (le_abs_self a) 1 |>.trans
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _))
  have hb (i : ι) : b i + 1 ≤ S := by
    have h := single_le_sum (f := fun j => |b j|) (fun _ _ => abs_nonneg _) (mem_univ i)
    unfold S
    linarith [abs_nonneg a,le_abs_self (b i)]
  let C := S*t + (S+1-a)^2 + ∑ i, (S+1-b i)^2
  have hi : Integrable (fun z : ι → ℝ => ∏ i, exp (-|z i|)) :=
    Integrable.fintype_prod (f := fun _ : ι => fun z : ℝ => exp (-|z|))
      (μ := fun _ => volume) (fun _ => r8_decay_integrable)
  have hcont : Continuous (r8Integrand a b t) := by unfold r8Integrand r8GammaLog; fun_prop
  apply (hi.const_mul (exp C)).mono' hcont.aestronglyMeasurable
  apply ae_of_all
  intro z
  rw [r8Integrand,Real.norm_eq_abs,abs_of_pos (exp_pos _),
    ← Real.exp_sum,← Real.exp_add,Real.exp_le_exp]
  have hsum := sum_le_sum (s := univ) (fun i _ => r8_gamma_majorant (hb i) (z i))
  rw [sum_sub_distrib,sum_add_distrib,← Finset.mul_sum] at hsum
  unfold C
  rw [sum_neg_distrib]
  linarith only [hsum, r8_gamma_majorant hs (t - ∑ i, z i), abs_nonneg (t - ∑ i, z i)]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8LocalArch

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open MeasureTheory Real
variable {ι : Type} [Fintype ι]

theorem r8_gamma_cube (b z : ℝ) (hz : z ∈ Set.Icc (-1:ℝ) 0) :
    -|b| - π*exp 1 ≤ r8GammaLog b z := by
  have h₁ : |b*z| ≤ |b| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨hz.1,hz.2.trans zero_le_one⟩)
  have h₂ : exp (-z) ≤ exp 1 := Real.exp_le_exp.mpr (by linarith [hz.1])
  exact sub_le_sub (by linarith [neg_le_abs (b*z)]) (mul_le_mul_of_nonneg_left h₂ pi_pos.le)

theorem r8_mellin_lower {a : ℝ} (ha : 0 ≤ a) (b : ι → ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → c*exp (a*t) ≤ r8Mellin a b t := by
  let C := -π + ∑ i, (-|b i| - π*exp 1)
  refine ⟨exp C / 2,by positivity,?_⟩
  intro t ht
  let B := Set.Icc (-1 : ι → ℝ) 0
  have hm : volume.real B = 1 := by
    rw [Measure.real, Real.volume_Icc_pi_toReal (fun i => by simp)]
    simp
  have hcp : IntegrableOn (fun _ : ι → ℝ => exp C * exp (a*t)) B :=
    integrableOn_const (isCompact_Icc.measure_lt_top.ne)
  have hi := r8_integrable a b t
  unfold r8Mellin
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ = ∫ _ : ι → ℝ in B, exp C * exp (a*t) := by
      rw [setIntegral_const,hm,one_smul]
    _ ≤ ∫ z : ι → ℝ in B, r8Integrand a b t z := by
      apply setIntegral_mono_on hcp hi.integrableOn measurableSet_Icc
      intro z hz
      have hp : ∑ i, z i ≤ 0 := sum_nonpos fun i _ => hz.2 i
      have ht' : t ≤ t - ∑ i, z i := by linarith
      have hh : exp (-(t-∑ i, z i)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (ht.trans ht'))
      have hs := sum_le_sum (s := univ) (fun i _ => r8_gamma_cube (b i) (z i) ⟨hz.1 i,hz.2 i⟩)
      rw [r8Integrand,← Real.exp_add,Real.exp_le_exp]
      unfold C r8GammaLog at *
      linarith only [hs,mul_le_mul_of_nonneg_left ht' ha,mul_le_mul_of_nonneg_left hh pi_pos.le]
    _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ (fun _ => (exp_pos _).le))

def r8ArchTerm (a : ℝ) (b : ι → ℝ) (l : ℕ) := r8Mellin a b (2*l*log 2)

theorem r8_arch_of_power {a D : ℝ} (ha : 0 ≤ a) (b : ι → ℝ)
    (h : R8PowerEstimate (r8ArchTerm a b) D) : a ≤ D := by
  obtain ⟨c,hc,hlo⟩ := r8_mellin_lower ha b
  have hpow : (2:ℝ)^(2*a:ℝ) ≤ (2:ℝ)^(2*D:ℝ) := by
    apply h.root hc
    intro l
    rw [Real.rpow_def_of_pos (by norm_num),← Real.exp_nat_mul,
      show (l:ℝ)*(log 2*(2*a)) = a*(2*l*log 2) by ring]
    exact hlo _ (by positivity)
  have hle := (Real.rpow_le_rpow_left_iff (show (1:ℝ) < 2 by norm_num)).mp hpow
  linarith

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8LocalCore

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open scoped UpperHalfPlane
open BilateralLocal BilateralLocal.Petersson

def r8Two (N : ℕ) (hN : Odd N) : R8Good N :=
  ⟨2,Nat.prime_two,hN.not_two_dvd_nat⟩

def r8ArchTail (w : Finset (Fin 5)) :=
  {i : R8Pair // i.1 ∈ w ∧ i.2 ∈ w ∧ i.1 ≤ i.2 ∧ i ≠ (0,0)}

instance (w : Finset (Fin 5)) : Fintype (r8ArchTail w) := by
  unfold r8ArchTail
  infer_instance

 
 
def r8ArchRoot (u : ℝ) (w : Finset (Fin 5)) (i : r8ArchTail w) :=
  (4 - ((i.val.1.val:ℝ) + i.val.2.val))*u

theorem r8_satake_tempered {t : ℝ} (h : |t| ≤ 2) : R7Satake t := by
  have hq : 0 ≤ 1 - (t/2)^2 := by nlinarith [(abs_le.mp h).1,(abs_le.mp h).2]
  let α : ℂ := ⟨t/2,Real.sqrt (1 - (t/2)^2)⟩
  have hu : ‖α‖ = 1 := by
    have hh : ‖α‖^2 = 1 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      change t/2*(t/2) + Real.sqrt _*Real.sqrt _ = 1
      rw [Real.mul_self_sqrt hq]
      ring
    nlinarith [norm_nonneg α]
  have hp := Real.one_le_rpow (show (1:ℝ) ≤ 2 by norm_num) (show (0:ℝ) ≤ 7/64 by norm_num)
  refine ⟨α,conj α,?_,?_,hu.trans_le hp,(Complex.norm_conj _).trans_le (hu.trans_le hp)⟩
  · rw [Complex.mul_conj,← Complex.sq_norm,hu]; norm_num
  · apply Complex.ext <;> simp [α] <;> ring

variable {N : ℕ} {t : ℝ}

theorem r8_satake_of_power' {α β : ℂ} {t : ℝ} (hp : α*β=1) (ht : α+β = (t:ℂ))
    {s : Finset (Fin 5)} (hi : r8Extreme α β ∈ s)
    (h : R8PowerEstimate (fun l => ‖r8Coeff (r8Second s (r8Fourth α β)) l‖)
      (7/16)) : R7Satake t := by
  refine ⟨α,β,hp,ht,?_⟩
  apply max_le_iff.mp
  rcases r8_fourth_cases hp (by rw [ht,Complex.conj_ofReal]) with ⟨ha,hb⟩|hx
  · rw [ha,hb,max_self]
    exact Real.one_le_rpow (by norm_num) (by norm_num)
  have hpow := h.root (x := ‖r8Fourth α β (r8Extreme α β)‖^2) zero_lt_one
    (fun l => by rw [one_mul]; exact r8_diagonal_power hx hi l)
  rw [r8_extreme_value, ← pow_mul] at hpow
  apply le_of_pow_le_pow_left₀ (show (4*2:ℕ) ≠ 0 by decide) (by positivity)
  rw [← Real.rpow_mul_natCast (by norm_num)]
  exact hpow.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
    push_cast
    norm_num))

def R8FiniteSparse (N : ℕ) (t : ℝ) : Prop :=
  |t| ≤ 2 ∨ ∃ (x : R8FourthSystem N t) (s : ℕ → Finset (Fin 5)),
    r8Extreme (x.α 2) (x.β 2) ∈ s 2 ∧
    (R8Absolute N (x.second s) → R8LogAbsolute N (x.second s) →
      R8PowerEstimate (fun l => ‖r8Coeff (x.second s 2) l‖) (7/16))

def R8ArchSparse (N : ℕ) (t u : ℝ) : Prop :=
  u = 0 ∨ ∃ (x : R8FourthSystem N t) (s : ℕ → Finset (Fin 5)) (w : Finset (Fin 5)),
    0 ∈ w ∧ (R8Absolute N (x.second s) → R8LogAbsolute N (x.second s) →
      R8PowerEstimate (r8ArchTerm (4*u) (r8ArchRoot u w)) (7/16))

theorem r8_satake_sparse (hN : Odd N) (h : R8FiniteSparse N t) : R7Satake t := by
  rcases h with h | ⟨x,s,hi,hh⟩
  · exact r8_satake_tempered h
  have ht := hh (x.absolute s) (x.log_absolute s)
  exact r8_satake_of_power' (x.det (r8Two N hN)) x.trace hi ht

theorem r8_arch_sparse {u : ℝ} (hu : 0 ≤ u) (h : R8ArchSparse N t u) : u ≤ 7/64 := by
  rcases h with h | ⟨x,s,w,_,hh⟩
  · linarith
  have hv := r8_arch_of_power (by positivity) _ (hh (x.absolute s) (x.log_absolute s))
  linarith

structure R8LocalSparse : Prop where
  hol : ∀ N k : ℕ, Odd N → 2 ≤ k → ∀ f : PeterssonCuspSpace N k, f ≠ 0 →
    ∀ t : ℝ, holEigen f t → R8FiniteSparse N t
  maass : ∀ N : ℕ, Odd N → ∀ (f : ℍ → ℂ) (t u s : ℝ),
    R7Cusp N f t u s → R8FiniteSparse N t ∧ R8ArchSparse N t s

theorem r8_local_of_sparse (h : R8LocalSparse) : R7Local where
  hol N k hn hk f hf t he := r8_satake_sparse hn (h.hol N k hn hk f hf t he)
  maass N hn f t u s h' := by
    obtain ⟨h₁,h₂⟩ := h.maass N hn f t u s h'
    exact ⟨r8_satake_sparse hn h₁, r8_arch_sparse h'.range.1 h₂⟩

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8LocalSeries

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

abbrev R8Factors (N : ℕ) := {v : Finset (R8Good N × ℕ) //
  Set.InjOn (fun i => i.1.1) (v : Set (R8Good N × ℕ))}

variable {N : ℕ}

def r8Number (v : R8Factors N) := ∏ i ∈ v.val, i.1.1 ^ (i.2+1)

def r8Dirichlet (a : ℕ → R8Pair → ℂ) (v : R8Factors N) :=
  ∏ i ∈ v.val, r8Coeff (a i.1.1) (i.2+1)

theorem r8_number_pos (v : R8Factors N) : 0 < r8Number v :=
  prod_pos (fun i _ => pow_pos i.1.2.1.pos _)

theorem r8_factor_dvd (v : R8Factors N) {i : R8Good N × ℕ} (hi : i ∈ v.val) :
    i.1.1 ∣ r8Number v :=
  (dvd_pow_self i.1.1 (Nat.succ_ne_zero i.2)).trans (dvd_prod_of_mem _ hi)

def r8One (N : ℕ) : R8Factors N := ⟨∅,by simp⟩

theorem r8_number_one (N : ℕ) : r8Number (r8One N) = 1 := by simp [r8Number,r8One]

theorem r8_number_eq_one (v : R8Factors N) (h : r8Number v = 1) : v = r8One N := by
  apply Subtype.ext
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  exact i.1.2.1.not_dvd_one (h ▸ r8_factor_dvd v hi)

def r8TwoPower (hN : Odd N) (l : ℕ) : R8Factors N :=
  ⟨{(r8Two N hN,l-1)},by simp⟩

theorem r8_number_two (hN : Odd N) {l : ℕ} (hl : 0 < l) :
    r8Number (r8TwoPower hN l) = 2^l := by
  simp [r8Number,r8TwoPower,r8Two,Nat.sub_add_cancel hl]

theorem r8_number_eq_two (hN : Odd N) {l : ℕ} (hl : 0 < l) (v : R8Factors N)
    (h : r8Number v = 2^l) : v = r8TwoPower hN l := by
  have he (i : R8Good N × ℕ) (hi : i ∈ v.val) : i.1.1 = 2 :=
    (Nat.prime_dvd_prime_iff_eq i.1.2.1 Nat.prime_two).mp
      (i.1.2.1.dvd_of_dvd_pow (h ▸ r8_factor_dvd v hi : i.1.1 ∣ 2^l))
  obtain ⟨i,hi⟩ := show v.val.Nonempty by
    by_contra! hh
    rw [r8Number,hh,prod_empty] at h
    exact (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hl.ne').ne h
  have hv : v.val = {i} := by
    apply eq_singleton_iff_unique_mem.mpr
    exact ⟨hi,fun j hj => v.2 hj hi ((he j hj).trans (he i hi).symm)⟩
  rw [r8Number,hv,prod_singleton,he i hi] at h
  have hk := Nat.pow_right_injective (by decide : 1 < (2:ℕ)) h
  apply Subtype.ext
  rw [hv]
  exact congrArg singleton (Prod.ext (Subtype.ext (he i hi)) (by simp [← hk]))

theorem r8_factor_summable {ι : Type} [DecidableEq ι] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : Summable w) :
    Summable (fun s : Finset ι => ∏ i ∈ s, w i) := by
  apply summable_of_sum_le (c := Real.exp (∑' i, w i)) (fun _ => prod_nonneg fun i _ => hw i)
  intro U
  let v := U.biUnion id
  calc
    _ ≤ ∑ s ∈ v.powerset, ∏ i ∈ s, w i := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => prod_nonneg fun i _ => hw i)
      exact fun s h => mem_powerset.mpr (subset_biUnion_of_mem id h)
    _ = ∏ i ∈ v, (1 + w i) := (prod_one_add _).symm
    _ ≤ Real.exp (∑ i ∈ v, w i) := Real.prod_one_add_le_exp_sum v hw
    _ ≤ _ := Real.exp_le_exp.mpr (hs.sum_le_tsum _ fun i _ => hw i)

theorem R8Absolute.global {a : ℕ → R8Pair → ℂ} (ha : R8Absolute N a)
    {σ : ℝ} (hs : 1 < σ) :
    Summable (fun v : R8Factors N => ‖r8Dirichlet a v‖ / (r8Number v:ℝ)^σ) := by
  have hh := (r8_factor_summable (fun _ => by positivity) (ha σ hs)).subtype
    (fun v => Set.InjOn (fun i : R8Good N × ℕ => i.1.1) (v : Finset (R8Good N × ℕ)))
  refine hh.congr fun v => ?_
  simp only [Function.comp_apply,r8Dirichlet,r8Number,norm_prod,prod_div_distrib,Nat.cast_prod,Nat.cast_pow]
  rw [← Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
  congr 1
  apply prod_congr rfl
  intro i hi
  rw [← Real.rpow_mul_natCast (by positivity),mul_comm,Real.rpow_natCast_mul (by positivity)]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8LocalPrimes

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r8Primes (j : ℕ) := (Ico (2^j) (2^(j+1))).filter Nat.Prime

theorem r8_prime_blocks :
    ¬Summable (fun j : ℕ => ((r8Primes j).card:ℝ) / 2^j) := by
  intro h
  apply not_summable_one_div_on_primes
  apply summable_of_sum_le (c := ∑' j : ℕ, ((r8Primes j).card:ℝ) / 2^j)
  · intro p
    simp [Set.indicator_apply]; split <;> positivity
  intro u
  let v := u.filter Nat.Prime
  have hv : ∀ p ∈ v, Nat.log 2 p ∈ v.image (Nat.log 2) := fun _ hp => mem_image_of_mem _ hp
  have he : ∑ p ∈ u, ({p : ℕ | p.Prime}.indicator (fun p => 1/(p:ℝ))) p =
      ∑ p ∈ v, 1/(p:ℝ) := by simp [v,sum_filter,Set.indicator_apply]
  rw [he, ← sum_fiberwise_of_maps_to hv]
  refine le_trans ?_ (h.sum_le_tsum (v.image (Nat.log 2)) (fun _ _ => by positivity))
  apply sum_le_sum
  intro j hj
  have hsub : (v.filter (fun p => Nat.log 2 p = j)) ⊆ r8Primes j := by
    intro p hp
    obtain ⟨hp₀,rfl⟩ := mem_filter.mp hp
    have hpr := (mem_filter.mp hp₀).2
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hpr.ne_zero,
      Nat.lt_pow_succ_log_self (by decide) _⟩,hpr⟩
  calc
    _ ≤ ∑ p ∈ r8Primes j, 1/(p:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ _ ∈ r8Primes j, (1:ℝ)/2^j := by
      refine sum_le_sum (fun p hp => one_div_le_one_div_of_le (by positivity) ?_)
      exact_mod_cast (mem_Ico.mp (mem_filter.mp hp).1).1
    _ = _ := by simp [div_eq_mul_inv]

theorem r8_rich_blocks {η : ℝ} (hη : 0 < η) :
    ∃ᶠ j : ℕ in atTop, ((2:ℝ)^(1-η:ℝ))^j ≤ ((r8Primes j).card:ℝ) := by
  by_contra h
  have hs := summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (show (1:ℝ) < 2 by norm_num) (neg_neg_of_pos hη))
  apply r8_prime_blocks
  apply summable_of_isBigO_nat hs
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [not_frequently.mp h] with j hj
  rw [one_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity),div_le_iff₀ (by positivity),← mul_pow]
  refine (le_of_not_ge hj).trans_eq ?_
  rw [sub_eq_neg_add,Real.rpow_add (by norm_num),Real.rpow_one]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8LocalHits

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r8Hits (j n d : ℕ) := ((r8Primes j).filter (fun q => n^4 ≡ d^4 [MOD q])).card

theorem r8_hits_diag (j n : ℕ) : r8Hits j n n = (r8Primes j).card := by
  simp [r8Hits,Nat.ModEq.refl]

theorem r8_hits_symm (j n d : ℕ) : r8Hits j n d = r8Hits j d n := by
  unfold r8Hits
  congr 1
  apply filter_congr
  exact fun _ _ => ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩

theorem r8_hits_le {j n d : ℕ} (h : n < d) :
    r8Hits j n d ≤ (d^4-n^4).divisors.card := by
  have hp := Nat.pow_lt_pow_left h (show (4:ℕ) ≠ 0 by decide)
  apply card_le_card
  intro q hq
  exact Nat.mem_divisors.mpr ⟨(Nat.modEq_iff_dvd' hp.le).mp (mem_filter.mp hq).2,
    Nat.sub_ne_zero_of_lt hp⟩

theorem r8_divisor_loss {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℕ, a ≠ 0 → a ≤ b^4 →
      (a.divisors.card:ℝ) ≤ C * (b:ℝ)^η := by
  obtain ⟨B,hB⟩ := exists_nat_gt (4/η)
  have hp : (0:ℝ) < B := lt_trans (by positivity) hB
  have hb : 0 < B := by exact_mod_cast hp
  refine ⟨(B:ℝ)^(2^B:ℕ),by positivity,?_⟩
  intro a b ha h
  refine (card_divisors_le_rpow B a hb ha).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hb' : (1:ℝ) ≤ b := by
    have h₁ : 0 < b := Nat.pos_of_ne_zero (by intro hz; simp [hz] at h; exact ha h)
    exact_mod_cast h₁
  calc
    _ ≤ ((b:ℝ)^4)^(1/(B:ℝ):ℝ) := Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_natCast_mul (by positivity)]
      refine Real.rpow_le_rpow_of_exponent_le hb' ?_
      push_cast
      rw [← mul_div_assoc,mul_one,div_le_iff₀ hp]
      linarith [(div_lt_iff₀ hη).mp hB]

theorem r8_hits_off {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j X n d : ℕ, 0 < n → 0 < X → d ≤ X → n ≠ d →
      (r8Hits j n d:ℝ) ≤ C * ((X:ℝ)*n)^η := by
  obtain ⟨C,hC,h⟩ := r8_divisor_loss hη
  refine ⟨C,hC,?_⟩
  intro j X n d hn hX hd hnd
  rw [← Nat.cast_mul]
  rcases lt_or_gt_of_ne hnd with h'|h'
  · have h₁ := h _ (X*n) (Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_left h' (show (4:ℕ) ≠ 0 by decide)))
        ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left (hd.trans (Nat.le_mul_of_pos_right _ hn)) _))
    exact (Nat.cast_le.mpr (r8_hits_le h')).trans h₁
  · rw [r8_hits_symm]
    have h₁ := h _ (X*n) (Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_left h' (show (4:ℕ) ≠ 0 by decide)))
        ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hX) _))
    exact (Nat.cast_le.mpr (r8_hits_le h')).trans h₁

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8LocalWindow

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open MeasureTheory Real

def R8Window (T : ℝ) (W : ℕ → ℕ → ℝ) : Prop :=
  ∀ σ : ℝ, T < σ → ∃ C : ℝ, 0 ≤ C ∧ ∀ X n : ℕ, 0 < X → 0 < n →
    |W X n| ≤ C * ((X:ℝ)/n)^σ

theorem r8_finite_window : R8Window 1 r5Weight := by
  intro σ hs
  refine ⟨(5/2:ℝ)^σ, by positivity,?_⟩
  intro X n hX hn
  rw [abs_of_nonneg (r5_weight_nonneg X n)]
  by_cases hz : r5Weight X n = 0
  · rw [hz]; positivity
  have hd := (r5DispersionTest_support hz).2
  have hp : (0:ℝ) < X := by exact_mod_cast hX
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [←Real.mul_rpow (by norm_num) (by positivity),← mul_div_assoc]
  exact (r5DispersionTest_mem_unit _).2.trans
    (Real.one_le_rpow ((one_le_div hn').mpr ((div_le_iff₀ hp).mp hd)) (by linarith))

theorem r8_gamma_fine {b S δ : ℝ} (hs : b+δ ≤ S) (z : ℝ) :
    r8GammaLog b z ≤ S*z + (S+δ-b)^2 - δ*|z| := by
  unfold r8GammaLog
  rcases le_total 0 z with hz|hz
  · rw [abs_of_nonneg hz]
    nlinarith only [mul_le_mul_of_nonneg_right hs hz,sq_nonneg (S+δ-b),
      mul_pos pi_pos (exp_pos (-z))]
  · rw [abs_of_nonpos hz]
    have h : (-z/2)^2 ≤ π * exp (-z) := by
      calc
        _ ≤ exp (-z/2)^2 := pow_le_pow_left₀ (by linarith)
          (by linarith [add_one_le_exp (-z/2)]) _
        _ = exp (-z) := by rw [sq,← Real.exp_add]; congr 1; ring
        _ ≤ _ := le_mul_of_one_le_left (exp_pos _).le (by linarith [pi_gt_three])
    nlinarith only [sq_nonneg (S+δ-b+z/2), h]

theorem r8_mellin_majorant {ι : Type} [Fintype ι] {a S : ℝ} (ha : a < S)
    (b : ι → ℝ) (hb : ∀ i, b i ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |r8Mellin a b t| ≤ C * exp (S*t) := by
  let δ := S-a
  have hδ : 0 < δ := sub_pos.mpr ha
  have hs : a+δ ≤ S := by unfold δ; linarith
  have hi : Integrable (fun z : ℝ => exp (-(δ*|z|))) := by
    simpa only [abs_mul,abs_of_pos hδ] using r8_decay_integrable.comp_mul_left' hδ.ne'
  let f (z : ι → ℝ) := ∏ i, exp (-(δ*|z i|))
  have hf : Integrable f := Integrable.fintype_prod
    (f := fun _ : ι => fun z : ℝ => exp (-(δ*|z|))) (μ := fun _ => volume) (fun _ => hi)
  let U := (S+δ-a)^2 + ∑ i, (S+δ-b i)^2
  have hp : 0 ≤ ∫ z, f z := integral_nonneg (fun _ => prod_nonneg fun _ _ => (exp_pos _).le)
  refine ⟨exp U * (∫ z, f z) / 2, by positivity,?_⟩
  intro t
  have hm : r8Integrand a b t ≤ (fun z => exp (S*t + U) * f z) := by
    intro z
    dsimp only [r8Integrand,f]
    rw [← Real.exp_sum,← Real.exp_add,Real.exp_le_exp,sum_neg_distrib]
    have hsum := sum_le_sum (s := univ) (fun i _ =>
      r8_gamma_fine ((add_le_add_left (hb i) δ).trans hs) (z i))
    rw [sum_sub_distrib,sum_add_distrib,← Finset.mul_sum] at hsum
    unfold U
    linarith only [hsum, r8_gamma_fine hs (t - ∑ i, z i),
      mul_nonneg hδ.le (abs_nonneg (t - ∑ i, z i))]
  unfold r8Mellin
  rw [abs_of_nonneg (show 0 ≤ (∫ z, r8Integrand a b t z) / 2 from div_nonneg (integral_nonneg (fun _ => (exp_pos _).le)) (by norm_num))]
  have hu := integral_mono (r8_integrable a b t) (hf.const_mul _) hm
  rw [integral_const_mul,Real.exp_add] at hu
  linarith only [hu]

def r8RealWindow (u : ℝ) (w : Finset (Fin 5)) (X n : ℕ) :=
  r8Mellin (4*u) (r8ArchRoot u w) (2 * log ((X:ℝ)/n))

theorem r8_real_window {u : ℝ} (hu : 0 ≤ u) (w : Finset (Fin 5)) :
    R8Window (max 1 (8*u)) (r8RealWindow u w) := by
  intro σ hs
  have ha : 4*u < σ/2 := by linarith [lt_of_le_of_lt (le_max_right _ _) hs]
  have hb (i : r8ArchTail w) : r8ArchRoot u w i ≤ 4*u := by
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hu
  obtain ⟨C,hC,h⟩ := r8_mellin_majorant ha _ hb
  refine ⟨C,hC,?_⟩
  intro X n hX hn
  rw [r8RealWindow,Real.rpow_def_of_pos (by positivity),
    show log ((X:ℝ)/n) * σ = σ/2*(2 * log ((X:ℝ)/n)) by ring]
  exact h _

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8LocalAmplifier

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {N : ℕ} {a : ℕ → R8Pair → ℂ} {W : ℕ → ℕ → ℝ} {T : ℝ}

def r8AmpRow (a : ℕ → R8Pair → ℂ) (W : ℕ → ℕ → ℝ) (j X d : ℕ) (v : R8Factors N) :=
  (r8Hits j (r8Number v) d:ℂ) * (W X (r8Number v):ℂ) * r8Dirichlet a v

def r8Amplifier (N : ℕ) (a : ℕ → R8Pair → ℂ) (W : ℕ → ℕ → ℝ) (j X d : ℕ) :=
  ∑' v : R8Factors N, r8AmpRow a W j X d v

theorem r8_majorant_algebra {X n : ℝ} (hX : 0 < X) (hn : 0 < n) (A B η T Z : ℝ) :
    A * (X*n)^η * (B*(X/n)^(T+2*η)) * Z =
      A*B * X^(T+3*η) * (Z / n^(T+η)) := by
  rw [Real.mul_rpow hX.le hn.le,Real.div_rpow hX.le hn.le,Real.rpow_add hX,
    Real.rpow_add hn,Real.rpow_add hX,Real.rpow_add hn]
  have h₂ (x : ℝ) (hx : 0 < x) : x^(2*η) = x^η*x^η := by rw [two_mul,Real.rpow_add hx]
  rw [h₂ X hX,h₂ n hn,show (3:ℝ)*η = 2*η+η by ring,Real.rpow_add hX,h₂ X hX]
  field_simp

theorem r8_amp_minor (a : ℕ → R8Pair → ℂ) (hW : R8Window T W) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j X d : ℕ, 0 < X → d ≤ X → ∀ v : R8Factors N, r8Number v ≠ d →
      ‖r8AmpRow a W j X d v‖ ≤
        C * (X:ℝ)^(T+3*η) * (‖r8Dirichlet a v‖ / (r8Number v:ℝ)^(T+η)) := by
  obtain ⟨A,hA,hq⟩ := r8_hits_off hη
  obtain ⟨B,hB,hw⟩ := hW (T+2*η) (by linarith)
  refine ⟨A*B,by positivity,?_⟩
  intro j X d hX hd v hv
  have hn := r8_number_pos v
  rw [r8AmpRow,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    ←r8_majorant_algebra (by exact_mod_cast hX) (by exact_mod_cast hn)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hq j X _ d hn hX hd hv)
    (hw X _ hX hn) (abs_nonneg _) (by positivity)) (norm_nonneg _)

theorem r8_amp_recover {ι : Type} [DecidableEq ι] (i : ι) {f : ι → ℂ} {g : ι → ℝ}
    (hg : Summable g) (hgn : ∀ j, 0 ≤ g j) (hf : ∀ j, j ≠ i → ‖f j‖ ≤ g j) :
    ‖f i‖ ≤ ‖∑' j, f j‖ + ∑' j, g j := by
  let h (j : ι) := if j = i then (0:ℂ) else f j
  have hh (j : ι) : ‖h j‖ ≤ g j := by
    unfold h
    split
    · rw [norm_zero]
      apply hgn
    · exact hf j (by assumption)
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hh hg
  have he : Summable f := by
    apply hs.of_norm.congr_cofinite
    filter_upwards [eventually_cofinite_ne i] with j hj using if_neg hj
  rw [he.tsum_eq_add_tsum_ite i]
  have ht := (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hh hg)
  have hn := norm_sub_le (f i + ∑' j, h j) (∑' j, h j)
  rw [add_sub_cancel_right] at hn
  exact hn.trans (add_le_add le_rfl ht)

theorem r8_amp_lower (ha : R8Absolute N a) (hW : R8Window T W)
    (hT : 1 ≤ T) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j X d : ℕ, 0 < X → d ≤ X → ∀ v : R8Factors N,
      (∀ w : R8Factors N, r8Number w = d → w = v) →
      ‖r8AmpRow a W j X d v‖ ≤ ‖r8Amplifier N a W j X d‖ + C*(X:ℝ)^(T+3*η) := by
  obtain ⟨A,hA,h⟩ := r8_amp_minor (N := N) a hW hη
  let g (v : R8Factors N) := ‖r8Dirichlet a v‖ / (r8Number v:ℝ)^(T+η)
  have hg : Summable g := ha.global (by linarith : 1 < T+η)
  have hp : 0 ≤ ∑' v, g v := tsum_nonneg fun _ => by dsimp [g]; positivity
  refine ⟨A*(∑' v, g v),by positivity,?_⟩
  intro j X d hX hd v hv
  classical
  have hu := r8_amp_recover v (f := r8AmpRow a W j X d)
    (hg.mul_left (A*(X:ℝ)^(T+3*η))) (fun _ => by dsimp [g]; positivity)
    (fun w hw => h j X d hX hd w (fun he => hw (hv w he)))
  rw [tsum_mul_left,mul_right_comm A] at hu
  exact hu

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8LocalBalance

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r8Height (j : ℕ) : ℕ := 2^(8*j)

theorem r8_height_pos (j : ℕ) : 0 < r8Height j := by unfold r8Height; positivity

def R8Mean (N : ℕ) (a : ℕ → R8Pair → ℂ) (W : ℕ → ℕ → ℝ) (T : ℝ) (d : ℕ → ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop,
    ‖r8Amplifier N a W j (r8Height j) (d (r8Height j))‖ ≤ C*(r8Height j:ℝ)^(T+η)

theorem r8_height_balance (T ε : ℝ) (j : ℕ) :
    (r8Height j:ℝ)^(T+3*(ε/4)) =
      ((2:ℝ)^(1-2*ε:ℝ))^j * ((2:ℝ)^(2*(T/2-1/16)+ε:ℝ))^(8*j) := by
  have hp : (0:ℝ) < 2 := by norm_num
  rw [r8Height,Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast_mul hp.le,
    ← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
  push_cast
  congr 1
  ring

theorem r8_power_of_count {T : ℝ} {f : ℕ → ℝ}
    (h : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop,
      ((r8Primes j).card:ℝ) * f (8*j) ≤ C*(r8Height j:ℝ)^(T+3*η)) :
    R8PowerEstimate f (T/2-1/16) := by
  intro ε hε
  obtain ⟨C,hC,hj⟩ := h (ε/4) (by positivity)
  refine ⟨C,frequently_atTop.mpr ?_⟩
  intro m
  obtain ⟨j,hj₁,hj₂,hj₃⟩ := ((r8_rich_blocks (show 0 < 2*ε by positivity)).and_eventually
    (hj.and (eventually_ge_atTop m))).exists
  refine ⟨8*j,by omega,?_⟩
  have hp : 0 < ((r8Primes j).card:ℝ) := lt_of_lt_of_le (by positivity) hj₁
  apply le_of_mul_le_mul_left _ hp
  rw [r8_height_balance,mul_left_comm] at hj₂
  exact hj₂.trans (mul_le_mul_of_nonneg_right hj₁ (by positivity))

variable {N : ℕ} {a : ℕ → R8Pair → ℂ} {W : ℕ → ℕ → ℝ} {T : ℝ} {d : ℕ → ℕ}

theorem R8Mean.power (h : R8Mean N a W T d) (ha : R8Absolute N a)
    (hW : R8Window T W) (hT : 1 ≤ T) {f : ℕ → ℝ}
    (hdiag : ∀ j : ℕ, 0 < j → d (r8Height j) ≤ r8Height j ∧
      ∃ v : R8Factors N, (∀ w : R8Factors N, r8Number w = d (r8Height j) → w = v) ∧
        ((r8Primes j).card:ℝ) * f (8*j) ≤
          ‖r8AmpRow a W j (r8Height j) (d (r8Height j)) v‖) :
    R8PowerEstimate f (T/2-1/16) := by
  apply r8_power_of_count
  intro η hη
  obtain ⟨A,hA,hmean⟩ := h (3*η) (by positivity)
  obtain ⟨B,hB,hlow⟩ := r8_amp_lower ha hW hT hη
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [hmean,eventually_gt_atTop 0] with j hj hj'
  obtain ⟨hd,v,hv,hv'⟩ := hdiag j hj'
  rw [add_mul]
  exact hv'.trans ((hlow j _ _ (r8_height_pos _) hd v hv).trans (add_le_add hj le_rfl))

theorem r8_finite_mean (hN : Odd N) (h : R8Mean N a r5Weight 1 id) (ha : R8Absolute N a) :
    R8PowerEstimate (fun l => ‖r8Coeff (a 2) l‖) (7/16) := by
  rw [show (7/16:ℝ) = 1/2-1/16 by norm_num]
  apply h.power ha r8_finite_window le_rfl
  intro j hj
  have hp : 0 < 8*j := by positivity
  refine ⟨le_rfl,r8TwoPower hN (8*j),fun w hw => r8_number_eq_two hN hp w hw,?_⟩
  change _ ≤ ‖r8AmpRow a r5Weight j (r8Height j) (r8Height j) _‖
  have he : r8Number (r8TwoPower hN (8*j)) = r8Height j := r8_number_two hN hp
  have hw : r5Weight (r8Height j) (r8Height j) = 1 := by
    apply r5DispersionTest_eq_one
    rw [div_self (by exact_mod_cast (r8_height_pos j).ne')]
    norm_num
  rw [r8AmpRow,he,r8_hits_diag,hw,Complex.ofReal_one,mul_one,norm_mul,Complex.norm_natCast]
  simp [r8Dirichlet,r8TwoPower,r8Two,Nat.sub_add_cancel hp]

theorem r8_arch_mean {u : ℝ} (hu : 0 ≤ u) {w : Finset (Fin 5)}
    (h : R8Mean N a (r8RealWindow u w) (max 1 (8*u)) (fun _ => 1))
    (ha : R8Absolute N a) : u ≤ 7/64 := by
  have hx : R8PowerEstimate (r8ArchTerm (4*u) (r8ArchRoot u w))
      (max 1 (8*u)/2-1/16) := by
    apply h.power ha (r8_real_window hu w) (le_max_left _ _)
    intro j hj
    refine ⟨r8_height_pos j,r8One N,fun v hv => r8_number_eq_one v hv,?_⟩
    have he : r8RealWindow u w (r8Height j) 1 = r8ArchTerm (4*u) (r8ArchRoot u w) (8*j) := by
      simp only [r8RealWindow,r8Height,Nat.cast_one,div_one,Nat.cast_pow,Nat.cast_ofNat,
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

/- Source module R8Local

-/
section
open Finset Filter
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open scoped UpperHalfPlane
open BilateralLocal BilateralLocal.Petersson

 
 
def R8FiniteTransfer (N : ℕ) (t : ℝ) : Prop :=
  2 < |t| → ∃ (x : R8FourthSystem N t) (s : ℕ → Finset (Fin 5)),
    r8Extreme (x.α 2) (x.β 2) ∈ s 2 ∧
    (R8Absolute N (x.second s) → R8LogAbsolute N (x.second s) →
      R8Mean N (x.second s) r5Weight 1 id)

 

 
def R8ArchTransfer (N : ℕ) (t u : ℝ) : Prop :=
  0 < u → ∃ (x : R8FourthSystem N t) (s : ℕ → Finset (Fin 5)) (w : Finset (Fin 5)),
    0 ∈ w ∧ (R8Absolute N (x.second s) → R8LogAbsolute N (x.second s) →
      R8Mean N (x.second s) (r8RealWindow u w) (max 1 (8*u)) (fun _ => 1))

structure R8Transfer : Prop where
  hol : ∀ N k : ℕ, Odd N → 2 ≤ k → ∀ f : PeterssonCuspSpace N k, f ≠ 0 →
    ∀ t : ℝ, holEigen f t → R8FiniteTransfer N t
  maass : ∀ N : ℕ, Odd N → ∀ (f : ℍ → ℂ) (t u s : ℝ),
    R7Cusp N f t u s → R8FiniteTransfer N t ∧ R8ArchTransfer N t s

theorem R8FiniteTransfer.out {N : ℕ} {t : ℝ} (h : R8FiniteTransfer N t) (hN : Odd N) :
    R7Satake t := by
  apply r8_satake_sparse hN
  rcases le_or_gt |t| 2 with ht|ht
  · exact Or.inl ht
  obtain ⟨x,s,hi,hmean⟩ := h ht
  exact Or.inr ⟨x,s,hi,fun ha hl => r8_finite_mean hN (hmean ha hl) ha⟩

theorem R8ArchTransfer.out {N : ℕ} {t u : ℝ} (h : R8ArchTransfer N t u) :
    u ≤ 7/64 := by
  rcases le_or_gt u 0 with hu|hu
  · linarith
  obtain ⟨x,s,w,_,hmean⟩ := h hu
  exact r8_arch_mean hu.le (hmean (x.absolute s) (x.log_absolute s)) (x.absolute s)

theorem r8_local_of_transfer (h : R8Transfer) : R7Local where
  hol N k hn hk f hf t he := (h.hol N k hn hk f hf t he).out hn
  maass N hn f t u s h' := by
    obtain ⟨h₁,h₂⟩ := h.maass N hn f t u s h'
    exact ⟨h₁.out hn,h₂.out⟩

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9WeakEnd

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

set_option maxHeartbeats 1200000 in
theorem r9_all_boxes {A : ℝ} {L : ℕ} (hA : 0 ≤ A) (h : R9Local) (hk : R7Kuznetsov A L) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k : ℕ, R6BoxInput D L k := by
  obtain ⟨C₀,hC₀,hφ⟩ := r6_box_profile_uniform 4 4
  obtain ⟨D,hD,hb⟩ := r7_kernel_envelope_of_profile hC₀ hφ L hA
  refine ⟨D,hD,?_⟩
  intro k N C e ρ σ z hn hN hc hC he he' ho hρ hσ hr hr' hs hz hz' hodd hcop hlevel
    t τ ht hτ U V hU hV hu hur hvr hX S T hS hT
  let X := xScale ρ σ k C U V
  let Y := dualScale τ e σ C N U
  have hx : 0 < X := xScale_pos hρ.pos hσ.pos k (by positivity) hS.pos hT.pos
  have ha : |τ*t| = 1 := by rcases ht with rfl|rfl <;> rcases hτ with rfl|rfl <;> norm_num
  have : NeZero (ρ*(z*σ)) := ⟨hodd.pos.ne'⟩
  obtain ⟨p⟩ := hk ρ (z*σ) hρ (hodd.of_dvd_nat (dvd_mul_left _ _)) hcop _ ha
  let _ := p.mΩ
  let _ := p.mS
  obtain ⟨W,hw,hi,hw',hB⟩ := hb X Y hx
  have h₁ := fun i => (p.modeL i).out_weak hodd h
  have h₂ := fun i => (p.modeR i).out_weak hodd h
  have hεL := p.left.sign
  have hεR := p.right.sign
  refine ⟨p.Ω,p.mΩ,p.mS,p.μd,p.μc,p.ν,p.B,p.B',p.t,p.a,p.u,p.εL,p.εR,
    fun ξ i => r7Transform X Y (p.K i) ξ,W,fun i => (h₁ i).2.2,fun i => (h₂ i).2.2,
    p.discL,p.discR,p.cut,p.bands,by intro hz₁;simp [hz₁] at hεL,by intro hz₂;simp [hz₂] at hεR,⟨p.left.analysis⟩,⟨p.right.analysis⟩,
    fun i => (h₁ i).1,fun i => (h₁ i).2.1,fun ξ => (r7_trace_profile p hρ.pos hx Y ξ).1,
    hw,hi,?_,?_,hw'⟩
  · intro ξ j
    rw [r7_bessel_eq k hρ.pos hσ.pos hz' hc hS.pos hT.pos]
    filter_upwards [p.kernel j X hx] with i hi
    exact hB j (p.a i) (p.K i) hi ξ
  · intro ξ m hm n hnt
    exact (r7_trace_profile p hρ.pos hx Y ξ).2 m (2^k*n) (Nat.pos_of_ne_zero (hS.ne_zero hm))
      (Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero (hT.ne_zero hnt)))

theorem r9_local_and_trace (h : R9Local)
    (hk : ∃ A : ℝ, 0 ≤ A ∧ ∃ L : ℕ, R7Kuznetsov A L) : Frozen := by
  obtain ⟨A,hA,L,hK⟩ := hk
  obtain ⟨D,hD,hd⟩ := r9_all_boxes hA h hK
  exact frozen_of_box hD (Eventually.of_forall hd)

namespace R8Spectrum

variable {Ω : Type} [MeasurableSpace Ω] (p : R8Spectrum Ω)
  {r s : ℕ} [NeZero (r*s)] {ε εL εR εD εD' : ℤ}
  {B B' : Ω → ℕ → ℂ} {t : Ω → ℝ}

theorem parameter_weak (hn : Odd (r*s)) (hl : R9Local)
    (hm : ∀ i, R7ModePair (r*s) (B i) (B' i) (t i) (p.a i)) (i : Ω) :
    p.a i ≤ 1/9 :=
  (((R7ModePair.split hn (hm i)).1.out_weak hn hl).1).2

def classicalWeak [MeasurableSingletonClass Ω] (hn : Odd (r*s)) (hl : R9Local)
    (hm : ∀ i, R7ModePair (r*s) (B i) (B' i) (t i) (p.a i))
    (dL : p.Expansion (r*s) εD B) (dR : p.Expansion (r*s) εD' B')
    (hD : εD ≠ 0) (hD' : εD' ≠ 0)
    (wL : R7Synthesis (r*s) εL p.ν p.u B) (wR : R7Synthesis (r*s) εR p.ν p.u B')
    (hf : p.Formula r s ε B B') : R7Classical r s ε := by
  have ha := p.parameter_weak hn hl hm
  refine ⟨Ω,inferInstance,inferInstance,p.μd,p.μc,p.ν,B,B',t,p.a,p.u,εL,εR,p.K ε,hm,
    dL.discrete hD ha,dR.discrete hD' ha,r7_wave_cut_le p.ν p.u,
    r7_wave_cut_upper p.ν p.mu,wL,wR,p.K_meas_exp ε,p.kernel ε ha,?_⟩
  intro _ X hx φ hφ hs m n hm' hn'
  rw [p.total]
  exact hf X hx φ hφ hs m n hm' hn'

end R8Spectrum

theorem r9_to_classical (hl : R9Local) (ht : R8Trace) : R7ClassicalTrace := by
  intro r s hr hs hc ε he h0
  obtain ⟨D,hg,hi⟩ := ht r s hr hs hc ε he
  let _ := D.mΩ
  let _ := D.mS
  have hn : Odd (r*s) := hr.mul hs
  obtain ⟨t,hm⟩ := D.a.channels.modes he D.j D.a.modes
  obtain ⟨⟨wL⟩,⟨wR⟩⟩ := D.a.synthesis he hg
  have hD : ε ≠ 0 := by intro h; simp [h] at he
  refine ⟨D.p.classicalWeak hn hl hm D.j.d (D.j.right he) one_ne_zero hD wL wR ?_⟩
  intro X hx φ hd hφ m n hp hq
  rw [← r8_matrix_geom,hi _ (r8_test_log hx hd hφ) m n hp hq]
  exact D.p.series_eq (D.p.parameter_weak hn hl hm) D.j.d (D.j.right he)
    one_ne_zero hD wL wR ε hx hd hφ hp hq (r8_transform_log hx hφ)

 
 
theorem frozen_of_weak_inversion (hl : R9Local) (ht : R8Trace) : Frozen :=
  r9_local_and_trace hl (r7_kuznetsov_of_classical (r9_to_classical hl ht))

theorem frozen_of_transfer (hl : R8Transfer) (ht : R8Trace) : Frozen :=
  frozen_of_inversion (r8_local_of_transfer hl) ht

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9SpecCore

-/
section
open MeasureTheory Filter Set
open scoped UpperHalfPlane ComplexConjugate Topology
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section

namespace R9MS

def osc (n t : ℝ) := Complex.exp (↑(2*Real.pi*t*n)*Complex.I)
def pole (n t : ℝ) := osc n t / ((t:ℂ)*Complex.I)
def powers (A B C D : ℝ → ℝ → ℂ) (n : ℝ) (p : ℝ × ℝ) :=
  A p.1 p.2 * pole n (p.2-p.1) + B p.1 p.2 * pole n (p.1-p.2) +
  C p.1 p.2 * pole n (p.1+p.2) + D p.1 p.2 * pole n (-(p.1+p.2))

def core (N : ℕ) (F G : ℝ → ℍ → ℂ) (K : Set ℍ) (p : ℝ × ℝ) :=
  ∫ z in K, G p.2 z * conj (F p.1 z) ∂levelMeasure N

structure LocalFamily (F : ℝ → ℍ → ℂ) : Prop where
  meas : Measurable (Function.uncurry F)
  bound : ∀ u v : ℝ, 0 < u → ∀ K : Set ℍ, IsCompact K →
    ∃ C : ℝ, ∀ t ∈ Icc u v, ∀ z ∈ K, ‖F t z‖ ≤ C

structure Boundary (N : ℕ) (F G : ℝ → ℍ → ℂ) (k : ℂ) (u v : ℝ) where
  K : ℕ → Set ℍ
  compact : ∀ n, IsCompact (K n)
  mono : Monotone K
  cover : (⋃ n, K n) = univ
  A : ℝ → ℝ → ℂ
  B : ℝ → ℝ → ℂ
  C : ℝ → ℝ → ℂ
  D : ℝ → ℝ → ℂ
  diffA : ContDiff ℝ 1 (Function.uncurry A)
  diffB : ContDiff ℝ 1 (Function.uncurry B)
  contC : Continuous (Function.uncurry C)
  contD : Continuous (Function.uncurry D)
  diagA : ∀ x ∈ Icc u v, A x x = k / (2*(Real.pi:ℂ))
  diagB : ∀ x ∈ Icc u v, B x x = k / (2*(Real.pi:ℂ))
  err : ℕ → ℝ
  vanish : Tendsto err atTop (𝓝 0)
  pair : ∀ᶠ n in atTop, ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, x ≠ y →
    ‖core N F G (K n) (x,y) - powers A B C D n (x,y)‖ ≤ err n

end R9MS

structure R9CorePair (N : ℕ) (F G : ℝ → ℍ → ℂ) (k : ℂ) : Prop where
  left : R9MS.LocalFamily F
  right : R9MS.LocalFamily G
  boundary : ∀ u v : ℝ, 0 < u → Nonempty (R9MS.Boundary N F G k u v)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9Flux

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open scoped ContDiff Topology
namespace R9MS
open Set

def edge (x : ℝ) (u : ℂ) (n : ℝ) := u * osc n x
def edgeD (x : ℝ) (u : ℂ) (n : ℝ) := ((2:ℂ)⁻¹+(x:ℂ)*Complex.I)*edge x u n

def singleFlux (x y : ℝ) (u v : ℂ) (n : ℝ) :=
  edge y v n * conj (edgeD x u n) - edgeD y v n * conj (edge x u n)

theorem osc_diff (x y n : ℝ) : osc n y * conj (osc n x) = osc n (y-x) := by
  unfold osc
  rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem single_flux (x y : ℝ) (u v : ℂ) (n : ℝ) (h : y ≠ x) :
    singleFlux x y u v n = ((y:ℂ)^2-(x:ℂ)^2)*(v*conj u)*pole n (y-x) := by
  have h₁ : (y:ℂ) - (x:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  unfold singleFlux edgeD edge pole
  rw [← osc_diff x y n]
  simp only [map_mul,map_add,map_inv₀,map_ofNat,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_sub]
  field_simp [Complex.I_ne_zero]
  ring_nf
  simp [Complex.I_sq]

def value (x : ℝ) (u v : ℂ) (n : ℝ) := edge x u n + edge (-x) v n
def derivEdge (x : ℝ) (u v : ℂ) (n : ℝ) := edgeD x u n + edgeD (-x) v n
def flux (x y : ℝ) (a b c d : ℂ) (n : ℝ) :=
  value y c d n * conj (derivEdge x a b n) - derivEdge y c d n * conj (value x a b n)

theorem flux_split {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≠ y)
    (a b c d : ℂ) (n : ℝ) :
    flux x y a b c d n = ((y:ℂ)^2-(x:ℂ)^2)*
      (c*conj a*pole n (y-x) + d*conj b*pole n (x-y) +
       c*conj b*pole n (x+y) + d*conj a*pole n (-(x+y))) := by
  have he : flux x y a b c d n =
      singleFlux x y a c n + singleFlux (-x) (-y) b d n +
      singleFlux (-x) y b c n + singleFlux x (-y) a d n := by
    simp only [flux,value,derivEdge,singleFlux,map_add]
    ring
  rw [he,single_flux _ _ _ _ _ h.symm,
    single_flux _ _ _ _ _ (show -y ≠ -x by intro hh; exact h.symm (neg_injective hh)),
    single_flux _ _ _ _ _ (by linarith : y ≠ -x),single_flux _ _ _ _ _ (by linarith : -y ≠ x)]
  rw [show -y- -x = x-y by ring,show y- -x=x+y by ring,show -y-x = -(x+y) by ring,
    Complex.ofReal_neg,Complex.ofReal_neg,neg_sq,neg_sq]
  ring

end R9MS

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9Scatter

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open scoped ContDiff Topology
namespace R9MS
open Set

theorem single_flux_diag (x : ℝ) (u v : ℂ) (n : ℝ) :
    singleFlux x x u v n = -2*(x:ℂ)*Complex.I * (v * conj u) := by
  have he : osc n x * conj (osc n x) = 1 := by rw [osc_diff,sub_self];simp [osc]
  simp only [singleFlux,edgeD,edge,map_mul,map_add,map_inv₀,map_ofNat,Complex.conj_ofReal,
    Complex.conj_I]
  linear_combination (-2*(x:ℂ)*Complex.I*v*conj u)*he

theorem single_flux_flip (x : ℝ) (u v : ℂ) (n : ℝ) :
    singleFlux x (-x) u v n = 0 := by
  simp only [singleFlux,edgeD,map_mul,map_add,map_inv₀,map_ofNat,Complex.conj_ofReal,
    Complex.conj_I,Complex.ofReal_neg]
  ring

theorem flux_diagonal (x : ℝ) (a b c d : ℂ) (n : ℝ) :
    flux x x a b c d n = 2*(x:ℂ)*Complex.I*(d*conj b-c*conj a) := by
  have he : flux x x a b c d n =
      singleFlux x x a c n + singleFlux (-x) (-x) b d n +
      singleFlux (-x) x b c n + singleFlux x (-x) a d n := by
    simp only [flux,value,derivEdge,singleFlux,map_add]
    ring
  have h := single_flux_flip (-x) b c n
  rw [neg_neg] at h
  rw [he,single_flux_diag,single_flux_diag,h,single_flux_flip,Complex.ofReal_neg]
  ring

variable {ι : Type*} [Fintype ι]
def pair (a c : ι → ℝ → ℂ) (x y : ℝ) := ∑ i, c i y * conj (a i x)

theorem pair_smooth {a c : ι → ℝ → ℂ}
    (ha : ∀ i, ContDiff ℝ 1 (a i)) (hc : ∀ i, ContDiff ℝ 1 (c i)) :
    ContDiff ℝ 1 (Function.uncurry (pair a c)) := by
  change ContDiff ℝ 1 (fun z : ℝ × ℝ => ∑ i, c i z.2 * conj (a i z.1))
  refine ContDiff.sum (fun i _ => ?_)
  exact ((hc i).comp contDiff_snd).mul
    (Complex.conjCLE.contDiff.comp ((ha i).comp contDiff_fst))

theorem scattering_identity {a b c d : ι → ℝ → ℂ} {x : ℝ} (hx : 0 < x)
    {n : ℝ} (h : ∑ i, flux x x (a i x) (b i x) (c i x) (d i x) n = 0) :
    pair b d x x = pair a c x x := by
  simp only [flux_diagonal,← Finset.mul_sum,Finset.sum_sub_distrib] at h
  have hn : 2*(x:ℂ)*Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne')) Complex.I_ne_zero
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hn)

theorem flux_sum {a b c d : ι → ℝ → ℂ} {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (he : x ≠ y)
    (n : ℝ) : ∑ i, flux x y (a i x) (b i x) (c i y) (d i y) n =
    ((y:ℂ)^2-(x:ℂ)^2)*powers (pair a c) (pair b d) (pair b c) (pair a d) n (x,y) := by
  simp only [flux_split hx hy he,powers,pair,← Finset.mul_sum,Finset.sum_add_distrib,
    ← Finset.sum_mul]
end R9MS

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9SpecPlancherel

-/
section
open Real Set Filter MeasureTheory
open scoped ENNReal SchwartzMap ComplexConjugate FourierTransform InnerProductSpace Topology
namespace Goldbach.Dyadic2k.HighModulus.R9MS
noncomputable section

theorem fourier_ae (f : Lp ℂ 2 (volume:Measure ℝ))
    (hf : Integrable (f : ℝ → ℂ)) : ⇑(𝓕 f : Lp ℂ 2 (volume:Measure ℝ)) =ᵐ[volume] 𝓕 (f : ℝ → ℂ) := by
  have hc : Continuous (𝓕 (f : ℝ → ℂ)) := by
    exact VectorFourier.fourierIntegral_continuous (L := innerₗ ℝ)
      continuous_fourierChar continuous_inner hf
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro g hg hgc
  have hgc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hg' : ContDiff ℝ (↑(⊤:ℕ∞)) (Complex.ofRealCLM ∘ g) := Complex.ofRealCLM.contDiff.comp hg
  let H := hgc'.toSchwartzMap hg'
  have he : (∫ x, 𝓕 H x • f x) = (∫ x, H x • 𝓕 (f : ℝ → ℂ) x) := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      continuous_fourierChar continuous_inner H.integrable hf
  calc
    _ = Lp.toTemperedDistribution (𝓕 f) H := by simp [H]
    _ = (𝓕 (Lp.toTemperedDistribution f)) H := by rw [Lp.fourier_toTemperedDistribution_eq]
    _ = _ := by rw [TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply,he];simp [H]

variable {S T : Set ℝ}

def phase (x t : ℝ) := Complex.exp (↑(-2 * Real.pi * x * t) * Complex.I)
def band (S : Set ℝ) (t : ℝ) := ∫ x in S, phase x t

theorem fourier_indicator (hs : MeasurableSet S) (hS : volume S ≠ ∞) :
    ⇑(𝓕 (indicatorConstLp 2 hs hS (1:ℂ)) : Lp ℂ 2 (volume:Measure ℝ)) =ᵐ[volume] band S := by
  let f := indicatorConstLp 2 hs hS (1:ℂ)
  have he : (f : ℝ → ℂ) =ᵐ[volume] S.indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn
  have hi : Integrable (f : ℝ → ℂ) :=
    ((integrable_indicator_iff hs).mpr (integrableOn_const (C := (1:ℂ)) hS)).congr he.symm
  refine (fourier_ae f hi).trans ?_
  filter_upwards with t
  rw [Real.fourier_real_eq_integral_exp_smul,band,← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  by_cases h : x ∈ S <;> simp [h,hx,phase]

theorem expanding {f : ℝ → ℂ} (hf : Integrable f) :
    Tendsto (fun A : ℝ => ∫ t in Icc (-A) A, f t) atTop (𝓝 (∫ t, f t)) := by
  have hm : Monotone (fun A : ℝ => Icc (-A) A) :=
    fun _ _ h => Set.Icc_subset_Icc (neg_le_neg h) h
  have he : (⋃ A : ℝ, Icc (-A) A) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr ⟨|x|,neg_abs_le _,le_abs_self _⟩
  simpa only [he,Measure.restrict_univ] using
    tendsto_setIntegral_of_monotone (fun _ => measurableSet_Icc) hm hf.integrableOn

theorem band_limit (hs : MeasurableSet S) (ht : MeasurableSet T)
    (hS : volume S ≠ ∞) (hT : volume T ≠ ∞) :
    Tendsto (fun A : ℝ => ∫ t in Icc (-A) A, band T t * conj (band S t))
      atTop (𝓝 (volume.real (S ∩ T) : ℂ)) := by
  let f := indicatorConstLp 2 hs hS (1:ℂ)
  let g := indicatorConstLp 2 ht hT (1:ℂ)
  have he : (fun t => ⟪𝓕 f t, 𝓕 g t⟫_ℂ) =ᵐ[volume] (fun t => band T t * conj (band S t)) := by
    filter_upwards [fourier_indicator hs hS,fourier_indicator ht hT] with t h₁ h₂
    rw [RCLike.inner_apply,h₁,h₂]
  have hi := (L2.integrable_inner (𝓕 f) (𝓕 g)).congr he
  have hlim := expanding hi
  rw [← integral_congr_ae he,← L2.inner_def,Lp.inner_fourier_eq,
    L2.inner_indicatorConstLp_indicatorConstLp hs ht hS hT] at hlim
  simpa [Complex.real_smul] using hlim

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R9SpecWindow

-/
section
open Real Set Filter MeasureTheory
open scoped ENNReal ComplexConjugate Topology
namespace Goldbach.Dyadic2k.HighModulus.R9MS
noncomputable section

def window (n x : ℝ) := ∫ t in Icc (-n) n, phase x t

theorem phase_sub (x y t : ℝ) : phase (y-x) t = phase y t * conj (phase x t) := by
  unfold phase
  rw [← Complex.exp_conj,← Complex.exp_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 1
  push_cast
  ring

theorem window_cont (n : ℝ) : Continuous (window n) := by
  have h : Continuous (fun p : ℝ × ℝ => phase p.1 p.2) := by unfold phase;fun_prop
  exact continuous_parametric_integral_of_continuous h isCompact_Icc

theorem phase_norm (x t : ℝ) : ‖phase x t‖ = 1 := by
  simp [phase,Complex.norm_exp]

theorem phase_int {S : Set ℝ} (hS : volume S ≠ ∞) (t : ℝ) :
    Integrable (fun x => phase x t) (volume.restrict S) := by
  let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hS
  refine (integrable_const (1:ℝ)).mono' (by unfold phase;fun_prop) ?_
  filter_upwards with x
  exact (phase_norm x t).le

variable {S T : Set ℝ}

theorem window_integral (hS : volume S ≠ ∞) (hT : volume T ≠ ∞) (n : ℝ) :
    (∫ p in S ×ˢ T, window n (p.2-p.1)) = ∫ t in Icc (-n) n, band T t * conj (band S t) := by
  let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hS
  let : IsFiniteMeasure (volume.restrict T) := isFiniteMeasure_restrict.mpr hT
  let : IsFiniteMeasure (volume.restrict (Icc (-n) n)) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
  let F (p : ℝ × ℝ) (t : ℝ) := phase (p.2-p.1) t
  have hi : Integrable (Function.uncurry F) (((volume.restrict S).prod (volume.restrict T)).prod
      (volume.restrict (Icc (-n) n))) := by
    have hc : Continuous (Function.uncurry F) := by unfold Function.uncurry F phase;fun_prop
    refine (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable ?_
    filter_upwards with p
    exact (phase_norm _ _).le
  rw [Measure.volume_eq_prod,← Measure.prod_restrict]
  apply (integral_integral_swap (f := F) hi).trans
  apply integral_congr_ae
  filter_upwards with t
  have hp : Integrable (F · t) ((volume.restrict S).prod (volume.restrict T)) := by
    have hc : Continuous (F · t) := by unfold F phase;fun_prop
    refine (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable ?_
    filter_upwards with p
    exact (phase_norm _ _).le
  rw [integral_prod _ hp,band,band,← integral_conj,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [F,phase_sub,integral_mul_const]

theorem window_limit (hs : MeasurableSet S) (ht : MeasurableSet T)
    (hS : volume S ≠ ∞) (hT : volume T ≠ ∞) :
    Tendsto (fun n : ℝ => ∫ p in S ×ˢ T, window n (p.2-p.1))
      atTop (𝓝 (volume.real (S ∩ T) : ℂ)) := by
  simp_rw [window_integral hS hT]
  exact band_limit hs ht hS hT

theorem poles_sum {n x : ℝ} (hn : 0 ≤ n) (hx : x ≠ 0) :
    pole n x + pole n (-x) = (2*(Real.pi:ℂ))*window n x := by
  let z := (x:ℂ)*Complex.I
  let c := -(2*(Real.pi:ℂ))*z
  have hz : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hx) Complex.I_ne_zero
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero
    (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))) hz
  have he (t : ℝ) : (↑(-2 * Real.pi * x * t) : ℂ)*Complex.I = c*(t:ℂ) := by
    unfold c z
    push_cast
    ring
  have ha : c*(n:ℂ) = (↑(2*Real.pi*(-x)*n) : ℂ)*Complex.I := by
    unfold c z
    push_cast
    ring
  have hb : c*((-n:ℝ):ℂ) = (↑(2*Real.pi*x*n) : ℂ)*Complex.I := by
    unfold c z
    push_cast
    ring
  have hw : window n x = (osc n (-x) - osc n x) / c := by
    unfold window phase
    simp_rw [he]
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith),
      integral_exp_mul_complex hc,ha,hb]
    rfl
  rw [hw,pole,pole,Complex.ofReal_neg,neg_mul,div_neg]
  change _ / z + -(_ / z) = _ * (_ / (-(2*(Real.pi:ℂ))*z))
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp
  ring

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R9SpecOsc

-/
section
open Complex Filter MeasureTheory Set
open scoped ComplexConjugate Topology FourierTransform Real
namespace Goldbach.Dyadic2k.HighModulus.R9MS
noncomputable section

private theorem dslope_eq_segment_integral {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (r t : ℝ) :
    dslope f r t = ∫ u in (0 : ℝ)..1, deriv f (r + u * (t - r)) := by
  by_cases h : t = r
  · subst t
    simp [dslope_same]
  have hderiv : ∀ u : ℝ, HasDerivAt (fun v : ℝ => f (r + v * (t - r)))
      ((t - r) • deriv f (r + u * (t - r))) u := by
    intro u
    have hLin : HasDerivAt (fun v : ℝ => r + v * (t - r)) (t - r) u := by
      simpa using ((hasDerivAt_id u).mul_const (t - r)).const_add r
    exact ((hf.differentiable (by norm_num) _).hasDerivAt).scomp u hLin
  have hCont : Continuous (fun u : ℝ => (t - r) • deriv f (r + u * (t - r))) := by
    have hD : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
    fun_prop
  have hFund := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    (hCont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_smul] at hFund
  simp only [one_mul, zero_mul, add_zero, add_sub_cancel] at hFund
  have hEq := (sub_smul_dslope f r t).trans hFund.symm
  simp only [Complex.real_smul] at hEq
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr h)) hEq

theorem continuous_dslope_pairwise {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ 1 F) :
    Continuous (fun p : ℝ × ℝ => dslope (fun x => F (p.1, x)) p.1 p.2) := by
  let d (p : ℝ × ℝ) := (fderiv ℝ F p) (0, 1)
  have hd : Continuous d := (hF.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hderiv (r x : ℝ) : deriv (fun t : ℝ => F (r, t)) x = d (r, x) := by
    have hl : HasDerivAt (fun t : ℝ => (r, t)) (0, 1) x := by
      simpa using (hasDerivAt_const x r).prodMk (hasDerivAt_id x)
    exact (((hF.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt x hl).deriv
  have hS (r : ℝ) : ContDiff ℝ 1 (fun t : ℝ => F (r, t)) :=
    hF.comp (contDiff_const.prodMk contDiff_id)
  have hc : Continuous (fun p : (ℝ × ℝ) × ℝ => d (p.1.1, p.1.1 + p.2 * (p.1.2 - p.1.1))) := by
    fun_prop
  simp_rw [dslope_eq_segment_integral (hS _), hderiv]
  simp only [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact continuous_parametric_integral_of_continuous hc isCompact_Icc

  
theorem osc_limit (F : ℝ × ℝ → ℂ)
    {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    Tendsto (fun L : ℝ => ∫ p : ℝ × ℝ, osc L (a * p.1 + b * p.2) * F p)
      atTop (𝓝 0) := by
  let w : StrongDual ℝ (ℝ × ℝ) := a • ContinuousLinearMap.fst ℝ ℝ ℝ +
    b • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hw (p : ℝ × ℝ) : w p = a * p.1 + b * p.2 := by simp [w]
  have hw₀ : w ≠ 0 := by
    intro he
    have h (p : ℝ × ℝ) : a * p.1 + b * p.2 = 0 := by rw [← hw, he]; rfl
    exact hab.elim (fun ha => ha (by simpa using h (1, 0)))
      (fun hb => hb (by simpa using h (0, 1)))
  let freq (n : ℝ) : StrongDual ℝ (ℝ × ℝ) := (-n) • w
  have h_norm : Tendsto (fun n : ℝ => ‖freq n‖) atTop atTop := by
    refine tendsto_atTop.2 fun B => ?_
    filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop (B/‖w‖)] with n hn hn'
    rw [show freq n = (-n) • w from rfl,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg hn]
    exact (div_le_iff₀ (norm_pos_iff.mpr hw₀)).mp hn'
  have h_freq : Tendsto freq atTop (cocompact (StrongDual ℝ (ℝ × ℝ))) := by
    apply Filter.Tendsto.of_tendsto_comp _ (Filter.comap_cocompact_le continuous_norm)
    exact h_norm.mono_right atTop_le_cocompact
  have hL := (tendsto_integral_exp_smul_cocompact F (volume : Measure (ℝ × ℝ))).comp h_freq
  convert hL using 1
  funext n
  apply integral_congr_ae
  filter_upwards with p
  simp only [Circle.smul_def,Real.fourierChar_apply,osc,freq,smul_apply,smul_eq_mul,hw]
  congr 2
  push_cast
  ring

theorem osc_lim_on {S : Set (ℝ × ℝ)} (hs : MeasurableSet S)
    (F : ℝ × ℝ → ℂ) {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    Tendsto (fun n : ℝ => ∫ p in S, osc n (a*p.1+b*p.2) * F p) atTop (𝓝 0) := by
  refine (tendsto_congr ?_).mpr (osc_limit (S.indicator F) hab)
  intro n
  rw [← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with p
  by_cases hp : p ∈ S <;> simp [hp]

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R9SpecSplit

-/
section
open Set MeasureTheory Filter Complex
open scoped Topology ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus.R9MS
noncomputable section

def divided (A : ℝ → ℝ → ℂ) (p : ℝ × ℝ) := dslope (A p.1) p.1 p.2 / I
def mixed (u : ℝ) (C : ℝ → ℝ → ℂ) (p : ℝ × ℝ) := C p.1 p.2 / ((max u (p.1+p.2) : ℝ) * (I:ℂ))
def wave (a b n : ℝ) (F : ℝ × ℝ → ℂ) (p : ℝ × ℝ) := osc n (a*p.1+b*p.2) * F p

theorem divided_cont {A : ℝ → ℝ → ℂ} (h : ContDiff ℝ 1 (Function.uncurry A)) :
    Continuous (divided A) := (continuous_dslope_pairwise h).div_const _

theorem mixed_cont {u : ℝ} (hu : 0 < u) {C : ℝ → ℝ → ℂ}
    (h : Continuous (Function.uncurry C)) : Continuous (mixed u C) :=
  h.div ((Complex.continuous_ofReal.comp (continuous_const.max
    (continuous_fst.add continuous_snd))).mul continuous_const)
    (fun _ => mul_ne_zero (Complex.ofReal_ne_zero.mpr (hu.trans_le (le_max_left _ _)).ne') I_ne_zero)

theorem wave_cont {F : ℝ × ℝ → ℂ} (a b n : ℝ) (h : Continuous F) :
    Continuous (wave a b n F) := by unfold wave osc;fun_prop

theorem expansion {A : ℝ → ℝ → ℂ} {x y : ℝ} (h : x ≠ y) :
    A x y = A x x + ((y-x:ℝ):ℂ) * dslope (A x) x y := by
  rw [dslope_of_ne _ h.symm,slope_def_module,Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,
    mul_inv_cancel₀ (sub_ne_zero.mpr h.symm),Complex.ofReal_one,one_mul]
  ring

theorem pole_times {x : ℝ} (hx : x ≠ 0) (n : ℝ) :
    (x:ℂ)*pole n x = osc n x / I := by
  have h := Complex.ofReal_ne_zero.mpr hx
  rw [pole]
  field_simp

theorem poles_split {A B : ℝ → ℝ → ℂ} {n x y : ℝ} (hn : 0 ≤ n) (h : x ≠ y)
    {k : ℂ} (ha : A x x = k / (2*(Real.pi:ℂ))) (hb : B x x = k / (2*(Real.pi:ℂ))) :
    A x y*pole n (y-x)+B x y*pole n (x-y) =
      k*window n (y-x) + wave (-1) 1 n (divided A) (x,y) -
      wave 1 (-1) n (divided B) (x,y) := by
  have he := poles_sum hn (sub_ne_zero.mpr h.symm)
  rw [neg_sub] at he
  have hp := pole_times (sub_ne_zero.mpr h.symm) n
  have hq := pole_times (sub_ne_zero.mpr h) n
  have hr : k / (2*(Real.pi:ℂ))*(pole n (y-x)+pole n (x-y)) = k*window n (y-x) := by
    have hπ : 2*(Real.pi:ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
    rw [he,← mul_assoc,div_mul_cancel₀ _ hπ]
  have hd : ((y-x:ℝ):ℂ) = -((x-y:ℝ):ℂ) := by rw [← Complex.ofReal_neg,neg_sub]
  rw [expansion (A:=A) h,expansion (A:=B) h,ha,hb,← hr]
  simp only [wave,divided,one_mul,neg_one_mul,neg_add_eq_sub,← sub_eq_add_neg]
  linear_combination dslope (A x) x y * hp - dslope (B x) x y * hq +
    dslope (B x) x y * pole n (x-y) * hd

theorem powers_split {A B C D : ℝ → ℝ → ℂ} {n x y u : ℝ} (hn : 0 ≤ n) (h : x ≠ y)
    {k : ℂ} (ha : A x x = k / (2*(Real.pi:ℂ))) (hb : B x x = k / (2*(Real.pi:ℂ)))
    (hxy : u ≤ x+y) :
    powers A B C D n (x,y) =
      k*window n (y-x) + wave (-1) 1 n (divided A) (x,y) -
      wave 1 (-1) n (divided B) (x,y) + wave 1 1 n (mixed u C) (x,y) -
      wave (-1) (-1) n (mixed u D) (x,y) := by
  rw [powers,poles_split hn h ha hb]
  simp only [wave,mixed,max_eq_right hxy,one_mul,neg_one_mul,pole,← neg_add,
    Complex.ofReal_neg]
  ring

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R9SpecPowers

-/
section
open Set MeasureTheory Filter
open scoped Topology UpperHalfPlane ComplexConjugate ENNReal
namespace Goldbach.Dyadic2k.HighModulus.R9MS
noncomputable section

theorem off_diag : ∀ᵐ p : ℝ × ℝ, p.1 ≠ p.2 := by
  apply (Measure.ae_prod_iff_ae_ae (isOpen_ne_fun continuous_fst continuous_snd).measurableSet).2
  filter_upwards with x
  have hm : ({x}ᶜ : Set ℝ) ∈ ae volume := compl_mem_ae_iff.mpr (measure_singleton x)
  filter_upwards [hm] with y hy
  exact fun he => hy he.symm

variable {S T : Set ℝ} {u v : ℝ}

theorem vol_box (hs : S ⊆ Icc u v) : volume S ≠ ∞ :=
  ne_top_of_le_ne_top isCompact_Icc.measure_ne_top (measure_mono hs)

theorem integrable_rect {H : ℝ × ℝ → ℂ} (hs : S ⊆ Icc u v)
    (ht : T ⊆ Icc u v) (hc : Continuous H) : IntegrableOn H (S ×ˢ T) :=
  (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono hs ht)

namespace Boundary
variable {N : ℕ} {F G : ℝ → ℍ → ℂ} {k : ℂ} (d : Boundary N F G k u v)

def model (n : ℝ) (p : ℝ × ℝ) :=
  k*window n (p.2-p.1) + wave (-1) 1 n (divided d.A) p -
  wave 1 (-1) n (divided d.B) p + wave 1 1 n (mixed u d.C) p -
  wave (-1) (-1) n (mixed u d.D) p

theorem model_cont (hu : 0 < u) (n : ℝ) : Continuous (d.model n) :=
  ((((continuous_const.mul ((window_cont n).comp (continuous_snd.sub continuous_fst))).add
    (wave_cont _ _ _ (divided_cont d.diffA))).sub (wave_cont _ _ _ (divided_cont d.diffB))).add
    (wave_cont _ _ _ (mixed_cont hu d.contC))).sub (wave_cont _ _ _ (mixed_cont hu d.contD))

theorem model_error (hu : 0 < u) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hs : S ⊆ Icc u v) (ht : T ⊆ Icc u v) :
    ∀ᶠ n in atTop, ∀ᵐ p ∂(volume.restrict (S ×ˢ T)),
      ‖core N F G (d.K n) p - d.model n p‖ ≤ d.err n := by
  filter_upwards [d.pair] with n hn
  filter_upwards [ae_restrict_mem (hS.prod hT),ae_restrict_of_ae off_diag] with p hp h
  have hx := hs hp.1
  have hy := ht hp.2
  have he := hn _ hx _ hy h
  rw [powers_split (by positivity) h (d.diagA _ hx) (d.diagB _ hx)
    (by linarith [hx.1,hy.1] : u ≤ p.1+p.2)] at he
  exact he

theorem model_limit (hu : 0 < u) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hs : S ⊆ Icc u v) (ht : T ⊆ Icc u v) :
    Tendsto (fun n : ℕ => ∫ p in S ×ˢ T, d.model n p)
      atTop (𝓝 (k*(volume.real (S ∩ T):ℂ))) := by
  have hm := hS.prod hT
  have h₀ := (window_limit hS hT (vol_box hs) (vol_box ht)).const_mul k
  have h₁ := osc_lim_on hm (divided d.A) (a := -1) (b := 1) (Or.inr one_ne_zero)
  have h₂ := osc_lim_on hm (divided d.B) (a := 1) (b := -1) (Or.inl one_ne_zero)
  have h₃ := osc_lim_on hm (mixed u d.C) (a := 1) (b := 1) (Or.inl one_ne_zero)
  have h₄ := osc_lim_on hm (mixed u d.D) (a := -1) (b := -1) (Or.inl (neg_ne_zero.mpr one_ne_zero))
  have hh := (((h₀.add h₁).sub h₂).add h₃).sub h₄
  simp only [add_zero,sub_zero] at hh
  refine (tendsto_congr ?_).mpr (hh.comp tendsto_natCast_atTop_atTop)
  intro n
  have hi₀ : IntegrableOn (fun p : ℝ × ℝ => k*window n (p.2-p.1)) (S ×ˢ T) :=
    integrable_rect hs ht (continuous_const.mul ((window_cont n).comp (continuous_snd.sub continuous_fst)))
  have hi₁ := integrable_rect hs ht (wave_cont (-1) 1 n (divided_cont d.diffA))
  have hi₂ := integrable_rect hs ht (wave_cont 1 (-1) n (divided_cont d.diffB))
  have hi₃ := integrable_rect hs ht (wave_cont 1 1 n (mixed_cont hu d.contC))
  have hi₄ := integrable_rect hs ht (wave_cont (-1) (-1) n (mixed_cont hu d.contD))
  have ha := hi₀.add hi₁
  have hb := ha.sub hi₂
  have hc := hb.add hi₃
  unfold model
  erw [integral_sub hc hi₄,integral_add hb hi₃,integral_sub ha hi₂,integral_add hi₀ hi₁,
    integral_const_mul]
  rfl

end Boundary
end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R9SpecSmear

-/
section
open MeasureTheory Set Filter
open scoped UpperHalfPlane ComplexConjugate Topology ENNReal
namespace Goldbach.Dyadic2k.HighModulus.R9MS
open BilateralLocal.Petersson
noncomputable section

variable {S T : Set ℝ} {u v : ℝ} {K : Set ℍ}
    {N : ℕ} {F G : ℝ → ℍ → ℂ} {k : ℂ}

def wavePair (F G : ℝ → ℍ → ℂ) (S T : Set ℝ) (z : ℍ) :=
  (∫ y in T, G y z) * conj (∫ x in S, F x z)

theorem rect_fin (hs : S ⊆ Icc u v) (ht : T ⊆ Icc u v) :
    IsFiniteMeasure (volume.restrict (S ×ˢ T)) :=
  isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top
    (isCompact_Icc.prod isCompact_Icc).measure_ne_top (measure_mono (Set.prod_mono hs ht)))

theorem compact_fin (N : ℕ) (hK : IsCompact K) :
    IsFiniteMeasure ((levelMeasure N).restrict K) :=
  isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top hK.measure_ne_top
    (Measure.restrict_apply_le _ _))

theorem joint_int (N : ℕ) (hF : LocalFamily F) (hG : LocalFamily G)
    (hu : 0 < u) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hs : S ⊆ Icc u v) (ht : T ⊆ Icc u v) (hK : IsCompact K) :
    Integrable (fun p : (ℝ × ℝ) × ℍ => G p.1.2 p.2 * conj (F p.1.1 p.2))
      ((volume.restrict (S ×ˢ T)).prod ((levelMeasure N).restrict K)) := by
  let : IsFiniteMeasure (volume.restrict (S ×ˢ T)) := rect_fin hs ht
  let : IsFiniteMeasure ((levelMeasure N).restrict K) := compact_fin N hK
  obtain ⟨A,hA⟩ := hF.bound u v hu K hK
  obtain ⟨B,hB⟩ := hG.bound u v hu K hK
  have hm : Measurable (fun p : (ℝ × ℝ) × ℍ => G p.1.2 p.2 * conj (F p.1.1 p.2)) :=
    (hG.meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
      (Complex.continuous_conj.measurable.comp
        (hF.meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  refine (integrable_const (B*A)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (hS.prod hT)),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hK.measurableSet)] with p hp hz
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_mul (hB _ (ht hp.2) _ hz) (hA _ (hs hp.1) _ hz) (norm_nonneg _)
    ((norm_nonneg _).trans (hB _ (ht hp.2) _ hz))

theorem wavePair_eq (F G : ℝ → ℍ → ℂ) (S T : Set ℝ) :
    wavePair F G S T = fun z => ∫ p in S ×ˢ T, G p.2 z * conj (F p.1 z) := by
  funext z
  unfold wavePair
  rw [← integral_conj,mul_comm,Measure.volume_eq_prod,← Measure.prod_restrict,
    ← integral_prod_mul (fun x => conj (F x z)) (fun y => G y z)]
  apply integral_congr_ae
  filter_upwards with p
  exact mul_comm _ _

theorem wavePair_int (N : ℕ) (hF : LocalFamily F) (hG : LocalFamily G)
    (hu : 0 < u) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hs : S ⊆ Icc u v) (ht : T ⊆ Icc u v) (hK : IsCompact K) :
    IntegrableOn (wavePair F G S T) K (levelMeasure N) := by
  let : IsFiniteMeasure ((levelMeasure N).restrict K) := compact_fin N hK
  rw [wavePair_eq]
  exact (joint_int N hF hG hu hS hT hs ht hK).integral_prod_right

theorem core_int (N : ℕ) (hF : LocalFamily F) (hG : LocalFamily G)
    (hu : 0 < u) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hs : S ⊆ Icc u v) (ht : T ⊆ Icc u v) (hK : IsCompact K) :
    IntegrableOn (core N F G K) (S ×ˢ T) := by
  let : IsFiniteMeasure ((levelMeasure N).restrict K) := compact_fin N hK
  exact (joint_int N hF hG hu hS hT hs ht hK).integral_prod_left

set_option maxHeartbeats 500000 in
theorem wavePair_core (N : ℕ) (hF : LocalFamily F) (hG : LocalFamily G)
    (hu : 0 < u) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hs : S ⊆ Icc u v) (ht : T ⊆ Icc u v) (hK : IsCompact K) :
    (∫ z in K, wavePair F G S T z ∂levelMeasure N) = ∫ p in S ×ˢ T, core N F G K p := by
  let : IsFiniteMeasure ((levelMeasure N).restrict K) := compact_fin N hK
  rw [wavePair_eq]
  exact (integral_integral_swap (μ := volume.restrict (S ×ˢ T)) (ν := (levelMeasure N).restrict K) (f := fun (p : ℝ × ℝ) (z : ℍ) => G p.2 z * conj (F p.1 z))
    (joint_int N hF hG hu hS hT hs ht hK)).symm

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R9SpecLimit

-/
section
open MeasureTheory Set Filter
open scoped UpperHalfPlane ComplexConjugate Topology
namespace Goldbach.Dyadic2k.HighModulus.R9MS
open BilateralLocal.Petersson
noncomputable section

variable {S T : Set ℝ} {u v : ℝ}
    {N : ℕ} {F G : ℝ → ℍ → ℂ} {k : ℂ}

namespace Boundary

theorem trunc_limit (d : Boundary N F G k u v) (hF : LocalFamily F) (hG : LocalFamily G)
    (hu : 0 < u) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hs : S ⊆ Icc u v) (ht : T ⊆ Icc u v) :
    Tendsto (fun n => ∫ z in d.K n, wavePair F G S T z ∂levelMeasure N) atTop
      (𝓝 (k * (volume.real (S ∩ T) : ℂ))) := by
  let : IsFiniteMeasure (volume.restrict (S ×ˢ T)) := rect_fin hs ht
  let M := (volume.restrict (S ×ˢ T)).real univ
  have hz : Tendsto (fun n => d.err n * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using d.vanish.mul_const M
  let E (n : ℕ) := ∫ p in S ×ˢ T, core N F G (d.K n) p - d.model n p
  have he : Tendsto E atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
    filter_upwards [d.model_error hu hS hT hs ht] with n hn
    exact norm_integral_le_of_norm_le_const hn
  have h := he.add (d.model_limit hu hS hT hs ht)
  rw [zero_add] at h
  apply h.congr'
  filter_upwards with n
  unfold E
  rw [wavePair_core N hF hG hu hS hT hs ht (d.compact n),
    integral_sub (core_int N hF hG hu hS hT hs ht (d.compact n))
      (integrable_rect hs ht (d.model_cont hu n)),sub_add_cancel]

theorem aeCover (d : Boundary N F G k u v) : AECover (levelMeasure N) atTop d.K := by
  refine ⟨?_,fun n => (d.compact n).measurableSet⟩
  filter_upwards with z
  have h : z ∈ ⋃ n, d.K n := d.cover.symm ▸ mem_univ _
  obtain ⟨j,hj⟩ := mem_iUnion.mp h
  exact (eventually_ge_atTop j).mono fun _ hn => d.mono hn hj

end Boundary

theorem full_energy (hF : R9CorePair N F F 1) (hu : 0 < u)
    (hS : MeasurableSet S) (hs : S ⊆ Icc u v) :
    Integrable (wavePair F F S S) (levelMeasure N) := by
  obtain ⟨d⟩ := hF.boundary u v hu
  have hi (n : ℕ) := wavePair_int N hF.left hF.right hu hS hS hs hs (d.compact n)
  apply d.aeCover.integrable_of_integral_norm_tendsto (volume.real S) hi
  have h := d.trunc_limit hF.left hF.right hu hS hS hs hs
  rw [one_mul,inter_self] at h
  have hr := (Complex.continuous_re.tendsto _).comp h
  rw [Complex.ofReal_re] at hr
  apply hr.congr'
  filter_upwards with n
  change (∫ z in d.K n, wavePair F F S S z ∂levelMeasure N).re = _
  rw [← RCLike.re_to_complex,← integral_re (hi n)]
  apply integral_congr_ae
  filter_upwards with z
  rw [wavePair,Complex.mul_conj,← Complex.sq_norm]
  rw [RCLike.re_to_complex,Complex.ofReal_re,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]

end
end Goldbach.Dyadic2k.HighModulus.R9MS
end

/- Source module R9SpecGram

-/
section
open MeasureTheory Set Filter
open scoped UpperHalfPlane ComplexConjugate Topology
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson R9MS
noncomputable section

variable {S T : Set ℝ} {u v : ℝ} {N : ℕ} {F G : ℝ → ℍ → ℂ} {k : ℂ}

theorem r9_core_gram (hF : R9CorePair N F F 1) (hG : R9CorePair N G G 1)
    (h : R9CorePair N F G k) {S T : Set ℝ} {u v : ℝ}
    (hu : 0 < u) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hs : S ⊆ Icc u v) (ht : T ⊆ Icc u v) :
    (∫ z, (∫ y in T, G y z) * conj (∫ x in S, F x z) ∂levelMeasure N) =
      k * (volume.real (S ∩ T) : ℂ) := by
  obtain ⟨d⟩ := h.boundary u v hu
  apply d.aeCover.integral_eq_of_tendsto _ _ (d.trunc_limit h.left h.right hu hS hT hs ht)
  have hi := (full_energy hG hu hT ht).norm.add (full_energy hF hu hS hs).norm
  have hm : Measurable (wavePair F G S T) :=
    (h.right.meas.stronglyMeasurable.integral_prod_left' (μ := volume.restrict T)).measurable.mul
      (Complex.continuous_conj.measurable.comp
        (h.left.meas.stronglyMeasurable.integral_prod_left' (μ := volume.restrict S)).measurable)
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards with z
  simp only [wavePair,Pi.add_apply,norm_mul,Complex.norm_conj]
  nlinarith [sq_nonneg (‖∫ y in T, G y z‖ - ‖∫ x in S, F x z‖)]

end
end Goldbach.Dyadic2k.HighModulus
end

