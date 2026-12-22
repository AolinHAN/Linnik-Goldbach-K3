import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part004
import Conjectures.Goldbach.GrhProgressionError


/- Source module R7SpecUniqueness

-/
section
open Complex Filter MeasureTheory Set UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

def negWave (m : ℤ) (x : ℝ) : ℂ :=
  Complex.exp ((-(m:ℂ)*(2*Real.pi*Complex.I))*(x:ℂ))

private theorem orbitFourier_eq_integral_mul_star_fourier (f : ℝ → ℂ) (m : ℤ) :
    orbitFourier f m = ∫ x in (0 : ℝ)..1, f x * star (fourier m (x : UnitAddCircle)) := by
  change (∫ x in (0:ℝ)..1, f x * negWave m x) = _
  apply intervalIntegral.integral_congr
  intro x _
  apply congrArg (f x * ·)
  rw [fourier_coe_apply]
  change negWave m x = (starRingEnd ℂ) (Complex.exp _)
  rw [← Complex.exp_conj]
  unfold negWave
  congr 1
  simp only [map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I,map_intCast,
    Complex.ofReal_one,div_one]
  ring

theorem eq_zero_of_all_orbitFourier_eq_zero {F : ℝ → ℂ}
    (hF : Continuous F) (hP : Function.Periodic F 1) (hMode : ∀ m : ℤ, orbitFourier F m = 0) :
    ∀ x : ℝ, F x = 0 := by
  let G : C(UnitAddCircle, ℂ) := ⟨AddCircle.liftIco 1 0 F,
    AddCircle.liftIco_zero_continuous (by simpa only [zero_add] using (hP 0).symm) hF.continuousOn⟩
  have hCoeff (m : ℤ) : fourierCoeff G m = orbitFourier F m := by
    change fourierCoeff (AddCircle.liftIco (1 : ℝ) 0 F) m = _
    rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral, zero_add, sub_zero, div_one,
      one_smul, orbitFourier_eq_integral_mul_star_fourier]
    apply intervalIntegral.integral_congr
    intro x _
    change fourier (-m) (x : UnitAddCircle) • F x = F x * star (fourier m (x : UnitAddCircle))
    rw [smul_eq_mul, mul_comm]
    simp only [fourier_neg, Complex.star_def]
  have hZero : fourierCoeff G = 0 := funext fun m => (hCoeff m).trans (hMode m)
  have hG (u : UnitAddCircle) : G u = 0 := by
    have hS : Summable (fourierCoeff G) := by rw [hZero]; exact summable_zero
    have h := has_pointwise_sum_fourier_series_of_summable hS u
    rw [hZero] at h
    exact h.tsum_eq.symm.trans (by simp)
  intro x
  let t := x - ⌊x⌋
  have ht : t ∈ Ico (0 : ℝ) 1 := by
    have h₁ := Int.floor_le x
    have h₂ := Int.lt_floor_add_one x
    exact ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
  have hT : F t = 0 :=
    (AddCircle.liftIco_zero_coe_apply (p := (1 : ℝ)) (f := F) ht).symm.trans (hG (t : UnitAddCircle))
  have hX : F t = F x := by
    change F (x - (⌊x⌋ : ℤ)) = F x
    simpa only [zsmul_eq_mul, mul_one] using (hP.sub_zsmul_eq (x := x) ⌊x⌋)
  exact hX.symm.trans hT

theorem vertical_uniqueness {F G : ℝ → ℝ → ℂ} {ell : ℂ} {y : ℝ} (hy : 0 < y)
    (hf : Continuous (F y)) (hg : Continuous (G y))
    (hF : Function.Periodic (F y) 1) (hG : Function.Periodic (G y) 1)
    (ha : ∀ m, maassVerticalCoefficient F y m = ell * maassVerticalCoefficient G y m) :
    ∀ x, F y x = ell * G y x := by
  have hp : Function.Periodic (fun x => F y x - ell * G y x) 1 := by
    intro x
    dsimp only
    rw [hF,hG]
  have hc := hf.sub (continuous_const.mul hg : Continuous (fun x => ell * G y x))
  have he (m : ℤ) : orbitFourier (fun x => F y x - ell * G y x) m = 0 := by
    have hh := ha m
    rw [maassVerticalCoefficient,maassVerticalCoefficient,mul_left_comm ell] at hh
    have hr : (Real.sqrt y : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr hy).ne')
    have hm := mul_left_cancel₀ hr hh
    change (∫ x in (0:ℝ)..1, (F y x - ell * G y x) * negWave m x) = 0
    have hw : Continuous (negWave m) := by unfold negWave; fun_prop
    simp_rw [sub_mul,mul_assoc]
    have h₁ : Continuous (fun x => F y x * negWave m x) := hf.mul hw
    have h₂ : Continuous (fun x => ell * (G y x * negWave m x)) := continuous_const.mul (hg.mul hw)
    rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,sub_eq_zero]
    exact hm
  exact fun x => sub_eq_zero.mp (eq_zero_of_all_orbitFourier_eq_zero hc hp he x)

theorem vertical_hecke {F : ℝ → ℝ → ℂ} {ell : ℂ}
    (hf : ∀ y, Continuous (F y)) (hp : ∀ y, Function.Periodic (F y) 1)
    (ha : ∀ y > 0, ∀ m, maassVerticalCoefficient (weightZeroHeckeTwo F) y m =
      ell * maassVerticalCoefficient F y m) :
    ∀ y > 0, ∀ x, weightZeroHeckeTwo F y x = ell * F y x := by
  intro y hy
  refine vertical_uniqueness hy ?_ (hf y) ?_ (hp y) (ha y hy)
  · unfold weightZeroHeckeTwo normalizedU2 twiceDilated
    exact (continuous_const.mul (((hf _).comp (continuous_id.div_const 2)).add
      ((hf _).comp ((continuous_id.add continuous_const).div_const 2)))).add
      (continuous_const.mul ((hf _).comp (continuous_const.mul continuous_id)))
  intro x
  unfold weightZeroHeckeTwo normalizedU2 twiceDilated
  rw [show (x+1+1)/2=x/2+1 by ring,hp _ (x/2),show 2*(x+1)=2*x+1+1 by ring,
    hp _ (2*x+1),hp _ (2*x),add_comm (F _ ((x+1)/2))]

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R7SpecRecurrence

-/
section
open MeasureTheory
open scoped UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

theorem signed_factor {m : ℤ} (hm : m ≠ 0) :
    ∃ (j : ℕ) (b : ℤ), Odd b ∧ m = 2^j*b := by
  obtain ⟨j,b,hb,he⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hm)
  have ht : m.natAbs = ((2:ℤ)^j*b).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,he]
    rfl
  rcases Int.natAbs_eq_natAbs_iff.mp ht with h | h
  · exact ⟨j,b,(Int.odd_natCast _).mpr hb,h⟩
  exact ⟨j,-(b:ℤ),((Int.odd_natCast _).mpr hb).neg,by rw [mul_neg,h]⟩

def signedShift (A : ℤ → ℂ) (ell : ℝ) : Prop :=
  ∀ m : ℤ, Odd m → ∀ j : ℕ, A (2^j*m) = (heckePrimePower ell j : ℂ) * A m

theorem signedShift.rec {A : ℤ → ℂ} {ell : ℝ} (h : signedShift A ell)
    {m : ℤ} (hm : m ≠ 0) :
    A (2*(2*m)) + A m = (ell:ℂ) * A (2*m) := by
  obtain ⟨j,b,hb,rfl⟩ := signed_factor hm
  rw [show (2:ℤ)*(2^j*b) = 2^(j+1)*b by ring,
    show (2:ℤ)*(2^(j+1)*b) = 2^(j+2)*b by ring,h b hb (j+2),h b hb (j+1),h b hb j,
    heckePrimePower,Complex.ofReal_sub,Complex.ofReal_mul]
  ring

def rawExpansion (f : ℍ → ℂ) (A : ℤ → ℂ) (t : ℝ) : Prop :=
  ∀ m : ℤ, m ≠ 0 → ∀ y, 0 < y → horizontal f m y = A m * modeKernel t m y

variable {N : ℕ} {f : ℍ → ℂ} {A : ℤ → ℂ} {t ell : ℝ}

theorem horocycle_mode (f : ℍ → ℂ) (m : ℤ) {y : ℝ} (hy : 0 < y) :
    orbitFourier (dyadicHeckeHorocycle f y) m = horizontal f m y := by
  rw [horizontal_orbit]
  congr 1
  funext x
  simp [dyadicHeckeHorocycle,hy,upperFromCoordinates,
    UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨x,y⟩) hy]

theorem rawExpansion.vertical (h : rawExpansion f A t)
    {m : ℤ} (hm : m ≠ 0) {y : ℝ} (hy : 0 < y) :
    maassVerticalCoefficient (dyadicHeckeHorocycle f) y m =
      A m * (maassBesselKDerivative t 0 (2*Real.pi*|(m:ℝ)| * y) : ℂ) := by
  have hr : (Real.sqrt y:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hy).ne'
  rw [maassVerticalCoefficient,horocycle_mode _ _ hy,h _ hm _ hy,modeKernel,Complex.ofReal_mul]
  field_simp

def zeroRec (f : ℍ → ℂ) (ell : ℝ) : Prop :=
  let V := maassVerticalCoefficient (dyadicHeckeHorocycle f)
  ∀ y > 0, V (y/2) 0 + V (2*y) 0 = (ell:ℂ)*V y 0

theorem zeroRec_of_mean (ell : ℝ) (h : ∀ y > 0, horizontal f 0 y = 0) : zeroRec f ell := by
  intro y hy
  unfold maassVerticalCoefficient
  rw [horocycle_mode _ _ (by positivity : 0 < y/2),horocycle_mode _ _ (by positivity : 0 < 2*y),
    horocycle_mode _ _ hy,h _ (by positivity),h _ (by positivity),h _ hy]
  ring

def atLevel (N : ℕ) (f : ℍ → ℂ) := ∀ γ ∈ CongruenceSubgroup.Gamma0 N, ∀ z, f (γ • z) = f z

theorem rawExpansion.eigen (h : rawExpansion f A t) (hs : signedShift A ell)
    (hz : zeroRec f ell) (hc : Continuous f) (hp : atLevel N f) :
    ∀ z, dyadicHeckeOnHalfPlane f z = (ell:ℂ)*f z := by
  let F := dyadicHeckeHorocycle f
  have hF : ∀ y, Continuous (F y) := dyadicHeckeHorocycle_continuous f hc
  have hP : ∀ y, Function.Periodic (F y) 1 := dyadicHeckeHorocycle_periodic f hp
  have he : ∀ y > 0, ∀ x, weightZeroHeckeTwo F y x = (ell:ℂ) * F y x := by
    apply vertical_hecke hF hP
    intro y hy m
    rcases Int.even_or_odd m with ⟨b,rfl⟩ | ho
    · rw [← two_mul,maassVerticalCoefficient_heckeTwo_even F hF hP hy]
      by_cases hb : b = 0
      · rw [hb,mul_zero]
        exact hz y hy
      have h₂ : 2*b ≠ 0 := mul_ne_zero (by decide) hb
      unfold F
      rw [h.vertical (mul_ne_zero (by decide) h₂) (by positivity : 0 < y/2),
        h.vertical hb (by positivity : 0 < 2*y),h.vertical h₂ hy]
      have eq₁ : 2*Real.pi*|((2*(2*b):ℤ):ℝ)| * (y/2) = 2*Real.pi*|((2*b:ℤ):ℝ)| * y := by
        rw [Int.cast_mul,Int.cast_ofNat,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
        ring
      have eq₂ : 2*Real.pi*|(b:ℝ)| * (2*y) = 2*Real.pi*|((2*b:ℤ):ℝ)| * y := by
        rw [Int.cast_mul,Int.cast_ofNat,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
        ring
      rw [eq₁,eq₂,← add_mul,hs.rec hb,mul_assoc]
    have hm : m ≠ 0 := by obtain ⟨_,h₁⟩ := ho; omega
    have he := hs m ho 1
    rw [pow_one,heckePrimePower] at he
    rw [maassVerticalCoefficient_heckeTwo_odd F hF hP hy ho]
    unfold F
    rw [h.vertical (mul_ne_zero (by decide) hm) (by positivity : 0 < y/2),
      h.vertical hm hy,he,mul_assoc,Int.cast_mul,Int.cast_ofNat,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    ring_nf
  intro z
  obtain ⟨⟨x,y⟩,hy⟩ := z
  rw [dyadicHeckeOnHalfPlane_eq_weightZeroHeckeTwo _ hy]
  exact (he y hy x).trans (by simp [F,dyadicHeckeHorocycle,hy])

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R7SpecCuspRay

-/
section
open scoped UpperHalfPlane ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

structure levelEigen (N : ℕ) (f : ℍ → ℂ) (ell : ℝ) : Prop where
  cont : Continuous f
  level : atLevel N f
  eigen : ∀ z, dyadicHeckeOnHalfPlane f z = (ell:ℂ)*f z

variable {N : ℕ} {f : ℍ → ℂ} {ell t : ℝ} {B : ℕ → ℂ} {ε : ℤ}

theorem levelEigen.atkin (h : levelEigen N f ell) {r s : ℕ} (hr : Odd r)
    (hs : Odd s) (hl : r*s = N) {a b c d : ℤ} (hW : (r:ℤ)*a*d-(s:ℤ)*b*c=1)
    {h₀ : (r:ℤ) ≠ 0} :
    levelEigen N (fun z => f (dyadicAtkinLehnerGL h₀ hW • z)) ell := by
  subst N
  have hr₀ : r ≠ 0 := by exact_mod_cast h₀
  refine ⟨h.cont.comp (continuous_const_smul _),?_,?_⟩
  · exact dyadicAtkinLehner_preserves_Gamma0 hr₀ hW f h.level
  exact dyadicAtkinLehner_preserves_hecke_eigenvalue hr hs hr₀ hW f h.level _ h.eigen

theorem levelEigen.shift (h : levelEigen N f ell) {K : ℝ → ℝ}
    (hB : whittakerTable f ε B K) (he : Odd ε)
    {X : ℝ} (hX : 0 < X) (hk : K X ≠ 0)
    {n : ℕ} (hn : Odd n) (j : ℕ) :
    B (2^j*n) = (heckePrimePower ell j : ℂ) * B n := by
  let G := dyadicHeckeHorocycle f
  have hG : ∀ y, Continuous (G y) := dyadicHeckeHorocycle_continuous f h.cont
  have hP : ∀ y, Function.Periodic (G y) 1 := dyadicHeckeHorocycle_periodic f h.level
  have hE (y : ℝ) (hy : 0 < y) (x : ℝ) : weightZeroHeckeTwo G y x = (ell:ℂ) * G y x := by
    rw [← dyadicHeckeOnHalfPlane_eq_weightZeroHeckeTwo f hy,h.eigen]
    simp [G,dyadicHeckeHorocycle,hy]
  let z := X / (2*Real.pi)
  have hz : 0 < z := by unfold z; positivity
  have hor (m : ℕ) (hm : 0 < m) : ray G z 1 ε m = B m * (K X : ℂ) := by
    have hy : 0 < z/m := by positivity
    have hr : (Real.sqrt (z/m):ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hy).ne'
    have heq : 2*Real.pi*m*(z/m) = X := by unfold z; field_simp
    rw [ray,one_mul,maassVerticalCoefficient,horocycle_mode _ _ hy,hB m hm _ hy,heq,
      ← mul_assoc,← mul_assoc,inv_mul_cancel₀ hr,one_mul]
  have hn' : 0 < n := by obtain ⟨_,h'⟩ := hn; omega
  have hs := ray_shift G ell hG hP hE hz 1 he hn j
  rw [hor _ (by positivity),hor _ hn',← mul_assoc] at hs
  exact mul_right_cancel₀ (by exact_mod_cast hk : (K X : ℂ) ≠ 0) hs

theorem levelEigen.ordinary (h : levelEigen N f ell)
    (hB : whittakerTable f ε B (ordinaryK t)) (he : Odd ε)
    {n : ℕ} (hn : Odd n) (j : ℕ) :
    B (2^j*n) = (heckePrimePower ell j : ℂ) * B n := by
  have hp := compactStart_pos (abs_nonneg t)
  have hk := ordinaryK_lower (abs_nonneg t) (le_refl |t|)
    (x := 2*compactStart |t|) ⟨by linarith,le_rfl⟩
  exact h.shift hB he (by positivity) ((compactMinimum_pos (abs_nonneg t)).trans_le hk).ne' hn j

theorem levelEigen.exceptional (h : levelEigen N f ell)
    (hB : whittakerTable f ε B (exceptionalK t)) (he : Odd ε)
    (ht : 0 ≤ t) (ht' : t ≤ 1/3) {n : ℕ} (hn : Odd n) (j : ℕ) :
    B (2^j*n) = (heckePrimePower ell j : ℂ) * B n := by
  have hk := exceptionalK_lower ht ht' (x := 1) ⟨by norm_num,by norm_num⟩
  exact h.shift hB he zero_lt_one (exceptionalMinimum_pos.trans_le hk).ne' hn j

theorem levelEigen.raw (h : levelEigen N f ell)
    {A : ℤ → ℂ} (ha : rawExpansion f A t) (he : |ε| = 1)
    {n : ℕ} (hn : Odd n) (j : ℕ) :
    A (ε*((2^j*n:ℕ):ℤ)) = (heckePrimePower ell j : ℂ) * A (ε*n) := by
  have he' : Odd ε := by
    rcases abs_eq (by norm_num : (0:ℤ) ≤ 1) |>.mp he with h | h <;> rw [h] <;> norm_num
  have hB : whittakerTable f ε (fun m => A (ε*m)) (maassBesselKDerivative t 0) := by
    intro m hm y hy
    have hp : ε ≠ 0 := fun h => by simp [h] at he
    rw [ha _ (mul_ne_zero hp (by positivity)) _ hy,modeKernel,Int.cast_mul,Int.cast_natCast,
      abs_mul,← Int.cast_abs,he,Int.cast_one,one_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ m),
      Complex.ofReal_mul]
    ring
  have hk := maassBesselKDerivative_zero_compact_lower (abs_nonneg t) (le_refl |t|)
    (le_refl (8*(1+|t|)^2))
  exact h.shift hB he' (by positivity) (lt_of_lt_of_le (by positivity) hk).ne' hn j

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R7SpecConstant

-/
section
open scoped UpperHalfPlane ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

theorem oscillating_zero_rec (t : ℝ) {y : ℝ} (hy : 0 < y) :
    ((y/2 : ℝ) : ℂ)^((t:ℂ)*Complex.I) + ((2*y : ℝ) : ℂ)^((t:ℂ)*Complex.I) =
      (continuousEigen t : ℂ) * (y:ℂ)^((t:ℂ)*Complex.I) := by
  have he := powerI_two_add t
  rw [powerI_pos _ (by decide),powerI_pos _ (by decide),Complex.ofReal_neg,neg_mul,Complex.cpow_neg] at he
  rw [Complex.ofReal_div,Complex.ofReal_mul,Complex.div_cpow_ofReal_nonneg hy.le (by norm_num),
    Complex.mul_cpow_ofReal_nonneg (by norm_num) hy.le,← he]
  push_cast
  ring

theorem zeroRec_of_powers {f : ℍ → ℂ} (t : ℝ) (a b : ℂ)
    (h : ∀ y > 0, horizontal f 0 y = (Real.sqrt y : ℂ) *
      (a * (y:ℂ)^((t:ℂ)*Complex.I) + b * (y:ℂ)^(((-t:ℝ):ℂ)*Complex.I))) :
    zeroRec f (continuousEigen t) := by
  have hv (y : ℝ) (hy : 0 < y) : maassVerticalCoefficient (dyadicHeckeHorocycle f) y 0 =
      a * (y:ℂ)^((t:ℂ)*Complex.I) + b * (y:ℂ)^(((-t:ℝ):ℂ)*Complex.I) := by
    have hp : (Real.sqrt y:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hy).ne'
    rw [maassVerticalCoefficient,horocycle_mode f _ hy,h _ hy,inv_mul_cancel_left₀ hp]
  intro y hy
  rw [hv _ (by positivity),hv _ (by positivity),hv _ hy]
  have he := oscillating_zero_rec (-t) hy
  rw [show continuousEigen (-t) = continuousEigen t by simp [continuousEigen]] at he
  linear_combination a * (oscillating_zero_rec t hy) + b * he

theorem trivial_twistedEigen (χ : DirichletCharacter ℂ 1) (t : ℝ) :
    twistedEigen χ t = continuousEigen t := by
  have hq : Odd (1:ℕ) := by decide
  apply Complex.ofReal_injective
  rw [twistedEigen,← Complex.add_conj,← twistedPower_two_conj χ t hq,← powerI_two_add,
    twistedPower_apply,twistedPower_apply,show ((2:ℕ):ZMod 1) = 1 from Subsingleton.elim _ _,
    map_one,map_one,one_mul,one_mul]

variable {q N : ℕ} {f : ℍ → ℂ} {t : ℝ}

theorem twisted_zeroRec (χ : DirichletCharacter ℂ q)
    (hz : (q ≠ 1 → ∀ y > 0, horizontal f 0 y = 0))
    (hp : q = 1 → ∃ a b : ℂ, ∀ y > 0, horizontal f 0 y = (Real.sqrt y : ℂ) *
      (a * (y:ℂ)^((t:ℂ)*Complex.I) + b * (y:ℂ)^(((-t:ℝ):ℂ)*Complex.I))) :
    zeroRec f (twistedEigen χ t) := by
  by_cases hq : q = 1
  · subst q
    obtain ⟨a,b,h⟩ := hp rfl
    rw [trivial_twistedEigen]
    exact zeroRec_of_powers t a b h
  exact zeroRec_of_mean _ (hz hq)

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R7SpecBasis

-/
section
open scoped UpperHalfPlane ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

structure characterBasisMember (N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (f : ℍ → ℂ) : Prop where
  conductor : q^2 ∣ N
  cont : Continuous f
  level : atLevel N f
  modes : ∃ w : ℕ → ℤ → ℂ, rawExpansion f (twistedOld χ t N w) t
  ramified_mean : q ≠ 1 → ∀ y > 0, horizontal f 0 y = 0
  unramified_mean : q = 1 → ∃ a b : ℂ, ∀ y > 0, horizontal f 0 y = (Real.sqrt y : ℂ) *
      (a * (y:ℂ)^((t:ℂ)*Complex.I) + b * (y:ℂ)^(((-t:ℝ):ℂ)*Complex.I))

variable {N q : ℕ} {χ : DirichletCharacter ℂ q} {t : ℝ} {f : ℍ → ℂ}

theorem characterBasisMember.odd (h : characterBasisMember N χ t f) (hN : Odd N) :
    Odd q := hN.of_dvd_nat ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans h.conductor)

theorem characterBasisMember.eigen (h : characterBasisMember N χ t f) (hN : Odd N) :
    levelEigen N f (twistedEigen χ t) := by
  obtain ⟨w,hw⟩ := h.modes
  have hs : signedShift (twistedOld χ t N w) (twistedEigen χ t) :=
    fun _ hm j => twistedOld_shift χ t hN (h.odd hN) w hm j
  exact ⟨h.cont,h.level,hw.eigen hs
    (twisted_zeroRec χ h.ramified_mean h.unramified_mean) h.cont h.level⟩

def exactChart (N : ℕ) (f : ℍ → ℂ) (A : ℤ → ℂ) (t : ℝ) : Prop :=
  ∃ (r s : ℕ) (a b c d : ℤ) (hr : (r:ℤ) ≠ 0) (hw : (r:ℤ)*a*d-(s:ℤ)*b*c=1),
    r*s = N ∧ rawExpansion (fun z => f (dyadicAtkinLehnerGL hr hw • z)) A t

theorem exactChart.infinity {A : ℤ → ℂ} (N : ℕ) (h : rawExpansion f A t) :
    exactChart N f A t := by
  have hw : (↑(1:ℕ):ℤ)*1*1-(N:ℤ)*0*0=1 := by simp
  have hr : (↑(1:ℕ):ℤ) ≠ 0 := by simp
  refine ⟨1,N,1,0,0,1,hr,hw,one_mul _,?_⟩
  have hi : dyadicAtkinLehnerGL hr hw = 1 := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change ((dyadicAtkinLehnerMatrix 1 N 1 0 0 1 i j:ℤ):ℝ) = (1:Matrix (Fin 2) (Fin 2) ℝ) i j
    fin_cases i <;> fin_cases j <;> simp [dyadicAtkinLehnerMatrix]
  simpa only [hi,one_smul] using h

theorem characterBasisMember.chart {A : ℤ → ℂ} (h : characterBasisMember N χ t f)
    (hN : Odd N) (ha : exactChart N f A t) {ε : ℤ} (he : |ε| = 1)
    {n : ℕ} (hn : Odd n) (j : ℕ) :
    A (ε*((2^j*n:ℕ):ℤ)) = (heckePrimePower (twistedEigen χ t) j : ℂ)*A (ε*n) := by
  obtain ⟨r,s,a,b,c,d,hr,hw,hL,ha⟩ := ha
  have h₁ : Odd r := hN.of_dvd_nat (hL ▸ dvd_mul_right _ _)
  have h₂ : Odd s := hN.of_dvd_nat (hL ▸ dvd_mul_left _ _)
  exact ((h.eigen hN).atkin h₁ h₂ hL hw (h₀ := hr)).raw ha he hn j

theorem characterBasis_two_cusp {Ω : Type*} (hN : Odd N)
    {q : Ω → ℕ} {χ : ∀ i, DirichletCharacter ℂ (q i)}
    {f : Ω → ℍ → ℂ} {t : Ω → ℝ} (h : ∀ i, characterBasisMember N (χ i) (t i) (f i))
    {A A' : Ω → ℤ → ℂ} (ha : ∀ i, exactChart N (f i) (A i) (t i))
    (hb : ∀ i, exactChart N (f i) (A' i) (t i))
    {ε τ : ℤ} (he : |ε| = 1) (ht : |τ| = 1) :
    let eigen := fun i => twistedEigen (χ i) (t i)
    onRay (channelCoeff A ε t) eigen ∧ onRay (channelCoeff A' τ t) eigen ∧
    ∀ i, |eigen i| ≤ 2 := by
  refine ⟨?_,?_,fun i => twistedEigen_abs _ _ ((h i).odd hN)⟩
  · intro i n hn j
    rw [channelCoeff,channelCoeff,(h i).chart hN (ha i) he hn,map_mul,Complex.conj_ofReal,mul_div_assoc]
  · intro i n hn j
    rw [channelCoeff,channelCoeff,(h i).chart hN (hb i) ht hn,map_mul,Complex.conj_ofReal,mul_div_assoc]

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R7SpecRaise

-/
section
open Finset Matrix
open scoped UpperHalfPlane MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

variable {M N d : ℕ} {f : ℍ → ℂ}

theorem atLevel.dilate (hf : atLevel M f) (hd : 0 < d) (hl : d*M ∣ N) :
    atLevel N (fun z => f (oldformDilate d hd z)) := by
  intro γ hγ z
  have hc : ((d:ℤ)*M) ∣ γ.val 1 0 := by
    have hn := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp hγ)
    exact dvd_trans (by exact_mod_cast hl : (d:ℤ)*M ∣ (N:ℤ)) hn
  obtain ⟨k,hk⟩ := hc
  let B : Matrix (Fin 2) (Fin 2) ℤ := !![γ.val 0 0,(d:ℤ)*γ.val 0 1;(M:ℤ)*k,γ.val 1 1]
  have hb : B.det = 1 := by
    have hh := γ.property
    rw [Matrix.det_fin_two,hk] at hh
    rw [Matrix.det_fin_two]
    change γ.val 0 0 * γ.val 1 1 - ((d:ℤ)*γ.val 0 1) * ((M:ℤ)*k) = 1
    linear_combination hh
  let δ : SL(2,ℤ) := ⟨B,hb⟩
  have ht : δ ∈ CongruenceSubgroup.Gamma0 M :=
    CongruenceSubgroup.Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨k,rfl⟩)
  have hAct : oldformDilate d hd (γ • z) = δ • oldformDilate d hd z := by
    apply UpperHalfPlane.ext
    change (d:ℂ)*(↑(γ • z : ℍ):ℂ) = _
    rw [UpperHalfPlane.coe_specialLinearGroup_apply,UpperHalfPlane.coe_specialLinearGroup_apply]
    rw [← mul_div_assoc]
    change (d:ℂ)*(((γ.val 0 0:ℤ):ℂ)*z+(γ.val 0 1:ℤ))/(((γ.val 1 0:ℤ):ℂ)*z+(γ.val 1 1:ℤ)) =
      (((γ.val 0 0:ℤ):ℂ)*((d:ℂ)*z)+(((d:ℤ)*γ.val 0 1:ℤ):ℂ)) /
      ((((M:ℤ)*k:ℤ):ℂ)*((d:ℂ)*z)+(γ.val 1 1:ℤ))
    rw [hk]
    push_cast
    congr 1 <;> ring
  dsimp only
  rw [hAct,hf _ ht]

theorem atLevel.periodic (hf : atLevel M f) {y : ℝ} (hy : 0 < y) :
    Function.Periodic (fun x => f (upperFromCoordinates (x,y))) 1 := by
  have he : (fun x => f (upperFromCoordinates (x,y))) = dyadicHeckeHorocycle f y := by
    funext x
    simp [upperFromCoordinates,dyadicHeckeHorocycle,hy,UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨x,y⟩) hy]
  rw [he]
  exact dyadicHeckeHorocycle_periodic f hf y

theorem atLevel.dilate_mode (hf : atLevel M f) (hc : Continuous f) (hd : 0 < d)
    (m : ℤ) {y : ℝ} (hy : 0 < y) :
    horizontal (fun z => f (oldformDilate d hd z)) (d*m) y = horizontal f m (d*y) := by
  rw [circleMode_horizontal,circleMode_horizontal]
  simp_rw [oldformDilate_coor hd _ hy]
  have hp : 0 < (d:ℝ)*y := by positivity
  exact circleMode_mul (F := fun x => f (upperFromCoordinates (x,d*y))) hd m
    (hc.comp (continuous_horocycle hp)) (hf.periodic hp)

theorem atLevel.dilate_vanish (hf : atLevel M f) (hd : 0 < d)
    {m : ℤ} (hm : ¬d ∣ m.natAbs) {y : ℝ} (hy : 0 < y) :
    horizontal (fun z => f (oldformDilate d hd z)) m y = 0 := by
  rw [circleMode_horizontal]
  simp_rw [oldformDilate_coor hd _ hy]
  exact circleMode_zero (F := fun x => f (upperFromCoordinates (x,d*y))) hd hm (hf.periodic (by positivity : 0 < (d:ℝ)*y))

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R7SpecInduced

-/
section
open Finset
open scoped UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

structure inducedForm {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (f : ℍ → ℂ) : Prop where
  cont : Continuous f
  level : atLevel (q^2) f
  modes : ∃ c : ℤ → ℂ, rawExpansion f (fun m => c m.sign * twistedDivisor χ t m.natAbs) t
  ramified_mean : q ≠ 1 → ∀ y > 0, horizontal f 0 y = 0
  unramified_mean : q = 1 → ∃ a b : ℂ, ∀ y > 0, horizontal f 0 y = (Real.sqrt y : ℂ) *
      (a * (y:ℂ)^((t:ℂ)*Complex.I) + b * (y:ℂ)^(((-t:ℝ):ℂ)*Complex.I))

variable {N q : ℕ} {χ : DirichletCharacter ℂ q} {t : ℝ} {f : ℍ → ℂ}

def raisedFunction (hN : 0 < N) (f : ℍ → ℂ) (w : ℕ → ℂ) : ℍ → ℂ :=
  maassPacket (fun d : N.divisors => fun z =>
    f (oldformDilate d.val (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors d.property) hN) z))
    (fun d => w d.val)

theorem inducedForm.raised_level (h : inducedForm χ t f) (hN : 0 < N)
    {w : ℕ → ℂ} (hw : ∀ d, w d ≠ 0 → d*q^2 ∣ N) :
    atLevel N (raisedFunction hN f w) := by
  intro γ hγ z
  unfold raisedFunction maassPacket
  apply sum_congr rfl
  intro i _
  by_cases hi : w i.val = 0
  · simp [hi]
  have ht := h.level.dilate (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors i.property) hN)
    (hw _ hi) γ hγ z
  exact congrArg (fun x => w i.val * x) ht

theorem inducedForm.raised_cont (h : inducedForm χ t f) (hN : 0 < N) (w : ℕ → ℂ) :
    Continuous (raisedFunction hN f w) := by
  unfold raisedFunction maassPacket
  apply continuous_finsetSum
  intro d _
  exact continuous_const.mul (h.cont.comp (oldformDilate_cont _))

theorem inducedForm.raised_horizontal (h : inducedForm χ t f) (hN : 0 < N) (w : ℕ → ℂ)
    (m : ℤ) {y : ℝ} (hy : 0 < y) :
    horizontal (raisedFunction hN f w) m y = ∑ i : N.divisors, w i.val *
      horizontal (fun z => f (oldformDilate i.val
        (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors i.property) hN) z)) m y := by
  exact horizontal_packet (f := fun d : N.divisors => fun z =>
      f (oldformDilate d.val (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors d.property) hN) z))
    (fun _ => h.cont.comp (oldformDilate_cont _)) _ m hy

theorem inducedForm.raised_modes (h : inducedForm χ t f) (hN : 0 < N) (w : ℕ → ℂ) :
    ∃ W : ℕ → ℤ → ℂ, rawExpansion (raisedFunction hN f w) (twistedOld χ t N W) t := by
  obtain ⟨c,hc⟩ := h.modes
  refine ⟨fun d s => w d * c s,?_⟩
  intro m hm y hy
  rw [h.raised_horizontal hN w m hy,twistedOld,← sum_attach N.divisors,sum_mul]
  apply sum_congr rfl
  intro i _
  have hd := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors i.property) hN
  by_cases hdv : i.val ∣ m.natAbs
  · rw [twistedDilate,ite_eq_left hdv]
    obtain ⟨k,rfl⟩ := Int.natCast_dvd.mpr hdv
    have hk : k ≠ 0 := fun he => hm (by rw [he,mul_zero])
    rw [h.level.dilate_mode h.cont hd k hy,hc _ hk _ (by positivity),modeKernel_mul,
      Int.sign_mul,Int.sign_eq_one_of_pos (by exact_mod_cast hd : 0 < (i.val:ℤ)),one_mul,
      Int.natAbs_mul,Int.natAbs_natCast,Nat.mul_div_cancel_left _ hd]
    ring
  rw [h.level.dilate_vanish hd hdv hy,twistedDilate,ite_eq_right hdv]
  ring

theorem inducedForm.raised_mean (h : inducedForm χ t f) (hN : 0 < N) (w : ℕ → ℂ)
    {y : ℝ} (hy : 0 < y) :
    horizontal (raisedFunction hN f w) 0 y =
      ∑ i : N.divisors, w i.val * horizontal f 0 (i.val * y) := by
  rw [h.raised_horizontal hN w 0 hy]
  apply sum_congr rfl
  intro i _
  have he := h.level.dilate_mode h.cont
    (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors i.property) hN) 0 hy
  rw [mul_zero] at he
  rw [he]

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R7SpecDiagonal

-/
section
open Finset
open scoped UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

variable {N q : ℕ} {χ : DirichletCharacter ℂ q} {t : ℝ} {f : ℍ → ℂ}

def raisedPower (N : ℕ) (w : ℕ → ℂ) (a : ℂ) (t : ℝ) :=
  ∑ i : N.divisors, w i.val * (Real.sqrt (i.val:ℝ):ℂ) * a * (i.val:ℂ)^((t:ℂ)*Complex.I)

theorem inducedForm.raised (h : inducedForm χ t f) (hN : 0 < N)
    (hq : q^2 ∣ N) {w : ℕ → ℂ} (hw : ∀ d, w d ≠ 0 → d*q^2 ∣ N) :
    characterBasisMember N χ t (raisedFunction hN f w) := by
  refine ⟨hq,h.raised_cont hN w,h.raised_level hN hw,h.raised_modes hN w,?_,?_⟩
  · intro hq' y hy
    rw [h.raised_mean hN w hy]
    apply sum_eq_zero
    intro i _
    have hi := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors i.property) hN
    rw [h.ramified_mean hq' _ (by positivity),mul_zero]
  intro hq'
  obtain ⟨a,b,hp⟩ := h.unramified_mean hq'
  refine ⟨raisedPower N w a t,raisedPower N w b (-t),?_⟩
  intro y hy
  rw [h.raised_mean hN w hy,raisedPower,raisedPower,sum_mul,sum_mul,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  have hi := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors i.property) hN
  rw [hp _ (by positivity),Real.sqrt_mul (by positivity),Complex.ofReal_mul,
    Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (by positivity) hy.le,
    Complex.mul_cpow_ofReal_nonneg (by positivity) hy.le,Complex.ofReal_natCast]
  ring

theorem induced_two_cusp {Ω : Type*} (hN : Odd N) (hN' : 0 < N)
    {q : Ω → ℕ} {χ : ∀ i, DirichletCharacter ℂ (q i)}
    {F : Ω → ℍ → ℂ} {t : Ω → ℝ} (h : ∀ i, inducedForm (χ i) (t i) (F i))
    (hq : ∀ i, q i ^ 2 ∣ N)
    {w : Ω → ℕ → ℂ} (hw : ∀ i d, w i d ≠ 0 → d*q i^2 ∣ N)
    {A A' : Ω → ℤ → ℂ}
    (ha : ∀ i, exactChart N (raisedFunction hN' (F i) (w i)) (A i) (t i))
    (hb : ∀ i, exactChart N (raisedFunction hN' (F i) (w i)) (A' i) (t i))
    {ε τ : ℤ} (he : |ε| = 1) (ht : |τ| = 1) :
    let eigen := fun i => twistedEigen (χ i) (t i)
    onRay (channelCoeff A ε t) eigen ∧ onRay (channelCoeff A' τ t) eigen ∧
    ∀ i, |eigen i| ≤ 2 :=
  characterBasis_two_cusp hN (fun i => (h i).raised hN' (hq i) (hw i)) ha hb he ht

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R8SpecStrip

-/
section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Pointwise UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

def cuspStrip : Set ℍ := UpperHalfPlane.re ⁻¹' Ico (0:ℝ) 1

theorem cuspStrip_measurable : MeasurableSet cuspStrip := UpperHalfPlane.continuous_re.measurable measurableSet_Ico

private theorem measurableEmbedding_upperCoordinates : MeasurableEmbedding upperCoordinates :=
  Complex.measurableEquivRealProd.measurableEmbedding.comp UpperHalfPlane.measurableEmbedding_coe

private theorem areaCoordinateMap (S : Set ℍ) :
    MeasurePreserving upperCoordinates (((volume : Measure ℂ).comap UpperHalfPlane.coe).restrict S)
      ((volume : Measure (ℝ × ℝ)).restrict (upperCoordinates '' S)) := by
  have hco : MeasurePreserving UpperHalfPlane.coe ((volume : Measure ℂ).comap UpperHalfPlane.coe)
      ((volume : Measure ℂ).restrict (range UpperHalfPlane.coe)) :=
    ⟨UpperHalfPlane.measurable_coe, UpperHalfPlane.measurableEmbedding_coe.map_comap _⟩
  have h₁ := hco.restrict_image_emb UpperHalfPlane.measurableEmbedding_coe S
  rw [Measure.restrict_restrict' (UpperHalfPlane.measurableEmbedding_coe.measurableSet_range),
    inter_eq_self_of_subset_left (image_subset_range _ _)] at h₁
  have h₂ := Complex.volume_preserving_equiv_real_prod.restrict_image_emb
    Complex.measurableEquivRealProd.measurableEmbedding (UpperHalfPlane.coe '' S)
  have h := h₂.comp h₁
  rwa [image_image] at h

private def areaDensity (z : ℍ) : ℝ≥0 := (1 / NNReal.mk z.im z.im_pos.le) ^ 2

def coordinateIntegrand (F : ℍ → ℂ) (p : ℝ × ℝ) : ℂ := (p.2 ^ 2)⁻¹ • F (upperFromCoordinates p)

private theorem coordinateIntegrand_comp (F : ℍ → ℂ) (z : ℍ) :
    coordinateIntegrand F (upperCoordinates z) = areaDensity z • F z := by
  change (z.im ^ 2)⁻¹ • F (upperFromCoordinates (upperCoordinates z)) = (↑(areaDensity z) : ℝ) • F z
  rw [upperFromCoordinates_upperCoordinates]
  congr 1
  simp [areaDensity, one_div, inv_pow]

private theorem measurable_areaDensity : Measurable areaDensity := by
  unfold areaDensity
  have hm : Measurable (fun z : ℍ => (⟨z.im, z.im_pos.le⟩ : ℝ≥0)) :=
    UpperHalfPlane.continuous_im.measurable.subtype_mk
  fun_prop

theorem integrableOn_hyperbolic_iff {S : Set ℍ} (hS : MeasurableSet S) (F : ℍ → ℂ) :
    IntegrableOn F S volume ↔ IntegrableOn (coordinateIntegrand F) (upperCoordinates '' S) volume := by
  change Integrable F ((volume : Measure ℍ).restrict S) ↔ _
  rw [UpperHalfPlane.volume_def, restrict_withDensity hS]
  change Integrable F ((((volume : Measure ℂ).comap UpperHalfPlane.coe).restrict S).withDensity
      (fun z => (areaDensity z : ℝ≥0∞))) ↔ _
  rw [integrable_withDensity_iff_integrable_smul measurable_areaDensity]
  have h := (areaCoordinateMap S).integrable_comp_emb measurableEmbedding_upperCoordinates (g := coordinateIntegrand F)
  simpa only [Function.comp_def, coordinateIntegrand_comp, IntegrableOn] using h

theorem hyperbolic_setIntegral_coordinates {S : Set ℍ} (hS : MeasurableSet S) (F : ℍ → ℂ) :
    (∫ z in S, F z) = ∫ p in upperCoordinates '' S, coordinateIntegrand F p := by
  rw [UpperHalfPlane.volume_def, restrict_withDensity hS]
  change (∫ z, F z ∂(((volume : Measure ℂ).comap UpperHalfPlane.coe).restrict S).withDensity
      (fun z => (areaDensity z : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul measurable_areaDensity]
  rw [← (areaCoordinateMap S).map_eq, measurableEmbedding_upperCoordinates.integral_map]
  simp only [coordinateIntegrand_comp]

private theorem upperCoordinates_horizontalStrip (D : Set ℝ) :
    upperCoordinates '' (UpperHalfPlane.re ⁻¹' D) = D ×ˢ Ioi (0 : ℝ) := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, z.im_pos⟩
  · rintro ⟨hx, hy⟩
    exact ⟨⟨⟨p.1, p.2⟩, hy⟩, hx, rfl⟩

theorem horizontalStrip_setIntegral {D : Set ℝ} (hD : MeasurableSet D) (F : ℍ → ℂ)
    (hF : IntegrableOn F (UpperHalfPlane.re ⁻¹' D) volume) :
    (∫ z in UpperHalfPlane.re ⁻¹' D, F z) =
      ∫ y in Ioi (0 : ℝ), (y ^ 2)⁻¹ • ∫ x in D, F (upperFromCoordinates (x, y)) := by
  have hs : MeasurableSet (UpperHalfPlane.re ⁻¹' D) := UpperHalfPlane.continuous_re.measurable hD
  have hInt := (integrableOn_hyperbolic_iff hs F).mp hF
  rw [hyperbolic_setIntegral_coordinates hs F, upperCoordinates_horizontalStrip]
  rw [upperCoordinates_horizontalStrip] at hInt
  change Integrable _ ((volume : Measure (ℝ × ℝ)).restrict _) at hInt
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hInt ⊢
  rw [integral_prod_symm _ hInt]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  exact integral_smul _ _

theorem cuspStrip_setIntegral (F : ℍ → ℂ) (hF : IntegrableOn F cuspStrip volume) :
    (∫ z in cuspStrip, F z) =
      ∫ y in Ioi (0 : ℝ), (y ^ 2)⁻¹ • ∫ x in Ico (0 : ℝ) 1, F (upperFromCoordinates (x, y)) :=
  horizontalStrip_setIntegral measurableSet_Ico F hF

def cuspBandBox (w a b : ℝ) : Set ℍ := {z : ℍ | z.re ∈ Icc 0 w ∧ z.im ∈ Icc a b}

theorem cuspBandBox_compact (w : ℝ) {a b : ℝ} (ha : 0 < a) : IsCompact (cuspBandBox w a b) := by
  let S : Set (ℝ × ℝ) := Icc 0 w ×ˢ Icc a b
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hC : ContinuousOn upperFromCoordinates S := by
    apply UpperHalfPlane.ofComplex.continuousOn.comp
      (show ContinuousOn (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) S from
        Complex.equivRealProdCLM.symm.continuous.continuousOn)
    intro p hp
    exact ⟨⟨⟨p.1, p.2⟩, ha.trans_le hp.2.1⟩, mem_univ _, rfl⟩
  convert hS.image_of_continuousOn hC using 1
  ext z
  constructor
  · intro hz
    exact ⟨upperCoordinates z, hz, upperFromCoordinates_upperCoordinates z⟩
  · rintro ⟨p, hp, rfl⟩
    rw [upperFromCoordinates, UpperHalfPlane.ofComplex_apply_of_im_pos (ha.trans_le hp.2.1)]
    exact hp

theorem scaledPoincareProfile_pair_whittaker {M : ℝ} (hM : 0 < M) (F K : ℝ → ℂ) :
    (∫ y in Ioi (0 : ℝ), (y ^ 2)⁻¹ • (scaledPoincareProfile M F y * ((Real.sqrt y : ℂ) * K (M * y)))) =
      ∫ u in Ioi (0 : ℝ), F u * K u / (u : ℂ) := by
  let A (u : ℝ) := F u * K u / (u : ℂ)
  have hPoint (y : ℝ) (hy : 0 < y) :
      (y ^ 2)⁻¹ • (scaledPoincareProfile M F y * ((Real.sqrt y : ℂ) * K (M * y))) = M • A (M * y) := by
    simp only [Complex.real_smul, scaledPoincareProfile, A, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow]
    have hs : (↑(Real.sqrt y) : ℂ) * ↑(Real.sqrt y) = y := by
      rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt hy.le]
    have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    field_simp [hyc, hMc]
    linear_combination hs * (F (M * y) * K (M * y))
  calc
    _ = ∫ y in Ioi (0 : ℝ), M • A (M * y) :=
      integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono hPoint)
    _ = _ := by
      rw [integral_smul, integral_comp_mul_left_Ioi A 0 hM, mul_zero, ← mul_smul,
        mul_inv_cancel₀ hM.ne', one_smul]

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R8SpecPoincare

-/
section
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

variable {N : ℕ} [NeZero N] {a b : ℝ} {V : ℝ → ℂ}

def cutSeed (m : ℤ) (V : ℝ → ℂ) := cuspStrip.indicator (cuspPoincareSeed m V)

theorem seed_cont (m : ℤ) (hv : Continuous V) : Continuous (cuspPoincareSeed m V) :=
  (hv.comp UpperHalfPlane.continuous_im).mul
    ((fourier m).continuous.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp UpperHalfPlane.continuous_re))

theorem cutSeed_strip (m : ℤ) (h : ∀ y ∉ Icc a b, V y = 0) :
    ∀ z ∉ peterssonHighStrip a, cutSeed m V z = 0 := by
  intro z hz
  unfold cutSeed
  by_cases hs : z ∈ cuspStrip
  · rw [Set.indicator_of_mem hs,cuspPoincareSeed,h _ (fun hy => hz ⟨hs,hy.1⟩),zero_mul]
  exact Set.indicator_of_notMem hs _

theorem cutSeed_box (m : ℤ) (h : ∀ y ∉ Icc a b, V y = 0) :
    ∀ z ∉ cuspBandBox 1 a b, cutSeed m V z = 0 := by
  intro z hz
  unfold cutSeed
  by_cases hs : z ∈ cuspStrip
  · rw [Set.indicator_of_mem hs,cuspPoincareSeed,h _ (fun hy => hz ⟨⟨hs.1,hs.2.le⟩,hy⟩),zero_mul]
  exact Set.indicator_of_notMem hs _

theorem cutSeed_series (N : ℕ) [NeZero N] (m : ℤ)
    (ha : 0 < a) (h : ∀ y ∉ Icc a b, V y = 0) :
    periodize N (cutSeed m V) = cuspPoincareSeries N m V := by
  funext z
  let Q := Quotient (QuotientGroup.rightRel (gamma0Infinity N))
  let e : Q × gamma0Infinity N ≃ Gamma0Perm N :=
    (Equiv.prodComm _ _).trans (Equiv.ofBijective _ (rightCosetRep_bijective _))
  let F := fun g : Gamma0Perm N => cutSeed m V (g • z)
  have hf : Summable F := periodize_summable N ha (cutSeed_strip m h) z
  have hcomp : Summable (fun q => F (e q)) := hf.comp_injective e.injective
  change (∑' g, F g) = _
  rw [← e.tsum_eq F,hcomp.tsum_prod]
  unfold cuspPoincareSeries
  refine tsum_congr fun q => ?_
  let w := rightCosetRep (gamma0Infinity N) q • z
  have he (g : gamma0Infinity N) : F (e (q,g)) = cutSeed m V (g • w) := by
    change cutSeed m V (((g:Gamma0Perm N) * rightCosetRep (gamma0Infinity N) q) • z) = _
    rw [mul_smul]
    rfl
  obtain ⟨g,hg,hu⟩ := unique_translate N w
  rw [tsum_eq_single g,he g,cutSeed,Set.indicator_of_mem (show g • w ∈ cuspStrip from hg),
    cuspPoincareSeed_invariant]
  intro t ht
  rw [he t,cutSeed,Set.indicator_of_notMem (show t • w ∉ cuspStrip from fun hm => ht (hu t hm))]

theorem periodize_memLp (N : ℕ) [NeZero N] {F : ℍ → ℂ} (ha : 0 < a)
    (hf : Measurable F) (hs : ∀ z ∉ peterssonHighStrip a, F z = 0)
    (hi : Integrable (fun z => ‖F z‖^2) volume) :
    MemLp (periodize N F) 2 (levelMeasure N) := by
  have hm : Measurable (periodize N F) :=
    Measurable.tsum (fun g : Gamma0Perm N => hf.comp (continuous_const_smul g.val).measurable)
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    ⟨(hm.norm.pow_const (2:ℕ)).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_of_nonneg (sq_nonneg _)]
  refine lt_of_le_of_lt (periodize_mass N ha hf hs) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_lt_top

theorem cuspPoincare_memLp (N : ℕ) [NeZero N] (m : ℤ) (hv : Continuous V)
    (ha : 0 < a) (h : ∀ y ∉ Icc a b, V y = 0) :
    MemLp (cuspPoincareSeries N m V) 2 (levelMeasure N) := by
  rw [← cutSeed_series N m ha h]
  refine periodize_memLp N ha ((seed_cont m hv).measurable.indicator cuspStrip_measurable)
    (cutSeed_strip m h) ?_
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := cuspBandBox 1 a b) ?_
    (fun z hz => by simp [cutSeed_box m h z hz])
  have he : (fun z => ‖cutSeed m V z‖^2) =
      cuspStrip.indicator (fun z => ‖cuspPoincareSeed m V z‖^2) := by
    ext z
    by_cases hz : z ∈ cuspStrip <;> simp [cutSeed,hz]
  rw [he]
  exact (((seed_cont m hv).norm.pow 2).continuousOn.integrableOn_compact
    (cuspBandBox_compact _ ha)).indicator cuspStrip_measurable

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module HighModulus.FiniteReduction

-/
section
noncomputable section

namespace Goldbach.Dyadic2k.HighModulus

def oddInterval (lower upper : ℕ) : Finset ℕ :=
  (Finset.Ioc lower upper).filter Odd

def weightedError (moduli : Finset ℕ) (c error : ℕ → ℝ) : ℝ :=
  moduli.sum (fun r => c r * error r)

def divisorConvolution (α β : ℕ → ℝ) (r : ℕ) : ℝ :=
  r.divisors.sum (fun d => α d * β (r / d))

def oddPart (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  if Odd n then f n else 0

theorem divisorConvolution_oddPart {r : ℕ} (hr : Odd r) (α β : ℕ → ℝ) :
    divisorConvolution (oddPart α) (oddPart β) r = divisorConvolution α β r := by
  unfold divisorConvolution
  apply Finset.sum_congr rfl
  intro d hd
  have hdvd : d ∣ r := Nat.dvd_of_mem_divisors hd
  have hmul : d * (r / d) = r := Nat.mul_div_cancel' hdvd
  have hodd : Odd (d * (r / d)) := by rwa [hmul]
  obtain ⟨hodd_d, hodd_q⟩ := Nat.odd_mul.mp hodd
  simp only [oddPart, ite_eq_left hodd_d, ite_eq_left hodd_q]

theorem weightedError_convolution_pairs (T D : ℕ) (α β error : ℕ → ℝ) :
    weightedError (oddInterval T D) (divisorConvolution α β) error =
      (((Finset.Ioc 0 D).product (Finset.Ioc 0 D)).filter
        (fun p => p.1 * p.2 ∈ oddInterval T D)).sum
        (fun p => α p.1 * β p.2 * error (p.1 * p.2)) := by
  simp_rw [weightedError, divisorConvolution, Finset.sum_mul]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => (p.2, p.1 / p.2))
    (fun p _ => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨r, d⟩ hp
    obtain ⟨hr, hd⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hTr, hrD⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1
    have hprod : d * (r / d) = r := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have hpos : 0 < d * (r / d) := by
      rw [hprod]
      exact Nat.zero_lt_of_lt hTr
    have hdpos : 0 < d := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hpos)
    have hqpos : 0 < r / d := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hpos)
    have hprodD : d * (r / d) ≤ D := by rwa [hprod]
    have hdD := (Nat.le_mul_of_pos_right d hqpos).trans hprodD
    have hqD := (Nat.le_mul_of_pos_left (r / d) hdpos).trans hprodD
    have hmem : d * (r / d) ∈ oddInterval T D := by rwa [hprod]
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hdpos, hdD⟩, Finset.mem_Ioc.mpr ⟨hqpos, hqD⟩⟩, hmem⟩
  · rintro ⟨d, q⟩ hp
    have hprod := (Finset.mem_filter.mp hp).2
    have hpos : 0 < d * q := Nat.zero_lt_of_lt
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp hprod).1).1
    exact Finset.mem_sigma.mpr ⟨hprod, Nat.mem_divisors.mpr ⟨dvd_mul_right d q, hpos.ne'⟩⟩
  · rintro ⟨r, d⟩ hp
    exact congrArg (fun n : ℕ => (⟨n, d⟩ : Σ _ : ℕ, ℕ))
      (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).2))
  · rintro ⟨d, q⟩ hp
    have hd : 0 < d := (Finset.mem_Ioc.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1
    exact congrArg (fun q' : ℕ => (d, q')) (Nat.mul_div_cancel_left q hd)
  · rintro ⟨r, d⟩ hp
    simp only [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).2)]

theorem weightedError_high_add_low (T D : ℕ) (c error : ℕ → ℝ) :
    weightedError (oddInterval T D) c error +
      weightedError (oddInterval 0 (min T D)) c error =
    weightedError (oddInterval 0 D) c error := by
  have high : (oddInterval 0 D).filter (fun r => T < r) = oddInterval T D := by
    ext r
    simp only [oddInterval, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨_, hrD⟩, hodd⟩, hTr⟩
      exact ⟨⟨hTr, hrD⟩, hodd⟩
    · rintro ⟨⟨hTr, hrD⟩, hodd⟩
      exact ⟨⟨⟨Nat.zero_lt_of_lt hTr, hrD⟩, hodd⟩, hTr⟩
  have low : (oddInterval 0 D).filter (fun r => ¬ T < r) =
      oddInterval 0 (min T D) := by
    ext r
    simp only [oddInterval, Finset.mem_filter, Finset.mem_Ioc, le_min_iff]
    constructor
    · rintro ⟨⟨⟨hr0, hrD⟩, hodd⟩, hTr⟩
      exact ⟨⟨hr0, le_of_not_gt hTr, hrD⟩, hodd⟩
    · rintro ⟨⟨hr0, hrT, hrD⟩, hodd⟩
      exact ⟨⟨⟨hr0, hrD⟩, hodd⟩, not_lt_of_ge hrT⟩
  unfold weightedError
  rw [← high, ← low, Finset.sum_filter_add_sum_filter_not]

theorem abs_weightedError_high_le (T D : ℕ) (c error : ℕ → ℝ) :
    |weightedError (oddInterval T D) c error| ≤
      |weightedError (oddInterval 0 D) c error| +
        |weightedError (oddInterval 0 (min T D)) c error| := by
  rw [eq_sub_of_add_eq (weightedError_high_add_low T D c error)]
  exact abs_sub _ _

theorem weightedError_factorization {moduli : Finset ℕ} {c error : ℕ → ℝ}
    {N : ℕ} {b : Fin N → ℝ} {α β : Fin N → ℕ → ℝ}
    (h : ∀ r ∈ moduli, c r = ∑ i, b i * divisorConvolution (α i) (β i) r) :
    weightedError moduli c error =
      ∑ i, b i * weightedError moduli (divisorConvolution (α i) (β i)) error := by
  unfold weightedError
  calc
    _ = ∑ r ∈ moduli, ∑ i, b i * (divisorConvolution (α i) (β i) r * error r) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [h r hr, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc]
    _ = ∑ i, ∑ r ∈ moduli, b i * (divisorConvolution (α i) (β i) r * error r) :=
      Finset.sum_comm
    _ = _ := by simp only [Finset.mul_sum]

theorem abs_weightedError_le_of_factorization {moduli : Finset ℕ} {c error : ℕ → ℝ}
    {N : ℕ} {b : Fin N → ℝ} {α β : Fin N → ℕ → ℝ} {budget bound : ℝ}
    (h : ∀ r ∈ moduli, c r = ∑ i, b i * divisorConvolution (α i) (β i) r)
    (hb : ∑ i, |b i| ≤ budget) (hbound : 0 ≤ bound)
    (hbilinear : ∀ i, |weightedError moduli (divisorConvolution (α i) (β i)) error| ≤ bound) :
    |weightedError moduli c error| ≤ budget * bound := by
  rw [weightedError_factorization h]
  calc
    _ ≤ ∑ i, |b i * weightedError moduli (divisorConvolution (α i) (β i)) error| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |b i| * bound := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hbilinear i) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hb hbound

theorem weightedError_error_partition {ι : Type*} [Fintype ι] {moduli : Finset ℕ}
    {c error : ℕ → ℝ} {piece : ι → ℕ → ℝ}
    (hsplit : ∀ r ∈ moduli, error r = ∑ j, piece j r) :
    weightedError moduli c error = ∑ j, weightedError moduli c (piece j) := by
  unfold weightedError
  calc
    _ = ∑ r ∈ moduli, ∑ j, c r * piece j r := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [hsplit r hr, Finset.mul_sum]
    _ = _ := Finset.sum_comm

theorem abs_weightedError_le_of_piece_bounds {ι : Type*} [Fintype ι] {moduli : Finset ℕ}
    {c error : ℕ → ℝ} {piece : ι → ℕ → ℝ} {bound : ι → ℝ}
    (hsplit : ∀ r ∈ moduli, error r = ∑ j, piece j r)
    (hbound : ∀ j, |weightedError moduli c (piece j)| ≤ bound j) :
    |weightedError moduli c error| ≤ ∑ j, bound j := by
  rw [weightedError_error_partition hsplit]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => hbound j))

def DirichletGRH : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

def highModuli (k : ℕ) : Finset ℕ :=
  let H : ℕ := 2 ^ k
  oddInterval ⌊(H : ℝ) ^ (499 / 1000 : ℝ)⌋₊ ⌊(H : ℝ) ^ (14 / 25 : ℝ)⌋₊

def progressionError (H r : ℕ) : ℝ :=
  ((Finset.Ico 1 H).filter (fun n => Odd n ∧ n % r = H % r)).sum
    (fun n => ArithmeticFunction.vonMangoldt n) - (H : ℝ) / (Nat.totient r : ℝ)

theorem progressionError_doubled_modulus {H r : ℕ} (hH : Even H) (hr : Odd r) :
    progressionError H r =
      ((Finset.range (H + 1)).filter (fun n => n % (2 * r) = (H + r) % (2 * r))).sum
        (fun n => ArithmeticFunction.vonMangoldt n) - (H : ℝ) / ((2 * r).totient : ℝ) := by
  have hshift : H ≡ H + r [MOD r] := Nat.add_modEq_right.symm
  have ha : Odd (H + r) := hH.add_odd hr
  have hclasses (n : ℕ) : Odd n ∧ n % r = H % r ↔ n ≡ H + r [MOD 2 * r] := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hr.coprime_two_left]
    constructor
    · rintro ⟨hn, hmod⟩
      refine ⟨?_, (show n ≡ H [MOD r] from hmod).trans hshift⟩
      unfold Nat.ModEq
      rw [Nat.odd_iff.mp hn, Nat.odd_iff.mp ha]
    · rintro ⟨hn, hmod⟩
      have hnmod : n % 2 = (H + r) % 2 := hn
      exact ⟨Nat.odd_iff.mpr (hnmod.trans (Nat.odd_iff.mp ha)), hmod.trans hshift.symm⟩
  have hsupport :
      (Finset.Ico 1 H).filter (fun n => Odd n ∧ n % r = H % r) =
        (Finset.range (H + 1)).filter (fun n => n % (2 * r) = (H + r) % (2 * r)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hnH⟩, h⟩
      exact ⟨hnH.trans (Nat.lt_succ_self H), (hclasses n).mp h⟩
    · rintro ⟨hnH, h⟩
      have hclass := (hclasses n).mpr h
      have hnodd := Nat.odd_iff.mp hclass.1
      have hHeven := Nat.even_iff.mp hH
      have hnpos : 1 ≤ n := by omega
      have hnlt : n < H := by omega
      exact ⟨⟨hnpos, hnlt⟩, hclass⟩
  simp only [progressionError, hsupport, Nat.totient_two_mul_of_odd hr]

theorem coprime_doubled_modulus {H r : ℕ} (hH : Even H) (hr : Odd r) (hc : H.Coprime r) :
    (H + r).Coprime (2 * r) := by
  rw [Nat.coprime_mul_iff_right]
  exact ⟨(hH.add_odd hr).coprime_two_right, Nat.coprime_add_self_left.mpr hc⟩

theorem weightedError_progression_switch (H : ℕ) (moduli : Finset ℕ) (c : ℕ → ℝ) :
    weightedError moduli c (progressionError H) =
      ((Finset.Ico 1 H).filter Odd).sum (fun n => ArithmeticFunction.vonMangoldt n *
        (moduli.filter (fun r => r ∣ H - n)).sum c) -
      moduli.sum (fun r => c r * ((H : ℝ) / (Nat.totient r : ℝ))) := by
  have select (r : ℕ) :
      (Finset.Ico 1 H).filter (fun n => Odd n ∧ n % r = H % r) =
        ((Finset.Ico 1 H).filter Odd).filter (fun n => r ∣ H - n) := by
    ext n
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hn, hodd, hmod⟩
      exact ⟨⟨hn, hodd⟩, Nat.ModEq.dvd' hmod⟩
    · rintro ⟨⟨hn, hodd⟩, hdvd⟩
      exact ⟨hn, hodd, Nat.modEq_of_dvd' (Finset.mem_Ico.mp hn).2.le hdvd⟩
  simp_rw [weightedError, progressionError, mul_sub, Finset.sum_sub_distrib]
  congr 1
  simp_rw [select, Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : Odd n
  · simp only [ite_eq_left hn]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : r ∣ H - n <;> simp [hr, mul_comm]
  · simp [hn]

def scale (k : ℕ) : ℝ :=
  let H : ℕ := 2 ^ k
  (H : ℝ) / Real.log (H : ℝ)

def FactorPair (J k : ℕ) (x : ℝ) (α β : ℕ → ℝ) : Prop :=
  let H : ℕ := 2 ^ k
  (∀ n : ℕ, |α n| ≤ (n.divisors.card : ℝ) ^ J ∧ |β n| ≤ (n.divisors.card : ℝ) ^ J) ∧
  (∀ n : ℕ, (⌊(H : ℝ) ^ x⌋₊ < n → α n = 0) ∧
    (⌊(H : ℝ) ^ (14 / 25 - x : ℝ)⌋₊ < n → β n = 0))

def HasRequiredSplittings (J k : ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ x : ℝ, 332 / 1000 ≤ x → x ≤ 14 / 25 →
    ∃ (N : ℕ) (b : Fin N → ℝ) (α β : Fin N → ℕ → ℝ),
      (∑ i, |b i|) ≤ (1 + (k : ℝ)) ^ J ∧
      (∀ (i : Fin N) (n : ℕ), |α i n| ≤ (n.divisors.card : ℝ) ^ J ∧
        |β i n| ≤ (n.divisors.card : ℝ) ^ J) ∧
      (∀ (i : Fin N) (n : ℕ),
        (⌊((2 ^ k : ℕ) : ℝ) ^ x⌋₊ < n → α i n = 0) ∧
        (⌊((2 ^ k : ℕ) : ℝ) ^ (14 / 25 - x : ℝ)⌋₊ < n → β i n = 0)) ∧
      ∀ r ∈ highModuli k, c r = ∑ i, b i * divisorConvolution (α i) (β i) r

theorem abs_highError_le_of_piece_estimates {ι : Type*} [Fintype ι] {J k : ℕ}
    {c : ℕ → ℝ} {piece : ι → ℕ → ℝ} {bound : ι → ℝ}
    (hc : HasRequiredSplittings J k c)
    (hsplit : ∀ r ∈ highModuli k, progressionError (2 ^ k) r = ∑ j, piece j r)
    (hbound : ∀ j, 0 ≤ bound j)
    (hbilinear : ∀ j, ∃ x : ℝ, 332 / 1000 ≤ x ∧ x ≤ 14 / 25 ∧
      ∀ α β : ℕ → ℝ, FactorPair J k x α β →
        |weightedError (highModuli k) (divisorConvolution α β) (piece j)| ≤ bound j) :
    |weightedError (highModuli k) c (progressionError (2 ^ k))| ≤
      (1 + (k : ℝ)) ^ J * ∑ j, bound j := by
  rw [Finset.mul_sum]
  apply abs_weightedError_le_of_piece_bounds hsplit
  intro j
  obtain ⟨x, hx₁, hx₂, hestimate⟩ := hbilinear j
  obtain ⟨N, b, α, β, hb, hcoeff, hsupport, hconv⟩ := hc x hx₁ hx₂
  apply abs_weightedError_le_of_factorization hconv hb (hbound j)
  intro i
  exact hestimate (α i) (β i) ⟨hcoeff i, hsupport i⟩

  
def HighModulusPieceEstimates : Prop :=
    DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε →
      ∃ K : ℕ, 64 ≤ K ∧ ∀ k : ℕ, K ≤ k →
        ∃ (m : ℕ) (piece : Fin m → ℕ → ℝ) (bound : Fin m → ℝ),
          (∀ r ∈ highModuli k, progressionError (2 ^ k) r = ∑ j, piece j r) ∧
          (∀ j, 0 ≤ bound j) ∧
          (∀ j, ∃ x : ℝ, 332 / 1000 ≤ x ∧ x ≤ 14 / 25 ∧
            ∀ α β : ℕ → ℝ, FactorPair J k x α β →
              |weightedError (highModuli k) (divisorConvolution α β) (piece j)| ≤ bound j) ∧
          ((1 + (k : ℝ)) ^ J * ∑ j, bound j) ≤ ε * scale k

theorem highModulusClosure_of_piece_estimates (hanalytic : HighModulusPieceEstimates) :
    DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε →
      ∃ K : ℕ, 64 ≤ K ∧ ∀ k : ℕ, K ≤ k → ∀ c : ℕ → ℝ,
        ((∀ r ∈ highModuli k, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) ∧
          HasRequiredSplittings J k c) →
        |weightedError (highModuli k) c (progressionError (2 ^ k))| ≤ ε * scale k := by
  intro hgrh J ε hε
  obtain ⟨K, hK, htail⟩ := hanalytic hgrh J ε hε
  refine ⟨K, hK, ?_⟩
  intro k hk c hc
  obtain ⟨m, piece, bound, hsplit, hbound, hbilinear, hbudget⟩ := htail k hk
  exact (abs_highError_le_of_piece_estimates hc.2 hsplit hbound hbilinear).trans hbudget

theorem frozenHighModulusClosure_of_piece_estimates (hanalytic : HighModulusPieceEstimates) :
    (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    ∀ (J : ℕ) (ε : ℝ), 0 < ε → ∃ K : ℕ, 64 ≤ K ∧ ∀ k : ℕ, K ≤ k → ∀ c : ℕ → ℝ,
      let H : ℕ := 2 ^ k
      let scale : ℝ := (H : ℝ) / Real.log (H : ℝ)
      let D : ℕ := ⌊(H : ℝ) ^ (14 / 25 : ℝ)⌋₊
      let T : ℕ := ⌊(H : ℝ) ^ (499 / 1000 : ℝ)⌋₊
      let progErr := fun r : ℕ =>
        ((Finset.Ico 1 H).filter (fun n => Odd n ∧ n % r = H % r)).sum
          (fun n => ArithmeticFunction.vonMangoldt n) - (H : ℝ) / (Nat.totient r : ℝ)
      let highErr : ℝ := ((Finset.Ioc T D).filter (fun r => Odd r)).sum (fun r => c r * progErr r)
      ((∀ r : ℕ, T < r → r ≤ D → Odd r → |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) ∧
        (∀ x : ℝ, 332 / 1000 ≤ x → x ≤ 14 / 25 →
          ∃ (N : ℕ) (b : Fin N → ℝ) (α β : Fin N → ℕ → ℝ),
            Finset.univ.sum (fun i => |b i|) ≤ (1 + (k : ℝ)) ^ J ∧
            (∀ (i : Fin N) (n : ℕ), |α i n| ≤ (n.divisors.card : ℝ) ^ J ∧
              |β i n| ≤ (n.divisors.card : ℝ) ^ J) ∧
            (∀ (i : Fin N) (n : ℕ), (⌊(H : ℝ) ^ x⌋₊ < n → α i n = 0) ∧
              (⌊(H : ℝ) ^ (14 / 25 - x : ℝ)⌋₊ < n → β i n = 0)) ∧
            ∀ r : ℕ, T < r → r ≤ D → Odd r →
              c r = Finset.univ.sum (fun i => b i * r.divisors.sum (fun d => α i d * β i (r / d))))) →
      |highErr| ≤ ε * scale := by
  simpa only [DirichletGRH, highModuli, oddInterval, HasRequiredSplittings,
    divisorConvolution, weightedError, progressionError, scale, Finset.mem_filter, Finset.mem_Ioc,
    and_imp] using highModulusClosure_of_piece_estimates hanalytic

end Goldbach.Dyadic2k.HighModulus
end

/- Source module HighModulus.HeathBrown

-/
section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def truncatedMoebius (Z : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ Z then (μ : ArithmeticFunction ℝ) n else 0, by simp⟩

private theorem convolution_vanishes_below {f g : ArithmeticFunction ℝ} {A B : ℕ}
    (hf : ∀ n < A, f n = 0) (hg : ∀ n < B, g n = 0) (n : ℕ) (hn : n < A * B) :
    (f * g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  intro p hp
  have hprod := (Nat.mem_divisorsAntidiagonal.mp hp).1
  by_cases h₁ : p.1 < A
  · rw [hf p.1 h₁, zero_mul]
  · have h₂ : p.2 < B := by
      by_contra! hn₂
      exact hn.not_ge (hprod ▸ Nat.mul_le_mul (le_of_not_gt h₁) hn₂)
    rw [hg p.2 h₂, mul_zero]

private theorem convolution_pow_vanishes_below {f : ArithmeticFunction ℝ} {A : ℕ}
    (hf : ∀ n < A, f n = 0) (j n : ℕ) (hn : n < A ^ j) : (f ^ j) n = 0 := by
  induction j generalizing n with
  | zero =>
    have hn₀ : n = 0 := by simpa using hn
    simp [hn₀]
  | succ j ih =>
    rw [pow_succ] at hn ⊢
    exact convolution_vanishes_below ih hf n hn

private theorem moebiusCutoff_remainder_vanishes (Z n : ℕ) (hn : n < Z + 1) :
    (1 - (ζ : ArithmeticFunction ℝ) * truncatedMoebius Z) n = 0 := by
  have hcut : ((ζ : ArithmeticFunction ℝ) * truncatedMoebius Z) n =
      ((ζ : ArithmeticFunction ℝ) * (μ : ArithmeticFunction ℝ)) n := by
    simp only [ArithmeticFunction.mul_apply]
    apply sum_congr rfl
    intro p hp
    obtain ⟨hprod, hn₀⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    have hp₂ : p.2 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn₀)
      ⟨p.1, by rw [← hprod, Nat.mul_comm]⟩
    have hpZ : p.2 ≤ Z := by omega
    simp [truncatedMoebius, hpZ]
  simp only [sub_apply, hcut, coe_zeta_mul_coe_moebius, sub_self]

def heathBrownFour (Z : ℕ) : ArithmeticFunction ℝ :=
  let m := truncatedMoebius Z
  let z : ArithmeticFunction ℝ := ζ
  4 * log * m - 6 * log * z * m ^ 2 + 4 * log * z ^ 2 * m ^ 3 - log * z ^ 3 * m ^ 4

theorem vonMangoldt_eq_heathBrownFour {Z n : ℕ} (hn : n < (Z + 1) ^ 4) :
    vonMangoldt n = heathBrownFour Z n := by
  let z : ArithmeticFunction ℝ := ζ
  let m := truncatedMoebius Z
  have h : vonMangoldt = heathBrownFour Z + vonMangoldt * (1 - z * m) ^ 4 := by
    unfold heathBrownFour
    rw [← vonMangoldt_mul_zeta]
    dsimp only [m, z]
    ring
  have hrem : (vonMangoldt * (1 - z * m) ^ 4 : ArithmeticFunction ℝ) n = 0 := by
    have hΛ : ∀ d : ℕ, d < 1 → vonMangoldt d = 0 := by
      intro d hd
      simp [Nat.lt_one_iff.mp hd]
    have hv : ∀ d < (Z + 1) ^ 4, ((1 - z * m) ^ 4 : ArithmeticFunction ℝ) d = 0 :=
      convolution_pow_vanishes_below (moebiusCutoff_remainder_vanishes Z) 4
    exact convolution_vanishes_below hΛ hv n (by rwa [one_mul])
  have heval := congrArg (fun f : ArithmeticFunction ℝ => f n) h
  simpa only [add_apply, hrem, add_zero] using heval

theorem vonMangoldt_eq_heathBrownFour_dyadic {k n : ℕ} (hk : 0 < k) (hn : n ≤ 2 ^ k) :
    vonMangoldt n = heathBrownFour ⌊((2 ^ k : ℕ) : ℝ) ^ (1 / 3 - 1 / 1000 : ℝ)⌋₊ n := by
  let H : ℝ := (2 ^ k : ℕ)
  let β : ℝ := 1 / 3 - 1 / 1000
  let Z := ⌊H ^ β⌋₊
  have hH : 1 < H := by
    change (1 : ℝ) < ((2 ^ k : ℕ) : ℝ)
    exact_mod_cast (one_lt_pow₀ (by decide : (1 : ℕ) < 2) hk.ne')
  have hH₀ : 0 ≤ H := by positivity
  have hpow : H < (H ^ β) ^ (4 : ℕ) := by
    rw [← Real.rpow_mul_natCast hH₀]
    calc
      H = H ^ (1 : ℝ) := (Real.rpow_one H).symm
      _ < _ := Real.rpow_lt_rpow_of_exponent_lt hH (by norm_num [β])
  have hZ : H ^ β < (Z : ℝ) + 1 := Nat.lt_floor_add_one _
  have hfinal : H < (((Z + 1 : ℕ) : ℝ)) ^ (4 : ℕ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact hpow.trans_le (pow_le_pow_left₀ (by positivity) hZ.le _)
  apply vonMangoldt_eq_heathBrownFour
  change n < (Z + 1) ^ 4
  change ((2 ^ k : ℕ) : ℝ) < (((Z + 1 : ℕ) : ℝ)) ^ (4 : ℕ) at hfinal
  exact hn.trans_lt (by exact_mod_cast hfinal)

theorem progressionError_eq_heathBrownFour {k : ℕ} (hk : 0 < k) (r : ℕ) :
    progressionError (2 ^ k) r =
      let H : ℕ := 2 ^ k
      let Z := ⌊(H : ℝ) ^ (1 / 3 - 1 / 1000 : ℝ)⌋₊
      (∑ n ∈ (Ico 1 H).filter (fun n => Odd n ∧ n % r = H % r), heathBrownFour Z n) -
        (H : ℝ) / (r.totient : ℝ) := by
  unfold progressionError
  congr 1
  apply sum_congr rfl
  intro n hn
  exact vonMangoldt_eq_heathBrownFour_dyadic hk (mem_Ico.mp (mem_filter.mp hn).1).2.le

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module HBTwo

-/
section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def hbTwo (Z : ℕ) : ArithmeticFunction ℝ :=
  let M := truncatedMoebius Z
  log * M + log * M - (log * M) * ((ζ : ArithmeticFunction ℝ) * M)

private theorem cut_zero (Z : ℕ) {n : ℕ} (h : n ≤ Z) :
    (1 - (ζ : ArithmeticFunction ℝ) * truncatedMoebius Z) n = 0 := by
  have he : ((ζ : ArithmeticFunction ℝ) * truncatedMoebius Z) n =
      ((ζ : ArithmeticFunction ℝ) * (μ : ArithmeticFunction ℝ)) n := by
    simp only [ArithmeticFunction.mul_apply]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨he, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    have h₂ : p.2 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
      ⟨p.1, by rw [← he, Nat.mul_comm]⟩
    simp [truncatedMoebius, h₂.trans h]
  simp only [sub_apply, he, coe_zeta_mul_coe_moebius, sub_self]

theorem vonMangoldt_eq_hbTwo {Z n : ℕ} (hn : n < (Z + 1)^2) :
    vonMangoldt n = hbTwo Z n := by
  let M := truncatedMoebius Z
  let E := 1 - (ζ : ArithmeticFunction ℝ) * M
  have h : vonMangoldt = hbTwo Z + vonMangoldt * (E * E) := by
    unfold hbTwo
    rw [← vonMangoldt_mul_zeta]
    dsimp only [E, M]
    ring
  have hz : (vonMangoldt * (E * E)) n = 0 := by
    rw [ArithmeticFunction.mul_apply]
    refine sum_eq_zero fun p hp => ?_
    obtain ⟨he, hn₀⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    have h₂ : p.2 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn₀)
      ⟨p.1, by rw [← he, Nat.mul_comm]⟩
    apply mul_eq_zero_of_right
    rw [ArithmeticFunction.mul_apply]
    refine sum_eq_zero fun t ht => ?_
    have hh := (Nat.mem_divisorsAntidiagonal.mp ht).1
    by_cases hx : t.1 ≤ Z
    · exact mul_eq_zero_of_left (cut_zero Z hx) _
    · have hy : t.2 ≤ Z := by
        by_contra! hy
        have hv : (Z+1)^2 ≤ p.2 := by
          rw [pow_two, ← hh]
          exact Nat.mul_le_mul (by omega) hy
        omega
      exact mul_eq_zero_of_right _ (cut_zero Z hy)
  simpa only [add_apply, hz, add_zero] using congrArg (fun f : ArithmeticFunction ℝ => f n) h

theorem vonMangoldt_eq_hbTwo_sqrt {H n : ℕ} (hn : n ≤ H) :
    vonMangoldt n = hbTwo (Nat.sqrt H) n :=
  vonMangoldt_eq_hbTwo (hn.trans_lt (Nat.lt_succ_sqrt' H))

def hbKernel (H r n : ℕ) : ℝ :=
  (if n % r = H % r then 1 else 0) -
  (if n.Coprime r then (r.totient : ℝ)⁻¹ else 0)

def hbCentered (H r : ℕ) (F : ArithmeticFunction ℝ) : ℝ :=
  ∑ n ∈ (Ico 1 H).filter Odd, F n * hbKernel H r n

def hbMass (H r : ℕ) : ℝ :=
  ((∑ n ∈ ((Ico 1 H).filter Odd).filter (fun n => n.Coprime r), vonMangoldt n)
     - (H : ℝ)) / (r.totient : ℝ)

theorem progressionError_eq_hbTwo (H r : ℕ) :
    progressionError H r =
      let U := log * truncatedMoebius (Nat.sqrt H)
      let V := (ζ : ArithmeticFunction ℝ) * truncatedMoebius (Nat.sqrt H)
      2 * hbCentered H r U - hbCentered H r (U * V) + hbMass H r := by
  let S := (Ico 1 H).filter Odd
  have he : progressionError H r = hbCentered H r vonMangoldt + hbMass H r := by
    unfold progressionError hbCentered hbKernel hbMass
    simp only [mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, ← sum_filter,
      filter_filter, ← sum_mul, div_eq_mul_inv]
    ring
  rw [he]
  dsimp only
  congr 1
  unfold hbCentered
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [vonMangoldt_eq_hbTwo_sqrt (mem_Ico.mp (mem_filter.mp hn).1).2.le]
  simp only [hbTwo, sub_apply, add_apply]
  ring

theorem weightedError_eq_hbTwo (S : Finset ℕ) (H : ℕ) (c : ℕ → ℝ) :
    weightedError S c (progressionError H) =
      let U := log * truncatedMoebius (Nat.sqrt H)
      let V := (ζ : ArithmeticFunction ℝ) * truncatedMoebius (Nat.sqrt H)
      2 * weightedError S c (fun r => hbCentered H r U) -
        weightedError S c (fun r => hbCentered H r (U * V)) +
        weightedError S c (hbMass H) := by
  simp only [weightedError, progressionError_eq_hbTwo, mul_add, mul_sub, sum_add_distrib,
    sum_sub_distrib, mul_sum]
  simp_rw [mul_left_comm (c _) (2 : ℝ)]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module HBBoxes

-/
section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.zeta
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

 
 
theorem hb_unfold (H : ℕ) (A B : ArithmeticFunction ℝ) (W : ℕ → ℝ)
    (hW : ∀ n, H < n → W n = 0) :
    (∑ n ∈ Ioc 0 H, (A * B) n * W n) =
      ∑ x ∈ Ioc 0 H, ∑ y ∈ Ioc 0 H, A x * B y * W (x*y) := by
  let U := Ioc 0 H
  let V := (U ×ˢ U).filter (fun p => p.1 * p.2 ≤ H)
  have hf : (∑ p ∈ V, A p.1 * B p.2 * W (p.1*p.2)) =
      ∑ p ∈ U ×ˢ U, A p.1 * B p.2 * W (p.1*p.2) := by
    refine sum_subset (filter_subset _ _) fun p hp hnp => ?_
    have hh : H < p.1*p.2 := lt_of_not_ge fun h => hnp (mem_filter.mpr ⟨hp,h⟩)
    rw [hW _ hh, mul_zero]
  rw [← sum_product', ← hf]
  simp_rw [ArithmeticFunction.mul_apply, sum_mul]
  rw [sum_sigma']
  refine sum_bij' (fun p _ => p.2) (fun p _ => ⟨p.1*p.2,p⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hn,hp⟩ := mem_sigma.mp hp
    obtain ⟨he,hne⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    have h₁ := Nat.le_of_dvd hl (show p.2.1 ∣ p.1 from ⟨p.2.2, he.symm⟩)
    have h₂ := Nat.le_of_dvd hl (show p.2.2 ∣ p.1 from ⟨p.2.1, by rw [← he, Nat.mul_comm]⟩)
    have hpos : 0 < p.2.1 ∧ 0 < p.2.2 := by
      simpa only [Nat.pos_iff_ne_zero, ne_eq, Nat.mul_eq_zero, not_or] using (show 0 < p.2.1 * p.2.2 by rwa [he])
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨hpos.1,h₁.trans hu⟩,
      mem_Ioc.mpr ⟨hpos.2,h₂.trans hu⟩⟩,he.le.trans hu⟩
  · intro p hp
    obtain ⟨hmem,hprod⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hmem
    have hpos := Nat.mul_pos (mem_Ioc.mp hx).1 (mem_Ioc.mp hy).1
    exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hpos,hprod⟩,Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,hpos.ne'⟩⟩
  · intro p hp
    exact congrArg (fun n => (⟨n,p.2⟩ : Σ _ : ℕ, ℕ × ℕ))
      (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hp).2).1
  · intro p _; rfl
  · intro p hp
    simp only [(Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hp).2).1]

def hbMask (H r v : ℕ) : ℝ := if v < H ∧ Odd v then hbKernel H r v else 0

theorem hbCentered_mask (H r : ℕ) (F : ArithmeticFunction ℝ) :
    hbCentered H r F = ∑ v ∈ Ioc 0 H, F v * hbMask H r v := by
  unfold hbCentered hbMask
  simp only [mul_ite,mul_zero,← sum_filter]
  congr 1
  ext v
  simp only [mem_filter,mem_Ico,mem_Ioc, Nat.odd_iff]
  omega

theorem hb_masked_pair (H r : ℕ) (A B : ArithmeticFunction ℝ) :
    hbCentered H r (A * B) =
      ∑ x ∈ Ioc 0 H, ∑ y ∈ Ioc 0 H, A x * B y * hbMask H r (x*y) := by
  rw [hbCentered_mask]
  exact hb_unfold H A B _ (fun n hn => by simp [hbMask, not_lt.mpr hn.le])

theorem hb_masked_quad (H r : ℕ) (A B C D : ArithmeticFunction ℝ) :
    hbCentered H r ((A * B) * (C * D)) =
      ∑ x ∈ Ioc 0 H, ∑ y ∈ Ioc 0 H, ∑ z ∈ Ioc 0 H, ∑ w ∈ Ioc 0 H,
        A x * B y * (C z * D w * hbMask H r ((x*y)*(z*w))) := by
  rw [hb_masked_pair]
  let U := Ioc 0 H
  let F (m : ℕ) := ∑ n ∈ U, (C * D) n * hbMask H r (m*n)
  have hF (m : ℕ) (hm : H < m) : F m = 0 := by
    apply sum_eq_zero
    intro n hn
    have hh := hm.trans_le (Nat.le_mul_of_pos_right m (mem_Ioc.mp hn).1)
    simp [hbMask,not_lt.mpr hh.le]
  simp_rw [mul_assoc ((A * B) _) ((C * D) _) _, ← mul_sum]
  change (∑ m ∈ U, (A * B) m * F m) = _
  rw [hb_unfold H A B F hF]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  have hpos := Nat.mul_pos (mem_Ioc.mp hx).1 (mem_Ioc.mp hy).1
  have hg (n : ℕ) (hn : H < n) : hbMask H r (x*y*n) = 0 := by
    have hh := hn.trans_le (Nat.le_mul_of_pos_left n hpos)
    simp [hbMask,not_lt.mpr hh.le]
  unfold F
  rw [hb_unfold H C D (fun n => hbMask H r (x*y*n)) hg]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module LowModulus

-/
section
noncomputable section

namespace Goldbach.Dyadic2k.HighModulus

theorem grh_dyadic_odd_progression (hGRH : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ k r : ℕ, 0 < k → Odd r →
      |progressionError (2 ^ k) r| ≤
        C * Real.sqrt (2 ^ k : ℕ) * (Real.log (4 * (r : ℝ) * ((2 ^ k : ℕ) : ℝ))) ^ 2 := by
  obtain ⟨C, hC, hAP⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  refine ⟨C, hC, ?_⟩
  intro k r hk hr
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let H : ℕ := 2 ^ (j + 1)
  have heven : Even H := by
    refine ⟨2 ^ j, ?_⟩
    simp only [H, pow_succ, mul_two]
  have hlarge : 2 ≤ H := by
    have hpow : 0 < (2 : ℕ) ^ j := by positivity
    simp only [H, pow_succ, mul_two]
    omega
  have hrpos : 0 < r := by
    obtain ⟨a, ha⟩ := hr
    omega
  have hc : H.Coprime r := hr.coprime_two_left.pow_left _
  have hin := hAP (2 * r) (H + r) H (by positivity)
    (coprime_doubled_modulus heven hr hc) hlarge
  rw [← progressionError_doubled_modulus heven hr] at hin
  change |progressionError H r| ≤ C * Real.sqrt H * (Real.log (4 * (r : ℝ) * (H : ℝ))) ^ 2
  have harg : 2 * ((2 * r : ℕ) : ℝ) * (H : ℝ) = 4 * (r : ℝ) * (H : ℝ) := by
    push_cast
    ring
  simpa only [harg] using hin

theorem grh_lowModulus_weighted_mass (hGRH : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k cutoff : ℕ) (c : ℕ → ℝ), 0 < k → cutoff ≤ 2 ^ k →
      |weightedError (oddInterval 0 cutoff) c (progressionError (2 ^ k))| ≤
        C * Real.sqrt (2 ^ k : ℕ) * (Real.log (2 ^ k : ℕ)) ^ 2 *
          ∑ r ∈ oddInterval 0 cutoff, |c r| := by
  obtain ⟨C, hC, hpoint⟩ := grh_dyadic_odd_progression hGRH
  refine ⟨16 * C, by positivity, ?_⟩
  intro k cutoff c hk hcutoff
  have hH₂_nat : 2 ≤ (2 : ℕ) ^ k := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hpow : 0 < (2 : ℕ) ^ j := by positivity
    rw [pow_succ, mul_two]
    omega
  let H : ℝ := (2 ^ k : ℕ)
  have hH₂ : 2 ≤ H := by
    dsimp only [H]
    exact_mod_cast hH₂_nat
  have hl : 0 ≤ Real.log H := Real.log_nonneg (by linarith)
  have hpoint' (r : ℕ) (hr : r ∈ oddInterval 0 cutoff) :
      |progressionError (2 ^ k) r| ≤ 16 * C * Real.sqrt H * (Real.log H) ^ 2 := by
    obtain ⟨hinterval, hodd⟩ := Finset.mem_filter.mp hr
    obtain ⟨hrpos, hrcut⟩ := Finset.mem_Ioc.mp hinterval
    have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast hrpos
    have hrH : (r : ℝ) ≤ H := by
      dsimp only [H]
      exact_mod_cast hrcut.trans hcutoff
    have harg : 4 * (r : ℝ) * H ≤ H ^ 4 := by
      calc
        _ ≤ 4 * H * H := by gcongr
        _ = 4 * H ^ 2 := by ring
        _ ≤ H ^ 2 * H ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg H)
        _ = _ := by ring
    have harg₀ : 1 ≤ 4 * (r : ℝ) * H := by nlinarith
    have hlog : Real.log (4 * (r : ℝ) * H) ≤ 4 * Real.log H := by
      calc
        _ ≤ Real.log (H ^ (4 : ℕ)) := Real.log_le_log (by positivity) harg
        _ = _ := by rw [Real.log_pow]; norm_num
    have hlog₀ : 0 ≤ Real.log (4 * (r : ℝ) * H) := Real.log_nonneg harg₀
    calc
      _ ≤ C * Real.sqrt H * (Real.log (4 * (r : ℝ) * H)) ^ 2 := hpoint k r hk hodd
      _ ≤ C * Real.sqrt H * (4 * Real.log H) ^ 2 := by gcongr
      _ = _ := by ring
  unfold weightedError
  calc
    _ ≤ ∑ r ∈ oddInterval 0 cutoff, |c r * progressionError (2 ^ k) r| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ oddInterval 0 cutoff, 16 * C * Real.sqrt H * (Real.log H) ^ 2 * |c r| := by
      apply Finset.sum_le_sum
      intro r hr
      rw [abs_mul, mul_comm |c r|]
      exact mul_le_mul_of_nonneg_right (hpoint' r hr) (abs_nonneg _)
    _ = _ := by rw [Finset.mul_sum]

private theorem divisorFactor_power_bound (B p a : ℕ) (hB : 0 < B) (hp : 2 ≤ p) :
    (a + 1) ^ B ≤ (if p < 2 ^ B then B ^ B else 1) * p ^ a := by
  split_ifs with hpB
  · have hquot : B * (a / B) ≤ a := by
      simpa only [Nat.mul_comm] using Nat.div_mul_le_self a B
    have hdecomp := Nat.mod_add_div a B
    have hmod := Nat.mod_lt a hB
    have ha : a + 1 ≤ B * (a / B + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have hshort : a / B + 1 ≤ p ^ (a / B) :=
      (show a / B < 2 ^ (a / B) from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp _)
    calc
      _ ≤ (B * p ^ (a / B)) ^ B := Nat.pow_le_pow_left
        (ha.trans (Nat.mul_le_mul_left B hshort)) _
      _ = B ^ B * p ^ (B * (a / B)) := by rw [mul_pow, ← pow_mul, Nat.mul_comm (a / B) B]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hquot)
  · calc
      _ ≤ ((2 : ℕ) ^ a) ^ B := Nat.pow_le_pow_left (show a < 2 ^ a from Nat.lt_two_pow_self) _
      _ = ((2 : ℕ) ^ B) ^ a := pow_right_comm _ _ _
      _ ≤ _ := by simpa only [one_mul] using Nat.pow_le_pow_left (le_of_not_gt hpB) a

theorem card_divisors_le_rpow (B n : ℕ) (hB : 0 < B) (hn : n ≠ 0) :
    (n.divisors.card : ℝ) ≤ (B : ℝ) ^ (2 ^ B : ℕ) * (n : ℝ) ^ (1 / (B : ℝ)) := by
  let weight : ℕ → ℕ := fun p => if p < 2 ^ B then B ^ B else 1
  have hsize : (n.primeFactors.filter (fun p => p < 2 ^ B)).card ≤ 2 ^ B := by
    calc
      _ ≤ (Finset.range (2 ^ B)).card := Finset.card_le_card
        (fun _ hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      _ = _ := Finset.card_range _
  have hprod : (∏ p ∈ n.primeFactors, weight p) ≤ (B ^ (2 ^ B)) ^ B := by
    unfold weight
    rw [← Finset.prod_filter, Finset.prod_const, pow_right_comm B]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_right hB hsize) B
  have hpow : n.divisors.card ^ B ≤ (B ^ (2 ^ B)) ^ B * n := by
    calc
      _ = ∏ p ∈ n.primeFactors, (n.factorization p + 1) ^ B := by
        rw [Nat.card_divisors hn, Finset.prod_pow]
      _ ≤ ∏ p ∈ n.primeFactors, weight p * p ^ n.factorization p := by
        apply Finset.prod_le_prod
        intro p hp
        exact divisorFactor_power_bound B p (n.factorization p) hB
          (Nat.prime_of_mem_primeFactors hp).two_le
      _ = (∏ p ∈ n.primeFactors, weight p) * n := by
        rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn]
      _ ≤ _ := Nat.mul_le_mul_right n hprod
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hB.ne').mp
  rw [mul_pow]
  have hpower : ((n : ℝ) ^ (1 / (B : ℝ))) ^ B = (n : ℝ) := by
    have hdiv : 1 / (B : ℝ) * (B : ℝ) = 1 := by field_simp
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), hdiv, Real.rpow_one]
  rw [hpower]
  exact_mod_cast hpow

def lowCutoff (k : ℕ) : ℕ :=
  ⌊((2 ^ k : ℕ) : ℝ) ^ (499 / 1000 : ℝ)⌋₊

theorem grh_subrootCutoff_power_bound (hGRH : DirichletGRH) (J : ℕ) {α η : ℝ}
    (hα : α ≤ 1) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k T : ℕ) (c : ℕ → ℝ), 0 < k →
      (T : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ α →
      (∀ r ∈ oddInterval 0 T, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) →
      |weightedError (oddInterval 0 T) c (progressionError (2 ^ k))| ≤
        C * (((2 ^ k : ℕ) : ℝ) ^ (1 / 2 + α + η)) * (Real.log (2 ^ k : ℕ)) ^ 2 := by
  obtain ⟨C, hC, hmass⟩ := grh_lowModulus_weighted_mass hGRH
  obtain ⟨B, hB'⟩ := exists_nat_gt ((J : ℝ) / η)
  have hB : 0 < B := by
    exact_mod_cast (div_nonneg (Nat.cast_nonneg J) hη.le).trans_lt hB'
  let M : ℝ := (J + 1 : ℝ) * ((B : ℝ) ^ (2 ^ B : ℕ)) ^ J
  have hM : 0 < M := by positivity
  refine ⟨C * M, by positivity, ?_⟩
  intro k T c hk hT hc
  let H : ℝ := (2 ^ k : ℕ)
  have hH : 1 ≤ H := by
    dsimp only [H]
    exact_mod_cast (one_le_pow₀ (by decide : (1 : ℕ) ≤ 2) : 1 ≤ (2 : ℕ) ^ k)
  have hH0 : 0 < H := by positivity
  have hTH : T ≤ 2 ^ k := by
    have hreal : (T : ℝ) ≤ H := hT.trans (by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hH hα)
    dsimp only [H] at hreal
    exact_mod_cast hreal
  have hJ : 1 / (B : ℝ) * (J : ℝ) ≤ η := by
    rw [one_div, inv_mul_eq_div]
    exact (div_le_iff₀ (by positivity : 0 < (B : ℝ))).mpr
      (by simpa only [mul_comm] using (div_lt_iff₀ hη).mp hB' |>.le)
  have hterm (r : ℕ) (hr : r ∈ oddInterval 0 T) : |c r| ≤ M * H ^ η := by
    obtain ⟨hr0, hrT⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1
    have hrH : (r : ℝ) ≤ H := by
      dsimp only [H]
      exact_mod_cast hrT.trans hTH
    have hdiv := card_divisors_le_rpow B r hB hr0.ne'
    calc
      _ ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J := hc r hr
      _ ≤ (J + 1 : ℝ) * ((B : ℝ) ^ (2 ^ B : ℕ) * H ^ (1 / (B : ℝ))) ^ J := by
        gcongr
        exact hdiv.trans (by gcongr)
      _ = M * H ^ (1 / (B : ℝ) * (J : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast (H ^ (1 / (B : ℝ))), ← Real.rpow_mul hH0.le]
        dsimp only [M]
        rw [mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH hJ) hM.le
  have hcard : (oddInterval 0 T).card ≤ T := (Finset.card_filter_le _ _).trans (by simp)
  have hcoeff : (∑ r ∈ oddInterval 0 T, |c r|) ≤ H ^ α * (M * H ^ η) := by
    calc
      _ ≤ ∑ _r ∈ oddInterval 0 T, M * H ^ η := Finset.sum_le_sum hterm
      _ = ((oddInterval 0 T).card : ℝ) * (M * H ^ η) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((by exact_mod_cast hcard :
        ((oddInterval 0 T).card : ℝ) ≤ (T : ℝ)).trans hT) (by positivity)
  calc
    _ ≤ C * Real.sqrt H * (Real.log H) ^ 2 * (∑ r ∈ oddInterval 0 T, |c r|) :=
      hmass k T c hk hTH
    _ ≤ C * Real.sqrt H * (Real.log H) ^ 2 * (H ^ α * (M * H ^ η)) :=
      mul_le_mul_of_nonneg_left hcoeff (by positivity)
    _ = (C * M) * (H ^ (1 / 2 : ℝ) * H ^ α * H ^ η) * (Real.log H) ^ 2 := by
      rw [Real.sqrt_eq_rpow]
      ac_rfl
    _ = _ := by rw [← Real.rpow_add hH0, ← Real.rpow_add hH0]

theorem grh_lowCutoff_power_bound (hGRH : DirichletGRH) (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (c : ℕ → ℝ), 0 < k →
      (∀ r ∈ oddInterval 0 (lowCutoff k), |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) →
      |weightedError (oddInterval 0 (lowCutoff k)) c (progressionError (2 ^ k))| ≤
        C * (((2 ^ k : ℕ) : ℝ) ^ (1999 / 2000 : ℝ)) * (Real.log (2 ^ k : ℕ)) ^ 2 := by
  obtain ⟨C, hC, h⟩ := grh_subrootCutoff_power_bound hGRH J (α := 499 / 1000) (η := 1 / 2000) (by norm_num) (by norm_num)
  refine ⟨C, hC, fun k c hk hc => ?_⟩
  simpa only [show (1 / 2 : ℝ) + 499 / 1000 + 1 / 2000 = 1999 / 2000 by norm_num] using
    h k (lowCutoff k) c hk (Nat.floor_le (by positivity)) hc

open Filter Asymptotics

theorem grh_subrootCutoff_saving (hGRH : DirichletGRH) (J : ℕ) {α ε : ℝ} (hα : α < 1 / 2) (hε : 0 < ε) :
    ∃ K : ℕ, 64 ≤ K ∧ ∀ k : ℕ, K ≤ k → ∀ (T : ℕ) (c : ℕ → ℝ),
      (T : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ α →
      (∀ r ∈ oddInterval 0 T, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) →
      |weightedError (oddInterval 0 T) c (progressionError (2 ^ k))| ≤ ε * scale k := by
  let δ : ℝ := (1 / 2 - α) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hα₁ : α ≤ 1 := by linarith
  have hexp : (1 / 2 : ℝ) + α + δ = 1 - δ := by dsimp [δ]; ring
  obtain ⟨C, hC, hpow⟩ := grh_subrootCutoff_power_bound hGRH J hα₁ hδ
  have hlogs : ∀ᶠ x : ℝ in atTop,
      Real.log x ^ (3 : ℕ) ≤ (ε / C) * x ^ δ := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop 3
      hδ).bound (div_pos hε hC),
      eventually_ge_atTop (1 : ℝ)] with x hx h1
    have hnonneg : 0 ≤ x := by linarith
    have hlog := Real.log_nonneg h1
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog _),
      abs_of_nonneg (Real.rpow_nonneg hnonneg _), ← Real.rpow_natCast,
      Nat.cast_ofNat] using hx
  obtain ⟨Y, hY⟩ := eventually_atTop.mp hlogs
  refine ⟨max 64 ⌈Y⌉₊, le_max_left _ _, ?_⟩
  intro k hk T c hT hc
  have hk₆₄ : 64 ≤ k := (le_max_left _ _).trans hk
  have hk₀ : 0 < k := by omega
  let H : ℝ := (2 ^ k : ℕ)
  have hkH_nat : k < 2 ^ k := Nat.lt_two_pow_self
  have hkH : (k : ℝ) < H := by
    dsimp only [H]
    exact_mod_cast hkH_nat
  have hH₁ : 1 < H := by
    have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk₀
    exact hk₁.trans_lt hkH
  have hH₀ : 0 < H := by linarith
  have hceil : ⌈Y⌉₊ ≤ k := (le_max_right 64 ⌈Y⌉₊).trans hk
  have hceil' : (⌈Y⌉₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hceil
  have hYH : Y ≤ H := (Nat.le_ceil Y).trans (hceil'.trans hkH.le)
  have hlog : 0 < Real.log H := Real.log_pos hH₁
  have hh := hpow k T c hk₀ hT hc
  rw [hexp] at hh
  refine hh.trans ?_
  change C * H ^ (1 - δ) * (Real.log H) ^ 2 ≤ ε * (H / Real.log H)
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hlog).mpr
  calc
    _ = C * H ^ (1 - δ) * (Real.log H) ^ 3 := by ring
    _ ≤ C * H ^ (1 - δ) * ((ε / C) * H ^ δ) :=
      mul_le_mul_of_nonneg_left (hY H hYH) (by positivity)
    _ = (C * (ε / C)) * (H ^ (1 - δ) * H ^ δ) := by ring
    _ = _ := by
      rw [← Real.rpow_add hH₀, sub_add_cancel,
        Real.rpow_one, show C * (ε / C) = ε by field_simp]

theorem grh_lowCutoff_saving (hGRH : DirichletGRH) (J : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, 64 ≤ K ∧ ∀ k : ℕ, K ≤ k → ∀ c : ℕ → ℝ,
      (∀ r ∈ oddInterval 0 (lowCutoff k), |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) →
      |weightedError (oddInterval 0 (lowCutoff k)) c (progressionError (2 ^ k))| ≤ ε * scale k := by
  obtain ⟨K, hK, h⟩ := grh_subrootCutoff_saving hGRH J (α := 499 / 1000) (by norm_num) hε
  exact ⟨K, hK, fun k hk c => h k hk (lowCutoff k) c (Nat.floor_le (by positivity))⟩

  
theorem grh_subrootInterval_saving (hGRH : DirichletGRH) (J : ℕ) {α ε : ℝ} (hα : α < 1 / 2) (hε : 0 < ε) :
    ∃ K : ℕ, 64 ≤ K ∧ ∀ k : ℕ, K ≤ k → ∀ (T U : ℕ) (c : ℕ → ℝ),
      (U : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ α →
      (∀ r ∈ oddInterval T U, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) →
      |weightedError (oddInterval T U) c (progressionError (2 ^ k))| ≤ ε * scale k := by
  obtain ⟨K, hK, h⟩ := grh_subrootCutoff_saving hGRH J hα hε
  refine ⟨K, hK, fun k hk T U c hU hc => ?_⟩
  let b (r : ℕ) := if T < r then c r else 0
  have hSet : oddInterval T U = (oddInterval 0 U).filter (fun r => T < r) := by
    ext r
    simp only [oddInterval, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hTr, hrU⟩, hOdd⟩
      exact ⟨⟨⟨(Nat.zero_le T).trans_lt hTr, hrU⟩, hOdd⟩, hTr⟩
    · rintro ⟨⟨⟨_, hrU⟩, hOdd⟩, hTr⟩
      exact ⟨⟨hTr, hrU⟩, hOdd⟩
  have hb (r : ℕ) (hr : r ∈ oddInterval 0 U) : |b r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J := by
    by_cases hTr : T < r
    · have hMem : r ∈ oddInterval T U := hSet.symm ▸ Finset.mem_filter.mpr ⟨hr, hTr⟩
      simpa only [b, ite_eq_left hTr] using hc r hMem
    · simp only [b, ite_eq_right hTr, abs_zero]
      positivity
  have hc' := h k hk U b hU hb
  have heq : weightedError (oddInterval T U) c (progressionError (2 ^ k)) =
      weightedError (oddInterval 0 U) b (progressionError (2 ^ k)) := by
    rw [hSet, weightedError, weightedError, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hTr : T < r <;> simp [b, hTr]
  rwa [heq]

end Goldbach.Dyadic2k.HighModulus
end

/- Source module ConductorBudget

-/
section
open Filter Asymptotics

namespace Goldbach.Dyadic2k.HighModulus

noncomputable section

def conductorMass (U s : ℕ) : ℝ :=
  ∑ d ∈ s.divisors.filter (fun d => d ≤ U), (d.totient : ℝ)

theorem conductorMass_sum_le (D U : ℕ) :
    (∑ s ∈ Finset.Ioc 0 D, conductorMass U s / (s.totient : ℝ)) ≤
      (U : ℝ) * ∑ j ∈ Finset.Ioc 0 D, (j.totient : ℝ)⁻¹ := by
  let a : ArithmeticFunction ℝ := ⟨fun d => if d ≠ 0 ∧ d ≤ U then 1 else 0, by simp⟩
  let f : ArithmeticFunction ℝ := ⟨fun n => (n.totient : ℝ)⁻¹, by simp⟩
  have hconv (s : ℕ) : (a * f) s = ∑ d ∈ s.divisors.filter (fun d => d ≤ U), f (s / d) := by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun d j => a d * f j), Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases hdU : d ≤ U <;> simp [a, (Nat.pos_of_mem_divisors hd).ne', hdU]
  have hpoint (s : ℕ) (hs : 0 < s) : conductorMass U s / (s.totient : ℝ) ≤ (a * f) s := by
    rw [conductorMass, Finset.sum_div, hconv]
    apply Finset.sum_le_sum
    intro d hd
    have hdv := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
    have heq := Nat.mul_div_cancel' hdv
    have hφ : (0 : ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.mpr hs
    have hq : 0 < s / d := Nat.pos_of_ne_zero (fun h => hs.ne' (by simpa [h] using heq.symm))
    have hqφ : (0 : ℝ) < (s / d).totient := by exact_mod_cast Nat.totient_pos.mpr hq
    change (d.totient : ℝ) / s.totient ≤ ((s / d).totient : ℝ)⁻¹
    rw [← one_div, div_le_div_iff₀ hφ hqφ, one_mul]
    exact_mod_cast (heq ▸ Nat.totient_super_multiplicative d (s / d))
  let L := ∑ j ∈ Finset.Ioc 0 D, (j.totient : ℝ)⁻¹
  have hL : 0 ≤ L := Finset.sum_nonneg (fun _ _ => by positivity)
  calc
    _ ≤ ∑ s ∈ Finset.Ioc 0 D, (a * f) s := Finset.sum_le_sum (fun s hs =>
      hpoint s (Finset.mem_Ioc.mp hs).1)
    _ = ∑ s ∈ Finset.Ioc 0 D, a s * ∑ j ∈ Finset.Ioc 0 (D / s), f j :=
      ArithmeticFunction.sum_Ioc_mul_eq_sum_sum a f D
    _ ≤ ∑ s ∈ Finset.Ioc 0 D, a s * L := by
      apply Finset.sum_le_sum
      intro s hs
      have hs₀ : s ≠ 0 := (Finset.mem_Ioc.mp hs).1.ne'
      apply mul_le_mul_of_nonneg_left _ (by simp [a, hs₀]; split_ifs <;> norm_num)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.Ioc_subset_Ioc_right (Nat.div_le_self D s)
      · intro j _ _
        change 0 ≤ (j.totient : ℝ)⁻¹
        positivity
    _ = ∑ _s ∈ (Finset.Ioc 0 D).filter (fun s => s ≤ U), L := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro s hs
      have hs₀ : s ≠ 0 := (Finset.mem_Ioc.mp hs).1.ne'
      by_cases h : s ≤ U <;> simp [a, hs₀, h]
    _ = ((Finset.Ioc 0 D).filter (fun s => s ≤ U)).card * L := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hL
      have hcard : ((Finset.Ioc 0 D).filter (fun s => s ≤ U)).card ≤ U := by
        calc
          _ ≤ (Finset.Ioc 0 U).card := Finset.card_le_card fun s hs =>
            Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp hs).1).1,
              (Finset.mem_filter.mp hs).2⟩
          _ = U := by simp
      exact_mod_cast hcard

theorem conductor_error_le_budget {D U : ℕ} {W E : ℝ} (hW : 0 ≤ W) (hE : 0 ≤ E)
    (weight term : ℕ → ℝ) (hw : ∀ s ∈ Finset.Ioc 0 D, |weight s| ≤ W)
    (ht : ∀ s ∈ Finset.Ioc 0 D, |term s| ≤ E * conductorMass U s) :
    |∑ s ∈ Finset.Ioc 0 D, weight s * term s / (s.totient : ℝ)| ≤
      W * E * ((U : ℝ) * ∑ j ∈ Finset.Ioc 0 D, (j.totient : ℝ)⁻¹) := by
  calc
    _ ≤ ∑ s ∈ Finset.Ioc 0 D, |weight s * term s / (s.totient : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ Finset.Ioc 0 D, W * E * (conductorMass U s / (s.totient : ℝ)) := by
      apply Finset.sum_le_sum
      intro s hs
      rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ s.totient), ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [mul_assoc]
      exact mul_le_mul (hw s hs) (ht s hs) (abs_nonneg _) hW
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (conductorMass_sum_le D U) (mul_nonneg hW hE)

private theorem reciprocal_totient_le_divisor_card {n : ℕ} (hn : 0 < n) :
    (n.totient : ℝ)⁻¹ ≤ (n.divisors.card : ℝ) / (n : ℝ) := by
  have hφ := Nat.totient_pos.mpr hn
  have hb : n ≤ n.divisors.card * n.totient := calc
    n = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
    _ ≤ ∑ _d ∈ n.divisors, n.totient := Finset.sum_le_sum (fun d hd =>
      Nat.le_of_dvd hφ (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)))
    _ = _ := by simp
  rw [← one_div, div_le_div_iff₀ (by exact_mod_cast hφ) (by exact_mod_cast hn), one_mul]
  exact_mod_cast hb

theorem reciprocal_totient_le_divisor_card_div {n : ℕ} (hn : 0 < n) :
    (n.totient : ℝ)⁻¹ ≤ (n.divisors.card : ℝ) / (n : ℝ) :=
  reciprocal_totient_le_divisor_card hn

theorem reciprocal_totient_sum_le (D : ℕ) :
    (∑ d ∈ Finset.Ioc 0 D, (d.totient : ℝ)⁻¹) ≤ (1 + Real.log (D : ℝ)) ^ 2 := by
  let f : ArithmeticFunction ℝ := ⟨fun n => (n : ℝ)⁻¹, by simp⟩
  have hconv (n : ℕ) : (f * f) n = (n.divisors.card : ℝ) / (n : ℝ) := by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun d j => f d * f j)]
    trans ∑ _d ∈ n.divisors, (n : ℝ)⁻¹
    · apply Finset.sum_congr rfl
      intro d hd
      change (d : ℝ)⁻¹ * ((n / d : ℕ) : ℝ)⁻¹ = _
      rw [← mul_inv, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
    · simp [div_eq_mul_inv]
  have hI : Finset.Ioc 0 D = Finset.Icc 1 D := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have hH : (∑ d ∈ Finset.Ioc 0 D, f d) = (harmonic D : ℝ) := by
    simp only [hI, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, f]
    rfl
  have hnonneg : 0 ≤ (harmonic D : ℝ) := by
    rw [← hH]
    exact Finset.sum_nonneg (fun n _ => by change 0 ≤ (n : ℝ)⁻¹; positivity)
  calc
    _ ≤ ∑ d ∈ Finset.Ioc 0 D, (f * f) d := Finset.sum_le_sum (fun d hd =>
      (reciprocal_totient_le_divisor_card (Finset.mem_Ioc.mp hd).1).trans_eq (hconv d).symm)
    _ = ∑ d ∈ Finset.Ioc 0 D, f d * ∑ j ∈ Finset.Ioc 0 (D / d), f j :=
      ArithmeticFunction.sum_Ioc_mul_eq_sum_sum f f D
    _ ≤ ∑ d ∈ Finset.Ioc 0 D, f d * ∑ j ∈ Finset.Ioc 0 D, f j := by
      apply Finset.sum_le_sum
      intro d _
      apply mul_le_mul_of_nonneg_left _ (by change 0 ≤ (d : ℝ)⁻¹; positivity)
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right (Nat.div_le_self _ _))
      intro j _ _
      change 0 ≤ (j : ℝ)⁻¹
      positivity
    _ = (harmonic D : ℝ) ^ 2 := by rw [← Finset.sum_mul, hH, pow_two]
    _ ≤ _ := pow_le_pow_left₀ hnonneg (harmonic_le_one_add_log D) 2

 
 
theorem dyadic_conductor_component_saving {M C η ε : ℝ}
    (hM : 0 < M) (hC : 0 < C) (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ (D U : ℕ) (weight term : ℕ → ℝ),
      let H : ℝ := ((2 ^ k : ℕ) : ℝ)
      D ≤ 2 * 2 ^ k → (U : ℝ) ≤ H ^ (1 / 2 - η) →
      (∀ s ∈ Finset.Ioc 0 D, |weight s| ≤ M * H ^ (η / 2)) →
      (∀ s ∈ Finset.Ioc 0 D,
        |term s| ≤ C * Real.sqrt H * Real.log H ^ 2 * conductorMass U s) →
      |∑ s ∈ Finset.Ioc 0 D, weight s * term s / (s.totient : ℝ)| ≤ ε * scale k := by
  let B : ℝ := 9 * M * C
  have hB : 0 < B := by dsimp [B]; positivity
  have hlogs : ∀ᶠ H : ℝ in atTop, Real.log H ^ (5 : ℕ) ≤ (ε / B) * H ^ (η / 2) := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop 5 (half_pos hη)).bound (div_pos hε hB),
      eventually_ge_atTop (1 : ℝ)] with H hn hH₁
    have h₀ := zero_le_one.trans hH₁
    have hl := Real.log_nonneg hH₁
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hl _),
      abs_of_nonneg (Real.rpow_nonneg h₀ _), ← Real.rpow_natCast, Nat.cast_ofNat] using hn
  have hH : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)
  filter_upwards [hH.eventually hlogs, hH.eventually_ge_atTop (2 : ℝ),
    (Real.tendsto_log_atTop.comp hH).eventually_ge_atTop (1 : ℝ)] with k hk h₂ hlog₁ D U weight term
  dsimp only
  intro hD hU hw ht
  let H : ℝ := ((2 ^ k : ℕ) : ℝ)
  change 1 ≤ Real.log H at hlog₁
  have hH₀ : 0 < H := zero_lt_two.trans_le h₂
  have hlog : 0 < Real.log H := zero_lt_one.trans_le hlog₁
  have hDreal : (D : ℝ) ≤ 2 * H := by dsimp only [H]; exact_mod_cast hD
  have hlogD : Real.log (D : ℝ) ≤ 2 * Real.log H := by
    by_cases hD₀ : D = 0
    · simp [hD₀, hlog.le]
    · calc
        _ ≤ Real.log (2 * H) := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hD₀) hDreal
        _ = Real.log 2 + Real.log H := Real.log_mul (by norm_num) hH₀.ne'
        _ ≤ _ := by linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) h₂]
  have hbudget : ∑ j ∈ Finset.Ioc 0 D, (j.totient : ℝ)⁻¹ ≤ 9 * Real.log H ^ 2 := by
    calc
      _ ≤ (1 + Real.log (D : ℝ)) ^ 2 := reciprocal_totient_sum_le D
      _ ≤ (3 * Real.log H) ^ 2 := pow_le_pow_left₀
        (by linarith [Real.log_natCast_nonneg D]) (by linarith) _
      _ = _ := by ring
  have hweight : 0 ≤ M * H ^ (η / 2) := by positivity
  have hpoint : 0 ≤ C * Real.sqrt H * Real.log H ^ 2 := by positivity
  calc
    _ ≤ (M * H ^ (η / 2)) * (C * Real.sqrt H * Real.log H ^ 2) *
        ((U : ℝ) * ∑ j ∈ Finset.Ioc 0 D, (j.totient : ℝ)⁻¹) :=
      conductor_error_le_budget hweight hpoint weight term hw ht
    _ ≤ (M * H ^ (η / 2)) * (C * Real.sqrt H * Real.log H ^ 2) *
        (H ^ (1 / 2 - η) * (9 * Real.log H ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hweight hpoint)
      exact mul_le_mul hU hbudget (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = B * H ^ (1 - η / 2) * Real.log H ^ 4 := by
      rw [Real.sqrt_eq_rpow,
        show (1 - η / 2 : ℝ) = η / 2 + 1 / 2 + (1 / 2 - η) by ring,
        Real.rpow_add hH₀, Real.rpow_add hH₀]
      dsimp only [B]
      ring
    _ ≤ _ := by
      change B * H ^ (1 - η / 2) * Real.log H ^ 4 ≤ ε * (H / Real.log H)
      rw [← mul_div_assoc, le_div_iff₀ hlog, mul_assoc, ← pow_succ]
      calc
        _ ≤ B * H ^ (1 - η / 2) * ((ε / B) * H ^ (η / 2)) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
        _ = ε * (H ^ (1 - η / 2) * H ^ (η / 2)) := by field_simp
        _ = ε * H := by rw [← Real.rpow_add hH₀, sub_add_cancel, Real.rpow_one]

theorem dyadic_divisor_bounded_conductor_component_saving (J : ℕ) {C η ε : ℝ}
    (hC : 0 < C) (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ (D U : ℕ) (weight term : ℕ → ℝ),
      let H : ℝ := ((2 ^ k : ℕ) : ℝ)
      D ≤ 2 * 2 ^ k → (U : ℝ) ≤ H ^ (1 / 2 - η) →
      (∀ s ∈ Finset.Ioc 0 D, |weight s| ≤ (J + 1 : ℝ) * (s.divisors.card : ℝ) ^ J) →
      (∀ s ∈ Finset.Ioc 0 D,
        |term s| ≤ C * Real.sqrt H * Real.log H ^ 2 * conductorMass U s) →
      |∑ s ∈ Finset.Ioc 0 D, weight s * term s / (s.totient : ℝ)| ≤ ε * scale k := by
  obtain ⟨B, hb⟩ := exists_nat_gt (2 * (J : ℝ) / η)
  have hb₀ : (0 : ℝ) < B := (div_nonneg (by positivity) hη.le).trans_lt hb
  have hB : 0 < B := by exact_mod_cast hb₀
  have hJ : (1 / (B : ℝ)) * (J : ℝ) ≤ η / 2 := by
    rw [one_div, inv_mul_eq_div]
    apply (div_le_iff₀ hb₀).2
    have h := (div_lt_iff₀ hη).1 hb
    linarith only [h]
  let F : ℝ := (B : ℝ) ^ (2 ^ B : ℕ) * (2 : ℝ) ^ (1 / (B : ℝ))
  let M : ℝ := (J + 1 : ℝ) * F ^ J
  have hM : 0 < M := by dsimp only [M, F]; positivity
  filter_upwards [dyadic_conductor_component_saving hM hC hη hε] with k hk D U weight term
  dsimp only
  intro hD hU hw ht
  refine hk D U weight term hD hU ?_ ht
  intro s hs
  let H : ℝ := ((2 ^ k : ℕ) : ℝ)
  have hH : 1 ≤ H := by
    dsimp only [H]
    exact_mod_cast (one_le_pow₀ (by decide : (1 : ℕ) ≤ 2) : 1 ≤ (2 : ℕ) ^ k)
  have hH₀ := zero_lt_one.trans_le hH
  obtain ⟨hs₀, hsD⟩ := Finset.mem_Ioc.mp hs
  have hsH : (s : ℝ) ≤ 2 * H := by dsimp only [H]; exact_mod_cast hsD.trans hD
  have hdiv := card_divisors_le_rpow B s hB hs₀.ne'
  have hdiv' : (s.divisors.card : ℝ) ≤ F * H ^ (1 / (B : ℝ)) := by
    calc
      _ ≤ (B : ℝ) ^ (2 ^ B : ℕ) * (s : ℝ) ^ (1 / (B : ℝ)) := hdiv
      _ ≤ (B : ℝ) ^ (2 ^ B : ℕ) * (2 * H) ^ (1 / (B : ℝ)) := by gcongr
      _ = _ := by rw [Real.mul_rpow (by norm_num) hH₀.le, ← mul_assoc]
  calc
    _ ≤ (J + 1 : ℝ) * (s.divisors.card : ℝ) ^ J := hw s hs
    _ ≤ (J + 1 : ℝ) * (F * H ^ (1 / (B : ℝ))) ^ J := by gcongr
    _ = M * H ^ ((1 / (B : ℝ)) * (J : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast (H ^ (1 / (B : ℝ))), ← Real.rpow_mul hH₀.le]
      dsimp only [M]
      rw [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH hJ) hM.le

end

end Goldbach.Dyadic2k.HighModulus
end

/- Source module HBMass

-/
section
open GoldbachSmoothing GoldbachProgression ArithmeticFunction Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

set_option maxHeartbeats 1000000 in
theorem hb_twisted_bound (hGRH : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (X : ℕ), 2 ≤ X →
       ‖twistedVonMangoldt χ X - principalMainTerm χ X‖ ≤
       C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 := by
  classical
  have hSmoothed := Goldbach.uniform_smoothed_dirichlet_estimate hGRH
  obtain ⟨D, hD, hEstimate⟩ := hSmoothed
  refine ⟨D + 2, by linarith, ?_⟩
  intro q _ χ X hX
  let h := Real.sqrt (X : ℝ)
  let L := Real.log (2 * (q : ℝ) * (X : ℝ))
  let A : ℂ := ∑' n, twistedCoefficient χ n * cutoff (X : ℝ) h n
  let M : ℂ := Goldbach.principalFlag χ * kernel (X : ℝ) h 1
  let S : ℂ := twistedVonMangoldt χ X
  let P : ℂ := principalMainTerm χ X
  have hXR : 2 ≤ (X : ℝ) := by exact_mod_cast hX
  have hqR : 1 ≤ (q : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hh : 0 < h := Real.sqrt_pos.2 (by linarith)
  have hArg : 2 * (X : ℝ) ≤ 2 * (q : ℝ) * (X : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hL : 1 ≤ L := by
    have hlog2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hlog2
    have hlog4 : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    exact hlog4.trans (Real.log_le_log (by norm_num)
      ((by linarith : (4 : ℝ) ≤ 2 * (X : ℝ)).trans hArg))
  have hLsq : L ≤ L ^ 2 := by
    nlinarith [mul_nonneg (zero_le_one.trans hL) (sub_nonneg.mpr hL)]
  have hXS : ‖S - A‖ ≤ h * L ^ 2 := by
    calc
      ‖S - A‖ = ‖A - S‖ := norm_sub_rev _ _
      _ ≤ h * Real.log (2 * (X : ℝ)) := norm_twisted_smoothing_error χ X hX
      _ ≤ h * L ^ 2 := mul_le_mul_of_nonneg_left
        ((Real.log_le_log (by linarith) hArg).trans hLsq) hh.le
  have hAM : ‖A - M‖ ≤ D * h * L ^ 2 := hEstimate q χ X hX
  have hP : P = Goldbach.principalFlag χ * (X : ℂ) := by
    by_cases hχ : χ = 1 <;> simp [P, principalMainTerm, Goldbach.principalFlag, hχ]
  have hFlag : ‖Goldbach.principalFlag χ‖ ≤ 1 := by
    by_cases hχ : χ = 1 <;> simp [Goldbach.principalFlag, hχ]
  have hKernel : kernel (X : ℝ) h 1 - (X : ℂ) = ((h / 2 : ℝ) : ℂ) := by
    simp only [kernel_at_one hh, Complex.ofReal_add, Complex.ofReal_natCast, add_sub_cancel_left]
  have hHalf : 0 ≤ h / 2 := div_nonneg hh.le (by norm_num)
  have hMP : ‖M - P‖ ≤ h * L ^ 2 := by
    change ‖Goldbach.principalFlag χ * kernel (X : ℝ) h 1 - P‖ ≤ _
    rw [hP, ← mul_sub, hKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hHalf]
    calc
      _ ≤ 1 * (h / 2) := mul_le_mul_of_nonneg_right hFlag hHalf
      _ ≤ h := by linarith
      _ = h * 1 := (mul_one _).symm
      _ ≤ h * L ^ 2 := mul_le_mul_of_nonneg_left (hL.trans hLsq) hh.le
  change ‖S - P‖ ≤ (D + 2) * h * L ^ 2
  calc
    ‖S - P‖ ≤ ‖S - A‖ + ‖A - P‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖S - A‖ + (‖A - M‖ + ‖M - P‖) :=
      (add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _)
    _ ≤ h * L ^ 2 + (D * h * L ^ 2 + h * L ^ 2) :=
      (add_le_add hXS (add_le_add hAM hMP))
    _ = _ := by ring

def hbNumer (H r : ℕ) : ℝ :=
  (∑ n ∈ ((Ico 1 H).filter Odd).filter (fun n => n.Coprime r), vonMangoldt n) - (H : ℝ)

theorem hbNumer_twist {H : ℕ} (he : Even H) (r : ℕ) :
    (hbNumer H r : ℂ) = twistedVonMangoldt (1 : DirichletCharacter ℂ (2*r)) H -
      principalMainTerm (1 : DirichletCharacter ℂ (2*r)) H := by
  have hs : ((Ico 1 H).filter Odd).filter (fun n => n.Coprime r) =
      (range (H+1)).filter (fun n => n.Coprime (2*r)) := by
    ext n
    simp only [mem_filter, mem_range, mem_Ico, Nat.coprime_mul_iff_right,
      Nat.coprime_two_right]
    rw [Nat.even_iff] at he
    rw [Nat.odd_iff]
    omega
  unfold hbNumer twistedVonMangoldt
  rw [hs, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_natCast,
      sum_filter, principalMainTerm, ite_eq_left rfl]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  by_cases h : n.Coprime (2*r)
  · rw [ite_eq_left h, MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr h), one_mul]
  · rw [ite_eq_right h, MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp h), zero_mul]

theorem hbNumer_bound (hGRH : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ {H r : ℕ}, 2 ≤ H → Even H → 0 < r → r ≤ H →
      |hbNumer H r| ≤ C * Real.sqrt (H : ℝ) * Real.log (H : ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := hb_twisted_bound hGRH
  refine ⟨16*C, by positivity, ?_⟩
  intro H r hH he hr hrH
  have : NeZero (2*r) := ⟨by positivity⟩
  have hx := h (2*r) 1 H hH
  rw [← hbNumer_twist he, Complex.norm_real, Real.norm_eq_abs, Nat.cast_mul, Nat.cast_ofNat,
    ← mul_assoc (2:ℝ), show (2:ℝ)*2=4 by norm_num] at hx
  have h₂ : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hu : (r : ℝ) ≤ H := by exact_mod_cast hrH
  have harg : 4 * (r : ℝ) * H ≤ (H : ℝ)^4 := by
    calc
      _ ≤ 4 * (H : ℝ) * H := by gcongr
      _ = 4 * (H : ℝ)^2 := by ring
      _ ≤ (H : ℝ)^2 * (H : ℝ)^2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = _ := by ring
  have hl : Real.log (4 * (r : ℝ) * H) ≤ 4 * Real.log (H : ℝ) :=
    (Real.log_le_log (by positivity) harg).trans_eq (by rw [Real.log_pow]; norm_num)
  have h₀ : 0 ≤ Real.log (4 * (r : ℝ) * H) := Real.log_nonneg (by nlinarith)
  exact hx.trans (calc
    _ ≤ C * Real.sqrt (H : ℝ) * (4 * Real.log (H : ℝ))^2 := by gcongr
    _ = _ := by ring)

theorem hbMass_saving (hGRH : DirichletGRH) (J : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ (S : Finset ℕ) (c : ℕ → ℝ), S ⊆ Ioc 0 (2 ^ k) →
      (∀ r ∈ S, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) →
      |weightedError S c (hbMass (2 ^ k))| ≤ ε * scale k := by
  classical
  obtain ⟨C,hC,hstep⟩ := hbNumer_bound hGRH
  filter_upwards [dyadic_divisor_bounded_conductor_component_saving J hC
    (η := 1/2) (by norm_num) hε, eventually_ge_atTop 1] with k hk hk₁ S c hs hc
  let H : ℕ := 2^k
  have h₂ : 2 ≤ H := Nat.one_lt_two_pow (by omega)
  have he : Even H := Even.pow_of_ne_zero (by decide : Even 2) (by omega : k ≠ 0)
  let w := fun r => if r ∈ S then c r else 0
  have hw (r : ℕ) (_hr : r ∈ Ioc 0 H) : |w r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J := by
    unfold w
    split
    · exact hc _ (by assumption)
    · rw [abs_zero]; positivity
  have ht (r : ℕ) (hr : r ∈ Ioc 0 H) :
      |hbNumer H r| ≤ C * Real.sqrt (H : ℝ) * Real.log (H : ℝ)^2 * conductorMass 1 r := by
    obtain ⟨hp,hu⟩ := mem_Ioc.mp hr
    have hm : conductorMass 1 r = 1 := by
      have hh : r.divisors.filter (fun d => d ≤ 1) = {1} := by
        ext d
        rw [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hd,hd'⟩
          exact le_antisymm hd' (Nat.pos_of_mem_divisors hd)
        · rintro rfl
          exact ⟨Nat.mem_divisors.mpr ⟨one_dvd _,hp.ne'⟩,le_rfl⟩
      simp [conductorMass,hh]
    rw [hm,mul_one]
    exact hstep h₂ he hp hu
  have hv := hk H 1 w (hbNumer H) (by unfold H; omega) (by norm_num) hw ht
  have hf : (Ioc 0 H).filter (fun r => r ∈ S) = S := by rw [filter_mem_eq_inter, inter_eq_right.mpr hs]
  simp only [w, ite_mul, zero_mul, ite_div, zero_div, ← sum_filter, hf] at hv
  simpa only [weightedError, hbMass, hbNumer, H, mul_div_assoc] using hv

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module InternalCutoff

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Finset

noncomputable def highModuliAbove (α : ℝ) (k : ℕ) : Finset ℕ :=
  let H : ℕ := 2 ^ k
  oddInterval ⌊(H : ℝ) ^ α⌋₊ ⌊(H : ℝ) ^ (14 / 25 : ℝ)⌋₊

 
 
theorem highModulusClosure_of_subrootTail {α : ℝ} (hα₀ : 499 / 1000 ≤ α) (hα₁ : α < 1 / 2)
    (hTail : DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε →
      ∃ K : ℕ, 64 ≤ K ∧ ∀ k : ℕ, K ≤ k → ∀ c : ℕ → ℝ,
        ((∀ r ∈ highModuli k, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) ∧
          HasRequiredSplittings J k c) →
        |weightedError (highModuliAbove α k) c (progressionError (2 ^ k))| ≤ ε * scale k) :
    DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε →
      ∃ K : ℕ, 64 ≤ K ∧ ∀ k : ℕ, K ≤ k → ∀ c : ℕ → ℝ,
        ((∀ r ∈ highModuli k, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) ∧
          HasRequiredSplittings J k c) →
        |weightedError (highModuli k) c (progressionError (2 ^ k))| ≤ ε * scale k := by
  intro hGRH J ε hε
  obtain ⟨K₀, hK₀, hLow⟩ := grh_subrootInterval_saving hGRH J hα₁ (half_pos hε)
  obtain ⟨K₁, _, hTop⟩ := hTail hGRH J (ε / 2) (half_pos hε)
  refine ⟨max K₀ K₁, hK₀.trans (le_max_left _ _), ?_⟩
  intro k hk c hc
  let H : ℕ := 2 ^ k
  let u := ⌊(H : ℝ) ^ (499 / 1000 : ℝ)⌋₊
  let v := ⌊(H : ℝ) ^ α⌋₊
  let w := ⌊(H : ℝ) ^ (14 / 25 : ℝ)⌋₊
  have hH : 1 ≤ (H : ℝ) := by dsimp only [H]; exact_mod_cast (one_le_pow₀ (by decide : (1 : ℕ) ≤ 2))
  have hUV : u ≤ v := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hH hα₀)
  have hVW : v ≤ w := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hH (by linarith))
  have heq : highModuli k = oddInterval u v ∪ highModuliAbove α k := by
    change oddInterval u w = oddInterval u v ∪ oddInterval v w
    ext r
    simp only [oddInterval, mem_filter, mem_Ioc, mem_union]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, ho⟩
      rcases le_or_gt r v with hr | hr
      · exact Or.inl ⟨⟨h₁, hr⟩, ho⟩
      · exact Or.inr ⟨⟨hr, h₂⟩, ho⟩
    · rintro (⟨⟨h₁, h₂⟩, ho⟩ | ⟨⟨h₁, h₂⟩, ho⟩)
      · exact ⟨⟨h₁, h₂.trans hVW⟩, ho⟩
      · exact ⟨⟨hUV.trans_lt h₁, h₂⟩, ho⟩
  have hd : Disjoint (oddInterval u v) (highModuliAbove α k) := by
    change Disjoint (oddInterval u v) (oddInterval v w)
    apply disjoint_left.mpr
    intro r h₁ h₂
    exact (not_lt_of_ge (mem_Ioc.mp (mem_filter.mp h₁).1).2) (mem_Ioc.mp (mem_filter.mp h₂).1).1
  have h₀ := hLow k ((le_max_left K₀ K₁).trans hk) u v c (Nat.floor_le (by positivity))
    (fun r hr => hc.1 r (heq.symm ▸ mem_union.mpr (Or.inl hr)))
  have h₁ := hTop k ((le_max_right K₀ K₁).trans hk) c hc
  rw [heq, weightedError, sum_union hd]
  exact (abs_add_le _ _).trans ((add_le_add h₀ h₁).trans_eq (by ring))

end Goldbach.Dyadic2k.HighModulus
end

