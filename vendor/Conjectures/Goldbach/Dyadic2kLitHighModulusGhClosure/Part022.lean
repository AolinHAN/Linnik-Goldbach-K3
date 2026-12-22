import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part021


/- Source module R8Scale

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

variable {N k : ℕ} {d : ℂ} {f : ℍ → ℂ} {F : PeterssonCuspSpace N k}
  {B : ℕ → ℂ} {K : ℝ → ℝ} {ε : ℤ} {t s u : ℝ}

theorem r8_hol_scale [NeZero N] (d : ℂ) (F : PeterssonCuspSpace N k) (n : ℕ) :
    peterssonInfinityCoefficient (d • F) n = d * peterssonInfinityCoefficient F n :=
  map_smul (peterssonInfinityLinear n) d F

theorem r8_hol_coeff [NeZero N] (d : ℂ) (F : PeterssonCuspSpace N k) :
    holCoeff (d • F) = fun n => d * holCoeff F n := by
  funext n
  simp only [holCoeff,r8_hol_scale]
  ring

theorem r8_hol_eigen [NeZero N] (d : ℂ) (h : holEigen F t) :
    holEigen (d • F) t := by
  intro n
  have he := h n
  simp only [r8_hol_scale]
  by_cases he' : 2 ∣ n <;> simp only [he',↓reduceIte] at he ⊢ <;> linear_combination d*he

theorem r8_whittaker_scale (d : ℂ) (h : whittakerTable f ε B K) :
    whittakerTable (fun z => d*f z) ε (fun n => d*B n) K := by
  intro n hn y hy
  unfold horizontal
  simp_rw [mul_assoc d]
  rw [integral_const_mul]
  change d * horizontal f _ y = _
  rw [h n hn y hy]
  ring

theorem R7Cusp.scalar (h : R7Cusp N f t u s) (hd : d ≠ 0) :
    R7Cusp N (fun z => d * f z) t u s where
  cont := continuous_const.mul h.cont
  inv := fun g z => by rw [h.inv g z]
  mass := h.mass.const_mul d
  nonzero := by
    intro he
    apply h.nonzero
    ext z
    exact (mul_eq_zero.mp (show d * f z = 0 from congrFun he z)).resolve_left hd
  cusp := by
    intro g y hy
    rw [integral_const_mul,h.cusp g y hy,mul_zero]
  range := h.range
  order := h.order
  eigen := by
    intro y hy x
    have he := h.eigen y hy x
    have eq (v w : ℝ) : r7Line (fun z => d*f z) v w = d*r7Line f v w := by
      unfold r7Line
      split <;> simp
    simp only [weightZeroHeckeTwo,normalizedU2,twiceDilated,eq] at he ⊢
    linear_combination d*he
  modes := by
    intro ε he
    obtain ⟨B,hB⟩ := h.modes _ he
    exact ⟨_,r8_whittaker_scale d hB⟩

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8Unit

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open scoped ENNReal
variable {ι : Type*} [Fintype ι] {N k : ℕ} {f : ι → ℍ → ℂ}
    {F : ι → PeterssonCuspSpace N k} {δ : ι → ℂ}

theorem r8_hol_unit (h : orthogonalFamily F) (hd : ∀ i, ‖δ i‖ = 1) :
    orthogonalFamily (fun i => δ i • F i) := by
  intro c
  simp only [smul_smul]
  simpa only [norm_mul,hd,mul_one] using h (fun i => c i * δ i)

theorem r8_hol_ne (h : orthogonalFamily F) (i : ι) : F i ≠ 0 := by
  classical
  intro he
  have hh := h (fun j => if j=i then 1 else 0)
  simp [he,peterssonMassDensity,apply_ite (fun z : ℂ => ‖z‖),ite_pow] at hh

theorem r8_maass_unit (h : maassFamily N f) (hd : ∀ i, ‖δ i‖ = 1) :
    maassFamily N (fun i z => δ i * f i z) := by
  refine ⟨fun i => continuous_const.mul (h.1 _),fun i g z => by simp only [h.2.1 i g z],?_⟩
  intro c
  simpa only [maassPacket,mul_assoc,norm_mul,hd,mul_one] using h.2.2 (fun i => c i * δ i)

theorem r8_maass_mass (h : maassFamily N f) (i : ι) :
    (∫⁻ z, ENNReal.ofReal (‖f i z‖^2) ∂levelMeasure N) = 1 := by
  classical
  simpa [levelMeasure,maassPacket,ite_mul,apply_ite (fun z : ℂ => ‖z‖),ite_pow] using h.2.2 (fun j => if j=i then 1 else 0)

theorem r8_maass_ne (h : maassFamily N f) (i : ι) : f i ≠ 0 := by
  intro he
  simpa [he] using r8_maass_mass h i

theorem r8_maass_lp (h : maassFamily N f) (i : ι) :
    MemLp (f i) 2 (levelMeasure N) := by
  apply (memLp_two_iff_integrable_sq_norm (h.1 i).aestronglyMeasurable).mpr
  refine ⟨((h.1 i).norm.pow 2).aestronglyMeasurable,?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun z => sq_nonneg ‖f i z‖))).mpr
  rw [r8_maass_mass h i]
  exact ENNReal.one_lt_top

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8Real

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

def r8Signed (ε : ℤ) (b : ℕ → ℂ) : ℕ → ℂ :=
  if ε = 1 then b else fun n => conj (b n)

theorem r8_real_sign {f : ℍ → ℂ} {b : ℕ → ℂ} {K : ℝ → ℝ}
    (hf : ∀ z, conj (f z) = f z) (hp : whittakerTable f 1 b K)
    {ε : ℤ} (he : |ε| = 1) : whittakerTable f ε (r8Signed ε b) K := by
  rcases (abs_eq (by norm_num : (0:ℤ) ≤ 1)).mp he with rfl|rfl
  · simpa [r8Signed] using hp
  intro n hn y hy
  have hf' : (fun z => conj (f z)) = f := funext hf
  have hv := R8Sampling.horizontal_flip f (-1*n) y
  rw [hf',neg_mul,neg_neg,hp n hn y hy,map_mul,map_mul,
    Complex.conj_ofReal,Complex.conj_ofReal] at hv
  simpa [r8Signed] using hv

structure R8Eigen (N : ℕ) (f : ℍ → ℂ) : Prop where
  real : ∀ z, conj (f z) = f z
  cusp : ∀ g : ModularPermGroup, ∀ y > 0,
    (∫ x in Set.Ico (0:ℝ) N, f (g • upperFromCoordinates (x,y))) = 0
  eigen : ∃ l : ℝ, r7MaassAction f l

theorem r8_eigen_cusp {ι : Type*} [Fintype ι] {N : ℕ} {f : ι → ℍ → ℂ} {i : ι}
    (ho : maassFamily N f) (hf : R8Eigen N (f i))
    {b : ℕ → ℂ} {u s : ℝ} (hs : 0 ≤ s ∧ s < 1/2) (hu : s ≠ 0 → u = 0)
    (hb : whittakerTable (f i) 1 b (r7K u s)) :
    ∃ t, R7Cusp N (f i) t u s := by
  obtain ⟨t,he⟩ := hf.eigen
  exact ⟨t,ho.1 i,ho.2.1 i,r8_maass_lp ho i,r8_maass_ne ho i,hf.cusp,hs,hu,he,
    fun ε hε => ⟨_,r8_real_sign hf.real hb hε⟩⟩

theorem r8_odd_sign {ε : ℤ} (h : |ε| = 1) : Odd ε := by
  rcases (abs_eq (by norm_num : (0:ℤ) ≤ 1)).mp h with rfl|rfl <;> norm_num

theorem r8_real_mode {ι : Type*} [Fintype ι] {N : ℕ} {f : ι → ℍ → ℂ} {i : ι}
    (ho : maassFamily N f) (hf : R8Eigen N (f i)) {d : ℂ} (hd : ‖d‖ = 1)
    {ε : ℤ} (he : |ε| = 1) {b : ℕ → ℂ} {u s : ℝ} (hs : 0 ≤ s ∧ s < 1/2)
    (hu : s ≠ 0 → u = 0) (hb : whittakerTable (f i) 1 b (r7K u s)) :
    ∃ t, R7ModePair N b (fun n => d*r8Signed ε b n) t s := by
  obtain ⟨t,ht⟩ := r8_eigen_cusp ho hf hs hu hb
  have hd' : d ≠ 0 := norm_ne_zero_iff.mp (hd.symm ▸ one_ne_zero : ‖d‖ ≠ 0)
  exact ⟨t,.maass _ _ t u s ht (ht.scalar hd') 1 ε (by decide) (r8_odd_sign he)
    _ _ hb (r8_whittaker_scale d (r8_real_sign hf.real hb he))⟩

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8Joint

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

namespace R8Spectrum
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.H k₀) := p₀.fH k₀
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) : Fintype p₀.E := p₀.fE
variable {Ω : Type} [MeasurableSpace Ω] {p : R8Spectrum Ω}
  {N : ℕ} [NeZero N] {ε : ℤ} {B B' : Ω → ℕ → ℂ}

 
 
structure Joint (p : R8Spectrum Ω) (N : ℕ) (ε : ℤ) (B B' : Ω → ℕ → ℂ) where
  d : p.Expansion N 1 B
  δ : Ω → ℂ
  unit : ∀ i, ‖δ i‖ = 1
  hol : ∀ k, 2 ≤ k → ∀ i, ∃ t, holEigen (d.F k i) t
  ord : ∀ i, R8Eigen N (d.f i)
  exc : ∀ i, R8Eigen N (d.g i) ∧ 0 < p.a (p.exc i) ∧ p.a (p.exc i) < 1/2
  htab : ∀ k, 2 ≤ k → ∀ i, B' (p.hol k i) = fun n => δ (p.hol k i) * B (p.hol k i) n
  otab : ∀ i, B' (p.ord i) = fun n => δ (p.ord i) * r8Signed ε (B (p.ord i)) n
  etab : ∀ i, B' (p.exc i) = fun n => δ (p.exc i) * r8Signed ε (B (p.exc i)) n

def Joint.right (j : p.Joint N ε B B') (he : |ε| = 1) : p.Expansion N ε B' where
  F := fun k i => j.δ (p.hol k i) • j.d.F k i
  f := fun i z => j.δ (p.ord i) * j.d.f i z
  g := fun i z => j.δ (p.exc i) * j.d.g i z
  holOrtho := fun k hk => r8_hol_unit (j.d.holOrtho k hk) (fun i => j.unit (p.hol k i))
  ordOrtho := fun S _ => r8_maass_unit (j.d.ordOrtho S) (fun i => j.unit (p.ord i))
  excOrtho := r8_maass_unit j.d.excOrtho (fun i => j.unit (p.exc i))
  holTable := by
    intro k hk i
    rw [j.htab k hk i,j.d.holTable k hk i,r8_hol_coeff]
  ordTable := by
    intro i
    rw [j.otab i]
    exact r8_whittaker_scale _ (r8_real_sign (j.ord i).real (j.d.ordTable i) he)
  excTable := by
    intro i
    rw [j.etab i]
    exact r8_whittaker_scale _ (r8_real_sign (j.exc i).1.real (j.d.excTable i) he)

theorem Joint.hol_modes (j : p.Joint N ε B B') (he : |ε| = 1)
    {k : ℕ} (hk : 2 ≤ k) (i : p.H k) :
    ∃ t, R7ModePair N (B (p.hol k i)) (B' (p.hol k i)) t (p.a (p.hol k i)) := by
  obtain ⟨t,ht⟩ := j.hol k hk i
  rw [j.d.holTable k hk i,(j.right he).holTable k hk i,(p.holData k hk i).2]
  exact ⟨t,.hol hk _ _ (r8_hol_ne (j.d.holOrtho k hk) i)
    (r8_hol_ne ((j.right he).holOrtho k hk) i) t ht (r8_hol_eigen _ ht)⟩

set_option maxHeartbeats 600000 in
omit [NeZero N] in
theorem Joint.ord_modes (j : p.Joint N ε B B') (he : |ε| = 1) (i : p.I) :
    ∃ t, R7ModePair N (B (p.ord i)) (B' (p.ord i)) t (p.a (p.ord i)) := by
  classical
  rw [j.otab i,(p.ordData i).2]
  let S : Set p.I := {i}
  let _ : Fintype S := (Set.finite_singleton i).fintype
  have hb : whittakerTable (j.d.f i) 1 (B (p.ord i)) (r7K (p.u (p.ord i)) 0) := by
    simpa [r7K] using j.d.ordTable i
  exact r8_real_mode (j.d.ordOrtho S) (i:=⟨i,rfl⟩) (j.ord i) (j.unit (p.ord i)) he (b:=B (p.ord i)) (u:=p.u (p.ord i)) (s:=0)
    ⟨le_rfl,by norm_num⟩ (by simp) hb

omit [NeZero N] in
theorem Joint.exc_modes (j : p.Joint N ε B B') (he : |ε| = 1) (i : p.E) :
    ∃ t, R7ModePair N (B (p.exc i)) (B' (p.exc i)) t (p.a (p.exc i)) := by
  rw [j.etab i]
  obtain ⟨hi,ha,hb⟩ := j.exc i
  have ht : whittakerTable (j.d.g i) 1 (B (p.exc i)) (r7K 0 (p.a (p.exc i))) := by
    simpa [r7K,ha.ne'] using j.d.excTable i
  exact r8_real_mode j.d.excOrtho hi (j.unit _) he ⟨ha.le,hb⟩ (fun _ => rfl) ht

end R8Spectrum

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8OrthoAtkin

-/
section
open Filter MeasureTheory Set
open scoped InnerProductSpace MatrixGroups UpperHalfPlane ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section

theorem r8_atkin_square {r s : ℕ} {a b c d : ℤ} (hr : r ≠ 0)
    (had : (r : ℤ) * a * d - (s : ℤ) * b * c = 1) :
    let W := dyadicAtkinLehnerGL (by exact_mod_cast hr) had
    ∃ A : Gamma0Perm (r * s), ∀ z : ℍ, W • (W • z) = A • z := by
  let R := (r : ℤ)
  let S := (s : ℤ)
  let W := dyadicAtkinLehnerGL (by exact_mod_cast hr) had
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![R * a ^ 2 + S * b * c, b * (a + d);
    R * S * c * (a + d), S * b * c + R * d ^ 2]
  have hM : M.det = 1 := by
    rw [Matrix.det_fin_two]
    change (R * a ^ 2 + S * b * c) * (S * b * c + R * d ^ 2) -
      b * (a + d) * (R * S * c * (a + d)) = 1
    calc
      _ = (R * a * d - S * b * c) ^ 2 := by ring
      _ = _ := by exact congrArg (fun x : ℤ => x ^ 2) had
  let A : SL(2, ℤ) := ⟨M, hM⟩
  have hAg : A ∈ CongruenceSubgroup.Gamma0 (r * s) := by
    apply CongruenceSubgroup.Gamma0_mem.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    refine ⟨c * (a + d), ?_⟩
    change R * S * c * (a + d) = ((r * s : ℕ) : ℤ) * (c * (a + d))
    rw [Nat.cast_mul]
    ring
  let hR : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  let G := Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (r : ℝ) hR)
  have hWa : W * W = G * Matrix.SpecialLinearGroup.mapGL ℝ A := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      change (((dyadicAtkinLehnerMatrix R S a b c d).map (Int.castRingHom ℝ)) *
        ((dyadicAtkinLehnerMatrix R S a b c d).map (Int.castRingHom ℝ))) _ _ = (G.val * M.map (Int.castRingHom ℝ)) _ _ <;>
      simp [G, M, R, S, dyadicAtkinLehnerMatrix, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.GeneralLinearGroup.scalar, Matrix.scalar, Matrix.natCast_apply] <;> ring
  refine ⟨gamma0PermHom (r * s) ⟨A, hAg⟩, fun z => ?_⟩
  change W • (W • z) = A • z
  rw [← mul_smul, hWa, mul_smul, UpperHalfPlane.glScalar_smul]
  rfl

theorem r8_atkin_inner {r s : ℕ} {a b c d : ℤ} (hr : (r:ℤ) ≠ 0)
    (hw : (r:ℤ)*a*d - (s:ℤ)*b*c = 1) {f g : ℍ → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (hF : ∀ γ : Gamma0Perm (r*s), ∀ z, f (γ • z) = f z)
    (hG : ∀ γ : Gamma0Perm (r*s), ∀ z, g (γ • z) = g z) :
    let W := dyadicAtkinLehnerGL hr hw
    (∫ z : ℍ, conj (f (W • z)) * g (W • z) ∂levelMeasure (r*s)) =
      ∫ z : ℍ, conj (f z) * g z ∂levelMeasure (r*s) := by
  intro W
  have hp := R8Sampling.cuspMap_preserving hr hw
  have hc : Continuous (fun z => conj (f z) * g z) := (Complex.continuous_conj.comp hf).mul hg
  have ht := integral_map (μ := levelMeasure (r*s)) hp.measurable.aemeasurable hc.aestronglyMeasurable
  rw [hp.map_eq] at ht
  refine Eq.trans ?_ ht.symm
  apply integral_congr_ae
  filter_upwards [R8Sampling.cuspMap_ae hr hw] with z hz
  obtain ⟨γ,hγ⟩ := hz
  rw [hγ,hF,hG]

theorem r8_hecke_line {t : ℝ} {f : ℍ → ℂ}
    (h : ∀ z, dyadicHeckeOnHalfPlane f z = (t:ℂ)*f z) : r7MaassAction f t := by
  have he : r7Line f = dyadicHeckeHorocycle f := by
    funext y x
    by_cases hy : 0 < y
    · simp only [r7Line,dyadicHeckeHorocycle,hy,↓reduceIte,upperFromCoordinates]
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (show 0 < (⟨x,y⟩:ℂ).im from hy),dif_pos trivial]
    · simp [r7Line,dyadicHeckeHorocycle,hy]
  intro y hy x
  rw [he,← dyadicHeckeOnHalfPlane_eq_weightZeroHeckeTwo f hy,h]
  simp [dyadicHeckeHorocycle,hy]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8OrthoTransversal

-/
section
open Finset Matrix
open scoped MatrixGroups

namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson

abbrev HeckeTwoGamma (N : ℕ) := CongruenceSubgroup.Gamma0 N

  
def heckeTwoEvenLower (N : ℕ) : Subgroup (HeckeTwoGamma N) where
  carrier := {γ | ((γ.val.val 1 0 : ℤ) : ZMod 2) = 0}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change ((a.val.val 1 0 : ℤ) : ZMod 2) = 0 at ha
    change ((b.val.val 1 0 : ℤ) : ZMod 2) = 0 at hb
    change (((a.val.val * b.val.val) 1 0 : ℤ) : ZMod 2) = 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, ha, hb, zero_mul,
      mul_zero, add_zero]
  inv_mem' {a} ha := by
    change ((a.val.val 1 0 : ℤ) : ZMod 2) = 0 at ha
    change (((a.val⁻¹ : SL(2, ℤ)).val 1 0 : ℤ) : ZMod 2) = 0
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simpa using congrArg (fun x : ZMod 2 => -x) ha

private def heckeTwoLowerRow {N : ℕ} (a : HeckeTwoGamma N) : ZMod 2 × ZMod 2 :=
  ((a.val.val 1 0 : ℤ), (a.val.val 1 1 : ℤ))

private theorem heckeTwo_det_cast {N : ℕ} (a : HeckeTwoGamma N) :
    ((a.val.val 0 0 : ℤ) : ZMod 2) * (a.val.val 1 1 : ℤ) -
      ((a.val.val 0 1 : ℤ) : ZMod 2) * (a.val.val 1 0 : ℤ) = 1 := by
  have h := a.val.property
  rw [Matrix.det_fin_two] at h
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_one] using congrArg (fun x : ℤ => (x : ZMod 2)) h

private theorem heckeTwo_lowerRow_ne_zero {N : ℕ} (a : HeckeTwoGamma N) :
    heckeTwoLowerRow a ≠ (0, 0) := by
  intro h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change ((a.val.val 1 0 : ℤ) : ZMod 2) = 0 at h₁
  change ((a.val.val 1 1 : ℤ) : ZMod 2) = 0 at h₂
  have hh := heckeTwo_det_cast a
  rw [h₁, h₂, mul_zero, mul_zero, sub_zero] at hh
  exact zero_ne_one hh

private theorem heckeTwo_lowerRow_of_left_mem {N : ℕ} (a b : HeckeTwoGamma N)
    (ha : a ∈ heckeTwoEvenLower N) :
    heckeTwoLowerRow (a * b) = heckeTwoLowerRow b := by
  change ((a.val.val 1 0 : ℤ) : ZMod 2) = 0 at ha
  have h₁ : ((a.val.val 1 1 : ℤ) : ZMod 2) = 1 := by
    have hdet := heckeTwo_det_cast a
    rw [ha, mul_zero, sub_zero] at hdet
    have h : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    exact h _ (fun hz => by rw [hz, mul_zero] at hdet; exact zero_ne_one hdet)
  apply Prod.ext
  · change (((a.val.val * b.val.val) 1 0 : ℤ) : ZMod 2) = _
    simp only [heckeTwoLowerRow, Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul,
      ha, h₁, zero_mul, one_mul, zero_add]
  · change (((a.val.val * b.val.val) 1 1 : ℤ) : ZMod 2) = _
    simp only [heckeTwoLowerRow, Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul,
      ha, h₁, zero_mul, one_mul, zero_add]

private theorem heckeTwo_evenLower_of_row_eq {N : ℕ} (a b : HeckeTwoGamma N)
    (h : heckeTwoLowerRow a = heckeTwoLowerRow b) :
    a * b⁻¹ ∈ heckeTwoEvenLower N := by
  have h₀ := congrArg Prod.fst h
  have h₁ := congrArg Prod.snd h
  change (((a.val.val * (b.val⁻¹ : SL(2, ℤ)).val) 1 0 : ℤ) : ZMod 2) = 0
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  change ((a.val.val 1 0 * b.val.val 1 1 + a.val.val 1 1 * -b.val.val 1 0 : ℤ) : ZMod 2) = 0
  push_cast
  change ((a.val.val 1 0 : ℤ) : ZMod 2) = ((b.val.val 1 0 : ℤ) : ZMod 2) at h₀
  change ((a.val.val 1 1 : ℤ) : ZMod 2) = ((b.val.val 1 1 : ℤ) : ZMod 2) at h₁
  rw [h₀, h₁]
  ring

  
def heckeTwoRightRepMatrix (u : ℤ) (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℤ :=
  ![1, !![u + 1, 1; 2 * u + 1, 2], !![u + 1, u + 2; 2 * u + 1, 2 * u + 3]] i

theorem heckeTwoRightRepMatrix_det (u : ℤ) (i : Fin 3) :
    (heckeTwoRightRepMatrix u i).det = 1 := by
  fin_cases i <;> simp [heckeTwoRightRepMatrix, Matrix.det_fin_two] <;> ring

def heckeTwoRightRep {N : ℕ} (u : ℤ) (hN : (N : ℤ) = 2 * u + 1) (i : Fin 3) :
    HeckeTwoGamma N :=
  ⟨⟨heckeTwoRightRepMatrix u i, heckeTwoRightRepMatrix_det u i⟩, by
    apply CongruenceSubgroup.Gamma0_mem.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    change (N : ℤ) ∣ heckeTwoRightRepMatrix u i 1 0
    rw [hN]
    fin_cases i <;> simp [heckeTwoRightRepMatrix]⟩

private def heckeTwoRows (i : Fin 3) : ZMod 2 × ZMod 2 :=
  ![(0, 1), (1, 0), (1, 1)] i

private theorem heckeTwoRows_contains :
    ∀ p : ZMod 2 × ZMod 2, p ≠ (0, 0) → ∃ i : Fin 3, heckeTwoRows i = p := by decide

private theorem heckeTwoRows_injective : Function.Injective heckeTwoRows := by decide

private theorem heckeTwoRightRep_lowerRow {N : ℕ} (u : ℤ) (hN : (N : ℤ) = 2 * u + 1)
    (i : Fin 3) : heckeTwoLowerRow (heckeTwoRightRep u hN i) = heckeTwoRows i := by
  fin_cases i <;>
    simp [heckeTwoLowerRow, heckeTwoRightRep, heckeTwoRightRepMatrix, heckeTwoRows,
      show (2 : ZMod 2) = 0 by decide, show (3 : ZMod 2) = 1 by decide]

  
theorem heckeTwoRightRep_bijective {N : ℕ} (u : ℤ) (hN : (N : ℤ) = 2 * u + 1) :
    Function.Bijective (fun p : heckeTwoEvenLower N × Fin 3 =>
      (p.1 : HeckeTwoGamma N) * heckeTwoRightRep u hN p.2) := by
  constructor
  · rintro ⟨a, i⟩ ⟨b, j⟩ h
    change (a : HeckeTwoGamma N) * heckeTwoRightRep u hN i = b * heckeTwoRightRep u hN j at h
    have hh := congrArg heckeTwoLowerRow h
    rw [heckeTwo_lowerRow_of_left_mem _ _ a.property, heckeTwo_lowerRow_of_left_mem _ _ b.property,
      heckeTwoRightRep_lowerRow, heckeTwoRightRep_lowerRow] at hh
    have hij : i = j := heckeTwoRows_injective hh
    subst j
    exact Prod.ext (Subtype.ext (mul_right_cancel h)) rfl
  · intro a
    obtain ⟨i, hi⟩ := heckeTwoRows_contains _ (heckeTwo_lowerRow_ne_zero a)
    have hh : heckeTwoLowerRow a = heckeTwoLowerRow (heckeTwoRightRep u hN i) :=
      hi.symm.trans (heckeTwoRightRep_lowerRow u hN i).symm
    refine ⟨(⟨a * (heckeTwoRightRep u hN i)⁻¹, heckeTwo_evenLower_of_row_eq _ _ hh⟩, i), ?_⟩
    change (a * (heckeTwoRightRep u hN i)⁻¹) * heckeTwoRightRep u hN i = _
    simp [mul_assoc]

 
 
theorem dyadicHeckeMatrix_factor_rightRep {N : ℕ} (u : ℤ) (hN : (N : ℤ) = 2 * u + 1)
    (i : Fin 3) : ∃ g : HeckeTwoGamma N,
      dyadicHeckeMatrix i = g.val.val * dyadicHeckeMatrix 0 * (heckeTwoRightRep u hN i).val.val := by
  let L : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; -(2 * u + 1), 2 * u + 2]
  have hL : L.det = 1 := by simp [L, Matrix.det_fin_two]
  let g : HeckeTwoGamma N := ⟨⟨L, hL⟩, by
    apply CongruenceSubgroup.Gamma0_mem.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    change (N : ℤ) ∣ -(2 * u + 1)
    rw [← hN]
    exact dvd_neg.mpr dvd_rfl⟩
  fin_cases i
  · exact ⟨1, by simp [heckeTwoRightRep, heckeTwoRightRepMatrix]⟩
  · refine ⟨g, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g, L, dyadicHeckeMatrix, heckeTwoRightRep, heckeTwoRightRepMatrix, Matrix.mul_apply,
        Fin.sum_univ_two] <;> ring
  · refine ⟨g, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g, L, dyadicHeckeMatrix, heckeTwoRightRep, heckeTwoRightRepMatrix, Matrix.mul_apply,
        Fin.sum_univ_two] <;> ring

end Goldbach.Dyadic2k.HighModulus

  

open MeasureTheory Set
open scoped MatrixGroups Pointwise UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section

def heckeTwoPermEvenLower (N : ℕ) : Subgroup (Gamma0Perm N) :=
  (heckeTwoEvenLower N).map (gamma0PermHom N)

private theorem heckeTwoEvenLower_mem_iff_level {N : ℕ} (u : ℤ) (hN : (N : ℤ) = 2 * u + 1)
    (a : HeckeTwoGamma N) :
    a ∈ heckeTwoEvenLower N ↔ a.val ∈ CongruenceSubgroup.Gamma0 (2 * N) := by
  have hbase : (N : ℤ) ∣ a.val.val 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp a.property)
  have hCoprime : IsCoprime (2 : ℤ) (N : ℤ) := ⟨-u, 1, by rw [hN]; ring⟩
  change (((a.val.val 1 0 : ℤ) : ZMod 2) = 0) ↔ _
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd,
    ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul, Nat.cast_ofNat]
  exact ⟨fun h => hCoprime.mul_dvd h hbase, fun h => (dvd_mul_right 2 (N : ℤ)).trans h⟩

private theorem heckeTwoEvenLower_mem_map_ker {N : ℕ} (a : HeckeTwoGamma N)
    (h : gamma0PermHom N a = 1) : a ∈ heckeTwoEvenLower N := by
  have ha : modularPerm a.val = modularPerm 1 := by
    have ha' := congrArg (fun x : Gamma0Perm N => x.val) h
    change modularPerm a.val = 1 at ha'
    rw [show modularPerm 1 = 1 from modularPermHom.map_one]
    exact ha'
  change ((a.val.val 1 0 : ℤ) : ZMod 2) = 0
  rcases (modularPerm_eq_iff a.val 1).mp ha with ha | ha <;> simp [ha]

private theorem subgroup_transversal_map_bijective {G G' I : Type*} [Group G] [Group G']
    (φ : G →* G') (hφ : Function.Surjective φ) (L : Subgroup G) (r : I → G)
    (hr : Function.Bijective (fun p : L × I => (p.1 : G) * r p.2))
    (hKer : ∀ a, φ a = 1 → a ∈ L) :
    Function.Bijective (fun p : L.map φ × I => (p.1 : G') * φ (r p.2)) := by
  constructor
  · rintro ⟨a, i⟩ ⟨b, j⟩ h
    change (a : G') * φ (r i) = (b : G') * φ (r j) at h
    obtain ⟨a₀, ha₀, ha⟩ := a.property
    obtain ⟨b₀, hb₀, hb⟩ := b.property
    rw [← ha, ← hb, ← φ.map_mul, ← φ.map_mul] at h
    let d := (a₀ * r i) * (b₀ * r j)⁻¹
    have hd : d ∈ L := hKer d (by simp [d, h])
    have hdec : (d * b₀) * r j = a₀ * r i := by simp [d, mul_assoc]
    have hh : ((⟨d * b₀, L.mul_mem hd hb₀⟩ : L), j) =
        ((⟨a₀, ha₀⟩ : L), i) := hr.injective hdec
    have hij : i = j := (congrArg Prod.snd hh).symm
    subst j
    have hmul : (a : G') * φ (r i) = (b : G') * φ (r i) := by
      simpa only [φ.map_mul, ha, hb] using h
    exact Prod.ext (Subtype.ext (mul_right_cancel hmul)) rfl
  · intro x
    obtain ⟨y, rfl⟩ := hφ x
    obtain ⟨⟨a, i⟩, h⟩ := hr.surjective y
    exact ⟨(⟨φ a, ⟨a, a.property, rfl⟩⟩, i), (φ.map_mul _ _).symm.trans (congrArg φ h)⟩

theorem heckeTwoFaithful_rightRep_bijective {N : ℕ} (u : ℤ) (hN : (N : ℤ) = 2 * u + 1) :
    Function.Bijective (fun p : heckeTwoPermEvenLower N × Fin 3 =>
      (p.1 : Gamma0Perm N) * gamma0PermHom N (heckeTwoRightRep u hN p.2)) :=
  subgroup_transversal_map_bijective (gamma0PermHom N) (gamma0PermHom_surjective N)
    (heckeTwoEvenLower N) (heckeTwoRightRep u hN) (heckeTwoRightRep_bijective u hN)
    (heckeTwoEvenLower_mem_map_ker (N := N))

private theorem heckeTwoPermEvenLower_iff_level {N : ℕ} (u : ℤ) (hN : (N : ℤ) = 2 * u + 1)
    (x : Gamma0Perm N) :
    x ∈ heckeTwoPermEvenLower N ↔ x.val ∈ Gamma0Perm (2 * N) := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.val, (heckeTwoEvenLower_mem_iff_level u hN a).mp ha, rfl⟩
  · rintro ⟨a, ha, ha'⟩
    have hbase : a ∈ CongruenceSubgroup.Gamma0 N := by
      apply CongruenceSubgroup.Gamma0_mem.mpr
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp ha)
      exact (Int.natCast_dvd_natCast.mpr (dvd_mul_left N 2)).trans h
    let b : HeckeTwoGamma N := ⟨a, hbase⟩
    exact ⟨b, (heckeTwoEvenLower_mem_iff_level u hN b).mpr ha, Subtype.ext ha'⟩

  
def heckeTwoFaithful_levelEquiv {N : ℕ} (u : ℤ) (hN : (N : ℤ) = 2 * u + 1) :
    heckeTwoPermEvenLower N ≃ Gamma0Perm (2 * N) where
  toFun a := ⟨a.val.val, (heckeTwoPermEvenLower_iff_level u hN a.val).mp a.property⟩
  invFun a := by
    have hbase : a.val ∈ Gamma0Perm N := by
      obtain ⟨M, hM, hMv⟩ := a.property
      refine ⟨M, CongruenceSubgroup.Gamma0_mem.mpr ?_, hMv⟩
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp hM)
      exact (Int.natCast_dvd_natCast.mpr (dvd_mul_left N 2)).trans h
    have hmem : (⟨a.val, hbase⟩ : Gamma0Perm N) ∈ heckeTwoPermEvenLower N :=
      (heckeTwoPermEvenLower_iff_level u hN _).mpr a.property
    exact ⟨⟨a.val, hbase⟩, hmem⟩
  left_inv a := Subtype.ext (Subtype.ext rfl)
  right_inv a := Subtype.ext rfl

theorem heckeTwoFaithful_levelEquiv_smul {N : ℕ} (u : ℤ) (hN : (N : ℤ) = 2 * u + 1)
    (a : heckeTwoPermEvenLower N) (z : ℍ) :
    heckeTwoFaithful_levelEquiv u hN a • z = a • z := rfl

theorem heckeTwoFaithful_fundamentalDomain {N : ℕ} (u : ℤ) (hN : (N : ℤ) = 2 * u + 1) :
    IsFundamentalDomain (heckeTwoPermEvenLower N) (gamma0FundamentalDomain (2 * N)) volume := by
  have h := (gamma0_isFundamentalDomain (2 * N)).image_of_equiv (Equiv.refl ℍ)
    (MeasurePreserving.id (volume : Measure ℍ)).quasiMeasurePreserving (heckeTwoFaithful_levelEquiv u hN)
    (fun a z => heckeTwoFaithful_levelEquiv_smul u hN a z)
  simpa using h

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8OrthoSelf

-/
section
open MeasureTheory Set Filter
open scoped ENNReal Pointwise Function

namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section
theorem integrable_tsum_of_finite_sum_eNorm {X I : Type*} [MeasurableSpace X] [Countable I]
    {μ : Measure X} {F : I → X → ℂ} (hm : ∀ i, AEStronglyMeasurable (F i) μ)
    (h : (∑' i, ∫⁻ x, ‖F i x‖ₑ ∂μ) < ∞) : Integrable (fun x => ∑' i, F i x) μ := by
  refine ⟨?_, ?_⟩
  · let g (i : I) := (hm i).mk (F i)
    have hG : StronglyMeasurable (fun x => ∑' i, g i x) :=
      StronglyMeasurable.tsum (fun i => (hm i).stronglyMeasurable_mk)
    refine hG.aestronglyMeasurable.congr ?_
    have hH : ∀ᵐ x ∂μ, ∀ i, g i x = F i x := ae_all_iff.mpr (fun i => (hm i).ae_eq_mk.symm)
    filter_upwards [hH] with x hx
    exact tsum_congr hx
  · rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_le_of_lt (lintegral_mono (fun _ => eNorm_tsum_le_tsum_eNorm)) ?_
    rwa [lintegral_tsum (fun i => (hm i).eNorm)]

variable {G X I : Type*} [Group G] [Countable G] [MeasurableSpace X]
  [MulAction G X] [MeasurableConstSMul G X] [Countable I]
  {μ : Measure X} [SMulInvariantMeasure G X μ]
omit [Countable G] [MeasurableConstSMul G X] [Countable I] [SMulInvariantMeasure G X μ] in
private theorem aedisjoint_coset_tiles {D : Set X} (hD : IsFundamentalDomain G D μ)
    (L : Subgroup G) (r : I → G) (hr : Function.Injective (fun hi : L × I => (↑hi.1 : G) * r hi.2)) :
    Pairwise (AEDisjoint μ on fun i => r i • D) := by
  intro i j hij
  apply hD.aedisjoint
  intro h
  apply hij
  have hpair : ((1 : L), i) = (1, j) := hr (by simpa using h)
  exact congrArg Prod.snd hpair

 

 
theorem poincare_unfold_integrable_integral {D S : Set X} (hD : IsFundamentalDomain G D μ) (L : Subgroup G)
    (hS : IsFundamentalDomain L S μ) (r : I → G)
    (hr : Function.Bijective (fun hi : L × I => (↑hi.1 : G) * r hi.2))
    (φ f : X → ℂ) (hφ : ∀ (h : L) x, φ (h • x) = φ x) (hf : ∀ (g : G) x, f (g • x) = f x)
    (hint : IntegrableOn (fun x => φ x * star (f x)) S μ) :
    IntegrableOn (fun x => (∑' i, φ (r i • x)) * star (f x)) D μ ∧
      (∫ x in D, (∑' i, φ (r i • x)) * star (f x) ∂μ) = ∫ x in S, φ x * star (f x) ∂μ := by
  classical
  let F (x : X) := φ x * star (f x)
  let tile (i : I) := r i • D
  let U := ⋃ i, tile i
  have hU : IsFundamentalDomain L U μ := coset_tiles_isFundamentalDomain hD L r hr
  have hF (h : L) (x : X) : F (h • x) = F x := by
    simp only [F, hφ, show f (h • x) = f x from hf (h : G) x]
  have hInt : IntegrableOn F U μ := (hS.integrableOn_iff hU hF).mp hint
  have hμ : μ.restrict U = Measure.sum (fun i => μ.restrict (tile i)) :=
    Measure.restrict_iUnion_ae (aedisjoint_coset_tiles hD L r hr.injective) (fun i => hD.nullMeasurableSet_smul _)
  have hSum : (∑' i, ∫⁻ x in tile i, ‖F x‖ₑ ∂μ) < ∞ := by
    rw [← lintegral_sum_measure, ← hμ]
    exact hInt.hasFiniteIntegral
  have hMap (i : I) : MeasurePreserving (fun x : X => r i • x) (μ.restrict D) (μ.restrict (tile i)) := by
    exact (measurePreserving_smul (r i) μ).restrict_image_emb (measurableEmbedding_const_smul _) _
  have hMeas (i : I) : AEStronglyMeasurable (fun x => F (r i • x)) (μ.restrict D) :=
    ((hInt.mono_set (subset_iUnion tile i)).aestronglyMeasurable).comp_measurePreserving (hMap i)
  have hEq (i : I) : (∫⁻ x in D, ‖F (r i • x)‖ₑ ∂μ) = ∫⁻ x in tile i, ‖F x‖ₑ ∂μ := by
    rw [← (hMap i).map_eq, lintegral_map' _ (hMap i).measurable.aemeasurable]
    rw [(hMap i).map_eq]
    exact (hInt.mono_set (subset_iUnion tile i)).aestronglyMeasurable.eNorm
  have hFin : (∑' i, ∫⁻ x in D, ‖F (r i • x)‖ₑ ∂μ) < ∞ := by simpa only [hEq] using hSum
  have hPoint (x : X) : (∑' i, φ (r i • x)) * star (f x) = ∑' i, F (r i • x) := by
    simp only [F, hf, tsum_mul_right]
  refine ⟨(integrable_tsum_of_finite_sum_eNorm hMeas hFin).congr (Eventually.of_forall fun x => (hPoint x).symm), ?_⟩
  calc
    _ = ∫ x in D, ∑' i, F (r i • x) ∂μ := integral_congr_ae (Eventually.of_forall hPoint)
    _ = ∑' i, ∫ x in D, F (r i • x) ∂μ := integral_tsum hMeas hFin.ne
    _ = ∑' i, ∫ x in tile i, F x ∂μ := by
      apply tsum_congr
      intro i
      exact ((measurePreserving_smul (r i) μ).setIntegral_image_emb (measurableEmbedding_const_smul _) F D).symm
    _ = ∫ x in U, F x ∂μ := by
      rw [hμ]
      exact (integral_sum_measure (hμ ▸ hInt)).symm
    _ = _ := hU.setIntegral_eq hS hF

theorem poincare_unfold {D S : Set X} (hD : IsFundamentalDomain G D μ) (L : Subgroup G)
    (hS : IsFundamentalDomain L S μ) (r : I → G)
    (hr : Function.Bijective (fun hi : L × I => (↑hi.1 : G) * r hi.2))
    (φ f : X → ℂ) (hφ : ∀ (h : L) x, φ (h • x) = φ x) (hf : ∀ (g : G) x, f (g • x) = f x)
    (hint : IntegrableOn (fun x => φ x * star (f x)) S μ) :
    (∫ x in D, (∑' i, φ (r i • x)) * star (f x) ∂μ) = ∫ x in S, φ x * star (f x) ∂μ :=
  (poincare_unfold_integrable_integral hD L hS r hr φ f hφ hf hint).2

end
end Goldbach.Dyadic2k.HighModulus

 
 

open Finset Matrix MeasureTheory Set
open scoped MatrixGroups Pointwise UpperHalfPlane

namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

open BilateralLocal.Petersson
  
theorem integral_atkinLehner_gamma0 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r s : ℕ} {a b c d : ℤ}
    (hr : r ≠ 0) (had : (r : ℤ) * a * d - (s : ℤ) * b * c = 1) {F : ℍ → E}
    (hF : ∀ (g : Gamma0Perm (r * s)) z, F (g • z) = F z) :
    let W := dyadicAtkinLehnerGL (by exact_mod_cast hr) had
    (∫ z in gamma0FundamentalDomain (r * s), F (W • z)) = ∫ z in gamma0FundamentalDomain (r * s), F z := by
  let W := dyadicAtkinLehnerGL (by exact_mod_cast hr) had
  let D := gamma0FundamentalDomain (r * s)
  calc
    (∫ z in D, F (W • z)) = ∫ z in (W • ·) '' D, F z :=
      ((measurePreserving_smul W (volume : Measure ℍ)).setIntegral_image_emb
        (measurableEmbedding_const_smul W) F D).symm
    _ = ∫ z in D, F z :=
      (atkin_isFundamentalDomain (by exact_mod_cast hr) had).setIntegral_eq (gamma0_isFundamentalDomain _) hF

private theorem heckeTwo_matrix_factor_gl {N : ℕ} (u : ℤ) (hN : (N : ℤ) = 2 * u + 1)
    (i : Fin 3) : ∃ g : HeckeTwoGamma N,
      dyadicHeckeGL i = Matrix.SpecialLinearGroup.mapGL ℝ g.val * dyadicHeckeGL 0 *
        Matrix.SpecialLinearGroup.mapGL ℝ (heckeTwoRightRep u hN i).val := by
  obtain ⟨g, hg⟩ := dyadicHeckeMatrix_factor_rightRep u hN i
  refine ⟨g, ?_⟩
  apply Matrix.GeneralLinearGroup.ext
  intro a b
  have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ =>
    M.map (Int.castRingHom ℝ) a b) hg
  rw [Matrix.map_mul, Matrix.map_mul] at hh
  exact hh

 
 
theorem dyadicHeckeOnHalfPlane_eq_levelTwo_transversal {N : ℕ} (u : ℤ)
    (hN : (N : ℤ) = 2 * u + 1) (f : ℍ → ℂ)
    (hf : ∀ γ : Gamma0Perm N, ∀ z : ℍ, f (γ • z) = f z) (z : ℍ) :
    dyadicHeckeOnHalfPlane f z = (Real.sqrt 2 : ℂ)⁻¹ *
      ∑ i : Fin 3, f (dyadicHeckeGL 0 • (gamma0PermHom N (heckeTwoRightRep u hN i) • z)) := by
  unfold dyadicHeckeOnHalfPlane
  congr 1
  apply sum_congr rfl
  intro i _
  obtain ⟨g, hg⟩ := heckeTwo_matrix_factor_gl u hN i
  rw [hg, mul_smul, mul_smul]
  change f (g.val • (dyadicHeckeGL 0 • ((heckeTwoRightRep u hN i).val • z))) = _
  exact hf (gamma0PermHom N g) _

 
 
theorem heckeTwo_dilate_levelTwo_invariant {N : ℕ} {E : Type*} (f : ℍ → E)
    (hf : ∀ γ : Gamma0Perm N, ∀ z : ℍ, f (γ • z) = f z)
    (γ : Gamma0Perm (2 * N)) (z : ℍ) :
    f (dyadicHeckeGL 0 • (γ • z)) = f (dyadicHeckeGL 0 • z) := by
  obtain ⟨M, hM, hγ⟩ := γ.property
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp hM)
  let B : Matrix (Fin 2) (Fin 2) ℤ := !![M.val 0 0, 2 * M.val 0 1; (N : ℤ) * k, M.val 1 1]
  rw [Nat.cast_mul, Nat.cast_ofNat] at hk
  have hB : B.det = 1 := by
    have h := M.property
    rw [Matrix.det_fin_two, hk] at h
    rw [Matrix.det_fin_two]
    change M.val 0 0 * M.val 1 1 - (2 * M.val 0 1) * ((N : ℤ) * k) = 1
    linear_combination h
  let b : HeckeTwoGamma N := ⟨⟨B, hB⟩, CongruenceSubgroup.Gamma0_mem.mpr
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_mul_right (N : ℤ) k))⟩
  have hmat : dyadicHeckeMatrix 0 * M.val = B * dyadicHeckeMatrix 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, dyadicHeckeMatrix, Matrix.mul_apply, Fin.sum_univ_two, hk] <;> ring
  have hGL : dyadicHeckeGL 0 * Matrix.SpecialLinearGroup.mapGL ℝ M =
      Matrix.SpecialLinearGroup.mapGL ℝ b.val * dyadicHeckeGL 0 := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    have hh := congrArg (fun C : Matrix (Fin 2) (Fin 2) ℤ => C.map (Int.castRingHom ℝ) i j) hmat
    rw [Matrix.map_mul, Matrix.map_mul] at hh
    exact hh
  change f (dyadicHeckeGL 0 • (γ.val • z)) = _
  rw [← hγ]
  change f (dyadicHeckeGL 0 • (Matrix.SpecialLinearGroup.mapGL ℝ M • z)) = _
  rw [← mul_smul, hGL, mul_smul]
  exact hf (gamma0PermHom N b) _

private theorem heckeTwo_normalizer_dilate {N : ℕ} (u : ℤ) (hN : (N : ℤ) = 2 * u + 1)
    (hW : (2 : ℤ) * 1 * (u + 1) - (N : ℤ) * (-1 : ℤ) * (-1 : ℤ) = 1) :
    ∃ l : HeckeTwoGamma N, dyadicAtkinLehnerGL (by decide : (2 : ℤ) ≠ 0) hW =
      Matrix.SpecialLinearGroup.mapGL ℝ l.val * dyadicHeckeGL 0 := by
  let L : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; -(N : ℤ), (N : ℤ) + 1]
  have hL : L.det = 1 := by simp [L, Matrix.det_fin_two]
  let l : HeckeTwoGamma N := ⟨⟨L, hL⟩, by
    apply CongruenceSubgroup.Gamma0_mem.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    change (N : ℤ) ∣ -(N : ℤ)
    exact dvd_neg.mpr dvd_rfl⟩
  refine ⟨l, ?_⟩
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    change ((dyadicAtkinLehnerMatrix 2 N 1 (-1) (-1) (u + 1)).map (Int.castRingHom ℝ)) _ _ =
      ((L.map (Int.castRingHom ℝ)) * ((dyadicHeckeMatrix 0).map (Int.castRingHom ℝ))) _ _ <;>
    simp [L, hN, dyadicAtkinLehnerMatrix, dyadicHeckeMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

 
 
theorem heckeTwo_levelTwo_unfolded_pair_symm {N : ℕ} (u : ℤ) (hN : (N : ℤ) = 2 * u + 1)
    (f g : ℍ → ℂ)
    (hf : ∀ γ : Gamma0Perm N, ∀ z : ℍ, f (γ • z) = f z)
    (hg : ∀ γ : Gamma0Perm N, ∀ z : ℍ, g (γ • z) = g z)
    (hint : IntegrableOn (fun z => f (dyadicHeckeGL 0 • z) * star (g z))
      (gamma0FundamentalDomain (2 * N))) :
    IntegrableOn (fun z => f z * star (g (dyadicHeckeGL 0 • z))) (gamma0FundamentalDomain (2 * N)) ∧
      (∫ z in gamma0FundamentalDomain (2 * N), f (dyadicHeckeGL 0 • z) * star (g z)) =
        ∫ z in gamma0FundamentalDomain (2 * N), f z * star (g (dyadicHeckeGL 0 • z)) := by
  have hW : (2 : ℤ) * (1 : ℤ) * (u + 1) - (N : ℤ) * (-1 : ℤ) * (-1 : ℤ) = 1 := by
    rw [hN]
    ring
  let W := dyadicAtkinLehnerGL (by decide : (2 : ℤ) ≠ 0) hW
  let A := dyadicHeckeGL 0
  obtain ⟨l, hWA⟩ := heckeTwo_normalizer_dilate u hN hW
  let t := heckeTwoRightRep u hN 1
  change W = Matrix.SpecialLinearGroup.mapGL ℝ l.val * A at hWA
  have hAWT : A * W * Matrix.SpecialLinearGroup.mapGL ℝ t.val =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (2 : ℝ) (by norm_num)) := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      change (((dyadicHeckeMatrix 0).map (Int.castRingHom ℝ)) *
          ((dyadicAtkinLehnerMatrix 2 N 1 (-1) (-1) (u + 1)).map (Int.castRingHom ℝ)) *
          ((heckeTwoRightRepMatrix u 1).map (Int.castRingHom ℝ))) _ _ =
        ((Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (2 : ℝ) (by norm_num))).val) _ _ <;>
      simp [hN, dyadicAtkinLehnerMatrix, dyadicHeckeMatrix, heckeTwoRightRepMatrix, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.GeneralLinearGroup.scalar] <;> ring
  have hfAW (z : ℍ) : f (A • (W • z)) = f z := by
    have hEq (w : ℍ) : A • (W • (t.val • w)) = w := by
      change A • (W • (Matrix.SpecialLinearGroup.mapGL ℝ t.val • w)) = _
      rw [← mul_smul, ← mul_smul, hAWT, UpperHalfPlane.glScalar_smul]
    have hh := hEq (t.val⁻¹ • z)
    rw [smul_inv_smul] at hh
    rw [hh]
    exact hf (gamma0PermHom N t⁻¹) z
  have hgW (z : ℍ) : g (W • z) = g (A • z) := by
    rw [hWA, mul_smul]
    exact hg (gamma0PermHom N l) _
  have hgInv (γ : Gamma0Perm (2 * N)) (z : ℍ) : g (γ • z) = g z := by
    obtain ⟨M, hM, hγ⟩ := γ.property
    have hN' : M ∈ CongruenceSubgroup.Gamma0 N := by
      apply CongruenceSubgroup.Gamma0_mem.mpr
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp hM)
      exact (Int.natCast_dvd_natCast.mpr (dvd_mul_left N 2)).trans h
    change g (γ.val • z) = _
    rw [← hγ]
    exact hg ⟨modularPerm M, ⟨M, hN', rfl⟩⟩ z
  let F (z : ℍ) := f (A • z) * star (g z)
  have hFinv (γ : Gamma0Perm (2 * N)) (z : ℍ) : F (γ • z) = F z := by
    dsimp only [F]
    rw [heckeTwo_dilate_levelTwo_invariant f hf γ z, hgInv γ z]
  have hi := integral_atkinLehner_gamma0 (r := 2) (s := N) (by decide) hW hFinv
  change (∫ z in gamma0FundamentalDomain (2 * N), F (W • z)) = _ at hi
  let D := gamma0FundamentalDomain (2 * N)
  have hDomain : IsFundamentalDomain (Gamma0Perm (2 * N)) ((W • ·) '' D) volume :=
    atkin_isFundamentalDomain (r := 2) (s := N) (by decide) hW
  have hIF : IntegrableOn F ((W • ·) '' D) :=
    ((gamma0_isFundamentalDomain (2 * N)).integrableOn_iff hDomain hFinv).mp hint
  have hIW : IntegrableOn (fun z => F (W • z)) D :=
    ((measurePreserving_smul W (volume : Measure ℍ)).restrict_image_emb
      (measurableEmbedding_const_smul W) D).integrable_comp_of_integrable hIF
  have hPoint : (fun z => F (W • z)) = (fun z => f z * star (g (A • z))) :=
    funext (fun z => by dsimp only [F]; rw [hfAW z, hgW z])
  rw [hPoint] at hi hIW
  exact ⟨hIW, hi.symm⟩

 
 
theorem dyadicHeckeOnHalfPlane_pair_selfAdjoint {N : ℕ} (u : ℤ) (hN : (N : ℤ) = 2 * u + 1)
    (f g : ℍ → ℂ)
    (hf : ∀ γ : Gamma0Perm N, ∀ z : ℍ, f (γ • z) = f z)
    (hg : ∀ γ : Gamma0Perm N, ∀ z : ℍ, g (γ • z) = g z)
    (hint : IntegrableOn (fun z => f (dyadicHeckeGL 0 • z) * star (g z))
      (gamma0FundamentalDomain (2 * N))) :
    (∫ z in gamma0FundamentalDomain N, dyadicHeckeOnHalfPlane f z * star (g z)) =
      ∫ z in gamma0FundamentalDomain N, f z * star (dyadicHeckeOnHalfPlane g z) := by
  let A := dyadicHeckeGL 0
  let L := heckeTwoPermEvenLower N
  let r (i : Fin 3) := gamma0PermHom N (heckeTwoRightRep u hN i)
  let S := gamma0FundamentalDomain (2 * N)
  let D := gamma0FundamentalDomain N
  have hφ (f : ℍ → ℂ) (hf : ∀ γ : Gamma0Perm N, ∀ z : ℍ, f (γ • z) = f z)
      (a : L) (z : ℍ) : f (A • (a • z)) = f (A • z) :=
    heckeTwo_dilate_levelTwo_invariant f hf (heckeTwoFaithful_levelEquiv u hN a) z
  have hPair₁ : (∫ z in D, (∑ i : Fin 3, f (A • (r i • z))) * star (g z)) =
       ∫ z in S, f (A • z) * star (g z) := by
    simpa only [tsum_fintype] using poincare_unfold (gamma0_isFundamentalDomain N) L
      (heckeTwoFaithful_fundamentalDomain u hN) r (heckeTwoFaithful_rightRep_bijective u hN)
      (fun z => f (A • z)) g (hφ f hf) hg hint
  obtain ⟨hint₂, hSym⟩ := heckeTwo_levelTwo_unfolded_pair_symm u hN f g hf hg hint
  have hPair₂ : (∫ z in D, f z * star (∑ i : Fin 3, g (A • (r i • z)))) =
       ∫ z in S, f z * star (g (A • z)) := by
    have hn := poincare_unfold (gamma0_isFundamentalDomain N) L
      (heckeTwoFaithful_fundamentalDomain u hN) r (heckeTwoFaithful_rightRep_bijective u hN)
      (fun z => star (g (A • z))) (fun z => star (f z))
      (fun a z => congrArg star (hφ g hg a z)) (fun a z => congrArg star (hf a z)) ?_
    · simp only [tsum_fintype, star_star] at hn
      rw [show (fun z => f z * star (∑ i : Fin 3, g (A • (r i • z)))) =
        (fun z => (∑ i : Fin 3, star (g (A • (r i • z)))) * f z) by
          funext z; rw [star_sum, mul_comm],
        show (fun z => f z * star (g (A • z))) = (fun z => star (g (A • z)) * f z) by
          funext z; rw [mul_comm]]
      exact hn
    · simpa only [star_star, mul_comm] using hint₂
  let c := (↑(Real.sqrt 2) : ℂ)⁻¹
  have hStar : star c = c := by simp [c]
  have h₁ (z : ℍ) : dyadicHeckeOnHalfPlane f z * star (g z) =
      c * ((∑ i : Fin 3, f (A • (r i • z))) * star (g z)) := by
    rw [dyadicHeckeOnHalfPlane_eq_levelTwo_transversal u hN f hf]
    exact mul_assoc _ _ _
  have h₂ (z : ℍ) : f z * star (dyadicHeckeOnHalfPlane g z) =
      c * (f z * star (∑ i : Fin 3, g (A • (r i • z)))) := by
    rw [dyadicHeckeOnHalfPlane_eq_levelTwo_transversal u hN g hg, star_mul]
    change f z * (star (∑ i : Fin 3, g (A • (r i • z))) * star c) = _
    rw [hStar]
    ring
  simp_rw [h₁, h₂]
  rw [integral_const_mul, integral_const_mul]
  exact congrArg (c * ·) (hPair₁.trans (hSym.trans hPair₂.symm))

 
 
theorem heckeTwo_integrableOn_levelTwo {N : ℕ} (u : ℤ) (hN : (N : ℤ) = 2 * u + 1)
    {E : Type*} [NormedAddCommGroup E] (F : ℍ → E)
    (hF : ∀ γ : Gamma0Perm N, ∀ z : ℍ, F (γ • z) = F z)
    (hint : IntegrableOn F (gamma0FundamentalDomain N)) :
    IntegrableOn F (gamma0FundamentalDomain (2 * N)) := by
  let D := gamma0FundamentalDomain N
  let r (i : Fin 3) := gamma0PermHom N (heckeTwoRightRep u hN i)
  let S := ⋃ i : Fin 3, r i • D
  have hS := coset_tiles_isFundamentalDomain (gamma0_isFundamentalDomain N) (heckeTwoPermEvenLower N)
    r (heckeTwoFaithful_rightRep_bijective u hN)
  apply (hS.integrableOn_iff (heckeTwoFaithful_fundamentalDomain u hN)
    (fun γ z => hF (γ : Gamma0Perm N) z)).mp
  change IntegrableOn F S
  apply integrableOn_finite_iUnion.mpr
  intro i
  have hMap : MeasurePreserving (fun z : ℍ => r i • z)
      ((volume : Measure ℍ).restrict D) ((volume : Measure ℍ).restrict (r i • D)) :=
    (measurePreserving_smul (r i : ModularPermGroup) volume).restrict_image_emb
      (measurableEmbedding_const_smul (r i : ModularPermGroup)) D
  apply (hMap.integrable_comp_emb (measurableEmbedding_const_smul (r i : ModularPermGroup))).mp
  change Integrable (fun z => F (r i • z)) ((volume : Measure ℍ).restrict D)
  have hint' : Integrable F ((volume : Measure ℍ).restrict D) := hint
  simpa only [hF] using hint'

 
 
theorem heckeTwo_integrableOn_dilate_levelTwo {N : ℕ} (u : ℤ) (hN : (N : ℤ) = 2 * u + 1)
    {E : Type*} [NormedAddCommGroup E] (F : ℍ → E)
    (hF : ∀ γ : Gamma0Perm N, ∀ z : ℍ, F (γ • z) = F z)
    (hint : IntegrableOn F (gamma0FundamentalDomain (2 * N))) :
    IntegrableOn (fun z => F (dyadicHeckeGL 0 • z)) (gamma0FundamentalDomain (2 * N)) := by
  have hW : (2 : ℤ) * (1 : ℤ) * (u + 1) - (N : ℤ) * (-1 : ℤ) * (-1 : ℤ) = 1 := by
    rw [hN]
    ring
  let W := dyadicAtkinLehnerGL (by decide : (2 : ℤ) ≠ 0) hW
  obtain ⟨l, hWA⟩ := heckeTwo_normalizer_dilate u hN hW
  have hFsub (γ : Gamma0Perm (2 * N)) (z : ℍ) : F (γ • z) = F z := by
    let a := (heckeTwoFaithful_levelEquiv u hN).symm γ
    have ha := hF (a : Gamma0Perm N) z
    change F (a • z) = F z at ha
    rw [← heckeTwoFaithful_levelEquiv_smul u hN a z] at ha
    simpa only [a, Equiv.apply_symm_apply] using ha
  let D := gamma0FundamentalDomain (2 * N)
  have hD' : IsFundamentalDomain (Gamma0Perm (2 * N)) ((W • ·) '' D) volume :=
    atkin_isFundamentalDomain (r := 2) (s := N) (by decide) hW
  have hIF := ((gamma0_isFundamentalDomain (2 * N)).integrableOn_iff hD' hFsub).mp hint
  have hI := ((measurePreserving_smul W (volume : Measure ℍ)).restrict_image_emb
      (measurableEmbedding_const_smul W) D).integrable_comp_of_integrable hIF
  apply hI.congr (Filter.Eventually.of_forall fun z => ?_)
  change F (W • z) = F (dyadicHeckeGL 0 • z)
  change W = Matrix.SpecialLinearGroup.mapGL ℝ l.val * dyadicHeckeGL 0 at hWA
  rw [hWA, mul_smul]
  exact hF (gamma0PermHom N l) _

 
 
theorem dyadicHeckeOnHalfPlane_pair_selfAdjoint_L2 {N : ℕ} (u : ℤ) (hN : (N : ℤ) = 2 * u + 1)
    {f g : ℍ → ℂ} (hfMeas : Measurable f) (hgMeas : Measurable g)
    (hf : ∀ γ : Gamma0Perm N, ∀ z : ℍ, f (γ • z) = f z)
    (hg : ∀ γ : Gamma0Perm N, ∀ z : ℍ, g (γ • z) = g z)
    (hfLp : MemLp f 2 ((volume : Measure ℍ).restrict (gamma0FundamentalDomain N)))
    (hgLp : MemLp g 2 ((volume : Measure ℍ).restrict (gamma0FundamentalDomain N))) :
    (∫ z in gamma0FundamentalDomain N, dyadicHeckeOnHalfPlane f z * star (g z)) =
      ∫ z in gamma0FundamentalDomain N, f z * star (dyadicHeckeOnHalfPlane g z) := by
  apply dyadicHeckeOnHalfPlane_pair_selfAdjoint u hN f g hf hg
  have hF (γ : Gamma0Perm N) (z : ℍ) : ‖f (γ • z)‖ ^ 2 = ‖f z‖ ^ 2 := by rw [hf]
  have hG (γ : Gamma0Perm N) (z : ℍ) : ‖g (γ • z)‖ ^ 2 = ‖g z‖ ^ 2 := by rw [hg]
  have h₁ := heckeTwo_integrableOn_dilate_levelTwo u hN (fun z => ‖f z‖ ^ 2) hF
    (heckeTwo_integrableOn_levelTwo u hN (fun z => ‖f z‖ ^ 2) hF
      ((memLp_two_iff_integrable_sq_norm hfLp.aestronglyMeasurable).1 hfLp))
  have h₂ := heckeTwo_integrableOn_levelTwo u hN (fun z => ‖g z‖ ^ 2) hG
    ((memLp_two_iff_integrable_sq_norm hgLp.aestronglyMeasurable).1 hgLp)
  have hmeas : Measurable (fun z : ℍ => f (dyadicHeckeGL 0 • z) * star (g z)) :=
    (hfMeas.comp (measurable_const_smul (dyadicHeckeGL 0))).mul
      (Complex.continuous_conj.measurable.comp hgMeas)
  refine ((h₁.add h₂).const_mul (1 / 2 : ℝ)).mono' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  change ‖f (dyadicHeckeGL 0 • z) * star (g z)‖ ≤
    (1 / 2 : ℝ) * (‖f (dyadicHeckeGL 0 • z)‖ ^ 2 + ‖g z‖ ^ 2)
  rw [norm_mul, norm_star]
  nlinarith [sq_nonneg (‖f (dyadicHeckeGL 0 • z)‖ - ‖g z‖)]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R8OrthoBlock

-/
section
open Filter MeasureTheory Set
open scoped InnerProductSpace MatrixGroups UpperHalfPlane ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section

structure R8MaassBlock (r s : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  hr : (r:ℤ) ≠ 0
  hw : (r:ℤ)*a*d - (s:ℤ)*b*c = 1
  F : E →ₗ[ℝ] (ℍ → ℂ)
  T : E →ₗ[ℝ] E
  W : E →ₗ[ℝ] E
  gram : ∀ v w, (∫ z, conj (F v z) * F w z ∂levelMeasure (r*s)) = (⟪v,w⟫_ℝ:ℂ)
  cont : ∀ v, Continuous (F v)
  inv : ∀ v, ∀ γ : Gamma0Perm (r*s), ∀ z, F v (γ • z) = F v z
  real : ∀ v z, conj (F v z) = F v z
  cusp : ∀ v, ∀ g : ModularPermGroup, ∀ y > 0,
    (∫ x in Set.Ico (0:ℝ) (↑(r*s:ℕ):ℝ), F v (g • upperFromCoordinates (x,y))) = 0
  Tact : ∀ v z, F (T v) z = dyadicHeckeOnHalfPlane (F v) z
  Wact : ∀ v z, F (W v) z = F v (dyadicAtkinLehnerGL hr hw • z)

namespace R8MaassBlock
variable {r s : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (p : R8MaassBlock r s E)

theorem injective : Function.Injective p.F := by
  intro v w he
  apply ext_inner_right ℝ
  intro x
  apply Complex.ofReal_injective
  rw [← p.gram,← p.gram,he]

theorem lp (v : E) : MemLp (p.F v) 2 (levelMeasure (r*s)) := by
  by_cases hv : v = 0
  · rw [hv,map_zero]
    exact MemLp.zero
  apply (memLp_two_iff_integrable_sq_norm (p.cont v).aestronglyMeasurable).mpr
  have hi : Integrable (fun z => conj (p.F v z) * p.F v z) (levelMeasure (r*s)) := by
    by_contra hn
    have hz := (p.gram v v).symm.trans (integral_undef hn)
    simpa [real_inner_self_eq_norm_sq,hv] using hz
  simpa only [norm_mul,Complex.norm_conj,← sq] using hi.norm

theorem Tself (hN : Odd (r*s)) : p.T.IsSymmetric := by
  obtain ⟨u,hu⟩ := (show Odd ((r*s:ℕ):ℤ) by exact_mod_cast hN)
  intro v w
  apply Complex.ofReal_injective
  rw [← p.gram,← p.gram]
  have h := dyadicHeckeOnHalfPlane_pair_selfAdjoint_L2 u hu
    (p.cont w).measurable (p.cont v).measurable (p.inv w) (p.inv v) (p.lp w) (p.lp v)
  simpa only [levelMeasure,p.Tact,Complex.star_def,mul_comm] using h.symm

theorem Wsq (x : E) : p.W (p.W x) = x := by
  apply p.injective
  funext z
  obtain ⟨γ,hγ⟩ := r8_atkin_square (by exact_mod_cast p.hr : r ≠ 0) p.hw
  rw [p.Wact,p.Wact,hγ,p.inv]

theorem W_inner (v w : E) : ⟪p.W v,p.W w⟫_ℝ = ⟪v,w⟫_ℝ := by
  apply Complex.ofReal_injective
  rw [← p.gram,← p.gram]
  simp_rw [p.Wact]
  exact r8_atkin_inner p.hr p.hw (p.cont v) (p.cont w) (p.inv v) (p.inv w)

theorem Wself : p.W.IsSymmetric := by
  intro x y
  simpa only [p.Wsq] using p.W_inner x (p.W y)

theorem commute (hr : Odd r) (hs : Odd s) : Commute p.T p.W := by
  apply LinearMap.ext
  intro v
  change p.T (p.W v) = p.W (p.T v)
  apply p.injective
  funext z
  have he : p.F (p.W v) = fun z => p.F v (dyadicAtkinLehnerGL p.hr p.hw • z) := funext (p.Wact v)
  rw [p.Tact,he,p.Wact,p.Tact]
  exact (dyadicAtkinLehner_hecke_on_halfPlane hr hs (by exact_mod_cast p.hr) p.hw (p.F v)
    (fun γ hγ z => p.inv v (gamma0PermHom _ ⟨γ,hγ⟩) z) z).symm

theorem basis [FiniteDimensional ℝ E] (hr : Odd r) (hs : Odd s) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E,
      R8MaassGram (r*s) (fun i => p.F (b i)) ∧
      ∀ i, R8Eigen (r*s) (p.F (b i)) ∧
        ∃ δ : ℂ, ‖δ‖ = 1 ∧ ∀ z, p.F (b i) (dyadicAtkinLehnerGL p.hr p.hw • z) =
          δ * p.F (b i) z := by
  obtain ⟨b,hb⟩ := r8_joint_involution (p.Tself (hr.mul hs)) p.Wself (p.commute hr hs) p.Wsq
  refine ⟨b,⟨⟨fun i => ?_,fun i j hij => ?_⟩,fun i => p.cont _,fun i => p.inv _⟩,fun i => ?_⟩
  · simp only [UpperHalfPlane.petersson,Int.natCast_zero,zpow_zero,mul_one,p.gram,
      real_inner_self_eq_norm_sq,b.orthonormal.1,one_pow,Complex.ofReal_one]
  · simp only [UpperHalfPlane.petersson,Int.natCast_zero,zpow_zero,mul_one,p.gram,
      b.orthonormal.2 hij,Complex.ofReal_zero]
  obtain ⟨t,w,hw,ht,he⟩ := hb i
  refine ⟨⟨p.real _,p.cusp _,t,r8_hecke_line (fun z => ?_)⟩,
    (w:ℂ),by simpa only [Complex.norm_real,Real.norm_eq_abs] using hw,fun z => ?_⟩
  · rw [← p.Tact,ht,map_smul,Pi.smul_apply,Complex.real_smul]
    simp
  · rw [← p.Wact,he,map_smul,Pi.smul_apply,Complex.real_smul]
    simp

end R8MaassBlock
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9OrthoJoint

-/
section
open Filter MeasureTheory Set
open scoped InnerProductSpace MatrixGroups UpperHalfPlane ComplexConjugate ModularForm
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section

def r9Slash (k : ℕ) (A : GL (Fin 2) ℝ) (f : ℍ → ℂ) : ℍ → ℂ :=
  ((Real.sqrt |A.det.val|:ℂ) ^ ((2:ℤ)-k)) • (f ∣[(k:ℤ)] A)

theorem r9_exceptional_witness {s : ℝ} (hs : 0 ≤ s) (hu : s < 1/2) :
    ∃ x > 0, exceptionalK s x ≠ 0 := by
  have hc : 0 < Real.cos (Real.pi*s) := Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [Real.pi_pos],by nlinarith [Real.pi_pos]⟩
  have hk := realOrderBesselK_lower_rpow hs (by linarith)
    (A := 1) le_rfl (x := 1) one_pos le_rfl
  exact ⟨1,one_pos,ne_of_gt (mul_pos (Real.sqrt_pos.mpr hc)
    (lt_of_lt_of_le (by positivity) hk))⟩

theorem r9_whit_second {f : ℍ → ℂ} {b b' : ℕ → ℂ} {K : ℝ → ℝ}
    {ε : ℤ} {δ : ℂ} {A : GL (Fin 2) ℝ} (he : |ε| = 1)
    (hf : ∀ z, conj (f z) = f z) (hk : ∃ x > 0, K x ≠ 0)
    (h : whittakerTable f 1 b K)
    (h' : whittakerTable (fun z => f (A • z)) ε b' K)
    (ha : ∀ z, f (A • z) = δ * f z)
    (h0 : b' 0 = δ * r8Signed ε b 0) :
    b' = (fun n => δ * r8Signed ε b n) := by
  obtain ⟨x,hx,hk⟩ := hk
  have h'' := r8_whittaker_scale δ (r8_real_sign hf h he)
  rw [funext ha] at h'
  funext n
  by_cases hn : n = 0
  · exact hn.symm ▸ h0
  exact (r7_whit_line h' hx hk (Nat.pos_of_ne_zero hn)).trans
    (r7_whit_line h'' hx hk (Nat.pos_of_ne_zero hn)).symm

namespace R8Spectrum
variable {Ω : Type} [MeasurableSpace Ω] {p : R8Spectrum Ω} {N : ℕ} [NeZero N]
  {ε : ℤ} {B B' : Ω → ℕ → ℂ}

def GramExpansion.joint (d : p.GramExpansion N 1 B)
    (A : GL (Fin 2) ℝ) (he : |ε| = 1) (δ : Ω → ℂ) (hu : ∀ i, ‖δ i‖ = 1)
    (hF : ∀ k, 2 ≤ k → ∀ i, (∃ t, holEigen (d.F k i) t) ∧
      r9Slash k A (d.F k i) = δ (p.hol k i) • (d.F k i : ℍ → ℂ))
    (hf : ∀ i, R8Eigen N (d.f i) ∧ ∀ z, d.f i (A • z) = δ (p.ord i) * d.f i z)
    (hg : ∀ i, R8Eigen N (d.g i) ∧ (0 < p.a (p.exc i) ∧ p.a (p.exc i) < 1/2) ∧
      ∀ z, d.g i (A • z) = δ (p.exc i) * d.g i z)
    (hhol : ∀ k, 2 ≤ k → ∀ i, ∃ F : PeterssonCuspSpace N k,
      (F : ℍ → ℂ) = r9Slash k A (d.F k i) ∧ B' (p.hol k i) = holCoeff F)
    (hord : ∀ i, whittakerTable (fun z => d.f i (A • z)) ε (B' (p.ord i))
      (ordinaryK (p.u (p.ord i))))
    (hexc : ∀ i, whittakerTable (fun z => d.g i (A • z)) ε (B' (p.exc i))
      (exceptionalK (p.a (p.exc i))))
    (h0 : ∀ i, B' i 0 = δ i * r8Signed ε (B i) 0) :
    p.Joint N ε B B' where
  d := d.expansion
  δ := δ
  unit := hu
  hol := fun k hk i => (hF k hk i).1
  ord := fun i => (hf i).1
  exc := fun i => ⟨(hg i).1,(hg i).2.1⟩
  htab := by
    intro k hk i
    obtain ⟨F,hFk,hB⟩ := hhol k hk i
    have h : F = δ (p.hol k i) • d.F k i := DFunLike.coe_injective
      (hFk.trans (hF k hk i).2)
    rw [hB,h,r8_hol_coeff,d.holTable k hk i]
  otab := fun i => r9_whit_second he (hf i).1.real (r7_ordinary_witness _)
    (d.ordTable i) (hord i) (hf i).2 (h0 _)
  etab := fun i => r9_whit_second he (hg i).1.real
    (r9_exceptional_witness (hg i).2.1.1.le (hg i).2.1.2)
    (d.excTable i) (hexc i) (hg i).2.2 (h0 _)

end R8Spectrum
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9OrthoSlash

-/
section
open Filter MeasureTheory Set UpperHalfPlane
open scoped InnerProductSpace MatrixGroups UpperHalfPlane ComplexConjugate ModularForm
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section

variable {N k : ℕ} {A : GL (Fin 2) ℝ}

theorem r9_slash_mul (k : ℕ) (A B : GL (Fin 2) ℝ) (f : ℍ → ℂ) :
    r9Slash k B (r9Slash k A f) = r9Slash k (A*B) f := by
  simp only [r9Slash,ModularForm.smul_slash,← SlashAction.slash_mul,map_mul,Units.val_mul,
    abs_mul,Real.sqrt_mul (abs_nonneg _),Complex.ofReal_mul,mul_zpow,map_zpow₀,σ_ofReal,smul_smul]
  rw [mul_comm]

theorem r9_slash_sum {ι : Type*} (k : ℕ) (A : GL (Fin 2) ℝ)
    (s : Finset ι) (f : ι → ℍ → ℂ) :
    r9Slash k A (∑ i ∈ s, f i) = ∑ i ∈ s, r9Slash k A (f i) := by
  simp [r9Slash,Finset.smul_sum]

theorem r9_slash_level (f : PeterssonCuspSpace N k) {γ : SL(2,ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) :
    r9Slash k (Matrix.SpecialLinearGroup.mapGL ℝ γ) f = f := by
  have hm : Matrix.SpecialLinearGroup.mapGL ℝ γ ∈
      (CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ) :=
    ⟨γ,hγ,rfl⟩
  simp [r9Slash,SlashInvariantFormClass.slash_action_eq f _ hm]

theorem r9_slash_apply (k : ℕ) (hA : 0 < A.det.val) (f : ℍ → ℂ) (z : ℍ) :
    r9Slash k A f z = f (A • z) * (Real.sqrt A.det.val:ℂ) ^ k * denom A z ^ (-(k:ℤ)) := by
  let x := (Real.sqrt A.det.val:ℂ)
  have hx : x ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hA).ne'
  have he : (A.det.val:ℂ) = x^(2:ℤ) := by
    change (A.det.val:ℂ) = x^(2:ℕ)
    unfold x
    rw [← Complex.ofReal_pow,Real.sq_sqrt hA.le]
  have hp : x^((2:ℤ)-k) * (A.det.val:ℂ)^((k:ℤ)-1) = x^k := by
    rw [he,← zpow_mul,← zpow_add₀ hx,show (2:ℤ)-k+2*((k:ℤ)-1)=k by ring,zpow_natCast]
  simp only [r9Slash,Pi.smul_apply,smul_eq_mul,ModularForm.slash_apply,σ,hA,↓reduceIte,
    abs_of_pos hA]
  change x ^ _ * (f _ * _ * _) = f _ * x^k * _
  rw [← hp]
  ring

theorem r9_petersson (k : ℕ) (hA : 0 < A.det.val) (f g : ℍ → ℂ) (z : ℍ) :
    petersson (k:ℤ) (r9Slash k A f) (r9Slash k A g) z = petersson (k:ℤ) f g (A • z) := by
  let x := (Real.sqrt |A.det.val|:ℂ)^((2:ℤ)-k)
  have hax : |A.det.val| ≠ 0 := (abs_pos.mpr hA.ne').ne'
  have h : x*x*((|A.det.val|:ℝ):ℂ)^((k:ℤ)-2) = 1 := by
    unfold x
    rw [← mul_zpow,← sq,← Complex.ofReal_pow,Real.sq_sqrt (abs_nonneg _),
      ← zpow_add₀ (Complex.ofReal_ne_zero.mpr hax),show (2:ℤ)-k+(k-2)=0 by ring,zpow_zero]
  have he : conj x = x := by simp [x]
  have ht : petersson (k:ℤ) (r9Slash k A f) (r9Slash k A g) z =
      (x*x)*petersson (k:ℤ) (f ∣[(k:ℤ)] A) (g ∣[(k:ℤ)] A) z := by
    change petersson _ (x • _) (x • _) _ = _
    simp only [petersson,Pi.smul_apply,smul_eq_mul,map_mul,he]
    ring
  rw [ht,petersson_slash,← mul_assoc,h,one_mul]
  rw [σ,ite_eq_left hA]
  rfl

theorem r9_slash_scalar (k : ℕ) (x : ℝ) (hx : 0 < x) (f : ℍ → ℂ) :
    r9Slash k (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 x hx.ne')) f = f := by
  let S := Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 x hx.ne')
  have hd : S.det.val = x^2 := by
    simp [S,Matrix.GeneralLinearGroup.det_scalar]
  funext z
  have he : denom S z = x := by
    simp [S,denom,Matrix.GeneralLinearGroup.scalar,Matrix.scalar]
  rw [r9_slash_apply k (show 0 < S.det.val by rw [hd];positivity),hd,he,
    Real.sqrt_sq hx.le,zpow_neg,zpow_natCast,mul_assoc,mul_inv_cancel₀ (pow_ne_zero k
      (Complex.ofReal_ne_zero.mpr hx.ne')),mul_one,glScalar_smul]

theorem r9_hecke_det (i : Fin 3) : (dyadicHeckeGL i).det.val = 2 := by
  change ((Int.castRingHom ℝ).mapMatrix (dyadicHeckeMatrix i)).det = 2
  rw [← RingHom.map_det, det_dyadicHeckeMatrix]
  norm_num

theorem r9_atkin_det {r s a b c d : ℤ} (hr : r ≠ 0)
    (hw : r*a*d-s*b*c = 1) : (dyadicAtkinLehnerGL hr hw).det.val = r := by
  change ((Int.castRingHom ℝ).mapMatrix (dyadicAtkinLehnerMatrix r s a b c d)).det = r
  rw [← RingHom.map_det,det_dyadicAtkinLehnerMatrix hw]
  rfl

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9OrthoOperator

-/
section
open Filter MeasureTheory Set UpperHalfPlane Matrix Finset
open scoped InnerProductSpace MatrixGroups UpperHalfPlane ComplexConjugate ModularForm
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section

def r9HolSum (k : ℕ) (f : ℍ → ℂ) : ℍ → ℂ :=
  ∑ i : Fin 3, r9Slash k (dyadicHeckeGL i) f

variable {N k r s : ℕ} {a b c d : ℤ}

theorem r9_petersson_level (f g : PeterssonCuspSpace N k)
    (γ : Gamma0Perm N) (z : ℍ) :
    petersson (k:ℤ) f g (γ • z) = petersson (k:ℤ) f g z := by
  obtain ⟨a, rfl⟩ := gamma0PermHom_surjective N γ
  have hp : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ a.val).det.val := by simp
  exact (r9_petersson k hp f g z).symm.trans (by rw [r9_slash_level f a.property,
    r9_slash_level g a.property])

theorem r9_slash_inner (hr : (r:ℤ) ≠ 0)
    (hw : (r:ℤ)*a*d-(s:ℤ)*b*c = 1)
    (f g : PeterssonCuspSpace (r*s) k) :
    let W := dyadicAtkinLehnerGL hr hw
    (∫ z, petersson (k:ℤ) (r9Slash k W f) (r9Slash k W g) z ∂levelMeasure (r*s)) =
      ∫ z, petersson (k:ℤ) f g z ∂levelMeasure (r*s) := by
  intro W
  have hp : 0 < W.det.val := by
    rw [r9_atkin_det]
    exact_mod_cast Nat.pos_of_ne_zero (by exact_mod_cast hr : r ≠ 0)
  simp_rw [r9_petersson k hp]
  exact integral_atkinLehner_gamma0 (by exact_mod_cast hr : r ≠ 0) hw (r9_petersson_level f g)

theorem r9_slash_square (hr : r ≠ 0)
    (had : (r : ℤ) * a * d - (s : ℤ) * b * c = 1)
    (f : PeterssonCuspSpace (r*s) k) :
    let W := dyadicAtkinLehnerGL (by exact_mod_cast hr) had
    r9Slash k W (r9Slash k W f) = f := by
  let R := (r : ℤ)
  let S := (s : ℤ)
  let W := dyadicAtkinLehnerGL (by exact_mod_cast hr) had
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![R * a ^ 2 + S * b * c, b * (a + d);
    R * S * c * (a + d), S * b * c + R * d ^ 2]
  have hM : M.det = 1 := by
    rw [Matrix.det_fin_two]
    change (R * a ^ 2 + S * b * c) * (S * b * c + R * d ^ 2) -
      b * (a + d) * (R * S * c * (a + d)) = 1
    calc
      _ = (R * a * d - S * b * c) ^ 2 := by ring
      _ = _ := by exact congrArg (fun x : ℤ => x ^ 2) had
  let A : SL(2, ℤ) := ⟨M, hM⟩
  have hAg : A ∈ CongruenceSubgroup.Gamma0 (r * s) := by
    apply CongruenceSubgroup.Gamma0_mem.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    refine ⟨c * (a + d), ?_⟩
    change R * S * c * (a + d) = ((r * s : ℕ) : ℤ) * (c * (a + d))
    rw [Nat.cast_mul]
    ring
  let hR : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  let G := Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (r : ℝ) hR)
  have hWa : W * W = G * Matrix.SpecialLinearGroup.mapGL ℝ A := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      change (((dyadicAtkinLehnerMatrix R S a b c d).map (Int.castRingHom ℝ)) *
        ((dyadicAtkinLehnerMatrix R S a b c d).map (Int.castRingHom ℝ))) _ _ = (G.val * M.map (Int.castRingHom ℝ)) _ _ <;>
      simp [G, M, R, S, dyadicAtkinLehnerMatrix, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.GeneralLinearGroup.scalar, Matrix.scalar, Matrix.natCast_apply] <;> ring
  change r9Slash k W (r9Slash k W f) = f
  rw [r9_slash_mul,hWa,← r9_slash_mul,
    r9_slash_scalar k (r:ℝ) (by exact_mod_cast Nat.pos_of_ne_zero hr),r9_slash_level f hAg]

theorem r9_slash_commute (hr : Odd r) (hs : Odd s) (hr₀ : r ≠ 0)
    (had : (r : ℤ) * a * d - (s : ℤ) * b * c = 1)
    (f : PeterssonCuspSpace (r*s) k) :
    let W := dyadicAtkinLehnerGL (by exact_mod_cast hr₀) had
    r9Slash k W (r9HolSum k f) = r9HolSum k (r9Slash k W f) := by
  let Wm := dyadicAtkinLehnerMatrix r s a b c d
  let W := dyadicAtkinLehnerGL (by exact_mod_cast hr₀) had
  have hrZ : Odd (r : ℤ) := by exact_mod_cast hr
  have hsZ : Odd (s : ℤ) := by exact_mod_cast hs
  have hW : Wm.det ≠ 0 := by
    rw [det_dyadicAtkinLehnerMatrix had]
    exact_mod_cast hr₀
  obtain ⟨π, hπ⟩ := dyadicAtkinLehner_permutes_hecke hrZ hsZ had
  change r9Slash k W (r9HolSum k f) = r9HolSum k (r9Slash k W f)
  rw [r9HolSum,r9_slash_sum,r9HolSum,← Equiv.sum_comp π
    (fun i => r9Slash k W (r9Slash k (dyadicHeckeGL i) f))]
  apply sum_congr rfl
  intro i _
  obtain ⟨γ, hγ, hγdet, h⟩ := hπ i
  have hdetA (j : Fin 3) : (dyadicHeckeMatrix j).det ≠ 0 := by rw [det_dyadicHeckeMatrix]; decide
  have hdetγ : γ.det ≠ 0 := by rw [hγdet]; decide
  have hγGamma : (⟨γ, hγdet⟩ : Matrix.SpecialLinearGroup (Fin 2) ℤ) ∈
      CongruenceSubgroup.Gamma0 (r * s) := by
    apply CongruenceSubgroup.Gamma0_mem.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    exact_mod_cast hγ
  have hGL : dyadicHeckeGL (π i) * W =
      oldform_realGL γ hdetγ * (W * dyadicHeckeGL i) := by
    change oldform_realGL (dyadicHeckeMatrix (π i)) (hdetA _) * oldform_realGL Wm hW =
      oldform_realGL γ hdetγ * (oldform_realGL Wm hW * oldform_realGL (dyadicHeckeMatrix i) (hdetA _))
    rw [← oldform_realGL_mul, ← oldform_realGL_mul, ← oldform_realGL_mul]
    apply Matrix.GeneralLinearGroup.ext
    intro p q
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => (M p q : ℝ)) h
  have he : oldform_realGL γ hdetγ = Matrix.SpecialLinearGroup.mapGL ℝ ⟨γ,hγdet⟩ := by
    apply Matrix.GeneralLinearGroup.ext
    intro p q
    rfl
  rw [r9_slash_mul,hGL,he,← r9_slash_mul,r9_slash_level f hγGamma,r9_slash_mul]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9OrthoDouble

-/
section
open Filter MeasureTheory Set UpperHalfPlane Matrix Finset
open scoped InnerProductSpace MatrixGroups UpperHalfPlane ComplexConjugate ModularForm
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section
theorem r9_matrix_factor_gl {N : ℕ} (u : ℤ) (hN : (N : ℤ) = 2 * u + 1)
    (i : Fin 3) : ∃ g : HeckeTwoGamma N,
      dyadicHeckeGL i = Matrix.SpecialLinearGroup.mapGL ℝ g.val * dyadicHeckeGL 0 *
        Matrix.SpecialLinearGroup.mapGL ℝ (heckeTwoRightRep u hN i).val := by
  obtain ⟨g, hg⟩ := dyadicHeckeMatrix_factor_rightRep u hN i
  refine ⟨g, ?_⟩
  apply Matrix.GeneralLinearGroup.ext
  intro a b
  have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ =>
    M.map (Int.castRingHom ℝ) a b) hg
  rw [Matrix.map_mul, Matrix.map_mul] at hh
  exact hh

theorem r9_normalizer_dilate {N : ℕ} (u : ℤ) (hN : (N : ℤ) = 2 * u + 1)
    (hW : (2 : ℤ) * 1 * (u + 1) - (N : ℤ) * (-1 : ℤ) * (-1 : ℤ) = 1) :
    ∃ l : HeckeTwoGamma N, dyadicAtkinLehnerGL (by decide : (2 : ℤ) ≠ 0) hW =
      Matrix.SpecialLinearGroup.mapGL ℝ l.val * dyadicHeckeGL 0 := by
  let L : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; -(N : ℤ), (N : ℤ) + 1]
  have hL : L.det = 1 := by simp [L, Matrix.det_fin_two]
  let l : HeckeTwoGamma N := ⟨⟨L, hL⟩, by
    apply CongruenceSubgroup.Gamma0_mem.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    change (N : ℤ) ∣ -(N : ℤ)
    exact dvd_neg.mpr dvd_rfl⟩
  refine ⟨l, ?_⟩
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    change ((dyadicAtkinLehnerMatrix 2 N 1 (-1) (-1) (u + 1)).map (Int.castRingHom ℝ)) _ _ =
      ((L.map (Int.castRingHom ℝ)) * ((dyadicHeckeMatrix 0).map (Int.castRingHom ℝ))) _ _ <;>
    simp [L, hN, dyadicAtkinLehnerMatrix, dyadicHeckeMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
variable {N k : ℕ}

theorem r9_double_level (f : PeterssonCuspSpace N k)
    {M : SL(2,ℤ)} (hM : M ∈ CongruenceSubgroup.Gamma0 (2 * N)) :
    r9Slash k (Matrix.SpecialLinearGroup.mapGL ℝ M) (r9Slash k (dyadicHeckeGL 0) f) =
      r9Slash k (dyadicHeckeGL 0) f := by
  obtain ⟨q, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp hM)
  let B : Matrix (Fin 2) (Fin 2) ℤ := !![M.val 0 0, 2 * M.val 0 1; (N : ℤ) * q, M.val 1 1]
  rw [Nat.cast_mul, Nat.cast_ofNat] at hk
  have hB : B.det = 1 := by
    have h := M.property
    rw [Matrix.det_fin_two, hk] at h
    rw [Matrix.det_fin_two]
    change M.val 0 0 * M.val 1 1 - (2 * M.val 0 1) * ((N : ℤ) * q) = 1
    linear_combination h
  let b : HeckeTwoGamma N := ⟨⟨B, hB⟩, CongruenceSubgroup.Gamma0_mem.mpr
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_mul_right (N : ℤ) q))⟩
  have hmat : dyadicHeckeMatrix 0 * M.val = B * dyadicHeckeMatrix 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, dyadicHeckeMatrix, Matrix.mul_apply, Fin.sum_univ_two, hk] <;> ring
  have hGL : dyadicHeckeGL 0 * Matrix.SpecialLinearGroup.mapGL ℝ M =
      Matrix.SpecialLinearGroup.mapGL ℝ b.val * dyadicHeckeGL 0 := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    have hh := congrArg (fun C : Matrix (Fin 2) (Fin 2) ℤ => C.map (Int.castRingHom ℝ) i j) hmat
    rw [Matrix.map_mul, Matrix.map_mul] at hh
    exact hh
  rw [r9_slash_mul,hGL,← r9_slash_mul,r9_slash_level f b.property]

theorem r9_double_invariant (f g : PeterssonCuspSpace N k)
    (γ : Gamma0Perm (2*N)) (z : ℍ) :
    petersson (k:ℤ) (r9Slash k (dyadicHeckeGL 0) f) g (γ • z) =
      petersson (k:ℤ) (r9Slash k (dyadicHeckeGL 0) f) g z := by
  obtain ⟨a,rfl⟩ := gamma0PermHom_surjective _ γ
  have hN' : a.val ∈ CongruenceSubgroup.Gamma0 N := by
    apply CongruenceSubgroup.Gamma0_mem.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp a.property)
    exact (Int.natCast_dvd_natCast.mpr (dvd_mul_left N 2)).trans h
  have hp : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ a.val).det.val := by simp
  exact (r9_petersson k hp _ g z).symm.trans (by rw [r9_double_level f a.property,
    r9_slash_level g hN'])

theorem r9_double_exchange (u : ℤ) (hN : (N : ℤ) = 2 * u + 1)
    (f g : PeterssonCuspSpace N k) :
    (∫ z, petersson (k:ℤ) (r9Slash k (dyadicHeckeGL 0) f) g z ∂levelMeasure (2*N)) =
      ∫ z, petersson (k:ℤ) f (r9Slash k (dyadicHeckeGL 0) g) z ∂levelMeasure (2*N) := by
  have hW : (2 : ℤ) * (1 : ℤ) * (u + 1) - (N : ℤ) * (-1 : ℤ) * (-1 : ℤ) = 1 := by
    rw [hN]
    ring
  let W := dyadicAtkinLehnerGL (by decide : (2 : ℤ) ≠ 0) hW
  let A := dyadicHeckeGL 0
  obtain ⟨l, hWA⟩ := r9_normalizer_dilate u hN hW
  let t := heckeTwoRightRep u hN 1
  change W = Matrix.SpecialLinearGroup.mapGL ℝ l.val * A at hWA
  have hAWT : A * W * Matrix.SpecialLinearGroup.mapGL ℝ t.val =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (2 : ℝ) (by norm_num)) := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      change (((dyadicHeckeMatrix 0).map (Int.castRingHom ℝ)) *
          ((dyadicAtkinLehnerMatrix 2 N 1 (-1) (-1) (u + 1)).map (Int.castRingHom ℝ)) *
          ((heckeTwoRightRepMatrix u 1).map (Int.castRingHom ℝ))) _ _ =
        ((Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (2 : ℝ) (by norm_num))).val) _ _ <;>
      simp [hN, dyadicAtkinLehnerMatrix, dyadicHeckeMatrix, heckeTwoRightRepMatrix, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.GeneralLinearGroup.scalar] <;> ring
  have hfAW : r9Slash k W (r9Slash k A f) = f := by
    have hh : r9Slash k (Matrix.SpecialLinearGroup.mapGL ℝ t.val)
        (r9Slash k W (r9Slash k A f)) = r9Slash k (Matrix.SpecialLinearGroup.mapGL ℝ t.val) f := by
      rw [r9_slash_mul,r9_slash_mul,← mul_assoc,hAWT,r9_slash_scalar k 2 (by norm_num),r9_slash_level f t.property]
    apply_fun r9Slash k (Matrix.SpecialLinearGroup.mapGL ℝ t.val)⁻¹ at hh
    rw [r9_slash_mul k (Matrix.SpecialLinearGroup.mapGL ℝ t.val),mul_inv_cancel,
      r9_slash_mul k (Matrix.SpecialLinearGroup.mapGL ℝ t.val),mul_inv_cancel] at hh
    simpa [r9Slash] using hh
  have hgW : r9Slash k W g = r9Slash k A g := by
    rw [hWA,← r9_slash_mul,r9_slash_level g l.property]
  have hp : 0 < W.det.val := by rw [r9_atkin_det]; norm_num
  have ht := integral_atkinLehner_gamma0 (r:=2) (s:=N) (by decide) hW (r9_double_invariant f g)
  change (∫ z, petersson (k:ℤ) (r9Slash k A f) g (W • z) ∂levelMeasure (2*N)) = _ at ht
  simp_rw [← r9_petersson k hp,hfAW,hgW] at ht
  exact ht.symm

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9OrthoSelf

-/
section
open Filter MeasureTheory Set UpperHalfPlane Matrix Finset
open scoped InnerProductSpace MatrixGroups UpperHalfPlane ComplexConjugate ModularForm
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section

variable {N k : ℕ} {f g : PeterssonCuspSpace N k}

theorem r9_double_integrable (u : ℤ) (hN : (N : ℤ) = 2 * u + 1)
    (hf : Integrable (petersson (k:ℤ) f f) (levelMeasure N))
    (hg : Integrable (petersson (k:ℤ) g g) (levelMeasure N)) :
    Integrable (petersson (k:ℤ) (r9Slash k (dyadicHeckeGL 0) f) g) (levelMeasure (2*N)) := by
  have ha : 0 < (dyadicHeckeGL 0).det.val := by rw [r9_hecke_det]; norm_num
  have h₁ := heckeTwo_integrableOn_dilate_levelTwo u hN _ (r9_petersson_level f f)
    (heckeTwo_integrableOn_levelTwo u hN _ (r9_petersson_level f f) hf)
  have h₂ := heckeTwo_integrableOn_levelTwo u hN _ (r9_petersson_level g g) hg
  have hc : Continuous (r9Slash k (dyadicHeckeGL 0) f) := by
    rw [show r9Slash k (dyadicHeckeGL 0) f = _ from funext (r9_slash_apply k ha f)]
    have hs : Continuous (fun z : ℍ => f (dyadicHeckeGL 0 • z)) :=
      (ModularFormClass.continuous f).comp (continuous_const_smul _)
    have hd (z : ℍ) : denom (dyadicHeckeGL 0) z = 1 := by
      change 0 * (z:ℂ) + 1 = 1
      simp
    simp_rw [hd]
    exact (hs.mul continuous_const).mul continuous_const
  simp_rw [← r9_petersson k ha] at h₁
  apply (h₁.norm.add h₂.norm).mono'
    (petersson_continuous _ hc (ModularFormClass.continuous g)).aestronglyMeasurable
  filter_upwards with z
  simp only [Pi.add_apply,petersson,norm_mul,Complex.norm_conj,← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖r9Slash k (dyadicHeckeGL 0) f z‖ - ‖g z‖)]) (norm_nonneg _)

theorem r9_double_unfold (u : ℤ) (hN : (N : ℤ) = 2 * u + 1)
    (hf : Integrable (petersson (k:ℤ) f f) (levelMeasure N))
    (hg : Integrable (petersson (k:ℤ) g g) (levelMeasure N)) :
    (∫ z, petersson (k:ℤ) (r9HolSum k f) g z ∂levelMeasure N) =
      ∫ z, petersson (k:ℤ) (r9Slash k (dyadicHeckeGL 0) f) g z ∂levelMeasure (2*N) := by
  let L := heckeTwoPermEvenLower N
  let rep (i : Fin 3) := gamma0PermHom N (heckeTwoRightRep u hN i)
  let F := petersson (k:ℤ) (r9Slash k (dyadicHeckeGL 0) f) g
  have hF (a : L) (z : ℍ) : F (a • z) = F z :=
    r9_double_invariant f g (heckeTwoFaithful_levelEquiv u hN a) z
  have hint : IntegrableOn (fun z => F z * star (1:ℂ)) (gamma0FundamentalDomain (2*N)) := by
    simpa only [star_one,mul_one,F,IntegrableOn,levelMeasure] using r9_double_integrable u hN hf hg
  have h := poincare_unfold (gamma0_isFundamentalDomain N) L
    (heckeTwoFaithful_fundamentalDomain u hN) rep (heckeTwoFaithful_rightRep_bijective u hN)
    F (fun _ => 1) hF (fun _ _ => rfl) hint
  simp only [tsum_fintype,star_one,mul_one] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards with z
  have he (i : Fin 3) : F (rep i • z) = petersson (k:ℤ) (r9Slash k (dyadicHeckeGL i) f) g z := by
    let T := heckeTwoRightRep u hN i
    have hp : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ T.val).det.val := by simp
    obtain ⟨a,ha⟩ := r9_matrix_factor_gl u hN i
    refine (r9_petersson k hp _ g z).symm.trans ?_
    rw [r9_slash_mul,r9_slash_level g T.property,ha,mul_assoc,← r9_slash_mul k (Matrix.SpecialLinearGroup.mapGL ℝ a.val),
      r9_slash_level f a.property]
  simp only [he,r9HolSum,petersson,Finset.sum_apply,map_sum,Finset.sum_mul]

theorem r9_hol_self (hN : Odd N)
    (hf : Integrable (petersson (k:ℤ) f f) (levelMeasure N))
    (hg : Integrable (petersson (k:ℤ) g g) (levelMeasure N)) :
    (∫ z, petersson (k:ℤ) (r9HolSum k f) g z ∂levelMeasure N) =
      ∫ z, petersson (k:ℤ) f (r9HolSum k g) z ∂levelMeasure N := by
  obtain ⟨u,hu⟩ := (show Odd (N:ℤ) by exact_mod_cast hN)
  rw [r9_double_unfold u hu hf hg, r9_double_exchange u hu]
  have he := congrArg conj (r9_double_unfold u hu hg hf).symm
  rw [← integral_conj,← integral_conj] at he
  simpa only [← petersson_symm] using he

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9OrthoLine

-/
section
open Filter MeasureTheory Set UpperHalfPlane Matrix Finset
open scoped InnerProductSpace MatrixGroups UpperHalfPlane ComplexConjugate ModularForm
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

variable {N k : ℕ}

theorem r9_hol_periodic (f : PeterssonCuspSpace N k) (y : ℝ) :
    Function.Periodic (dyadicHeckeHorocycle f y) 1 := by
  intro x
  by_cases hy : 0 < y
  · have hp := SlashInvariantFormClass.periodic_comp_ofComplex f
      (one_mem_strictPeriods_Gamma0_map N) (⟨x,y⟩:ℂ)
    rw [Function.comp_apply,Function.comp_apply,Complex.ofReal_one,
      show (⟨x,y⟩:ℂ)+1 = ⟨x+1,y⟩ by apply Complex.ext <;> simp,
      ofComplex_apply_of_im_pos (show 0 < (⟨x+1,y⟩:ℂ).im from hy),
      ofComplex_apply_of_im_pos (show 0 < (⟨x,y⟩:ℂ).im from hy)] at hp
    simpa only [dyadicHeckeHorocycle,dite_eq_left hy] using hp
  · simp [dyadicHeckeHorocycle,hy]

theorem r9_hol_fourier [NeZero N] (f : PeterssonCuspSpace N k)
    (m : ℕ) {y : ℝ} (hy : 0 < y) :
    peterssonInfinityCoefficient f m = (Real.exp (2*Real.pi*m*y):ℂ) *
      orbitFourier (dyadicHeckeHorocycle f y) m := by
  rw [peterssonInfinityCoefficient_eq_integral f m hy,orbitFourier,
    intervalIntegral.integral_of_le zero_le_one,← integral_Ico_eq_integral_Ioc]
  apply congrArg (fun z : ℂ => (Real.exp (2*Real.pi*m*y):ℂ)*z)
  apply integral_congr_ae
  filter_upwards with x
  simp only [dyadicHeckeHorocycle,dite_eq_left hy,horocyclePoint,cuspPhase]
  change _ * _ = _ * Complex.exp ((-(↑(m:ℤ):ℂ) * (2*↑Real.pi*Complex.I))*x)
  rw [Int.cast_neg]
  ring_nf

def r9HolScale (k : ℕ) : ℝ := (2:ℝ)^(k-1) / Real.sqrt 2 ^ k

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

theorem r9_hol_line (hk : 1 ≤ k) (f : ℍ → ℂ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    (r9HolScale k:ℂ) * r9HolSum k f ⟨⟨x,y⟩,hy⟩ =
      ((Real.sqrt 2:ℂ)⁻¹ * normalizedU2 (dyadicHeckeHorocycle f) y x +
      (2:ℂ)^(k-1) * twiceDilated (dyadicHeckeHorocycle f) y x) := by
  let z : UpperHalfPlane := ⟨⟨x, y⟩, hy⟩
  have h₂ : 0 < 2 * y := by positivity
  have hhalf : 0 < y / 2 := by positivity
  have hz₀ : dyadicHeckeGL 0 • z = ⟨⟨2 * x, 2 * y⟩, h₂⟩ := by
    apply UpperHalfPlane.ext
    rw [dyadicHeckeGL_coe_smul]
    change 2 * (⟨x, y⟩ : ℂ) = ⟨2 * x, 2 * y⟩
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hz₁ : dyadicHeckeGL 1 • z = ⟨⟨x / 2, y / 2⟩, hhalf⟩ := by
    apply UpperHalfPlane.ext
    rw [dyadicHeckeGL_coe_smul]
    change (⟨x, y⟩ : ℂ) / 2 = ⟨x / 2, y / 2⟩
    apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply]
  have hz₂ : dyadicHeckeGL 2 • z = ⟨⟨(x + 1) / 2, y / 2⟩, hhalf⟩ := by
    apply UpperHalfPlane.ext
    rw [dyadicHeckeGL_coe_smul]
    change ((⟨x, y⟩ : ℂ) + 1) / 2 = ⟨(x + 1) / 2, y / 2⟩
    apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply]
  have hd₀ : denom (dyadicHeckeGL 0) z = 1 := by change 0*(z:ℂ)+1 = 1;ring
  have hd₁ : denom (dyadicHeckeGL 1) z = 2 := by change 0*(z:ℂ)+2 = 2;ring
  have hd₂ : denom (dyadicHeckeGL 2) z = 2 := by change 0*(z:ℂ)+2 = 2;ring
  have ha : (Real.sqrt 2:ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn : (Real.sqrt 2:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
  have hp : (2:ℂ)^k = 2*2^(k-1) := by rw [← pow_succ',Nat.sub_add_cancel hk]
  change _ * r9HolSum k f z = _
  simp only [r9HolSum,Finset.sum_apply,Fin.sum_univ_three,r9_slash_apply k
    (dyadicHeckeGL_det_pos _),hd₀,hd₁,hd₂,hz₀,hz₁,hz₂,normalizedU2,twiceDilated,
    dyadicHeckeHorocycle,dite_eq_left h₂,dite_eq_left hhalf,r9HolScale,
    r9_hecke_det,dyadicClosureGlobalZpowNeg,zpow_natCast,one_pow,inv_one,mul_one,
    Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat]
  rw [hp,← mul_assoc (Real.sqrt 2:ℂ)⁻¹,← sq,inv_pow,ha]
  field_simp
  ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9OrthoCoeff

-/
section
open MeasureTheory Set
open scoped MatrixGroups UpperHalfPlane ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section
variable {N k : ℕ}

private def dyadicFourierWave (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp ((-(n : ℂ) * (2 * ↑Real.pi * Complex.I)) * (x : ℂ))

private theorem orbitFourier_const_mul (c : ℂ) (f : ℝ → ℂ) (n : ℤ) :
    orbitFourier (fun x => c * f x) n = c * orbitFourier f n := by
  unfold orbitFourier
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul]

private theorem orbitFourier_add_of_continuous {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (n : ℤ) :
    orbitFourier (fun x => f x + g x) n = orbitFourier f n + orbitFourier g n := by
  unfold orbitFourier
  simp_rw [add_mul]
  have hw : Continuous (dyadicFourierWave n) := by unfold dyadicFourierWave; fun_prop
  exact intervalIntegral.integral_add ((hf.mul hw).intervalIntegrable _ _)
    ((hg.mul hw).intervalIntegrable _ _)

theorem r9_hol_fourier_relation (hk : 1 ≤ k) (f : PeterssonCuspSpace N k)
    {t : ℝ} (ht : r9HolSum k f = (t:ℂ) • (f : ℍ → ℂ)) {y : ℝ} (hy : 0 < y)
    (n : ℤ) :
    let F := dyadicHeckeHorocycle f
    orbitFourier (F (y/2)) (2*n) + (2:ℂ)^(k-1)*orbitFourier (twiceDilated F y) n =
      ((r9HolScale k:ℂ) * t)*orbitFourier (F y) n := by
  intro F
  let c := (Real.sqrt 2:ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have he : (fun x => ((r9HolScale k:ℂ)*t)*F y x) =
      (fun x => c⁻¹ * normalizedU2 F y x + (2:ℂ)^(k-1) * twiceDilated F y x) := by
    funext x
    refine Eq.trans ?_ (r9_hol_line hk f hy x)
    rw [ht,mul_assoc]
    simp only [F,dyadicHeckeHorocycle,dite_eq_left hy,Pi.smul_apply,smul_eq_mul]
  have hF : ∀ z, Continuous (F z) := dyadicHeckeHorocycle_continuous f
    (ModularFormClass.continuous f)
  have hu : Continuous (fun x => c⁻¹ * normalizedU2 F y x) := by
    unfold normalizedU2
    exact continuous_const.mul (continuous_const.mul
      (((hF _).comp (continuous_id.div_const _)).add
        ((hF _).comp ((continuous_id.add continuous_const).div_const _))))
  have hv : Continuous (fun x => (2:ℂ)^(k-1) * twiceDilated F y x) :=
    continuous_const.mul ((hF _).comp (continuous_const.mul continuous_id))
  apply_fun (fun g => orbitFourier g n) at he
  rw [orbitFourier_const_mul,orbitFourier_add_of_continuous hu hv,
    orbitFourier_const_mul,orbitFourier_const_mul,orbitFourier_normalizedU2 F y (hF _),
    inv_mul_cancel_left₀ hc] at he
  exact he.symm

theorem r9_hol_recurrence [NeZero N] (hk : 1 ≤ k) (f : PeterssonCuspSpace N k)
    {t : ℝ} (ht : r9HolSum k f = (t:ℂ) • (f : ℍ → ℂ)) :
    holEigen f (r9HolScale k*t / peterssonTwoRadius k) := by
  intro n
  have hR := (Complex.ofReal_ne_zero.mpr (peterssonTwoRadius_pos k).ne')
  rw [Complex.ofReal_div,div_mul_cancel₀ _ hR,Complex.ofReal_mul,
    r9_hol_fourier f n (y:=1) one_pos,
    r9_hol_fourier f (2*n) (y:=1/2) (by norm_num),
    show 2*Real.pi*((2*n:ℕ):ℝ)*(1/2) = 2*Real.pi*n*1 by push_cast;ring,
    Nat.cast_mul,Nat.cast_ofNat]
  let F := dyadicHeckeHorocycle f
  have hc : ∀ z, Continuous (F z) := dyadicHeckeHorocycle_continuous f
    (ModularFormClass.continuous f)
  have hp : ∀ z, Function.Periodic (F z) 1 := r9_hol_periodic f
  have H := r9_hol_fourier_relation hk f ht (y:=1) one_pos n
  dsimp only at H
  have hd : (if 2 ∣ n then (2:ℂ)^(k-1)*peterssonInfinityCoefficient f (n/2) else 0) =
      (Real.exp (2*Real.pi*n*1):ℂ) * ((2:ℂ)^(k-1)*orbitFourier (twiceDilated F 1) n) := by
    by_cases hn : 2 ∣ n
    · rw [ite_eq_left hn,r9_hol_fourier f (n/2) (y:=2*1) (by norm_num)]
      have ne : (n:ℤ) = 2 * ((n/2:ℕ):ℤ) := by exact_mod_cast (Nat.mul_div_cancel' hn).symm
      rw [ne,orbitFourier_twiceDilated_even F hc hp]
      have nr : (n:ℝ) = 2 * ((n/2:ℕ):ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hn).symm
      rw [show 2*Real.pi*((n/2:ℕ):ℝ)*(2*1) = 2*Real.pi*n*1 by linear_combination -2*Real.pi*nr]
      ring
    · have ho : Odd (n:ℤ) := by
        exact_mod_cast (Nat.not_even_iff_odd.mp (by rwa [even_iff_two_dvd]))
      rw [ite_eq_right hn,orbitFourier_twiceDilated_odd F hp _ ho,mul_zero,mul_zero]
  rw [hd,← mul_add,H]
  ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9OrthoHol

-/
section
open Filter MeasureTheory Set UpperHalfPlane
open scoped InnerProductSpace MatrixGroups UpperHalfPlane ComplexConjugate ModularForm
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section

structure R9HolBlock (r s k : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  hr : (r:ℤ) ≠ 0
  hw : (r:ℤ)*a*d - (s:ℤ)*b*c = 1
  F : E →ₗ[ℂ] PeterssonCuspSpace (r*s) k
  T : E →ₗ[ℂ] E
  W : E →ₗ[ℂ] E
  gram : ∀ v w, (∫ z, petersson (k:ℤ) (F v) (F w) z ∂levelMeasure (r*s)) = ⟪v,w⟫_ℂ
  Tact : ∀ v, (F (T v) : ℍ → ℂ) = r9HolSum k (F v)
  Wact : ∀ v, (F (W v) : ℍ → ℂ) = r9Slash k (dyadicAtkinLehnerGL hr hw) (F v)

namespace R9HolBlock
variable {r s k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (p : R9HolBlock r s k E)

theorem injective {v w : E} (he : (p.F v : ℍ → ℂ) = (p.F w : ℍ → ℂ)) : v = w := by
  apply ext_inner_right ℂ
  intro x
  rw [← p.gram,← p.gram,he]

theorem integrable (v : E) :
    Integrable (petersson (k:ℤ) (p.F v) (p.F v)) (levelMeasure (r*s)) := by
  by_cases hv : v = 0
  · rw [hv,map_zero]
    change Integrable (petersson _ (0:ℍ → ℂ) 0) _
    rw [show petersson (k:ℤ) (0:ℍ → ℂ) 0 = 0 by funext z; simp [petersson]]
    exact integrable_zero ℍ ℂ _
  by_contra hn
  have hz := (p.gram v v).symm.trans (integral_undef hn)
  exact hv (inner_self_eq_zero.mp hz)

theorem Tself (hN : Odd (r*s)) : p.T.IsSymmetric := by
  intro v w
  rw [← p.gram,← p.gram,p.Tact,p.Tact]
  exact r9_hol_self hN (p.integrable v) (p.integrable w)

theorem Wsq (x : E) : p.W (p.W x) = x := by
  apply p.injective
  rw [p.Wact,p.Wact]
  exact r9_slash_square (by exact_mod_cast p.hr : r ≠ 0) p.hw (p.F x)

theorem W_inner (v w : E) : ⟪p.W v,p.W w⟫_ℂ = ⟪v,w⟫_ℂ := by
  rw [← p.gram,← p.gram,p.Wact,p.Wact]
  exact r9_slash_inner p.hr p.hw (p.F v) (p.F w)

theorem Wself : p.W.IsSymmetric := by
  intro x y
  simpa only [p.Wsq] using p.W_inner x (p.W y)

theorem commute (hr : Odd r) (hs : Odd s) : Commute p.T p.W := by
  apply LinearMap.ext
  intro v
  change p.T (p.W v) = p.W (p.T v)
  apply p.injective
  rw [p.Tact,p.Wact,p.Wact,p.Tact]
  exact (r9_slash_commute hr hs (by exact_mod_cast p.hr) p.hw (p.F v)).symm

theorem basis [FiniteDimensional ℂ E] [NeZero (r*s)] (hr : Odd r) (hs : Odd s) (hk : 2 ≤ k) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E,
      R8Gram (r*s) k (fun i => (p.F (b i) : ℍ → ℂ)) ∧
      ∀ i, (∃ t, holEigen (p.F (b i)) t) ∧
        ∃ δ : ℂ, ‖δ‖ = 1 ∧ r9Slash k (dyadicAtkinLehnerGL p.hr p.hw) (p.F (b i)) =
          δ • (p.F (b i) : ℍ → ℂ) := by
  obtain ⟨b,hb⟩ := r8_joint_involution (p.Tself (hr.mul hs)) p.Wself (p.commute hr hs) p.Wsq
  refine ⟨b,⟨fun i => ?_,fun i j hij => ?_⟩,fun i => ?_⟩
  · simp [p.gram,inner_self_eq_norm_sq_to_K,b.orthonormal.1]
  · simp [p.gram,b.orthonormal.2 hij]
  obtain ⟨t,w,hw,ht,he⟩ := hb i
  refine ⟨⟨_,r9_hol_recurrence (by omega) (p.F (b i)) (t:=t) ?_⟩,
    (w:ℂ),by simpa only [Complex.norm_real,Real.norm_eq_abs] using hw,?_⟩
  · rw [← p.Tact,ht,map_smul]
    rfl
  · rw [← p.Wact,he,map_smul]
    rfl

end R9HolBlock
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R10OrthoBasis

-/
section
open Filter MeasureTheory Set UpperHalfPlane Finset
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ModularForm
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal.Petersson
noncomputable section

variable {N k : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
  {F : ι → PeterssonCuspSpace N k} {G : κ → PeterssonCuspSpace N k}

def r10Pair (f g : PeterssonCuspSpace N k) :=
  ∫ z, petersson (k:ℤ) f g z ∂levelMeasure N

theorem r10_pair_swap (f g : PeterssonCuspSpace N k) :
    conj (r10Pair f g) = r10Pair g f := by
  simp only [r10Pair,← integral_conj,← petersson_symm]

theorem r10_pair_eval (hf : R8Gram N k (fun i => (F i : ℍ → ℂ)))
    (c : ι → ℂ) (i : ι) : r10Pair (F i) (∑ j, c j • F j) = c i := by
  classical
  have hsum (z : ℍ) : (∑ j, c j • F j : PeterssonCuspSpace N k) z = ∑ j, c j*F j z := by
    let ev : PeterssonCuspSpace N k →+ ℂ := {
      toFun := fun f => f z
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    exact map_sum ev (fun j => c j • F j) univ
  have hi (j : ι) : Integrable (fun z => c j * petersson (k:ℤ) (F i) (F j) z)
      (levelMeasure N) := (hf.integrable (fun i => ModularFormClass.continuous (F i)) i j).const_mul _
  have he (z : ℍ) : petersson (k:ℤ) (F i) (∑ j, c j • F j : PeterssonCuspSpace N k) z =
      ∑ j, c j * petersson (k:ℤ) (F i) (F j) z := by
    simp only [petersson,hsum,mul_sum,sum_mul]
    exact sum_congr rfl (fun _ _ => by ring)
  unfold r10Pair
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => hi j),sum_eq_single i]
  · rw [integral_const_mul,hf.unit,mul_one]
  · intro j _ h
    rw [integral_const_mul,hf.orth i j h.symm,mul_zero]
  · simp

theorem r10_pair_expand (hf : R8Gram N k (fun i => (F i : ℍ → ℂ)))
    (hF : Submodule.span ℂ (Set.range F) = ⊤) (L : PeterssonCuspSpace N k →ₗ[ℂ] ℂ)
    (g : PeterssonCuspSpace N k) :
    L g = ∑ i, r10Pair (F i) g * L (F i) := by
  have hm : g ∈ Submodule.span ℂ (Set.range F) := by simp [hF]
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hm
  simp only [map_sum,map_smul,smul_eq_mul,r10_pair_eval hf]

theorem r10_basis_invariant (hf : R8Gram N k (fun i => (F i : ℍ → ℂ)))
    (hF : Submodule.span ℂ (Set.range F) = ⊤) (hg : R8Gram N k (fun i => (G i : ℍ → ℂ)))
    (hG : Submodule.span ℂ (Set.range G) = ⊤) (L M : PeterssonCuspSpace N k →ₗ[ℂ] ℂ) :
    ∑ i, conj (L (F i)) * M (F i) = ∑ j, conj (L (G j)) * M (G j) := by
  simp_rw [fun i => r10_pair_expand hg hG M (F i),Finset.mul_sum,
    fun j => r10_pair_expand hf hF L (G j),map_sum,map_mul,r10_pair_swap,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl (fun j _ => sum_congr rfl (fun i _ => by ring))

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module BesselJNaturalDecay

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Complex Filter
open scoped Topology

noncomputable section

theorem continuous_besselJ_nat_argument (n : ℕ) : Continuous (fun z : ℂ => besselJ (n : ℂ) z) := by
  rw [besselJ_def]
  simp only [Complex.cpow_natCast]
  have h : Continuous (regularizedHGFun 0 ({(n : ℂ) + 1} : Multiset ℂ)) :=
    continuousOn_univ.mp (analyticOnNhd_regularizedHGFun_zero (b := {(n : ℂ) + 1})).continuousOn
  exact ((continuous_id.div_const 2).pow n).mul (h.comp (by fun_prop))

theorem norm_besselJ_nat_le_factorial (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖besselJ (n : ℂ) (x : ℂ)‖ ≤ (x / 2) ^ n * Real.exp ((x / 2) ^ 2) / n.factorial := by
  have hGamma (j : ℕ) : ‖Gamma ((n : ℂ) + 1 + (j : ℂ))‖⁻¹ ≤ (n.factorial : ℝ)⁻¹ := by
    rw [show (n : ℂ) + 1 + (j : ℂ) = (↑(n + j) : ℂ) + 1 by push_cast; ring,
      Complex.Gamma_nat_eq_factorial, Complex.norm_natCast]
    apply inv_anti₀ (by positivity)
    exact_mod_cast Nat.factorial_le (Nat.le_add_right n j)
  have h := norm_besselJ_le_of_gamma_bounds (n : ℂ) hx hGamma
  rw [Complex.natCast_re, Real.rpow_natCast] at h
  exact h.trans_eq (by rw [div_eq_mul_inv]; ring)

theorem tendsto_besselJ_nat_atTop (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n : ℕ => besselJ (n : ℂ) (x : ℂ)) atTop (𝓝 0) := by
  have hS : Summable (fun n : ℕ => ((x / 2) ^ n / n.factorial : ℝ) * Real.exp ((x / 2) ^ 2)) :=
    (Real.summable_pow_div_factorial (x / 2)).mul_right _
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS.tendsto_atTop_zero
    (fun _ => norm_nonneg _) ?_
  intro n
  simpa only [div_eq_mul_inv, mul_assoc, mul_comm _ (Real.exp _)] using norm_besselJ_nat_le_factorial n hx

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module BesselJDiskWronskian

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Complex MeasureTheory Set

noncomputable section

private theorem hasDerivAt_besselJ_zero_scaled {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => besselJ 0 (↑(a * t) : ℂ))
      (-(a : ℂ) * besselJ 1 (↑(a * t) : ℂ)) t := by
  have hInner : HasDerivAt (fun u : ℝ => a * u) a t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul a
  have h := (hasDerivAt_besselJ_positive_argument 0 (mul_pos ha ht)).scomp t hInner
  simpa only [Function.comp_def, zero_div, zero_mul, zero_add, zero_sub, Complex.real_smul,
    mul_neg, neg_mul] using h

private theorem hasDerivAt_besselJ_one_weighted {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => (t : ℂ) * besselJ 1 (↑(a * t) : ℂ))
      ((a : ℂ) * (t : ℂ) * besselJ 0 (↑(a * t) : ℂ)) t := by
  have hInner : HasDerivAt (fun u : ℝ => a * u) a t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul a
  have h := (hasDerivAt_besselJ_positive_argument 1 (mul_pos ha ht)).scomp t hInner
  have hT : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  convert hT.mul h using 1
  · funext u
    rfl
  · let z : ℂ := (↑(a * t) : ℂ)
    have hZ : z ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos ha ht).ne'
    have hRec := Complex.two_mul_self_mul_besselJ (1 : ℂ) z
    simp only [mul_one, sub_self, one_add_one_eq_two] at hRec
    simp only [Function.comp_def, Complex.real_smul, one_mul, one_add_one_eq_two]
    change (a : ℂ) * (t : ℂ) * besselJ 0 z =
      besselJ 1 z + (t : ℂ) * ((a : ℂ) * (1 / z * besselJ 1 z - besselJ 2 z))
    rw [show (a : ℂ) * (t : ℂ) = z from (Complex.ofReal_mul a t).symm]
    rw [← mul_assoc, mul_comm (t : ℂ), show (a : ℂ) * (t : ℂ) = z from (Complex.ofReal_mul a t).symm]
    calc
      _ = 2 * besselJ 1 z - z * besselJ 2 z := by linear_combination -hRec
      _ = _ := by rw [mul_sub, ← mul_assoc z (1 / z), mul_one_div_cancel hZ, one_mul]; ring

def besselJDiskBoundary (a b t : ℝ) : ℂ :=
  (a : ℂ) * ((t : ℂ) * besselJ 1 (↑(a * t) : ℂ)) * besselJ 0 (↑(b * t) : ℂ) -
    (b : ℂ) * ((t : ℂ) * besselJ 1 (↑(b * t) : ℂ)) * besselJ 0 (↑(a * t) : ℂ)

theorem hasDerivAt_besselJDiskBoundary {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    HasDerivAt (besselJDiskBoundary a b)
      ((t : ℂ) * ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) * besselJ 0 (↑(a * t) : ℂ) * besselJ 0 (↑(b * t) : ℂ)) t := by
  have hA := ((hasDerivAt_besselJ_one_weighted ha ht).const_mul (a : ℂ)).mul (hasDerivAt_besselJ_zero_scaled hb ht)
  have hB := ((hasDerivAt_besselJ_one_weighted hb ht).const_mul (b : ℂ)).mul (hasDerivAt_besselJ_zero_scaled ha ht)
  convert hA.sub hB using 1
  · funext u
    rfl
  · ring

theorem continuous_besselJDiskBoundary (a b : ℝ) : Continuous (besselJDiskBoundary a b) := by
  have h (u : ℝ) (n : ℕ) : Continuous (fun t : ℝ => besselJ (n : ℂ) (↑(u * t) : ℂ)) :=
    (continuous_besselJ_nat_argument n).comp (Complex.continuous_ofReal.comp (continuous_id.const_mul _))
  exact ((((Complex.continuous_ofReal.mul (h a 1)).const_mul (a : ℂ)).mul (h b 0)).sub
    (((Complex.continuous_ofReal.mul (h b 1)).const_mul (b : ℂ)).mul (h a 0)))

theorem integral_besselJ_disk_product {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (((a : ℂ) ^ 2 - (b : ℂ) ^ 2) / 2) *
      (∫ r in (0 : ℝ)..1, besselJ 0 (↑(a * Real.sqrt r) : ℂ) * besselJ 0 (↑(b * Real.sqrt r) : ℂ)) =
        besselJDiskBoundary a b 1 := by
  let F (r : ℝ) := besselJDiskBoundary a b (Real.sqrt r)
  let G (r : ℝ) := (((a : ℂ) ^ 2 - (b : ℂ) ^ 2) / 2) *
    (besselJ 0 (↑(a * Real.sqrt r) : ℂ) * besselJ 0 (↑(b * Real.sqrt r) : ℂ))
  have hF : Continuous F := (continuous_besselJDiskBoundary a b).comp Real.continuous_sqrt
  have hG : Continuous G := by
    have h (u : ℝ) : Continuous (fun r : ℝ => besselJ 0 (↑(u * Real.sqrt r) : ℂ)) :=
      (continuous_besselJ_nat_argument 0).comp
        (Complex.continuous_ofReal.comp (Real.continuous_sqrt.const_mul _))
    exact ((h a).mul (h b)).const_mul _
  have hD (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : HasDerivAt F (G r) r := by
    have hR := Real.sqrt_pos.2 hr.1
    have h := (hasDerivAt_besselJDiskBoundary ha hb hR).scomp r (Real.hasDerivAt_sqrt hr.1.ne')
    change HasDerivAt (besselJDiskBoundary a b ∘ Real.sqrt) (G r) r
    convert h using 1
    rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat]
    have hZ : (↑(Real.sqrt r) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    field_simp [hZ]
    rw [mul_comm (Real.sqrt r) b]
    dsimp only [G]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
    hF.continuousOn hD (hG.intervalIntegrable 0 1)
  rw [show F 1 = besselJDiskBoundary a b 1 by simp [F],
    show F 0 = 0 by simp [F, besselJDiskBoundary], sub_zero] at h
  simpa only [G, intervalIntegral.integral_const_mul] using h

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module BesselJOddNeumann

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Complex Filter
open scoped BigOperators Topology

noncomputable section

def besselJOddBoundary (a b : ℝ) (n : ℕ) : ℂ :=
  (a : ℂ) * besselJ (n + 1 : ℕ) a * besselJ n b -
    (b : ℂ) * besselJ n a * besselJ (n + 1 : ℕ) b

def besselJOddProductPrefix (a b : ℝ) (K : ℕ) : ℂ :=
  ∑ j ∈ Finset.range K, ((2 * j + 1 : ℕ) : ℂ) * besselJ (2 * j + 1 : ℕ) a * besselJ (2 * j + 1 : ℕ) b

private theorem besselJ_nat_recurrence (u : ℝ) (n : ℕ) :
    (u : ℂ) * (besselJ n u + besselJ (n + 2 : ℕ) u) = 2 * (n + 1 : ℕ) * besselJ (n + 1 : ℕ) u := by
  have h := Complex.two_mul_self_mul_besselJ ((n : ℂ) + 1) (u : ℂ)
  push_cast
  rw [add_sub_cancel_right] at h
  rw [h]
  ring_nf

private theorem besselJOddBoundary_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    besselJOddBoundary a b n - besselJOddBoundary a b (n + 2) =
      (2 * ((a : ℂ) / (b : ℂ) - (b : ℂ) / (a : ℂ))) * (n + 1 : ℕ) *
        besselJ (n + 1 : ℕ) a * besselJ (n + 1 : ℕ) b := by
  have ha₀ := Complex.ofReal_ne_zero.mpr ha.ne'
  have hb₀ := Complex.ofReal_ne_zero.mpr hb.ne'
  have hA := besselJ_nat_recurrence a n
  have hB := besselJ_nat_recurrence b n
  have hA₂ := besselJ_nat_recurrence a (n + 1)
  have hB₂ := besselJ_nat_recurrence b (n + 1)
  unfold besselJOddBoundary
  have hShift : n + 1 + 2 = n + 2 + 1 := by omega
  rw [hShift] at hA₂ hB₂
  field_simp [ha₀, hb₀]
  linear_combination
    (a : ℂ) ^ 2 * besselJ (n + 1 : ℕ) a * hB - (b : ℂ) ^ 2 * besselJ (n + 1 : ℕ) b * hA -
    (a : ℂ) * (b : ℂ) * besselJ (n + 2 : ℕ) b * hA₂ +
    (a : ℂ) * (b : ℂ) * besselJ (n + 2 : ℕ) a * hB₂

theorem besselJOddProductPrefix_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (K : ℕ) :
    (2 * ((a : ℂ) / (b : ℂ) - (b : ℂ) / (a : ℂ))) * besselJOddProductPrefix a b K =
      besselJOddBoundary a b 0 - besselJOddBoundary a b (2 * K) := by
  induction K with
  | zero => simp [besselJOddProductPrefix]
  | succ K ih =>
      rw [besselJOddProductPrefix, Finset.sum_range_succ, mul_add,
        show (∑ j ∈ Finset.range K, ((2 * j + 1 : ℕ) : ℂ) * besselJ (2 * j + 1 : ℕ) a *
          besselJ (2 * j + 1 : ℕ) b) = besselJOddProductPrefix a b K from rfl, ih, Nat.mul_succ]
      rw [← mul_assoc, ← mul_assoc, ← besselJOddBoundary_sub ha hb]
      ring_nf

theorem tendsto_besselJOddBoundary (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (besselJOddBoundary a b) atTop (𝓝 0) := by
  have hA := tendsto_besselJ_nat_atTop a ha
  have hB := tendsto_besselJ_nat_atTop b hb
  have hShift : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have h₁ := ((hA.comp hShift).const_mul (a : ℂ)).mul hB
  have h₂ := (hA.const_mul (b : ℂ)).mul (hB.comp hShift)
  change Tendsto (fun n => besselJOddBoundary a b n) atTop (𝓝 0)
  simpa only [besselJOddBoundary, zero_mul, mul_zero, sub_self, Function.comp_apply] using h₁.sub h₂

theorem tendsto_besselJOddProductPrefix {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    Tendsto (besselJOddProductPrefix a b) atTop
      (𝓝 (besselJOddBoundary a b 0 / (2 * ((a : ℂ) / (b : ℂ) - (b : ℂ) / (a : ℂ))))) := by
  let C := 2 * ((a : ℂ) / (b : ℂ) - (b : ℂ) / (a : ℂ))
  have h₂ : Tendsto (fun K : ℕ => 2 * K) atTop atTop :=
    tendsto_atTop_mono (fun K => by change K ≤ 2 * K; omega) tendsto_id
  have hC : C ≠ 0 := by
    have hA := Complex.ofReal_ne_zero.mpr ha.ne'
    have hB := Complex.ofReal_ne_zero.mpr hb.ne'
    have hDiff : (a : ℂ) ^ 2 - (b : ℂ) ^ 2 ≠ 0 := by
      rw [show (a : ℂ) ^ 2 - (b : ℂ) ^ 2 = ((a : ℂ) - (b : ℂ)) * ((a : ℂ) + (b : ℂ)) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hab)) (by exact_mod_cast (add_pos ha hb).ne')
    have hEq : C = 2 * (((a : ℂ) ^ 2 - (b : ℂ) ^ 2) / ((a : ℂ) * (b : ℂ))) := by
      dsimp only [C]
      field_simp [hA, hB]
    rw [hEq]
    exact mul_ne_zero (by norm_num) (div_ne_zero hDiff (mul_ne_zero hA hB))
  have hLim := (tendsto_besselJOddBoundary a b ha hb).comp h₂
  have hBound : Tendsto (fun K => besselJOddBoundary a b 0 - besselJOddBoundary a b (2 * K)) atTop
      (𝓝 (besselJOddBoundary a b 0)) := by
    simpa only [Function.comp_apply, sub_zero] using tendsto_const_nhds.sub hLim
  have hDiv := hBound.div_const C
  apply hDiv.congr'
  filter_upwards [] with n
  rw [← besselJOddProductPrefix_mul ha hb, mul_comm, mul_div_cancel_right₀ _ hC]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R9Disk

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Complex Filter MeasureTheory
open scoped Topology

noncomputable section

def r9J0 (x : ℝ) := besselJ 0 (x:ℂ)
theorem tendsto_besselJOddProductPrefix_disk {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    Tendsto (besselJOddProductPrefix a b) atTop
      (𝓝 (((a : ℂ) * (b : ℂ) / 4) *
        ∫ r in (0 : ℝ)..1, r9J0 (a * Real.sqrt r) * r9J0 (b * Real.sqrt r))) := by
  have h := tendsto_besselJOddProductPrefix ha hb hab
  have hJ (r : ℝ) :
      r9J0 (a * Real.sqrt r) * r9J0 (b * Real.sqrt r) =
        besselJ 0 (↑(a * Real.sqrt r) : ℂ) * besselJ 0 (↑(b * Real.sqrt r) : ℂ) := by
    rfl
  have hB : besselJDiskBoundary a b 1 = besselJOddBoundary a b 0 := by
    simp [besselJDiskBoundary, besselJOddBoundary]
    ring
  have hEq := integral_besselJ_disk_product ha hb
  rw [hB] at hEq
  simp_rw [hJ, ← hEq] at h ⊢
  have ha₀ := Complex.ofReal_ne_zero.mpr ha.ne'
  have hb₀ := Complex.ofReal_ne_zero.mpr hb.ne'
  have hD : ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) ≠ 0 := by
    rw [show (a : ℂ) ^ 2 - (b : ℂ) ^ 2 = ((a : ℂ) - (b : ℂ)) * ((a : ℂ) + (b : ℂ)) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hab)) (by exact_mod_cast (add_pos ha hb).ne')
  have hC : 2 * ((a : ℂ) / (b : ℂ) - (b : ℂ) / (a : ℂ)) =
      ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) * (2 / ((a : ℂ) * (b : ℂ))) := by
    field_simp [ha₀, hb₀]
  rw [hC] at h
  convert h using 2
  field_simp [hD, ha₀, hb₀]
  simp_rw [mul_comm (Real.sqrt _) b]
  ring

open Set
private theorem summable_besselJOddProduct_majorant {a b U : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ C : ℕ → ℝ, Summable C ∧ (∀ j, 0 ≤ C j) ∧ ∀ j x, x ∈ Icc a U →
      ‖((2 * j + 1 : ℕ) : ℂ) * besselJ (2 * j + 1 : ℕ) x * besselJ (2 * j + 1 : ℕ) b‖ ≤ C j := by
  let T := max b U / 2
  let A := Real.exp (T ^ 2)
  let C (j : ℕ) := (2 * T ^ 2) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ) * (A * A)
  have hT : 0 < T := div_pos (hb.trans_le (le_max_left _ _)) (by norm_num)
  have hInj : Function.Injective (fun j : ℕ => 2 * j + 1) := by
    intro i j h
    change 2 * i + 1 = 2 * j + 1 at h
    omega
  refine ⟨C, ((Real.summable_pow_div_factorial (2 * T ^ 2)).comp_injective hInj).mul_right _,
    fun _ => by dsimp only [C]; positivity, ?_⟩
  intro j x hx
  let n := 2 * j + 1
  have hx₀ : 0 < x := ha.trans_le hx.1
  have hJ (y : ℝ) (hy : 0 < y) (hyT : y / 2 ≤ T) :
      ‖besselJ (n : ℂ) (y : ℂ)‖ ≤ T ^ n * A / n.factorial := by
    refine (norm_besselJ_nat_le_factorial n hy).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hyT _) (Real.exp_le_exp.mpr
      (pow_le_pow_left₀ (by positivity) hyT 2)) (by positivity) (by positivity)
  have hB : ‖besselJ (n : ℂ) (b : ℂ)‖ ≤ T ^ n * A := by
    have h₀ : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
    exact (hJ b hb (div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num))).trans
      (div_le_self (by positivity) h₀)
  have hN : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  change ‖(n : ℂ) * besselJ (n : ℂ) (x : ℂ) * besselJ (n : ℂ) (b : ℂ)‖ ≤ _
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  calc
    _ ≤ (2 ^ n * (T ^ n * A / n.factorial)) * (T ^ n * A) :=
      mul_le_mul (mul_le_mul hN (hJ x hx₀ (div_le_div_of_nonneg_right (hx.2.trans (le_max_right _ _))
        (by norm_num))) (norm_nonneg _) (by positivity)) hB (norm_nonneg _) (by positivity)
    _ = C j := by dsimp only [C, n]; rw [mul_pow, pow_two T, mul_pow]; ring

theorem integral_r9J0_disk_eq_besselJOddCoefficients {g : ℝ → ℂ} (hg : Continuous g)
    {a U b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x in Icc a U, g x * (((x : ℂ) * (b : ℂ) / 4) *
      ∫ r in (0 : ℝ)..1, r9J0 (x * Real.sqrt r) * r9J0 (b * Real.sqrt r))) =
      ∑' j : ℕ, (((2 * j + 1 : ℕ) : ℂ) * besselJ (2 * j + 1 : ℕ) (b : ℂ)) *
        ∫ x in Icc a U, g x * besselJ (2 * j + 1 : ℕ) (x : ℂ) := by
  let μ := (volume : Measure ℝ).restrict (Icc a U)
  let B (j : ℕ) (x : ℝ) := ((2 * j + 1 : ℕ) : ℂ) * besselJ (2 * j + 1 : ℕ) (x : ℂ) *
    besselJ (2 * j + 1 : ℕ) (b : ℂ)
  let F (j : ℕ) (x : ℝ) := g x * B j x
  obtain ⟨C, hC, _, hB⟩ := summable_besselJOddProduct_majorant (U := U) ha hb
  have hJ (j : ℕ) : Continuous (fun x : ℝ => besselJ (2 * j + 1 : ℕ) (x : ℂ)) :=
    (continuous_besselJ_nat_argument (2 * j + 1)).comp Complex.continuous_ofReal
  have hI (j : ℕ) : Integrable (F j) μ :=
    (hg.mul (((hJ j).const_mul _).mul_const _)).continuousOn.integrableOn_compact isCompact_Icc
  have hgI : Integrable g μ := hg.continuousOn.integrableOn_compact isCompact_Icc
  have hS : Summable (fun j => ∫ x, ‖F j x‖ ∂μ) := by
    refine (hC.mul_right (∫ x, ‖g x‖ ∂μ)).of_nonneg_of_le
      (fun _ => integral_nonneg (fun _ => norm_nonneg _)) (fun j => ?_)
    rw [← integral_const_mul]
    apply integral_mono_ae (hI j).norm (hgI.norm.const_mul (C j))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    simp only [F, norm_mul, mul_comm (C j)]
    exact mul_le_mul_of_nonneg_left (hB j x hx) (norm_nonneg _)
  have hPt (x : ℝ) (hx : x ∈ Icc a U) (hx' : x ≠ b) :
      (∑' j, B j x) = ((x : ℂ) * (b : ℂ) / 4) *
        ∫ r in (0 : ℝ)..1, r9J0 (x * Real.sqrt r) * r9J0 (b * Real.sqrt r) := by
    have hX : Summable (fun j => B j x) :=
      (hC.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hB j x hx)).of_norm
    exact tendsto_nhds_unique hX.hasSum.tendsto_sum_nat
      (tendsto_besselJOddProductPrefix_disk (ha.trans_le hx.1) hb hx')
  have hAe : ∀ᵐ x ∂μ, x ≠ b := by
    have hV : ∀ᵐ x : ℝ ∂volume, x ∉ ({b} : Set ℝ) := by
      rw [ae_iff]
      simp
    exact ae_restrict_of_ae hV
  rw [show (∫ x in Icc a U, _) = ∫ x, ∑' j, F j x ∂μ by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc, hAe] with x hx hxb
    simp only [F, tsum_mul_left, hPt x hx hxb]]
  rw [← integral_tsum_of_summable_integral_norm hI hS]
  apply tsum_congr
  intro j
  have hEq (x : ℝ) : F j x =
      (((2 * j + 1 : ℕ) : ℂ) * besselJ (2 * j + 1 : ℕ) (b : ℂ)) *
        (g x * besselJ (2 * j + 1 : ℕ) (x : ℂ)) := by dsimp only [F, B]; ring
  simp_rw [hEq, integral_const_mul]
  rfl

end
end Goldbach.Dyadic2k.HighModulus
end

