import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part045


/- Source module R13Curve

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set R8Spectrum R9MS R12
open scoped MatrixGroups Topology
namespace R13

open scoped ContDiff
def pull (ε : ℤ) (A B : 𝓢(ℝ,ℂ)) (u : ℝ) :=
  A (r10Curve ε u) + (curve ε u:ℂ) * B (r10Curve ε u)

def grad (ε : ℤ) (B : 𝓢(ℝ,ℂ)) : 𝓢(ℝ,ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => x) B +
  SchwartzMap.smulLeftCLM ℂ (rate ε) (SchwartzMap.derivCLM ℝ ℂ B)

theorem pull_deriv (ε : ℤ) (A B : 𝓢(ℝ,ℂ)) :
    deriv (pull ε A B) = pull ε (grad ε B) (SchwartzMap.derivCLM ℝ ℂ A) := by
  funext u
  have hx : Function.HasTemperateGrowth (fun x : ℝ => x) := by fun_prop
  have hr : Function.HasTemperateGrowth (rate ε) := by
    unfold rate
    fun_prop
  have h := dcurve ε u
  have hA := (A.hasDerivAt (r10Curve ε u)).scomp u h.1
  have hB := (B.hasDerivAt (r10Curve ε u)).scomp u h.1
  have hd := (hA.add (h.2.ofReal_comp.mul hB)).deriv
  unfold pull grad
  refine hd.trans ?_
  rw [SchwartzMap.add_apply,SchwartzMap.smulLeftCLM_apply_apply hx,
    SchwartzMap.smulLeftCLM_apply_apply hr,curve_rate]
  simp only [SchwartzMap.derivCLM_apply,Complex.real_smul,Complex.ofReal_mul,Function.comp_apply]
  ring

theorem pull_iter (ε : ℤ) (A B : 𝓢(ℝ,ℂ)) (n : ℕ) :
    ∃ F G : 𝓢(ℝ,ℂ), iteratedDeriv n (pull ε A B) = pull ε F G := by
  induction n with
  | zero => exact ⟨A,B,by rw [iteratedDeriv_zero]⟩
  | succ n ih =>
    obtain ⟨F,G,h⟩ := ih
    rw [iteratedDeriv_succ,h,pull_deriv]
    exact ⟨_,_,rfl⟩

theorem pull_bound (ε : ℤ) (A B : 𝓢(ℝ,ℂ)) (k : ℕ) :
    ∃ C : ℝ, ∀ u : ℝ, ‖u‖^k*‖pull ε A B u‖ ≤ C := by
  refine ⟨SchwartzMap.seminorm ℝ k 0 A + SchwartzMap.seminorm ℝ k 0 B +
    SchwartzMap.seminorm ℝ (k+1) 0 B, fun u => ?_⟩
  let x := r10Curve ε u
  have h := curve_bound ε u
  calc
    _ ≤ ‖x‖^k * (‖A x‖ + (1+‖x‖)*‖B x‖) := by
      apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h.1 _) _ (norm_nonneg _) (by positivity)
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul,Complex.norm_real]
      exact mul_le_mul_of_nonneg_right h.2 (norm_nonneg _)
    _ = ‖x‖^k * ‖A x‖ + ‖x‖^k * ‖B x‖ + ‖x‖^(k+1) * ‖B x‖ := by ring
    _ ≤ _ := add_le_add (add_le_add (SchwartzMap.norm_pow_mul_le_seminorm ℝ A _ _)
      (SchwartzMap.norm_pow_mul_le_seminorm ℝ B _ _)) (SchwartzMap.norm_pow_mul_le_seminorm ℝ B _ _)

def pullSch (ε : ℤ) (A : 𝓢(ℝ,ℂ)) : 𝓢(ℝ,ℂ) where
  toFun := pull ε A 0
  smooth' := by
    have ha := A.smooth ⊤
    have he : pull ε A 0 = (A:ℝ → ℂ) ∘ r10Curve ε := by funext x; simp [pull]
    rw [he]
    have hc : ContDiff ℝ ∞ (r10Curve ε) := by unfold r10Curve; split <;> fun_prop
    exact ha.comp hc
  decay' k n := by
    obtain ⟨F,G,h⟩ := pull_iter ε A 0 n
    simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,h]
    exact pull_bound ε F G k
end R13
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R13Rapid

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set R8Spectrum R9MS R12
open scoped MatrixGroups Topology
namespace R13

theorem abel_fourier (P : 𝓢(ℂ,ℂ)) (hp : IsKuzRadial (P : ℂ → ℂ)) (ε : ℤ) :
    ∃ g : 𝓢(ℝ,ℂ), ∀ t : ℝ, r12Abel (r11SpecKernel P ε) t = 4 * g (-t/Real.pi) := by
  obtain ⟨A,hA⟩ := slice_schwartz P hp
  let F := pullSch ε A
  have he (u : ℝ) :
      kuzAbelSlice (r11SpecKernel P ε) (Real.sinh u) = F u := by
    change _ = A (r10Curve ε u) + (curve ε u:ℂ) * (0:ℂ)
    rw [mul_zero,add_zero,← hA]
    unfold kuzAbelSlice
    apply integral_congr_ae
    filter_upwards with v
    unfold r11SpecKernel r10Curve
    split
    · congr 1; linarith [Real.cosh_sq_sub_sinh_sq u]
    · rw [add_zero]
  refine ⟨𝓕 F,fun t => ?_⟩
  rw [r12Abel,SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul]
  refine congrArg (fun z : ℂ => 4*z) ?_
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [he,smul_eq_mul]
  refine congrArg (fun z => Complex.exp z * F u) ?_
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  <;> ring

theorem abel_rapid (P : 𝓢(ℂ,ℂ)) (hp : IsKuzRadial (P : ℂ → ℂ)) (ε : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, (1+|t|)^6 * ‖r12Abel (r11SpecKernel P ε) t‖ ≤ C := by
  obtain ⟨g,hg⟩ := abel_fourier P hp ε
  let B := SchwartzMap.seminorm ℝ 0 0 g
  let A := SchwartzMap.seminorm ℝ 6 0 g
  have hb : 0 ≤ B := apply_nonneg _ _
  have ha : 0 ≤ A := apply_nonneg _ _
  refine ⟨256 * B + (2*Real.pi)^6 * 4 * A, by positivity,fun t => ?_⟩
  let x := -t/Real.pi
  rw [hg,norm_mul,show ‖(4:ℂ)‖ = 4 by norm_num]
  by_cases h : |t| ≤ 1
  · have hu : (1+|t|)^6 ≤ 2^6 := pow_le_pow_left₀ (by positivity) (by linarith) _
    have hv : ‖g x‖ ≤ B := SchwartzMap.norm_le_seminorm ℝ g x
    refine le_trans (mul_le_mul hu (mul_le_mul_of_nonneg_left hv (by norm_num)) (by positivity) (by norm_num)) ?_
    exact le_trans (by norm_num; linarith : (2:ℝ)^6 * (4*B) ≤ 256*B) (le_add_of_nonneg_right (by positivity))
  have hx : (1+|t|)^6 ≤ (2*Real.pi*‖x‖)^6 := by
    apply pow_le_pow_left₀ (by positivity)
    rw [Real.norm_eq_abs,show |x| = |t|/Real.pi by unfold x; rw [abs_div,abs_neg,abs_of_pos Real.pi_pos]]
    field_simp
    linarith
  refine le_trans (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ 4*‖g x‖)) ?_
  rw [mul_pow]
  refine le_trans (le_of_eq (by ring :
    (2*Real.pi)^6*‖x‖^6*(4*‖g x‖) = (2*Real.pi)^6*4*(‖x‖^6*‖g x‖))) ?_
  exact (mul_le_mul_of_nonneg_left (SchwartzMap.norm_pow_mul_le_seminorm ℝ g 6 x)
    (by positivity : 0 ≤ (2*Real.pi)^6*4)).trans (le_add_of_nonneg_left (by positivity))

end R13
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R13Discrete

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set R8Spectrum R9MS R12
open scoped MatrixGroups Topology
namespace R13

open scoped InnerProductSpace
open UpperHalfPlane

variable {ι : Type} {N : ℕ} [NeZero N] {F : ι → ℍ → ℂ}
omit [NeZero N] in
theorem discLp (h : R8MaassGram N F) (i : ι) : MemLp (F i) 2 (levelMeasure N) := by
  apply (memLp_two_iff_integrable_sq_norm (h.cont i).aestronglyMeasurable).mpr
  have hi : Integrable (petersson 0 (F i) (F i)) (levelMeasure N) := by
    by_contra hx
    exact one_ne_zero ((h.unit i).symm.trans (integral_undef hx))
  simpa only [petersson,zpow_zero,Complex.ofReal_one,mul_one,norm_mul,Complex.norm_conj,← sq] using hi.norm

def vectors (h : R8MaassGram N F) (i : ι) := (discLp h i).toLp (F i)

omit [NeZero N] in
theorem vectorCoeff (h : R8MaassGram N F) {G : ℍ → ℂ}
    {P : Lp ℂ 2 (levelMeasure N)} (hp : (P : ℍ → ℂ) =ᵐ[levelMeasure N] G) (i : ι) :
    ⟪vectors h i,P⟫_ℂ = coeff N G (F i) := by
  rw [L2.inner_def,coeff]
  apply integral_congr_ae
  filter_upwards [hp,(discLp h i).coeFn_toLp] with w hw he
  rw [hw,vectors,he,RCLike.inner_apply]

omit [NeZero N] in
theorem discON (h : R8MaassGram N F) : Orthonormal ℂ (vectors h) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [show ⟪vectors h i,vectors h j⟫_ℂ = coeff N (F j) (F i) from vectorCoeff h (discLp h j).coeFn_toLp i]
  have he : coeff N (F j) (F i) = ∫ z, petersson (0:ℕ) (F i) (F j) z ∂levelMeasure N := by
    simp [coeff,petersson,mul_comm]
  rw [he]
  split
  · subst j; exact h.unit _
  · exact h.orth i j (by assumption)

theorem bessel_disc [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (h : R8MaassGram N F) : Bessel N Measure.count F := by
  let _ := r12_spec_level_finite N
  intro G hg A hA hb
  have hG : MemLp G 2 (levelMeasure N) := MemLp.of_bound hg.aestronglyMeasurable A (Eventually.of_forall hb)
  let P := hG.toLp _
  have he (i) := vectorCoeff h hG.coeFn_toLp i
  have hs : Summable (fun i => ‖coeff N G (F i)‖^2) :=
    ((discON h).inner_products_summable P).congr fun i => by rw [← he]
  have hi : Integrable (fun i => ‖coeff N G (F i)‖^2) Measure.count := by
    rw [integrable_count_iff]
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hs
  refine ⟨hi,?_⟩
  rw [integral_countable hi]
  simp only [Measure.real,Measure.count_singleton,ENNReal.toReal_one,one_smul,← he]
  refine ((discON h).tsum_inner_products_le P).trans ?_
  rw [← real_inner_self_eq_norm_sq P,L2.inner_def]
  have hh : (fun w => ⟪P w,P w⟫_ℝ) =ᵐ[levelMeasure N] fun w => ‖G w‖^2 := by
    filter_upwards [hG.coeFn_toLp] with w hw
    simp only [real_inner_self_eq_norm_sq,P,hw]
  rw [integral_congr_ae hh,mul_comm]
  have hj := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hG
  simpa [smul_eq_mul, Measure.real] using integral_mono hj (integrable_const (A^2))
    (show (fun w => ‖G w‖^2) ≤ (fun _ => A^2) from fun w => pow_le_pow_left₀ (norm_nonneg _) (hb w) 2)
end R13
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R13Window

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set R8Spectrum R9MS R12
open scoped MatrixGroups Topology
namespace R13

theorem narrow_sup (N : ℕ) {K : Set ℍ} (hK : IsCompact K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ T : ℝ, 0 ≤ T → ∀ z ∈ K, ∀ w,
      ‖r11SpecOrbit N (r13Narrow T) z w‖ ≤ A := by
  let k := fun v : ℝ => ((4*((1+v)⁻¹)^2 : ℝ) : ℂ)
  have he (v : ℝ) : ‖k v‖ = 4*((1+v)⁻¹)^2 := by
    rw [show k v = _ from rfl,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have hk : R12SpecDecay k := by
    refine ⟨by unfold k; fun_prop,4,by norm_num,fun v hv => ?_⟩
    rw [he]
    field_simp
    exact le_rfl
  obtain ⟨A,hA,h⟩ := r12_spec_uniform N hk hK
  refine ⟨A,hA,fun T hT z hz w => ?_⟩
  obtain ⟨hu,hv⟩ := h z hz w
  have hb : r12SpecAbs N (r13Narrow T) z w ≤ r12SpecAbs N k z w := by
    intro γ
    unfold r12SpecAbs
    rw [he]
    exact r13_narrow_bound hT (by linarith [r11_spec_D_ge (γ • w) z])
  have hs := hu.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hb hu).trans hv)

def weight (C : ℝ) (j : ℕ) := 4096*C*(1/((j:ℝ)+1)^2)

theorem window_bound {j : ℕ} {t : ℝ} (hj : ↑j ≤ |t|) (ht : |t| ≤ (j:ℝ)+1)
    {H : ℂ} {C : ℝ} (hC : 0 ≤ C) (h : (1+|t|)^6 * ‖H‖ ≤ C) (v : ℂ) :
    ‖H‖ * ‖v‖^2 ≤ weight C j * ‖r12Abel (r13Narrow ((j:ℝ)+1)) t * conj v‖^2 := by
  let x := (j:ℝ)+1
  have hx : 1 ≤ x := by unfold x; simp
  have hp : 0 < x := by linarith
  let y := ‖r12Abel (r13Narrow x) (t:ℂ)‖
  have hy : 0 ≤ y := norm_nonneg _
  have h1 : 1 ≤ 64*x^2*y := by
    refine (r13_narrow_lower hp.le ht).trans ?_
    apply mul_le_mul_of_nonneg_right _ hy
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 1+x) (by linarith : 1+x ≤ 2*x) 2]
  have h2 : x^6*‖H‖ ≤ C :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le (by unfold x; linarith : x ≤ 1+|t|) 6)
      (norm_nonneg _)).trans h
  rw [norm_mul,Complex.norm_conj,mul_pow,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  change ‖H‖ ≤ 4096*C*(1/x^2)*y^2
  apply le_of_mul_le_mul_left _ (show 0 < x^6 by positivity)
  calc
    x^6 * ‖H‖ ≤ C := h2
    _ ≤ C*(64*x^2*y)^2 := le_mul_of_one_le_right hC (one_le_pow₀ h1)
    _ = _ := by field_simp; ring
end R13
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R13Bands

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set R8Spectrum R9MS R12
open scoped MatrixGroups Topology
namespace R13

variable {ι : Type} [MeasurableSpace ι] {μ : Measure ι}

theorem bands_integrable {G : ι → ℝ} {V : ℕ → ι → ℝ} {B : ℕ → ℝ}
    (hg : Measurable G) (hn : ∀ i, 0 ≤ G i)
    (hb : Summable B) (hp : ∀ j, 0 ≤ B j)
    (hi : ∀ j, Integrable (V j) μ) (hv : ∀ j i, 0 ≤ V j i)
    (hl : ∀ j, (∫ i, V j i ∂μ) ≤ B j)
    (h : ∀ᵐ i ∂μ, ∃ j, G i ≤ V j i) :
    Integrable G μ ∧ (∫ i, G i ∂μ) ≤ ∑' j, B j := by
  let W (j : ℕ) (i : ι) := ENNReal.ofReal (V j i)
  have nn : 0 ≤ᵐ[μ] G := Eventually.of_forall hn
  have he : (∫⁻ i, ENNReal.ofReal (G i) ∂μ) ≤ ENNReal.ofReal (∑' j, B j) := by
    calc
      _ ≤ ∫⁻ i, ∑' j, W j i ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [h] with i hh
        obtain ⟨j,hj⟩ := hh
        exact (ENNReal.ofReal_le_ofReal hj).trans (le_tsum (fun l => W l i) j)
      _ ≤ _ := by
        rw [lintegral_tsum (f:=W) (fun j => (hi j).aemeasurable.ennreal_ofReal),
          ENNReal.ofReal_tsum_of_nonneg hp hb]
        apply tsum_le_tsum
        intro j
        dsimp only [W]
        rw [← ofReal_integral_eq_lintegral_ofReal (hi j) (Eventually.of_forall (hv j))]
        exact ENNReal.ofReal_le_ofReal (hl j)
  have hI : Integrable G μ :=
    ⟨hg.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal nn).mpr (he.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hI nn] at he
  exact ⟨hI,(ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hp)).mp he⟩

theorem weighted_diag {N : ℕ} {F : ι → ℍ → ℂ} {t : ι → ℝ} (hF : Measurable (Function.uncurry F))
    (ht : Measurable t) (hb : Bessel N μ F)
    (hc : ∀ T : ℝ, 0 ≤ T → ∀ z, ∀ᵐ i ∂μ,
      coeff N (r11SpecOrbit N (r13Narrow T) z) (F i) =
        r12Abel (r13Narrow T) (t i) * conj (F i z))
    (P : 𝓢(ℂ,ℂ)) (hP : IsKuzRadial (P : ℂ → ℂ)) (ε : ℤ) :
    Diagonal μ (fun i => r12Abel (r11SpecKernel P ε) (t i)) F := by
  obtain ⟨C,hC,h⟩ := abel_rapid P hP ε
  intro K hK
  obtain ⟨A,hA,ha⟩ := narrow_sup N hK
  let L := A^2 * (levelMeasure N).real univ
  have hL : 0 ≤ L := by unfold L; positivity
  let B := fun j => weight C j * L
  have hs : Summable B := by
    have hs := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide))
    simpa only [B,weight,Nat.cast_add,Nat.cast_one] using (hs.mul_left (4096*C)).mul_right L
  have hw (j) : 0 ≤ weight C j := by unfold weight; positivity
  refine ⟨∑' j, B j,fun z hz => ?_⟩
  let G := fun j : ℕ => r11SpecOrbit N (r13Narrow ((j:ℝ)+1)) z
  have hh (j : ℕ) := hb (G j) (r12_spec_meas N (r13_narrow_decay (by positivity)) z)
    A hA (ha _ (by positivity) z hz)
  let V := fun j i => weight C j * ‖coeff N (G j) (F i)‖^2
  have hm : Measurable (fun i => F i z) := hF.comp (measurable_id.prodMk measurable_const)
  have hm' := (abel_meas (r11_kcont P ε)).comp (Complex.continuous_ofReal.measurable.comp ht)
  refine bands_integrable (V:=V) (hm'.norm.mul (hm.norm.pow_const 2)) (fun _ => by positivity)
    hs (fun j => mul_nonneg (hw j) hL) (fun j => (hh j).1.const_mul _)
    (fun j i => mul_nonneg (hw j) (sq_nonneg _)) (fun j => ?_) ?_
  · unfold V
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hh j).2 (hw j)
  · filter_upwards [ae_all_iff.mpr (fun j : ℕ => hc ((j:ℝ)+1) (by positivity) z)] with i hi
    refine ⟨⌊|t i|⌋₊,?_⟩
    unfold V G
    rw [hi]
    exact window_bound (Nat.floor_le (abs_nonneg _)) (Nat.lt_floor_add_one _).le hC (h (t i)) _
end R13
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R13Compact

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set R8Spectrum R9MS R12
open scoped MatrixGroups Topology
namespace R13

variable {N : ℕ} [NeZero N]

theorem eq_compact {f g : ℍ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfΓ : ∀ (γ : Gamma0Perm N) z, f (γ • z) = f z)
    (hgΓ : ∀ (γ : Gamma0Perm N) z, g (γ • z) = g z)
    (h : ∀ S : Set ℍ, IsCompact S → ∫ w in S, f w ∂levelMeasure N =
      ∫ w in S, g w ∂levelMeasure N) : f = g := by
  let _ := r12_spec_level_finite N
  have hi : LocallyIntegrable (fun w => f w-g w) (levelMeasure N) := (hf.sub hg).locallyIntegrable
  have hh : (fun w => f w-g w) =ᵐ[levelMeasure N] 0 := by
    apply ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero' hi
    intro S hS
    rw [integral_sub (hf.continuousOn.integrableOn_compact hS)
      (hg.continuousOn.integrableOn_compact hS),h S hS,sub_self]
  exact R13Mass.automorphic_continuous_eq_of_restrict_ae N hf hg hfΓ hgΓ
    (hh.mono fun w hw => sub_eq_zero.mp hw)

theorem add_compact {f g : ℍ → ℂ} (hf : Continuous f) (hg : Continuous g)
    {S : Set ℍ} (hS : IsCompact S) :
    (∫ w in S, f w + g w ∂levelMeasure N) = (∫ w in S, f w ∂levelMeasure N) +
      ∫ w in S, g w ∂levelMeasure N := by
  let _ := r12_spec_level_finite N
  exact integral_add (hf.continuousOn.integrableOn_compact hS)
    (hg.continuousOn.integrableOn_compact hS)

variable {r s : ℕ} {ε : ℤ} (D : R9System r s ε) (k : ℝ → ℂ)
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) : Fintype p₀.E := p₀.fE

def Resolution (N : ℕ) {I E Ω : Type} [MeasurableSpace Ω]
    (f : I → ℍ → ℂ) (g : E → ℍ → ℂ) (F : Ω → ℍ → ℂ) (ν : Measure Ω) : Prop :=
  let _ : MeasurableSpace I := ⊤
  let _ : MeasurableSpace E := ⊤
  ∀ G : ℍ → ℂ, Measurable G → (∃ C : ℝ, ∀ z, ‖G z‖ ≤ C) →
    ∀ S : Set ℍ, IsCompact S →
      (∫ w in S, G w ∂levelMeasure N) =
        (∫ w in S, ((∫ v, G v ∂levelMeasure N) / ((levelMeasure N).real univ : ℂ)) ∂levelMeasure N)
        + contribution N Measure.count f G S + contribution N Measure.count g G S +
          contribution N ν F G S

def Coefficients : Prop :=
  let _ := D.mΩ
  let T := r11SpecOrbit (r*s) k
  (∃ c : ℂ, ∀ z, (∫ w, T z w ∂levelMeasure (r*s)) = c) ∧
  (∀ z i, coeff (r*s) (T z) (D.e.d.f i) = hO D k i * conj (D.e.d.f i z)) ∧
  (∀ z i, coeff (r*s) (T z) (D.e.d.g i) = hE D k i * conj (D.e.d.g i z)) ∧
  (∀ z, ∀ᵐ i ∂D.p.ν, coeff (r*s) (T z) (D.w.F i) = hC D k i * conj (D.w.F i z))

def Mass : Prop :=
  let _ := D.mΩ
  let _ : MeasurableSpace D.p.I := ⊤
  Diagonal Measure.count (hO D k) D.e.d.f ∧ Diagonal D.p.ν (hC D k) D.w.F

end R13
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R13CompactSum

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set R8Spectrum R9MS R12
open scoped MatrixGroups Topology
namespace R13

variable {N : ℕ} [NeZero N]

theorem compact_sum {f g h l : ℍ → ℂ} {c : ℂ}
    (cf : Continuous f) (cg : Continuous g) (ch : Continuous h) (cl : Continuous l)
    (fi : ∀ (γ : Gamma0Perm N) w, f (γ • w) = f w)
    (gi : ∀ (γ : Gamma0Perm N) w, g (γ • w) = g w)
    (hi : ∀ (γ : Gamma0Perm N) w, h (γ • w) = h w)
    (li : ∀ (γ : Gamma0Perm N) w, l (γ • w) = l w)
    (hs : ∀ S : Set ℍ, IsCompact S →
      (∫ w in S, f w ∂levelMeasure N) =
        (∫ _ in S, c ∂levelMeasure N) + (∫ w in S, g w ∂levelMeasure N) +
        (∫ w in S, h w ∂levelMeasure N) + (∫ w in S, l w ∂levelMeasure N)) :
    ∀ w, f w = c + g w + h w + l w := by
  have cb : Continuous (fun _ : ℍ => c) := continuous_const
  have hEq := eq_compact cf (((cb.add cg).add ch).add cl) fi
    (fun γ w => by simp only [Pi.add_apply,gi,hi,li]) (by
      intro S hS
      let _ := r12_spec_level_finite N
      have i0 := cb.continuousOn.integrableOn_compact (μ:=levelMeasure N) hS
      have i1 := cg.continuousOn.integrableOn_compact (μ:=levelMeasure N) hS
      have i2 := ch.continuousOn.integrableOn_compact (μ:=levelMeasure N) hS
      have i3 := cl.continuousOn.integrableOn_compact (μ:=levelMeasure N) hS
      rw [integral_add' ((i0.add i1).add i2) i3,integral_add' (i0.add i1) i2,integral_add' i0 i1]
      exact hs S hS)
  exact congrFun hEq
end R13
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R13Restore

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set R8Spectrum R9MS R12
open scoped MatrixGroups Topology
namespace R13

variable {r s : ℕ} [NeZero (r*s)] {ε : ℤ} (D : R9System r s ε)
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) : Fintype p₀.E := p₀.fE

def Complete : Prop :=
  let _ := D.mΩ
  Resolution (r*s) D.e.d.f D.e.d.g D.w.F D.p.ν

theorem right_cont {T : ℍ → ℍ → ℂ} (h : Continuous (fun p : ℍ × ℍ => T p.1 p.2))
    (z : ℍ) : Continuous (T z) := by
  have H := h.comp ((continuous_const (y:=z) (X:=ℍ)).prodMk (continuous_id (X:=ℍ)))
  exact H

set_option maxHeartbeats 330000 in
theorem restore (P : 𝓢(ℂ,ℂ))
    (hp : let _ := D.mΩ; D.w.PairInput PhysicalPair)
    (h : Complete D) (hh : Mass D (r11SpecKernel P ε))
    (ht : Coefficients D (r11SpecKernel P ε)) :
    Pretrace D (r11SpecKernel P ε) := by
  let k := r11SpecKernel P ε
  let _ := D.mΩ
  let _ : MeasurableSpace D.p.I := ⊤
  let _ : MeasurableSpace D.p.E := ⊤
  let _ : DiscreteMeasurableSpace D.p.I := ⟨fun _ => trivial⟩
  let _ : DiscreteMeasurableSpace D.p.E := ⟨fun _ => trivial⟩
  let _ := D.p.countableI
  let _ := D.w.q.sfinite
  have hG : D.w.PairInput GreenPair := fun a b => PhysicalPair.greenPair (hp a b)
  let inc := D.w.incoming (D.w.family hG)
  have hf : Measurable (Function.uncurry D.w.F) := inc.joint
  have hc : Measurable (hC D k) :=
    (abel_meas (r11_kcont P ε)).comp (Complex.continuous_ofReal.measurable.comp D.p.mu)
  have ho := measurable_of_countable (hO D k)
  have he := measurable_of_countable (hE D k)
  have hfO := count_meas D.e.d.ordGram.cont
  have hfE := count_meas D.e.d.excGram.cont
  obtain ⟨h₁,h₂⟩ := hh
  obtain ⟨⟨c,hc'⟩,ao,ae,ac⟩ := ht
  have h₃ := finite_diag (hE D k) D.e.d.excGram.cont
  let b := c / ((levelMeasure (r*s)).real univ : ℂ)
  refine ⟨h₁,h₂,b,fun z => ?_⟩
  have hL : Continuous (r11SpecOrbit (r*s) k z) :=
    right_cont (T:=r11SpecOrbit (r*s) k) (r11_spec_orbit_continuous (r*s) P ε) z
  have co := normal_right h₁ ho hfO D.e.d.ordGram.cont z
  have ce := normal_right h₃ he hfE D.e.d.excGram.cont z
  have hcont : ∀ i, Continuous (D.w.F i) := inc.cont
  have cc := normal_right h₂ hc hf hcont z

  have hinv : ∀ i, ∀ γ : Gamma0Perm (r*s), ∀ w, D.w.F i (γ • w) = D.w.F i w := by
    intro i γ w
    obtain ⟨a,rfl⟩ := gamma0PermHom_surjective _ γ
    exact inc.inv i a.val a.property w
  refine compact_sum (N:=r*s) (c:=b) hL co ce cc (orbit_invariant _ _ _)
    (block_inv D.e.d.ordGram.inv _ _ z) (block_inv D.e.d.excGram.inv _ _ z)
    (block_inv hinv _ _ z) ?_
  · intro S hS
    obtain ⟨A,_,hA⟩ := r12_spec_sup (r*s) (r12_spec_decay P ε)
      (isCompact_singleton (x:=z))
    have hs := h (r11SpecOrbit (r*s) k z) hL.measurable ⟨A,hA z (by simp)⟩ S hS
    have ho' := block_integral (h₁.normal ho hfO) ho hfO z (Eventually.of_forall (ao z)) hS
    have he' := block_integral (h₃.normal he hfE) he hfE z (Eventually.of_forall (ae z)) hS
    have hc'' := block_integral (h₂.normal hc hf) hc hf z (ac z) hS
    rw [ho',he',hc'']
    unfold k at hs
    rw [hc'] at hs
    exact hs
end R13
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R13FromWeak

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson
noncomputable section

open Set R8Spectrum R9MS R12
open scoped MatrixGroups Topology
namespace R13

variable {r s : ℕ} [NeZero (r*s)] {ε : ℤ} (D : R9System r s ε)
theorem mass_of_coefficients
    (hp : let _ := D.mΩ; D.w.PairInput PhysicalPair)
    (ht : ∀ k, R12SpecDecay k → Coefficients D k)
    (P : 𝓢(ℂ,ℂ)) (hP : IsKuzRadial (P : ℂ → ℂ)) :
    Mass D (r11SpecKernel P ε) := by
  let _ := D.mΩ
  let _ : MeasurableSpace D.p.I := ⊤
  let _ : DiscreteMeasurableSpace D.p.I := ⟨fun _ => trivial⟩
  let _ := D.p.countableI
  have hG : D.w.PairInput GreenPair := fun a b => PhysicalPair.greenPair (hp a b)
  have hf : Measurable (Function.uncurry D.w.F) := (D.w.incoming (D.w.family hG)).joint
  constructor
  · refine weighted_diag (t:=fun i => D.p.u (D.p.ord i))
      (count_meas D.e.d.ordGram.cont) (measurable_of_countable _)
      (bessel_disc D.e.d.ordGram) ?_ P hP ε
    intro T hT z
    exact Eventually.of_forall ((ht _ (r13_narrow_decay hT)).2.1 z)
  · refine weighted_diag hf D.p.mu (bessel_cont D hp) ?_ P hP ε
    intro T hT z
    exact (ht _ (r13_narrow_decay hT)).2.2.2 z

def Inputs : Prop :=
  ∀ r s : ℕ, ∀ hr : Odd r, ∀ hs : Odd s, r.Coprime s → ∀ [NeZero (r*s)], ∃ M : R12Ortho.Maass r s,
    ∀ ε : ℤ, ∀ he : |ε| = 1, let D := M.system hr hs he
    Complete D ∧ ∀ k, R12SpecDecay k → Coefficients D k

theorem Inputs.kernel (h : Inputs) : R12.Inputs := by
  intro r s hr hs hc h0
  obtain ⟨M,hM⟩ := h r s hr hs hc
  refine ⟨M,fun ε he P hP => ?_⟩
  obtain ⟨hh,ht⟩ := hM ε he
  exact restore _ P (M.pair hr hs he) hh
    (mass_of_coefficients _ (M.pair hr hs he) ht P hP) (ht _ (r12_spec_decay P ε))

end R13

theorem frozen_of_resolution (hl : R13Transfer) (ht : R13.Inputs) : Frozen :=
  frozen_of_kernel hl ht.kernel
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R12SpecUnfold

-/
section
namespace Goldbach.Dyadic2k.HighModulus
open Set Complex MeasureTheory Filter
open scoped SchwartzMap UpperHalfPlane MatrixGroups Topology ENNReal
open BilateralLocal.Petersson R10Petersson
noncomputable section

theorem r12_spec_orbit_symm (N : ℕ) (k : ℝ → ℂ) (z w : ℍ) :
    r11SpecOrbit N k z w = r11SpecOrbit N k w z := by
  let F (γ : Gamma0Perm N) := k ((r11SpecD (γ • w) z-1)/2)
  change (∑' γ, F γ) = _
  rw [← (Equiv.inv (Gamma0Perm N)).tsum_eq F]
  unfold r11SpecOrbit
  apply tsum_congr
  intro γ
  have he : r11SpecD (γ⁻¹ • w) z = r11SpecD w (γ • z) := by
    have h := cuspRadialArgument_modular_invariant γ.val (γ.val⁻¹ • w) z
    rw [smul_inv_smul] at h
    exact h.symm
  change k ((r11SpecD (γ⁻¹ • w) z-1)/2) = _
  rw [he,r11SpecD,cuspRadialArgument_symm]

theorem r12_spec_orbit_invariant {N : ℕ} (k : ℝ → ℂ) (z w : ℍ) (g h : Gamma0Perm N) :
    r11SpecOrbit N k (g • z) (h • w) = r11SpecOrbit N k z w := by
  have H (z w : ℍ) (a : Gamma0Perm N) :
      r11SpecOrbit N k z (a • w) = r11SpecOrbit N k z w := by
    let F (γ : Gamma0Perm N) := k ((r11SpecD (γ • w) z-1)/2)
    change _ = ∑' γ, F γ
    rw [← (Equiv.mulRight a).tsum_eq F]
    apply tsum_congr
    intro γ
    change _ = k ((r11SpecD ((γ*a) • w) z-1)/2)
    rw [mul_smul]
    rfl
  rw [H,r12_spec_orbit_symm,H,r12_spec_orbit_symm]

theorem r12_spec_unfold (N : ℕ) {k : ℝ → ℂ} (hk : R12SpecDecay k)
    (z : ℍ) {F : ℍ → ℂ} (hm : Measurable F) (hi : Integrable F (levelMeasure N))
    (ha : ∀ (γ : Gamma0Perm N) w, F (γ • w) = F w) :
    let f (w : ℍ) := k ((r11SpecD w z-1)/2) * F w
    Integrable f ∧ Integrable (fun w => r11SpecOrbit N k z w * F w) (levelMeasure N) ∧
      (∫ w, r11SpecOrbit N k z w * F w ∂levelMeasure N) = ∫ w : ℍ, f w := by
  let f (w : ℍ) := k ((r11SpecD w z-1)/2) * F w
  have hf : Measurable f := by
    have hc := r11_spec_D_cont.comp (continuous_id.prodMk (continuous_const (y:=z)))
    simp only [Function.comp_def,id_eq] at hc
    exact (hk.1.comp ((hc.sub continuous_const).div_const 2).measurable).mul hm
  let G (γ : Gamma0Perm N) (w : ℍ) := f (γ • w)
  have hG (γ : Gamma0Perm N) : Measurable (G γ) :=
    hf.comp (continuous_const_smul γ.val).measurable
  let μ := levelMeasure N
  obtain ⟨C,hC,h⟩ := r12_spec_uniform N hk (isCompact_singleton (x:=z))
  have hB (w : ℍ) : (∑' γ, ‖G γ w‖ₑ) ≤ ENNReal.ofReal (C*‖F w‖) := by
    have hb := h z (mem_singleton _) w
    have he (γ : Gamma0Perm N) :
        ‖G γ w‖ₑ = ENNReal.ofReal (r12SpecAbs N k z w γ * ‖F w‖) := by
      rw [← ofReal_norm]
      unfold G f
      rw [ha,norm_mul]
      rfl
    simp_rw [he]
    have hnn (γ) : 0 ≤ r12SpecAbs N k z w γ * ‖F w‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn (hb.1.mul_right ‖F w‖),tsum_mul_right]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hb.2 (norm_nonneg _))
  have hfin : (∑' γ, ∫⁻ w, ‖G γ w‖ₑ ∂μ) < ∞ := by
    rw [← lintegral_tsum (fun γ => (hG γ).eNorm.aemeasurable)]
    exact (lintegral_mono hB).trans_lt
      ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun w => mul_nonneg hC (norm_nonneg (F w)))).mp
      (hi.norm.const_mul C).hasFiniteIntegral)
  have hi' : Integrable f := by
    refine ⟨hf.aestronglyMeasurable,?_⟩
    unfold HasFiniteIntegral
    rw [(gamma0_isFundamentalDomain N).lintegral_eq_tsum'' (fun w => ‖f w‖ₑ)]
    exact hfin
  have he (w : ℍ) : r11SpecOrbit N k z w * F w = ∑' γ, G γ w := by
    unfold r11SpecOrbit
    rw [← tsum_mul_right]
    apply tsum_congr
    intro γ
    unfold G f
    rw [ha]
    rfl
  refine ⟨hi',?_,?_⟩
  · simp_rw [he]
    exact integrable_tsum_of_finite_sum_eNorm (fun γ => (hG γ).aestronglyMeasurable) hfin
  · change _ = ∫ w, f w
    simp_rw [he]
    rw [integral_tsum (fun γ => (hG γ).aestronglyMeasurable) hfin.ne,
      (gamma0_isFundamentalDomain N).integral_eq_tsum'' f hi']
    rfl

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R13SpecDiskChart

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Spec
open R9MS

open Complex Set
open scoped UpperHalfPlane

noncomputable section

def cuspUnitDisk : Set ℂ := {w | ‖w‖ < 1}

theorem isOpen_cuspUnitDisk : IsOpen cuspUnitDisk := isOpen_lt continuous_norm continuous_const

def cuspDiskChart (z : ℍ) (w : ℂ) : ℂ :=
  (z.re : ℂ) + (z.im : ℂ) * (I * ((1 + w) / (1 - w)))

theorem cuspDiskChart_denom_ne_zero {w : ℂ} (hw : w ∈ cuspUnitDisk) : 1 - w ≠ 0 := by
  intro h
  have hw' : ‖w‖ < 1 := hw
  rw [← sub_eq_zero.mp h, norm_one] at hw'
  exact (lt_irrefl _ hw')

theorem cuspUnitDisk_normSq_lt_one {w : ℂ} (hw : w ∈ cuspUnitDisk) : normSq w < 1 := by
  rw [Complex.normSq_eq_norm_sq]
  have hw' : ‖w‖ < 1 := hw
  nlinarith [mul_le_mul_of_nonneg_left hw'.le (norm_nonneg w)]

theorem cuspDiskChart_im (z : ℍ) (w : ℂ) :
    (cuspDiskChart z w).im = z.im * (1 - normSq w) / normSq (1 - w) := by
  unfold cuspDiskChart
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, add_zero]
  rw [Complex.div_re]
  simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im,
    Complex.one_im, Complex.sub_im, zero_add, zero_sub, Complex.normSq_apply]
  ring

theorem cuspDiskChart_maps (z : ℍ) : MapsTo (cuspDiskChart z) cuspUnitDisk {w | 0 < w.im} := by
  intro w hw
  change 0 < (cuspDiskChart z w).im
  rw [cuspDiskChart_im]
  exact div_pos (mul_pos z.im_pos (sub_pos.mpr (cuspUnitDisk_normSq_lt_one hw)))
    (Complex.normSq_pos.mpr (cuspDiskChart_denom_ne_zero hw))

theorem cuspDiskChart_center (z : ℍ) : cuspDiskChart z 0 = (z : ℂ) := by
  apply Complex.ext <;> simp [cuspDiskChart, Complex.mul_re, Complex.mul_im]

theorem cuspDiskChart_analytic (z : ℍ) : AnalyticOnNhd ℂ (cuspDiskChart z) cuspUnitDisk := by
  intro w hw
  have hN : AnalyticAt ℂ (fun w : ℂ => 1 + w) w := analyticAt_const.add analyticAt_id
  have hD : AnalyticAt ℂ (fun w : ℂ => 1 - w) w := analyticAt_const.sub analyticAt_id
  exact analyticAt_const.add (analyticAt_const.mul (analyticAt_const.mul
    (hN.div hD (cuspDiskChart_denom_ne_zero hw))))

theorem cuspDiskChart_hasDerivAt (z : ℍ) {w : ℂ} (hw : w ∈ cuspUnitDisk) :
    HasDerivAt (cuspDiskChart z) ((z.im : ℂ) * I * 2 / (1 - w) ^ 2) w := by
  have h := ((hasDerivAt_id w).const_add 1).div ((hasDerivAt_id w).const_sub 1)
    (cuspDiskChart_denom_ne_zero hw)
  have h' := ((h.const_mul I).const_mul (z.im : ℂ)).const_add (z.re : ℂ)
  convert h' using 1
  · rfl
  · simp only [id_eq]
    rw [show (1 : ℂ) * (1 - w) - (1 + w) * -1 = 2 by ring]
    ring

theorem cuspDiskChart_conformal (z : ℍ) {w : ℂ} (hw : w ∈ cuspUnitDisk) :
    ((1 - normSq w) ^ 2 / 4) * normSq (deriv (cuspDiskChart z) w) = (cuspDiskChart z w).im ^ 2 := by
  rw [(cuspDiskChart_hasDerivAt z hw).deriv, cuspDiskChart_im,
    map_div₀, map_mul, map_mul, map_pow, Complex.normSq_I]
  have hNum : normSq (z.im : ℂ) = z.im ^ 2 := by simp [Complex.normSq_apply, pow_two]
  have hTwo : normSq (2 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
  rw [hNum, hTwo]
  have hD := (Complex.normSq_pos.mpr (cuspDiskChart_denom_ne_zero hw)).ne'
  field_simp [hD]

  
theorem cuspDiskChart_laplacian (F : ℍ → ℂ)
    (hF : ContDiffOn ℝ 2 (F ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im})
    (z : ℍ) {w : ℂ} (hw : w ∈ cuspUnitDisk) :
    (-((1 - normSq w) ^ 2 / 4) : ℝ) •
        complexPlaneSecondTrace ((F ∘ UpperHalfPlane.ofComplex) ∘ cuspDiskChart z) w =
      cuspPositiveLaplacianAt F ⟨cuspDiskChart z w, cuspDiskChart_maps z hw⟩ := by
  have hU : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  rw [complexPlaneSecondTrace_comp_analytic hU isOpen_cuspUnitDisk hF
    (cuspDiskChart_analytic z) (cuspDiskChart_maps z) hw, ← mul_smul, neg_mul, cuspDiskChart_conformal z hw]
  rfl

end
end Goldbach.Dyadic2k.HighModulus.R13Spec
end

/- Source module R13SpecDiskChartGeometry

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Spec
open R9MS

open Complex Set
open scoped UpperHalfPlane

noncomputable section

private def diskChartNormalized (z : ℍ) (Z : ℂ) : ℂ :=
  (Z - (z.re : ℂ)) / ((z.im : ℂ) * I)

private def diskChartInverse (z : ℍ) (Z : ℂ) : ℂ :=
  (diskChartNormalized z Z - 1) / (diskChartNormalized z Z + 1)

private theorem diskChartNormalize_chart (z : ℍ) (w : ℂ) :
    diskChartNormalized z (cuspDiskChart z w) = (1 + w) / (1 - w) := by
  unfold cuspDiskChart diskChartNormalized
  rw [add_sub_cancel_left, ← mul_assoc, mul_div_cancel_left₀ _
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr z.im_pos.ne') Complex.I_ne_zero)]

private theorem diskChartInverse_chart (z : ℍ) {w : ℂ} (hw : w ∈ cuspUnitDisk) :
    diskChartInverse z (cuspDiskChart z w) = w := by
  unfold diskChartInverse
  rw [diskChartNormalize_chart]
  have hW := cuspDiskChart_denom_ne_zero hw
  have hSum : (1 + w) / (1 - w) + 1 = 2 / (1 - w) := by field_simp [hW]; ring
  have hDiff : (1 + w) / (1 - w) - 1 = 2 * w / (1 - w) := by field_simp [hW]; ring
  rw [hSum, hDiff]
  field_simp [hW]

theorem cuspDiskChart_injOn (z : ℍ) : InjOn (cuspDiskChart z) cuspUnitDisk := by
  intro w hw v hv h
  simpa only [diskChartInverse_chart z hw, diskChartInverse_chart z hv] using congrArg (diskChartInverse z) h

private theorem diskChartNormalized_re (z : ℍ) (Z : ℂ) : (diskChartNormalized z Z).re = Z.im / z.im := by
  unfold diskChartNormalized
  rw [Complex.div_re, map_mul, Complex.normSq_I]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re, Complex.sub_im, mul_zero, sub_zero, mul_one, add_zero, Complex.normSq_apply]
  field_simp [z.im_pos.ne']
  simp

private theorem diskChartInverse_mem (z : ℍ) {Z : ℂ} (hZ : 0 < Z.im) : diskChartInverse z Z ∈ cuspUnitDisk := by
  let ζ := diskChartNormalized z Z
  have hPos : 0 < ζ.re := by rw [diskChartNormalized_re]; exact div_pos hZ z.im_pos
  have hNorm : normSq (ζ - 1) < normSq (ζ + 1) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.one_re,
      Complex.sub_im, Complex.add_im, Complex.one_im, sub_zero, add_zero]
    nlinarith
  have hDen := (normSq_nonneg (ζ - 1)).trans_lt hNorm
  have h : normSq (diskChartInverse z Z) < 1 := by
    change normSq ((ζ - 1) / (ζ + 1)) < 1
    rw [map_div₀]
    exact (div_lt_one hDen).mpr hNorm
  change ‖diskChartInverse z Z‖ < 1
  rw [Complex.normSq_eq_norm_sq] at h
  by_contra! h'
  nlinarith

private theorem diskChart_chartInverse (z : ℍ) {Z : ℂ} (hZ : 0 < Z.im) :
    cuspDiskChart z (diskChartInverse z Z) = Z := by
  let ζ := diskChartNormalized z Z
  have hPos : 0 < ζ.re := by rw [diskChartNormalized_re]; exact div_pos hZ z.im_pos
  have hDen : ζ + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have hA : 1 + (ζ - 1) / (ζ + 1) = 2 * ζ / (ζ + 1) := by field_simp [hDen]; ring
  have hB : 1 - (ζ - 1) / (ζ + 1) = 2 / (ζ + 1) := by field_simp [hDen]; ring
  change (z.re : ℂ) + (z.im : ℂ) * (I * ((1 + (ζ - 1) / (ζ + 1)) / (1 - (ζ - 1) / (ζ + 1)))) = Z
  rw [hA, hB, show (2 * ζ / (ζ + 1)) / (2 / (ζ + 1)) = ζ by field_simp [hDen]]
  have hDen' : ((z.im : ℂ) * I) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr z.im_pos.ne') Complex.I_ne_zero
  dsimp only [ζ, diskChartNormalized]
  field_simp [hDen', Complex.ofReal_ne_zero.mpr z.im_pos.ne', Complex.I_ne_zero]
  ring

theorem cuspDiskChart_image (z : ℍ) : cuspDiskChart z '' cuspUnitDisk = {Z | 0 < Z.im} := by
  apply Subset.antisymm
  · rintro Z ⟨w, hw, rfl⟩
    exact cuspDiskChart_maps z hw
  · intro Z hZ
    exact ⟨diskChartInverse z Z, diskChartInverse_mem z hZ, diskChart_chartInverse z hZ⟩

theorem cuspDiskChart_radialArgument (z : ℍ) {w : ℂ} (hw : w ∈ cuspUnitDisk) :
    let Z : ℍ := ⟨cuspDiskChart z w, cuspDiskChart_maps z hw⟩
    cuspRadialArgument z.re z.im Z.re Z.im = (1 + normSq w) / (1 - normSq w) := by
  let Z : ℍ := ⟨cuspDiskChart z w, cuspDiskChart_maps z hw⟩
  change cuspRadialArgument z.re z.im Z.re Z.im = _
  rw [cuspRadialArgument_eq_normSq]
  have hW := cuspDiskChart_denom_ne_zero hw
  have hDiff : (z : ℂ) - (Z : ℂ) = -((z.im : ℂ) * I * (2 * w) / (1 - w)) := by
    change (z : ℂ) - cuspDiskChart z w = _
    have hz : (z : ℂ) = (z.re : ℂ) + (z.im : ℂ) * I := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    rw [hz, cuspDiskChart]
    field_simp [hW]
    ring
  rw [hDiff, Complex.normSq_neg, map_div₀, map_mul, map_mul, map_mul, Complex.normSq_I]
  have hTwo : normSq (2 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
  have hIm : Z.im = z.im * (1 - normSq w) / normSq (1 - w) := cuspDiskChart_im z w
  rw [hTwo, hIm, Complex.normSq_ofReal]
  have hD := (Complex.normSq_pos.mpr hW).ne'
  have hP := (sub_pos.mpr (cuspUnitDisk_normSq_lt_one hw)).ne'
  field_simp [hD, hP, z.im_pos.ne']
  ring

end
end Goldbach.Dyadic2k.HighModulus.R13Spec
end

/- Source module R13SpecDiskMeasure

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Spec
open R9MS

open Complex MeasureTheory Set
open scoped UpperHalfPlane ENNReal NNReal

noncomputable section

private theorem upperHalfPlane_image_coe : Set.range (UpperHalfPlane.coe : ℍ → ℂ) = {z | 0 < z.im} := by
  ext z
  exact ⟨fun ⟨w, h⟩ => h ▸ w.im_pos, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩

theorem upperHalfPlane_integral_complexDensity (F : ℍ → ℂ) :
    (∫ z : ℍ, F z) = ∫ Z in {Z : ℂ | 0 < Z.im}, (Z.im ^ 2)⁻¹ • F (UpperHalfPlane.ofComplex Z) := by
  let D (z : ℍ) : ℝ≥0 := (1 / ⟨z.im, z.im_pos.le⟩) ^ 2
  have hCast (z : ℍ) : (D z : ℝ) = (z.im ^ 2)⁻¹ := by
    change (1 / z.im) ^ 2 = (z.im ^ 2)⁻¹
    rw [one_div, inv_pow]
  have hD : Measurable D := by
    have hR : Continuous (fun z : ℍ => (z.im ^ 2)⁻¹) :=
      (UpperHalfPlane.continuous_im.pow 2).inv₀ (fun z => pow_ne_zero _ z.im_pos.ne')
    have hC : Continuous (fun z => (D z : ℝ)) := by simpa only [hCast] using hR
    exact (hC.subtype_mk (fun z => (D z).property)).measurable
  rw [UpperHalfPlane.volume_def]
  change (∫ z : ℍ, F z ∂((volume : Measure ℂ).comap UpperHalfPlane.coe).withDensity
    (fun z => (D z : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul hD]
  have hMP : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      ((volume : Measure ℂ).restrict (Set.range UpperHalfPlane.coe)) :=
    ⟨UpperHalfPlane.measurable_coe, by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩
  let G (Z : ℂ) := (Z.im ^ 2)⁻¹ • F (UpperHalfPlane.ofComplex Z)
  rw [← upperHalfPlane_image_coe, ← hMP.integral_comp UpperHalfPlane.measurableEmbedding_coe G]
  apply integral_congr_ae
  filter_upwards with z
  change (D z : ℝ) • F z = G (z : ℂ)
  rw [hCast]
  simp [G, UpperHalfPlane.ofComplex_apply_of_im_pos z.im_pos]

private def cuspDiskChart_fderiv (z : ℍ) (w : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.toSpanSingleton ℂ ((z.im : ℂ) * I * 2 / (1 - w) ^ 2)).restrictScalars ℝ

private theorem cuspDiskChart_hasFDerivAt (z : ℍ) {w : ℂ} (hw : w ∈ cuspUnitDisk) :
    HasFDerivAt (cuspDiskChart z) (cuspDiskChart_fderiv z w) w :=
  (cuspDiskChart_hasDerivAt z hw).hasFDerivAt.restrictScalars ℝ

private theorem cuspDiskChart_det (z : ℍ) {w : ℂ} (hw : w ∈ cuspUnitDisk) :
    (cuspDiskChart_fderiv z w).det = normSq (deriv (cuspDiskChart z) w) := by
  rw [(cuspDiskChart_hasDerivAt z hw).deriv]
  simp [cuspDiskChart_fderiv, ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq]

 
 
theorem cuspDiskChart_integral (z : ℍ) (F : ℍ → ℂ) :
    (∫ Z : ℍ, F Z) = ∫ w in cuspUnitDisk,
      (4 / (1 - normSq w) ^ 2 : ℝ) • F (UpperHalfPlane.ofComplex (cuspDiskChart z w)) := by
  rw [upperHalfPlane_integral_complexDensity, ← cuspDiskChart_image z]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume isOpen_cuspUnitDisk.measurableSet
    (fun w hw => (cuspDiskChart_hasFDerivAt z hw).hasFDerivWithinAt) (cuspDiskChart_injOn z)]
  apply setIntegral_congr_fun isOpen_cuspUnitDisk.measurableSet
  intro w hw
  have hy : 0 < (cuspDiskChart z w).im := cuspDiskChart_maps z hw
  have hN := (sub_pos.mpr (cuspUnitDisk_normSq_lt_one hw)).ne'
  dsimp only
  rw [cuspDiskChart_det z hw, abs_of_nonneg (normSq_nonneg _), smul_smul]
  congr 1
  have h := cuspDiskChart_conformal z hw
  field_simp [hy.ne', hN] at h ⊢
  nlinarith

end
end Goldbach.Dyadic2k.HighModulus.R13Spec
end

/- Source module R13SpecDiskAverage

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Spec
open R9MS

open Complex Filter MeasureTheory Real Set
open scoped Topology

noncomputable section

def cuspDiskRotate (w : ℂ) (θ : ℝ) : ℂ := w * Complex.exp ((θ : ℂ) * I)

theorem cuspDiskRotate_norm (w : ℂ) (θ : ℝ) : ‖cuspDiskRotate w θ‖ = ‖w‖ := by
  simp [cuspDiskRotate, Complex.norm_exp, Complex.mul_re]

def diskAngleAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : ℂ → ℝ → E) (w : ℂ) : E :=
  (2 * Real.pi)⁻¹ • ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), G w θ

def cuspDiskAverage (F : ℂ → ℂ) : ℂ → ℂ := diskAngleAverage (fun w θ => F (cuspDiskRotate w θ))

theorem cuspDiskAverage_radius (F : ℂ → ℂ) (w : ℂ) :
    cuspDiskAverage F w = circleAverage F 0 ‖w‖ := by
  have hExp (θ : ℝ) : cuspDiskRotate w θ = circleMap 0 ‖w‖ (θ + Complex.arg w) := by
    calc
      _ = (‖w‖ * Complex.exp ((w.arg : ℂ) * I)) * Complex.exp ((θ : ℂ) * I) :=
        congrArg (· * Complex.exp ((θ : ℂ) * I)) (Complex.norm_mul_exp_arg_mul_I w).symm
      _ = _ := by
        rw [circleMap_zero, Complex.ofReal_add, add_mul, Complex.exp_add]
        ring
  rw [cuspDiskAverage, diskAngleAverage, circleAverage_eq_integral_add (Complex.arg w),
    intervalIntegral.integral_of_le (by positivity)]
  simp_rw [hExp]

theorem cuspDiskAverage_radial (F : ℂ → ℂ) (w : ℂ) :
    cuspDiskAverage F w = cuspDiskAverage F (‖w‖ : ℂ) := by
  rw [cuspDiskAverage_radius, cuspDiskAverage_radius, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w)]

theorem cuspDiskAverage_zero (F : ℂ → ℂ) : cuspDiskAverage F 0 = F 0 := by
  rw [cuspDiskAverage_radius, norm_zero, circleAverage_zero]

theorem cuspDiskRotate_periodic (w : ℂ) : Function.Periodic (cuspDiskRotate w) (2 * Real.pi) := by
  have hR (θ : ℝ) : cuspDiskRotate w θ = w * circleMap 0 1 θ := by
    simp [cuspDiskRotate, circleMap_zero]
  intro θ
  rw [hR, hR, periodic_circleMap 0 1 θ]

theorem integral_cuspDiskRotate_neg_pi (F : ℂ → ℂ) (w : ℂ) :
    (∫ θ in Ioo (-Real.pi) Real.pi, F (cuspDiskRotate w θ)) =
      (2 * Real.pi : ℝ) • cuspDiskAverage F w := by
  let G (θ : ℝ) := F (cuspDiskRotate w θ)
  have hPer : Function.Periodic G (2 * Real.pi) := (cuspDiskRotate_periodic w).comp F
  have hInt := hPer.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hInt
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  change (∫ θ in -Real.pi..Real.pi, G θ) = _
  rw [hInt, intervalIntegral.integral_of_le (by positivity), cuspDiskAverage, diskAngleAverage, smul_smul,
    mul_inv_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_smul]

theorem diskAngleAverage_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {G : ℂ → ℝ → E} (hG : ContDiffOn ℝ 1 (Function.uncurry G) (cuspUnitDisk ×ˢ univ))
    {w : ℂ} (hw : w ∈ cuspUnitDisk) :
    HasFDerivAt (diskAngleAverage G) (diskAngleAverage (fun w θ => fderiv ℝ (G · θ) w) w) w := by
  let K := Icc (0 : ℝ) (2 * Real.pi)
  let S := Ioc (0 : ℝ) (2 * Real.pi)
  have hS : S ⊆ K := Ioc_subset_Icc_self
  have hVol : (volume : Measure ℝ) S ≠ ⊤ :=
    ((measure_mono hS).trans_lt (isCompact_Icc : IsCompact K).measure_lt_top).ne
  have hGK : ContDiffOn ℝ 1 (Function.uncurry G) (cuspUnitDisk ×ˢ K) := hG.mono (prod_mono_right (subset_univ _))
  have h := hasFDerivAt_integral_of_contDiffOn (μ := volume) (isOpen_cuspUnitDisk.mem_nhds hw)
    (isCompact_Icc : IsCompact K) hVol hS hGK
  exact h.const_smul ((2 * Real.pi)⁻¹ : ℝ)

theorem diskAngleAverage_fderiv_integrable {G : ℂ → ℝ → ℂ}
    (hG : ContDiffOn ℝ 1 (Function.uncurry G) (cuspUnitDisk ×ˢ univ))
    {w : ℂ} (hw : w ∈ cuspUnitDisk) :
    IntegrableOn (fun θ => fderiv ℝ (G · θ) w) (Ioc (0 : ℝ) (2 * Real.pi)) volume := by
  have hD := (hG.fderiv_left isOpen_cuspUnitDisk (n := 0)).continuousOn
  have hC : Continuous (fun θ => fderiv ℝ (G · θ) w) := by
    rw [← continuousOn_univ]
    exact hD.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨hw, mem_univ _⟩)
  exact (hC.continuousOn.integrableOn_compact (isCompact_Icc : IsCompact (Icc (0 : ℝ) (2 * Real.pi)))).mono_set
    Ioc_subset_Icc_self

theorem diskAngleAverage_fderiv_apply {G : ℂ → ℝ → ℂ}
    (hG : ContDiffOn ℝ 1 (Function.uncurry G) (cuspUnitDisk ×ˢ univ))
    {w : ℂ} (hw : w ∈ cuspUnitDisk) (v : ℂ) :
    fderiv ℝ (diskAngleAverage G) w v = diskAngleAverage (fun w θ => fderiv ℝ (G · θ) w v) w := by
  have hI := diskAngleAverage_fderiv_integrable hG hw
  rw [(diskAngleAverage_hasFDerivAt hG hw).fderiv]
  let ev := ContinuousLinearMap.apply ℝ ℂ v
  exact congrArg (fun a : ℂ => (2 * Real.pi)⁻¹ • a) (ev.integral_comp_comm hI).symm

theorem diskAngleAverage_hasFDerivAt_partial {G : ℂ → ℝ → ℂ}
    (hG : ContDiffOn ℝ 2 (Function.uncurry G) (cuspUnitDisk ×ˢ univ))
    {w : ℂ} (hw : w ∈ cuspUnitDisk) (v : ℂ) :
    HasFDerivAt (fun w => fderiv ℝ (diskAngleAverage G) w v)
      (diskAngleAverage (fun w θ => fderiv ℝ (fun u => fderiv ℝ (G · θ) u v) w) w) w := by
  let P (w : ℂ) (θ : ℝ) := fderiv ℝ (G · θ) w v
  have hP : ContDiffOn ℝ 1 (Function.uncurry P) (cuspUnitDisk ×ˢ univ) :=
    (hG.fderiv_left isOpen_cuspUnitDisk (n := 1)).clm_apply contDiffOn_const
  apply (diskAngleAverage_hasFDerivAt hP hw).congr_of_eventuallyEq
  filter_upwards [isOpen_cuspUnitDisk.mem_nhds hw] with x hx
  exact diskAngleAverage_fderiv_apply (hG.of_le (by decide)) hx v

theorem diskAngleAverage_fderiv_partial_apply {G : ℂ → ℝ → ℂ}
    (hG : ContDiffOn ℝ 2 (Function.uncurry G) (cuspUnitDisk ×ˢ univ))
    {w : ℂ} (hw : w ∈ cuspUnitDisk) (v : ℂ) :
    fderiv ℝ (fun w => fderiv ℝ (diskAngleAverage G) w v) w v =
      diskAngleAverage (fun w θ => fderiv ℝ (fun u => fderiv ℝ (G · θ) u v) w v) w := by
  let P (w : ℂ) (θ : ℝ) := fderiv ℝ (G · θ) w v
  have hP : ContDiffOn ℝ 1 (Function.uncurry P) (cuspUnitDisk ×ˢ univ) :=
    (hG.fderiv_left isOpen_cuspUnitDisk (n := 1)).clm_apply contDiffOn_const
  change _ = diskAngleAverage (fun w θ => fderiv ℝ (P · θ) w v) w
  rw [(diskAngleAverage_hasFDerivAt_partial hG hw v).fderiv, ← (diskAngleAverage_hasFDerivAt hP hw).fderiv]
  exact diskAngleAverage_fderiv_apply hP hw v

theorem cuspDiskRotationFamily_contDiffOn {F : ℂ → ℂ} (hF : ContDiffOn ℝ 2 F cuspUnitDisk) :
    ContDiffOn ℝ 2 (fun p : ℂ × ℝ => F (cuspDiskRotate p.1 p.2)) (cuspUnitDisk ×ˢ univ) := by
  have hR : ContDiff ℝ 2 (fun p : ℂ × ℝ => cuspDiskRotate p.1 p.2) := by
    unfold cuspDiskRotate
    have hc : ContDiff ℝ 2 (fun p : ℂ × ℝ => (p.2 : ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_snd
    have hExp : ContDiff ℂ 2 Complex.exp := Complex.contDiff_exp
    exact contDiff_fst.mul ((hExp.restrict_scalars ℝ).comp (hc.mul contDiff_const))
  exact hF.comp hR.contDiffOn (fun p hp => by
    change ‖cuspDiskRotate p.1 p.2‖ < 1
    rw [cuspDiskRotate_norm]
    exact hp.1)

end
end Goldbach.Dyadic2k.HighModulus.R13Spec
end

/- Source module R13SpecDiskPolar

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Spec
open R9MS

open Complex MeasureTheory Set

noncomputable section

private theorem polarCoord_symm_eq_rotate (r θ : ℝ) :
    Complex.polarCoord.symm (r, θ) = cuspDiskRotate (r : ℂ) θ := by
  rw [Complex.polarCoord_symm_apply, cuspDiskRotate, Complex.exp_mul_I]
  simp

private theorem norm_closedBall_zero (R : ℝ) : {w : ℂ | ‖w‖ ≤ R} = Metric.closedBall 0 R := by
  ext w
  simp [Metric.mem_closedBall, dist_zero_right]

 
 
theorem integral_radial_disk_polar {R : ℝ} (hR : R < 1) {a : ℝ → ℂ} {F : ℂ → ℂ}
    (ha : Measurable a) (hbound : ∃ C, ∀ r ∈ Icc 0 R, ‖a r‖ ≤ C) (hF : ContinuousOn F cuspUnitDisk) :
    (∫ w in Metric.closedBall (0 : ℂ) R, a ‖w‖ * F w) =
      (2 * Real.pi : ℝ) • ∫ r in Ioc 0 R, (r : ℂ) * a r * cuspDiskAverage F (r : ℂ) := by
  let K := Metric.closedBall (0 : ℂ) R
  let B := Ioc (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi
  let V (p : ℝ × ℝ) := ((p.1 : ℂ) * a p.1) * F (cuspDiskRotate (p.1 : ℂ) p.2)
  let H (w : ℂ) := a ‖w‖ * F w
  have hK : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  have hB : MeasurableSet B := measurableSet_Ioc.prod measurableSet_Ioo
  have hEq : (∫ w in K, H w) = ∫ p in B, V p := by
    rw [← integral_indicator hK, ← Complex.integral_comp_polarCoord_symm]
    rw [dyadicClosureGlobalPolarCoordTarget, ← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← integral_indicator hB]
    apply integral_congr_ae
    filter_upwards with p
    rcases p with ⟨r, θ⟩
    by_cases hp : (r, θ) ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi
    · have hr : 0 < r := hp.1
      have hNorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
        rw [Complex.norm_polarCoord_symm]; exact abs_of_pos hr
      have hKp : Complex.polarCoord.symm (r, θ) ∈ K ↔ (r, θ) ∈ B := by
        simp only [K, ← norm_closedBall_zero, mem_ofPred_eq, hNorm, B, mem_prod, mem_Ioc]
        exact ⟨fun h => ⟨⟨hr, h⟩, hp.2⟩, fun h => h.1.2⟩
      rw [indicator_of_mem hp]
      by_cases hb : (r, θ) ∈ B
      · rw [indicator_of_mem hb, indicator_of_mem (hKp.mpr hb)]
        simp only [H, polarCoord_symm_eq_rotate, V, Complex.real_smul, mul_assoc, cuspDiskRotate_norm,
          Complex.norm_real, Real.norm_of_nonneg hr.le]
      · rw [indicator_of_notMem hb, indicator_of_notMem (mt hKp.mp hb), smul_zero]
    · have hb : (r, θ) ∉ B := fun h => ⟨h.1.1, h.2⟩ |> hp
      rw [indicator_of_notMem hp, indicator_of_notMem hb]
  let W (p : ℝ × ℝ) := (p.1:ℂ) * F (cuspDiskRotate (p.1:ℂ) p.2)
  have hVC : ContinuousOn W (Icc 0 R ×ˢ Icc (-Real.pi) Real.pi) := by
    have hRot : Continuous (fun p : ℝ × ℝ => cuspDiskRotate (p.1 : ℂ) p.2) := by
      unfold cuspDiskRotate
      fun_prop
    refine (Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul (hF.comp hRot.continuousOn ?_)
    intro p hp
    change ‖cuspDiskRotate (p.1 : ℂ) p.2‖ < 1
    rw [cuspDiskRotate_norm, Complex.norm_real, Real.norm_of_nonneg hp.1.1]
    exact hp.1.2.trans_lt hR
  have hVI : IntegrableOn V B ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    obtain ⟨C,hC⟩ := hbound
    have hW : IntegrableOn W B :=
      (hVC.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
    have hB' : ∀ᵐ p ∂volume.restrict B, ‖a p.1‖ ≤ C := by
      filter_upwards [ae_restrict_mem hB] with p hp
      exact hC p.1 (Ioc_subset_Icc_self hp.1)
    refine (hW.bdd_mul (ha.comp measurable_fst).aestronglyMeasurable hB').congr ?_
    filter_upwards with p
    unfold V W
    simp only [Function.comp_apply]
    ring
  rw [hEq]
  change (∫ p in B, V p ∂(volume : Measure (ℝ × ℝ))) = _
  rw [Measure.volume_eq_prod, show B = Ioc (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi from rfl, ← Measure.prod_restrict]
  change Integrable V (((volume : Measure ℝ).prod volume).restrict B) at hVI
  rw [show B = Ioc (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi from rfl, ← Measure.prod_restrict] at hVI
  rw [integral_prod _ hVI, ← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r _
  change (∫ θ in Ioo (-Real.pi) Real.pi, (r : ℂ) * a r * F (cuspDiskRotate (r : ℂ) θ)) = _
  rw [integral_const_mul, integral_cuspDiskRotate_neg_pi, mul_smul_comm]

end
end Goldbach.Dyadic2k.HighModulus.R13Spec
end

/- Source module R13SpecDiskAverageLaplacian

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Spec
open R9MS

open Complex MeasureTheory Set

noncomputable section

private theorem complexPlaneSecondTrace_rotate {F : ℂ → ℂ}
    (hF : ContDiffOn ℝ 2 F cuspUnitDisk) {w : ℂ} (hw : w ∈ cuspUnitDisk) (θ : ℝ) :
    complexPlaneSecondTrace (fun z => F (cuspDiskRotate z θ)) w =
      complexPlaneSecondTrace F (cuspDiskRotate w θ) := by
  let U := Complex.exp ((θ : ℂ) * I)
  have hA : AnalyticOnNhd ℂ (fun z => cuspDiskRotate z θ) cuspUnitDisk :=
    fun _ _ => analyticAt_id.mul analyticAt_const
  have hMaps : MapsTo (fun z => cuspDiskRotate z θ) cuspUnitDisk cuspUnitDisk := by
    intro z hz
    change ‖cuspDiskRotate z θ‖ < 1
    rw [cuspDiskRotate_norm]
    exact hz
  have hD : deriv (fun z => cuspDiskRotate z θ) w = U := by
    simpa only [one_mul, id_eq, cuspDiskRotate, U] using ((hasDerivAt_id w).mul_const U).deriv
  have hNorm : normSq U = 1 := by
    rw [Complex.normSq_eq_norm_sq]
    simp [U, Complex.norm_exp, Complex.mul_re]
  have h := complexPlaneSecondTrace_comp_analytic isOpen_cuspUnitDisk isOpen_cuspUnitDisk hF hA hMaps hw
  rw [hD, hNorm, one_smul] at h
  exact h

set_option maxHeartbeats 800000 in
private theorem diskAngleAverage_second_integrable {G : ℂ → ℝ → ℂ}
    (hG : ContDiffOn ℝ 2 (Function.uncurry G) (cuspUnitDisk ×ˢ univ))
    {w : ℂ} (hw : w ∈ cuspUnitDisk) (v : ℂ) :
    IntegrableOn (fun θ => fderiv ℝ (fun u => fderiv ℝ (G · θ) u v) w v) (Ioc 0 (2 * Real.pi)) volume := by
  let P (w : ℂ) (θ : ℝ) := fderiv ℝ (G · θ) w v
  have hP : ContDiffOn ℝ 1 (Function.uncurry P) (cuspUnitDisk ×ˢ univ) :=
    (hG.fderiv_left isOpen_cuspUnitDisk (n := 1)).clm_apply contDiffOn_const
  exact (ContinuousLinearMap.apply ℝ ℂ v).integrable_comp (diskAngleAverage_fderiv_integrable hP hw)

theorem cuspDiskAverage_trace {F : ℂ → ℂ} (hF : ContDiffOn ℝ 2 F cuspUnitDisk)
    {w : ℂ} (hw : w ∈ cuspUnitDisk) :
    complexPlaneSecondTrace (cuspDiskAverage F) w = cuspDiskAverage (complexPlaneSecondTrace F) w := by
  let G (w : ℂ) (θ : ℝ) := F (cuspDiskRotate w θ)
  have hG : ContDiffOn ℝ 2 (Function.uncurry G) (cuspUnitDisk ×ˢ univ) := cuspDiskRotationFamily_contDiffOn hF
  have h : cuspDiskAverage (complexPlaneSecondTrace F) w =
      diskAngleAverage (fun z θ => complexPlaneSecondTrace (G · θ) z) w := by
    unfold cuspDiskAverage diskAngleAverage
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioc (fun θ _ => (complexPlaneSecondTrace_rotate hF hw θ).symm)
  rw [h]
  change fderiv ℝ (fun w => fderiv ℝ (diskAngleAverage G) w 1) w 1 +
    fderiv ℝ (fun w => fderiv ℝ (diskAngleAverage G) w I) w I = _
  rw [diskAngleAverage_fderiv_partial_apply hG hw 1, diskAngleAverage_fderiv_partial_apply hG hw I]
  unfold diskAngleAverage complexPlaneSecondTrace
  rw [integral_add (diskAngleAverage_second_integrable hG hw 1) (diskAngleAverage_second_integrable hG hw I),
    smul_add]

  
theorem cuspDiskAverage_laplacian {F : ℂ → ℂ} (hF : ContDiffOn ℝ 2 F cuspUnitDisk)
    (E : ℝ) (hE : ∀ w ∈ cuspUnitDisk,
      (-((1 - normSq w) ^ 2 / 4) : ℝ) • complexPlaneSecondTrace F w = E • F w)
    {w : ℂ} (hw : w ∈ cuspUnitDisk) :
    (-((1 - normSq w) ^ 2 / 4) : ℝ) • complexPlaneSecondTrace (cuspDiskAverage F) w =
      E • cuspDiskAverage F w := by
  let a := -((1 - normSq w) ^ 2 / 4)
  rw [cuspDiskAverage_trace hF hw]
  unfold cuspDiskAverage diskAngleAverage
  change a • ((2 * Real.pi)⁻¹ • _) = _
  rw [smul_comm a ((2 * Real.pi)⁻¹ : ℝ), smul_comm E ((2 * Real.pi)⁻¹ : ℝ)]
  apply congrArg (fun z : ℂ => (2 * Real.pi)⁻¹ • z)
  rw [← integral_smul, ← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro θ _
  have hn : normSq (cuspDiskRotate w θ) = normSq w := by
    simp only [Complex.normSq_eq_norm_sq, cuspDiskRotate_norm]
  have hM : cuspDiskRotate w θ ∈ cuspUnitDisk := by
    change ‖cuspDiskRotate w θ‖ < 1
    rw [cuspDiskRotate_norm]
    exact hw
  simpa only [hn, a] using hE _ hM

end
end Goldbach.Dyadic2k.HighModulus.R13Spec
end

/- Source module R13SpecDiskRadialODE

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Spec

open Set

def diskRadialWeight (r : ℝ) := (1 - r ^ 2) ^ 2

private theorem diskRadialWeight_deriv (r : ℝ) :
    HasDerivAt diskRadialWeight (-4 * r * (1 - r ^ 2)) r := by
  have h := ((hasDerivAt_id r).pow 2).const_sub 1
  convert h.pow 2 using 1
  · rfl
  · norm_num [Pi.pow_apply]
    ring

private theorem diskRadial_eq_zero_real {eigenvalue : ℝ} (hEig : 0 ≤ eigenvalue)
    {A A' A'' : ℝ → ℝ} (hA : ∀ r ∈ Ico (0 : ℝ) 1, HasDerivAt A (A' r) r)
    (hA' : ∀ r ∈ Ico (0 : ℝ) 1, HasDerivAt A' (A'' r) r)
    (hZero : A 0 = 0) (hZero' : A' 0 = 0)
    (hODE : ∀ r ∈ Ioo (0 : ℝ) 1,
      diskRadialWeight r * (r * A'' r + A' r) + 4 * eigenvalue * r * A r = 0) :
    ∀ r ∈ Ico (0 : ℝ) 1, A r = 0 := by
  let E (r : ℝ) := diskRadialWeight r * (A' r) ^ 2 + 4 * eigenvalue * (A r) ^ 2
  let D (r : ℝ) := -4 * r * (1 - r ^ 2) * (A' r) ^ 2 +
    2 * diskRadialWeight r * A' r * A'' r + 8 * eigenvalue * A r * A' r
  have hE (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) : HasDerivAt E (D r) r := by
    have h := ((diskRadialWeight_deriv r).mul ((hA' r hr).pow 2)).add
      (((hA r hr).pow 2).const_mul (4 * eigenvalue))
    convert h using 1
    dsimp [D]
    ring
  have hNonpos (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : D r ≤ 0 := by
    apply nonpos_of_mul_nonpos_left _ hr.1
    have hEq : r * D r = (-4 * r ^ 2 * (1 - r ^ 2) - 2 * diskRadialWeight r) * (A' r) ^ 2 := by
      dsimp only [D]
      linear_combination (2 * A' r) * (hODE r hr)
    rw [mul_comm (D r) r, hEq]
    have hr' : 0 ≤ 1 - r ^ 2 := by nlinarith only [hr.1, hr.2, mul_le_mul_of_nonneg_left hr.2.le hr.1.le]
    have hLeft : 0 ≤ 4 * r ^ 2 * (1 - r ^ 2) := by positivity
    have hRight : 0 ≤ 2 * diskRadialWeight r := by unfold diskRadialWeight; positivity
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have hAll (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) : A' r = 0 := by
    have hSubset : Icc 0 r ⊆ Ico (0 : ℝ) 1 := fun _ hx => ⟨hx.1, hx.2.trans_lt hr.2⟩
    have hAnti : AntitoneOn E (Icc 0 r) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      · exact fun x hx => (hE x (hSubset hx)).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (hE x ⟨hx.1.le, hx.2.trans hr.2⟩).hasDerivWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact hNonpos x ⟨hx.1, hx.2.trans hr.2⟩
    have hLe := hAnti (show 0 ∈ Icc (0 : ℝ) r from ⟨le_rfl, hr.1⟩)
      (show r ∈ Icc (0 : ℝ) r from ⟨hr.1, le_rfl⟩) hr.1
    have hW : 0 < diskRadialWeight r := by
      have hr' : 0 < 1 - r ^ 2 := by nlinarith only [hr.1, hr.2, mul_le_mul_of_nonneg_left hr.2.le hr.1]
      exact pow_pos hr' _
    have hE0 : E 0 = 0 := by simp [E, hZero, hZero']
    rw [hE0] at hLe
    have hQ : 0 ≤ 4 * eigenvalue * (A r) ^ 2 := by positivity
    have hSq : (A' r) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right
      (show diskRadialWeight r * (A' r) ^ 2 ≤ 0 from by dsimp only [E] at hLe; linarith) hW
    nlinarith [sq_nonneg (A' r)]
  intro r hr
  have hSubset : Icc 0 r ⊆ Ico (0 : ℝ) 1 := fun _ hx => ⟨hx.1, hx.2.trans_lt hr.2⟩
  have hCont : ContinuousOn A (Icc 0 r) := fun x hx => (hA x (hSubset hx)).continuousAt.continuousWithinAt
  have hDeriv (x : ℝ) (hx : x ∈ interior (Icc 0 r)) : HasDerivWithinAt A 0 (interior (Icc 0 r)) x := by
    have hx' := hSubset (interior_subset hx)
    simpa only [hAll x hx'] using (hA x hx').hasDerivWithinAt
  have hMono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hCont hDeriv (fun _ _ => le_rfl)
  have hAnti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hCont hDeriv (fun _ _ => le_rfl)
  exact (le_antisymm (hAnti ⟨le_rfl, hr.1⟩ ⟨hr.1, le_rfl⟩ hr.1)
    (hMono ⟨le_rfl, hr.1⟩ ⟨hr.1, le_rfl⟩ hr.1)).trans hZero

 
 
theorem diskRadial_eq_zero {eigenvalue : ℝ} (hEig : 0 ≤ eigenvalue)
    {A A' A'' : ℝ → ℂ} (hA : ∀ r ∈ Ico (0 : ℝ) 1, HasDerivAt A (A' r) r)
    (hA' : ∀ r ∈ Ico (0 : ℝ) 1, HasDerivAt A' (A'' r) r)
    (hZero : A 0 = 0) (hZero' : A' 0 = 0)
    (hODE : ∀ r ∈ Ioo (0 : ℝ) 1,
      (diskRadialWeight r : ℂ) * ((r : ℂ) * A'' r + A' r) +
        ((4 * eigenvalue * r : ℝ) : ℂ) * A r = 0) :
    ∀ r ∈ Ico (0 : ℝ) 1, A r = 0 := by
  have hLin (L : ℂ →L[ℝ] ℝ) : ∀ r ∈ Ico (0 : ℝ) 1, L (A r) = 0 := by
    apply diskRadial_eq_zero_real hEig
      (A' := fun r => L (A' r)) (A'' := fun r => L (A'' r))
    · exact fun r hr => L.hasFDerivAt.comp_hasDerivAt r (hA r hr)
    · exact fun r hr => L.hasFDerivAt.comp_hasDerivAt r (hA' r hr)
    · simp [hZero]
    · simp [hZero']
    · intro r hr
      have h := congrArg L (hODE r hr)
      simpa only [map_add, ← Complex.real_smul, map_smul, smul_eq_mul, map_zero] using h
  intro r hr
  apply Complex.ext
  · simpa only [Complex.reCLM_apply, Complex.zero_re] using hLin Complex.reCLM r hr
  · simpa only [Complex.imCLM_apply, Complex.zero_im] using hLin Complex.imCLM r hr

end Goldbach.Dyadic2k.HighModulus.R13Spec
end

/- Source module R13SpecDiskRadialTrace

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Spec
open R9MS

open Complex Filter Set
open scoped Topology

theorem diskComplexLine_hasDerivAt (z v : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => z + (u : ℂ) * v) v t := by
  simpa [one_mul, mul_comm] using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt.mul_const v).const_add z

private theorem line_deriv {F : ℂ → ℂ} {z v : ℂ} {t : ℝ}
    (hF : DifferentiableAt ℝ F (z + (t : ℂ) * v)) :
    deriv (fun u : ℝ => F (z + (u : ℂ) * v)) t = fderiv ℝ F (z + (t : ℂ) * v) v :=
  (hF.hasFDerivAt.comp_hasDerivAt t (diskComplexLine_hasDerivAt z v t)).deriv

private theorem line_second_deriv {F : ℂ → ℂ} {z v : ℂ}
    (hF : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ F w)
    (hD : DifferentiableAt ℝ (fun w => fderiv ℝ F w v) z) :
    deriv (deriv (fun u : ℝ => F (z + (u : ℂ) * v))) 0 =
      fderiv ℝ (fun w => fderiv ℝ F w v) z v := by
  have h0 : z + ((0 : ℝ) : ℂ) * v = z := by simp
  have hT : Tendsto (fun t : ℝ => z + (t : ℂ) * v) (𝓝 0) (𝓝 z) := by
    have h := (diskComplexLine_hasDerivAt z v 0).continuousAt
    rw [ContinuousAt, h0] at h
    exact h
  have hEq : deriv (fun u : ℝ => F (z + (u : ℂ) * v)) =ᶠ[𝓝 (0 : ℝ)]
      (fun u => fderiv ℝ F (z + (u : ℂ) * v) v) :=
    (hT.eventually hF).mono (fun _ h => line_deriv h)
  rw [hEq.deriv_eq]
  have hh : HasFDerivAt (fun w => fderiv ℝ F w v)
      (fderiv ℝ (fun w => fderiv ℝ F w v) z) (z + ((0 : ℝ) : ℂ) * v) := by
    rw [h0]
    exact hD.hasFDerivAt
  exact (hh.comp_hasDerivAt 0 (diskComplexLine_hasDerivAt z v 0)).deriv

private theorem radial_line_one (A : ℝ → ℂ) {r : ℝ} (hr : 0 < r)
    {A' A'' : ℝ → ℂ} (hA : ∀ᶠ x in 𝓝 r, HasDerivAt A (A' x) x)
    (hA' : HasDerivAt A' (A'' r) r) :
    deriv (deriv (fun u : ℝ => A ‖(r : ℂ) + (u : ℂ) * 1‖)) 0 = A'' r := by
  have hPlus (u : ℝ) : HasDerivAt (fun x : ℝ => r + x) 1 u := (hasDerivAt_id u).const_add r
  have hT : Tendsto (fun u : ℝ => r + u) (𝓝 0) (𝓝 r) := by
    have h := (hPlus 0).continuousAt
    rw [ContinuousAt, add_zero] at h
    exact h
  have hPos : ∀ᶠ u : ℝ in 𝓝 0, 0 < r + u :=
    hT.eventually (Ioi_mem_nhds hr)
  have hEq : (fun u : ℝ => A ‖(r : ℂ) + (u : ℂ) * 1‖) =ᶠ[𝓝 (0 : ℝ)]
      (fun u : ℝ => A (r + u)) := by
    filter_upwards [hPos] with u hu
    rw [mul_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg hu.le]
  have hDeriv := hEq.deriv
  have hEq' : deriv (fun u : ℝ => A (r + u)) =ᶠ[𝓝 (0 : ℝ)] (fun u : ℝ => A' (r + u)) := by
    filter_upwards [hT.eventually hA] with u hu
    simpa only [one_smul, Function.comp_def] using (hu.scomp u (hPlus u)).deriv
  rw [(hDeriv.trans hEq').deriv_eq]
  have hA0 : HasDerivAt A' (A'' r) (r + 0) := by simpa only [add_zero] using hA'
  simpa only [one_smul, Function.comp_def] using (hA0.scomp 0 (hPlus 0)).deriv

private theorem radial_line_I (A : ℝ → ℂ) {r : ℝ} (hr : 0 < r)
    {A' : ℝ → ℂ} {dd : ℂ} (hA : ∀ᶠ x in 𝓝 r, HasDerivAt A (A' x) x)
    (hA' : HasDerivAt A' dd r) :
    deriv (deriv (fun u : ℝ => A ‖(r : ℂ) + (u : ℂ) * I‖)) 0 = (r⁻¹ : ℝ) • A' r := by
  let S (u : ℝ) := Real.sqrt (r ^ 2 + u ^ 2)
  have hS (u : ℝ) : 0 < S u := Real.sqrt_pos.mpr (by positivity)
  have hS0 : S 0 = r := by simp [S, Real.sqrt_sq hr.le]
  have hSD (u : ℝ) : HasDerivAt S (u / S u) u := by
    have h := (((hasDerivAt_id u).pow 2).const_add (r ^ 2)).sqrt (by positivity : r ^ 2 + u ^ 2 ≠ 0)
    convert h using 1
    · rfl
    · norm_num [Pi.pow_apply, S]
      field_simp [(hS u).ne']
  have hScont := (hSD 0).continuousAt
  rw [ContinuousAt, hS0] at hScont
  have hNorm (u : ℝ) : ‖(r : ℂ) + (u : ℂ) * I‖ = S u := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [S, Complex.mul_re, Complex.mul_im, pow_two]
  simp_rw [hNorm]
  have hEq : deriv (fun u : ℝ => A (S u)) =ᶠ[𝓝 (0 : ℝ)] (fun u : ℝ => u • ((S u)⁻¹ • A' (S u))) := by
    filter_upwards [hScont.eventually hA] with u hu
    rw [← mul_smul, ← div_eq_mul_inv]
    exact (hu.scomp u (hSD u)).deriv
  rw [hEq.deriv_eq]
  have hA0 : HasDerivAt A' dd (S 0) := hS0 ▸ hA'
  have hBest := (hasDerivAt_id (0 : ℝ)).smul
    (((hSD 0).inv (hS 0).ne').smul (hA0.scomp 0 (hSD 0)))
  have h := hBest.deriv
  change deriv (fun u : ℝ => u • ((S u)⁻¹ • A' (S u))) 0 = _ at h
  simp only [id_eq, one_smul, zero_smul, add_zero, zero_add] at h
  change _ = (S 0)⁻¹ • A' (S 0) at h
  simpa only [hS0] using h

  
theorem complexPlaneSecondTrace_radial_of_differentiable {A A' A'' : ℝ → ℂ} {r : ℝ} (hr : 0 < r)
    (hA : ∀ᶠ x in 𝓝 r, HasDerivAt A (A' x) x) (hA' : HasDerivAt A' (A'' r) r)
    (hDiff : ∀ᶠ w in 𝓝 (r : ℂ), DifferentiableAt ℝ (fun z : ℂ => A ‖z‖) w)
    (hD : ∀ v : ℂ, DifferentiableAt ℝ (fun w => fderiv ℝ (fun z : ℂ => A ‖z‖) w v) (r : ℂ)) :
    complexPlaneSecondTrace (fun z : ℂ => A ‖z‖) (r : ℂ) = A'' r + (r⁻¹ : ℝ) • A' r := by
  unfold complexPlaneSecondTrace
  rw [← line_second_deriv hDiff (hD 1), ← line_second_deriv hDiff (hD I)]
  rw [radial_line_one A hr hA hA', radial_line_I A hr hA hA']

theorem complexPlaneSecondTrace_radial {A A' A'' : ℝ → ℂ} {r : ℝ} (hr : 0 < r)
    (hA : ∀ᶠ x in 𝓝 r, HasDerivAt A (A' x) x) (hA' : HasDerivAt A' (A'' r) r)
    (hF : ContDiffAt ℝ 2 (fun z : ℂ => A ‖z‖) (r : ℂ)) :
    complexPlaneSecondTrace (fun z : ℂ => A ‖z‖) (r : ℂ) = A'' r + (r⁻¹ : ℝ) • A' r := by
  let F (z : ℂ) := A ‖z‖
  have hDiff : ∀ᶠ w in 𝓝 (r : ℂ), DifferentiableAt ℝ F w :=
    (hF.eventually (by decide)).mono (fun _ h => h.differentiableAt (by decide))
  have hFD : DifferentiableAt ℝ (fderiv ℝ F) (r : ℂ) :=
    (hF.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by decide)).differentiableAt (by decide)
  have hD (v : ℂ) : DifferentiableAt ℝ (fun w => fderiv ℝ F w v) (r : ℂ) :=
    hFD.clm_apply (differentiableAt_const v)
  exact complexPlaneSecondTrace_radial_of_differentiable hr hA hA' hDiff hD

end Goldbach.Dyadic2k.HighModulus.R13Spec
end

/- Source module R13SpecDiskSphericalMean

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Spec
open R9MS

open Complex Filter Set
open scoped Topology

noncomputable section

private def diskMean (F : ℂ → ℂ) (r : ℝ) := cuspDiskAverage F (r : ℂ)

private def diskMeanFirst (F : ℂ → ℂ) (r : ℝ) := fderiv ℝ (cuspDiskAverage F) (r : ℂ) 1

private def diskMeanSecond (F : ℂ → ℂ) (r : ℝ) :=
  fderiv ℝ (fun w => fderiv ℝ (cuspDiskAverage F) w 1) (r : ℂ) 1

private theorem diskReal_mem {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) : (r : ℂ) ∈ cuspUnitDisk := by
  change ‖(r : ℂ)‖ < 1
  rw [Complex.norm_real, Real.norm_of_nonneg hr.1]
  exact hr.2

private theorem cuspDiskAverage_differentiableAt {F : ℂ → ℂ} (hF : ContDiffOn ℝ 2 F cuspUnitDisk)
    {w : ℂ} (hw : w ∈ cuspUnitDisk) : DifferentiableAt ℝ (cuspDiskAverage F) w := by
  exact (diskAngleAverage_hasFDerivAt ((cuspDiskRotationFamily_contDiffOn hF).of_le (by decide)) hw).differentiableAt

private theorem cuspDiskAverage_partial_differentiableAt {F : ℂ → ℂ} (hF : ContDiffOn ℝ 2 F cuspUnitDisk)
    {w : ℂ} (hw : w ∈ cuspUnitDisk) (v : ℂ) :
    DifferentiableAt ℝ (fun w => fderiv ℝ (cuspDiskAverage F) w v) w := by
  exact (diskAngleAverage_hasFDerivAt_partial (G := fun w θ => F (cuspDiskRotate w θ))
    (cuspDiskRotationFamily_contDiffOn hF) hw v).differentiableAt

private theorem diskMean_hasDerivAt {F : ℂ → ℂ} (hF : ContDiffOn ℝ 2 F cuspUnitDisk)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) : HasDerivAt (diskMean F) (diskMeanFirst F r) r :=
  (cuspDiskAverage_differentiableAt hF (diskReal_mem hr)).hasFDerivAt.comp_hasDerivAt r
    Complex.ofRealCLM.hasFDerivAt.hasDerivAt

private theorem diskMeanFirst_hasDerivAt {F : ℂ → ℂ} (hF : ContDiffOn ℝ 2 F cuspUnitDisk)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) : HasDerivAt (diskMeanFirst F) (diskMeanSecond F r) r :=
  (cuspDiskAverage_partial_differentiableAt hF (diskReal_mem hr) 1).hasFDerivAt.comp_hasDerivAt r
    Complex.ofRealCLM.hasFDerivAt.hasDerivAt

private theorem diskMean_even (F : ℂ → ℂ) (r : ℝ) : diskMean F (-r) = diskMean F r := by
  unfold diskMean
  rw [cuspDiskAverage_radial F ((-r : ℝ) : ℂ), cuspDiskAverage_radial F (r : ℂ), Complex.ofReal_neg, norm_neg]

private theorem diskMeanFirst_zero {F : ℂ → ℂ} (hF : ContDiffOn ℝ 2 F cuspUnitDisk) :
    diskMeanFirst F 0 = 0 := by
  have h := diskMean_hasDerivAt hF (show (0 : ℝ) ∈ Ico 0 1 by norm_num)
  have hN : HasDerivAt (fun r : ℝ => diskMean F (-r)) (-diskMeanFirst F 0) 0 := by
    have h0 : HasDerivAt (diskMean F) (diskMeanFirst F 0) (-(0 : ℝ)) := by simpa only [neg_zero] using h
    simpa only [neg_smul, one_smul, Function.comp_def, id_eq] using h0.scomp 0 (hasDerivAt_id (0 : ℝ)).neg
  simp_rw [diskMean_even] at hN
  exact (neg_eq_self.mp (hN.deriv.symm.trans h.deriv))

private theorem diskMean_ode {F : ℂ → ℂ} (hF : ContDiffOn ℝ 2 F cuspUnitDisk)
    {E : ℝ} (hE : ∀ w ∈ cuspUnitDisk,
      (-((1 - normSq w) ^ 2 / 4) : ℝ) • complexPlaneSecondTrace F w = E • F w)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (diskRadialWeight r : ℂ) * ((r : ℂ) * diskMeanSecond F r + diskMeanFirst F r) +
      ((4 * E * r : ℝ) : ℂ) * diskMean F r = 0 := by
  have hr' : r ∈ Ico (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
  have hA : ∀ᶠ x in 𝓝 r, HasDerivAt (diskMean F) (diskMeanFirst F x) x := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
    exact diskMean_hasDerivAt hF ⟨hx.1.le, hx.2⟩
  have hEq : (fun w : ℂ => diskMean F ‖w‖) = cuspDiskAverage F :=
    funext fun w => (cuspDiskAverage_radial F w).symm
  have hw := diskReal_mem hr'
  have hDiff : ∀ᶠ w in 𝓝 (r : ℂ), DifferentiableAt ℝ (fun w => diskMean F ‖w‖) w := by
    rw [hEq]
    filter_upwards [isOpen_cuspUnitDisk.mem_nhds hw] with _ hx
    exact cuspDiskAverage_differentiableAt hF hx
  have hD (v : ℂ) : DifferentiableAt ℝ (fun w => fderiv ℝ (fun z : ℂ => diskMean F ‖z‖) w v) (r : ℂ) := by
    rw [hEq]
    exact cuspDiskAverage_partial_differentiableAt hF hw v
  have hTrace := complexPlaneSecondTrace_radial_of_differentiable hr.1 hA
    (diskMeanFirst_hasDerivAt hF hr') hDiff hD
  rw [hEq] at hTrace
  have h := cuspDiskAverage_laplacian hF E hE hw
  rw [hTrace, Complex.normSq_ofReal, ← pow_two] at h
  change (-((1 - r ^ 2) ^ 2 / 4) : ℝ) •
    (diskMeanSecond F r + r⁻¹ • diskMeanFirst F r) = E • diskMean F r at h
  simp only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_inv] at h
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  field_simp [hrC] at h
  unfold diskRadialWeight
  push_cast
  linear_combination -h

 
 
theorem cuspDiskAverage_proportional {F G : ℂ → ℂ} (hF : ContDiffOn ℝ 2 F cuspUnitDisk)
    (hG : ContDiffOn ℝ 2 G cuspUnitDisk) {E : ℝ} (hE : 0 ≤ E)
    (hFE : ∀ w ∈ cuspUnitDisk,
      (-((1 - normSq w) ^ 2 / 4) : ℝ) • complexPlaneSecondTrace F w = E • F w)
    (hGE : ∀ w ∈ cuspUnitDisk,
      (-((1 - normSq w) ^ 2 / 4) : ℝ) • complexPlaneSecondTrace G w = E • G w)
    {w : ℂ} (hw : w ∈ cuspUnitDisk) :
    cuspDiskAverage F w * G 0 = cuspDiskAverage G w * F 0 := by
  let A (r : ℝ) := diskMean F r * G 0 - diskMean G r * F 0
  let B (r : ℝ) := diskMeanFirst F r * G 0 - diskMeanFirst G r * F 0
  let C (r : ℝ) := diskMeanSecond F r * G 0 - diskMeanSecond G r * F 0
  have hA (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) : HasDerivAt A (B r) r :=
    ((diskMean_hasDerivAt hF hr).mul_const _).sub ((diskMean_hasDerivAt hG hr).mul_const _)
  have hB (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) : HasDerivAt B (C r) r :=
    ((diskMeanFirst_hasDerivAt hF hr).mul_const _).sub ((diskMeanFirst_hasDerivAt hG hr).mul_const _)
  have h0 : A 0 = 0 := by simp [A, diskMean, cuspDiskAverage_zero, mul_comm]
  have h0' : B 0 = 0 := by simp [B, diskMeanFirst_zero hF, diskMeanFirst_zero hG]
  have hEq (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      (diskRadialWeight r : ℂ) * ((r : ℂ) * C r + B r) + ((4 * E * r : ℝ) : ℂ) * A r = 0 := by
    dsimp only [A, B, C]
    linear_combination G 0 * (diskMean_ode hF hFE hr) - F 0 * (diskMean_ode hG hGE hr)
  have hw' : ‖w‖ ∈ Ico (0 : ℝ) 1 := ⟨norm_nonneg w, hw⟩
  have h := sub_eq_zero.mp (diskRadial_eq_zero hE hA hB h0 h0' hEq ‖w‖ hw')
  rw [cuspDiskAverage_radial F w, cuspDiskAverage_radial G w]
  exact h

end
end Goldbach.Dyadic2k.HighModulus.R13Spec
end

/- Source module R13SpecSphericalConvolution

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Spec
open R9MS

open Complex MeasureTheory Set
open scoped UpperHalfPlane

noncomputable section

def cuspRadialSmoothing (k : ℝ → ℂ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  ∫ w : ℍ, k (cuspRadialArgument z.re z.im w.re w.im) * f w

def cuspDiskLift (F : ℍ → ℂ) (z : ℍ) : ℂ → ℂ :=
  (F ∘ UpperHalfPlane.ofComplex) ∘ cuspDiskChart z

def cuspDiskRadialProfile (k : ℝ → ℂ) (r : ℝ) : ℂ :=
  ((4 / (1 - r ^ 2) ^ 2 : ℝ) : ℂ) * k ((1 + r ^ 2) / (1 - r ^ 2))

def cuspDiskCutRadius (R : ℝ) : ℝ := Real.sqrt (R / (R + 1))

theorem cuspDiskCutRadius_pos {R : ℝ} (hR : 1 ≤ R) : 0 < cuspDiskCutRadius R :=
  Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))

theorem cuspDiskCutRadius_lt_one {R : ℝ} (hR : 1 ≤ R) : cuspDiskCutRadius R < 1 := by
  have hP : 0 ≤ R / (R + 1) := by positivity
  have hR' : R / (R + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hSq := Real.sq_sqrt hP
  unfold cuspDiskCutRadius
  by_contra! h
  nlinarith

private theorem cuspDiskRadialProfile_vanish {k : ℝ → ℂ} {R r : ℝ} (hR : 1 ≤ R)
    (hCut : ∀ t > R, k t = 0) (hr : cuspDiskCutRadius R < r) (hr' : r < 1) :
    cuspDiskRadialProfile k r = 0 := by
  have hr₀ := (cuspDiskCutRadius_pos hR).trans hr
  have hD : 0 < 1 - r ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hr'.le hr₀.le]
  have hP : 0 ≤ R / (R + 1) := by positivity
  have hSq : cuspDiskCutRadius R ^ 2 = R / (R + 1) := Real.sq_sqrt hP
  have hComp : R / (R + 1) ≤ r ^ 2 := by
    rw [← hSq]
    exact pow_le_pow_left₀ (cuspDiskCutRadius_pos hR).le hr.le 2
  have hGt : R < (1 + r ^ 2) / (1 - r ^ 2) := by
    have hg := (div_le_iff₀ (by linarith : 0 < R + 1)).mp hComp
    exact (lt_div_iff₀ hD).mpr (by linarith)
  rw [cuspDiskRadialProfile, hCut _ hGt, mul_zero]

theorem cuspDiskLift_contDiffOn {F : ℍ → ℂ}
    (hF : ContDiffOn ℝ 2 (F ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im}) (z : ℍ) :
    ContDiffOn ℝ 2 (cuspDiskLift F z) cuspUnitDisk := by
  have hD : ContDiffOn ℝ 2 (cuspDiskChart z) cuspUnitDisk := by
    intro w hw
    have hA := (cuspDiskChart_analytic z w hw).contDiffAt (n := (2 : WithTop ℕ∞))
    exact (hA.restrict_scalars ℝ).contDiffWithinAt
  exact hF.comp hD (cuspDiskChart_maps z)

theorem cuspDiskLift_zero (F : ℍ → ℂ) (z : ℍ) : cuspDiskLift F z 0 = F z := by
  simp [cuspDiskLift, cuspDiskChart_center, UpperHalfPlane.ofComplex_apply_of_im_pos z.im_pos]

theorem cuspRadialSmoothing_eq_diskMean {k : ℝ → ℂ} (hk : Measurable k) (hb : ∃ C, ∀ t, ‖k t‖ ≤ C) {R : ℝ} (hR : 1 ≤ R)
    (hCut : ∀ t > R, k t = 0) {F : ℍ → ℂ}
    (hF : ContDiffOn ℝ 2 (F ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im}) (z : ℍ) :
    cuspRadialSmoothing k F z =
      (2 * Real.pi : ℝ) • ∫ r in Ioc 0 (cuspDiskCutRadius R),
        (r : ℂ) * cuspDiskRadialProfile k r * cuspDiskAverage (cuspDiskLift F z) (r : ℂ) := by
  let a (r : ℝ) : ℂ := cuspDiskRadialProfile k r
  have haa : Measurable a := by
    unfold a cuspDiskRadialProfile
    fun_prop
  have hab : ∃ C, ∀ r ∈ Icc 0 (cuspDiskCutRadius R), ‖a r‖ ≤ C := by
    have hDen (r : ℝ) (hr : r ∈ Icc 0 (cuspDiskCutRadius R)) : 1 - r ^ 2 ≠ 0 := by
      have h := hr.2.trans_lt (cuspDiskCutRadius_lt_one hR)
      have hP := mul_le_mul_of_nonneg_left h.le hr.1
      exact (show 0 < 1 - r ^ 2 by nlinarith).ne'
    have hA : Continuous (fun r : ℝ => 1 - r ^ 2) := by fun_prop
    have hW : ContinuousOn (fun r : ℝ => 4 / (1 - r ^ 2) ^ 2) (Icc 0 (cuspDiskCutRadius R)) :=
      continuousOn_const.div (hA.pow 2).continuousOn (fun r hr => pow_ne_zero 2 (hDen r hr))
    obtain ⟨C,hC⟩ := hb
    obtain ⟨D,hD⟩ := (isCompact_Icc.image_of_continuousOn hW.norm).bddAbove
    refine ⟨D*C,fun r hr => ?_⟩
    unfold a cuspDiskRadialProfile
    rw [norm_mul,Complex.norm_real]
    exact mul_le_mul (hD ⟨r,hr,rfl⟩) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hD ⟨r,hr,rfl⟩))
  unfold cuspRadialSmoothing
  rw [cuspDiskChart_integral z]
  have hInv :
      (∫ w in cuspUnitDisk, (4 / (1 - normSq w) ^ 2 : ℝ) •
        (k (cuspRadialArgument z.re z.im (UpperHalfPlane.ofComplex (cuspDiskChart z w)).re
          (UpperHalfPlane.ofComplex (cuspDiskChart z w)).im) *
          F (UpperHalfPlane.ofComplex (cuspDiskChart z w)))) =
      ∫ w in cuspUnitDisk, a ‖w‖ * cuspDiskLift F z w := by
    apply setIntegral_congr_fun isOpen_cuspUnitDisk.measurableSet
    intro w hw
    have hChart : 0 < (cuspDiskChart z w).im := cuspDiskChart_maps z hw
    dsimp only
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hChart, cuspDiskChart_radialArgument z hw]
    simp only [a, cuspDiskRadialProfile, cuspDiskLift, Function.comp_apply,
      UpperHalfPlane.ofComplex_apply_of_im_pos hChart, Complex.normSq_eq_norm_sq,
      Complex.real_smul, mul_assoc]
  rw [hInv]
  let D := Metric.closedBall (0 : ℂ) (cuspDiskCutRadius R)
  have hSub : D ⊆ cuspUnitDisk := by
    intro w hw
    change ‖w‖ < 1
    have h : ‖w‖ ≤ cuspDiskCutRadius R := by simpa [D, Metric.mem_closedBall, dist_zero_right] using hw
    exact h.trans_lt (cuspDiskCutRadius_lt_one hR)
  have hRestrict : (∫ w in cuspUnitDisk, a ‖w‖ * cuspDiskLift F z w) = ∫ w in D, a ‖w‖ * cuspDiskLift F z w := by
    rw [← integral_indicator isOpen_cuspUnitDisk.measurableSet, ← integral_indicator Metric.isClosed_closedBall.measurableSet]
    apply integral_congr_ae
    filter_upwards with w
    by_cases hw : w ∈ D
    · rw [indicator_of_mem hw, indicator_of_mem (hSub hw)]
    · rw [indicator_of_notMem hw]
      by_cases hw' : w ∈ cuspUnitDisk
      · have hr : cuspDiskCutRadius R < ‖w‖ := lt_of_not_ge (by
          simpa [D, Metric.mem_closedBall, dist_zero_right] using hw)
        rw [indicator_of_mem hw', show a ‖w‖ = 0 from cuspDiskRadialProfile_vanish hR hCut hr hw', zero_mul]
      · rw [indicator_of_notMem hw']
  rw [hRestrict]
  exact integral_radial_disk_polar (cuspDiskCutRadius_lt_one hR) haa hab (cuspDiskLift_contDiffOn hF z).continuousOn

 
 
theorem cuspRadialSmoothing_proportional {k : ℝ → ℂ} (hk : Measurable k) (hb : ∃ C, ∀ t, ‖k t‖ ≤ C) {R : ℝ} (hR : 1 ≤ R)
    (hCut : ∀ t > R, k t = 0) {F G : ℍ → ℂ}
    (hF : ContDiffOn ℝ 2 (F ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im})
    (hG : ContDiffOn ℝ 2 (G ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im})
    {E : ℝ} (hE : 0 ≤ E) (hFE : ∀ w : ℍ, cuspPositiveLaplacianAt F w = E • F w)
    (hGE : ∀ w : ℍ, cuspPositiveLaplacianAt G w = E • G w) (z Z : ℍ) :
    cuspRadialSmoothing k F z * G Z = cuspRadialSmoothing k G Z * F z := by
  rw [cuspRadialSmoothing_eq_diskMean hk hb hR hCut hF z, cuspRadialSmoothing_eq_diskMean hk hb hR hCut hG Z]
  rw [smul_mul_assoc, smul_mul_assoc]
  congr 1
  rw [← integral_mul_const, ← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  have hw : (r : ℂ) ∈ cuspUnitDisk := by
    change ‖(r : ℂ)‖ < 1
    rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact hr.2.trans_lt (cuspDiskCutRadius_lt_one hR)
  have hEq (H : ℍ → ℂ) (hH : ContDiffOn ℝ 2 (H ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im})
      (hHE : ∀ w : ℍ, cuspPositiveLaplacianAt H w = E • H w) (p : ℍ) (w : ℂ) (hw' : w ∈ cuspUnitDisk) :
      (-((1 - normSq w) ^ 2 / 4) : ℝ) • complexPlaneSecondTrace (cuspDiskLift H p) w =
        E • cuspDiskLift H p w := by
    rw [cuspDiskLift, cuspDiskChart_laplacian H hH p hw', hHE]
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos (cuspDiskChart_maps p hw')]
  have h := cuspDiskAverage_proportional (cuspDiskLift_contDiffOn hF z) (cuspDiskLift_contDiffOn hG Z)
    hE (hEq F hF hFE z) (hEq G hG hGE Z) hw
  rw [cuspDiskLift_zero, cuspDiskLift_zero] at h
  dsimp only
  rw [mul_assoc, h, ← mul_assoc]

end
end Goldbach.Dyadic2k.HighModulus.R13Spec
end

/- Source module R13SpecHeightEigenfunction

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Spec
open R9MS

open Complex Filter Set
open scoped Topology UpperHalfPlane

noncomputable section

private def heightBase (s : ℂ) (y : ℝ) : ℂ := Complex.exp (s * (Real.log y : ℂ))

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

private def heightBaseFirst (s : ℂ) (y : ℝ) : ℂ := s * heightBase s y / (y : ℂ)

private def heightBaseSecond (s : ℂ) (y : ℝ) : ℂ := s * (s - 1) * heightBase s y / (y : ℂ) ^ 2

private theorem heightBase_hasDerivAt (s : ℂ) {y : ℝ} (hy : 0 < y) :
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

private theorem heightBaseFirst_hasDerivAt (s : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (heightBaseFirst s) (heightBaseSecond s y) y := by
  have hNum := (heightBase_hasDerivAt s hy).const_mul s
  have hD : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 y := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  convert hNum.div hD (Complex.ofReal_ne_zero.mpr hy.ne') using 1
  · rfl
  · unfold heightBaseSecond heightBaseFirst
    field_simp [Complex.ofReal_ne_zero.mpr hy.ne']

private theorem heightBase_contDiffOn (s : ℂ) : ContDiffOn ℝ 2 (heightBase s) (Ioi 0) := by
  have hLog : ContDiffOn ℝ 2 Real.log (Ioi 0) := fun y hy =>
    (Real.contDiffAt_log.mpr (ne_of_gt hy)).contDiffWithinAt
  have hC : ContDiffOn ℝ 2 (fun y : ℝ => (Real.log y : ℂ)) (Ioi 0) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hLog
  have hE : ContDiff ℂ 2 Complex.exp := Complex.contDiff_exp
  exact (hE.restrict_scalars ℝ).comp_contDiffOn (contDiffOn_const.mul hC)

private theorem cuspHeightEigenfunction_eqOn (s : ℂ) :
    EqOn (cuspHeightEigenfunction s ∘ UpperHalfPlane.ofComplex) (fun w : ℂ => heightBase s w.im)
      {w : ℂ | 0 < w.im} := by
  intro w hw
  change 0 < w.im at hw
  simp [cuspHeightEigenfunction, UpperHalfPlane.ofComplex_apply_of_im_pos hw]

theorem cuspHeightEigenfunction_contDiffOn (s : ℂ) :
    ContDiffOn ℝ 2 (cuspHeightEigenfunction s ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im} :=
  ((heightBase_contDiffOn s).comp Complex.imCLM.contDiff.contDiffOn (fun _ hw => hw)).congr
    (cuspHeightEigenfunction_eqOn s)

theorem cuspHeightEigenfunction_at_i (s : ℂ) : cuspHeightEigenfunction s UpperHalfPlane.I = 1 := by
  simp [cuspHeightEigenfunction, heightBase]

private theorem heightChart_first (s : ℂ) {w : ℂ} (hw : 0 < w.im) (v : ℂ) :
    fderiv ℝ (cuspHeightEigenfunction s ∘ UpperHalfPlane.ofComplex) w v =
      v.im • heightBaseFirst s w.im := by
  have hOpen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hEq : (cuspHeightEigenfunction s ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 w]
      (heightBase s ∘ Complex.im) := by
    filter_upwards [hOpen.mem_nhds (show w ∈ {w : ℂ | 0 < w.im} from hw)] with u hu
    exact cuspHeightEigenfunction_eqOn s hu
  have hD := (heightBase_hasDerivAt s hw).hasFDerivAt.comp w Complex.imCLM.hasFDerivAt
  rw [hEq.fderiv_eq, hD.fderiv]
  rfl

private theorem heightChart_trace (s : ℂ) {w : ℂ} (hw : 0 < w.im) :
    complexPlaneSecondTrace (cuspHeightEigenfunction s ∘ UpperHalfPlane.ofComplex) w = heightBaseSecond s w.im := by
  have hOpen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hEq (v : ℂ) : (fun u => fderiv ℝ (cuspHeightEigenfunction s ∘ UpperHalfPlane.ofComplex) u v) =ᶠ[𝓝 w]
      (fun u : ℂ => v.im • heightBaseFirst s u.im) := by
    filter_upwards [hOpen.mem_nhds (show w ∈ {w : ℂ | 0 < w.im} from hw)] with u hu
    exact heightChart_first s hu v
  have hD := (heightBaseFirst_hasDerivAt s hw).hasFDerivAt.comp w Complex.imCLM.hasFDerivAt
  have h1 : fderiv ℝ (fun u => fderiv ℝ (cuspHeightEigenfunction s ∘ UpperHalfPlane.ofComplex) u 1) w 1 = 0 := by
    rw [(hEq 1).fderiv_eq]
    simp only [Complex.one_im, zero_smul, fderiv_const_apply, zero_apply]
  have hI : fderiv ℝ (fun u => fderiv ℝ (cuspHeightEigenfunction s ∘ UpperHalfPlane.ofComplex) u I) w I =
      heightBaseSecond s w.im := by
    rw [(hEq I).fderiv_eq]
    simp only [Complex.I_im, one_smul]
    change fderiv ℝ (heightBaseFirst s ∘ Complex.im) w I = _
    rw [hD.fderiv]
    change (1 : ℝ) • heightBaseSecond s w.im = _
    exact one_smul _ _
  rw [complexPlaneSecondTrace, h1, hI, zero_add]

theorem cuspHeightEigenfunction_laplacian (s : ℂ) (z : ℍ) :
    cuspPositiveLaplacianAt (cuspHeightEigenfunction s) z = s * (1 - s) * cuspHeightEigenfunction s z := by
  change (-(z.im ^ 2) : ℝ) • complexPlaneSecondTrace (cuspHeightEigenfunction s ∘ UpperHalfPlane.ofComplex) z = _
  rw [heightChart_trace s z.im_pos]
  change (-(z.im ^ 2) : ℝ) • heightBaseSecond s z.im = s * (1 - s) * heightBase s z.im
  rw [Complex.real_smul]
  unfold heightBaseSecond
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr z.im_pos.ne']
  ring

end
end Goldbach.Dyadic2k.HighModulus.R13Spec
end

/- Source module R13SpecSelbergMultiplier

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Spec
open R9MS

open Complex Set
open scoped UpperHalfPlane

noncomputable section

def cuspSelbergMultiplier (k : ℝ → ℂ) (s : ℂ) : ℂ :=
  cuspRadialSmoothing k (cuspHeightEigenfunction s) UpperHalfPlane.I

theorem cuspRadialSmoothing_eq_selbergMultiplier {k : ℝ → ℂ} (hk : Measurable k) (hb : ∃ C, ∀ t, ‖k t‖ ≤ C)
    {R : ℝ} (hR : 1 ≤ R) (hCut : ∀ t > R, k t = 0) {F : ℍ → ℂ}
    (hF : ContDiffOn ℝ 2 (F ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im})
    {E : ℝ} (hE : 0 ≤ E) (hFE : ∀ w : ℍ, cuspPositiveLaplacianAt F w = E • F w)
    (s : ℂ) (hs : s * (1 - s) = (E : ℂ)) (z : ℍ) :
    cuspRadialSmoothing k F z = cuspSelbergMultiplier k s * F z := by
  have hGE (w : ℍ) : cuspPositiveLaplacianAt (cuspHeightEigenfunction s) w = E • cuspHeightEigenfunction s w := by
    rw [cuspHeightEigenfunction_laplacian, hs, Complex.real_smul]
  have h := cuspRadialSmoothing_proportional hk hb hR hCut hF (cuspHeightEigenfunction_contDiffOn s)
    hE hFE hGE z UpperHalfPlane.I
  simpa only [cuspHeightEigenfunction_at_i, mul_one, cuspSelbergMultiplier] using h

end
end Goldbach.Dyadic2k.HighModulus.R13Spec
end

/- Source module R13SpecSelbergAbel

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Spec
open R9MS

open Complex MeasureTheory Set
open scoped UpperHalfPlane

noncomputable section

def cuspSelbergAbelProfile (k : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∫ v : ℝ, k (1 + 2 * (v ^ 2 + Real.sinh (u / 2) ^ 2))

private theorem cuspSelberg_x_change (k : ℝ → ℂ) (s : ℂ) {y : ℝ} (hy : 0 < y) :
    (∫ x : ℝ, k (cuspRadialArgument UpperHalfPlane.I.re UpperHalfPlane.I.im
        (R13Mass.upperFromCoordinates (x, y)).re (R13Mass.upperFromCoordinates (x, y)).im) *
      cuspHeightEigenfunction s (R13Mass.upperFromCoordinates (x, y))) =
    (2 * Real.sqrt y : ℝ) • (Complex.exp (s * (Real.log y : ℂ)) *
      ∫ v : ℝ, k (1 + 2 * (v ^ 2 + ((y - 1) / (2 * Real.sqrt y)) ^ 2))) := by
  let F (x : ℝ) := k (cuspRadialArgument UpperHalfPlane.I.re UpperHalfPlane.I.im
        (R13Mass.upperFromCoordinates (x, y)).re (R13Mass.upperFromCoordinates (x, y)).im) *
      cuspHeightEigenfunction s (R13Mass.upperFromCoordinates (x, y))
  let B := 2 * Real.sqrt y
  have hB : 0 < B := by dsimp only [B]; positivity
  have hScale := Measure.integral_comp_mul_left F B
  rw [abs_of_pos (inv_pos.mpr hB)] at hScale
  have hScale' : (∫ x : ℝ, F x) = B • ∫ v : ℝ, F (B * v) := by
    rw [hScale, smul_smul, mul_inv_cancel₀ hB.ne', one_smul]
  have hPt (v : ℝ) : F (B * v) = Complex.exp (s * (Real.log y : ℂ)) *
      k (1 + 2 * (v ^ 2 + ((y - 1) / (2 * Real.sqrt y)) ^ 2)) := by
    dsimp only [F]
    rw [show R13Mass.upperFromCoordinates (B * v, y) = (⟨⟨B * v, y⟩, hy⟩ : ℍ) from
      UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨B * v, y⟩) hy, cuspHeightEigenfunction_apply]
    change k (cuspRadialArgument 0 1 (B * v) y) * Complex.exp (s * (Real.log y : ℂ)) = _
    rw [mul_comm (k _)]
    congr 1
    unfold cuspRadialArgument
    dsimp only [B]
    simp only [div_pow, mul_pow, Real.sq_sqrt hy.le]
    field_simp [hy.ne']
    ring_nf
    rw [Real.sq_sqrt hy.le]
    ring
  change (∫ x : ℝ, F x) = B • _
  rw [hScale']
  simp_rw [hPt, integral_const_mul]

private theorem exp_half_sq (u : ℝ) : Real.exp (u / 2) ^ 2 = Real.exp u := by
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

private theorem sqrt_exp_eq_exp_half (u : ℝ) : Real.sqrt (Real.exp u) = Real.exp (u / 2) := by
  rw [← exp_half_sq u, Real.sqrt_sq (Real.exp_pos _).le]

private theorem cuspSelberg_sinh_quotient (u : ℝ) :
    (Real.exp u - 1) / (2 * Real.sqrt (Real.exp u)) = Real.sinh (u / 2) := by
  rw [sqrt_exp_eq_exp_half, Real.sinh_eq, ← exp_half_sq u, Real.exp_neg]
  field_simp [Real.exp_ne_zero]

  
theorem cuspSelbergMultiplier_eq_abel_of_integrable (k : ℝ → ℂ) (s : ℂ)
    (hF : Integrable (fun w : ℍ => k (cuspRadialArgument UpperHalfPlane.I.re UpperHalfPlane.I.im w.re w.im) *
      cuspHeightEigenfunction s w)) :
    cuspSelbergMultiplier k s =
      2 * ∫ u : ℝ, Complex.exp ((s - 1 / 2) * (u : ℂ)) * cuspSelbergAbelProfile k u := by
  let F (w : ℍ) := k (cuspRadialArgument UpperHalfPlane.I.re UpperHalfPlane.I.im w.re w.im) *
    cuspHeightEigenfunction s w
  change (∫ w : ℍ, F w) = _
  rw [R13Mass.hyperbolic_integral_horizontal F hF]
  let G (y : ℝ) := (y ^ 2)⁻¹ • ∫ x : ℝ, F (R13Mass.upperFromCoordinates (x, y))
  have hExp := integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ
    (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt) (Real.exp_monotone.monotoneOn univ) G
  rw [image_univ, Real.range_exp, setIntegral_univ] at hExp
  change (∫ y in Ioi (0 : ℝ), G y) = _
  rw [hExp, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with u
  change Real.exp u • ((Real.exp u ^ 2)⁻¹ •
    ∫ x : ℝ, F (R13Mass.upperFromCoordinates (x, Real.exp u))) = _
  rw [show (∫ x : ℝ, F (R13Mass.upperFromCoordinates (x, Real.exp u))) = _ from
    cuspSelberg_x_change k s (Real.exp_pos u), Real.log_exp, cuspSelberg_sinh_quotient]
  rw [smul_smul, smul_smul, Complex.real_smul, sqrt_exp_eq_exp_half]
  change _ * (Complex.exp (s * (u : ℂ)) * cuspSelbergAbelProfile k u) = _
  have hScale : Real.exp u * (Real.exp u ^ 2)⁻¹ * (2 * Real.exp (u / 2)) =
      2 * Real.exp (-(u / 2)) := by
    rw [Real.exp_neg, ← exp_half_sq u]
    field_simp [Real.exp_ne_zero]
  rw [hScale, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_ofNat]
  have hPhase : Complex.exp (-((u : ℂ) / 2)) * Complex.exp (s * (u : ℂ)) =
      Complex.exp ((s - 1 / 2) * (u : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [← mul_assoc, mul_assoc (2 : ℂ), hPhase, mul_assoc]

end
end Goldbach.Dyadic2k.HighModulus.R13Spec
end

/- Source module R13SpecHeightNorm

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Spec
open R9MS Complex MeasureTheory Set Filter BilateralLocal.Petersson
open scoped SchwartzMap UpperHalfPlane ENNReal
noncomputable section

def shift (k : ℝ → ℂ) (r : ℝ) := k ((r-1)/2)

theorem shift_meas {k : ℝ → ℂ} (h : Measurable k) : Measurable (shift k) := by
  unfold shift
  fun_prop

theorem height_power_le {s : ℂ} (hl : 0 ≤ s.re) (hr : s.re ≤ 1) (w : ℍ) :
    ‖cuspHeightEigenfunction s w‖ ≤ 1+w.im := by
  rw [cuspHeightEigenfunction_apply,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  have hy := w.im_pos
  rcases le_total w.im 1 with h|h
  · have h' := mul_nonpos_of_nonneg_of_nonpos hl (Real.log_nonpos hy.le h)
    exact (Real.exp_le_one_iff.mpr h').trans (by linarith)
  · have h' := mul_le_mul_of_nonneg_right hr (Real.log_nonneg h)
    rw [one_mul] at h'
    have hh := Real.exp_le_exp.mpr h'
    rw [Real.exp_log hy] at hh
    linarith

theorem euclidean_weight_le (x y : ℝ) (hy : 0 < y) :
    (1+y)/(x^2+(1+y)^2)^2 ≤ ((1:ℝ)+‖(x,y)‖^2)^((-3:ℝ)/2) := by
  let A := x^2+(1+y)^2
  have hA : 0 < A := by unfold A; positivity
  have hB : 1+‖(x,y)‖^2 ≤ A := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    unfold A
    cases le_total |x| |y| with
    | inl h => rw [max_eq_right h,sq_abs]; nlinarith [sq_nonneg x]
    | inr h => rw [max_eq_left h,sq_abs]; nlinarith [sq_nonneg y]
  have hY : 1+y ≤ Real.sqrt A := by
    exact (Real.le_sqrt (by positivity) hA.le).mpr (le_add_of_nonneg_left (sq_nonneg _))
  refine (div_le_div_of_nonneg_right hY (sq_nonneg A)).trans ?_
  have he : Real.sqrt A / A^2 = A ^ ((-3:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow,show A^2=A^((2:ℕ):ℝ) from (Real.rpow_natCast A 2).symm,
      ← Real.rpow_sub hA]
    norm_num
  rw [he]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hB (by norm_num)

theorem height_kernel_pointwise {k : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hk : ∀ t ≥ (0:ℝ), (1+t)^2 * ‖k t‖ ≤ C) {s : ℂ} (hl : 0 ≤ s.re) (hr : s.re ≤ 1)
    (w : ℍ) :
    (w.im^2)⁻¹ * ‖shift k (r11SpecD UpperHalfPlane.I w) * cuspHeightEigenfunction s w‖ ≤
      (16*C) * ((1:ℝ)+‖upperCoordinates w‖^2)^((-3:ℝ)/2) := by
  let A := w.re^2+(1+w.im)^2
  have hy := w.im_pos
  have hA : 0 < A := by unfold A; positivity
  let t := (r11SpecD UpperHalfPlane.I w-1)/2
  have ht : 0 ≤ t := by unfold t; linarith [r11_spec_D_ge UpperHalfPlane.I w]
  have hT : 1+t = A/(4*w.im) := by
    change 1 + (cuspRadialArgument 0 1 w.re w.im - 1)/2 = _
    unfold cuspRadialArgument A
    field_simp
    ring
  have h : ‖k t‖ ≤ C/(A/(4*w.im))^2 := by
    rw [le_div_iff₀ (by positivity),← hT,mul_comm]
    exact hk t ht
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul h (height_power_le hl hr w) (norm_nonneg _) (by positivity))
    (by positivity : 0 ≤ (w.im^2)⁻¹)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (euclidean_weight_le w.re w.im hy)
    (by positivity : (0:ℝ) ≤ 16*C))
  change _ ≤ 16*C*((1+w.im)/A^2)
  exact le_of_eq (by field_simp; ring)

end
end Goldbach.Dyadic2k.HighModulus.R13Spec
end

/- Source module R13SpecHeightInt

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Spec
open R9MS Complex MeasureTheory Set Filter BilateralLocal.Petersson
open scoped SchwartzMap UpperHalfPlane ENNReal ComplexConjugate
noncomputable section

theorem height_strip {s : ℂ} {E : ℝ} (hE : 0 ≤ E) (hs : s*(1-s) = (E:ℂ)) :
    0 ≤ s.re ∧ s.re ≤ 1 := by
  have h := congrArg Complex.re hs
  have h' := congrArg Complex.im hs
  simp only [Complex.mul_re,Complex.sub_re,Complex.one_re,Complex.ofReal_re,
    Complex.mul_im,Complex.sub_im,Complex.one_im,Complex.ofReal_im] at h h'
  have hp : s.im * (1 - 2*s.re) = 0 := by linarith
  rcases mul_eq_zero.mp hp with hp|hp
  · rw [hp] at h
    constructor <;> nlinarith
  · constructor <;> linarith

theorem height_kernel_int {k : ℝ → ℂ} (hk : R12SpecDecay k)
    {s : ℂ} {E : ℝ} (hE : 0 ≤ E) (hs : s*(1-s) = (E:ℂ)) :
    Integrable (fun w : ℍ => shift k (r11SpecD UpperHalfPlane.I w) * cuspHeightEigenfunction s w) := by
  let f (w : ℍ) := shift k (r11SpecD UpperHalfPlane.I w) * cuspHeightEigenfunction s w
  have hm : Measurable f := by
    have hc := r11_spec_D_cont.comp ((continuous_const (y:=UpperHalfPlane.I)).prodMk continuous_id)
    simp only [Function.comp_def,id_eq] at hc
    exact ((shift_meas hk.1).comp hc.measurable).mul (cuspHeightEigenfunction_continuous s).measurable
  obtain ⟨C,hC,h⟩ := hk.2
  obtain ⟨hl,hr⟩ := height_strip hE hs
  have hM : MeasurableSet (upperCoordinates '' (Set.univ : Set ℍ)) := by
    have he : upperCoordinates '' (Set.univ : Set ℍ) = {p : ℝ × ℝ | 0 < p.2} := by
      ext p
      constructor
      · rintro ⟨w,_,rfl⟩
        exact w.im_pos
      · intro hp
        exact ⟨horocyclePoint p.1 p.2 hp,mem_univ _,rfl⟩
    rw [he]
    exact (isOpen_lt continuous_const continuous_snd).measurableSet
  let W (p : ℝ × ℝ) := (16*C)*((1:ℝ)+‖p‖^2)^((-3:ℝ)/2)
  have hW : Integrable W :=
    (integrable_rpow_neg_one_add_norm_sq (E:=ℝ × ℝ) (r:=3) (by simp [Module.finrank_prod]; norm_num)).const_mul _
  change Integrable f
  refine ⟨hm.aestronglyMeasurable,?_⟩
  unfold HasFiniteIntegral
  rw [← setLIntegral_univ,hyperbolic_setLIntegral_coordinates MeasurableSet.univ _ hm.eNorm]
  refine lt_of_le_of_lt ?_ (hW.integrableOn (s:=upperCoordinates '' (Set.univ:Set ℍ))).hasFiniteIntegral
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hM] with p hp
  obtain ⟨w,_,rfl⟩ := hp
  rw [upperFromCoordinates_upperCoordinates,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((height_kernel_pointwise hC h hl hr w).trans (le_abs_self _))

theorem conj_decay {k : ℝ → ℂ} (hk : R12SpecDecay k) : R12SpecDecay (fun t => conj (k t)) := by
  obtain ⟨C,hC,h⟩ := hk.2
  refine ⟨Complex.continuous_conj.measurable.comp hk.1,C,hC,fun t ht => ?_⟩
  rw [Complex.norm_conj]
  exact h t ht

end
end Goldbach.Dyadic2k.HighModulus.R13Spec
end

/- Source module R13SpecLimit

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Spec
open R9MS Complex MeasureTheory Set Filter BilateralLocal.Petersson
open scoped UpperHalfPlane Topology
noncomputable section

def trunc (k : ℝ → ℂ) (n : ℕ) := (Icc 1 ((n:ℝ)+1)).indicator (shift k)

theorem trunc_meas {k : ℝ → ℂ} (hk : R12SpecDecay k) (n : ℕ) :
    Measurable (trunc k n) :=
  (shift_meas hk.1).indicator measurableSet_Icc

theorem trunc_bound {k : ℝ → ℂ} (hk : R12SpecDecay k) (n : ℕ) :
    ∃ C, ∀ t, ‖trunc k n t‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := hk.2
  refine ⟨C,fun t => ?_⟩
  unfold trunc
  by_cases ht : t ∈ Icc 1 ((n:ℝ)+1)
  · rw [indicator_of_mem ht]
    have ht' : 0 ≤ (t-1)/2 := by linarith [ht.1]
    exact (le_mul_of_one_le_left (norm_nonneg _) (by nlinarith : 1 ≤ (1+(t-1)/2)^2)).trans (h _ ht')
  · rw [indicator_of_notMem ht,norm_zero]
    exact hC

theorem trunc_above (k : ℝ → ℂ) (n : ℕ) (t : ℝ) (ht : n+1 < t) : trunc k n t = 0 :=
  indicator_of_notMem (fun h : t ∈ Icc 1 ((n:ℝ)+1) => (not_le.mpr ht) h.2) _

theorem trunc_lim (k : ℝ → ℂ) (F : ℍ → ℂ) (z : ℍ)
    (hi : Integrable (fun w => shift k (r11SpecD z w)*F w)) :
    Tendsto (fun n => cuspRadialSmoothing (trunc k n) F z) atTop
      (𝓝 (cuspRadialSmoothing (shift k) F z)) := by
  let A (n : ℕ) := {w : ℍ | r11SpecD z w ≤ (n:ℝ)+1}
  have hM (n) : MeasurableSet (A n) := by
    have hc := r11_spec_D_cont.comp ((continuous_const (y:=z)).prodMk continuous_id)
    simp only [Function.comp_def,id_eq] at hc
    exact measurableSet_le hc.measurable measurable_const
  have hmono : Monotone A := by
    intro n l h w hw
    exact (show r11SpecD z w ≤ (n:ℝ)+1 from hw).trans (add_le_add_left (Nat.cast_le.mpr h) _)
  have hAll : (⋃ n, A n) = univ := by
    apply eq_univ_of_forall
    intro w
    obtain ⟨n,hn⟩ := exists_nat_gt (r11SpecD z w)
    exact mem_iUnion.mpr ⟨n,show r11SpecD z w ≤ (n:ℝ)+1 by linarith⟩
  let f (w : ℍ) := shift k (r11SpecD z w)*F w
  have he (n) : cuspRadialSmoothing (trunc k n) F z = ∫ w in A n, f w := by
    rw [← integral_indicator (hM n)]
    apply integral_congr_ae
    filter_upwards with w
    change trunc k n (r11SpecD z w)*F w = _
    have h : r11SpecD z w ∈ Icc 1 ((n:ℝ)+1) ↔ w ∈ A n :=
      ⟨fun H => H.2,fun H => ⟨r11_spec_D_ge z w,H⟩⟩
    by_cases hw : w ∈ A n
    · rw [trunc,indicator_of_mem (h.mpr hw),indicator_of_mem hw]
    · rw [trunc,indicator_of_notMem (mt h.mp hw),indicator_of_notMem hw,zero_mul]
  have h := tendsto_setIntegral_of_monotone hM hmono hi.integrableOn
  rw [hAll,setIntegral_univ] at h
  simp_rw [he]
  exact h

theorem smoothing_eq {k : ℝ → ℂ} (hk : R12SpecDecay k)
    {F : ℍ → ℂ} (hF : ContDiffOn ℝ 2 (F ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im})
    {E : ℝ} (hE : 0 ≤ E) (hFE : ∀ w : ℍ, cuspPositiveLaplacianAt F w = E • F w)
    (s : ℂ) (hs : s*(1-s) = (E:ℂ)) (z : ℍ)
    (hi : Integrable (fun w => shift k (r11SpecD z w)*F w)) :
    cuspRadialSmoothing (shift k) F z = cuspSelbergMultiplier (shift k) s * F z := by
  have hh := (trunc_lim k (cuspHeightEigenfunction s) UpperHalfPlane.I
    (height_kernel_int hk hE hs)).mul_const (F z)
  refine tendsto_nhds_unique (trunc_lim k F z hi) (hh.congr ?_)
  intro n
  exact (cuspRadialSmoothing_eq_selbergMultiplier (trunc_meas hk n) (trunc_bound hk n)
    (by linarith [Nat.cast_nonneg (α:=ℝ) n] : 1 ≤ (n:ℝ)+1) (trunc_above k n) hF hE hFE s hs z).symm

end
end Goldbach.Dyadic2k.HighModulus.R13Spec
end

/- Source module R13SpecAbel

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Spec
open R9MS Complex MeasureTheory Set Filter BilateralLocal.Petersson
open scoped UpperHalfPlane Topology ComplexConjugate
noncomputable section

def parameter (t : ℂ) := (1/2:ℂ)-I*conj t

theorem parameter_eigen {t : ℂ} {E : ℝ} (ht : (1/4:ℂ)+t^2 = (E:ℂ)) :
    parameter t * (1 - parameter t) = (E:ℂ) := by
  have h := congrArg (starRingEnd ℂ) ht
  simp only [map_add,map_pow,map_div₀,map_one,conj_ofReal] at h
  rw [show conj (4:ℂ) = 4 by simpa only [Complex.ofReal_ofNat] using Complex.conj_ofReal 4] at h
  rw [← h]
  unfold parameter
  linear_combination -(conj t)^2 * Complex.I_sq

theorem abel_profile (k : ℝ → ℂ) (u : ℝ) :
    conj (cuspSelbergAbelProfile (shift (fun x => conj (k x))) u) =
      kuzAbelSlice k (Real.sinh (u/2)) := by
  unfold cuspSelbergAbelProfile shift kuzAbelSlice
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  rw [starRingEnd_self_apply]
  congr 1
  ring

theorem abel_eq {k : ℝ → ℂ} (hk : R12SpecDecay k)
    {t : ℂ} {E : ℝ} (hE : 0 ≤ E) (ht : (1/4:ℂ)+t^2 = (E:ℂ)) :
    conj (cuspSelbergMultiplier (shift (fun x => conj (k x))) (parameter t)) = r12Abel k t := by
  rw [cuspSelbergMultiplier_eq_abel_of_integrable _ _ (height_kernel_int (conj_decay hk) hE
    (parameter_eigen ht)),map_mul,← integral_conj]
  let F (v : ℝ) := Complex.exp (2*I*t*(v:ℂ)) * kuzAbelSlice k (Real.sinh v)
  have he (u : ℝ) : conj (Complex.exp ((parameter t - 1/2)*(u:ℂ)) *
      cuspSelbergAbelProfile (shift (fun x => conj (k x))) u) = F (u/2) := by
    rw [map_mul,abel_profile,← Complex.exp_conj]
    unfold F parameter
    congr 2
    simp only [map_mul,map_div₀,map_sub,map_one,Complex.conj_I,starRingEnd_self_apply,
      show conj (2:ℂ)=2 by simpa only [Complex.ofReal_ofNat] using Complex.conj_ofReal 2,Complex.conj_ofReal,Complex.ofReal_div,Complex.ofReal_ofNat]
    ring
  simp_rw [he]
  rw [Measure.integral_comp_div F,abs_of_pos (by norm_num : (0:ℝ)<2),Complex.real_smul,
    Complex.ofReal_ofNat,show conj (2:ℂ)=2 by simpa only [Complex.ofReal_ofNat] using Complex.conj_ofReal 2]
  change _ = 4*∫ v, F v
  ring

end
end Goldbach.Dyadic2k.HighModulus.R13Spec
end

/- Source module R13SpecCoeff

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Spec
open R9MS Complex MeasureTheory Set Filter BilateralLocal.Petersson
open scoped UpperHalfPlane Topology ComplexConjugate
noncomputable section

theorem cont {F : ℍ → ℂ}
    (hF : ContDiffOn ℝ 2 (F ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im}) :
    Continuous F := by
  simpa only [Function.comp_def, UpperHalfPlane.ofComplex_apply] using
    hF.continuousOn.comp_continuous UpperHalfPlane.continuous_coe (fun z => z.im_pos)

theorem conj_int {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : X → ℂ}
    (hi : Integrable F μ) : Integrable (fun x => conj (F x)) μ :=
  hi.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hi.aestronglyMeasurable)
    (Eventually.of_forall fun x => (Complex.norm_conj (F x)).le)

theorem coeff {N : ℕ} {k : ℝ → ℂ} (hk : R12SpecDecay k)
    {F : ℍ → ℂ} (hF : ContDiffOn ℝ 2 (F ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im})
    (ha : ∀ γ : Gamma0Perm N, ∀ w, F (γ • w) = F w) (hi : Integrable F (levelMeasure N))
    {E : ℝ} (hE : 0 ≤ E) (hFE : ∀ w : ℍ, cuspPositiveLaplacianAt F w = E • F w)
    {t : ℂ} (ht : (1/4:ℂ)+t^2 = (E:ℂ)) (z : ℍ) :
    R13.coeff N (r11SpecOrbit N k z) F = r12Abel k t * conj (F z) := by
  have hU := r12_spec_unfold N hk z (F:=fun w => conj (F w))
    (Complex.continuous_conj.measurable.comp (cont hF).measurable) (conj_int hi)
    (fun γ w => congrArg (starRingEnd ℂ) (ha γ w))
  have he (w : ℍ) : conj (k ((r11SpecD w z-1)/2)*conj (F w)) =
      shift (fun x => conj (k x)) (r11SpecD z w) * F w := by
    rw [map_mul,starRingEnd_self_apply]
    unfold shift r11SpecD
    rw [cuspRadialArgument_symm]
  have hJ : Integrable (fun w => shift (fun x => conj (k x)) (r11SpecD z w)*F w) :=
    (conj_int hU.1).congr (Eventually.of_forall he)
  have h := smoothing_eq (conj_decay hk) hF hE hFE (parameter t) (parameter_eigen ht) z hJ
  unfold R13.coeff
  rw [hU.2.2,← abel_eq hk hE ht,← map_mul,← h,cuspRadialSmoothing,← integral_conj]
  apply integral_congr_ae
  filter_upwards with w
  simpa only [r11SpecD,starRingEnd_self_apply] using congrArg (starRingEnd ℂ) (he w)

end
end Goldbach.Dyadic2k.HighModulus.R13Spec
end

