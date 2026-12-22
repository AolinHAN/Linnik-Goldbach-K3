import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part046


/- Source module R13SpecBranches

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Spec
open R9MS Complex MeasureTheory Set Filter BilateralLocal.Petersson
open scoped UpperHalfPlane Topology ComplexConjugate
noncomputable section

variable {N : ℕ} {k : ℝ → ℂ} {F : ℍ → ℂ}

theorem constant (N : ℕ) [NeZero N] (hk : R12SpecDecay k) (z : ℍ) :
    (∫ w, r11SpecOrbit N k z w ∂levelMeasure N) = r12Abel k (I/2) := by
  let _ := r12_spec_level_finite N
  have h : ∀ w, cuspPositiveLaplacianAt (fun _ => (1:ℂ)) w = (0:ℝ) • (1:ℂ) := by
    intro w
    simp [cuspPositiveLaplacianAt,Function.comp_def]
  have ht : (1/4:ℂ)+(I/2)^2 = ((0:ℝ):ℂ) := by
    rw [div_pow,Complex.I_sq,Complex.ofReal_zero]
    ring
  simpa only [R13.coeff,map_one,mul_one] using
    coeff hk (F:=fun _ => 1) contDiffOn_const (fun _ _ => rfl)
      (integrable_const (1:ℂ)) le_rfl h ht z

theorem ordinary (hk : R12SpecDecay k)
    (ha : ∀ γ : Gamma0Perm N, ∀ w, F (γ • w) = F w) (hi : Integrable F (levelMeasure N))
    {u : ℝ} (hF : ContDiffOn ℝ 2 (F ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im})
    (hFE : ∀ w, cuspPositiveLaplacianAt F w = (1/4+(u:ℂ)^2)*F w) (z : ℍ) :
    R13.coeff N (r11SpecOrbit N k z) F = r12Abel k u * conj (F z) := by
  have ht : (1/4:ℂ)+(u:ℂ)^2 = ((1/4+u^2:ℝ):ℂ) := by push_cast; rfl
  refine coeff hk hF ha hi (by positivity) ?_ ht z
  intro w
  rw [hFE,ht,Complex.real_smul]

theorem exceptional (hk : R12SpecDecay k)
    (ha : ∀ γ : Gamma0Perm N, ∀ w, F (γ • w) = F w) (hi : Integrable F (levelMeasure N))
    {a : ℝ} (h : 0 ≤ a ∧ a ≤ 1/2)
    (hF : ContDiffOn ℝ 2 (F ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im})
    (hFE : ∀ w, cuspPositiveLaplacianAt F w = (1/4-(a:ℂ)^2)*F w) (z : ℍ) :
    R13.coeff N (r11SpecOrbit N k z) F = r12Abel k (a*I) * conj (F z) := by
  have ht : (1/4:ℂ)+((a:ℂ)*I)^2 = ((1/4-a^2:ℝ):ℂ) := by
    rw [mul_pow,Complex.I_sq]
    push_cast
    ring
  have hE : 0 ≤ 1/4-a^2 := by nlinarith [h.1,h.2]
  refine coeff hk hF ha hi hE ?_ ht z
  intro w
  rw [hFE,Complex.real_smul]
  push_cast
  rfl

theorem gram_int [NeZero N] {ι : Type*} {f : ι → ℍ → ℂ}
    (h : R8MaassGram N f) (i : ι) : Integrable (f i) (levelMeasure N) := by
  let _ := r12_spec_level_finite N
  have hL : MemLp (f i) 2 (levelMeasure N) := by
    let S := ({i}:Set ι)
    let _ : Fintype S := (finite_singleton i).fintype
    exact r8_maass_lp (h.subfamily S) ⟨i,mem_singleton i⟩
  exact hL.integrable (by norm_num)

theorem physical (hk : R12SpecDecay k) {P Q : ℝ → ℍ → ℂ} {c : ℂ}
    (h : PhysicalPair N P Q c) {t : ℝ} (ht : 0 < t) (z : ℍ) :
    R13.coeff N (r11SpecOrbit N k z) (P t) = r12Abel k t * conj (P t z) := by
  have hi := h.integrable ht
  obtain ⟨_,_,_,hp⟩ := h
  obtain ⟨D,_,_⟩ := hp t t ht
  have hA := D.ambient t ⟨le_rfl,le_rfl⟩
  exact ordinary hk hA.invariant hi hA.smooth hA.eigen z

theorem wave {r s : ℕ} {ε : ℤ} (D : R9System r s ε)
    (hp : let _ := D.mΩ; D.w.PairInput PhysicalPair) (hk : R12SpecDecay k) (z : ℍ) :
    let _ := D.mΩ
    ∀ᵐ i ∂D.p.ν, R13.coeff (r*s) (r11SpecOrbit (r*s) k z) (D.w.F i) =
      R12.hC D k i * conj (D.w.F i z) := by
  let _ := D.mΩ
  filter_upwards [D.w.q.full] with i hi
  obtain ⟨c,t,ht,rfl⟩ := hi
  rw [R12.hC,(D.w.axis c t ht).1]
  exact physical hk (hp c c) ht z

end
end Goldbach.Dyadic2k.HighModulus.R13Spec
end

/- Source module R13SpecWaves

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Spec
open R9MS Complex MeasureTheory Set Filter BilateralLocal.Petersson
open scoped UpperHalfPlane ComplexConjugate
noncomputable section

variable {r s : ℕ} [NeZero (r*s)] {b d ε : ℤ}

theorem coefficients (M : R12Ortho.Maass r s) (hr : Odd r) (hs : Odd s) (he : |ε| = 1)
    (hO : ∀ i : M.I,
      ContDiffOn ℝ 2 (M.f i ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im} ∧
      ∀ z, cuspPositiveLaplacianAt (M.f i) z = (1/4+(M.u i:ℂ)^2)*M.f i z)
    (hE : ∀ i : M.E,
      ContDiffOn ℝ 2 (M.g i ∘ UpperHalfPlane.ofComplex) {w : ℂ | 0 < w.im} ∧
      ∀ z, cuspPositiveLaplacianAt (M.g i) z = (1/4-(M.a i:ℂ)^2)*M.g i z)
    {k : ℝ → ℂ} (hk : R12SpecDecay k) : R13.Coefficients (M.system hr hs he) k := by
  refine ⟨⟨_,constant (r*s) hk⟩,fun z i => ?_,fun z i => ?_,
    wave _ (M.pair hr hs he) hk⟩
  · exact ordinary hk (M.ordGram.inv i) (gram_int M.ordGram i) (hO i).1 (hO i).2 z
  · exact exceptional hk (M.excGram.inv i) (gram_int M.excGram i)
      ⟨(M.exceptional i).1.le,(M.exceptional i).2.le⟩ (hE i).1 (hE i).2 z

theorem waves {hr : (r:ℤ) ≠ 0} {hw : (r:ℤ)*1*d-(s:ℤ)*b*1=1} (V : R13Mass.Waves hr hw)
    (hr₀ : Odd r) (hs : Odd s) (he : |ε|=1) {k : ℝ → ℂ} (hk : R12SpecDecay k) :
    R13.Coefficients ((V.maass hr₀ hs).system hr₀ hs he) k :=
  coefficients (V.maass hr₀ hs) hr₀ hs he (V.ord_lap hr₀ hs) (V.exc_lap hr₀ hs) hk

end
end Goldbach.Dyadic2k.HighModulus.R13Spec
end

/- Source module R13Waves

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

open R13Mass

def WaveInputs : Prop :=
  ∀ r s : ℕ, ∀ hr : Odd r, ∀ hs : Odd s, r.Coprime s → ∀ [NeZero (r*s)],
    ∃ (b d : ℤ) (hr' : (r:ℤ) ≠ 0) (hw : (r:ℤ)*1*d-(s:ℤ)*b*1=1)
      (V : Waves hr' hw), ∀ ε : ℤ, ∀ he : |ε| = 1,
        Complete ((V.maass hr hs).system hr hs he)

theorem WaveInputs.resolve (h : WaveInputs) : Inputs := by
  intro r s hr hs hc h0
  obtain ⟨b,d,hr',hw,V,hV⟩ := h r s hr hs hc
  exact ⟨V.maass hr hs,fun ε he => ⟨hV ε he,fun _ hk => R13Spec.waves V hr hs he hk⟩⟩

end R13

theorem frozen_of_wave_resolution (hl : R13Transfer) (ht : R13.WaveInputs) : Frozen :=
  frozen_of_resolution hl ht.resolve

theorem frozen_of_wave_resolution_local (hl : R9Local) (ht : R13.WaveInputs) : Frozen :=
  frozen_of_kernel_local hl ht.resolve.kernel
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R13Project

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
open R13Mass

variable {N : ℕ} [NeZero N] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}

def oneVec (N : ℕ) [NeZero N] : cuspDomainLp N :=
  let _ := r12_spec_level_finite N
  (memLp_const (μ:=levelMeasure N) (p:=2) (1:ℂ)).toLp _

theorem oneVec_ae (N : ℕ) [NeZero N] :
    (oneVec N : ℍ → ℂ) =ᵐ[levelMeasure N] fun _ => 1 := by
  let _ := r12_spec_level_finite N
  exact (memLp_const (μ:=levelMeasure N) (p:=2) (1:ℂ)).coeFn_toLp

theorem const_inner (P : cuspDomainLp N) :
    ⟪oneVec N,P⟫_ℂ = ∫ w, P w ∂levelMeasure N := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [oneVec_ae N] with w hw
  rw [RCLike.inner_apply,hw,map_one,mul_one]

theorem const_part {G : ℍ → ℂ} (hG : MemLp G 2 (levelMeasure N)) :
    unitPart (oneVec N) (hG.toLp G) =
      (∫ w, G w ∂levelMeasure N) / ((levelMeasure N).real univ : ℂ) := by
  erw [unitPart,const_inner,const_inner,integral_congr_ae hG.coeFn_toLp,
    integral_congr_ae (oneVec_ae N),integral_const,Complex.real_smul,mul_one]

theorem integrate_split (J : Lp ℂ 2 ν →ₗᵢ[ℂ] cuspDomainLp N)
    (h₂ : ∀ U, J U ∈ (cuspMassSubmodule N)ᗮ)
    (h₃ : ∀ U, ⟪J U,oneVec N⟫_ℂ = 0)
    (h₄ : ∀ P : cuspDomainLp N, ⟪oneVec N,P⟫_ℂ = 0 → (∀ U, ⟪J U,P⟫_ℂ = 0) →
      P ∈ cuspMassSubmodule N)
    {G : ℍ → ℂ} (hG : MemLp G 2 (levelMeasure N)) (S : Set ℍ) :
    (∫ w in S, G w ∂levelMeasure N) =
    (∫ _ in S, (∫ v, G v ∂levelMeasure N) / ((levelMeasure N).real univ : ℂ) ∂levelMeasure N) +
    (∫ w in S, ((cuspMassSubmodule N).starProjection (hG.toLp G)) w ∂levelMeasure N) +
    (∫ w in S, (J (J.toContinuousLinearMap.adjoint (hG.toLp G))) w ∂levelMeasure N) := by
  let _ := r12_spec_level_finite N
  let _ : IsFiniteMeasure (cuspDomainMeasure N) := r12_spec_level_finite N
  let P := hG.toLp G
  let Z := (cuspMassSubmodule N).starProjection P
  let Y := J (J.toContinuousLinearMap.adjoint P)
  let a := unitPart (oneVec N) P
  have he : P = a • oneVec N + Z + Y :=
    split_hilbert _ _ J (constant_orthogonal _ (oneVec_ae N)) h₂ h₃ h₄ P
  have he' : G =ᵐ[levelMeasure N] fun w => a + Z w + Y w := by
    refine hG.coeFn_toLp.symm.trans ?_
    change (P : ℍ → ℂ) =ᵐ[levelMeasure N] _
    exact (show (P : ℍ → ℂ) =ᵐ[levelMeasure N] (⇑(a • oneVec N + Z + Y) : ℍ → ℂ) from by rw [he]; exact EventuallyEq.rfl).trans (by
     filter_upwards [Lp.coeFn_add (a • oneVec N + Z) Y, Lp.coeFn_add (a • oneVec N) Z,
      Lp.coeFn_smul a (oneVec N), oneVec_ae N] with w h1 h2 h3 h4
     change (a • oneVec N + Z + Y) w = _
     erw [h1,Pi.add_apply,h2,Pi.add_apply,h3,Pi.smul_apply,h4,smul_eq_mul,mul_one])
  have hz : IntegrableOn Z S (levelMeasure N) := ((Lp.memLp Z).integrable (by norm_num)).integrableOn
  have hy : IntegrableOn Y S (levelMeasure N) := ((Lp.memLp Y).integrable (by norm_num)).integrableOn
  have hu : Integrable (fun w => a + Z w) ((levelMeasure N).restrict S) := (integrable_const a).add hz
  erw [integral_congr_ae (ae_restrict_of_ae he'),integral_add hu hy,
    integral_add (integrable_const a) hz,← const_part hG]
  rfl
end R13
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R13Tests

-/
section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane FourierTransform SchwartzMap ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus

noncomputable section

open Set R8Spectrum R9MS R12
open scoped MatrixGroups Topology
namespace R13

open scoped InnerProductSpace Pointwise
open R13Mass

theorem test_bounded (N : ℕ) [NeZero N] (a : SL(2, ℤ))
    {V : ℝ → ℂ} (hV : Continuous V) {u v : ℝ} (hu : 0 < u) (hSupp : ∀ y ∉ Icc u v, V y = 0) :
    ∃ C : ℝ, ∀ z, ‖incompleteEisensteinAtCusp N a V z‖ ≤ C := by
  let H := gamma0CuspTranslationGroup N a
  let L := modularPerm a • cuspBandBox (gamma0CuspWidth N a : ℝ) u v
  have hL : IsCompact L := (cuspBandBox_compact _ hu).image (continuous_const_smul _)
  have hc := continuous_incompleteEisensteinAtCusp N a hV hu hSupp
  obtain ⟨B,hB⟩ := hL.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 0,fun z => ?_⟩
  by_cases h : ∃ g : Gamma0Perm N, g • z ∈ L
  · obtain ⟨g,hg⟩ := h
    rw [← incompleteEisensteinAtCusp_invariant N a V g z]
    exact (hB _ hg).trans (le_max_left _ _)
  have he : incompleteEisensteinAtCusp N a V z = 0 := by
    unfold incompleteEisensteinAtCusp
    refine Eq.trans (tsum_congr (g:=fun _ => (0:ℂ)) ?_) tsum_zero
    intro i
    let g := rightCosetRep H i
    obtain ⟨j,hj,_⟩ := gamma0CuspFullStrip_existsUnique N a (g • z)
    rw [← cuspHeightSeed_invariant N a V j]
    apply hSupp
    intro hy
    exact h ⟨j.val * g,by rw [mul_smul]; exact mem_translatedBand hj hy⟩
  rw [he,norm_zero]
  exact le_max_right _ _

theorem exact_of_energy {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (v : E) (J : H →ₗᵢ[ℂ] E) (h₃ : ∀ U, ⟪J U,v⟫_ℂ = 0)
    (P : E) (h : ⟪P,P⟫_ℂ = unitPart v P * ⟪P,v⟫_ℂ +
      ⟪J.toContinuousLinearMap.adjoint P,J.toContinuousLinearMap.adjoint P⟫_ℂ) :
    P = unitPart v P • v + J (J.toContinuousLinearMap.adjoint P) := by
  let U := J.toContinuousLinearMap.adjoint P
  let D := P - (unitPart v P • v + J U)
  have hv : ⟪v,D⟫_ℂ = 0 := by
    unfold D
    rw [inner_sub_right,inner_add_right,inner_smul_right,unit_inner,
      inner_eq_zero_symm.mp (h₃ U),add_zero,sub_self]
  have hu : ⟪J U,D⟫_ℂ = 0 := by
    unfold D
    rw [inner_sub_right,inner_add_right,inner_smul_right,h₃,mul_zero,zero_add,J.inner_map_map]
    exact sub_eq_zero.mpr (J.toContinuousLinearMap.adjoint_inner_right U P).symm
  have ht : ⟪P,J U⟫_ℂ = ⟪U,U⟫_ℂ := (J.toContinuousLinearMap.adjoint_inner_left U P).symm
  have hp : ⟪P,D⟫_ℂ = 0 := by
    unfold D
    rw [inner_sub_right,inner_add_right,inner_smul_right,ht]
    exact sub_eq_zero.mpr h
  have hd : ⟪D,D⟫_ℂ = 0 := by
    change ⟪P-(unitPart v P • v + J U),D⟫_ℂ = 0
    rw [inner_sub_left,inner_add_left,inner_smul_left,hu,hv,hp,mul_zero,add_zero,sub_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hd)
end R13
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R13Energy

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

open scoped InnerProductSpace ContDiff
open R13Mass

variable {N : ℕ} [NeZero N] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {F : Ω → ℍ → ℂ}

def TestEnergy (N : ℕ) [NeZero N] (ν : Measure Ω) (F : Ω → ℍ → ℂ) : Prop :=
  ∀ (a : SL(2, ℤ)) (V : ℝ → ℂ), ContDiff ℝ ∞ V → ∀ b c : ℝ, 0 < b →
    (∀ y ∉ Icc b c, V y = 0) → let G := incompleteEisensteinAtCusp N a V
    (∫ z, G z * conj (G z) ∂levelMeasure N) =
      (∫ z, G z ∂levelMeasure N) / ((levelMeasure N).real univ : ℂ) *
        conj (∫ z, G z ∂levelMeasure N) +
      ∫ i, coeff N G (F i) * conj (coeff N G (F i)) ∂ν

theorem energy_aux {α : Type} [MeasurableSpace α] {m : Measure α} {G : α → ℂ}
    {P : Lp ℂ 2 m} (he : (P : α → ℂ) =ᵐ[m] G) :
    ⟪P,P⟫_ℂ = ∫ z, G z * conj (G z) ∂m := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he] with z hz
  rw [RCLike.inner_apply,hz]

theorem energy_cusp (J : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 (levelMeasure N))
    (hJ : ∀ G : ℍ → ℂ, Measurable G → (∃ A : ℝ, ∀ z, ‖G z‖ ≤ A) →
      ∀ P : Lp ℂ 2 (levelMeasure N), (P : ℍ → ℂ) =ᵐ[levelMeasure N] G →
      (J.toContinuousLinearMap.adjoint P : Ω → ℂ) =ᵐ[ν] fun i => coeff N G (F i))
    (h₃ : ∀ U, ⟪J U,oneVec N⟫_ℂ = 0) (ht : TestEnergy N ν F)
    (P : cuspDomainLp N) (hp : ⟪oneVec N,P⟫_ℂ = 0) (hq : ∀ U, ⟪J U,P⟫_ℂ = 0) :
    P ∈ cuspMassSubmodule N := by
  apply mem_cuspMassSubmodule_of_weakMean
  intro a
  apply automorphicCuspMean_ae_zero_of_smooth_incompleteEisenstein_orthogonal
  intro V hV b c hb hv
  let G := incompleteEisensteinAtCusp N a V
  have hm : Measurable G := (continuous_incompleteEisensteinAtCusp N a hV.continuous hb hv).measurable
  have ht' : MemLp G 2 (levelMeasure N) := memLp_incompleteEisensteinAtCusp N a hV.continuous hb hv
  let Q := ht'.toLp G
  have hn : (Q : ℍ → ℂ) =ᵐ[levelMeasure N] G := ht'.coeFn_toLp
  have he := hJ G hm (test_bounded N a hV.continuous hb hv) Q hn
  have h₁ : ⟪oneVec N,Q⟫_ℂ = ∫ z, G z ∂levelMeasure N :=
    (const_inner _).trans (integral_congr_ae hn)
  have h₂ : ⟪Q,oneVec N⟫_ℂ = conj (∫ z, G z ∂levelMeasure N) :=
    (inner_conj_symm _ _).symm.trans (congrArg _ h₁)
  let v : Lp ℂ 2 (levelMeasure N) := oneVec N
  have hw : Q = unitPart v Q • v + J (J.toContinuousLinearMap.adjoint Q) := by
    apply exact_of_energy v J h₃
    unfold v
    erw [energy_aux hn,const_part ht',h₂,energy_aux he]
    exact ht a V hV b c hb hv
  change ⟪P,Q⟫_ℂ = 0
  erw [hw,inner_add_right,inner_smul_right,inner_eq_zero_symm.mp hp,inner_eq_zero_symm.mp (hq _),
    mul_zero,add_zero]
end R13
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R13OrthDef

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
open R13Mass
variable {r s : ℕ} [NeZero (r*s)] {b d ε : ℤ} {hr' : (r:ℤ) ≠ 0}
  {hw : (r:ℤ)*1*d-(s:ℤ)*b*1=1} (D : R9System r s ε)

def OrthWaves : Prop :=
  let _ := D.mΩ
  ∀ J : Lp ℂ 2 D.p.ν →ₗᵢ[ℂ] Lp ℂ 2 (levelMeasure (r*s)),
    (∀ G : ℍ → ℂ, Measurable G → (∃ A : ℝ, ∀ z, ‖G z‖ ≤ A) →
      ∀ P : Lp ℂ 2 (levelMeasure (r*s)), (P : ℍ → ℂ) =ᵐ[levelMeasure (r*s)] G →
      (J.toContinuousLinearMap.adjoint P : D.Ω → ℂ) =ᵐ[D.p.ν]
        fun i => coeff (r*s) G (D.w.F i)) →
    (∀ U, J U ∈ (cuspMassSubmodule (r*s))ᗮ) ∧ (∀ U, ⟪J U,oneVec (r*s)⟫_ℂ = 0)

def Energy : Prop :=
  let _ := D.mΩ
  TestEnergy (r*s) D.p.ν D.w.F

end R13
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R13Complete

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
open R13Mass
variable {r s : ℕ} [NeZero (r*s)] {b d ε : ℤ} {hr' : (r:ℤ) ≠ 0}
  {hw : (r:ℤ)*1*d-(s:ℤ)*b*1=1} (D : R9System r s ε)

theorem complete_of_tests (V : Waves hr' hw) (hr : Odd r) (hs : Odd s) (he : |ε|=1)
    (ho : OrthWaves ((V.maass hr hs).system hr hs he))
    (ht : Energy ((V.maass hr hs).system hr hs he)) :
    Complete ((V.maass hr hs).system hr hs he) := by
  let M := V.maass hr hs
  let S := M.system hr hs he
  let _ := S.mΩ
  obtain ⟨J,_,hJ⟩ := realize_cont S (M.pair hr hs he)
  have hO : OrthWaves S := ho
  obtain ⟨hu,hv⟩ := hO J hJ
  have hT : TestEnergy (r*s) S.p.ν S.w.F := ht
  have hp := energy_cusp J hJ hv hT
  intro G hG hb A ha
  let _ := r12_spec_level_finite (r*s)
  obtain ⟨B,hB⟩ := hb
  have hm : MemLp G 2 (levelMeasure (r*s)) :=
    MemLp.of_bound hG.aestronglyMeasurable B (Eventually.of_forall hB)
  have h₀ := integrate_split J hu hv hp hm A
  have h₁ := V.projected hr hs hm ha.measurableSet
  have h₂ := contribution_cont_integral J hJ hG ⟨B,hB⟩ hm ha.measurableSet
  refine h₀.trans ?_
  erw [← h₁,← h₂,← add_assoc]
  rfl
end R13
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R13ChannelEnergy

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
open R13Mass
variable {r s : ℕ} [NeZero (r*s)] {b d ε : ℤ} {hr' : (r:ℤ) ≠ 0}
  {hw : (r:ℤ)*1*d-(s:ℤ)*b*1=1} (D : R9System r s ε)

open scoped ContDiff

def ChannelEnergy (N : ℕ) [NeZero N] {C : Type} [Fintype C] (F : C → ℝ → ℍ → ℂ) : Prop :=
  ∀ (a : SL(2, ℤ)) (V : ℝ → ℂ), ContDiff ℝ ∞ V → ∀ b c : ℝ, 0 < b →
    (∀ y ∉ Icc b c, V y = 0) → let G := incompleteEisensteinAtCusp N a V
    (∫ z, G z * conj (G z) ∂levelMeasure N) =
      (∫ z, G z ∂levelMeasure N) / ((levelMeasure N).real univ : ℂ) *
        conj (∫ z, G z ∂levelMeasure N) +
      ∑ i : C, ∫ t in Ioi (0:ℝ), coeff N G (F i t) * conj (coeff N G (F i t))

theorem integral_wave_axis (M : R12Ortho.Maass r s) (hr : Odd r) (hs : Odd s) (he : |ε|=1)
    (G : ℍ → ℂ) (hG : Measurable G) (hb : ∃ A : ℝ, ∀ z, ‖G z‖ ≤ A) :
    let D := M.system hr hs he
    let _ := D.mΩ
    let _ := M.finiteC
    (∫ i, coeff (r*s) G (D.w.F i) * conj (coeff (r*s) G (D.w.F i)) ∂D.p.ν) =
      ∑ i : M.C, ∫ t in Ioi (0:ℝ), coeff (r*s) G (M.F i t) * conj (coeff (r*s) G (M.F i t)) := by
  let D := M.system hr hs he
  let _ := D.mΩ
  let _ := M.finiteC
  have hp : D.w.PairInput PhysicalPair := M.pair hr hs he
  have hgreen : D.w.PairInput GreenPair := fun a b => PhysicalPair.greenPair (hp a b)
  have hf : Measurable (Function.uncurry D.w.F) := (D.w.incoming (D.w.family hgreen)).joint
  have hm := coeff_measurable (r*s) hf hG
  obtain ⟨A,hA⟩ := hb
  have hi := (bessel_cont D hp G hG |A| (abs_nonneg _)
    (fun z => (hA z).trans (le_abs_self _))).1
  let W := fun i => coeff (r*s) G (D.w.F i) * conj (coeff (r*s) G (D.w.F i))
  have hw : Integrable W D.p.ν := by
    apply hi.mono' (hm.mul (Complex.continuous_conj.measurable.comp hm)).aestronglyMeasurable
    filter_upwards with i
    simp [sq]
  let m : M.C → Measure D.Ω := fun c => (volume.restrict (Ioi (0:ℝ))).map (M.e c)
  have hwm : Integrable W (Measure.sum m) := hw
  refine (integral_sum_measure hwm).trans ?_
  rw [tsum_fintype]
  refine Finset.sum_congr rfl ?_
  intro c _
  let _ : MeasurableSpace M.Ω := D.mΩ
  have hc := hwm.mono_measure (Measure.le_sum m c)
  refine (integral_map (M.e_meas c).aemeasurable hc.aestronglyMeasurable).trans ?_
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [M.e_pos _ ht]
  rfl

theorem energy_of_channel (M : R12Ortho.Maass r s) (hr : Odd r) (hs : Odd s) (he : |ε|=1)
    (h : let _ := M.finiteC; ChannelEnergy (r*s) M.F) :
    Energy (M.system hr hs he) := by
  intro a V hV b c hb hv
  have hh := integral_wave_axis M hr hs he _
    (continuous_incompleteEisensteinAtCusp (r*s) a hV.continuous hb hv).measurable
    (test_bounded _ _ hV.continuous hb hv)
  exact (h a V hV b c hb hv).trans (congrArg (_ + ·) hh.symm)
end R13
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R14MellinChannel

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14Mellin
open Filter MeasureTheory Set R13Mass
open BilateralLocal.Petersson (levelMeasure)
open scoped Topology ContDiff ComplexConjugate UpperHalfPlane MatrixGroups
noncomputable section

def scale : ℝ := Real.sqrt (1 / (2 * Real.pi))

def volResidue (N : ℕ) : ℂ := ((levelMeasure N).real univ : ℂ)⁻¹

def E (N : ℕ) [NeZero N] (A : SL(2, ℤ)) (s : ℂ) : ℍ → ℂ :=
  P N A (fun y => (y:ℂ)^s)

variable {C : Type} [Fintype C]

structure Incoming (u v : C → ℝ → ℂ) (φ : ℂ → ℂ) : Prop where
  in_norm : ∀ t : ℝ, 0 < t → ∑ i, conj (u i t) * u i t = 1
  out_norm : ∀ t : ℝ, 0 < t → ∑ i, conj (v i t) * v i t = 1
  pair : ∀ t : ℝ, 0 < t → ∑ i, conj (u i t) * v i t = φ (unit t)

structure Diagonal (N : ℕ) [NeZero N] (A : SL(2, ℤ)) (φ : ℂ → ℂ) : Prop where
  pole : Pole φ (volResidue N)
  growth : Growth φ 2
  reflection : ∀ t : ℝ, 0 < t → φ (unit (-t)) = conj (φ (unit t))
  initial : ∀ t : ℝ, ∀ y : ℝ, 0 < y →
    mean N A (E N A (line 2 t)) y = (y:ℂ)^line 2 t + φ (line 2 t)*(y:ℂ)^(1-line 2 t)

structure Channel (N : ℕ) [NeZero N] (F : C → ℝ → ℍ → ℂ) : Prop where
  measurable : ∀ i, Measurable (Function.uncurry (F i))
  continuous : ∀ i t, 0 < t → Continuous (F i t)
  invariant : ∀ i t, 0 < t → ∀ (g : Gamma0Perm N) z, F i t (g • z) = F i t z
  at_cusp : ∀ A : SL(2, ℤ), ∃ (φ : ℂ → ℂ) (u v : C → ℝ → ℂ), Diagonal N A φ ∧
    Incoming u v φ ∧ ∀ i t, 0 < t → ∀ y : ℝ, 0 < y →
      mean N A (F i t) y =
        (scale:ℂ) * (u i t * (y:ℂ)^unit t + v i t * (y:ℂ)^(1-unit t))

end
end Goldbach.Dyadic2k.HighModulus.R14Mellin
end

/- Source module R14MellinPeriods

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14Mellin
open Filter MeasureTheory Set R13Mass
open BilateralLocal.Petersson (levelMeasure)
open scoped Topology ContDiff ComplexConjugate UpperHalfPlane MatrixGroups
noncomputable section

def mode (V : ℝ → ℂ) (s : ℂ) (y : ℝ) := (y^2)⁻¹ • (V y * (y:ℂ)^s)

theorem mode_eq (V : ℝ → ℂ) (s : ℂ) {y : ℝ} (hy : 0 < y) :
    mode V s y = (y:ℂ)^(-(1-s)-1) • V y := by
  have hn : (y:ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  rw [show -(1-s)-1 = s-2 by ring,Complex.cpow_sub _ _ hn,Complex.cpow_two]
  simp only [mode,Complex.real_smul,smul_eq_mul,Complex.ofReal_inv,Complex.ofReal_pow]
  ring

theorem mode_integral (V : ℝ → ℂ) (s : ℂ) :
    (∫ y in Ioi (0:ℝ), mode V s y) = M V (1-s) := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact mode_eq V s hy

variable {V : ℝ → ℂ} (hV : Test V)

include hV in
theorem Test.mode_integrable (s : ℂ) : IntegrableOn (mode V s) (Ioi 0) := by
  obtain ⟨h,_,_,hl,he⟩ := hV
  have hi := eisensteinHeight_mellinConvergent h.continuous hl he (-(1-s))
  apply Integrable.congr hi
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact (mode_eq V s hy).symm

variable (N : ℕ) [NeZero N] (A : SL(2, ℤ))

include hV in
theorem P_integral :
    (∫ z, P N A V z ∂levelMeasure N) = M V 1 := by
  have he := P_unfold N A hV (F:=fun _ => 1) continuous_const (fun _ _ => rfl)
  simp only [R13.coeff,mean_one,map_one,mul_one] at he
  rw [he]
  simpa only [mode,Complex.cpow_zero,mul_one,sub_zero] using mode_integral V 0

def channelAmp (V : ℝ → ℂ) (t : ℝ) (u v : ℂ) : ℂ :=
  (scale:ℂ) * (conj u * M V (unit t) + conj v * M V (unit (-t)))

include hV in
theorem channel_coeff {F : ℍ → ℂ} (hf : Continuous F)
    (hi : ∀ (g : Gamma0Perm N) z, F (g • z) = F z)
    {t : ℝ} {u v : ℂ}
    (hm : ∀ y : ℝ, 0 < y → mean N A F y =
      (scale:ℂ) * (u * (y:ℂ)^unit t + v * (y:ℂ)^(1-unit t))) :
    R13.coeff N (P N A V) F = channelAmp V t u v := by
  rw [P_unfold N A hV hf hi]
  have he : (∫ y in Ioi (0:ℝ), (y^2)⁻¹ • (V y * conj (mean N A F y))) =
      ∫ y in Ioi (0:ℝ), (scale:ℂ) *
        (conj u * mode V (unit (-t)) y + conj v * mode V (unit t) y) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy' : 0 < y := hy
    rw [hm y hy',sub_unit]
    simp only [mode,map_add,map_mul,Complex.conj_ofReal,cpow_conjugate hy'.le,conj_unit,
      neg_neg,Complex.real_smul]
    ring
  rw [he,integral_const_mul,integral_add ((hV.mode_integrable _).const_mul _)
    ((hV.mode_integrable _).const_mul _),integral_const_mul,integral_const_mul,
    mode_integral,mode_integral,sub_unit,sub_unit,neg_neg]
  rfl

theorem P_rescale (V : ℝ → ℂ) :
    P N A (fun y => V (y * width N A)) = incompleteEisensteinAtCusp N A V := by
  unfold P
  simp only [div_mul_cancel₀ _ (width_pos N A).ne']

end
end Goldbach.Dyadic2k.HighModulus.R14Mellin
end

/- Source module R14MellinRows

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14Mellin
open Filter MeasureTheory Set R13Mass
open scoped Topology UpperHalfPlane MatrixGroups
noncomputable section

variable (N : ℕ) [NeZero N] (A : SL(2, ℤ))

abbrev Index := Quotient (QuotientGroup.rightRel (gamma0CuspTranslationGroup N A))

def rep (q : Index N A) : CongruenceSubgroup.Gamma0 N :=
  (gamma0PermHom_surjective N q.out).choose

theorem rep_eq (q : Index N A) : gamma0PermHom N (rep N A q) = q.out :=
  (gamma0PermHom_surjective N q.out).choose_spec

def mat (q : Index N A) : SL(2, ℤ) := A⁻¹ * (rep N A q).val * A

def row (q : Index N A) : ℤ × ℤ := (mat N A q 1 0,mat N A q 1 1)

theorem row_injective : Function.Injective (row N A) := by
  intro p q h
  let g := rep N A q * (rep N A p)⁻¹
  have hc : (A⁻¹ * g.val * A : SL(2, ℤ)) 1 0 = 0 := by
    have he : A⁻¹ * g.val * A = mat N A q * (mat N A p)⁻¹ := by
      change A⁻¹ * ((rep N A q).val * (rep N A p).val⁻¹) * A = _
      unfold mat
      group
    have h₀ : mat N A p 1 0 = mat N A q 1 0 := congrArg Prod.fst h
    have h₁ : mat N A p 1 1 = mat N A q 1 1 := congrArg Prod.snd h
    rw [he]
    change ((mat N A q).val * ((mat N A p)⁻¹ : SL(2,ℤ)).val) 1 0 = _
    rw [Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
    simp [h₀,h₁]
    ring
  obtain ⟨k,⟨j,rfl⟩,hj⟩ := gamma0Cusp_stabilizer_acts_as_translation (NeZero.pos N) A g hc
  refine (Quotient.out_eq p).symm.trans ((Quotient.sound ?_).trans (Quotient.out_eq q))
  change (QuotientGroup.rightRel (gamma0CuspTranslationGroup N A)) p.out q.out
  rw [QuotientGroup.rightRel_apply,← rep_eq N A p,← rep_eq N A q,← map_inv,← map_mul]
  apply Subgroup.mem_zpowers_iff.mpr
  refine ⟨j,Subtype.ext (Subtype.ext ?_)⟩
  apply Equiv.ext
  intro z
  change (gamma0CuspTranslation N A ^ j) • z = g.val • z
  apply MulAction.injective (A⁻¹ : SL(2,ℤ))
  dsimp only
  rw [gamma0CuspTranslation_coordinate,← hj,mul_smul,mul_smul,smul_inv_smul]

def ht (q : Index N A) (z : ℍ) : ℝ := ((mat N A q) • z).im / width N A

theorem ht_pos (q : Index N A) (z : ℍ) : 0 < ht N A q z :=
  div_pos (UpperHalfPlane.im_pos _) (width_pos N A)

theorem P_chart (V : ℝ → ℂ) (z : ℍ) :
    P N A V (A • z) = ∑' q : Index N A, V (ht N A q z) := by
  unfold P incompleteEisensteinAtCusp
  apply tsum_congr
  intro q
  have he : rightCosetRep (gamma0CuspTranslationGroup N A) q = gamma0PermHom N (rep N A q) :=
    (rep_eq N A q).symm
  rw [he]
  change V ((A⁻¹ • ((rep N A q).val • (A • z))).im / width N A) = _
  rw [ht,mat,mul_smul,mul_smul]

theorem ht_lattice (q : Index N A) (z : ℍ) :
    (ht N A q z)^2 =
      ‖R10Petersson.eisensteinLatticeTerm z 2 (row N A q)‖ / (width N A)^2 := by
  rw [ht,div_pow,R10Petersson.eisensteinLatticeTerm,Complex.cpow_two,norm_pow,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [ModularGroup.im_smul_eq_div_normSq,R10Petersson.modular_denominator]
  rfl

theorem ht_summable (z : ℍ) : Summable (fun q => (ht N A q z)^2) := by
  simp_rw [ht_lattice]
  exact ((R10Petersson.summable_norm_eisensteinLatticeTerm z (s:=2) (by norm_num)).comp_injective
     (row_injective N A)).div_const _

theorem bounded_tsum {I : Type} {H : I → ℝ} {f : I → ℂ} (hH : Summable H)
    (hf : ∀ i, ‖f i‖ ≤ H i) : ‖∑' i, f i‖ ≤ ∑' i, H i := by
  have hh := hH.of_nonneg_of_le (fun _ => norm_nonneg _) hf
  exact (norm_tsum_le_tsum_norm hh).trans (hh.tsum_le_tsum hf hH)

theorem E_bound {y : ℝ} (hy : 0 < y) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, ∀ x ∈ Ico (0:ℝ) (width N A),
      ‖E N A (line 2 t) (A • upperFromCoordinates (x,y))‖ ≤ B := by
  let z (x : ℝ) := upperFromCoordinates (x,y)
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn (fun x => (z x:ℂ)) (Icc 0 (width N A)) from
      (UpperHalfPlane.continuous_coe.comp (continuous_horocycle hy)).continuousOn)
  let H (q : Index N A) := R10Petersson.eisensteinLatticeMajorant y K 2 (row N A q) / (width N A)^2
  have hH : Summable H :=
    ((R10Petersson.summable_eisensteinLatticeMajorant y K (σ:=2) (by norm_num)).comp_injective
       (row_injective N A)).div_const _
  refine ⟨|∑' q, H q|,abs_nonneg _,fun t x hx => ?_⟩
  rw [E,P_chart]
  apply le_trans _ (le_abs_self _)
  apply bounded_tsum hH
  intro q
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (ht_pos _ _ _ _),line_re,Real.rpow_two,ht_lattice]
  have hl := R10Petersson.norm_eisensteinLatticeTerm_le (z x) (hK _ (Ico_subset_Icc_self hx))
    (s:=2) (by norm_num) (row N A q)
  have he : (z x).im = y := by simp [z,upperFromCoordinates,UpperHalfPlane.ofComplex_apply_of_im_pos (z:=⟨x,y⟩) hy]
  rw [he,Complex.re_ofNat] at hl
  exact div_le_div_of_nonneg_right hl (sq_nonneg _)

end
end Goldbach.Dyadic2k.HighModulus.R14Mellin
end

/- Source module R14MellinSeries

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14Mellin
open Filter MeasureTheory Set R13Mass
open scoped Topology UpperHalfPlane MatrixGroups ENNReal
noncomputable section

variable (N : ℕ) [NeZero N] (A : SL(2, ℤ)) {V : ℝ → ℂ}

theorem chart_expansion (t : ℝ) (z : ℍ) : E N A (line 2 t) (A • z) =
    ∑' q : Index N A, (ht N A q z:ℂ)^line 2 t :=
  P_chart N A _ z

theorem chart_mellin (hV : Test V) (z : ℍ) :
    P N A V (A • z) = (1 / (2*Real.pi)) • ∫ t, M V (line 2 t) * E N A (line 2 t) (A • z) := by
  let F (q : Index N A) (t : ℝ) := M V (line 2 t) * (ht N A q z:ℂ)^line 2 t
  have hF (q : Index N A) : Continuous (F q) := by
    have hl : Continuous (line 2) := by unfold line; fun_prop
    have hz : (ht N A q z:ℂ) ≠ 0 := by exact_mod_cast (ht_pos N A q z).ne'
    exact (hV.diff.continuous.comp hl).mul
      ((show Differentiable ℂ (fun s : ℂ => (ht N A q z:ℂ)^s) from
        fun s => differentiableAt_id.const_cpow (Or.inl hz)).continuous.comp hl)
  have hNorm (q : Index N A) (t : ℝ) : ‖F q t‖ = ‖M V (line 2 t)‖ * (ht N A q z)^2 := by
    unfold F
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (ht_pos _ _ _ _),
      line_re,Real.rpow_two]
  have hM := hV.integrable 2
  have hFin : (∑' q, ∫⁻ t, ‖F q t‖ₑ) < ⊤ := by
    simp_rw [← ofReal_norm,hNorm,ENNReal.ofReal_mul (norm_nonneg _),
      lintegral_mul_const'' _ hM.norm.aemeasurable.ennreal_ofReal]
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (by simpa only [ofReal_norm] using hasFiniteIntegral_iff_eNorm.mp hM.2)
      (ht_summable N A z).tsum_ofReal_lt_top
  have he (t : ℝ) : M V (line 2 t) * E N A (line 2 t) (A • z) = ∑' q, F q t := by
    simp only [F,chart_expansion,tsum_mul_left]
  rw [P_chart]
  simp_rw [he,fun q => hV.invert 2 (ht_pos N A q z)]
  rw [integral_tsum (fun q => (hF q).aestronglyMeasurable) hFin.ne]
  simp only [Complex.real_smul,F,tsum_mul_left]

theorem chart_measurable {y : ℝ} (hy : 0 < y) :
    Measurable (fun p : ℝ × ℝ =>
      E N A (line 2 p.2) (A • upperFromCoordinates (p.1,y))) := by
  simp_rw [chart_expansion]
  apply Measurable.tsum
  intro q
  have hh : Continuous (fun p : ℝ × ℝ => ht N A q (upperFromCoordinates (p.1,y))) :=
    (UpperHalfPlane.continuous_im.comp ((continuous_const_smul (modularPerm (mat N A q))).comp
      ((continuous_horocycle hy).comp continuous_fst))).div_const _
  have hl : Continuous (line 2) := by unfold line; fun_prop
  exact (Complex.continuous_ofReal.comp hh).measurable.pow (hl.measurable.comp measurable_snd)

theorem P_mean (hV : Test V) {y : ℝ} (hy : 0 < y) :
    mean N A (P N A V) y = (1 / (2*Real.pi)) •
      ∫ t, M V (line 2 t) * mean N A (E N A (line 2 t)) y := by
  let w := width N A
  let μ := volume.restrict (Ico (0:ℝ) w)
  let F (x t : ℝ) := M V (line 2 t) * E N A (line 2 t) (A • upperFromCoordinates (x,w*y))
  have hwy : 0 < w*y := mul_pos (width_pos N A) hy
  obtain ⟨B,_,hB⟩ := E_bound N A hwy
  have hi : Integrable (Function.uncurry F) (μ.prod volume) := by
    have hl : Continuous (line 2) := by unfold line; fun_prop
    have h : Integrable (fun _ : ℝ => B) μ := by
      unfold μ
      exact integrableOn_const (measure_Ico_lt_top.ne)
    apply (h.mul_prod (hV.integrable 2).norm).mono'
      (((hV.diff.continuous.comp hl).measurable.comp measurable_snd).mul
        (chart_measurable N A hwy)).aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ico)] with p hp
    change ‖M V (line 2 p.2) * E N A (line 2 p.2) (A • upperFromCoordinates (p.1,w*y))‖ ≤ B * ‖M V (line 2 p.2)‖
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hB p.2 p.1 hp) (norm_nonneg _)
  have he (x : ℝ) : P N A V (A • upperFromCoordinates (x,w*y)) = (1/(2*Real.pi)) • ∫ t, F x t :=
    chart_mellin N A hV _
  have he' (t : ℝ) : M V (line 2 t) * mean N A (E N A (line 2 t)) y =
      (w:ℂ)⁻¹ * ∫ x, F x t ∂μ := by
    unfold mean F
    rw [integral_const_mul,mul_left_comm]
  change (w:ℂ)⁻¹ * (∫ x, P N A V (A • upperFromCoordinates (x,w*y)) ∂μ) = _
  simp_rw [he,he']
  rw [integral_smul,integral_integral_swap hi,integral_const_mul,mul_smul_comm]

end
end Goldbach.Dyadic2k.HighModulus.R14Mellin
end

/- Source module R14MellinSwap

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14Mellin
open Filter MeasureTheory Set R13Mass
open BilateralLocal.Petersson (levelMeasure)
open scoped Topology ContDiff ComplexConjugate UpperHalfPlane MatrixGroups
noncomputable section

variable {N : ℕ} [NeZero N] {A : SL(2, ℤ)} {φ : ℂ → ℂ} {V W : ℝ → ℂ}
    (h : Diagonal N A φ) (hV : Test V) (hW : Test W)

include h in
theorem Diagonal.regular : Regular (fun _ _ : Unit => φ) (volResidue N) :=
  ⟨fun _ _ => h.pole,fun _ _ => h.growth⟩

include h in
theorem Diagonal.continuous_right : Continuous (fun t => φ (line 2 t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hn : line 2 t ≠ 1 := fun he => by simpa using congrArg Complex.re he
  have hl : Continuous (line 2) := by unfold line; fun_prop
  exact (h.pole.cont _ (by norm_num) hn).comp (hl.continuousAt (x:=t))

include h hV in
theorem Diagonal.integrable_right :
    Integrable (fun t => M V (line 2 t) * φ (line 2 t)) := by
  obtain ⟨B,m,hB,hE⟩ := h.growth
  obtain ⟨C,hC,hM⟩ := hV.rapid 2 2 (m+2)
  have hl : Continuous (line 2) := by unfold line; fun_prop
  apply continuous_integrable_of_quadratic_decay
    ((hV.diff.continuous.comp hl).mul h.continuous_right) (mul_nonneg hC hB)
  intro t ht
  have h₁ : ‖M V (line 2 t)‖ ≤ C / |t|^(m+2) := by
    simpa using hM (line 2 t) (by simp) (by simp) (by simpa)
  have h₂ : ‖φ (line 2 t)‖ ≤ B * |t|^m := by
    simpa using hE (line 2 t) (by norm_num) (by simp) (by simpa)
  rw [Pi.mul_apply,Function.comp_apply,norm_mul]
  refine (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)).trans_eq ?_
  have hp : 0 < |t| := zero_lt_one.trans_le ht
  rw [pow_add,sq_abs]
  field_simp [hp.ne',abs_ne_zero.mp hp.ne']

omit [NeZero N] in
theorem mode_norm (V : ℝ → ℂ) {s : ℂ} {c : ℝ} (hs : s.re = c)
    {y : ℝ} (hy : 0 < y) : ‖mode V s y‖ = ‖mode V c y‖ := by
  simp only [mode,norm_smul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hy,Complex.ofReal_re,hs]

include hW in
theorem Test.integrable_mode {m : ℝ → ℂ} (hm : Integrable m)
    {s : ℝ → ℂ} (hs : Continuous s) (c : ℝ) (he : ∀ t, (s t).re = c) :
    Integrable (fun p : ℝ × ℝ => m p.1 * mode W (s p.1) p.2)
      (volume.prod (volume.restrict (Ioi 0))) := by
  have hu : Measurable (fun p : ℝ × ℝ => mode W (s p.1) p.2) := by
    unfold mode
    exact ((measurable_snd.pow_const (2:ℕ)).inv).smul
      ((hW.smooth.continuous.measurable.comp measurable_snd).mul
        ((Complex.continuous_ofReal.measurable.comp measurable_snd).pow (hs.measurable.comp measurable_fst)))
  apply (hm.norm.mul_prod (hW.mode_integrable (c:ℂ)).norm).mono'
    ((hm.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      hu.aestronglyMeasurable)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)] with p hp
  rw [Pi.mul_apply,Function.comp_apply,norm_mul,mode_norm W (he p.1) hp]

def initialKernel (φ : ℂ → ℂ) (V W : ℝ → ℂ) (t y : ℝ) :=
  M V (line 2 t) * (mode (fun x => conj (W x)) (line 2 t) y +
    φ (line 2 t) * mode (fun x => conj (W x)) (1 - line 2 t) y)

include h hV hW in
theorem Diagonal.swap :
    Integrable (Function.uncurry (initialKernel φ V W)) (volume.prod (volume.restrict (Ioi 0))) := by
  have hl : Continuous (line 2) := by unfold line; fun_prop
  have h₁ := hW.conjugate.integrable_mode (hV.integrable 2) hl 2 (fun t => line_re _ _)
  have h₂ := hW.conjugate.integrable_mode (h.integrable_right hV) ((continuous_const (y:=(1:ℂ))).sub hl)
    (-1) (fun t => by norm_num)
  apply (h₁.add h₂).congr
  filter_upwards with p
  simp only [Function.uncurry,initialKernel,Pi.add_apply,Pi.sub_apply,mul_add,mul_assoc]

include hW in
theorem initialKernel_height (t : ℝ) :
    (∫ y in Ioi 0, initialKernel φ V W t y) =
      pairKernel (fun _ _ : Unit => φ) () () V W (line 2 t) := by
  unfold initialKernel
  rw [integral_const_mul,integral_add (hW.conjugate.mode_integrable _)
    ((hW.conjugate.mode_integrable _).const_mul _),integral_const_mul,
    mode_integral,mode_integral,sub_sub_cancel]
  simp [pairKernel,delta]

include h hV in
theorem Diagonal.initialKernel_period (W : ℝ → ℂ) {y : ℝ} (hy : 0 < y) :
    (1/(2*Real.pi)) • (∫ t, initialKernel φ V W t y) =
      (y^2)⁻¹ • (mean N A (P N A V) y * conj (W y)) := by
  rw [P_mean N A hV hy]
  simp_rw [h.initial _ _ hy]
  rw [← integral_smul,← integral_smul,← integral_mul_const,← integral_smul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [initialKernel,mode,Complex.real_smul]
  ring

include h hV hW in
theorem Diagonal.initial_pair :
    R13.coeff N (P N A V) (P N A W) =
      (1/(2*Real.pi)) • ∫ t, pairKernel (fun _ _ : Unit => φ) () () V W (line 2 t) := by
  have hc : R13.coeff N (P N A V) (P N A W) = conj (R13.coeff N (P N A W) (P N A V)) := by
    rw [R13.coeff,R13.coeff,← integral_conj]
    simp only [map_mul,starRingEnd_self_apply,mul_comm]
  rw [hc,P_unfold N A hW (continuous_P N A hV) (P_invariant N A V),← integral_conj]
  simp_rw [← initialKernel_height (φ:=φ) (V:=V) hW]
  rw [integral_integral_swap (h.swap hV hW),← integral_smul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [h.initialKernel_period hV W hy]
  simp [Complex.real_smul,mul_comm]

end
end Goldbach.Dyadic2k.HighModulus.R14Mellin
end

/- Source module R14MellinNorm

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14Mellin
open Filter MeasureTheory Set R13Mass
open BilateralLocal.Petersson (levelMeasure)
open scoped Topology ContDiff ComplexConjugate UpperHalfPlane MatrixGroups
noncomputable section

def diag (φ : ℂ → ℂ) (V : ℝ → ℂ) (t : ℝ) :=
  pairKernel (fun _ _ : Unit => φ) () () V V (unit t)

theorem scale_sq : scale * scale = 1/(2*Real.pi) := by
  exact Real.mul_self_sqrt (by positivity)

variable {C : Type} [Fintype C] {φ : ℂ → ℂ} {u v : C → ℝ → ℂ} {V : ℝ → ℂ}
    {N : ℕ} [NeZero N] {A : SL(2, ℤ)} (h : Incoming u v φ) (hd : Diagonal N A φ)

include h hd in
theorem Incoming.fold (V : ℝ → ℂ) {t : ℝ} (ht : 0 < t) :
    ∑ i, channelAmp V t (u i t) (v i t) * conj (channelAmp V t (u i t) (v i t)) =
      (1/(2*Real.pi)) • (diag φ V t + diag φ V (-t)) := by
  let x := M V (unit t)
  let y := M V (unit (-t))
  let c := (scale:ℂ)
  have h₁ : ∑ i, conj (v i t) * u i t = conj (φ (unit t)) := by
    rw [← h.pair t ht,map_sum]
    simp only [map_mul,starRingEnd_self_apply,mul_comm]
  have hj (i) : channelAmp V t (u i t) (v i t) * conj (channelAmp V t (u i t) (v i t)) =
      (conj (u i t) * u i t) * ((c*c) * x * conj x) +
      (conj (v i t) * v i t) * ((c*c) * y * conj y) +
      (conj (u i t) * v i t) * ((c*c) * x * conj y) +
      (conj (v i t) * u i t) * ((c*c) * y * conj x) := by
    simp only [channelAmp,x,y,c,map_add,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
    ring
  have he : c*c = ((1/(2*Real.pi) : ℝ):ℂ) := by rw [← scale_sq,Complex.ofReal_mul]
  simp_rw [hj,Finset.sum_add_distrib,← Finset.sum_mul]
  rw [h.in_norm t ht,h.out_norm t ht,h.pair t ht,h₁,he]
  simp only [diag,pair_unit,delta,ite_true,hd.reflection t ht,neg_neg,x,y,Complex.real_smul]
  ring

include hd in
theorem Diagonal.diag_integrable (hV : Test V) : Integrable (diag φ V) :=
  (hd.regular.pair_pole () () hV hV).vertical (hd.regular.pair_decay () () hV hV)
    le_rfl (by norm_num) (by norm_num)

theorem norm_one_square_le (x : C → ℂ) (i : C) :
    ‖x i * conj (x i)‖ ≤ ‖∑ j, x j * conj (x j)‖ := by
  have he : ∑ j, x j * conj (x j) = ((∑ j, ‖x j‖^2 : ℝ):ℂ) := by
    simp only [Complex.ofReal_sum,Complex.mul_conj,Complex.sq_norm]
  rw [he,Complex.norm_real,Real.norm_of_nonneg (Finset.sum_nonneg (fun j _ => sq_nonneg _)),
    norm_mul,Complex.norm_conj,← sq]
  exact Finset.single_le_sum (f:=fun j => ‖x j‖^2) (fun j _ => sq_nonneg ‖x j‖) (Finset.mem_univ i)

include h hd in
theorem Incoming.energy (hV : Test V) {F : C → ℝ → ℍ → ℂ}
    (hm : ∀ i, Measurable (Function.uncurry (F i)))
    (hc : ∀ i t, 0 < t → Continuous (F i t))
    (hi : ∀ i t, 0 < t → ∀ (g : Gamma0Perm N) z, F i t (g • z) = F i t z)
    (he : ∀ i t, 0 < t → ∀ y : ℝ, 0 < y → mean N A (F i t) y =
      (scale:ℂ) * (u i t * (y:ℂ)^unit t + v i t * (y:ℂ)^(1-unit t))) :
    (1/(2*Real.pi)) • (∫ t, diag φ V t) =
      ∑ i, ∫ t in Ioi (0:ℝ), R13.coeff N (P N A V) (F i t) *
        conj (R13.coeff N (P N A V) (F i t)) := by
  let x (i : C) (t : ℝ) := R13.coeff N (P N A V) (F i t)
  let K (t : ℝ) := (1/(2*Real.pi)) • (diag φ V t + diag φ V (-t))
  have hK (t : ℝ) (ht : 0 < t) : ∑ i, x i t * conj (x i t) = K t := by
    have hx (i) := channel_coeff hV N A (hc i t ht) (hi i t ht) (he i t ht)
    simp_rw [x,hx]
    exact h.fold hd V ht
  have hdg := hd.diag_integrable hV
  have hI : Integrable K := (hdg.add hdg.comp_neg).smul (1/(2*Real.pi))
  have hu (i) : IntegrableOn (fun t => x i t * conj (x i t)) (Ioi (0:ℝ)) := by
    have hx : Measurable (x i) := R13.coeff_measurable N (hm i) (continuous_P N A hV).measurable
    apply hI.norm.integrableOn.mono' (hx.mul (Complex.continuous_conj.measurable.comp hx)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [← hK t ht]
    exact norm_one_square_le (fun j => x j t) i
  rw [fold_integral hdg,← integral_smul,← integral_finsetSum Finset.univ (fun i _ => hu i)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (hK t ht).symm

end
end Goldbach.Dyadic2k.HighModulus.R14Mellin
end

/- Source module R14MellinEnergy

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14Mellin
open Filter MeasureTheory Set R13Mass
open BilateralLocal.Petersson (levelMeasure)
open scoped Topology ContDiff ComplexConjugate UpperHalfPlane MatrixGroups
noncomputable section

variable {N : ℕ} [NeZero N] {C : Type} [Fintype C] {F : C → ℝ → ℍ → ℂ}

theorem Channel.P_energy (h : Channel N F) (A : SL(2, ℤ)) {V : ℝ → ℂ} (hV : Test V) :
    (∫ z, P N A V z * conj (P N A V z) ∂levelMeasure N) =
      (∫ z, P N A V z ∂levelMeasure N) / ((levelMeasure N).real univ : ℂ) *
        conj (∫ z, P N A V z ∂levelMeasure N) +
      ∑ i : C, ∫ t in Ioi (0:ℝ), R13.coeff N (P N A V) (F i t) *
        conj (R13.coeff N (P N A V) (F i t)) := by
  obtain ⟨φ,u,v,hd,hu,he⟩ := h.at_cusp A
  have hpair := hd.initial_pair hV hV
  have henergy := hu.energy hd hV h.measurable h.continuous h.invariant he
  rw [hd.regular.pair_shift () () hV hV] at hpair
  refine hpair.trans ?_
  rw [← henergy,P_integral hV N A]
  congr 1
  unfold volResidue
  ring

theorem Channel.energy (h : Channel N F) : R13.ChannelEnergy N F := by
  intro A V hV b c hb hv
  have ht : Test V := ⟨hV,b,c,hb,hv⟩
  have hw := width_pos N A
  have hs : Test (fun y => V (y * width N A)) := by
    simpa only [div_inv_eq_mul] using ht.rescale (inv_pos.mpr hw)
  have he := h.P_energy A hs
  rw [P_rescale] at he
  exact he

end
end Goldbach.Dyadic2k.HighModulus.R14Mellin
end

/- Source module R14MellinRotate

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14Mellin
open scoped ComplexConjugate Classical
noncomputable section

variable {C D : Type} [Fintype C] [Fintype D]
    {u v : C → ℝ → ℂ} {φ : ℂ → ℂ} {Φ : C → C → ℂ → ℂ} {R : ℂ}

theorem Scattering.incoming (h : Scattering Φ R) (a : C) :
    Incoming (fun i _ => delta i a) (fun i t => Φ i a (unit t)) (Φ a a) where
  in_norm t _ := by simp [delta]
  out_norm t _ := by simpa [delta] using h.unitary a a t
  pair t _ := by simp [delta]

def rotate (U : D → C → ℝ → ℂ) (f : C → ℝ → ℂ) (j : D) (t : ℝ) :=
  ∑ i, U j i t * f i t

theorem rotate_pair (U : D → C → ℝ → ℂ) (t : ℝ)
    (hU : ∀ i j, ∑ k, conj (U k i t) * U k j t = delta i j)
    (f g : C → ℝ → ℂ) :
    ∑ k, conj (rotate U f k t) * rotate U g k t = ∑ i, conj (f i t) * g i t := by
  calc
    _ = ∑ k, ∑ i, ∑ j, (conj (U k i t) * U k j t) * (conj (f i t) * g j t) := by
      simp only [rotate,map_sum,map_mul,Finset.sum_mul]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul,hU]
      exact delta_eval i (fun j => conj (f i t) * g j t)

theorem Incoming.rotate_by (h : Incoming u v φ) (U : D → C → ℝ → ℂ)
    (hU : ∀ t : ℝ, 0 < t → ∀ i j, ∑ k, conj (U k i t) * U k j t = delta i j) :
    Incoming (rotate U u) (rotate U v) φ where
  in_norm t ht := (rotate_pair U t (hU t ht) u u).trans (h.in_norm t ht)
  out_norm t ht := (rotate_pair U t (hU t ht) v v).trans (h.out_norm t ht)
  pair t ht := (rotate_pair U t (hU t ht) u v).trans (h.pair t ht)

end
end Goldbach.Dyadic2k.HighModulus.R14Mellin
end

/- Source module R14FluxMode

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14Flux
open Filter MeasureTheory Set R9MS BilateralLocal.Petersson
open scoped ComplexConjugate Topology UpperHalfPlane MatrixGroups Pointwise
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

variable {N : ℕ} {f : ℍ → ℂ} {t : ℂ}
structure Mode (N : ℕ) (t : ℂ) (f : ℍ → ℂ) : Prop where
  invariant : ∀ g : Gamma0Perm N, ∀ z, f (g • z) = f z
  smooth : ∀ i : Gamma0VolumeTile N, ContDiffOn ℝ 2 (onTile f i) positivePlane
  eigen : ∀ i : Gamma0VolumeTile N, ∀ p ∈ positivePlane,
    lap (onTile f i) p = t*onTile f i p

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
      t*((h.greenData Y).tile i).value p :=
  h.eigen i p ((standardCoreHeight_pos hp.1).trans_le hp.2.1)

structure Ambient (N : ℕ) (t : ℂ) (f : ℍ → ℂ) : Prop where
  invariant : ∀ g : Gamma0Perm N, ∀ z, f (g • z) = f z
  smooth : ContDiffOn ℝ 2 (f ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im}
  eigen : ∀ z, cuspPositiveLaplacianAt f z = t*f z

theorem Ambient.modular (h : Ambient N t f) (g : SL(2, ℤ)) :
    let G := fun p => f (g • upperFromCoordinates p)
    ContDiffOn ℝ 2 G positivePlane ∧
      ∀ p ∈ positivePlane, lap G p = t*G p := by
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
        ∀ p ∈ positivePlane, lap (onTile f i) p = t*onTile f i p := by
    obtain ⟨g,hg⟩ := modularPerm_surjective (rightCosetRep (Gamma0Perm N) i)
    unfold onTile gamma0TilePullback
    rw [← hg]
    exact h.modular g
  exact ⟨h.invariant,fun i => (ht i).1,fun i => (ht i).2⟩

variable [NeZero N] {x y : ℂ} {g : ℍ → ℂ}
theorem Mode.green (hf : Mode N x f) (hg : Mode N y g) (n : ℕ)
    (hc : ∀ j : Mouth N, ContinuousOn (topCurrent (scaleCusp j) f g n) (Icc 0 1)) :
    (y-conj x) * (∫ z in assembled N n, g z * conj (f z) ∂levelMeasure N) =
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
  exact h
end
end Goldbach.Dyadic2k.HighModulus.R14Flux
end

/- Source module R14FluxTail

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14Flux
open Filter MeasureTheory Set R9MS BilateralLocal.Petersson
open scoped ComplexConjugate Topology UpperHalfPlane MatrixGroups Pointwise
noncomputable section

structure Tail (t : ℂ) where
  value : ℝ → ℝ → ℂ
  dx : ℝ → ℝ → ℂ
  dy : ℝ → ℝ → ℂ
  dxx : ℝ → ℝ → ℂ
  dyy : ℝ → ℝ → ℂ
  continuous_value : ContinuousOn (Function.uncurry value) (Ici 1 ×ˢ Icc 0 1)
  continuous_dx : ContinuousOn (Function.uncurry dx) (Ici 1 ×ˢ Icc 0 1)
  continuous_dy : ContinuousOn (Function.uncurry dy) (Ici 1 ×ˢ Icc 0 1)
  continuous_dxx : ContinuousOn (Function.uncurry dxx) (Ici 1 ×ˢ Icc 0 1)
  continuous_dyy : ContinuousOn (Function.uncurry dyy) (Ici 1 ×ˢ Icc 0 1)
  hasDerivAt_dx : ∀ y ∈ Ici 1, ∀ x ∈ Icc 0 1,
    HasDerivAt (value y) (dx y x) x
  hasDerivAt_dxx : ∀ y ∈ Ici 1, ∀ x ∈ Icc 0 1,
    HasDerivAt (dx y) (dxx y x) x
  hasDerivAt_dy : ∀ y ∈ Ici 1, ∀ x ∈ Icc 0 1,
    HasDerivAt (fun t => value t x) (dy y x) y
  hasDerivAt_dyy : ∀ y ∈ Ici 1, ∀ x ∈ Icc 0 1,
    HasDerivAt (fun t => dy t x) (dyy y x) y
  periodic_value : ∀ y ∈ Ici 1, value y 1 = value y 0
  periodic_dx : ∀ y ∈ Ici 1, dx y 1 = dx y 0
  eigen : ∀ Y ∈ Ici (1:ℝ), ∀ X ∈ Icc (0:ℝ) 1,
    -(Y:ℂ)^2 * (dxx Y X + dyy Y X) = t * value Y X
  mean : ∀ Y ≥ 1, (∫ X in (0:ℝ)..1, value Y X) = 0
  meanDy : ∀ Y ≥ 1, (∫ X in (0:ℝ)..1, dy Y X) = 0
  cap : ℝ
  nonneg : 0 ≤ cap
  bounded : ∀ Y ≥ 1, ∀ X ∈ Icc (0:ℝ) 1, ‖value Y X‖ ≤ cap
  decays : ∀ Y ≥ 1, ∀ X ∈ Icc (0:ℝ) 1, ‖dy Y X‖ ≤ cap / Y

variable {x y : ℂ} (F : Tail x) (G : Tail y)

def linePair (Y : ℝ) :=
  ∫ X in (0:ℝ)..1, G.value Y X * conj (F.value Y X) / (Y:ℂ)^2

def tailPair (n : ℕ) := ∫ Y in Ioi (topY n), linePair F G Y

def tailFlux (Y : ℝ) :=
  ∫ X in (0:ℝ)..1, G.value Y X * conj (F.dy Y X) - G.dy Y X * conj (F.value Y X)

theorem linePair_bound {Y : ℝ} (hY : 1 ≤ Y) :
    ‖linePair F G Y‖ ≤ G.cap * F.cap * Y ^ (-2:ℝ) := by
  have h₀ : 0 < Y := zero_lt_one.trans_le hY
  rw [Real.rpow_neg h₀.le,Real.rpow_two,← div_eq_mul_inv]
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := G.cap*F.cap/Y^2) ?_)
    (by norm_num)
  intro X hX
  rw [Set.uIoc_of_le zero_le_one] at hX
  have hX := Ioc_subset_Icc_self hX
  rw [norm_div,norm_mul,Complex.norm_conj,norm_pow,Complex.norm_real,Real.norm_of_nonneg h₀.le]
  exact div_le_div_of_nonneg_right (mul_le_mul (G.bounded Y hY X hX) (F.bounded Y hY X hX)
    (norm_nonneg _) G.nonneg) (sq_nonneg _)

theorem linePair_int {a : ℝ} (ha : 1 ≤ a) : IntegrableOn (linePair F G) (Ioi a) := by
  let H := fun p : ℝ × ℝ => G.value p.1 p.2 * conj (F.value p.1 p.2) / (p.1:ℂ)^2
  have he : linePair F G = fun Y => ∫ X in Ioc (0:ℝ) 1, H (Y,X) :=
    funext (fun _ => intervalIntegral.integral_of_le zero_le_one)
  have hc : ContinuousOn H (Ioi a ×ˢ Ioc (0:ℝ) 1) := by
    have hsub : Ioi a ×ˢ Ioc (0:ℝ) 1 ⊆ Ici 1 ×ˢ Icc 0 1 :=
      fun _ hp => ⟨ha.trans hp.1.le,Ioc_subset_Icc_self hp.2⟩
    exact ((G.continuous_value.mono hsub).mul
      (Complex.continuous_conj.comp_continuousOn (F.continuous_value.mono hsub))).div
      ((Complex.continuous_ofReal.comp continuous_fst).pow 2).continuousOn
      (fun p hp => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
        ((zero_lt_one.trans_le ha).trans hp.1).ne'))
  have hm : AEStronglyMeasurable H ((volume.restrict (Ioi a)).prod
      (volume.restrict (Ioc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact hc.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioc)
  have h := integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) (zero_lt_one.trans_le ha)
  refine (h.const_mul (G.cap*F.cap)).mono' ?_ ?_
  · rw [he]; exact hm.integral_prod_right'
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with Y hY
  exact linePair_bound F G (ha.trans (le_of_lt hY))

theorem tailPair_bound (n : ℕ) :
    ‖tailPair F G n‖ ≤ G.cap*F.cap/Real.exp (2*Real.pi*n) := by
  let A := topY n
  have ha : 1 ≤ A := topY_ge n
  have h₀ := zero_lt_one.trans_le ha
  have h := integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) h₀
  have he : (∫ Y in Ioi A, G.cap * F.cap * Y ^ (-2:ℝ)) = G.cap * F.cap / A := by
    rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) h₀]
    norm_num [Real.rpow_neg h₀.le,div_eq_mul_inv]
  refine le_trans (norm_integral_le_of_norm_le (h.const_mul (G.cap*F.cap)) ?_) he.le
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with Y hY
  exact linePair_bound F G (ha.trans (le_of_lt hY))

theorem tailFlux_bound {Y : ℝ} (hY : 1 ≤ Y) :
    ‖tailFlux F G Y‖ ≤ (2*G.cap*F.cap)/Y := by
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := (2*G.cap*F.cap)/Y) ?_) (by norm_num)
  intro X hX
  rw [Set.uIoc_of_le zero_le_one] at hX
  have hX := Ioc_subset_Icc_self hX
  refine le_trans (norm_sub_le _ _) ?_
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj]
  refine le_trans (add_le_add
    (mul_le_mul (G.bounded Y hY X hX) (F.decays Y hY X hX) (norm_nonneg _) G.nonneg)
    (mul_le_mul (G.decays Y hY X hX) (F.bounded Y hY X hX) (norm_nonneg _)
      (div_nonneg G.nonneg (zero_le_one.trans hY)))) ?_
  apply le_of_eq
  ring

theorem tailFlux_limit : Tendsto (tailFlux F G) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h : Tendsto (fun Y : ℝ => (2*G.cap*F.cap)/Y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  exact (eventually_ge_atTop (1:ℝ)).mono fun _ hY => tailFlux_bound F G hY

def Tail.restrict {a : ℝ} (ha : 1 ≤ a) (b : ℝ) : CuspGreenData a b 1 := by
  have sub : Icc a b ×ˢ Icc (0:ℝ) 1 ⊆ Ici (1:ℝ) ×ˢ Icc (0:ℝ) 1 :=
    fun _ hp => ⟨ha.trans hp.1.1,hp.2⟩
  exact {
    value := F.value
    dx := F.dx
    dy := F.dy
    dxx := F.dxx
    dyy := F.dyy
    continuous_value := F.continuous_value.mono sub
    continuous_dx := F.continuous_dx.mono sub
    continuous_dy := F.continuous_dy.mono sub
    continuous_dxx := F.continuous_dxx.mono sub
    continuous_dyy := F.continuous_dyy.mono sub
    hasDerivAt_dx := fun Y hY => F.hasDerivAt_dx Y (ha.trans hY.1)
    hasDerivAt_dy := fun Y hY => F.hasDerivAt_dy Y (ha.trans hY.1)
    hasDerivAt_dxx := fun Y hY => F.hasDerivAt_dxx Y (ha.trans hY.1)
    hasDerivAt_dyy := fun Y hY => F.hasDerivAt_dyy Y (ha.trans hY.1)
    periodic_value := fun Y hY => F.periodic_value Y (ha.trans hY.1)
    periodic_dx := fun Y hY => F.periodic_dx Y (ha.trans hY.1) }

theorem finite_annulus {a b : ℝ} (ha : 1 ≤ a) (hb : a ≤ b) :
    (y-conj x)*(∫ Y in a..b, linePair F G Y) =
      tailFlux F G b - tailFlux F G a := by
  have h := cuspGreen_strip_sesquilinear (zero_lt_one.trans_le ha) hb zero_le_one
    (G.restrict ha b) (F.restrict ha b) (ell := y) (κ := x)
    (fun Y hY => G.eigen Y (ha.trans hY.1)) (fun Y hY => F.eigen Y (ha.trans hY.1))
  exact h

theorem tail_green (n : ℕ) :
    (y-conj x)*tailPair F G n = -tailFlux F G (topY n) := by
  have h := (intervalIntegral_tendsto_integral_Ioi (topY n)
    (linePair_int F G (topY_ge n)) tendsto_id).const_mul (y-conj x)
  have h' := (tailFlux_limit F G).sub_const (tailFlux F G (topY n))
  rw [zero_sub] at h'
  apply tendsto_nhds_unique h
  apply h'.congr'
  filter_upwards [eventually_ge_atTop (topY n)] with b hb
  exact (finite_annulus F G (topY_ge n) hb).symm

end
end Goldbach.Dyadic2k.HighModulus.R14Flux
end

/- Source module R14FluxColumn

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14Flux
open Filter MeasureTheory Set R9MS BilateralLocal.Petersson
open scoped ComplexConjugate Topology UpperHalfPlane MatrixGroups Pointwise
noncomputable section

structure Column (t : ℂ) (u : ℝ → ℝ → ℂ) where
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
  eigen : ∀ y > (0:ℝ), ∀ x, -(y:ℂ)^2*(dxx y x + dyy y x) = t*u y x

variable {t : ℂ} {u v : ℝ → ℝ → ℂ}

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

variable {N : ℕ} [NeZero N] {f : ℍ → ℂ} {t : ℂ}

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

end
end Goldbach.Dyadic2k.HighModulus.R14Flux
end

/- Source module R14FluxPower

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14Flux
open Filter MeasureTheory Set R9MS BilateralLocal.Petersson
open scoped ComplexConjugate Topology UpperHalfPlane MatrixGroups Pointwise
noncomputable section

def height (s a : ℂ) (y : ℝ) := a * (y:ℂ)^s

theorem height_eq (s a : ℂ) {y : ℝ} (hy : 0 < y) :
    height s a y = a * heightBase s y := by
  rw [height,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    ← Complex.ofReal_log hy.le,heightBase,mul_comm (Real.log y:ℂ)]

def powerColumn (a : ℂ) {s t : ℂ} (h : s*(1-s) = t) :
    Column t (fun y _ => height s a y) := by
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
  · exact (continuousOn_const.mul hc).congr (fun _ hp => height_eq s a hp)
  · intro Y hY X
    apply ((heightBase_hasDerivAt s hY).const_mul a).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hY] with y hy
    exact height_eq s a hy
  · intro Y hY X
    exact (heightBaseFirst_hasDerivAt s hY).const_mul a
  · intro Y hY X

    rw [zero_add,height_eq s a hY,← h,heightBaseSecond]
    change -(Y:ℂ)^2 * (a*(s*(s-1)*heightBase s Y/(Y:ℂ)^2)) = s*(1-s)*(a*heightBase s Y)
    field_simp [Complex.ofReal_ne_zero.mpr hY.ne']
    ring

variable {N : ℕ} [NeZero N] {s : ℂ} {f : ℍ → ℂ}

def rest (W : GL (Fin 2) ℝ) (f : ℍ → ℂ) (s a b : ℂ) (Y X : ℝ) :=
  cuspPull W f Y X - height s a Y - height (1-s) b Y

def Mode.restColumn (h : Mode N (s*(1-s)) f) (j : Mouth N) (a b : ℂ) :
    Column (s*(1-s)) (rest (scaleCusp j) f s a b) :=
  ((h.column j).sub (powerColumn a rfl)).sub (powerColumn b (by ring))

structure Test (N : ℕ) [NeZero N] (s : ℂ) (f : ℍ → ℂ) (a b : Mouth N → ℂ) : Prop where
  ambient : Ambient N (s*(1-s)) f
  bound : ∀ j, ∃ C : ℝ, Controlled (rest (scaleCusp j) f s (a j) (b j)) C

variable {a b : Mouth N → ℂ} (h : Test N s f a b)

def Test.tail (j : Mouth N) : Tail (s*(1-s)) :=
  (h.ambient.mode.restColumn j (a j) (b j)).tail (h.bound j).choose_spec

theorem Test.value (j : Mouth N) (X : ℝ) :
    cuspPull (scaleCusp j) f 1 X = (h.tail j).value 1 X + (a j + b j) := by
  change _ = rest (scaleCusp j) f s (a j) (b j) 1 X + _
  simp only [rest,height,Complex.ofReal_one,Complex.one_cpow,mul_one]
  ring

theorem Test.slope (j : Mouth N) (X : ℝ) :
    cuspSlope (scaleCusp j) f 1 X = (h.tail j).dy 1 X + (s * a j + (1-s) * b j) := by
  let W := scaleCusp j
  have he (s c : ℂ) : HasDerivAt (height s c) (c * s) 1 := by
    have hh := ((powerColumn c (s:=s) rfl).hy 1 zero_lt_one X)
    change HasDerivAt (height s c) (c * heightBaseFirst s 1) 1 at hh
    simpa [heightBaseFirst,heightBase] using hh
  have hu := (h.ambient.mode.restColumn j (a j) (b j)).hy 1 zero_lt_one X
  have hv := (hu.add (he (1-s) (b j))).add (he s (a j))
  have hEq : (fun y => rest W f s (a j) (b j) y X + height (1-s) (b j) y + height s (a j) y) =
      fun y => cuspPull W f y X := by funext y; simp [rest]
  have hd : HasDerivAt (fun y => cuspPull W f y X)
      ((h.tail j).dy 1 X + b j * (1-s) + a j * s) 1 := by rw [← hEq];exact hv
  unfold cuspSlope
  rw [hd.deriv]
  ring

end
end Goldbach.Dyadic2k.HighModulus.R14Flux
end

/- Source module R14RegCusp

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14
open Set Filter R9MS BilateralLocal.Petersson
open scoped Topology UpperHalfPlane
noncomputable section
variable {N : ℕ} [NeZero N] {Φ : Weight N} {s : ℂ}

def rowIn (Φ : Weight N) (d s : ℂ) (j : Mouth N) :=
  d * inTerm (translate Φ (cuspRep j)) s * (spanT j:ℂ)^s

def rowOut (Φ : Weight N) (d s : ℂ) (j : Mouth N) :=
  d * outTerm (translate Φ (cuspRep j)) s * (spanT j:ℂ)^(1-s)

def rowRest (Φ : Weight N) (d s : ℂ) (j : Mouth N) :=
  R14Flux.rest (scaleCusp j) (fun z => d * completed Φ z s) s
    (rowIn Φ d s j) (rowOut Φ d s j)

theorem row_invariant (h : Even Φ) (hi : Invariant Φ) (hs : 0 < s.im) (d : ℂ) :
    ∀ g : Gamma0Perm N, ∀ z : ℍ, d * completed Φ (g • z) s = d * completed Φ z s := by
  rintro ⟨_,g,hg,rfl⟩ z
  exact hi.level h hs d g hg z

theorem row_pull (h : Even Φ) (hs : 0 < s.im) (d : ℂ) (j : Mouth N)
    {y : ℝ} (hy : 0 < y) (x : ℝ) :
    cuspPull (scaleCusp j) (fun z => d * completed Φ z s) y x =
      d * completed (translate Φ (cuspRep j))
        (upperFromCoordinates (spanT j*x + (-1/2),spanT j*y)) s := by
  rw [cuspPull,scaleCusp_action j _ hy,completed_act h _ _ hs,neg_div,sub_eq_add_neg]

theorem row_period (h : Even Φ) (hi : Invariant Φ) (hs : 0 < s.im) (j : Mouth N)
    {y : ℝ} (hy : 0 < y) :
    Function.Periodic (fun x : ℝ => completed (translate Φ (cuspRep j))
        (upperFromCoordinates (spanT j*x + (-1/2),spanT j*y)) s) 1 := by
  intro x
  have hf := cuspPull_periodic (f:=fun z => 1 * completed Φ z s)
    (row_invariant h hi hs 1) j y hy x
  rw [row_pull h hs 1 j hy,row_pull h hs 1 j hy,one_mul,one_mul] at hf
  exact hf

theorem rest_eq (h : Even Φ) (hs : 0 < s.im) (d : ℂ) (j : Mouth N)
    {y : ℝ} (hy : 0 < y) (x : ℝ) :
    rowRest Φ d s j y x = d * tail (translate Φ (cuspRep j))
        (upperFromCoordinates (spanT j*x + (-1/2),spanT j*y)) s := by
  have hw := spanT_real j
  rw [rowRest,R14Flux.rest,row_pull h hs _ j hy,completed_horo _ _ (mul_pos hw hy),
    Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg hw.le hy.le,
    Complex.mul_cpow_ofReal_nonneg hw.le hy.le,Complex.ofReal_natCast]
  unfold R14Flux.height rowIn rowOut
  ring

theorem rest_mean (h : Even Φ) (hi : Invariant Φ) (hs : 0 < s.im) (d : ℂ) (j : Mouth N)
    {y : ℝ} (hy : 0 < y) :
    (∫ x in (0:ℝ)..1, rowRest Φ d s j y x) = 0 := by
  simp_rw [rest_eq h hs d j hy]
  rw [intervalIntegral.integral_const_mul,tail_mean _ _ (mul_pos (spanT_real j) hy)
      (spanT_pos j) _ (row_period h hi hs j hy),mul_zero]

def HeightBound (Φ : Weight N) (s : ℂ) (w C : ℝ) : Prop :=
  ∀ x y : ℝ, 1 ≤ y →
      ‖tail Φ (upperFromCoordinates (x,w*y)) s‖ ≤ C ∧
      ∃ v : ℂ, HasDerivAt (fun u => tail Φ (upperFromCoordinates (x,w*u)) s) v y ∧
        ‖v‖ ≤ C/y

theorem rest_control (h : Even Φ) (hi : Invariant Φ) (hs : 0 < s.im) (d : ℂ) (j : Mouth N)
    {C E : ℝ} (hC : 0 ≤ C)
    (hb : HeightBound (translate Φ (cuspRep j)) s (spanT j) C) (he : ‖d‖ * C ≤ E) :
    Controlled (rowRest Φ d s j) E := by
  refine ⟨(mul_nonneg (norm_nonneg _) hC).trans he,fun _ hy => rest_mean h hi hs d j hy,
    fun y hy x _ => ?_,fun y hy x _ => ?_⟩
  · rw [rest_eq h hs d j (zero_lt_one.trans_le hy),norm_mul]
    exact (mul_le_mul_of_nonneg_left (hb _ _ hy).1 (norm_nonneg _)).trans he
  · have hy₀ := zero_lt_one.trans_le hy
    obtain ⟨v,hv,hv'⟩ := (hb (spanT j*x + (-1/2)) _ hy).2
    have hd : HasDerivAt (fun u => rowRest Φ d s j u x) (d*v) y := by
      apply (hv.const_mul d).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hy₀] with u hu
      exact rest_eq h hs d j hu x
    rw [hd.deriv,norm_mul]
    exact (mul_le_mul_of_nonneg_left hv' (norm_nonneg _)).trans
      (by rw [←mul_div_assoc]; exact div_le_div_of_nonneg_right he hy₀.le)

end
end Goldbach.Dyadic2k.HighModulus.R14
end

/- Source module R14RegBound

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14
open Set Complex Filter MeasureTheory R10Petersson R13Mass

open scoped Topology UpperHalfPlane
noncomputable section

private theorem eisenstein_sqrt_le_exp_half (y : ℝ) : Real.sqrt y ≤ Real.exp (y / 2) := by
  calc
    _ ≤ Real.sqrt (Real.exp y) := Real.sqrt_le_sqrt (by linarith [Real.add_one_le_exp y])
    _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring

 
 
theorem maassWhittaker_height_uniform {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r c y : ℝ, 1 ≤ c → a ≤ y →
      ‖maassWhittaker r c y‖ ≤ B * Real.exp (-(c * y / 2)) ∧
        ‖maassWhittakerDeriv r c y‖ ≤ B * (1 + c) * Real.exp (-(c * y / 2)) := by
  obtain ⟨B₀, hB₀, h₀⟩ := maassBesselKDerivative_exp_bound 0 ha
  obtain ⟨B₁, hB₁, h₁⟩ := maassBesselKDerivative_exp_bound 1 ha
  let H := (2 * Real.sqrt a)⁻¹
  let B := B₀ + H * B₀ + B₁
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  refine ⟨B, by dsimp only [B]; positivity, fun r c y hc hy => ?_⟩
  have hy₀ := ha.trans_le hy
  have hcy : a ≤ c * y := hy.trans (le_mul_of_one_le_left hy₀.le hc)
  let E := Real.exp (-(c * y / 2))
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hsmall : Real.exp (-(c * y)) ≤ E := by
    dsimp only [E]
    apply Real.exp_le_exp.mpr
    linarith only [ha,hcy]
  have hs : Real.sqrt y * Real.exp (-(c * y)) ≤ E := by
    refine (mul_le_mul_of_nonneg_right (eisenstein_sqrt_le_exp_half y) (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc) hy₀.le,
      mul_le_mul_of_nonneg_left hy (show 0 ≤ c by linarith)]
  have hi : (2 * Real.sqrt y)⁻¹ ≤ H := (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hy) (by norm_num))
  have hW : ‖maassWhittaker r c y‖ ≤ B₀ * E := by
    rw [maassWhittaker, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ Real.sqrt y * (B₀ * Real.exp (-(c * y))) :=
        mul_le_mul_of_nonneg_left (h₀ r _ hcy) (Real.sqrt_nonneg _)
      _ = B₀ * (Real.sqrt y * Real.exp (-(c * y))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs hB₀
  have h₀B : B₀ ≤ B := by dsimp only [B]; linarith [mul_nonneg hH hB₀]
  refine ⟨hW.trans (mul_le_mul_of_nonneg_right h₀B hE), ?_⟩
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (show 0 ≤ (2 * Real.sqrt y)⁻¹ by positivity),
    Real.norm_of_nonneg (show 0 ≤ c by linarith)]
  calc
    _ ≤ H * (B₀ * E) + Real.sqrt y * (c * (B₁ * Real.exp (-(c * y)))) := by
      gcongr
      · exact (h₀ r _ hcy).trans (mul_le_mul_of_nonneg_left hsmall hB₀)
      · exact h₁ r _ hcy
    _ = (H * B₀) * E + c * B₁ * (Real.sqrt y * Real.exp (-(c * y))) := by ring
    _ ≤ (H * B₀) * E + c * B₁ * E := by gcongr
    _ ≤ B * (1 + c) * E := by
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ hE
      dsimp only [B]
      nlinarith only [hB₀, hB₁, mul_nonneg hH hB₀, mul_nonneg (show 0 ≤ c by linarith) hB₀,
        mul_nonneg (show 0 ≤ c by linarith) (mul_nonneg hH hB₀)]

private theorem exp_height {a c y : ℝ} (ha : 0 < a) (hc : 1 ≤ c) (hy : a ≤ y) :
    Real.exp (-(c*y/2)) ≤ Real.exp (-(c*a/4)) ∧
    y * Real.exp (-(c*y/2)) ≤ 4 * Real.exp (-(c*a/4)) := by
  have hcy := le_mul_of_one_le_left (ha.trans_le hy).le hc
  have hca := mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ c)
  refine ⟨Real.exp_le_exp.mpr (by linarith),?_⟩
  calc
    _ ≤ (4*Real.exp (c*y/4))*Real.exp (-(c*y/2)) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (c*y/4)]) (Real.exp_nonneg _)
    _ ≤ _ := by rw [mul_assoc,←Real.exp_add];gcongr;linarith

theorem mode_uniform {N : ℕ} (Φ : Weight N) [NeZero N] {a : ℝ} (ha : 0 < a) :
    ∃ g : Index → ℝ, Summable g ∧ ∀ t p q, a ≤ q.2 →
      ‖(rowMode Φ t p).value q‖ ≤ g p ∧
      q.2 * ‖(rowMode Φ t p).dValue q (0,1)‖ ≤ g p := by
  obtain ⟨B,hB,h⟩ := weight_bound Φ
  obtain ⟨W,hW,hw⟩ := maassWhittaker_height_uniform ha
  let H := 2*B*Real.sqrt N
  let D := 4*H*W*(1+2*Real.pi)
  refine ⟨_,(power_sum 1 (half_pos (mul_pos Real.pi_pos ha))).mul_left D,fun t p q hq => ?_⟩
  let m := rowIndex p
  let c := 2*Real.pi*(m.natAbs:ℝ)
  have hc : 1 ≤ c := by
    unfold c m
    rw [row_size]
    exact one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) (size_one p)
  have hc' : 0 ≤ c := zero_le_one.trans hc
  have hy := ha.trans_le hq
  have hh : 0 ≤ H := by unfold H; positivity
  have hf : ‖rowCoeff Φ t p‖ ≤ H := row_coeff_bound h t p
  have hy' : (rowMode Φ t p).dValue q (0,1) = rowCoeff Φ t p * eisensteinWhittakerModeY t m q := by
    change rowCoeff Φ t p * ((0:ℝ) • eisensteinWhittakerModeX t m q +
         (1:ℝ) • eisensteinWhittakerModeY t m q) = _
    rw [zero_smul,one_smul,zero_add]
  rw [hy']
  change ‖rowCoeff Φ t p * (BilateralLocal.Petersson.cuspPhase m q.1 * (maassWhittaker t c q.2:ℂ))‖ ≤ _ ∧
    q.2 * ‖rowCoeff Φ t p * (BilateralLocal.Petersson.cuspPhase m q.1 * (maassWhittakerDeriv t c q.2:ℂ))‖ ≤ _
  simp only [norm_mul,R10Petersson.cuspPhase_norm,one_mul,Complex.norm_real,pow_one]
  obtain ⟨hv,hd⟩ := hw t c q.2 hc hq
  obtain ⟨he,hye⟩ := exp_height ha hc hq
  have hpc : 1+c ≤ (1+2*Real.pi)*size p := by
    unfold c m
    rw [row_size]
    linarith [size_one p]
  have hs : c*a/4 = Real.pi*a/2 * size p := by unfold c m;rw [row_size];ring
  have hb : H * (W * (1+c)) * (4 * Real.exp (-(c*a/4))) ≤
      D * (size p * Real.exp (-(Real.pi*a/2) * size p)) := by
    rw [hs,neg_mul]
    calc
      _ ≤ H * (W * ((1+2*Real.pi)*size p)) * (4*Real.exp (-(Real.pi*a/2 * size p))) := by gcongr
      _ = _ := by unfold D;ring
  constructor
  · apply le_trans _ hb
    calc
      _ ≤ H * (W * Real.exp (-(c*q.2/2))) := by gcongr
      _ = H * (W * 1) * Real.exp (-(c*q.2/2)) := by ring
      _ ≤ _ := by gcongr;linarith;linarith [Real.exp_pos (-(c*a/4))]
  · apply le_trans _ hb
    calc
      _ ≤ q.2 * (H * (W * (1+c) * Real.exp (-(c*q.2/2)))) := by gcongr
      _ = H * (W*(1+c)) * (q.2 * Real.exp (-(c*q.2/2))) := by ring
      _ ≤ _ := by gcongr

end
end Goldbach.Dyadic2k.HighModulus.R14
end

/- Source module R14RegSlope

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14
open Set Filter MeasureTheory
open BilateralLocal.Petersson (upperFromCoordinates)
open scoped Topology UpperHalfPlane
noncomputable section
variable {N : ℕ} [NeZero N]

theorem rowSeries_uniform (Φ : Weight N) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (q : ℝ × ℝ), a ≤ q.2 →
      ‖(rowSeries Φ t).value q‖ ≤ C ∧ q.2 * ‖(rowSeries Φ t).dValue q (0,1)‖ ≤ C := by
  obtain ⟨g,hg,h⟩ := mode_uniform Φ ha
  have hpos (p : Index) : 0 ≤ g p := (norm_nonneg _).trans (h 0 p (0,a) le_rfl).1
  refine ⟨∑' p, g p, tsum_nonneg hpos,fun t q hq => ?_⟩
  obtain ⟨f,hf,hb⟩ := row_bound Φ t a ha
  have hs : Summable (fun p => (rowMode Φ t p).dValue q) :=
    Summable.of_norm_bounded hf (fun p => (hb p q hq).2.1)
  constructor
  · have hv : Summable (fun p => ‖(rowMode Φ t p).value q‖) :=
      hg.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => (h t p q hq).1)
    exact (norm_tsum_le_tsum_norm hv).trans (hv.tsum_le_tsum (fun p => (h t p q hq).1) hg)
  · have hD : (rowSeries Φ t).dValue q (0,1) = ∑' p, (rowMode Φ t p).dValue q (0,1) :=
      (ContinuousLinearMap.apply ℝ ℂ (0,1)).map_tsum hs
    rw [hD]
    have hv : Summable (fun p => ‖(rowMode Φ t p).dValue q (0,1)‖) :=
      ((ContinuousLinearMap.apply ℝ ℂ (0,1)).summable hs).norm
    refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hv) (ha.trans_le hq).le).trans ?_
    rw [← tsum_mul_left]
    exact (hv.mul_left q.2).tsum_le_tsum (fun p => (h t p q hq).2) hg

theorem tail_coord (Φ : Weight N) (t x : ℝ) {y : ℝ} (hy : 0 < y) :
    tail Φ (upperFromCoordinates (x,y)) (rowParam t) =
      (rowSeries Φ t).value (x/N,y/N) := by
  rw [← row_series_value,upperFromCoordinates,UpperHalfPlane.ofComplex_apply_of_im_pos (z:=⟨x,y⟩) hy]
  rfl

theorem tail_height (Φ : Weight N) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t x y : ℝ, a ≤ y →
      ‖tail Φ (upperFromCoordinates (x,y)) (rowParam t)‖ ≤ C := by
  have hN := Nat.cast_pos (α:=ℝ) |>.mpr (NeZero.pos N)
  obtain ⟨C,hC,h⟩ := rowSeries_uniform Φ (div_pos ha hN)
  refine ⟨C,hC,fun t x y hy => ?_⟩
  rw [tail_coord _ _ _ (ha.trans_le hy)]
  exact (h t _ (div_le_div_of_nonneg_right hy hN.le)).1

theorem tail_slope (Φ : Weight N) {w : ℝ} (hw : 0 < w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t x y : ℝ, 1 ≤ y →
      ‖tail Φ (upperFromCoordinates (x,w*y)) (rowParam t)‖ ≤ C ∧
      ∃ v : ℂ, HasDerivAt (fun u => tail Φ (upperFromCoordinates (x,w*u)) (rowParam t)) v y ∧
        ‖v‖ ≤ C/y := by
  have hN := Nat.cast_pos (α:=ℝ) |>.mpr (NeZero.pos N)
  let a := w/N
  have ha : 0 < a := div_pos hw hN
  obtain ⟨C,hC,h⟩ := rowSeries_uniform Φ ha
  refine ⟨C,hC,fun t x y hy => ?_⟩
  have hy₀ := zero_lt_one.trans_le hy
  let p (u : ℝ) : ℝ × ℝ := (x/N,a*u)
  have hp : a ≤ (p y).2 := le_mul_of_one_le_right ha.le hy
  obtain ⟨hv,hd⟩ := h t (p y) hp
  have he (u : ℝ) (hu : 0 < u) :
      tail Φ (upperFromCoordinates (x,w*u)) (rowParam t) = (rowSeries Φ t).value (p u) := by
    rw [tail_coord _ _ _ (mul_pos hw hu)]
    unfold p a
    rw [div_mul_eq_mul_div]
  have hlin : HasDerivAt p (0,a) y := by
    refine (hasDerivAt_const (x:=y) (x/N)).prodMk ?_
    simpa only [id_eq,mul_one] using (hasDerivAt_id y).const_mul a
  have hD := ((rowSeries Φ t).hasFDerivAt_value (p y) (ha.trans_le hp)).comp_hasDerivAt y hlin
  refine ⟨(he y hy₀).symm ▸ hv,_,hD.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [Ioi_mem_nhds hy₀] with u hu
    exact he u hu
  · rw [show ((0,a):ℝ × ℝ) = a • (0,1) by ext <;> simp,map_smul,norm_smul,
       Real.norm_of_nonneg ha.le,le_div_iff₀ hy₀,mul_right_comm]
    exact hd

end
end Goldbach.Dyadic2k.HighModulus.R14
end

/- Source module R14RegLocal

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14
open Set Filter MeasureTheory R9MS
open scoped Topology UpperHalfPlane
noncomputable section
variable {N : ℕ} [NeZero N] {b : ℝ → ℂ}

theorem rowParam_diff : ContDiff ℝ 1 rowParam :=
  contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)

theorem in_diff (Φ : Weight N) :
    ContDiffOn ℝ 1 (fun t => inTerm Φ (rowParam t)) (Ioi 0) := by
  intro t ht
  have h : AnalyticAt ℝ (inTerm Φ) (rowParam t) := (in_analytic Φ _
    (by rw [row_im]; exact (show 0 < t from ht).ne')).restrictScalars
  exact (h.contDiffAt.comp t rowParam_diff.contDiffAt).contDiffWithinAt

theorem out_diff (Φ : Weight N) :
    ContDiffOn ℝ 1 (fun t => outTerm Φ (rowParam t)) (Ioi 0) := by
  intro t ht
  have h : AnalyticAt ℝ (outTerm Φ) (rowParam t) := (out_analytic Φ _
    (by rw [row_im]; exact (show 0 < t from ht).ne')).restrictScalars
  exact (h.contDiffAt.comp t rowParam_diff.contDiffAt).contDiffWithinAt

theorem pos_extend (hb : ContDiffOn ℝ 1 b (Ioi 0)) {a : ℝ} (ha : 0 < a) :
    ∃ c : ℝ → ℂ, ContDiff ℝ 1 c ∧ ∀ x ≥ a, c x = b x := by
  obtain ⟨f,hf,_,hs,h₁⟩ := exists_contDiff_support_eq_eq_one_iff (n:=1)
    (s:=Ioi (a/2)) (t:=Ici a) isOpen_Ioi isClosed_Ici (fun _ hx =>
      (half_lt_self ha).trans_le hx)
  refine ⟨fun x => f x • b x,contDiff_iff_contDiffAt.mpr (fun x => ?_),fun x hx => ?_⟩
  · by_cases h : 0 < x
    · exact hf.contDiffAt.smul (hb.contDiffAt (Ioi_mem_nhds h))
    · apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds (show x < a/2 by linarith)] with y hy
      have hz : y ∉ Function.support f := by rw [hs];exact not_lt.mpr (show y < a/2 from hy).le
      rw [Function.notMem_support.mp hz,zero_smul]
  · dsimp only; rw [(h₁ _).mp hx,one_smul]

theorem row_local (Φ : Weight N) (hb : Measurable b) (hc : ContDiffOn ℝ 1 b (Ioi 0)) :
    LocalFamily (rowFamily Φ b) := by
  refine ⟨row_measurable Φ hb,fun u v hu K hK => ?_⟩
  have hs : Icc u v ⊆ Ioi (0:ℝ) := fun _ ht => hu.trans_le ht.1
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn ((in_diff Φ).continuousOn.mono hs)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn ((out_diff Φ).continuousOn.mono hs)
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.continuousOn.mono hs)
  obtain h0|h0 := K.eq_empty_or_nonempty
  · subst K; exact ⟨0,fun _ _ _ he => he.elim⟩
  obtain ⟨z₀,_,hmin⟩ := hK.exists_isMinOn h0 UpperHalfPlane.continuous_im.continuousOn
  obtain ⟨H,hH⟩ := hK.exists_bound_of_continuousOn
    (Real.continuous_sqrt.comp UpperHalfPlane.continuous_im).continuousOn
  obtain ⟨C,_,hC⟩ := tail_height Φ z₀.im_pos
  refine ⟨D*(A*H+B*H+C),fun t ht z hz => ?_⟩
  have hy : Real.sqrt z.im ≤ H := by
    simpa only [Function.comp_apply,Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hH z hz
  have hi : ‖(z.im:ℂ)^rowParam t‖ ≤ H := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos z.im_pos,show (rowParam t).re = 1/2 by
        norm_num [rowParam],← Real.sqrt_eq_rpow]
    exact hy
  have ho : ‖(z.im:ℂ)^(1-rowParam t)‖ ≤ H := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos z.im_pos,show (1-rowParam t).re = 1/2 by
        norm_num [rowParam],← Real.sqrt_eq_rpow]
    exact hy
  have he : ‖tail Φ z (rowParam t)‖ ≤ C := by
    have hh := hC t z.re z.im (hmin hz)
    rwa [show BilateralLocal.Petersson.upperFromCoordinates (z.re,z.im) = z from BilateralLocal.Petersson.upperFromCoordinates_upperCoordinates z] at hh
  rw [rowFamily,norm_mul,completed]
  refine mul_le_mul (hD t ht) ((norm_add_le _ _).trans (add_le_add ?_ he))
    (norm_nonneg _) ((norm_nonneg _).trans (hD t ht))
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul (hA t ht) hi (norm_nonneg _) ((norm_nonneg _).trans (hA t ht))
  · rw [norm_mul]
    exact mul_le_mul (hB t ht) ho (norm_nonneg _) ((norm_nonneg _).trans (hB t ht))

end
end Goldbach.Dyadic2k.HighModulus.R14
end

/- Source module R14RegBox

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14
open Set Filter MeasureTheory R9MS
open scoped Topology UpperHalfPlane
noncomputable section
variable {N : ℕ} [NeZero N] {Φ : Weight N} {b : ℝ → ℂ}

theorem rowIn_diff (Φ : Weight N) (hc : ContDiffOn ℝ 1 b (Ioi 0)) (j : Mouth N) :
    ContDiffOn ℝ 1 (fun t => rowIn Φ (b t) (rowParam t) j) (Ioi 0) := by
  have hw : (spanT j:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (spanT_pos j).ne'
  unfold rowIn
  simp_rw [Complex.cpow_def_of_ne_zero hw]
  apply (hc.mul (in_diff _)).mul
  exact (contDiff_const.mul rowParam_diff).cexp.contDiffOn

theorem rowOut_diff (Φ : Weight N) (hc : ContDiffOn ℝ 1 b (Ioi 0)) (j : Mouth N) :
    ContDiffOn ℝ 1 (fun t => rowOut Φ (b t) (rowParam t) j) (Ioi 0) := by
  have hw : (spanT j:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (spanT_pos j).ne'
  unfold rowOut
  simp_rw [Complex.cpow_def_of_ne_zero hw]
  apply (hc.mul (out_diff _)).mul
  exact (contDiff_const.mul (contDiff_const.sub rowParam_diff)).cexp.contDiffOn

theorem rowRest_eq (Φ : Weight N) (b : ℝ → ℂ) (t : ℝ) (j : Mouth N) :
    remainder (scaleCusp j) (rowFamily Φ b t) t (rowIn Φ (b t) (rowParam t) j)
      (rowOut Φ (b t) (rowParam t) j) = rowRest Φ (b t) (rowParam t) j := by
  funext y x
  have he : (2:ℂ)⁻¹ + ((-t:ℝ):ℂ) * Complex.I = 1-rowParam t := by
    unfold rowParam
    rw [Complex.ofReal_neg]
    ring
  simp only [remainder,powerEdge,rowRest,R14Flux.rest,R14Flux.height,he,
    show (2:ℂ)⁻¹ + (t:ℂ) * Complex.I = rowParam t by rw [rowParam,one_div]]
  rfl

theorem row_control (h : Even Φ) (hi : Invariant Φ) (hc : ContDiffOn ℝ 1 b (Ioi 0))
    {l u : ℝ} (hl : 0 < l) :
    ∃ E : ℝ, ∀ j t, t ∈ Icc l u → Controlled (rowRest Φ (b t) (rowParam t) j) E := by
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn.mono (show Icc l u ⊆ Ioi (0:ℝ) from fun _ ht => hl.trans_le ht.1))
  have hx (j : Mouth N) : ∃ C, 0 ≤ C ∧ ∀ t,
      HeightBound (translate Φ (cuspRep j)) (rowParam t) (spanT j) C :=
    tail_slope _ (spanT_real j)
  choose C hC hB using hx
  obtain ⟨E,hE⟩ := (Set.finite_range (fun j => D * C j)).bddAbove
  refine ⟨E, fun j t ht => rest_control h hi ?_ _ _ (hC j) (hB j t) ?_⟩
  · rw [row_im];exact hl.trans_le ht.1
  · exact (mul_le_mul_of_nonneg_right (hD t ht) (hC j)).trans (hE (mem_range_self j))

theorem row_box (h : Even Φ) (hi : Invariant Φ) (hc : ContDiffOn ℝ 1 b (Ioi 0))
    {l u : ℝ} (hl : 0 < l) :
    ∃ P : PhysicalBox N (rowFamily Φ b) l u, ∀ j t, t ∈ Icc l u →
      P.a j t = rowIn Φ (b t) (rowParam t) j ∧
      P.b j t = rowOut Φ (b t) (rowParam t) j := by
  choose A hA hA' using fun j => pos_extend (rowIn_diff Φ hc j) hl
  choose B hB hB' using fun j => pos_extend (rowOut_diff Φ hc j) hl
  obtain ⟨C,hC⟩ := row_control (u:=u) h hi hc hl
  refine ⟨⟨fun _ ht => row_ambient h hi b (hl.trans_le ht.1),A,B,hA,hB,C,?_⟩,
    fun j t ht => ⟨hA' j t ht.1,hB' j t ht.1⟩⟩
  intro j t ht
  rw [hA' j t ht.1,hB' j t ht.1,rowRest_eq]
  exact hC j t ht

end
end Goldbach.Dyadic2k.HighModulus.R14
end

/- Source module R14FluxGreen

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14Flux
open Filter MeasureTheory Set R9MS BilateralLocal.Petersson
open scoped ComplexConjugate Topology UpperHalfPlane MatrixGroups Pointwise
noncomputable section

variable {x : ℂ} (F : Tail x)
private theorem plain_pair {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (h₁ : (∫ X in (0:ℝ)..1, f X) = 0)
    (h₂ : (∫ X in (0:ℝ)..1, g X) = 0) (A B : ℂ) :
    (∫ X in (0:ℝ)..1, (f X + A)*(g X + B)) =
      (∫ X in (0:ℝ)..1, f X * g X) + A*B := by
  have hi : IntervalIntegrable (fun X => f X * g X) volume 0 1 :=
    (hf.mul hg).intervalIntegrable_of_Icc zero_le_one
  have hj := (hf.intervalIntegrable_of_Icc zero_le_one (μ := volume)).mul_const B
  have hk := (hg.intervalIntegrable_of_Icc zero_le_one (μ := volume)).const_mul A
  simp_rw [show ∀ X, (f X + A)*(g X+B) =
    f X * g X + f X * B + A * g X + A * B by intro X;ring]
  rw [intervalIntegral.integral_add ((hi.add hj).add hk) intervalIntegrable_const,
    intervalIntegral.integral_add (hi.add hj) hk,intervalIntegral.integral_add hi hj,
    intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,h₁,h₂,
    intervalIntegral.integral_const]
  simp

private theorem mean_pair {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (h₁ : (∫ X in (0:ℝ)..1, f X) = 0)
    (h₂ : (∫ X in (0:ℝ)..1, g X) = 0) (A B : ℂ) :
    (∫ X in (0:ℝ)..1, (f X + A)*conj (g X + B)) =
      (∫ X in (0:ℝ)..1, f X * conj (g X)) + A*conj B := by
  have hp : (∫ X in (0:ℝ)..1, conj (g X)) = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one,integral_conj,
      ← intervalIntegral.integral_of_le zero_le_one,h₂,map_zero]
  simp_rw [map_add]
  exact plain_pair hf (Complex.continuous_conj.comp_continuousOn hg) h₁ hp _ _

theorem Tail.cont {Y : ℝ} (hY : 1 ≤ Y) : ContinuousOn (F.value Y) (Icc 0 1) :=
  F.continuous_value.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ h => ⟨hY,h⟩)

theorem Tail.contDy {Y : ℝ} (hY : 1 ≤ Y) : ContinuousOn (F.dy Y) (Icc 0 1) :=
  F.continuous_dy.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ h => ⟨hY,h⟩)

private theorem mult_int {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) :
    IntervalIntegrable (fun X => f X * conj (g X)) volume 0 1 :=
  (hf.mul (Complex.continuous_conj.comp_continuousOn hg)).intervalIntegrable_of_Icc zero_le_one

def boundary (s a b : ℂ) := (a+b) * conj (s*a+(1-s)*b) - (s*a+(1-s)*b) * conj (a+b)

theorem top_zero : topY 0 = 1 := by simp [topY]

variable {N : ℕ} [NeZero N] {s : ℂ} {f : ℍ → ℂ}
    {a b : Mouth N → ℂ} (h : Test N s f a b)

include h in
theorem Test.current (j : Mouth N) :
    ContinuousOn (topCurrent (scaleCusp j) f f 0) (Icc 0 1) := by
  have h₁ : ContinuousOn (cuspPull (scaleCusp j) f 1) (Icc 0 1) := by
    simp_rw [show cuspPull (scaleCusp j) f 1 =
      fun X => (h.tail j).value 1 X + (a j + b j) from funext (h.value j)]
    exact ((h.tail j).cont le_rfl).add continuousOn_const
  have h₂ : ContinuousOn (cuspSlope (scaleCusp j) f 1) (Icc 0 1) := by
    simp_rw [show cuspSlope (scaleCusp j) f 1 =
      fun X => (h.tail j).dy 1 X + (s * a j + (1-s)*b j) from funext (h.slope j)]
    exact ((h.tail j).contDy le_rfl).add continuousOn_const
  unfold topCurrent
  rw [top_zero]
  exact (h₁.mul (Complex.continuous_conj.comp_continuousOn h₂)).sub
    (h₂.mul (Complex.continuous_conj.comp_continuousOn h₁))

include h in
theorem Test.flux (j : Mouth N) :
    actualFlux (scaleCusp j) f f 0 =
      boundary s (a j) (b j) + tailFlux (h.tail j) (h.tail j) 1 := by
  let U := h.tail j
  have h₁ := U.cont (Y:=1) le_rfl
  have h₂ := U.contDy (Y:=1) le_rfl
  have h₃ : ContinuousOn (fun X => U.value 1 X + (a j+b j)) (Icc 0 1) := h₁.add continuousOn_const
  have h₄ : ContinuousOn (fun X => U.dy 1 X + (s*a j+(1-s)*b j)) (Icc 0 1) :=
    h₂.add continuousOn_const
  simp_rw [actualFlux,top_zero,h.value,h.slope]
  rw [tailFlux,intervalIntegral.integral_sub (mult_int h₃ h₄) (mult_int h₄ h₃),
    intervalIntegral.integral_sub (mult_int h₁ h₂) (mult_int h₂ h₁)]
  rw [mean_pair h₁ h₂ (U.mean 1 le_rfl) (U.meanDy 1 le_rfl),
      mean_pair h₂ h₁ (U.meanDy 1 le_rfl) (U.mean 1 le_rfl)]
  unfold boundary
  ring

theorem tail_nonneg (F : Tail x) :
    ∃ r : ℝ, 0 ≤ r ∧ tailPair F F 0 = (r:ℂ) := by
  let g (Y X : ℝ) := ‖F.value Y X‖^2 / Y^2
  refine ⟨∫ Y in Ioi (topY 0), ∫ X in Ioc (0:ℝ) 1, g Y X,
    integral_nonneg (fun _ => integral_nonneg (fun _ => by unfold g; positivity)),?_⟩
  simp only [tailPair,linePair,intervalIntegral.integral_of_le zero_le_one,
    Complex.mul_conj,← integral_complex_ofReal,g,Complex.ofReal_div,Complex.ofReal_pow,Complex.sq_norm]

theorem core_nonneg (f : ℍ → ℂ) (N : ℕ) [NeZero N] :
    ∃ r : ℝ, 0 ≤ r ∧ (∫ z in assembled N 0, f z * conj (f z) ∂levelMeasure N) = (r:ℂ) := by
  refine ⟨∫ z in assembled N 0, ‖f z‖^2 ∂levelMeasure N,
    integral_nonneg (fun _ => sq_nonneg _),?_⟩
  simp only [← integral_complex_ofReal,Complex.mul_conj,Complex.sq_norm]

include h in
theorem Test.green [Fintype (Mouth N)] :
    ∃ r : ℝ, 0 ≤ r ∧ ∑ j, boundary s (a j) (b j) =
      (s*(1-s)-conj (s*(1-s))) * (r:ℂ) := by
  let L := s*(1-s)-conj (s*(1-s))
  obtain ⟨r₀,hr₀,h₀⟩ := core_nonneg f N
  choose r hr he using fun j => tail_nonneg (h.tail j)
  refine ⟨r₀ + ∑ j, r j,add_nonneg hr₀ (Finset.sum_nonneg fun j _ => hr j),?_⟩
  have hG := h.ambient.mode.green h.ambient.mode 0 h.current
  rw [h₀,tsum_fintype] at hG
  have hu (j) : tailFlux (h.tail j) (h.tail j) 1 = -(L * (r j:ℂ)) := by
    have hz := tail_green (h.tail j) (h.tail j) 0
    rw [top_zero,he] at hz
    exact neg_eq_iff_eq_neg.mp hz.symm
  simp_rw [h.flux,hu] at hG
  rw [Finset.sum_add_distrib,Finset.sum_neg_distrib,← Finset.mul_sum] at hG
  rw [Complex.ofReal_add,Complex.ofReal_sum,mul_add]
  exact sub_eq_iff_eq_add.mp (by rw [sub_eq_add_neg]; exact hG.symm)

end
end Goldbach.Dyadic2k.HighModulus.R14Flux
end

/- Source module R14FluxGrowth

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R14Flux
open Filter MeasureTheory Set R9MS BilateralLocal.Petersson
open scoped ComplexConjugate Topology UpperHalfPlane MatrixGroups Pointwise
noncomputable section

theorem boundary_im (s a b : ℂ) :
    (boundary s a b).im = 2*s.im*(‖b‖^2-‖a‖^2) + 2*(2*s.re-1)*(b * conj a).im := by
  simp only [boundary,Complex.sq_norm,Complex.normSq_apply,Complex.mul_im,Complex.mul_re,
    Complex.add_im,Complex.add_re,Complex.sub_im,Complex.sub_re,Complex.one_im,Complex.one_re,
    Complex.conj_im,Complex.conj_re]
  ring

theorem current_im (s : ℂ) (r : ℝ) :
    ((s*(1-s)-conj (s*(1-s)))*(r:ℂ)).im = -2*s.im*(2*s.re-1)*r := by
  simp only [Complex.mul_im,Complex.sub_im,Complex.conj_im,Complex.ofReal_im,Complex.ofReal_re,
    Complex.one_im,Complex.sub_re,Complex.one_re,mul_zero,zero_add]
  ring

theorem boundary_lower {s : ℂ} (h₀ : 1/2 ≤ s.re) (h₁ : s.re ≤ 2)
    (ht : 1 ≤ |s.im|) (a b : ℂ) :
    s.im^2*(‖b‖^2 - 11*‖a‖^2) ≤ s.im*(boundary s a b).im := by
  have hj : |(b*conj a).im| ≤ ‖b‖*‖a‖ := by
    simpa only [norm_mul,RCLike.norm_conj] using Complex.abs_im_le_norm (b*conj a)
  have ht' : |s.im| ≤ s.im^2 := by nlinarith [sq_abs s.im]
  have hu : |s.im| * |(b*conj a).im| ≤ s.im^2 * (‖b‖*‖a‖) :=
    mul_le_mul ht' hj (abs_nonneg _) (sq_nonneg _)
  have hv : |s.im*(2*(2*s.re-1)*(b*conj a).im)| ≤ 6*(s.im^2 * (‖b‖*‖a‖)) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 2*(2*s.re-1) by linarith),mul_left_comm]
    exact mul_le_mul (by linarith) hu (by positivity) (by norm_num)
  rw [boundary_im]
  nlinarith [neg_le_of_abs_le hv,mul_nonneg (sq_nonneg s.im) (sq_nonneg (‖b‖-3*‖a‖))]

variable {N : ℕ} [NeZero N] {s : ℂ} {f : ℍ → ℂ} {a b : Mouth N → ℂ} (h : Test N s f a b)
include h

theorem Test.mass_bound [Fintype (Mouth N)] (h₀ : 1/2 ≤ s.re) (h₁ : s.re ≤ 2)
    (ht : 1 ≤ |s.im|) : (∑ j, ‖b j‖^2) ≤ 11 * ∑ j, ‖a j‖^2 := by
  obtain ⟨r,hr,he⟩ := h.green
  have he' := congrArg Complex.im he
  rw [Complex.im_sum,current_im] at he'
  have hl := Finset.sum_le_sum (s:=Finset.univ)
    (fun (j : Mouth N) _ => boundary_lower h₀ h₁ ht (a j) (b j))
  rw [←Finset.mul_sum,←Finset.mul_sum,he',Finset.sum_sub_distrib,←Finset.mul_sum] at hl
  have hp : 0 < s.im^2 := by nlinarith [sq_abs s.im]
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_right _ hp
  have hj := mul_nonneg hp.le (mul_nonneg (show 0 ≤ 2*s.re-1 by linarith) hr)
  exact hl.trans (by nlinarith)

theorem Test.conserve [Fintype (Mouth N)] (h₀ : s.re = 1/2) (ht : s.im ≠ 0) :
    (∑ j, ‖b j‖^2) = ∑ j, ‖a j‖^2 := by
  obtain ⟨r,_,he⟩ := h.green
  have he' := congrArg Complex.im he
  rw [Complex.im_sum,current_im] at he'
  simp only [boundary_im,h₀,show (2:ℝ)*(1/2)-1=0 by norm_num,mul_zero,zero_mul,add_zero,
    ←Finset.mul_sum,Finset.sum_sub_distrib] at he'
  exact sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_left (mul_ne_zero two_ne_zero ht))

theorem Test.coeff_bound (h₀ : 1/2 ≤ s.re) (h₁ : s.re ≤ 2) (ht : 1 ≤ |s.im|)
    (j₀ : Mouth N) (ha : a = fun j => R14Mellin.delta j j₀) (j : Mouth N) :
    ‖b j‖ ≤ 4 := by
  let _ : Fintype (Mouth N) := Fintype.ofFinite _
  have he := h.mass_bound h₀ h₁ ht
  have hj := Finset.single_le_sum (f:=fun i => ‖b i‖^2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ j)
  have hu : (∑ i, ‖a i‖^2) = 1 := by
    rw [ha]
    rw [Finset.sum_eq_single j₀]
    · simp [R14Mellin.delta]
    · intro i _ hi; simp [R14Mellin.delta,hi]
    · simp
  rw [hu] at he
  nlinarith

omit h in
theorem growth {φ : ℂ → ℂ} (j₀ j : Mouth N)
    (hφ : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ∃ f b, Test N s f (fun i => R14Mellin.delta i j₀) b ∧ b j = φ s) :
    R14Mellin.Growth φ 2 := by
  refine ⟨4,0,by norm_num,?_⟩
  intro s h₀ h₁ ht
  obtain ⟨f,b,hb,hj⟩ := hφ s h₀ h₁ ht
  rw [← hj,pow_zero,mul_one]
  exact hb.coeff_bound h₀ h₁ ht j₀ rfl j

omit h in
theorem growth_of_reflection {φ : ℂ → ℂ} (j₀ j : Mouth N)
    (hφ : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 2 → 1 ≤ s.im →
      ∃ f b, Test N s f (fun i => R14Mellin.delta i j₀) b ∧ b j = φ s)
    (hc : ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 2 → 1 ≤ s.im → φ (conj s) = conj (φ s)) :
    R14Mellin.Growth φ 2 := by
  have hp (s : ℂ) (h₀ : 1/2 ≤ s.re) (h₁ : s.re ≤ 2) (ht : 1 ≤ s.im) : ‖φ s‖ ≤ 4 := by
    obtain ⟨f,b,hb,hj⟩ := hφ s h₀ h₁ ht
    rw [← hj]
    exact hb.coeff_bound h₀ h₁ (ht.trans (le_abs_self _)) j₀ rfl j
  refine ⟨4,0,by norm_num,?_⟩
  intro s h₀ h₁ ht
  rw [pow_zero,mul_one]
  rcases le_abs.mp ht with ht|ht
  · exact hp s h₀ h₁ ht
  · have ht' : 1 ≤ (conj s).im := by rw [Complex.conj_im]; linarith
    have hu := hc (conj s) h₀ h₁ ht'
    rw [starRingEnd_self_apply] at hu
    rw [hu,RCLike.norm_conj]
    exact hp (conj s) h₀ h₁ ht'

end
end Goldbach.Dyadic2k.HighModulus.R14Flux
end

