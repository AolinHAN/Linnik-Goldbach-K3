import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part052


/- Source module R15SpecPrices

-/
section
open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

variable {N : ℕ} [NeZero N] {ε : ℤ} {S : Finset ℕ} {T : ℕ}

def ordinaryCost (N : ℕ) (ε : ℤ) (T : ℕ) (S : Finset ℕ) (c : ℕ → ℂ) :=
  4*testLoss*T * ∑ l ∈ range (256*T+1), cost N ε (probe l) S c

def exceptionalCost (N : ℕ) (ε : ℤ) (S : Finset ℕ) (c : ℕ → ℂ) :=
  (exceptionalMinimum^2)⁻¹ * cost N ε (profile 0 small) S c

theorem selected_mul (hT : 1 ≤ T) {t : ℝ} (ht : |t| ≤ 4*T) (v : ℂ) :
    ‖v‖^2 ≤ 4*testLoss*T * ∑ l ∈ range (256*T+1), ‖v * transform (probe l) (ordinaryK t)‖^2 := by
  obtain ⟨l,hm,hk⟩ := selected hT ht
  have := testLoss_pos
  calc
    _ ≤ (4*testLoss*T * ‖transform (probe l) (ordinaryK t)‖^2) * ‖v‖^2 :=
      le_mul_of_one_le_left (sq_nonneg _) hk
    _ = 4*testLoss*T * ‖v * transform (probe l) (ordinaryK t)‖^2 := by rw [norm_mul,mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun l =>
      ‖v * transform (probe l) (ordinaryK t)‖^2) (fun _ _ => sq_nonneg _) hm) (by positivity)

theorem probe_supported (l : ℕ) :
    Continuous (probe l) ∧ ∃ a b, 0 < a ∧ ∀ u ∉ Set.Icc a b, probe l u = 0 := by
  have hd : 0 < (if l < 64 then lowCenter else small) := by
    split
    · exact lowCenter_pos
    · exact small_pos
  exact ⟨(profile_smooth _ hd).continuous,_,_,mul_pos hd (Real.exp_pos _),profile_support _ hd⟩

variable {ι : Type} [Fintype ι] {f : ι → ℍ → ℂ} {B : ι → ℕ → ℂ}

theorem ordinary_band (hf : maassFamily N f) {t : ι → ℝ}
    (he : ∀ i, whittakerTable (f i) ε (B i) (ordinaryK (t i)))
    (hT : 1 ≤ T) (ht : ∀ i, |t i| ≤ 4*T)
    (hS : ∀ n ∈ S, 0 < n) (c : ℕ → ℂ) :
    amplitudeSq B S c ≤ ordinaryCost N ε T S (fun n => conj (c n)) := by
  refine (Finset.sum_le_sum (s:=univ) (fun i _ => selected_mul hT (ht i) (amplitude B S c i))).trans ?_
  rw [← mul_sum,Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by have := testLoss_pos; positivity)
  intro l _
  obtain ⟨hc,a,b,ha,hs⟩ := probe_supported l
  exact maass_packet hf he hc ha hs hS c

theorem exceptional_band (hf : maassFamily N f) {σ : ι → ℝ}
    (he : ∀ i, whittakerTable (f i) ε (B i) (exceptionalK (σ i)))
    (hσ : ∀ i, 0 ≤ σ i ∧ σ i ≤ 1/3)
    (hS : ∀ n ∈ S, 0 < n) (c : ℕ → ℂ) :
    amplitudeSq B S c ≤ exceptionalCost N ε S (fun n => conj (c n)) := by
  rw [exceptionalCost,le_inv_mul_iff₀ (pow_pos exceptionalMinimum_pos _),amplitudeSq,mul_sum]
  refine (Finset.sum_le_sum ?_).trans (maass_packet hf he (profile_smooth 0 small_pos).continuous
    (mul_pos small_pos (Real.exp_pos _)) (profile_support 0 small_pos) hS c)
  intro i _
  rw [norm_mul,mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ exceptionalMinimum_pos.le (exceptional_low (hσ i).1 (hσ i).2) 2) (sq_nonneg _)

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {B : Ω → ℕ → ℂ} {t : Ω → ℝ}

theorem continuous_test (w : R7Synthesis N ε ν t B) {F : ℝ → ℂ}
    (hf : Continuous F) {a b : ℝ} (ha : 0 < a) (hs : ∀ u ∉ Set.Icc a b, F u = 0)
    (hS : ∀ n ∈ S, 0 < n) (c : ℕ → ℂ) :
    let g i := ‖packet B S c 0 i * transform F (ordinaryK (t i))‖^2
    Integrable g ν ∧ (∫ i, g i ∂ν) ≤ cost N ε F S c := by
  classical
  let L := w.J.toContinuousLinearMap
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun f => by simp [L,w.J.norm_map]
  have hL' : ‖L.adjoint‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  have hE (V : Lp ℂ 2 (levelMeasure N)) : ‖L.adjoint V‖ ≤ ‖V‖ :=
    (L.adjoint.le_opNorm V).trans (by simpa using mul_le_mul_of_nonneg_right hL' (norm_nonneg V))
  have hex (n : ℕ) (hn : n ∈ S) : ∃ V : Lp ℂ 2 (levelMeasure N),
      (V : ℍ → ℂ) =ᵐ[levelMeasure N] seed N ε F n ∧
      (L.adjoint V : Ω → ℂ) =ᵐ[ν] fun i => B i n * transform F (ordinaryK (t i)) := by
    have hε := w.sign
    have h₁ : ε ≠ 0 := fun h => by simp [h] at hε
    have h₂ : |((ε*n:ℤ):ℝ)| = (n:ℝ) := by
      rw [← Int.cast_abs,abs_mul,hε,one_mul,Int.abs_natCast,Int.cast_natCast]
    obtain ⟨V,hv,he⟩ := w.mode (ε*n) (mul_ne_zero h₁ (by have := hS n hn; positivity)) F hf a b ha hs
    rw [h₂] at hv
    refine ⟨V,hv,he.trans ?_⟩
    filter_upwards [w.norm n (hS n hn)] with i hi
    have hp : (Real.sqrt (Real.cosh (Real.pi*t i)) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (Real.cosh_pos _)).ne'
    rw [← hi,channelCoeff,transform_ordinary,← mul_assoc,div_mul_cancel₀ _ hp]
  let V (n : ℕ) := if h : n ∈ S then (hex n h).choose else 0
  have hv (n : ℕ) (hn : n ∈ S) : (V n : ℍ → ℂ) =ᵐ[levelMeasure N] seed N ε F n := by
    rw [show V n = _ from dite_eq_left hn]
    exact (hex n hn).choose_spec.1
  have hw (n : ℕ) (hn : n ∈ S) :
      (L.adjoint (V n) : Ω → ℂ) =ᵐ[ν] fun i => B i n * transform F (ordinaryK (t i)) := by
    rw [show V n = _ from dite_eq_left hn]
    exact (hex n hn).choose_spec.2
  let P := ∑ n ∈ S, c n • V n
  have hU : (L.adjoint P : Ω → ℂ) =ᵐ[ν] fun i => packet B S c 0 i * transform F (ordinaryK (t i)) := by
    simp only [P,map_sum,map_smul,packet,pow_zero,one_mul,sum_mul,mul_assoc]
    exact l2_finite_packet (F:=fun n i => B i n * transform F (ordinaryK (t i))) hw c
  have hi := (memLp_congr_ae hU).mp (Lp.memLp _)
  refine ⟨(memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi,?_⟩
  refine le_trans ?_ ((pow_le_pow_left₀ (norm_nonneg _) (hE P) 2).trans_eq (packet_mass hv c))
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine le_of_eq (integral_congr_ae ?_)
  filter_upwards [hU] with i hi
  rw [real_inner_self_eq_norm_sq,hi]

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

/- Source module R15SpecCont

-/
section
open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

variable {N : ℕ} [NeZero N] {ε : ℤ} {S : Finset ℕ} {T : ℕ}
  {Ω : Type} [MeasurableSpace Ω] {ν μ : Measure Ω}
  {B : Ω → ℕ → ℂ} {t : Ω → ℝ}

theorem continuous_band (w : R7Synthesis N ε ν t B) (hμ : μ ≤ ν)
    (hT : 1 ≤ T) (ht : ∀ᵐ i ∂μ, |t i| ≤ 4*T)
    (hS : ∀ n ∈ S, 0 < n) (c : ℕ → ℂ) :
    MemLp (packet B S c 0) 2 μ ∧
    (∫ i, ‖packet B S c 0 i‖^2 ∂μ) ≤ ordinaryCost N ε T S c := by
  let Q := Finset.range (256*T+1)
  let p := packet B S c 0
  let G (l : ℕ) (i : Ω) := ‖p i * transform (probe l) (ordinaryK (t i))‖^2
  have hl := testLoss_pos
  have hb (l : ℕ) : Integrable (G l) ν ∧ ∫ i, G l i ∂ν ≤ cost N ε (probe l) S c := by
    obtain ⟨hc,a,b,ha,hs⟩ := probe_supported l
    exact continuous_test w hc ha hs hS c
  have hG (l : ℕ) (_ : l ∈ Q) : Integrable (G l) μ := (hb l).1.mono_measure hμ
  have hf := (integrable_finsetSum Q hG).const_mul (4*testLoss*T)
  have hpoint : ∀ᵐ i ∂μ, ‖p i‖^2 ≤ 4*testLoss*T * ∑ l ∈ Q, G l i :=
    ht.mono (fun i hi => selected_mul hT hi (p i))
  have hp : AEStronglyMeasurable p μ := by
    unfold p packet
    simp only [pow_zero,one_mul]
    exact S.aestronglyMeasurable_fun_sum (fun n hn => aestronglyMeasurable_const.mul
      ((w.analysis.coeff n (hS n hn)).mono_measure hμ))
  have hp' : Integrable (fun i => ‖p i‖^2) μ := by
    refine hf.mono' (hp.norm.pow 2) ?_
    filter_upwards [hpoint] with i hi
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hi
  refine ⟨(memLp_two_iff_integrable_sq_norm hp).mpr hp', (integral_mono_ae hp' hf hpoint).trans ?_⟩
  rw [integral_const_mul,integral_finsetSum Q hG]
  refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity)
  intro l _
  exact (integral_mono_measure hμ (Eventually.of_forall fun _ => sq_nonneg _) (hb l).1).trans (hb l).2

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

/- Source module R15SpecBand

-/
section
open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

open R8Spectrum
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.H k₀) := p₀.fH k₀
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) : Fintype p₀.E := p₀.fE
local instance {Ω : Type} [MeasurableSpace Ω] (p₀ : R8Spectrum Ω) (k₀ : ℕ) : Fintype (p₀.shell k₀) := p₀.shellFintype k₀

variable {N : ℕ} [NeZero N] {ε : ℤ} {Ω : Type} [MeasurableSpace Ω]
    {p : R8Spectrum Ω} {B : Ω → ℕ → ℂ} {S : Finset ℕ} {c : ℕ → ℂ}

def price (N : ℕ) (ε : ℤ) (j : ℕ) (S : Finset ℕ) (c : ℕ → ℂ) :=
  (∑ k ∈ weightSet j, holCost N k S (fun n => conj (c n))) +
    ordinaryCost N ε (2^(2*j)) S (fun n => conj (c n)) +
    exceptionalCost N ε S (fun n => conj (c n)) +
    ordinaryCost N (-ε) (2^(2*j)) S c

def Bound (μ : Measure Ω) (B : Ω → ℕ → ℂ) (S : Finset ℕ) (c : ℕ → ℂ) (M : ℝ) : Prop :=
  MemLp (packet B S c 0) 2 μ ∧ (∫ i, ‖packet B S c 0 i‖^2 ∂μ) ≤ M

theorem Bound.add {μ ν : Measure Ω} {M D : ℝ} (h : Bound μ B S c M)
    (g : Bound ν B S c D) : Bound (μ + ν) B S c (M+D) := by
  refine ⟨h.1.add_measure g.1,?_⟩
  rw [integral_add_measure ((memLp_two_iff_integrable_sq_norm h.1.aestronglyMeasurable).mp h.1)
    ((memLp_two_iff_integrable_sq_norm g.1.aestronglyMeasurable).mp g.1)]
  exact add_le_add h.2 g.2

variable [MeasurableSingletonClass Ω]

theorem hol_band (d : p.Expansion N ε B) (j : ℕ)
    (hS : ∀ n ∈ S, 0 < n) (c : ℕ → ℂ) :
    Bound (holBand p.hol j) B S c (∑ k ∈ weightSet j, holCost N k S (fun n => conj (c n))) := by
  obtain ⟨hi,hj⟩ := holBand_integral p.hol j (packet B S c 0)
  refine ⟨hi,hj.trans_le (sum_le_sum ?_)⟩
  intro k hk
  obtain ⟨hl,_⟩ := mem_Ico.mp hk
  have hp : 0 < (2:ℕ)^(2*j) := by positivity
  have hk' : 2 ≤ k := by omega
  simp only [packet,pow_zero,one_mul,d.holTable k hk']
  exact hol_weight hk' (d.F k) (d.holOrtho k hk') hS c

theorem band (d : p.Expansion N ε B) (w : R7Synthesis N (-ε) p.ν p.u B)
    (ha : ∀ i, p.a i ≤ 1/4) (j : ℕ) (hS : ∀ n ∈ S, 0 < n) (c : ℕ → ℂ) :
    Bound (p.μd j + p.μc j) B S c (price N ε j S c) := by
  have hT : 1 ≤ (2:ℕ)^(2*j) := one_le_pow₀ (by norm_num)
  have ht : ∀ᵐ i ∂p.μc j, |p.u i| ≤ 4*((2^(2*j):ℕ):ℝ) := by
    simpa [R8Spectrum.μc] using r7_wave_cut_upper p.ν p.mu j
  have hc := continuous_band w (r7_wave_cut_le p.ν p.u j) hT ht hS c
  have ho : Bound (maassBand (fun i : p.shell j => p.ord i)) B S c
      (ordinaryCost N ε (2^(2*j)) S (fun n => conj (c n))) := by
    refine ⟨maassBand_memLp _ _,?_⟩
    rw [maassBand_quadratic]
    exact ordinary_band (d.ordOrtho _) (fun i => d.ordTable i) hT
      (fun i => by simpa using p.ord_range j i) hS c
  have hx : Bound (if j=0 then maassBand p.exc else 0) B S c
      (exceptionalCost N ε S (fun n => conj (c n))) := by
    split
    · refine ⟨maassBand_memLp _ _,?_⟩
      rw [maassBand_quadratic]
      exact exceptional_band d.excOrtho d.excTable (p.exc_rangeQuarter ha) hS c
    · refine ⟨by simp,?_⟩
      rw [integral_zero_measure]
      exact mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  exact (((hol_band d j hS c).add ho).add hx).add hc

def Side (N : ℕ) (ε : ℤ) (μ : ℕ → Measure Ω) (B : Ω → ℕ → ℂ) : Prop :=
  ∀ j : ℕ, ∀ S : Finset ℕ, (∀ n ∈ S, 0 < n) → ∀ c : ℕ → ℂ, Bound (μ j) B S c (price N ε j S c)

def Priced {r s : ℕ} [NeZero (r*s)] (P : R7Classical r s ε) : Prop :=
  let _ := P.mΩ
  Side (r*s) 1 (fun j => P.μd j + P.μc j) P.B ∧ Side (r*s) ε (fun j => P.μd j + P.μc j) P.B'

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

/- Source module R15SpecPriced

-/
section
open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

open R9MS
set_option maxHeartbeats 1300000 in
theorem priced_classical {r s : ℕ} {ε : ℤ} [NeZero (r*s)] (D : R9System r s ε)
    (hr : Odd r) (hs : Odd s) (hc : r.Coprime s) (he : |ε| = 1)
    (ha : let _ := D.mΩ; ∀ i, D.p.a i ≤ 1/4)
    (hg : let _ := D.mΩ; D.w.PairInput PhysicalPair)
    (hcpl : let _ := D.mΩ; ε = 1 → D.e.HolComplete) (hi : R11Horizontal D hr.pos) :
    ∃ P : R7Classical r s ε, (∀ i, P.a i ≤ 1/4) ∧ Priced P := by
  let _ := D.mΩ
  let _ := D.mS
  have hh : D.w.PairInput GreenPair := fun b d => PhysicalPair.greenPair (hg b d)
  let a := D.w.incoming (D.w.family hh)
  let j := D.e.joint he
  obtain ⟨t,hm⟩ := a.channels.modes he j a.modes
  obtain ⟨⟨wL⟩,⟨wR⟩⟩ := a.synthesis he (D.w.plancherel hh)
  have hD : ε ≠ 0 := by intro h; simp [h] at he
  refine ⟨D.p.classicalQuarter ha hm j.d (j.right he) one_ne_zero hD wL wR ?_,ha,
    fun l _ hS c => band j.d wL ha l hS c,fun l _ hS c => band (j.right he) wR ha l hS c⟩
  exact (hi.common hs.pos hc he).formulaQuarter he j ha wL wR D.w.q
    (fun h => D.e.complete_petersson he (hcpl h))

set_option maxHeartbeats 1400000 in
theorem trace : ∀ r s : ℕ, Odd r → Odd s → r.Coprime s →
    ∀ ε : ℤ, |ε| = 1 → ∀ [NeZero (r*s)], ∃ P : R7Classical r s ε,
      (∀ i, P.a i ≤ 1/4) ∧ Priced P := by
  intro r s hr hs hc ε he h0
  obtain ⟨b,d,hr',hw,V,hV⟩ := R14.wave_resolution r s hr hs hc
  let M := V.maass hr hs
  let D := M.system hr hs he
  have hP := M.pair hr hs he
  have hAx : ∀ k, R12SpecDecay k → R13.Coefficients D k := fun _ hk => R13Spec.waves V hr hs he hk
  have hh : R11Horizontal D hr.pos := by
    intro P hp m n hm hn
    have hK := R13.restore D P hP (hV ε he)
      (R13.mass_of_coefficients D hP hAx P hp) (hAx _ (r12_spec_decay P ε))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h := R12.Pretrace.scaled_eq D _ (r11_kcont P ε) hP hK hm hn hu
    exact (D.projection P he hm hn hu).symm.trans (h.symm.trans
      (R12.scaled_orbit hr.pos (s:=s) (b:=M.b) (d:=M.d) (by simpa using M.hw) P hp ε hm hn hu))
  exact priced_classical D hr hs hc he (V.spectrum_quarter hr hs) hP (fun _ => M.complete hr hs he) hh

def Resolved {r s : ℕ} [NeZero (r*s)] {ε : ℤ} {A : ℝ} {L : ℕ} (P : R7Resolution r s ε A L) : Prop :=
  let _ := P.mΩ
  Side (r*s) 1 (fun j => P.μd j + P.μc j) P.B ∧ Side (r*s) ε (fun j => P.μd j + P.μc j) P.B'

theorem resolution : ∃ A : ℝ, 0 ≤ A ∧ ∀ r s : ℕ, Odd r → Odd s → r.Coprime s →
    ∀ ε : ℤ, |ε| = 1 → ∀ [NeZero (r*s)], ∃ P : R7Resolution r s ε A 1,
      (∀ i, P.a i ≤ 1/4) ∧ Resolved P := by
  obtain ⟨B,hB,hb⟩ := r7_bessel_bounds
  obtain ⟨A,hA,ha⟩ := r7_kernel_apply hB hb
  refine ⟨A,zero_le_one.trans hA,?_⟩
  intro r s hr hs hc ε he h0
  obtain ⟨p,hp,hq⟩ := trace r s hr hs hc ε he
  exact ⟨p.convert (hr.mul hs) ha,hp,hq⟩

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

/- Source module R15SpecPositive

-/
section
open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

variable {N : ℕ} [NeZero N] {S : Finset ℕ} {ε : ℤ} {d U Q : ℝ} {T : ℕ} {c : ℕ → ℂ}

theorem cost_positive (N : ℕ) [NeZero N] (ε : ℤ) (U : ℝ) (hd : 0 < d)
    (hS : ∀ n ∈ S, 0 < n) (c : ℕ → ℂ) :
    cost N ε (profile U d) S c ≤ positiveCost N ε (profile U d) S c := by
  obtain ⟨a,b,ha,h⟩ := supported_packet (mul_pos hd (Real.exp_pos (-8)))
    (mul_pos hd (Real.exp_pos 8)) (profile_support U hd) hS
  rw [R15Gram.cost_eq N ε ha h c]
  let s := R15Gram.packet ε (profile U d) S c
  have hc := R15Gram.packet_continuous ε (profile_smooth U hd).continuous S c
  have hb := R15Gram.packet_supported ε h c
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (R15Gram.orbit_integrable N ha hc hb) (Eventually.of_forall fun z =>
      pow_le_pow_left₀ (norm_nonneg _) (R15Gram.orbit_bound N ha hb z) 2)

theorem profile_conj (U d x : ℝ) : conj (profile U d x) = profile (-U) d x := by
  unfold profile
  split
  · rw [map_mul,Complex.conj_ofReal,spectralPhase,spectralPhase,← Complex.exp_conj]
    simp [map_mul]
  · simp

theorem packet_conj (ε : ℤ) (U d : ℝ) (S : Finset ℕ) (c : ℕ → ℂ) (z : ℍ) :
    conj (R15Gram.packet ε (profile U d) S (fun n => conj (c n)) z) =
      R15Gram.packet (-ε) (profile (-U) d) S c z := by
  unfold R15Gram.packet
  rw [map_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [map_mul,starRingEnd_self_apply,cuspPoincareSeed,cuspPoincareSeed,map_mul,
    scaledPoincareProfile,scaledPoincareProfile,map_mul,Complex.conj_ofReal,profile_conj,neg_mul,
    fourier_neg]

omit [NeZero N] in
theorem positive_conj (N : ℕ) (ε : ℤ) (U d : ℝ) (S : Finset ℕ) (c : ℕ → ℂ) :
    positiveCost N ε (profile U d) S (fun n => conj (c n)) =
      positiveCost N (-ε) (profile (-U) d) S c := by
  apply integral_congr_ae
  filter_upwards with z
  apply congrArg (fun y : ℝ => y^2)
  apply tsum_congr
  intro g
  by_cases h : g • z ∈ R13Mass.cuspStrip
  · rw [indicator_of_mem h,indicator_of_mem h,← packet_conj,Complex.norm_conj]
  · rw [indicator_of_notMem h,indicator_of_notMem h]

theorem small_le_one : small ≤ 1 :=
  (le_mul_of_one_le_right small_pos.le (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 8))).trans small_bound

theorem lowCenter_ge : 1 ≤ lowCenter := by
  rw [lowCenter,one_le_div (Real.exp_pos _)]
  linarith [Real.exp_le_one_iff.mpr (by norm_num : (-8:ℝ) ≤ 0)]

def Dominates (N T : ℕ) (S : Finset ℕ) (c : ℕ → ℂ) (Q : ℝ) : Prop :=
  ∀ ε : ℤ, |ε| = 1 → ∀ U d : ℝ, |U| ≤ 4*T → small ≤ d → d ≤ lowCenter + 2*T →
    positiveCost N ε (profile U d) S c ≤ Q

theorem Dominates.ordinary (h : Dominates N T S c Q) (hQ : 0 ≤ Q)
    (hS : ∀ n ∈ S, 0 < n) (he : |ε| = 1) (hT : 1 ≤ T) (v : ℕ → ℂ)
    (hv : v = c ∨ v = fun n => conj (c n)) :
    ordinaryCost N ε T S v ≤ (4*testLoss*257) * (T:ℝ)^3 * Q := by
  have hl := testLoss_pos
  have hT' : 1 ≤ (T:ℝ) := by exact_mod_cast hT
  have htest (l : ℕ) (hm : l ∈ range (256*T+1)) : cost N ε (probe l) S v ≤ Q := by
    let d := if l < 64 then lowCenter else small
    have hu : |testSpeed l| ≤ 4*T := by
      have hl' : (l:ℝ) ≤ 256*T := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hm)
      unfold testSpeed
      split
      · simp
      · rw [abs_of_nonneg (by positivity)]; linarith
    have hd : small ≤ d ∧ d ≤ lowCenter + 2*T := by
      dsimp only [d]
      split <;> constructor <;> linarith [lowCenter_ge,small_le_one]
    refine (cost_positive N ε (testSpeed l) (small_pos.trans_le hd.1) hS v).trans ?_
    rcases hv with rfl | rfl
    · exact h ε he _ d hu hd.1 hd.2
    · rw [positive_conj]
      exact h _ (by simpa) _ d (by rwa [abs_neg]) hd.1 hd.2
  refine (mul_le_mul_of_nonneg_left (sum_le_sum htest) (by positivity : 0 ≤ 4*testLoss*T)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_range]
  push_cast
  have ht₁ : 256*(T:ℝ)+1 ≤ 257*T := by linarith
  calc
    _ ≤ 4*testLoss*T * ((257*T)*Q) := by gcongr
    _ = (4*testLoss*257) * (T:ℝ)^2 * Q := by ring
    _ ≤ _ := by gcongr; norm_num

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

/- Source module R15SpecBudget

-/
section
open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

variable {N j : ℕ} [NeZero N] {S : Finset ℕ} {ε : ℤ} {Q : ℝ} {c : ℕ → ℂ}

def priceConstant : ℝ := 3*128^2 + (4*testLoss*257) + (exceptionalMinimum^2)⁻¹ + (4*testLoss*257)

theorem priceConstant_pos : 0 < priceConstant := by
  have := testLoss_pos
  unfold priceConstant
  positivity

omit [NeZero N] in
theorem Dominates.hol (h : Dominates N (2^(2*j)) S c Q) (hQ : 0 ≤ Q) :
    (∑ k ∈ weightSet j, holCost N k S (fun n => conj (c n))) ≤
      3*128^2 * ((2:ℝ)^(2*j))^3 * Q := by
  let T : ℕ := 2^(2*j)
  have hT : 0 < T := by unfold T; positivity
  have hm (k : ℕ) (hk : k ∈ weightSet j) :
      holCost N k S (fun n => conj (c n)) ≤ (128*(T:ℝ))^2 * Q := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hk
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast show 2 ≤ k by change T+1 ≤ k at hl; omega
    have hu' : (k:ℝ) ≤ 4*T := by exact_mod_cast Nat.le_of_lt_succ hu
    rw [holCost,holProfile,positive_conj,neg_zero]
    have hc := h (-1) (by norm_num) 0 (k/2) (by simp) (by linarith [small_le_one])
      (show (k:ℝ)/2 ≤ lowCenter + 2*T by linarith [lowCenter_ge])
    exact (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) hQ)
  refine (sum_le_sum hm).trans ?_
  rw [sum_const,nsmul_eq_mul,weightSet,Nat.card_Ico,
    show 4*2^(2*j)+1-(2^(2*j)+1) = 3*T by change 4*T+1-(T+1) = 3*T;omega]
  unfold T
  push_cast
  exact le_of_eq (by ring)

theorem Dominates.exc (h : Dominates N (2^(2*j)) S c Q) (hQ : 0 ≤ Q)
    (hS : ∀ n ∈ S, 0 < n) (he : |ε| = 1) :
    exceptionalCost N ε S (fun n => conj (c n)) ≤
      (exceptionalMinimum^2)⁻¹ * ((2:ℝ)^(2*j))^3 * Q := by
  have hc := cost_positive N ε 0 small_pos hS (fun n => conj (c n))
  rw [positive_conj,neg_zero] at hc
  have hb := hc.trans (h _ (by simpa) 0 small (by simp) le_rfl (by
    have : (0:ℝ) ≤ 2*((2^(2*j):ℕ):ℝ) := by positivity
    linarith [small_le_one,lowCenter_ge]))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb.trans (le_mul_of_one_le_left hQ
    (one_le_pow₀ (one_le_pow₀ (by norm_num))))) (by positivity)

theorem Dominates.price_le (h : Dominates N (2^(2*j)) S c Q) (hQ : 0 ≤ Q)
    (hS : ∀ n ∈ S, 0 < n) (he : |ε| = 1) :
    price N ε j S c ≤ priceConstant * ((2:ℝ)^(2*j))^3 * Q := by
  have ht : 1 ≤ (2:ℕ)^(2*j) := one_le_pow₀ (by norm_num)
  have ho := h.ordinary hQ hS he ht _ (Or.inr rfl)
  have hc := h.ordinary hQ hS (show |-ε| = 1 by simpa) ht _ (Or.inl rfl)
  push_cast at ho hc
  refine (add_le_add (add_le_add (add_le_add (h.hol hQ) ho) (h.exc hQ hS he)) hc).trans_eq ?_
  unfold priceConstant
  ring

omit [NeZero N] in
theorem Dominates.mono {T : ℕ} (h : Dominates N T S c Q) {D : ℝ} (hd : Q ≤ D) :
    Dominates N T S c D :=
  fun ε he U d hu hd₀ hd₁ => (h ε he U d hu hd₀ hd₁).trans hd

theorem Side.apply {Ω : Type} [MeasurableSpace Ω] {μ : ℕ → Measure Ω} {B : Ω → ℕ → ℂ}
    (p : Side N ε μ B) (he : |ε| = 1) (hQ : 0 ≤ Q)
    (hS : ∀ n ∈ S, 0 < n) (h : Dominates N (2^(2*j)) S c Q) :
    Bound (μ j) B S c (priceConstant * ((2:ℝ)^(2*j))^3 * Q) :=
  ⟨(p _ _ hS c).1,(p _ _ hS c).2.trans (h.price_le hQ hS he)⟩

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

/- Source module R16GramPay

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window R15Gram
open scoped UpperHalfPlane MatrixGroups Pointwise Classical ContDiff
noncomputable section

variable {χ : ℝ → ℂ} {P : ℕ} [NeZero P]

theorem left_pay (hc : ContDiff ℝ ∞ χ) (hs : ∀ x ∉ Set.Icc (1/2:ℝ) 2, χ x = 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {P : ℕ} [NeZero P], Odd P → ∀ {ε : ℤ}, |ε| = 1 →
    ∀ (T d ξ J : ℝ) (r : ℤ) (e k l τ : ℕ) (K W : ℝ), 0 < d → 0 < e → e < P → (e:ℝ) ≤ J →
      let A := 2^k*e
      let a := lowHeight d (2^k*J)
      let b := 2 * highHeight d (2^k*J)
      let D := J/e
      let U := C * Real.sqrt b * J * (1+|T|+|ξ|)^3
      Common A A l a b K W D → Branch A 1 a b K W D → uniformTau A A l a K W D τ →
      R15Spec.positiveCost P ε (R15Spec.profile T d) (leftFreq k J) (leftCoeff χ ξ J r e k) ≤
        18 * coeffSq (leftFreq k J) (leftCoeff χ ξ J r e k) + pay a b K W D U U A 1 l τ * factors a P A := by
  obtain ⟨C,hC,h⟩ := left_bound hc hs
  refine ⟨C,hC,?_⟩
  intro P hN hP ε hε T d ξ J r e k l τ K W hd he hep heJ A a b D U hcom hbr hτ
  have hJ : 0 < J := (Nat.cast_pos.mpr he).trans_le heJ
  have hε' : ε = 1 ∨ ε = -1 := by
    rw [abs_eq (by norm_num : (0:ℤ) ≤ 1)] at hε
    exact hε
  have hu := h ε hε' T d ξ J r e k hd he heJ
  have hε₀ : ε ≠ 0 := by omega
  exact (left_prices P hε₀ T hd χ ξ hJ r e k).2.trans
    (add_le_add_right (off_left hP he hep hcom hbr hτ hu hu.single_neg) _)

def leftRatio : ℝ := 4 * Real.exp 8 / Real.exp (-8)
def leftDensity : ℝ := Real.exp (-8)/(4*Real.pi)

theorem leftRatio_pos : 0 < leftRatio := by unfold leftRatio;positivity
theorem leftDensity_pos : 0 < leftDensity := by unfold leftDensity;positivity

theorem left_ratio (d J : ℝ) : 2 * highHeight d J = leftRatio * lowHeight d J := by
  unfold lowHeight highHeight leftRatio
  by_cases h : J = 0
  · simp [h]
  field_simp
  <;> ring

theorem left_density (d : ℝ) {J : ℝ} (hJ : 0<J) {e : ℕ} (he : 0<e) (k : ℕ) :
    lowHeight d (2^k*J) * (J/e) * ((2^k*e:ℕ):ℝ) = d * leftDensity := by
  unfold lowHeight leftDensity
  push_cast
  field_simp

theorem left_price_exact {a b D : ℝ} {A : ℕ} (ha : 0 < a) (hb : b = leftRatio * a)
    (hD : 0 < D) (hA : 0 < A)
    (Z K W : ℝ) (P l τ : ℕ) :
    pay a b K W D (Real.sqrt b * Z) (Real.sqrt b * Z) A 1 l τ * factors a P A =
      (32*leftRatio^2) * Z^2 * (grids l).card * countCost K W D τ * A.divisors.card * A.gcd P /
        (a * D * A * P) := by
  have hb' : 0 < b := hb.symm ▸ mul_pos leftRatio_pos ha
  unfold pay factors basicCost
  rw [mul_mul_mul_comm (Real.sqrt b) Z (Real.sqrt b) Z,←sq (Real.sqrt b),Real.sq_sqrt hb'.le,hb]
  simp only [div_eq_mul_inv,mul_inv_rev,Nat.cast_one,inv_one,one_mul,mul_one]
  field_simp
  <;> ring

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R16RightAverage

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window R15Gram
open scoped UpperHalfPlane MatrixGroups Pointwise Classical ContDiff
noncomputable section

variable {P z L R j l τ : ℕ} [NeZero P] {a b K C D U F : ℝ} {S : Finset ℕ}

theorem right_gcd (hP : Odd P) (hz : 0 < z) (j : ℕ)
    (hs : S ⊆ Ioc 0 ⌊2*F⌋₊) (hf : 0 ≤ F) :
    (∑ f ∈ S, (((z*(2^j*f)).gcd P):ℝ)) ≤ 2*F*P.divisors.card*z := by
  have h : (∑ f ∈ S,(z*(2^j*f)).gcd P) ≤ ⌊2*F⌋₊ * P.divisors.card * z := by
    simp_rw [show ∀ f, z*(2^j*f) = 2^j*(z*f) from fun f => by ring, gcd_dyadic hP]
    refine (sum_le_sum_of_subset hs).trans (le_trans ?_ ((WideZero.abl_sum_common_divisors_le z _ P
      (NeZero.pos P)).trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd hz (Nat.gcd_dvd_right _ _)))))
    refine sum_le_sum fun f _ => ?_
    have hg : (z*f).gcd P ∈ P.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,(NeZero.pos P).ne'⟩
    exact le_trans (by rw [ite_eq_left (Nat.gcd_dvd_left (z*f) P)])
      (single_le_sum (s := P.divisors) (f := fun l => if l ∣ z*f then l else 0)
        (fun _ _ => Nat.zero_le _) hg)
  rw [← Nat.cast_sum]
  refine (Nat.cast_le.mpr h).trans ?_
  push_cast
  gcongr
  exact Nat.floor_le (by positivity)

theorem right_average (hP : Odd P) (hz : 0 < z) (j : ℕ)
    (hs : S ⊆ Ioc 0 ⌊2*F⌋₊) (hf : 0 ≤ F) (hu : 0 ≤ U)
    {v : ℕ → ℕ → ℝ} (h : ∀ f ∈ S, ∀ g ∈ S, v f g ≤ U * (z*(2^j*f)).gcd P) :
    ∑ f ∈ S, ∑ g ∈ S, v f g ≤ U * (2*F)^2 * P.divisors.card * z := by
  have hc : (S.card:ℝ) ≤ 2*F := by
    refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
    rw [Nat.card_Ioc,tsub_zero]
    exact Nat.floor_le (by positivity)
  calc
    _ ≤ ∑ f ∈ S, ∑ _g ∈ S, U * ((z*(2^j*f)).gcd P:ℝ) := sum_le_sum fun f af => sum_le_sum (h f af)
    _ = (S.card:ℝ) * (U * ∑ f ∈ S, ((z*(2^j*f)).gcd P:ℝ)) := by
      simp only [sum_const,nsmul_eq_mul,mul_sum]
    _ ≤ 2*F * (U * (2*F*P.divisors.card*z)) := by
      gcongr
      exact right_gcd hP hz j hs hf
    _ = _ := by ring

theorem right_reflect {s : ℍ → ℂ} {A : ℕ} (h : Bound s (two A L R D) a b U) :
    Bound s (fun x => two A L R D (-x)) a b U := by
  simp only [two,mul_neg,peak_neg_eq]
  exact h

theorem right_count (hk : 1 ≤ K) (hc : 0 ≤ C) (hd : 0 < D) (τ : ℕ) :
    countCost K C D τ * D ≤ 22*K^2*(C+D)*τ := by
  have ht : 1 ≤ K^2 := one_le_pow₀ hk
  unfold countCost
  rw [show (8*K^2*C/D+3)*(2*(τ:ℝ))*D = (16*K^2*C+6*D)*τ by field_simp;ring]
  exact mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right ht hd.le, mul_nonneg (sq_nonneg K) hc]) (Nat.cast_nonneg _)

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R16RightPay

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window R15Gram
open scoped UpperHalfPlane MatrixGroups Pointwise Classical ContDiff
noncomputable section

variable {P z L R A A' j l τ : ℕ} {a b K C D Z : ℝ}

  
def rightCharge (K C D Z : ℝ) (l τ P : ℕ) :=
  (128 * (K^2)^2 * (2*K)) * (22*K^2*(C+D)*τ)^2 * Z^2 * ((grids l).card:ℝ)^2 * τ / P

theorem rightCharge_nn (hk : 0 ≤ K) (C D Z : ℝ) (l τ P : ℕ) :
    0 ≤ rightCharge K C D Z l τ P := by
  unfold rightCharge; positivity

theorem right_exact (ha : 0 < a) (hb : a ≤ b) (D Z K C : ℝ) (l τ P A L n : ℕ) :
    let U := Real.sqrt b * Z * D
    pay a b K C D U U A L l τ * 4 * (grids l).card * countCost K C D τ * factors a P n =
      (128 * (b/a)^2 * (1/(a*D*A*L))) * (countCost K C D τ * D)^2 *
        Z^2 * ((grids l).card:ℝ)^2 * n.divisors.card / P * n.gcd P := by
  intro U
  unfold pay U factors basicCost
  rw [←sq (Real.sqrt b * Z * D),mul_pow,mul_pow,Real.sq_sqrt (ha.le.trans hb)]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

set_option maxHeartbeats 800000 in
theorem right_pay (h : Common A A' l a b K C D)
    (hL : Branch A L a b K C D) (hC : C ≤ 2*A) (hA : 0 < A)
    (n : ℕ) (hτ : n.divisors.card ≤ τ) :
    let U := Real.sqrt b * Z * D
    pay a b K C D U U A L l τ * 4 * (grids l).card * countCost K C D τ * factors a P n ≤
      rightCharge K C D Z l τ P * n.gcd P := by
  dsimp only
  rw [right_exact h.lo h.hi]
  have ha := h.lo
  have hb := ha.trans_le h.hi
  have hk := zero_lt_one.trans_le h.k1
  have hc := (Nat.cast_pos.mpr hA).trans_le h.aC
  have hd := zero_lt_one.trans_le h.d1
  have hl := hL.large
  have hr := (div_le_iff₀ ha).mpr h.ratio
  have h₁ : 1/(a*D*A*L) ≤ 2*K := by
    apply (div_le_iff₀ (by positivity : 0 < a*D*A*L)).mpr
    calc
      _ ≤ a*L*D*(K*C) := hL.lower
      _ ≤ a*L*D*(K*(2*A)) := by gcongr
      _ = _ := by ring
  have h₂ := right_count h.k1 hc.le hd τ
  have hn : 0 ≤ countCost K C D τ * D := by unfold countCost; positivity
  unfold rightCharge
  gcongr

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R16RightFamily

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window R15Gram
open scoped UpperHalfPlane MatrixGroups Pointwise Classical ContDiff
noncomputable section

variable {P G L R j l τ : ℕ} [NeZero P] {a b K C D Z F : ℝ} {S : Finset ℕ}

structure RightScale (P G L R j l τ : ℕ) (a b K C D F : ℝ) (S : Finset ℕ) : Prop where
  lev : P = G*L*R
  odd : Odd P
  pos : 0 < F
  ran : ∀ f ∈ S, F ≤ (f:ℝ) ∧ (f:ℝ) ≤ 2*F
  ltL : ∀ f ∈ S, f < G*L
  ltR : ∀ f ∈ S, f < G*R
  large : 0 < L
  sharp : ∀ f ∈ S, C ≤ 2*((2^j*f:ℕ):ℝ)
  common : ∀ f ∈ S, ∀ g ∈ S, Common (2^j*f) (2^j*g) l a b K C D
  left : ∀ f ∈ S, Branch (2^j*f) L a b K C D
  right : ∀ f ∈ S, Branch (2^j*f) R a b K C D
  tau : ∀ f ∈ S, ∀ g ∈ S, uniformTau (2^j*f) (2^j*g) l a K C D τ
  gcd : ∀ f ∈ S, (L.gcd R*(2^j*f)).divisors.card ≤ τ

def rightFee (K C D Z F : ℝ) (l τ P L R : ℕ) :=
  rightCharge K C D Z l τ P * (2*F)^2 * P.divisors.card * L.gcd R

theorem right_off (h : RightScale P G L R j l τ a b K C D F S) (hk : 0 ≤ K)
    {s : ℕ → ℍ → ℂ}
    (hs : ∀ f ∈ S, Bound (s f) (two (2^j*f) L R D) a b (Real.sqrt b * Z * D)) :
    ∑ f ∈ S, ∑ g ∈ S, off P (s f) (s g) a b ≤ rightFee K C D Z F l τ P L R := by
  have hf : ∀ f ∈ S, 0 < f := fun f hf => Nat.cast_pos.mp (h.pos.trans_le (h.ran f hf).1)
  have ht : S ⊆ Ioc 0 ⌊2*F⌋₊ := fun f hf' =>
    mem_Ioc.mpr ⟨hf _ hf',Nat.le_floor (h.ran _ hf').2⟩
  apply right_average h.odd (Nat.gcd_pos_of_pos_left R h.large) j ht h.pos.le (rightCharge_nn hk _ _ _ _ _ _)
  intro f h₁ g h₂
  have hcom := h.common f h₁ g h₂
  have hp := hf f h₁
  exact (off_right h.lev h.odd hp (hf _ h₂) (h.ltL _ h₁) (h.ltL _ h₂) (h.ltR _ h₁) (h.ltR _ h₂)
    hcom (h.left _ h₁) (h.right _ h₁) (h.tau f h₁ g h₂) (hs f h₁) (right_reflect (hs g h₂))).trans
      (right_pay hcom (h.left _ h₁) (h.sharp _ h₁) (by positivity) _ (h.gcd _ h₁))

def mergeFreq (S : Finset ℕ) (w : ℕ → ℂ) (c : ℕ → ℕ → ℂ) (n : ℕ) :=
  ∑ f ∈ S, w f * c f n

theorem Bound.times {s : ℍ → ℂ} {V : ℝ → ℝ} (h : Bound s V a b Z)
    {w : ℂ} (hw : ‖w‖ ≤ 1) : Bound (fun z => w * s z) V a b Z := by
  refine ⟨continuous_const.mul h.cont,?_,h.nn,?_⟩
  · intro z hz
    simp only [h.supp z hz,mul_zero]
  intro x y hy
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans (h.pointwise _ _ hy)

theorem right_family (h : RightScale P G L R j l τ a b K C D F S) (hk : 0 ≤ K)
    {ε : ℤ} (he : |ε| = 1) {T d J : ℝ} (hd : 0 < d) (hJ : 0 < J)
    (ha : a = lowHeight d (2^j*J)) (hb : b = 2 * highHeight d (2^j*J))
    (c : ℕ → ℕ → ℂ) {w : ℕ → ℂ} (hw : ∀ f ∈ S, ‖w f‖ ≤ 1)
    (hs : ∀ f ∈ S, Bound (packet ε (R15Spec.profile T d) (leftFreq j J) (c f))
      (two (2^j*f) L R D) a b (Real.sqrt b * Z * D)) :
    R15Spec.positiveCost P ε (R15Spec.profile T d) (leftFreq j J) (mergeFreq S w c) ≤
      18 * coeffSq (leftFreq j J) (mergeFreq S w c) + rightFee K C D Z F l τ P L R := by
  let s := fun (f : ℕ) (z : ℍ) => w f * packet ε (R15Spec.profile T d) (leftFreq j J) (c f) z
  have hs' : ∀ f ∈ S, Bound (s f) (two (2^j*f) L R D) a b (Real.sqrt b * Z * D) :=
    fun f hf => (hs f hf).times (hw f hf)
  have h₁ : ∀ z, packet ε (R15Spec.profile T d) (leftFreq j J) (mergeFreq S w c) z =
      ∑ f ∈ S, s f z := by
    intro z
    simp only [s,R15Gram.packet,mergeFreq,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  have h₂ : ∀ f ∈ S, IsPeriodic (s f) := by
    intro f hf k z
    unfold s
    rw [packet_periodic ε (R15Spec.profile T d) (leftFreq j J) (c f) k z]
  obtain ⟨ha',hab,hl⟩ := broad_heights hd (show 0 < 2^j*J by positivity)
  have H := left_scaled T hd hJ j
  rw [← ha,← hb] at hab hl H
  rw [← ha] at ha'
  exact (positive_multiple P (by intro he';simp [he'] at he : ε ≠ 0) ha' hab (R15Spec.profile_smooth T hd).continuous H
    (profile_bound T d) _ S s h₁ (fun f hf => (hs' f hf).cont) h₂ (fun f hf => (hs' f hf).supp)).trans
    (add_le_add (mul_le_mul_of_nonneg_right hl (coeffSq_nonneg _ _)) (right_off h hk hs'))

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R16SeedMass

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

variable {P : Finset (ℤ × ℤ)} {B X D F : ℝ} {L R f n τ : ℕ} {α : ℤ}
    {S : Finset ℕ} {w : ℕ → ℂ} {χ ψ ζ : ℝ → ℂ} {A E E' : ℝ}

def rightCoeffOn (P : Finset (ℤ × ℤ)) (χ ψ ζ : ℝ → ℂ) (ξ J B θ φ : ℝ)
    (α : ℤ) (j f L R : ℕ) :=
  foldCoeff χ ξ J j P (rightMode α f L R) (rightWeight ψ ζ B θ φ)

theorem right_coeff_norm (hχ : ∀ x, ‖χ x‖ ≤ A) (hψ : ∀ x, ‖ψ x‖ ≤ E)
    (hζ : ∀ x, ‖ζ x‖ ≤ E') (P : Finset (ℤ × ℤ)) (ξ J B θ φ : ℝ)
    (α : ℤ) (j f L R n : ℕ) :
    ‖rightCoeffOn P χ ψ ζ ξ J B θ φ α j f L R (2^j*n)‖ ≤
    A*E*E'*(rightFiber P α f L R n).card := by
  have hA := (norm_nonneg _).trans (hχ 0)
  have hE := (norm_nonneg _).trans (hψ 0)
  rw [rightCoeffOn,foldCoeff_mul,←sum_filter,norm_mul,norm_mul,norm_spectralPhase,mul_one]
  let I := rightFiber P α f L R n
  have h : ‖∑ p ∈ I,rightWeight ψ ζ B θ φ p‖ ≤ I.card*(E*E') := by
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply sum_le_sum
    intro p _
    simp only [rightWeight,norm_mul,seed_phase_norm,one_mul]
    exact mul_le_mul (hψ _) (hζ _) (norm_nonneg _) hE
  exact (mul_le_mul (hχ _) h (norm_nonneg _) hA).trans_eq (by unfold I;ring)

theorem right_fiber_total (hp : P ⊆ rightPairs B)
    (hB : 0 ≤ B) (hX : 0 < X) (hL : X ≤ (L:ℝ))
    (hF : 0 < F) (hS : ∀ f ∈ S, F ≤ (f:ℝ) ∧ (f:ℝ) ≤ 2*F)
    (ha : α ≠ 0) (R : ℕ) (hn : 0 < n) (ht : n.divisors.card ≤ τ) :
    ∑ f ∈ S, ((rightFiber P α f L R n).card:ℝ) ≤ (τ:ℝ)*(1+4*B*(L.gcd R)/X) := by
  let I := S.filter fun f => f ∣ n
  have hi : I ⊆ n.divisors := fun f hf => Nat.mem_divisors.mpr ⟨(mem_filter.mp hf).2,hn.ne'⟩
  have he : ∑ f ∈ S, ((rightFiber P α f L R n).card:ℝ) =
      ∑ f ∈ I, ((rightFiber P α f L R n).card:ℝ) := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro f hf h
    have hz : rightFiber P α f L R n = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      apply h
      refine mem_filter.mpr ⟨hf,?_⟩
      apply Int.natCast_dvd_natCast.mp
      rw [←(mem_filter.mp hp).2,rightMode,mul_assoc]
      exact dvd_mul_right _ _
    simp [hz]
  rw [he]
  refine (sum_le_card_nsmul _ _ (1+4*B*(L.gcd R)/X) ?_).trans ?_
  · intro f hf
    have hf' := Nat.cast_pos.mp (hF.trans_le (hS _ (mem_filter.mp hf).1).1)
    exact right_fiber_card hp hB hX hL hf' ha R n
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card hi).trans ht)) (by positivity)

theorem right_merged_norm (hw : ∀ f ∈ S, ‖w f‖ ≤ 1)
    (hχ : ∀ x, ‖χ x‖ ≤ A) (hψ : ∀ x, ‖ψ x‖ ≤ E) (hζ : ∀ x, ‖ζ x‖ ≤ E')
    (P : Finset (ℤ × ℤ)) (ξ J B θ φ : ℝ) (α : ℤ) (j L R n : ℕ) :
    ‖mergeFreq S w (fun f => rightCoeffOn P χ ψ ζ ξ J B θ φ α j f L R) (2^j*n)‖ ≤
     A*E*E' * ∑ f ∈ S, ((rightFiber P α f L R n).card:ℝ) := by
  unfold mergeFreq
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro f hf
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hw f hf)).trans
    (right_coeff_norm hχ hψ hζ _ _ _ _ _ _ _ _ _ _ _ _)

theorem right_fiber_average (P : Finset (ℤ × ℤ))
    (hF : 0 < F) (hS : ∀ f ∈ S, F ≤ (f:ℝ) ∧ (f:ℝ) ≤ 2*F)
    (hX : 0 < X) (hD : 0 < D) (α : ℤ) (L R : ℕ) :
    ∑ n ∈ leftBand (F*(X*D)), ∑ f ∈ S, ((rightFiber P α f L R n).card:ℝ) ≤
      2*F*(rightActive P α L R (X*D)).card := by
  have hs : S ⊆ Ioc 0 ⌊2*F⌋₊ := fun f hf =>
    mem_Ioc.mpr ⟨Nat.cast_pos.mp (hF.trans_le (hS f hf).1),Nat.le_floor (hS f hf).2⟩
  have hc : (S.card:ℝ) ≤ 2*F := by
    have h := card_le_card hs
    rw [Nat.card_Ioc,tsub_zero] at h
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ ((rightActive P α L R (X*D)).card:ℝ)
    (fun f hf => right_fiber_sum P α L R f hF (hS _ hf).1 hX hD)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R16SeedEnergy

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

variable {P : Finset (ℤ × ℤ)} {B X D F : ℝ} {L R τ : ℕ} {α : ℤ}
    {S : Finset ℕ} {w : ℕ → ℂ} {χ ψ ζ : ℝ → ℂ} {A E E' : ℝ}

theorem right_energy_active (hp : P ⊆ rightPairs B) (hB : 0 ≤ B) (hD : 0 < D)
    (hX : 0 < X) (hL : X ≤ (L:ℝ)) (hF : 0 < F)
    (hS : ∀ f ∈ S, F ≤ (f:ℝ) ∧ (f:ℝ) ≤ 2*F)
    (hw : ∀ f ∈ S, ‖w f‖ ≤ 1) (ha : α ≠ 0)
    (ht : ∀ n : ℕ, 0 < n → (n:ℝ) ≤ 2*(F*(X*D)) → n.divisors.card ≤ τ)
    (hχ : ∀ x, ‖χ x‖ ≤ A) (hψ : ∀ x, ‖ψ x‖ ≤ E) (hζ : ∀ x, ‖ζ x‖ ≤ E')
    (ξ θ φ : ℝ) (j R : ℕ) :
    coeffSq (leftFreq j (F*(X*D)))
      (mergeFreq S w (fun f => rightCoeffOn P χ ψ ζ ξ (F*(X*D)) B θ φ α j f L R)) ≤
      2*(A*E*E')^2*F*(rightActive P α L R (X*D)).card*(1+4*B*(L.gcd R)/X)*τ := by
  let J := F*(X*D)
  let H (n : ℕ) := ∑ f ∈ S, ((rightFiber P α f L R n).card:ℝ)
  let K := (τ:ℝ)*(1+4*B*(L.gcd R)/X)
  have hk : 0 ≤ K := by unfold K; positivity
  have hJ : 0 < J := by unfold J; positivity
  rw [coeffSq,leftFreq,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left
    (by positivity : 0 < (2:ℕ)^j) h)]
  refine le_trans (b:=(A*E*E')^2*K * ∑ n ∈ leftBand J,H n) ?_ ?_
  · rw [mul_sum]
    apply sum_le_sum
    intro n hn
    obtain ⟨h₁,h₂⟩ := (mem_leftBand hJ).mp hn
    have hn' : 0 < n := Nat.cast_pos.mp (show 0 < (n:ℝ) by linarith)
    have h : H n ≤ K := right_fiber_total hp hB hX hL hF hS ha R hn' (ht n hn' h₂)
    have h₀ : 0 ≤ H n := by unfold H; positivity
    refine (pow_le_pow_left₀ (norm_nonneg _)
      (right_merged_norm hw hχ hψ hζ P ξ J B θ φ α j L R n) 2).trans ?_
    rw [mul_pow,sq (H n),←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (sq_nonneg _)) h₀
  refine (mul_le_mul_of_nonneg_left (right_fiber_average P hF hS hX hD α L R)
    (mul_nonneg (sq_nonneg (A*E*E')) hk)).trans_eq ?_
  unfold K
  ring

theorem right_energy (hD : 1 ≤ D) (hB : D ≤ B)
    (hX : 0 < X) (hL : X ≤ (L:ℝ)) (hF : 0 < F)
    (hS : ∀ f ∈ S, F ≤ (f:ℝ) ∧ (f:ℝ) ≤ 2*F)
    (hw : ∀ f ∈ S, ‖w f‖ ≤ 1) (ha : |α|=1)
    (ht : ∀ n : ℕ, 0 < n → (n:ℝ) ≤ 2*(F*(X*D)) → n.divisors.card ≤ τ)
    (hχ : ∀ x, ‖χ x‖ ≤ A) (hψ : ∀ x, ‖ψ x‖ ≤ E) (hζ : ∀ x, ‖ζ x‖ ≤ E')
    (ξ θ φ : ℝ) (j R : ℕ) :
    coeffSq (leftFreq j (F*(X*D)))
      (mergeFreq S w (fun f => rightCoeff χ ψ ζ ξ (F*(X*D)) B θ φ α j f L R)) ≤
      30*(A*E*E')^2*F*B*D*(1+4*B*(L.gcd R)/X)*τ := by
  have hD' := zero_lt_one.trans_le hD
  have hB' := hD'.trans_le hB
  refine (right_energy_active (P:=rightPairs B) (Subset.refl _) hB'.le hD' hX hL hF
    hS hw (by intro h;rw [h,abs_zero] at ha;norm_num at ha : α ≠ 0) ht hχ hψ hζ ξ θ φ j R).trans ?_
  have h := right_active_card (P:=rightPairs B) (Subset.refl _) hD hB hX hL ha R
  calc
    _ ≤ 2*(A*E*E')^2*F*(15*B*D)*(1+4*B*(L.gcd R)/X)*τ := by gcongr
    _ = _ := by ring

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R4SpecMargin

-/
section
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section

theorem quarter_short_margin {ν q d r b γ : ℝ}
    (hν : 33201/100000 ≤ ν) (hq : q ≤ ν) (hd : d ≤ 1/1000000)
    (hr : r ≤ 14/25-ν+1/100000) (hb : q+d+2*r+ν-1 ≤ b)
    (hγ : γ ≤ 1/500) :
    3*d/2+(ν+q)/2-1+5*r/2+(1-3*r)/4+max 0 (r/4-b/2)+γ ≤ -16/1000 := by
  rcases le_total 0 (r/4-b/2) with h|h
  · rw [max_eq_right h];linarith
  · rw [max_eq_left h];linarith

theorem quarter_long_margin {ν q d r b γ : ℝ}
    (hν : 4399/10000 ≤ ν) (hq : q ≤ ν) (hd : d ≤ 1/1000000)
    (hr : r ≤ 14/25-ν+1/8000) (hb : q+d+2*r+ν-1 ≤ b)
    (hγ : γ ≤ 1/500) :
    3*d/2+(ν+q)/2-1+4*r+(1-6*r)/4+max 0 (r/2-b/2)+γ ≤ -7/1000 := by
  rcases le_total 0 (r/2-b/2) with h|h
  · rw [max_eq_right h];linarith
  · rw [max_eq_left h];linarith

 
 
theorem onRay_step {B : ℕ → ℂ} {t : ℝ}
    (h : ∀ n, Odd n → ∀ j : ℕ, B (2^j*n) = (heckePrimePower t j : ℂ) * B n)
    {n : ℕ} (hn : 0 < n) (j : ℕ) :
    B (2^(j+2)*n) = (t : ℂ) * B (2^(j+1)*n) - B (2^j*n) := by
  obtain ⟨v,w,hw,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  rw [← mul_assoc,← mul_assoc,← mul_assoc,← pow_add,← pow_add,← pow_add,
    h w hw,h w hw,h w hw,show j+2+v=j+v+2 by omega,show j+1+v=j+v+1 by omega,
    heckePrimePower, Complex.ofReal_sub, Complex.ofReal_mul]
  ring

 
 
theorem transfer_whole {B : ℕ → ℂ} {t : ℝ}
    (h : ∀ n, Odd n → ∀ j : ℕ, B (2^j*n) = (heckePrimePower t j : ℂ) * B n)
    {n : ℕ} (hn : 0 < n) (j a : ℕ) :
    B (2^(j+a+2)*n) =
      (heckePrimePower t (a+1) : ℂ) * B (2^(j+1)*n) -
      (heckePrimePower t a : ℂ) * B (2^j*n) := by
  induction a using Nat.twoStepInduction with
  | zero => simp only [Nat.add_zero,onRay_step h hn j,heckePrimePower,Complex.ofReal_one,one_mul]
  | one =>
    rw [onRay_step h hn (j+1),onRay_step h hn j]
    simp only [heckePrimePower]
    push_cast
    ring
  | more a h₀ h₁ =>
    rw [show j+(a+2)+2=(j+a+2)+2 by omega,onRay_step h hn,
      show j+a+2+1 = j+(a+1)+2 by omega,h₁,h₀,
      show a+2+1 = a+1+2 by omega]
    simp only [heckePrimePower]
    push_cast
    ring

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal
end

/- Source module R16SpecShift

-/
section
open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

variable {Ω : Type} {B : Ω → ℕ → ℂ} {t : Ω → ℝ}
    {S : Finset ℕ} {X : ℝ}

def down (S : Finset ℕ) (d : ℕ) :=
  (S.filter (fun n => 2^d ∣ n)).image (fun n => n / 2^d)

def up (S : Finset ℕ) (u : ℕ) := S.image (fun n => 2^u*n)

def downC (a : ℕ → ℂ) (d : ℕ) := fun n => a (2^d*n)
def upC (a : ℕ → ℂ) (u : ℕ) := fun n => a (n/2^u)

theorem mem_down {n d : ℕ} : n ∈ down S d ↔ 2^d*n ∈ S := by
  constructor
  · intro h
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    obtain ⟨hm,hd⟩ := mem_filter.mp hm
    rwa [Nat.mul_div_cancel' hd]
  · intro h
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨h,dvd_mul_right _ _⟩,
      Nat.mul_div_cancel_left _ (by positivity)⟩

theorem up_pos (hS : ∀ n ∈ S, 0 < n) (u : ℕ) : ∀ n ∈ up S u, 0 < n := by
  intro n hn
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
  exact Nat.mul_pos (by positivity) (hS _ hm)

theorem down_pos (hS : ∀ n ∈ S, 0 < n) (d : ℕ) : ∀ n ∈ down S d, 0 < n := by
  intro n hn
  exact Nat.pos_of_mul_pos_left (hS _ (mem_down.mp hn))

theorem up_packet (B : Ω → ℕ → ℂ) (S : Finset ℕ) (a : ℕ → ℂ) (u : ℕ) :
    packet B (up S u) (upC a u) 0 = packet B S a u := by
  funext i
  have hp : 0 < (2:ℕ)^u := by positivity
  unfold packet up upC
  rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h)]
  simp only [Nat.mul_div_cancel_left _ hp,pow_zero,one_mul]

theorem down_packet (B : Ω → ℕ → ℂ) (S : Finset ℕ) (a : ℕ → ℂ) (d u : ℕ) (i : Ω) :
    packet B (down S d) (downC a d) u i =
      ∑ n ∈ S, if 2^d ∣ n then a n * B i (2^u*(n/2^d)) else 0 := by
  have hi : Set.InjOn (fun n => n / 2^d)
      (↑(S.filter (fun n => 2^d ∣ n)) : Set ℕ) := by
    intro m hm n hn h
    have e := congrArg (fun n => 2^d*n) h
    simpa only [Nat.mul_div_cancel' (mem_filter.mp hm).2,Nat.mul_div_cancel' (mem_filter.mp hn).2] using e
  unfold packet down downC
  rw [sum_image hi,← sum_filter]
  exact sum_congr rfl fun n hn => by rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]

theorem up_sq (S : Finset ℕ) (a : ℕ → ℂ) (u : ℕ) :
    coeffSq (up S u) (upC a u) = coeffSq S a := by
  have hp : 0 < (2:ℕ)^u := by positivity
  unfold coeffSq up upC
  rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h)]
  simp only [Nat.mul_div_cancel_left _ hp]

theorem down_sq (S : Finset ℕ) (a : ℕ → ℂ) (d : ℕ) :
    coeffSq (down S d) (downC a d) = coeffSq (S.filter (fun n => 2^d ∣ n)) a := by
  have h : up (down S d) d = S.filter (fun n => 2^d ∣ n) := by
    ext n
    constructor
    · intro h
      obtain ⟨m,hm,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_down.mp hm,dvd_mul_right _ _⟩
    · intro h
      obtain ⟨hn,⟨m,rfl⟩⟩ := mem_filter.mp h
      exact mem_image.mpr ⟨m,mem_down.mpr hn,rfl⟩
  rw [← up_sq (down S d) _ d,h]
  exact sum_congr rfl fun n hn => by simp only [upC,downC,Nat.mul_div_cancel' (mem_filter.mp hn).2]

theorem whole_left (h : onRay B t) (i : Ω) {n : ℕ} (hn : 0 < n) (u : ℕ) :
    (heckePrimePower (t i) u : ℂ) * B i n =
      ∑ d ∈ range (u+1), if 2^d ∣ n then B i (2^(u-d)*(n/2^d)) else 0 := by
  obtain ⟨v,w,hw,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  rw [h i w hw v,← mul_assoc,← Complex.ofReal_mul,heckePrimePower_mul_eq_sum,
    Complex.ofReal_sum,sum_mul]
  symm
  rw [← sum_filter]
  have ee : (range (u+1)).filter (fun d => 2^d ∣ 2^v*w) = range (min u v+1) := by
    ext d
    simp only [mem_filter,Finset.mem_range]
    have hf : 2^d ∣ 2^v*w ↔ d ≤ v := by
      refine ⟨fun hh => le_of_not_gt fun hd => ?_,fun hd => dvd_mul_of_dvd_left
        (pow_dvd_pow _ hd) _⟩
      have hp := dvd_trans (pow_dvd_pow 2 hd) hh
      rw [pow_succ,mul_dvd_mul_iff_left (show (2:ℕ)^v ≠ 0 by positivity)] at hp
      exact hw.not_two_dvd_nat hp
    rw [hf]
    omega
  rw [ee]
  refine sum_congr rfl fun d hd => ?_
  have hh := Finset.mem_range.mp hd
  have he : 2^v*w / 2^d = 2^(v-d)*w := by
    calc
      _ = (2^d * (2^(v-d)*w))/2^d := by rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : d ≤ v)]
      _ = _ := Nat.mul_div_cancel_left _ (by positivity)
  rw [he,← mul_assoc,← pow_add,show u-d+(v-d) = u+v-2*d by omega,h i w hw]

theorem whole_packet (h : onRay B t) (i : Ω) (hS : ∀ n ∈ S, 0 < n) (a : ℕ → ℂ) (u : ℕ) :
    (heckePrimePower (t i) u : ℂ) * packet B S a 0 i =
      ∑ d ∈ range (u+1), packet B (up (down S d) (u-d)) (upC (downC a d) (u-d)) 0 i := by
  simp_rw [up_packet,down_packet]
  rw [sum_comm,packet,mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [pow_zero,one_mul,mul_left_comm,whole_left h i (hS n hn),mul_sum]
  simp only [mul_ite,mul_zero]

theorem whole_right (h : onRay B t) (i : Ω) (hS : ∀ n ∈ S, 0 < n) (a : ℕ → ℂ) (j d : ℕ) :
    packet B S a (j+d+2) i =
      (heckePrimePower (t i) (d+1) : ℂ) * packet B S a (j+1) i -
      (heckePrimePower (t i) d : ℂ) * packet B S a j i := by
  unfold packet
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [transfer_whole (h i) (hS _ hn)]
  ring

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

/- Source module R16SeedUp

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15
open R15Spec
noncomputable section

theorem up_leftBand (J : ℝ) (j : ℕ) : up (leftBand J) j = leftFreq j J := rfl

theorem upC_rightCoeff (χ ψ ω : ℝ → ℂ) (ξ J B θ φ : ℝ) (α : ℤ) (j f L R : ℕ) :
    upC (rightCoeff χ ψ ω ξ J B θ φ α 0 f L R) j =
      rightCoeff χ ψ ω ξ J B θ φ α j f L R := by
  funext n
  simp [upC,rightCoeff,foldCoeff]

theorem upC_mergeFreq (S : Finset ℕ) (w : ℕ → ℂ) (c : ℕ → ℕ → ℂ) (j : ℕ) :
    upC (mergeFreq S w c) j = mergeFreq S w (fun f => upC (c f) j) := rfl

theorem upC_right (S : Finset ℕ) (w : ℕ → ℂ) (χ ψ ω : ℝ → ℂ) (ξ J B θ φ : ℝ)
    (α : ℤ) (j L R : ℕ) :
    upC (mergeFreq S w (fun f => rightCoeff χ ψ ω ξ J B θ φ α 0 f L R)) j =
      mergeFreq S w (fun f => rightCoeff χ ψ ω ξ J B θ φ α j f L R) := by
  simp only [upC_mergeFreq,upC_rightCoeff]

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R16GramScale

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window R15Gram
open R15Spec (small small_pos lowCenter_ge)
noncomputable section

def leftK := max (max 1 leftRatio / small)
    (max (small^2 * leftDensity)⁻¹ (leftRatio * leftDensity))

theorem leftK_pos : 0 < leftK := by
  have := small_pos
  unfold leftK
  positivity

theorem leftK_props {d : ℝ} (hd : small ≤ d) :
    1 ≤ leftK*d ∧ leftRatio ≤ leftK*d ∧
    1 ≤ leftK*d^2*leftDensity ∧ leftRatio*leftDensity ≤ leftK := by
  have hp := small_pos.trans_le hd
  have h : max 1 leftRatio ≤ leftK*d := calc
    _ ≤ leftK*small := (div_le_iff₀ small_pos).mp (le_max_left _ _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hd leftK_pos.le
  have hu : (small^2 * leftDensity)⁻¹ ≤ leftK := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨(le_max_left _ _).trans h,(le_max_right _ _).trans h,?_,
    (le_max_right _ _).trans (le_max_right _ _)⟩
  rw [←one_div] at hu
  have hρ := leftDensity_pos
  have hs := small_pos
  rw [mul_assoc]
  refine ((div_le_iff₀ (by positivity)).mp hu).trans ?_
  have := leftK_pos
  gcongr

variable {d J : ℝ} {e k l : ℕ}

theorem left_scale (hd : small ≤ d) (he : 0 < e) (hJ : (e:ℝ) ≤ J) (hl : J/e ≤ 2^l) (k : ℕ) :
    let A := 2^k*e
    let D := J/e
    let a := lowHeight d (2^k*J)
    let b := 2*highHeight d (2^k*J)
    Common A A l a b (leftK*d) A D ∧ Branch A 1 a b (leftK*d) A D := by
  intro A D a b
  have hJ' := (Nat.cast_pos.mpr he).trans_le hJ
  obtain ⟨h₁,h₂,h₃,h₄⟩ := leftK_props hd
  obtain ⟨ha,hb,_⟩ := broad_heights (small_pos.trans_le hd) (show 0<2^k*J by positivity)
  have heq : a*D*A = d*leftDensity := left_density d hJ' he k
  have hr : b = leftRatio*a := left_ratio d (2^k*J)
  refine ⟨⟨le_rfl,le_rfl,(one_le_div (Nat.cast_pos.mpr he)).mpr hJ,hl,h₁,ha,hb,?_⟩,
    ⟨by norm_num,?_,?_⟩⟩
  · rw [hr]
    exact mul_le_mul_of_nonneg_right (h₂.trans (le_self_pow₀ h₁ (by norm_num))) ha.le
  · push_cast
    refine h₃.trans_eq ?_
    calc
      _ = leftK*d*(d*leftDensity) := by ring
      _ = _ := by rw [←heq];ring
  · push_cast
    calc
      _ = leftRatio*(a*D*A) := by rw [hr];ring
      _ = leftRatio*leftDensity*d := by rw [heq];ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₄ (small_pos.trans_le hd).le

def leftDivConst := 1 + (4*leftK^2*(lowCenter+2)^2+1)/(small*leftDensity)

theorem leftDivConst_ge : 1 ≤ leftDivConst := by
  have := leftDensity_pos
  have := small_pos
  exact le_add_of_nonneg_right (by positivity)

theorem left_center {T : ℕ} {d : ℝ} (hu : d ≤ lowCenter+2*T) :
    d ≤ (lowCenter+2)*(1+T) := by
  have hm : 0 ≤ lowCenter := by linarith [lowCenter_ge]
  linarith [mul_nonneg hm (Nat.cast_nonneg (α:=ℝ) T)]

theorem left_divisor_arith {T : ℕ} {A D M X : ℝ} (hl : 1 ≤ X)
    (hd : small ≤ d) (hu : d ≤ lowCenter+2*T) (hA : 1 ≤ A) (hd₁ : 1 ≤ D) (hd₂ : D ≤ X)
    (hm : M ≤ D*A/(d*leftDensity)) (hm' : 0 ≤ M) :
    A*A + M * (4*(leftK*d)^2*A/D*X*X+1) ≤ leftDivConst*(1+T)^2*A^2*X^2 := by
  have hs := small_pos
  have hρ := leftDensity_pos
  have hp := hs.trans_le hd
  have hD := zero_lt_one.trans_le hd₁
  have ha := zero_lt_one.trans_le hA
  have hx := zero_lt_one.trans_le hl
  have hk := leftK_pos
  have hM := hm.trans (div_le_div_of_nonneg_left (by positivity)
    (mul_pos hs hρ) (mul_le_mul_of_nonneg_right hd hρ.le))
  have hc := left_center hu
  let R := (1+(T:ℝ))^2*A^2*X^2
  have haR : A*A ≤ R := by
    unfold R
    rw [← sq A]
    exact (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by simp))).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl))
  have had : D*A ≤ R := by
    calc
      _ ≤ A^2*X^2 := by
        rw [mul_comm D]
        exact mul_le_mul (le_self_pow₀ hA (by norm_num)) (hd₂.trans (le_self_pow₀ hl (by norm_num)))
          (by linarith) (by positivity)
      _ ≤ _ := by
        unfold R
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by simp))
  calc
    _ ≤ A*A + (D*A/(small*leftDensity)) * (4*(leftK*((lowCenter+2)*(1+T)))^2*A/D*X*X+1) := by
      gcongr
    _ = A*A + (4*leftK^2*(lowCenter+2)^2*R+D*A)/(small*leftDensity) := by
      unfold R
      field_simp
    _ ≤ R + (4*leftK^2*(lowCenter+2)^2*R+R)/(small*leftDensity) := by gcongr
    _ = _ := by unfold R leftDivConst;ring

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R16GramTau

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15
noncomputable section

theorem uniformTau_of_range {A B l τ : ℕ} {a K W D : ℝ}
    (ha : 0<a) (hW : 0≤W) (hD : 0<D)
    (hτ : ∀ n:ℕ, 0<n → (n:ℝ) ≤ (A:ℝ)*B+(1/a)*(4*K^2*W/D*(2:ℝ)^l*2^l+1) →
      n.divisors.card≤τ) : uniformTau A B l a K W D τ := by
  intro M hM j hj n hn hr
  apply hτ n hn
  have h := Nat.cast_le (α:=ℝ) |>.mpr hr
  unfold pairRange at h
  push_cast at h
  refine h.trans ?_
  apply add_le_add_right
  apply mul_le_mul hM _ (Nat.cast_nonneg _) (by positivity)
  refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*K^2*W/D*(2:ℝ)^j.1*2^j.2)).le.trans ?_
  simp only [grids,Finset.mem_product,Finset.mem_range,Nat.lt_succ_iff] at hj
  gcongr <;> first | exact hj.1 | exact hj.2 | norm_num

theorem uniformTau_of_square {A B l τ : ℕ} {a K W D : ℝ}
    (ha : 0<a) (hA : (A:ℝ) ≤ W) (hB : (B:ℝ) ≤ W) (hD : 0<D)
    (hτ : ∀ n:ℕ, 0<n → (n:ℝ) ≤ W^2+(1/a)*(4*K^2*W/D*(2:ℝ)^l*2^l+1) →
      n.divisors.card≤τ) : uniformTau A B l a K W D τ := by
  have hw := (Nat.cast_nonneg _).trans hA
  refine uniformTau_of_range ha hw hD fun n hn h => hτ n hn (h.trans ?_)
  rw [sq W]
  gcongr

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R16RightScale

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window R15Gram
open scoped UpperHalfPlane MatrixGroups Pointwise Classical ContDiff
noncomputable section
open R15Spec (small small_pos lowCenter_ge)
variable {P G L R j l τ T : ℕ} {F X D d : ℝ} {S : Finset ℕ}

def rightK (T : ℕ) := 8 * (leftK * (lowCenter + 2*T))
def rightC (j : ℕ) (F : ℝ) := (2:ℝ)^j * (2*F)
def rightRange (T j l : ℕ) (F X D : ℝ) :=
  let K := rightK T
  let C := rightC j F
  C^2 + (1/lowHeight small (2^j*(F*(X*D))))*(4*K^2*C/D*(2:ℝ)^l*2^l+1)
    + (4*X)*C + 2*(F*(X*D))

theorem rightK_pos (T : ℕ) : 0 < rightK T := by
  have h := leftK_pos
  have h' := zero_lt_one.trans_le lowCenter_ge
  unfold rightK
  positivity

theorem right_lo (hF : 0 < F) (hX : 0 < X) (hd : small ≤ d) (hD : 0 < D) (j : ℕ) :
    lowHeight d (2^j*(F*(X*D))) * X * D * rightC j F = 2*(d*leftDensity) := by
  unfold lowHeight rightC leftDensity
  field_simp
  <;> ring

theorem right_branch {f : ℕ} (hd : small ≤ d) (hu : d ≤ lowCenter+2*T)
    (hF : 0 < F) (hX : 0 < X) (hD : 0 < D) (j : ℕ)
    (hf : (f:ℝ) ≤ 2*F) (hL : (L:ℝ) ∈ Set.Icc X (4*X)) :
    let J := F*(X*D)
    Branch (2^j*f) L (lowHeight d (2^j*J)) (2*highHeight d (2^j*J)) (rightK T) (rightC j F) D := by
  intro J
  let a := lowHeight d (2^j*J)
  let C := rightC j F
  have hp := small_pos.trans_le hd
  have hk := leftK_pos
  have hK := rightK_pos T
  have hC : 0<C := by unfold C rightC;positivity
  have hJ : 0<J := by unfold J;positivity
  have ha : 0 < a := (broad_heights hp (by positivity : 0 < 2^j*J)).1
  have hA : ((2^j*f:ℕ):ℝ) ≤ C := by unfold C rightC;push_cast;gcongr
  obtain ⟨h₁,h₂,h₃,h₄⟩ := leftK_props hd
  have h₅ := right_lo hF hX hd hD j
  have h₆ : 8*(leftK*d) ≤ rightK T := by unfold rightK; gcongr
  have h₇ := leftRatio_pos
  refine ⟨Nat.cast_pos.mp (hX.trans_le hL.1),?_,?_⟩
  · calc
      _ ≤ 16*(leftK*d^2*leftDensity) := by linarith
      _ = a*X*D*C*(8*(leftK*d)) := by rw [show a*X*D*C = _ from h₅];ring
      _ ≤ a*L*D*C*rightK T := by gcongr;exact hL.1
      _ = _ := by unfold a C;ring
  · rw [left_ratio]
    calc
      _ ≤ C*(4*X)*(leftRatio*a)*D := by gcongr;exact hL.2
      _ = 4*leftRatio*(a*X*D*C) := by ring
      _ = 8*(leftRatio*leftDensity*d) := by rw [show a*X*D*C = _ from h₅];ring
      _ ≤ 8*(leftK*d) := by gcongr
      _ ≤ _ := h₆

theorem right_common {f g : ℕ} (hd : small ≤ d) (hu : d ≤ lowCenter+2*T)
    (hF : 0 < F) (hX : 0 < X) (hD : 1 ≤ D) (hl : D ≤ (2:ℝ)^l)
    (j : ℕ) (hf : (f:ℝ) ≤ 2*F) (hg : (g:ℝ) ≤ 2*F) :
    let J := F*(X*D)
    Common (2^j*f) (2^j*g) l (lowHeight d (2^j*J)) (2*highHeight d (2^j*J)) (rightK T) (rightC j F) D := by
  intro J
  have hp := small_pos.trans_le hd
  have hk := leftK_pos
  have hD' := zero_lt_one.trans_le hD
  have hJ : 0<J := by unfold J;positivity
  obtain ⟨h₁,h₂,h₃,h₄⟩ := leftK_props hd
  have h₅ : leftK*d ≤ rightK T := calc
    _ ≤ 8*(leftK*d) := by linarith
    _ ≤ _ := by unfold rightK;gcongr
  have hk' := h₁.trans h₅
  obtain ⟨ha,hb,_⟩ := broad_heights hp (show 0<2^j*J by positivity)
  refine ⟨by unfold rightC;push_cast;gcongr,by unfold rightC;push_cast;gcongr,hD,hl,hk',ha,hb,?_⟩
  rw [left_ratio]
  exact mul_le_mul_of_nonneg_right ((h₂.trans h₅).trans (le_self_pow₀ hk' (by norm_num))) ha.le

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R16RightUniform

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window R15Gram
open scoped UpperHalfPlane MatrixGroups Pointwise Classical ContDiff
noncomputable section
open R15Spec (small small_pos lowCenter_ge)
variable {P G L R j l τ T : ℕ} {F X D d : ℝ} {S : Finset ℕ}

structure RightData (P G L R j l τ T : ℕ) (F X D : ℝ) (S : Finset ℕ) : Prop where
  lev : P = G*L*R
  odd : Odd P
  pos : 0 < F
  size : 0 < X
  d1 : 1 ≤ D
  d2 : D ≤ (2:ℝ)^l
  ran : ∀ f ∈ S, (f:ℝ) ∈ Set.Icc F (2*F)
  left : (L:ℝ) ∈ Set.Icc X (4*X)
  right : (R:ℝ) ∈ Set.Icc X (4*X)
  ltL : ∀ f ∈ S, f < G*L
  ltR : ∀ f ∈ S, f < G*R
  tau : ∀ n : ℕ, 0 < n → (n:ℝ) ≤ rightRange T j l F X D → n.divisors.card ≤ τ

theorem RightData.dvs (h : RightData P G L R j l τ T F X D S) :
    let C := rightC j F
    let K := rightK T
    let a := lowHeight small (2^j*(F*(X*D)))
    (∀ n : ℕ, 0 < n → (n:ℝ) ≤ C^2 + (1/a)*(4*K^2*C/D*(2:ℝ)^l*2^l+1) →
        n.divisors.card ≤ τ) ∧
    (∀ n : ℕ, 0 < n → (n:ℝ) ≤ 4*X*C → n.divisors.card ≤ τ) ∧
    (∀ n : ℕ, 0 < n → (n:ℝ) ≤ 2*(F*(X*D)) → n.divisors.card ≤ τ) := by
  intro C K a
  have hF := h.pos
  have hX := h.size
  have hD := zero_lt_one.trans_le h.d1
  have hc : 0 < C := by unfold C rightC;positivity
  have ha : 0 < a := (broad_heights small_pos (by positivity : 0<2^j*(F*(X*D)))).1
  have h₀ : rightRange T j l F X D =
      C^2 + (1/a)*(4*K^2*C/D*(2:ℝ)^l*2^l+1) + 4*X*C + 2*(F*(X*D)) := rfl
  refine ⟨?_,?_,?_⟩ <;> intro n hn h' <;> apply h.tau n hn <;> rw [h₀] <;> refine h'.trans ?_
  · exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · exact le_add_of_nonneg_left (by positivity)

theorem RightData.scale (h : RightData P G L R j l τ T F X D S)
    (hd : small ≤ d) (hu : d ≤ lowCenter+2*T) :
    let J := F*(X*D)
    RightScale P G L R j l τ (lowHeight d (2^j*J)) (2*highHeight d (2^j*J)) (rightK T) (rightC j F) D F S := by
  intro J
  have hF := h.pos
  have hX := h.size
  have hD := zero_lt_one.trans_le h.d1
  have hl := Nat.cast_pos.mp (hX.trans_le h.left.1)
  have h₁ := h.dvs
  have hc (f : ℕ) (hf : f ∈ S) (g : ℕ) (hg : g ∈ S) :=
    right_common hd hu hF hX h.d1 h.d2 j (h.ran f hf).2 (h.ran g hg).2
  refine ⟨h.lev,h.odd,hF,h.ran,h.ltL,h.ltR,hl,?_,hc,
    fun f hf => right_branch hd hu hF hX hD j (h.ran f hf).2 h.left,
    fun f hf => right_branch hd hu hF hX hD j (h.ran f hf).2 h.right,?_,?_⟩
  · intro f hf
    unfold rightC
    push_cast
    rw [mul_left_comm]
    gcongr
    exact (h.ran f hf).1
  · intro f hf g hg
    have hh := hc f hf g hg
    apply uniformTau_of_square hh.lo hh.aC hh.bC hD
    intro n hn hx
    apply h₁.1 n hn
    refine hx.trans ?_
    have hJ : 0 < J := by unfold J;positivity
    have hs := (broad_heights small_pos (by positivity : 0<2^j*J)).1
    have hp : lowHeight small (2^j*J) ≤ lowHeight d (2^j*J) := by unfold lowHeight;gcongr
    have hw : 0 < rightC j F := by unfold rightC;positivity
    gcongr
  · intro f hf
    have hp : 0 < f := Nat.cast_pos.mp (hF.trans_le (h.ran f hf).1)
    have hz := Nat.gcd_pos_of_pos_left R hl
    apply h₁.2.1 _ (by positivity)
    rw [Nat.cast_mul]
    exact mul_le_mul ((Nat.cast_le.mpr (Nat.gcd_le_left R hl)).trans h.left.2)
      (hc _ hf _ hf).aC (Nat.cast_nonneg _) (by positivity)

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R16SeedBound

-/
section
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window R15Gram
open scoped UpperHalfPlane MatrixGroups Pointwise Classical ContDiff
noncomputable section

set_option maxHeartbeats 1500000 in
theorem right_bound {χ : ℝ → ℂ} (hc : ContDiff ℝ ∞ χ)
    (hs : ∀ x ∉ Set.Icc (1/2:ℝ) 2, χ x = 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ψ ζ : ℝ → ℂ} {A A' : ℝ}, SeedBump 2 ψ A → SeedBump 2 ζ A' →
      ∀ {ε α : ℤ}, |ε|=1 → |α|=1 → ∀ (T ξ : ℝ) {d F X D B θ φ W : ℝ} (j : ℕ) {f L R : ℕ},
      0 < d → 0 < F → 0 < X → 1 ≤ D → D ≤ B →
      (f:ℝ) ∈ Set.Icc F (2*F) → (L:ℝ) ∈ Set.Icc X (4*X) → (R:ℝ) ∈ Set.Icc X (4*X) →
      B*|θ| ≤ W → B*|φ| ≤ W →
      let J := F*(X*D)
      let a := lowHeight d (2^j*J)
      let b := 2 * highHeight d (2^j*J)
      Bound (rightSeed ε T d χ ψ ζ ξ J B θ φ α j f L R) (two (2^j*f) L R D)
        a b (C*A*A'*Real.sqrt b*B*D*(1+|T|+|ξ|)^3*(1+W)^3) := by
  obtain ⟨C,hC,hpro⟩ := seed_profile_global hc hs
  refine ⟨8000000*C,by linarith,?_⟩
  intro ψ ζ A A' hψ hζ ε α he hα T ξ d F X D B θ φ W j f L R hd hF hX hD hB hf hL hR ht hp J a b
  have hD' : 0 < D := zero_lt_one.trans_le hD
  have hB' := hD'.trans_le hB
  have hW := (mul_nonneg hB'.le (abs_nonneg θ)).trans ht
  have hA := hψ.nonneg
  have hA' := hζ.nonneg
  have hJ : 0 < J := by unfold J;positivity
  have ha : 0 < a := (broad_heights hd (show 0<2^j*J by positivity)).1
  have hu : (L:ℝ)/X ∈ Set.Icc (1:ℝ) 4 :=
    ⟨(one_le_div hX).mpr hL.1,(div_le_iff₀ hX).mpr hL.2⟩
  have hv : (R:ℝ)/X ∈ Set.Icc (1:ℝ) 4 :=
    ⟨(one_le_div hX).mpr hR.1,(div_le_iff₀ hX).mpr hR.2⟩
  have hscale : |(f:ℝ)*α/F| ∈ Set.Icc (1:ℝ) 2 := by
    rw [abs_div,abs_mul,Nat.abs_cast,← Int.cast_abs,hα,Int.cast_one,mul_one,abs_of_pos hF]
    exact ⟨(one_le_div hF).mpr hf.1,(div_le_iff₀ hF).mpr hf.2⟩
  refine ⟨packet_continuous _ (R15Spec.profile_smooth T hd).continuous _ _,
    packet_supported _ (left_scaled T hd hJ j) _,by positivity,?_⟩
  intro x y hy
  have hy' := ha.trans_le hy.1
  have hw := (hpro hd (2*Real.pi*(2^j*J)*y/d) ξ T).scale hscale
  have hlo : ((-⌈2*B⌉:ℤ):ℝ) ≤ -2*B := by
    rw [Int.cast_neg]
    linarith [Int.le_ceil (2*B)]
  have hsum := seed_bound_sq hw hψ hζ hD hB hu hv (ε*α*(2^j*f)*L*x+θ)
    (-(ε*α*(2^j*f)*R*x)+φ) hlo (Int.le_ceil (2*B)) (right_second_card (hD.trans hB))
  rw [right_point ε T hd hF hX hD' hs ψ ζ ξ B θ φ α j f L R x hy',norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul (Real.sqrt_le_sqrt hy.2) hsum (norm_nonneg _) (Real.sqrt_nonneg _)).trans ?_
  rw [mul_assoc _ (_^2) (peak _ _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (two_shift hD'.le hB ht hp he hα j f L R x) (by positivity)) (Real.sqrt_nonneg b)).trans_eq ?_
  ring

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R16RightDominates

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window R15Gram
open scoped UpperHalfPlane MatrixGroups Pointwise Classical ContDiff
noncomputable section
open R15Spec (small small_pos lowCenter_ge)
variable {P G L R j l τ T : ℕ} {F X D d : ℝ} {S : Finset ℕ}

def rightMerge (S : Finset ℕ) (w : ℕ → ℂ) (χ ψ ζ : ℝ → ℂ)
    (ξ J B θ φ : ℝ) (α : ℤ) (j L R : ℕ) :=
  mergeFreq S w (fun f => rightCoeff χ ψ ζ ξ J B θ φ α j f L R)

def rightError (T j l τ P L R : ℕ) (F D ξ B W U : ℝ) :=
  rightFee (rightK T) (rightC j F) D
    (U*B*(1+4*T+|ξ|)^3*(1+W)^3) F l τ P L R

theorem right_dominates {χ : ℝ → ℂ} (hc : ContDiff ℝ ∞ χ)
    (hs : ∀ x ∉ Set.Icc (1/2:ℝ) 2, χ x = 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {P G L R j l τ T : ℕ} [NeZero P] {F X D : ℝ} {S : Finset ℕ},
      RightData P G L R j l τ T F X D S → ∀ {ψ ζ : ℝ → ℂ} {A A' : ℝ},
      SeedBump 2 ψ A → SeedBump 2 ζ A' →
      ∀ {α : ℤ}, |α| = 1 → ∀ (ξ : ℝ) {B θ φ W : ℝ}, D ≤ B → B*|θ| ≤ W → B*|φ| ≤ W →
      ∀ {w : ℕ → ℂ}, (∀ f ∈ S, ‖w f‖ ≤ 1) →
      let J := F*(X*D)
      let c := rightMerge S w χ ψ ζ ξ J B θ φ α j L R
      R15Spec.Dominates P T (leftFreq j J) c
        (18 * coeffSq (leftFreq j J) c + rightError T j l τ P L R F D ξ B W (C*A*A')) := by
  obtain ⟨C,hC,hc'⟩ := right_bound hc hs
  refine ⟨C,hC,?_⟩
  intro P G L R j l τ T _ F X D S h ψ ζ A A' hψ hζ α hα ξ B θ φ W hb ht hp w hw J c ε he U d hu hd hδ
  let c' := fun f => rightCoeff χ ψ ζ ξ J B θ φ α j f L R
  let Z := C*A*A'*B*(1+|U|+|ξ|)^3*(1+W)^3
  have hF := h.pos
  have hX := h.size
  have hD := zero_lt_one.trans_le h.d1
  have hB := hD.trans_le hb
  have hC' := zero_lt_one.trans_le hC
  have hW := (mul_nonneg hB.le (abs_nonneg θ)).trans ht
  have hd' := small_pos.trans_le hd
  have hJ : 0 < J := by unfold J; positivity
  have hK := rightK_pos T
  have hA := hψ.nonneg
  have hA' := hζ.nonneg
  apply le_trans (right_family (Z := Z) (h.scale hd hδ) hK.le he hd' hJ rfl rfl c' hw ?_)
  · apply add_le_add_right
    unfold rightError rightFee rightCharge Z
    gcongr
  intro f hf
  have ht' := hc' hψ hζ he hα U ξ j hd' hF hX h.d1 hb (h.ran f hf) h.left h.right ht hp
  dsimp only at ht'
  rw [show Real.sqrt (2*highHeight d (2^j*J))*Z*D =
    C*A*A'*Real.sqrt (2*highHeight d (2^j*J))*B*D*(1+|U|+|ξ|)^3*(1+W)^3 by unfold Z;ring]
  exact ht'

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R16SeedAxes

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal
open R15Spec (upC)
noncomputable section

def rightInterior (B : ℝ) := (rightPairs B).filter fun p => p.1 ≠ 0 ∧ p.2 ≠ 0
def rightAxes (B : ℝ) := (rightPairs B).filter fun p => p.1 = 0 ∨ p.2 = 0

def rightNoAxes (S : Finset ℕ) (w : ℕ → ℂ) (χ ψ ζ : ℝ → ℂ)
    (ξ J B θ φ : ℝ) (α : ℤ) (j L R : ℕ) :=
  mergeFreq S w (fun f => rightCoeffOn (rightInterior B) χ ψ ζ ξ J B θ φ α j f L R)

def rightOnlyAxes (S : Finset ℕ) (w : ℕ → ℂ) (χ ψ ζ : ℝ → ℂ)
    (ξ J B θ φ : ℝ) (α : ℤ) (j L R : ℕ) :=
  mergeFreq S w (fun f => rightCoeffOn (rightAxes B) χ ψ ζ ξ J B θ φ α j f L R)

variable (S : Finset ℕ) (w : ℕ → ℂ) (χ ψ ζ : ℝ → ℂ)
    (ξ J B θ φ : ℝ) (α : ℤ) (j L R : ℕ)

theorem rightNoAxes_eq :
    rightNoAxes S w χ ψ ζ ξ J B θ φ α j L R =
    rightMerge S w χ ψ ζ ξ J B θ φ α j L R -
      rightOnlyAxes S w χ ψ ζ ξ J B θ φ α j L R := by
  funext n
  have he : rightPairs B = rightInterior B ∪ rightAxes B := by
    ext p
    simp only [rightInterior,rightAxes,mem_filter,mem_union]
    tauto
  have hd : Disjoint (rightInterior B) (rightAxes B) := by
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨h,h'⟩ := (mem_filter.mp hp).2
    exact ((mem_filter.mp hq).2).elim h h'
  simp only [rightNoAxes,rightMerge,rightOnlyAxes,mergeFreq,Pi.sub_apply,←sum_sub_distrib]
  apply sum_congr rfl
  intro f _
  simp only [rightCoeffOn,rightCoeff,foldCoeff,he,sum_union hd,mul_add,add_sub_cancel_right]

theorem upC_rightNoAxes :
    upC (rightNoAxes S w χ ψ ζ ξ J B θ φ α 0 L R) j =
      rightNoAxes S w χ ψ ζ ξ J B θ φ α j L R := by
  funext n
  simp only [upC,rightNoAxes,mergeFreq,rightCoeffOn,foldCoeff,pow_zero,Nat.div_one]

theorem upC_rightOnlyAxes :
    upC (rightOnlyAxes S w χ ψ ζ ξ J B θ φ α 0 L R) j =
      rightOnlyAxes S w χ ψ ζ ξ J B θ φ α j L R := by
  funext n
  simp only [upC,rightOnlyAxes,mergeFreq,rightCoeffOn,foldCoeff,pow_zero,Nat.div_one]

theorem upC_rightMerge :
    upC (rightMerge S w χ ψ ζ ξ J B θ φ α 0 L R) j =
      rightMerge S w χ ψ ζ ξ J B θ φ α j L R :=
  upC_right _ _ _ _ _ _ _ _ _ _ _ _ _ _

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R16SeedShort

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal
noncomputable section

variable {P : Finset (ℤ × ℤ)} {B X D F : ℝ} {L R τ : ℕ} {α : ℤ}
    {S : Finset ℕ} {w : ℕ → ℂ} {χ ψ ζ : ℝ → ℂ} {A E E' : ℝ}

theorem right_active_mono (P : Finset (ℤ × ℤ)) (α : ℤ) (L R : ℕ)
    {x y : ℝ} (hxy : x ≤ y) : rightActive P α L R x ⊆ rightActive P α L R y := by
  intro p hp
  obtain ⟨h,h₁,h₂⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨h,h₁,h₂.trans (by linarith)⟩

theorem right_energy_uniform (hp : P ⊆ rightPairs B) (hD : 0 < D) (hB : max 1 D ≤ B)
    (hX : 0 < X) (hL : X ≤ (L:ℝ)) (hF : 0 < F)
    (hS : ∀ f ∈ S, F ≤ (f:ℝ) ∧ (f:ℝ) ≤ 2*F)
    (hw : ∀ f ∈ S, ‖w f‖ ≤ 1) (ha : |α|=1)
    (ht : ∀ n : ℕ, 0 < n → (n:ℝ) ≤ 2*(F*(X*D)) → n.divisors.card ≤ τ)
    (hχ : ∀ x, ‖χ x‖ ≤ A) (hψ : ∀ x, ‖ψ x‖ ≤ E) (hζ : ∀ x, ‖ζ x‖ ≤ E')
    (ξ θ φ : ℝ) (j R : ℕ) :
    coeffSq (leftFreq j (F*(X*D)))
      (mergeFreq S w (fun f => rightCoeffOn P χ ψ ζ ξ (F*(X*D)) B θ φ α j f L R)) ≤
      30*(A*E*E')^2*F*B*(max 1 D)*(1+4*B*(L.gcd R)/X)*τ := by
  have hB' := hD.trans_le ((le_max_right _ _).trans hB)
  have hα : α ≠ 0 := by intro h;rw [h,abs_zero] at ha;norm_num at ha
  refine (right_energy_active hp hB'.le hD hX hL hF hS hw hα ht hχ hψ hζ ξ θ φ j R).trans ?_
  have hi := right_active_mono P α L R (mul_le_mul_of_nonneg_left (le_max_right 1 D) hX.le)
  have h := (Nat.cast_le.mpr (card_le_card hi)).trans
    (right_active_card hp (le_max_left 1 D) hB hX hL ha R)
  calc
    _ ≤ 2*(A*E*E')^2*F*(15*B*max 1 D)*(1+4*B*(L.gcd R)/X)*τ := by gcongr
    _ = _ := by ring

theorem right_energy_short (hD : 0 < D) (hD' : D ≤ 1) (hB : 1 ≤ B)
    (hX : 0 < X) (hL : X ≤ (L:ℝ)) (hF : 0 < F)
    (hS : ∀ f ∈ S, F ≤ (f:ℝ) ∧ (f:ℝ) ≤ 2*F)
    (hw : ∀ f ∈ S, ‖w f‖ ≤ 1) (ha : |α|=1)
    (ht : ∀ n : ℕ, 0 < n → (n:ℝ) ≤ 2*(F*(X*D)) → n.divisors.card ≤ τ)
    (hχ : ∀ x, ‖χ x‖ ≤ A) (hψ : ∀ x, ‖ψ x‖ ≤ E) (hζ : ∀ x, ‖ζ x‖ ≤ E')
    (ξ θ φ : ℝ) (j R : ℕ) :
    coeffSq (leftFreq j (F*(X*D)))
      (rightNoAxes S w χ ψ ζ ξ (F*(X*D)) B θ φ α j L R) ≤
      30*(A*E*E')^2*F*B*(1+4*B*(L.gcd R)/X)*τ := by
  refine (right_energy_uniform (P:=rightInterior B) (filter_subset _ _) hD
    (max_le hB (hD'.trans hB)) hX hL hF hS hw ha ht hχ hψ hζ ξ θ φ j R).trans_eq ?_
  rw [max_eq_left hD',mul_one]

theorem right_energy_noaxes (hD : 1 ≤ D) (hB : D ≤ B)
    (hX : 0 < X) (hL : X ≤ (L:ℝ)) (hF : 0 < F)
    (hS : ∀ f ∈ S, F ≤ (f:ℝ) ∧ (f:ℝ) ≤ 2*F)
    (hw : ∀ f ∈ S, ‖w f‖ ≤ 1) (ha : |α|=1)
    (ht : ∀ n : ℕ, 0 < n → (n:ℝ) ≤ 2*(F*(X*D)) → n.divisors.card ≤ τ)
    (hχ : ∀ x, ‖χ x‖ ≤ A) (hψ : ∀ x, ‖ψ x‖ ≤ E) (hζ : ∀ x, ‖ζ x‖ ≤ E')
    (ξ θ φ : ℝ) (j R : ℕ) :
    coeffSq (leftFreq j (F*(X*D)))
      (rightNoAxes S w χ ψ ζ ξ (F*(X*D)) B θ φ α j L R) ≤
      30*(A*E*E')^2*F*B*D*(1+4*B*(L.gcd R)/X)*τ := by
  refine (right_energy_uniform (P:=rightInterior B) (filter_subset _ _) (zero_lt_one.trans_le hD)
    (max_le (hD.trans hB) hB) hX hL hF hS hw ha ht hχ hψ hζ ξ θ φ j R).trans_eq ?_
  rw [max_eq_right hD]

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R16SeedAxesCount

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.R15
noncomputable section

variable {B X D F : ℝ} {L R τ : ℕ} {α : ℤ} {S : Finset ℕ}

theorem right_active_axes (hB : 1 ≤ B) (α : ℤ) (L R : ℕ) (V : ℝ) :
    ((rightActive (rightAxes B) α L R V).card:ℝ) ≤ 10*B := by
  let I := Icc (-⌈2*B⌉) ⌈2*B⌉
  let J := Icc (-⌊2*B⌋) ⌊2*B⌋
  let O : Finset ℤ := {0}
  have hi : 0 ≤ ⌈2*B⌉ := Int.ceil_nonneg (by linarith)
  have hj : 0 ≤ ⌊2*B⌋ := Int.floor_nonneg.mpr (by linarith)
  have h : rightActive (rightAxes B) α L R V ⊆ (I.erase 0 ×ˢ O) ∪ (O ×ˢ J.erase 0) := by
    intro p hp
    obtain ⟨hp,h₁,_⟩ := mem_filter.mp hp
    obtain ⟨hp,h₂⟩ := mem_filter.mp hp
    obtain ⟨hI,hJ⟩ := mem_product.mp hp
    rcases h₂ with he|he
    · have hn : p.2 ≠ 0 := by intro he';simp [he,he'] at h₁
      exact mem_union.mpr (Or.inr (mem_product.mpr ⟨mem_singleton.mpr he,mem_erase.mpr ⟨hn,hJ⟩⟩))
    have hn : p.1 ≠ 0 := by intro he';simp [he,he'] at h₁
    exact mem_union.mpr (Or.inl (mem_product.mpr ⟨mem_erase.mpr ⟨hn,hI⟩,mem_singleton.mpr he⟩))
  have hi' : 0 ∈ I := mem_Icc.mpr ⟨neg_nonpos.mpr hi,hi⟩
  have hj' : 0 ∈ J := mem_Icc.mpr ⟨neg_nonpos.mpr hj,hj⟩
  have hi₁ : ((I.erase 0).card:ℝ) = 2*(⌈2*B⌉:ℝ) := by
    have hc : (((I.erase 0).card:ℤ)) = 2*⌈2*B⌉ := by
      rw [card_erase_of_mem hi']
      unfold I
      rw [Int.card_Icc]
      omega
    exact_mod_cast hc
  have hj₁ : ((J.erase 0).card:ℝ) = 2*(⌊2*B⌋:ℝ) := by
    have hc : (((J.erase 0).card:ℤ)) = 2*⌊2*B⌋ := by
      rw [card_erase_of_mem hj']
      unfold J
      rw [Int.card_Icc]
      omega
    exact_mod_cast hc
  have hc := (card_le_card h).trans (card_union_le _ _)
  simp only [card_product,O,card_singleton,mul_one,one_mul] at hc
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_add,hi₁,hj₁]
  linarith [Int.floor_le (2*B),Int.ceil_lt_add_one (2*B)]

theorem right_fiber_axes (B : ℝ) (ha : α ≠ 0) (hL : 0 < L) (hR : 0 < R)
    {f : ℕ} (hf : 0 < f) (n : ℕ) :
    (rightFiber (rightAxes B) α f L R n).card ≤ 2 := by
  let I := rightFiber (rightAxes B) α f L R n
  have h : I.card ≤ (univ : Finset Bool).card := by
    apply card_le_card_of_injOn (fun p : ℤ × ℤ => decide (p.1=0))
    · exact fun _ _ => mem_univ _
    intro p hp q hq he
    have hm := ((mem_filter.mp hp).2).trans (mem_filter.mp hq).2.symm
    unfold rightMode at hm
    have hm' := mul_left_cancel₀ (show (f:ℤ)*α ≠ 0 by positivity) hm
    have hp' := (mem_filter.mp (mem_filter.mp hp).1).2
    have hq' := (mem_filter.mp (mem_filter.mp hq).1).2
    by_cases h : p.1=0
    · have h' : q.1=0 := by simpa [h] using he
      rw [h,h'] at hm'
      exact Prod.ext (h.trans h'.symm) (mul_left_cancel₀ (by positivity : (R:ℤ)≠0) (by linarith))
    have h' : q.1≠0 := by simpa [h] using he
    have h₁ := hp'.resolve_left h
    have h₂ := hq'.resolve_left h'
    rw [h₁,h₂] at hm'
    exact Prod.ext (mul_left_cancel₀ (by positivity : (L:ℤ)≠0) (by linarith)) (h₁.trans h₂.symm)
  exact h.trans_eq (by simp)

theorem right_fiber_total_axes (B : ℝ) (hL : 0 < L) (hR : 0 < R)
    (hF : 0 < F) (hS : ∀ f ∈ S, F ≤ (f:ℝ) ∧ (f:ℝ) ≤ 2*F)
    (ha : α ≠ 0) {n : ℕ} (hn : 0 < n) (ht : n.divisors.card ≤ τ) :
    ∑ f ∈ S, ((rightFiber (rightAxes B) α f L R n).card:ℝ) ≤ (τ:ℝ)*2 := by
  let I := S.filter fun f => f ∣ n
  have hi : I ⊆ n.divisors := fun f hf => Nat.mem_divisors.mpr ⟨(mem_filter.mp hf).2,hn.ne'⟩
  have he : ∑ f ∈ S, ((rightFiber (rightAxes B) α f L R n).card:ℝ) =
      ∑ f ∈ I, ((rightFiber (rightAxes B) α f L R n).card:ℝ) := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro f hf h
    have hz : rightFiber (rightAxes B) α f L R n = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      apply h
      refine mem_filter.mpr ⟨hf,?_⟩
      apply Int.natCast_dvd_natCast.mp
      rw [←(mem_filter.mp hp).2,rightMode,mul_assoc]
      exact dvd_mul_right _ _
    simp [hz]
  rw [he]
  refine (sum_le_card_nsmul _ _ (2:ℝ) ?_).trans ?_
  · intro f hf
    have hf' := Nat.cast_pos.mp (hF.trans_le (hS _ (mem_filter.mp hf).1).1)
    exact_mod_cast right_fiber_axes B ha hL hR hf' n
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card hi).trans ht)) (by norm_num)

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R16SeedAxesEnergy

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.R15
open BilateralLocal BilateralLocal.Petersson.Window
noncomputable section

variable {B X D F : ℝ} {L R τ : ℕ} {α : ℤ}
    {S : Finset ℕ} {w : ℕ → ℂ} {χ ψ ζ : ℝ → ℂ} {A E E' : ℝ}

theorem right_energy_axes (hD : 0 < D) (hB : 1 ≤ B)
    (hX : 0 < X) (hL : 0 < L) (hR : 0 < R) (hF : 0 < F)
    (hS : ∀ f ∈ S, F ≤ (f:ℝ) ∧ (f:ℝ) ≤ 2*F)
    (hw : ∀ f ∈ S, ‖w f‖ ≤ 1) (ha : |α| = 1)
    (ht : ∀ n : ℕ, 0 < n → (n:ℝ) ≤ 2*(F*(X*D)) → n.divisors.card ≤ τ)
    (hχ : ∀ x, ‖χ x‖ ≤ A) (hψ : ∀ x, ‖ψ x‖ ≤ E) (hζ : ∀ x, ‖ζ x‖ ≤ E')
    (ξ θ φ : ℝ) (j : ℕ) :
    coeffSq (leftFreq j (F*(X*D)))
      (rightOnlyAxes S w χ ψ ζ ξ (F*(X*D)) B θ φ α j L R) ≤
      40*(A*E*E')^2*F*B*τ := by
  let J := F*(X*D)
  let H (n : ℕ) := ∑ f ∈ S, ((rightFiber (rightAxes B) α f L R n).card:ℝ)
  let K := (τ:ℝ)*2
  have hk : 0 ≤ K := by unfold K; positivity
  have hJ : 0 < J := by unfold J; positivity
  have hα : α ≠ 0 := by intro h;rw [h,abs_zero] at ha;norm_num at ha
  rw [coeffSq,leftFreq,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left
    (by positivity : 0 < (2:ℕ)^j) h)]
  refine le_trans (b:=(A*E*E')^2*K * ∑ n ∈ leftBand J,H n) ?_ ?_
  · rw [mul_sum]
    apply sum_le_sum
    intro n hn
    obtain ⟨h₁,h₂⟩ := (mem_leftBand hJ).mp hn
    have hn' : 0 < n := Nat.cast_pos.mp (show 0 < (n:ℝ) by linarith)
    have h : H n ≤ K := right_fiber_total_axes B hL hR hF hS hα hn' (ht n hn' h₂)
    have h₀ : 0 ≤ H n := by unfold H; positivity
    refine (pow_le_pow_left₀ (norm_nonneg _)
      (right_merged_norm hw hχ hψ hζ (rightAxes B) ξ J B θ φ α j L R n) 2).trans ?_
    rw [mul_pow,sq (H n),←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (sq_nonneg _)) h₀
  have hh := (right_fiber_average (rightAxes B) hF hS hX hD α L R).trans
    (mul_le_mul_of_nonneg_left (right_active_axes hB α L R (X*D)) (by positivity))
  refine (mul_le_mul_of_nonneg_left hh (mul_nonneg (sq_nonneg (A*E*E')) hk)).trans_eq ?_
  unfold K
  ring

theorem rightNoAxes_mul (S : Finset ℕ) (w : ℕ → ℂ) (χ ψ ζ : ℝ → ℂ)
    (ξ J B θ φ : ℝ) (α : ℤ) (j L R n : ℕ) :
    rightNoAxes S w χ ψ ζ ξ J B θ φ α j L R (2^j*n) =
      χ (n/J) * spectralPhase ξ (Real.log (n/J)) *
      ∑ f ∈ S, w f * ∑ p ∈ rightInterior B,
        if rightMode α f L R p = (n:ℤ) then rightWeight ψ ζ B θ φ p else 0 := by
  simp only [rightNoAxes,mergeFreq,rightCoeffOn,foldCoeff_mul]
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

end
end Goldbach.Dyadic2k.HighModulus.R15
end

/- Source module R16Phase

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

open BilateralLocal.Petersson
open scoped ComplexConjugate
def r16Slope (d : ℕ) (M x : ℝ) (t : ℤ) (r : ℕ × ℕ) :=
  -((t:ℝ)*M/((d:ℝ)*r.1*r.2))*x

def r16Row (R : ℝ) (c : ℕ × ℕ → ℂ) (r : ℕ × ℕ) :=
  c r * ((R / ((r.1:ℝ)*r.2) : ℝ) : ℂ)

theorem r16_xi (d : ℕ) (M R : ℝ) (c : ℕ × ℕ → ℂ) (x : ℝ) (B : ℕ)
    {t : ℤ} (ht : t = 1 ∨ t = -1) (j : ℤ) (r : ℕ × ℕ) :
    r16Xi d M R c x B (t*j) r =
    r16Row R c r * (cuspPhase j (r16Slope d M x t r) * r16Cut (j/B)) := by
  have hw : r16W B (t*j) = r16Cut (j/B) := by
    rcases ht with rfl|rfl <;> simp [r16W,neg_div,r16_cut_neg]
  rw [r16Xi,hw,r5Xi,r16Row]
  have he : crossCuspExp (-(((t*j:ℤ):ℝ)*M/((d:ℝ)*r.1*r.2))*x) =
      cuspPhase j (r16Slope d M x t r) := by
    unfold crossCuspExp cuspPhase r16Slope
    push_cast
    congr 1
    ring
  rw [he];ring

theorem r16_pair_weight (d : ℕ) (M R : ℝ) (c : ℕ × ℕ → ℂ) (x : ℝ) (B : ℕ)
    {t : ℤ} (ht : t = 1 ∨ t = -1) (i j : ℤ) (r s : ℕ × ℕ) :
    r16Xi d M R c x B (t*i) r * conj (r16Xi d M R c x B (t*j) s) =
    r16Row R c r * conj (r16Row R c s) *
      R15.rightWeight r16Cut r16Cut B (r16Slope d M x t r) (-(r16Slope d M x t s)) (i,j) := by
  have he (z : ℝ) : conj (cuspPhase j z) = cuspPhase j (-z) := by
    unfold cuspPhase
    rw [←Complex.exp_conj]
    congr 1
    simp only [map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I,map_intCast,Complex.ofReal_neg]
    ring
  have hc (v : ℝ) : conj (r16Cut v) = r16Cut v := r16_cut_real v
  rw [r16_xi d M R c x B ht,r16_xi d M R c x B ht,map_mul,map_mul,he,hc]
  simp only [R15.rightWeight]
  ring

theorem r16_slope_bound {H M N Q D R B d e : ℕ} [R6Large H] {x : R6Axis} {s : Bool}
    (h : R6Fit H M N Q D R s x) (hb : R6Up H B x.b) (hd : d ∈ r4Ds H D)
    {t : ℤ} (ht : t = 1 ∨ t = -1) {r : ℕ × ℕ} (hr : r ∈ r5PhysP s H R e)
    {y : ℝ} (hy : y ∈ r5Window ((Q:ℝ)*r5WSize s R) ((H:ℝ)/((M:ℝ)*N))) :
    (B:ℝ)*|r16Slope d M y t r| ≤ (H:ℝ)^(13*r6η) := by
  have hD : (H:ℝ)^x.d ≤ d :=
    h.d.le.trans (Nat.cast_le.mpr (mem_Ico.mp (mem_filter.mp (mem_filter.mp hd).1).1).1)
  have hR : (H:ℝ)^(x.r+x.t) ≤ (r.1:ℝ)*r.2 :=
    (r6_lower_mul h.r.le h.t.le).trans (by exact_mod_cast (r5_physP_bounds hr).1)
  have h₆ := h.mu.over (r6_lower_mul hD hR)
  have hH : R6Up H H 1 := ⟨by positivity,by simp⟩
  have hY := (hH.over (r6_lower_mul h.ml h.n.le)).raise (b := r6ι) (by linarith)
  have h₇ := (r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 5) (by norm_num)).plus
    ((r6_cst (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times hY) (by linarith [r6_ιpos]) le_rfl
  have h₈ := (h₇.over (r6_lower_mul h.q.le h.w.le)).of_le (abs_nonneg y) (abs_le.mpr hy)
  have h₉ := (hb.times (h₆.times h₈)).raise (b := 13*r6η) (by
    have hu : x.u ≤ 11*r6η := by rcases x.cut with ⟨_,_,_,_,hu⟩|⟨_,_,_,_,hu⟩ <;> unfold r6η at * <;> linarith
    unfold R6Axis.b r6ι r6η
    unfold r6η at hu
    linarith [x.wt])
  have ht' : |(t:ℝ)| = 1 := by rcases ht with rfl|rfl <;> norm_num
  rw [r16Slope,abs_mul,abs_neg,abs_div,abs_mul,ht',one_mul,abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ (d:ℝ)*r.1*r.2),mul_assoc (d:ℝ)]
  exact h₉.le

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R17Collect

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open scoped ComplexConjugate FourierTransform SchwartzMap
open R15

theorem r17_collect (B : ℕ) (F : Finset ℕ) (P : Finset (ℕ × ℕ))
    {s : ℤ} (hs : s = 1 ∨ s = -1) (hp : ∀ r ∈ P, 0 < r.2)
    (ξ : ℤ → ℕ × ℕ → ℂ) (b : ℕ × ℕ × ℕ → ℂ) :
    (∑ j ∈ r3J B F P s, r3β B F P s ξ j * b j) =
      ∑ r ∈ r3PhysicalModulusRows F P, ∑ p ∈ r.signedPairs B s,
        r3Weight ξ (r.index (r.magnitude p)) p * b ((r.index (r.magnitude p)).output 1) := by
  let R := r3PhysicalModulusRows F P
  let S := dispersionIndices R B s
  let W (i : DispersionIndex) := ∑ p ∈ dispersionFrequencyPairs B (i.r₁*i.r₂) (i.r₁'*i.r₂')
      (s * (i.r₂.gcd i.r₂' : ℤ) * i.k), r3Weight ξ i p
  have hr : ∀ r ∈ R, 0 < r.r₂ := fun r h => hp _ (mem_r3PhysicalModulusRows.mp h).2.1
  symm
  refine (sum_dispersionRows_eq_sum_indices R B hs hr (fun i p => r3Weight ξ i p * b (i.output 1))).trans ?_
  calc
    _ = ∑ i ∈ S, W i * b (i.output 1) := sum_congr rfl fun i _ => (sum_mul ..).symm
    _ = ∑ j ∈ S.image (DispersionIndex.output 1),
        ∑ i ∈ S.filter (fun i => i.output 1 = j), W i * b (i.output 1) :=
      (sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem _ hi) _).symm
    _ = _ := by
      apply sum_congr rfl
      intro j _
      change _ = (∑ i ∈ S.filter (fun i => i.output 1 = j), W i) * b j
      rw [sum_mul]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R17Window

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open scoped ComplexConjugate FourierTransform SchwartzMap
open R15

open BilateralLocal.Petersson
open scoped ContDiff

def r17Window (u : ℝ) := r16Cut (64*u)

theorem r17_window : ∃ C : ℝ, 1 ≤ C ∧ SeedBump 2 r17Window C := by
  refine seed_bump_of_compact ?_ ?_ 2
  · have h : ContDiff ℝ ∞ r16Cut :=
      r16_ramp.mul (r16_ramp.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => -x)))
    exact h.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => 64*x))
  intro x hx
  unfold r17Window
  apply r16_cut_high
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<64)]
  linarith

theorem r17_inside {B : ℕ} (p : ℤ × ℤ) :
    p ∈ rightInterior B ↔ p.1 ∈ Icc (-(↑(2*B:ℕ):ℤ)) (2*B:ℕ) ∧
      p.2 ∈ Icc (-(↑(2*B:ℕ):ℤ)) (2*B:ℕ) ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  rw [rightInterior,rightPairs,show 2*(B:ℝ) = (↑(2*B:ℕ):ℝ) by push_cast;rfl,
    Int.floor_natCast,Int.ceil_natCast,mem_filter,mem_product,and_assoc]

theorem r17_small {B : ℕ} (hb : 0 < B) {m : ℤ} (h : r16Cut (m/B) ≠ 0) :
    m ∈ Icc (-(↑(2*B:ℕ):ℤ)) (2*B:ℕ) := by
  have hh := le_of_not_gt (mt (r16_cut_high _) h)
  rw [abs_div,abs_of_pos (Nat.cast_pos.mpr hb : (0:ℝ) < B),div_le_iff₀ (Nat.cast_pos.mpr hb : (0:ℝ) < B)] at hh
  exact mem_Icc.mpr (abs_le.mp (by exact_mod_cast hh : |m| ≤ (↑(2*B:ℕ):ℤ)))

theorem r17_inside_mono (B : ℕ) : rightInterior B ⊆ rightInterior (64*B) := by
  intro p hp
  have he : 64*(B:ℝ) = (↑(64*B:ℕ):ℝ) := by push_cast;rfl
  rw [he,r17_inside]
  rw [r17_inside] at hp
  simp only [mem_Icc,Nat.cast_mul,Nat.cast_ofNat] at hp ⊢
  omega

theorem r17_weight (B : ℕ) (θ φ : ℝ) (p : ℤ × ℤ) :
    conj (rightWeight r17Window r17Window (64*B) (-θ) (-φ) p) =
      rightWeight r16Cut r16Cut B θ φ p := by
  have he (m : ℤ) (z : ℝ) : conj (cuspPhase m (-z)) = cuspPhase m z := by
    unfold cuspPhase
    rw [←Complex.exp_conj]
    congr 1
    simp only [map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I,map_intCast,map_neg,Complex.ofReal_neg]
    ring
  have hu (x : ℝ) : conj (r17Window (x/(64*B))) = r16Cut (x/B) := by
    rw [r17Window,show 64 * (x / (64*B)) = x/B by rw [div_mul_eq_div_div,←mul_div_assoc,mul_div_cancel₀ _ (by norm_num : (64:ℝ) ≠ 0)]]
    exact r16_cut_real _
  simp only [rightWeight,map_mul,he,hu]

def r17Vector (B : ℕ) (S : Finset ℕ) (α : ℤ) (L R : ℕ) (θ φ V : ℝ) :=
  rightNoAxes S (fun _ => 1) r16Band r17Window r17Window 0 V (64*B) (-θ) (-φ) α 0 L R

theorem r17_vector {B : ℕ} (hb : 0 < B) (S : Finset ℕ) (α : ℤ) (L R : ℕ) (θ φ V : ℝ) (n : ℕ) :
    conj (r17Vector B S α L R θ φ V n) = r16Band (n/V) *
      ∑ f ∈ S, ∑ p ∈ rightInterior B,
        if rightMode α f L R p = (n:ℤ) then rightWeight r16Cut r16Cut B θ φ p else 0 := by
  have hb' (x : ℝ) : conj (r16Band x) = r16Band x := by simp [r16Band,r16Ramp]
  have hz : ∀ x, Window.spectralPhase 0 x = 1 := by simp [Window.spectralPhase]
  have he := rightNoAxes_mul S (fun _ => 1) r16Band r17Window r17Window 0 V (64*B) (-θ) (-φ) α 0 L R n
  simp only [pow_zero,one_mul,hz,mul_one] at he
  unfold r17Vector
  rw [he]
  simp only [map_mul,hb',map_sum,apply_ite (starRingEnd ℂ),dyadicClosureGlobalMapZero,r17_weight]
  apply congrArg (r16Band (n/V) * ·)
  refine sum_congr rfl fun f hf => (sum_subset (r17_inside_mono B) ?_).symm
  intro p hp h
  split
  · by_contra hw
    unfold rightWeight at hw
    obtain ⟨hw',h₂⟩ := mul_ne_zero_iff.mp hw
    have h₁ := (mul_ne_zero_iff.mp hw').2
    exact h ((r17_inside p).mpr ⟨r17_small hb h₁,r17_small hb h₂,(mem_filter.mp hp).2⟩)
  rfl

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R17Bands

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open scoped ComplexConjugate FourierTransform SchwartzMap
open R15

def r17Cells (k : ℕ) (T : ℝ) :=
  (range (k+1)).filter fun j => (2:ℝ)^j ≤ 2*T

theorem r17_cell_sum (k : ℕ) (T : ℝ) (v : ℤ) (w : ℂ) (b : ℕ → ℂ)
    (h : 0 < v → (v:ℝ) ≤ T ∧ (v:ℝ) ≤ (2:ℝ)^k) :
    (∑ j ∈ r17Cells k T, ∑ n ∈ leftBand (2^j),
      r16Band (n / (2:ℝ)^j) * ((if v = (n:ℤ) then w else 0) * b n)) =
    if 0 < v then w * b v.natAbs else 0 := by
  by_cases hv : 0 < v
  · rw [ite_eq_left hv]
    have he : (v.natAbs:ℤ) = v := by omega
    have hev : (v.natAbs:ℝ) = v := by rw [←Int.cast_natCast,he]
    have hm : 0 < v.natAbs := Int.natAbs_pos.mpr hv.ne'
    have hk := r16_band_cover hm k (hev.le.trans (h hv).2)
    calc
      _ = ∑ j ∈ range (k+1), r16Band (v.natAbs/(2:ℝ)^j) * (w*b v.natAbs) := by
        rw [r17Cells,sum_filter]
        apply sum_congr rfl
        intro j hj
        by_cases hh : (v.natAbs:ℝ)/(2:ℝ)^j ∈ Set.Icc (1/2:ℝ) 2
        · have h₂ := (le_div_iff₀ (by positivity)).mp hh.1
          have h₃ := (div_le_iff₀ (by positivity)).mp hh.2
          have h₄ : (2:ℝ)^j ≤ 2*T := by linarith [(h hv).1]
          have hi := (mem_leftBand (by positivity : 0 < (2:ℝ)^j)).mpr
            (show (2:ℝ)^j/2 ≤ (v.natAbs:ℝ) ∧ _ from ⟨by linarith,h₃⟩)
          rw [ite_eq_left h₄,sum_eq_single_of_mem v.natAbs hi,ite_eq_left he.symm]
          intro n _ hn
          rw [ite_eq_right (by omega : v ≠ (n:ℤ)),zero_mul,mul_zero]
        rw [r16_band_support _ hh,zero_mul]
        split
        · apply sum_eq_zero
          intro n _
          by_cases hx : v = (n:ℤ)
          · rw [show n = v.natAbs by omega,r16_band_support _ hh,zero_mul]
          rw [ite_eq_right hx,zero_mul,mul_zero]
        rfl
      _ = _ := by rw [←sum_mul,hk,one_mul]
  rw [ite_eq_right hv]
  apply sum_eq_zero
  intro j _
  apply sum_eq_zero
  intro n hn
  have hn' := (mem_leftBand (by positivity : 0 < (2:ℝ)^j)).mp hn
  have hn₀ : 0 < n := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hn'.1)
  rw [ite_eq_right (by omega : v ≠ (n:ℤ)),zero_mul,mul_zero]

theorem r17_cell_expand {B : ℕ} (hb : 0 < B) (S : Finset ℕ) (α : ℤ)
    (L R : ℕ) (θ φ : ℝ) (b : ℕ → ℂ) (k : ℕ) (T : ℝ)
    (h : ∀ f ∈ S, ∀ p ∈ rightInterior B, 0 < rightMode α f L R p →
      (rightMode α f L R p:ℝ) ≤ T ∧ (rightMode α f L R p:ℝ) ≤ (2:ℝ)^k) :
    (∑ j ∈ r17Cells k T, ∑ n ∈ leftBand (2^j), star (r17Vector B S α L R θ φ (2^j) n) * b n) =
    ∑ f ∈ S, ∑ p ∈ rightInterior B,
      if 0 < rightMode α f L R p then
        rightWeight r16Cut r16Cut B θ φ p * b (rightMode α f L R p).natAbs else 0 := by
  have he (j n : ℕ) : star (r17Vector B S α L R θ φ (2^j) n) =
      r16Band (n/(2:ℝ)^j) * ∑ f ∈ S, ∑ p ∈ rightInterior B,
        if rightMode α f L R p = (n:ℤ) then rightWeight r16Cut r16Cut B θ φ p else 0 :=
    r17_vector hb _ _ _ _ _ _ _ _
  simp only [he,mul_sum,sum_mul,mul_assoc]
  simp_rw [sum_comm (s := leftBand _) (t := S)]
  rw [sum_comm]
  refine sum_congr rfl fun f hf => ?_
  simp_rw [sum_comm (s := leftBand _) (t := rightInterior _)]
  rw [sum_comm]
  exact sum_congr rfl fun p hp => r17_cell_sum k T _ _ b (h f hf p hp)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R16Balance

-/
set_option maxHeartbeats 1400000 in
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

namespace R6Axis
def wide (x : R6Axis) := x.r+x.t
def amplify (x : R6Axis) (β f₁ δ : ℝ) :=
  if 0 ≤ δ then x.wide - (β-δ)/2 - 3*f₁/2 else x.wide - f₁ - δ

variable {x : R6Axis} {β f₁ δ γ u ζ : ℝ}

theorem middle_lengths (h : x.middle) :
    x.f+1/100 ≤ x.r ∧ x.b+x.f/2+1/100 ≤ x.wide ∧
    x.b/2+3*x.f/2+1/100 ≤ x.wide ∧ 4*x.wide ≤ 97/100 := by
  have hq := x.q1
  have hr := x.r1
  have hd := x.d1
  have hn := x.nr
  have hx := x.high
  have hi := x.d0
  have hs := h.1
  rcases x.cut with ⟨h,hw,ht,ha,hu⟩|⟨h,hw,ht,ha,hu⟩
  · rw [hbSplit,ite_eq_left h] at hq hr
    simp only [f,b,wide,r6ι,r6η] at *
    rcases hs with h'|h' <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · rw [hbSplit,ite_eq_right (not_lt.mpr h)] at hq hr
    simp only [f,b,wide,r6ι,r6η] at *
    rcases hs with h'|h' <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem available (h : x.middle) (hβ : β ≤ x.b+10*r6ι)
    (hf : 0 ≤ f₁) (hf' : f₁ ≤ x.f) (hδ : δ ≤ β)
    (hg : 0 ≤ γ) (hv : 0 ≤ f₁+x.wide-γ+δ) :
    1/200 ≤ x.amplify β f₁ δ ∧
    2*x.wide-γ + x.amplify β f₁ δ ≤ 97/100 ∧
    δ ≤ x.amplify β f₁ δ + f₁ ∧
    x.amplify β f₁ δ + f₁ - x.wide + δ ≤ max 0 δ := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := middle_lengths h
  have h₅ := x.t0
  have h₆ := x.r0
  have h₇ : x.wide = x.r + x.t := rfl
  unfold r6ι at hβ
  unfold amplify
  split
  · rename_i hh
    rw [max_eq_right hh]
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · rename_i hh
    rw [max_eq_left (le_of_not_ge hh)]
    refine ⟨?_,?_,?_,?_⟩ <;> linarith

def price16 (x : R6Axis) (β f₁ δ γ u ζ : ℝ) :=
  x.n+x.r-x.a + 2*x.wide + (u+3*x.a)/2 +
    (1-(2*x.wide-γ)-x.amplify β f₁ δ+(x.y-γ-u)+(x.f-f₁)+(β-δ))/4 +
    (f₁+β+max 0 δ+γ+ζ)/2

theorem paid (x : R6Axis) (hβ₀ : 0 ≤ β) (hβ : β ≤ x.b+10*r6ι)
    (hf : 0 ≤ f₁) (hf' : f₁ ≤ x.f) (hδ : δ ≤ β) (hg : 0 ≤ γ) (hz : 0 ≤ ζ)
    (hu : u ≤ x.y-γ+10*r6ι) :
    x.price16 β f₁ δ γ u ζ + 7/1000 ≤ x.z-1600*r6ι+γ+ζ := by
  have hq := x.q1
  have hr := x.r1
  have hd := x.d1
  have hn := x.nr
  rcases x.cut with ⟨h,hw,ht,ha,hw'⟩|⟨h,hw,ht,ha,hw'⟩
  · rw [hbSplit,ite_eq_left h] at hq hr
    simp only [price16,amplify,f,b,y,z,wide,r6ι,r6η] at *
    split <;> rename_i hx
    · rw [max_eq_right hx];linarith
    · rw [max_eq_left (le_of_not_ge hx)];linarith
  · rw [hbSplit,ite_eq_right (not_lt.mpr h)] at hq hr
    simp only [price16,amplify,f,b,y,z,wide,r6ι,r6η] at *
    split <;> rename_i hx
    · rw [max_eq_right hx];linarith
    · rw [max_eq_left (le_of_not_ge hx)];linarith

end R6Axis

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R17RowSum

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r17RowG (r r' : ℕ × ℕ) := r.2.gcd r'.2
def r17RowL (r r' : ℕ × ℕ) := r'.1*r'.2 / r17RowG r r'
def r17RowR (r r' : ℕ × ℕ) := r.1*r.2 / r17RowG r r'
def r17RowZ (r r' : ℕ × ℕ) := (r17RowL r r').gcd (r17RowR r r')

variable {P : Finset (ℕ × ℕ)} {H M N Q D R e T k J : ℕ} {s : Bool}
    {x : R6Axis} {r r' : ℕ × ℕ}

theorem r17_row_L_exact (r r' : ℕ × ℕ) : r17RowG r r' * r17RowL r r' = r'.1*r'.2 :=
  Nat.mul_div_cancel' (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _)

theorem r17_row_R_exact (r r' : ℕ × ℕ) : r17RowG r r' * r17RowR r r' = r.1*r.2 :=
  Nat.mul_div_cancel' (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)

theorem r17_row_z_aux (hg : 0 < r17RowG r r')
    (hc : (r.1*r'.1).Coprime (r.2*r'.2)) : r17RowZ r r' = r.1.gcd r'.1 := by
  apply Nat.eq_of_mul_eq_mul_left hg
  rw [r17RowZ,←Nat.gcd_mul_left,r17_row_L_exact,r17_row_R_exact,Nat.gcd_comm,
    dispersion_gcd_product_of_coprime hc,r17RowG,mul_comm]

theorem r17_row_coord (hr : 0 < R) (h : r ∈ r5PhysP s H R e) :
    r.1 ∈ Icc 1 (2*R) ∧ r.2 ∈ Icc 1 (2*r5WSize (!s) R) := by
  obtain ⟨h₁,hu,hv,_⟩ := r5_physP_bounds h
  have h₀ := (Nat.mul_pos hr (r5_wsize_pos (!s) hr)).trans_le h₁
  exact ⟨mem_Icc.mpr ⟨Nat.pos_of_mul_pos_right h₀,hu⟩,
    mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left h₀,hv⟩⟩

theorem r17_row_z (hr : 0 < R) (hp : P ⊆ r5PhysP s H R e)
    (hc : ∀ a ∈ P, ∀ b ∈ P, a.1.Coprime b.2) (h : r ∈ P) (h' : r' ∈ P) :
    r17RowZ r r' = r.1.gcd r'.1 := by
  refine r17_row_z_aux (Nat.gcd_pos_of_pos_left _ (mem_Icc.mp
    (r17_row_coord hr (hp h)).2).1) ?_
  exact ((hc _ h _ h).mul_right (hc _ h _ h')).mul_left ((hc _ h' _ h).mul_right (hc _ h' _ h'))

theorem r17_row_gcd_rect (R T : ℕ) :
    let I := Icc 1 (2*R)
    let J := Icc 1 (2*T)
    (∑ a ∈ I ×ˢ J, ∑ b ∈ I ×ˢ J, (a.1.gcd b.1:ℝ)*(a.2.gcd b.2:ℝ)) ≤
      16*(R:ℝ)^2*T^2*(1+Real.log (2*R))*(1+Real.log (2*T)) := by
  intro I J
  have he :
      (∑ a ∈ I ×ˢ J, ∑ b ∈ I ×ˢ J, (a.1.gcd b.1:ℝ)*(a.2.gcd b.2:ℝ)) =
      (∑ a ∈ I, ∑ b ∈ I, (a.gcd b:ℝ)) * (∑ a ∈ J, ∑ b ∈ J, (a.gcd b:ℝ)) := by
    simp only [sum_product]
    rw [sum_mul]
    apply sum_congr rfl
    intro a _
    rw [sum_comm,sum_mul]
    apply sum_congr rfl
    intro b _
    simp only [mul_sum]
  rw [he]
  have h₁ := sum_gcd_Icc_le_log (2*R)
  have h₂ := sum_gcd_Icc_le_log (2*T)
  have hu : 0 ≤ (∑ a ∈ I, ∑ b ∈ I, (a.gcd b:ℝ)) := by positivity
  refine (mul_le_mul h₁ h₂ (by positivity) (hu.trans h₁)).trans_eq ?_
  push_cast
  ring

theorem r17_row_sum (hr : 0 < R) (hp : P ⊆ r5PhysP s H R e)
    (hc : ∀ a ∈ P, ∀ b ∈ P, a.1.Coprime b.2) :
    let T := r5WSize (!s) R
    (∑ r ∈ P, ∑ r' ∈ P, (r17RowZ r r':ℝ)*r17RowG r r') ≤
      16*(R:ℝ)^2*T^2*(1+Real.log (2*R))*(1+Real.log (2*T)) := by
  intro T
  let U := Icc 1 (2*R) ×ˢ Icc 1 (2*T)
  let f (a b : ℕ × ℕ) := (a.1.gcd b.1:ℝ)*(a.2.gcd b.2:ℝ)
  have hs : P ⊆ U := fun _ h => mem_product.mpr (r17_row_coord hr (hp h))
  have he : ∀ a ∈ P, ∀ b ∈ P, (r17RowZ a b:ℝ)*r17RowG a b = f a b := by
    intro a ha b hb
    rw [r17_row_z hr hp hc ha hb]
    rfl
  refine le_trans (b:=∑ a ∈ P, ∑ b ∈ P,f a b)
    (sum_le_sum (fun a ha => sum_le_sum (fun b hb => (he a ha b hb).le))) ?_
  refine le_trans ?_ (r17_row_gcd_rect R T)
  exact (sum_le_sum (g:=fun a => ∑ b ∈ U,f a b)
    (fun a _ => sum_le_sum_of_subset_of_nonneg hs (fun b _ _ => by unfold f; positivity))).trans
      (sum_le_sum_of_subset_of_nonneg hs (fun a _ _ => by unfold f;positivity))

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R17Linear

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open scoped ComplexConjugate FourierTransform SchwartzMap
open R15

def r17Mod (r r' : ℕ × ℕ) (f : ℕ) : DispersionModulusRow :=
  ⟨f,r.1,r'.1,r.2,r'.2⟩

def r17Freq (r r' : ℕ × ℕ) (p : ℤ × ℤ) :=
  dispersionSignedFrequency r.1 r'.1 r.2 r'.2 p.1 p.2

theorem r17_frequency {r r' : ℕ × ℕ} (hr : 0 < r.2) (p : ℤ × ℤ) :
    r17Freq r r' p = (r17RowL r r':ℤ)*p.1-(r17RowR r r':ℤ)*p.2 := by
  have hp : (r17RowG r r':ℤ) ≠ 0 := by
    exact_mod_cast (Nat.gcd_pos_of_pos_left r'.2 hr).ne'
  apply mul_right_cancel₀ hp
  have h := dispersionSignedFrequency_mul_gcd (r₁:=r.1) (r₁':=r'.1) (r₂:=r.2) (r₂':=r'.2) p.1 p.2
  rw [show r17Freq r r' p * (r17RowG r r':ℤ) = _ from h,←r17_row_R_exact r r',←r17_row_L_exact r r']
  push_cast
  ring

theorem r17_mode {r r' : ℕ × ℕ} (hr : 0 < r.2) (f : ℕ) (s : ℤ) (p : ℤ × ℤ) :
    rightMode s f (r17RowL r r') (r17RowR r r') p = (f:ℤ)*(s*r17Freq r r' p) := by
  rw [r17_frequency hr,rightMode,mul_assoc]

theorem r17_pairs (r r' : ℕ × ℕ) (B f : ℕ) (s : ℤ) :
    (r17Mod r r' f).signedPairs (2*B) s =
      (rightInterior B).filter (fun p => 0 < s*r17Freq r r' p) := by
  rw [rightInterior,rightPairs,show 2*(B:ℝ) = (↑(2*B:ℕ):ℝ) by push_cast;rfl,
    Int.floor_natCast,Int.ceil_natCast]
  rfl

def r17Raw (B : ℕ) (r r' : ℕ × ℕ) (s : ℤ) (ξ : ℤ → ℕ × ℕ → ℂ)
    (b : ℕ → ℂ) (f : ℕ) :=
  ∑ p ∈ (r17Mod r r' f).signedPairs (2*B) s,
    (ξ p.1 r * conj (ξ p.2 r')) * b (f * (r17Freq r r' p).natAbs)

theorem r17_flatten (B : ℕ) (F : Finset ℕ) (P : Finset (ℕ × ℕ))
    {s : ℤ} (hs : s = 1 ∨ s = -1) (hp : ∀ r ∈ P, 0 < r.2)
    (ξ : ℤ → ℕ × ℕ → ℂ) (b : ℕ × ℕ × ℕ → ℂ) :
    (∑ j ∈ r3J (2*B) F P s, r3β (2*B) F P s ξ j * b j) =
      ∑ r ∈ P, ∑ r' ∈ P, ∑ f ∈ F, r17Raw B r r' s ξ
        (fun n => b (n,r.1*r'.1,r.2.lcm r'.2)) f := by
  have hi : Function.Injective (fun a : ℕ × (ℕ × ℕ) × (ℕ × ℕ) => r17Mod a.2.1 a.2.2 a.1) := by
    rintro ⟨f,⟨u,v⟩,⟨a,b⟩⟩ ⟨g,⟨m,n⟩,⟨c,d⟩⟩ he
    simp only [r17Mod,DispersionModulusRow.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := he
    rfl
  unfold r17Mod at hi
  rw [r17_collect _ _ _ hs hp,r3PhysicalModulusRows,sum_image hi.injOn,sum_product]
  simp_rw [sum_product]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r' _ => sum_congr rfl fun f _ => ?_
  simp only [r17Raw,r17Mod,r17Freq,DispersionModulusRow.magnitude,r3Weight,
    DispersionModulusRow.index,DispersionIndex.output,one_mul]

theorem r17_cell_row {B : ℕ} (hb : 0 < B) {S : Finset ℕ} (hS : ∀ f ∈ S, 0 < f)
    {r r' : ℕ × ℕ} (hr : 0 < r.2) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (θ φ : ℝ) (ξ : ℤ → ℕ × ℕ → ℂ) (A : ℂ)
    (hξ : ∀ i j : ℤ, ξ i r * conj (ξ j r') =
      A * rightWeight r16Cut r16Cut B θ φ (i,j)) (b : ℕ → ℂ) (k : ℕ) (T : ℝ)
    (h : ∀ f ∈ S, ∀ p ∈ rightInterior B, 0 < rightMode s f (r17RowL r r') (r17RowR r r') p →
      (rightMode s f (r17RowL r r') (r17RowR r r') p:ℝ) ≤ T ∧
      (rightMode s f (r17RowL r r') (r17RowR r r') p:ℝ) ≤ (2:ℝ)^k) :
    (∑ f ∈ S, r17Raw B r r' s ξ b f) =
      A * ∑ j ∈ r17Cells k T, ∑ n ∈ leftBand (2^j),
        star (r17Vector B S s (r17RowL r r') (r17RowR r r') θ φ (2^j) n) * b n := by
  rw [r17_cell_expand hb _ _ _ _ _ _ _ _ _ h,mul_sum]
  refine sum_congr rfl fun f hf => ?_
  have hf' : 0 < (f:ℤ) := by exact_mod_cast hS f hf
  rw [r17Raw,r17_pairs,sum_filter,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  have ht : s.natAbs = 1 := by rcases hs with rfl|rfl <;> decide
  simp only [r17_mode hr,mul_pos_iff_of_pos_left hf',Int.natAbs_mul,Int.natAbs_natCast,
    ht,one_mul,hξ,mul_ite,mul_zero,mul_assoc,Prod.mk.eta]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R17Slices

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
open scoped ComplexConjugate FourierTransform SchwartzMap
open R15

def r17Slices (k F : ℕ) := (range (k+1)).filter (fun b => 2^b ≤ F)
def r17Slice (F b : ℕ) := (Icc 1 F).filter (fun f => Nat.log 2 f = b)
def r17Span (b B : ℕ) (X : ℝ) := 32*(2:ℝ)^b*X*B

theorem r17_slices {F k : ℕ} (h : F ≤ 2^k) (w : ℕ → ℂ) :
    (∑ f ∈ Icc 1 F, w f) = ∑ b ∈ r17Slices k F, ∑ f ∈ r17Slice F b, w f := by
  symm
  apply sum_fiberwise_of_maps_to (g := Nat.log 2)
  intro f hf
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hf
  have h₃ := Nat.log_mono_right (b := 2) (h₂.trans h)
  rw [Nat.log_pow (by decide)] at h₃
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h₃),
    (Nat.pow_log_le_self _ (by omega : f ≠ 0)).trans h₂⟩

theorem r17_slice_range {F b f : ℕ} (h : f ∈ r17Slice F b) :
    0 < f ∧ (f:ℝ) ∈ Set.Icc ((2:ℝ)^b) (2*(2:ℝ)^b) := by
  obtain ⟨hf,he⟩ := mem_filter.mp h
  have hp : 0 < f := (mem_Icc.mp hf).1
  rw [← he]
  refine ⟨hp,?_,?_⟩
  · exact_mod_cast Nat.pow_log_le_self 2 hp.ne'
  · have hv := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) f).le
    rw [pow_succ'] at hv
    exact_mod_cast hv

theorem r17_size {H M N Q D R F B : ℕ} {x : R6Axis} [R6Large H]
    {s : Bool} (h : R6Fit H M N Q D R s x) (hm : x.middle)
    (hf : R6Up H F x.f) (hb : R6Up H B x.b) :
    64*(F:ℝ)*((R:ℝ)*r5WSize (!s) R)*B ≤ H := by
  have hr := (r6_from_eq h.r).times (r6_from_eq h.t)
  have hh := (((r6_cst (by norm_num : (0:ℝ) ≤ 64) le_rfl).times hf).times hr).times hb
  obtain ⟨hi,_,_,hu⟩ := R6Axis.middle_lengths hm
  have hz : R6Up H (64*(F:ℝ)*((R:ℝ)*r5WSize (!s) R)*B) 1 := hh.raise (by
    unfold R6Axis.wide at hu
    unfold r6ι
    linarith [x.b2,x.t0])
  simpa only [Real.rpow_one] using hz.le

theorem r17_span_mode {α : ℤ} (hα : α = 1 ∨ α = -1) {B f b F L R : ℕ} {X : ℝ}
    (hf : f ∈ r17Slice F b) (hL : (L:ℝ) ≤ 4*X) (hR : (R:ℝ) ≤ 4*X)
    {p : ℤ × ℤ} (hp : p ∈ rightInterior B) :
    (rightMode α f L R p:ℝ) ≤ r17Span b B X := by
  obtain ⟨hi,hj,_⟩ := (r17_inside p).mp hp
  have hi' : |(p.1:ℝ)| ≤ 2*B := by exact_mod_cast (abs_le.mpr (mem_Icc.mp hi))
  have hj' : |(p.2:ℝ)| ≤ 2*B := by exact_mod_cast (abs_le.mpr (mem_Icc.mp hj))
  have hα' : |(α:ℝ)| = 1 := by rcases hα with rfl|rfl <;> norm_num
  have hx : 0 ≤ X := by linarith [Nat.cast_nonneg (α:=ℝ) L]
  refine (le_abs_self _).trans ?_
  unfold rightMode
  push_cast
  rw [abs_mul,abs_mul,hα',mul_one,Nat.abs_cast]
  calc
    _ ≤ (f:ℝ) * (|(L:ℝ)*p.1| + |(R:ℝ)*p.2|) := by gcongr;exact abs_sub _ _
    _ ≤ 2*(2:ℝ)^b * (4*X*(2*B)+4*X*(2*B)) := by
      rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast]
      gcongr
      exact (r17_slice_range hf).2.2
    _ = _ := by unfold r17Span;ring

end
end Goldbach.Dyadic2k.HighModulus
end

