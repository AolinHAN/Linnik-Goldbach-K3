import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part054
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSrcArtinExc
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSrcHBSpectral

/- Adapted from Goldbach-Proofs (Apache-2.0), HeathBrown1986ArtinThreePrimesPrimitiveRootV2.ArtinBand
by gfhdhytghd, ee556a1fb181d53f86fc05c7c9b04e07a79c3271. Local namespace for this proof. -/

/-!
# A weighted large sieve on a full spectral band

Adapted from logtrusoul’s Dyadic2kLitHighModulusGhClosure.Part041,
Part053 and Part054, revision ff8607e35d06ec684a7780f05b7d294d93a72f90
(Apache-2.0). Only the exceptional discrete spectrum has positive exponent.
The other three contributions are bounded together by the unweighted sieve.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped UpperHalfPlane
open Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson R15Spec

namespace MRArtin.Spectral

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {B : Ω → ℕ → ℂ}
  {S : Finset ℕ} {b : ℕ → ℂ} {D T P V : ℝ}

private theorem sq_integral_split {f g : Ω → ℂ} {M N : ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hM : (∫ i, ‖f i‖^2 ∂μ) ≤ M) (hN : (∫ i, ‖g i‖^2 ∂μ) ≤ N) :
    (∫ i, ‖(f+g) i‖^2 ∂μ) ≤ 2*(M+N) := by
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hj := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hk := (memLp_two_iff_integrable_sq_norm (hf.add hg).aestronglyMeasurable).mp (hf.add hg)
  calc
    _ ≤ ∫ i, 2*(‖f i‖^2+‖g i‖^2) ∂μ := by
      apply integral_mono hk ((hi.add hj).const_mul 2)
      intro i
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f i) (g i)) 2).trans
        (by simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖f i‖-‖g i‖)])
    _ ≤ _ := by
      rw [integral_const_mul,integral_add hi hj]
      exact mul_le_mul_of_nonneg_left (add_le_add hM hN) (by norm_num)

private theorem bound_split {M N : ℝ} (p : ℕ → Prop) [DecidablePred p]
    (hf : Bound μ B (S.filter p) b M) (hg : Bound μ B (S.filter (fun n => ¬ p n)) b N) :
    Bound μ B S b (2*(M+N)) := by
  have he : packet B S b 0 =
      packet B (S.filter p) b 0 + packet B (S.filter (fun n => ¬ p n)) b 0 := by
    funext i
    exact (sum_filter_add_sum_filter_not S p (fun n => b n * B i (2^0*n))).symm
  unfold Bound
  rw [he]
  exact ⟨hf.1.add hg.1,sq_integral_split hf.1 hg.1 hf.2 hg.2⟩

private theorem narrow_bound (h : spectralSieve μ B D T P V) (hD : 0 ≤ D) (hP : 0 < P)
    (hV : 0 < V) (S : Finset ℕ) (b : ℕ → ℂ)
    {U : Finset ℕ} (hu : U ⊆ S) {J : ℝ} (hj : 0 < J) (hv : J ≤ V)
    (hU : ∀ n ∈ U, J < (n:ℝ) ∧ (n:ℝ) ≤ 2*J) :
    Bound μ B U b (D * (T^2 + V/P) * coeffSq S b) := by
  by_cases hl : 1/2 ≤ J
  · obtain ⟨hm,hb⟩ := h J U ⟨hl,hU⟩ b
    have hs : coeffSq U b ≤ coeffSq S b :=
      sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => sq_nonneg _)
    have := coeffSq_nonneg U b
    refine ⟨hm,(hb (hv.trans (le_max_right _ _))).trans ?_⟩
    gcongr
  have hz : U = ∅ := by
    apply eq_empty_of_forall_notMem
    intro n hn
    have hp : 1 ≤ n := by exact_mod_cast hj.trans (hU n hn).1
    have hp' : (1:ℝ) ≤ n := by exact_mod_cast hp
    linarith [(hU n hn).2]
  have := coeffSq_nonneg S b
  have hh : packet B ∅ b 0 = 0 := by funext i; simp [packet]
  rw [hz,Bound,hh]
  exact ⟨MemLp.zero,by simp; positivity⟩

theorem broad_bound (h : spectralSieve μ B D T P V) (hD : 0 ≤ D) (hP : 0 < P)
    (hS : Broad S V) (b : ℕ → ℂ) :
    Bound μ B S b (10 * (D * (T^2 + V/P) * coeffSq S b)) := by
  let M := D * (T^2 + V/P) * coeffSq S b
  have hV := hS.1
  rw [show 10 * (D * (T^2 + V/P) * coeffSq S b) = 2*(M+2*(M+M)) by unfold M; ring]
  apply bound_split (fun n => V < (n:ℝ))
  · refine narrow_bound h hD hP hV S b (filter_subset _ _) hV le_rfl ?_
    intro n hn
    obtain ⟨hm,hv⟩ := mem_filter.mp hn
    exact ⟨hv,(hS.2 n hm).2⟩
  apply bound_split (fun n => V/2 < (n:ℝ))
  · refine narrow_bound h hD hP hV S b ((filter_subset _ _).trans (filter_subset _ _))
      (half_pos hV) (half_le_self hV.le) ?_
    intro n hn
    obtain ⟨hm,hv⟩ := mem_filter.mp hn
    exact ⟨hv,by linarith [(mem_filter.mp hm).2]⟩
  · refine narrow_bound h hD hP hV S b ((filter_subset _ _).trans (filter_subset _ _))
      (show 0 < V/4 by positivity) (by linarith) ?_
    intro n hn
    obtain ⟨hm,hv⟩ := mem_filter.mp hn
    constructor <;> linarith [(hS.2 n (mem_filter.mp hm).1).1]

variable [MeasurableSingletonClass Ω]

private theorem exceptional_paid {ι : Type} [Fintype ι] (ιe : ι → Ω)
    {a : Ω → ℝ} {W E : ℝ} (hW : 0 < W)
    (hE : amplitudeSq (fun i n => ((W ^ a (ιe i) : ℝ) : ℂ) * B (ιe i) n) S b ≤ E) :
    Paid (maassBand ιe) a W (packet B S b 0) E := by
  let B' := fun i n => ((W ^ a i : ℝ) : ℂ) * B i n
  have he : weighted a W (packet B S b 0) =
      fun i => ‖packet B' S b 0 i‖^2 := by
    funext i
    have hp : packet B' S b 0 i = ((W ^ a i : ℝ) : ℂ) * packet B S b 0 i := by
      rw [packet,packet,mul_sum]
      exact sum_congr rfl (fun n _ => by unfold B'; ring)
    rw [weighted,hp,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hW _)]
  rw [Paid,he]
  have h := maassBand_memLp ιe (packet B' S b 0)
  refine ⟨(memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h,?_⟩
  rw [maassBand_quadratic]
  exact hE

theorem paid_of_exc (p : R8Spectrum Ω) (j : ℕ) {W E : ℝ}
    (hW : 0 < W) (h : Bound (p.μd j + p.μc j) B S b D)
    (hE : let _ := p.fE
          amplitudeSq (fun i n => ((W ^ p.a (p.exc i) : ℝ) : ℂ) * B (p.exc i) n) S b ≤ E) :
    Paid (p.μd j + p.μc j) p.a W (packet B S b 0) (D+E) := by
  let _ := p.fH
  let _ := p.fE
  let _ := p.shellFintype j
  let ν := holBand p.hol j + maassBand (fun i : p.shell j => p.ord i) + p.μc j
  let η := if j=0 then maassBand p.exc else 0
  have hd : p.μd j + p.μc j = ν + η := by
    unfold R8Spectrum.μd ν η
    exact add_right_comm _ _ _
  have hz : ∀ᵐ i ∂ν, p.a i = 0 := by
    unfold ν
    rw [ae_add_measure_iff,ae_add_measure_iff]
    refine ⟨⟨?_,?_⟩,?_⟩
    · unfold holBand
      refine ae_finsetSum_measure_iff.mpr (fun k hk =>
        ae_finsetSum_measure_iff.mpr (fun i _ => ?_))
      obtain ⟨hl,_⟩ := mem_Ico.mp hk
      have hp : 0 < (2:ℕ)^(2*j) := by positivity
      rw [ae_dirac_eq]
      exact eventually_pure.mpr (p.holData k (by omega) i).2
    · unfold maassBand
      refine ae_finsetSum_measure_iff.mpr (fun i _ => ?_)
      rw [ae_dirac_eq]
      exact eventually_pure.mpr (p.ordData i).2
    · exact ae_mono (r7_wave_cut_le p.ν p.u j) (p.waveData.mono (fun _ hi => hi.2))
  have he : weighted p.a W (packet B S b 0) =ᵐ[ν] fun i => ‖packet B S b 0 i‖^2 := by
    filter_upwards [hz] with i hi
    simp [weighted,hi]
  rw [hd] at h ⊢
  have hi := (memLp_two_iff_integrable_sq_norm h.1.aestronglyMeasurable).mp h.1
  have hν : ν ≤ ν + η := Measure.le_add_right le_rfl
  apply Paid.add
  · refine ⟨(hi.mono_measure hν).congr he.symm,?_⟩
    rw [integral_congr_ae he]
    exact (integral_mono_measure hν (Eventually.of_forall fun _ => sq_nonneg _) hi).trans h.2
  · unfold η
    split
    · exact exceptional_paid p.exc hW hE
    · have hnn : 0 ≤ E := (sum_nonneg (fun _ _ => sq_nonneg _)).trans hE
      simp [Paid,hnn]

end MRArtin.Spectral
