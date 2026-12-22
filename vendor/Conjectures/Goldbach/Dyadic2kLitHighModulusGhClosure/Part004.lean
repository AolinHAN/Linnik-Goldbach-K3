import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part003


/- Source module R4SpecGeometry

-/
section
open MeasureTheory Finset
open scoped FourierTransform SchwartzMap ContDiff
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

theorem xScale_bessel {r σ : ℕ} (hr : 0 < r) (hs : 0 < σ) (k : ℕ)
    {C U V : ℝ} (hc : 0 < C) (hu : 0 < U) (hv : 0 < V) :
    (xScale r σ k C U V)^2 * bessel (2^k*U*V) (r*σ:ℕ) C r = (4*Real.pi)^2 := by
  unfold xScale bessel
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity),mul_pow,mul_pow,mul_pow,
    Real.sq_sqrt (by positivity),Nat.cast_mul]
  field_simp

theorem scales_reindex (r σ e k : ℕ) (he : 0 < e) (τ : ℤ) (C N U V : ℝ) :
    xScale r (e*σ) k (C/e) U V = xScale r σ k C U V ∧
    dualScale τ e (e*σ) (C/e) N U = dualScale τ e σ C N U := by
  unfold xScale dualScale
  push_cast
  constructor <;> congr 1 <;> field_simp

theorem reindex_evaluation (A G : ℝ → ℂ) (e σ c m : ℕ) (τ : ℤ) (C N : ℝ) :
    A (c/(C/e)) * G (((τ*m:ℤ):ℝ)/(((e*((e*σ)*c):ℕ):ℝ)/N)) =
      A (((e*c:ℕ):ℝ)/C) * G (((τ*m:ℤ):ℝ)/(((e*(σ*(e*c)):ℕ):ℝ)/N)) := by
  rw [div_div_eq_mul_div, mul_comm (c:ℝ),show e*σ*c = σ*(e*c) by ring]
  push_cast
  rfl

 
 
theorem physical_geometric {μ : ℕ → Measure Ω}
    {B B' : Ω → ℕ → ℂ} {t s : Ω → ℝ}
    {D U V C N θ : ℝ} {r σ e : ℕ} (ε τ : ℤ)
    {A G : ℝ → ℂ} (ha : ContDiff ℝ ∞ A) (hg : ContDiff ℝ ∞ G)
    {a₀ b₀ : ℝ} (hmin : 0 < a₀) (hmax : 0 < b₀)
    (hsupp : ∀ x, A x ≠ 0 → a₀ ≤ x ∧ x ≤ b₀)
    (he : 0 < e) (hC : 0 < C) (hN : 0 < N)
    (hB : onRay B t) (hB' : onRay B' t)
    (hL : ∀ j, spectralSieve (μ j) B (2^j * D) (2^(2*j)) (r*σ:ℕ) U)
    (hR : ∀ j, spectralSieve (μ j) B' (2^j * D) (2^(2*j)) (r*σ:ℕ) V)
    (hD : 0 ≤ D) (hP : 0 < (r*σ:ℕ)) (hθ : 0 ≤ θ)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ θ) (ht : ∀ i, |t i| ≤ (2:ℝ)^θ + ((2:ℝ)^θ)⁻¹)
    {S S' : Finset ℕ} (hS : freqBox S U) (hS' : freqBox S' V) (a b : ℕ → ℂ)
    (k : ℕ) (hF : ((r*σ:ℕ):ℝ)^2 ≤ 2^k/4) (hU : U < (2:ℝ)^k) (hV : V < (2:ℝ)^k)
    (K : ℂ → Ω → ℂ) (hK : ∀ ξ j, AEStronglyMeasurable (K ξ) (μ j))
    {W : ℂ → ℝ} (hW : ∀ ξ, 0 ≤ W ξ) (hiW : Integrable W volume)
    (hb : ∀ ξ j, ∀ᵐ i ∂μ j, ‖K ξ i‖ ≤ W ξ / (2^j)^6 *
      (max 1 (bessel (2^k*U*V) (r*σ:ℕ) C r))^(s i))
    (htrace : ∀ ξ, ∀ m ∈ S, ∀ n ∈ S', geom r σ ε (fun t => 𝓕 (profile ha hg (dualScale τ e σ C N U) (xScale r σ k C U V) t) ξ) m (2^k*n) =
       ∫ i, atom B B' (K ξ) m (2^k*n) i ∂Measure.sum μ) :
    ‖∑ m ∈ S, ∑ n ∈ S', a m * star (b n) *
      (∑' c : ℕ, A ((c:ℝ)/C) * G (((τ*m:ℤ):ℝ)/(((e*(σ*c):ℕ):ℝ)/N)) *
        geomTerm r σ c ε (fun _ => 1) m (2^k*n))‖ ≤
      (∫ ξ, W ξ) * coefficientFactor D (r*σ:ℕ) U V (2^k*U*V) r C θ k (k+1) S S' a b := by
  have hr := Nat.pos_of_mul_pos_right hP
  have hσ := Nat.pos_of_mul_pos_left hP
  have hd := xScale_pos hr hσ k hC hS.pos hS'.pos
  have H := schwartz_geometric ε
    (profile ha hg (dualScale τ e σ C N U) (xScale r σ k C U V))
    (by positivity : 0 < Real.exp (-6) / b₀ * xScale r σ k C U V)
    (profile_lower ha hg hmin hmax hd hsupp _) hB hB' hL hR hD hP hθ hs ht hS hS' a b
    k hF hU hV K hK hW hiW hb htrace (leftCoord U) (rightCoord V)
  refine le_trans (le_of_eq (congrArg norm ?_)) H
  refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => ?_
  congr 1
  apply tsum_congr
  intro c
  rw [profile_evaluation ha hg hr hσ he hC hN hS hS' τ k hm hn c]

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal
end

/- Source module R5SpecApply

-/
section
open MeasureTheory Finset
open scoped FourierTransform SchwartzMap ContDiff
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

theorem physical_geometric_discrete {μ μd μc : ℕ → Measure Ω}
    (split : ∀ j, μ j = μd j + μc j)
    {B B' : Ω → ℕ → ℂ} {t s : Ω → ℝ}
    {D U V C N θ : ℝ} {r σ e : ℕ} (ε τ : ℤ)
    {A G : ℝ → ℂ} (ha : ContDiff ℝ ∞ A) (hg : ContDiff ℝ ∞ G)
    {a₀ b₀ : ℝ} (hmin : 0 < a₀) (hmax : 0 < b₀)
    (hsupp : ∀ x, A x ≠ 0 → a₀ ≤ x ∧ x ≤ b₀)
    (he : 0 < e) (hC : 0 < C) (hN : 0 < N)
    (hB : onRay B t) (hB' : onRay B' t)
    {M : ℝ} (hM : 1 ≤ M) (hMU : U ≤ M*(r*σ:ℕ)) (hMV : V ≤ M*(r*σ:ℕ))
    (dL : ∀ j, discreteBand (r*σ) j B (μd j))
    (dR : ∀ j, discreteBand (r*σ) j B' (μd j))
    (hL : ∀ j, spectralSieve (μc j) B (2^j * D) (2^(2*j)) (r*σ:ℕ) U)
    (hR : ∀ j, spectralSieve (μc j) B' (2^j * D) (2^(2*j)) (r*σ:ℕ) V)
    (hD : 0 ≤ D) (hP : 0 < (r*σ:ℕ)) (hθ : 0 ≤ θ)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ θ) (ht : ∀ i, |t i| ≤ (2:ℝ)^θ + ((2:ℝ)^θ)⁻¹)
    {S S' : Finset ℕ} (hS : freqBox S U) (hS' : freqBox S' V) (a b : ℕ → ℂ)
    (k : ℕ) (hF : ((r*σ:ℕ):ℝ)^2 ≤ 2^k/4) (hU : U < (2:ℝ)^k) (hV : V < (2:ℝ)^k)
    (K : ℂ → Ω → ℂ) (hK : ∀ ξ j, AEStronglyMeasurable (K ξ) (μ j))
    {W : ℂ → ℝ} (hW : ∀ ξ, 0 ≤ W ξ) (hiW : Integrable W volume)
    (hb : ∀ ξ j, ∀ᵐ i ∂μ j, ‖K ξ i‖ ≤ W ξ / (2^j)^6 *
      (max 1 (bessel (2^k*U*V) (r*σ:ℕ) C r))^(s i))
    (htrace : ∀ ξ, ∀ m ∈ S, ∀ n ∈ S', geom r σ ε (fun t => 𝓕 (profile ha hg (dualScale τ e σ C N U) (xScale r σ k C U V) t) ξ) m (2^k*n) =
       ∫ i, atom B B' (K ξ) m (2^k*n) i ∂Measure.sum μ) :
    ‖∑ m ∈ S, ∑ n ∈ S', a m * star (b n) *
      (∑' c : ℕ, A ((c:ℝ)/C) * G (((τ*m:ℤ):ℝ)/(((e*(σ*c):ℕ):ℝ)/N)) *
        geomTerm r σ c ε (fun _ => 1) m (2^k*n))‖ ≤
      (∫ ξ, W ξ) * coefficientFactor (discreteCost M + D) (r*σ:ℕ) U V (2^k*U*V) r C θ k (k+1) S S' a b := by

  let : NeZero (r*σ) := ⟨hP.ne'⟩
  have bound {A : Ω → ℕ → ℂ} {X : ℝ} (hX : X ≤ M*(r*σ:ℕ))
      (hd : ∀ j, discreteBand (r*σ) j A (μd j))
      (hc : ∀ j, spectralSieve (μc j) A (2^j * D) (2^(2*j)) (r*σ:ℕ) X)
      (j : ℕ) :
      spectralSieve (μ j) A (2^j * (discreteCost M + D)) (2^(2*j)) (r*σ:ℕ) X := by
    rw [split j,mul_add]
    exact ((hd j).sieve hM hX).add (hc j)
  exact physical_geometric ε τ ha hg hmin hmax hsupp he hC hN hB hB'
    (bound hMU dL hL) (bound hMV dR hR) (add_nonneg (discreteCost_pos hM).le hD)
    hP hθ hs ht hS hS' a b k hF hU hV K hK hW hiW hb htrace

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R6SpecFold

-/
section
open MeasureTheory Finset
open scoped ENNReal UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

def levelMeasure (N : ℕ) : Measure ℍ :=
  volume.restrict (gamma0FundamentalDomain N)

def periodize (N : ℕ) (F : ℍ → ℂ) (z : ℍ) : ℂ :=
  ∑' g : Gamma0Perm N, F (g • z)

theorem periodize_summable (N : ℕ) [NeZero N] {F : ℍ → ℂ} {h : ℝ}
    (hh : 0 < h) (hs : ∀ z ∉ peterssonHighStrip h, F z = 0) (z : ℍ) :
    Summable (fun g : Gamma0Perm N => F (g • z)) := by
  obtain ⟨hfin,_⟩ := peterssonHighStrip_overlap N hh z
  have ht : Set.Finite {g : Gamma0Perm N | g • z ∈ peterssonHighStrip h} := hfin
  refine summable_of_hasFiniteSupport (ht.subset ?_)
  intro g hg
  by_contra hn
  exact hg (hs _ hn)

theorem periodize_point (N : ℕ) [NeZero N] {F : ℍ → ℂ} {h : ℝ}
    (hh : 0 < h) (hs : ∀ z ∉ peterssonHighStrip h, F z = 0) (z : ℍ) :
    ENNReal.ofReal (‖periodize N F z‖^2) ≤
      ENNReal.ofReal (2 + 4 / ((N:ℝ)*h)) *
        ∑' g : Gamma0Perm N, ENNReal.ofReal (‖F (g • z)‖^2) := by
  classical
  let J := {g : Gamma0Perm N | g • z ∈ peterssonHighStrip h}
  obtain ⟨hfin,hcard⟩ := peterssonHighStrip_overlap N hh z
  have hj : J.Finite := hfin
  let s := hj.toFinset
  have hz (g : Gamma0Perm N) (hg : g ∉ s) : F (g • z) = 0 :=
    hs _ (fun h => hg (hj.mem_toFinset.mpr h))
  have hc : (s.card:ℝ) ≤ 2 + 4 / ((N:ℝ)*h) := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact hcard
  rw [periodize,tsum_eq_sum hz,
    tsum_eq_sum (s := s) (fun g hg => by simp [hz g hg]),
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s _) 2).trans ?_
  have hcs := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun g => ‖F (g • z)‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right hc (sum_nonneg fun _ _ => sq_nonneg _))

theorem periodize_mass (N : ℕ) [NeZero N] {F : ℍ → ℂ} {h : ℝ}
    (hh : 0 < h) (hF : Measurable F) (hs : ∀ z ∉ peterssonHighStrip h, F z = 0) :
    (∫⁻ z, ENNReal.ofReal (‖periodize N F z‖^2) ∂levelMeasure N) ≤
      ENNReal.ofReal (2 + 4 / ((N:ℝ)*h)) * ∫⁻ z, ENNReal.ofReal (‖F z‖^2) := by
  refine (lintegral_mono (μ := levelMeasure N) (periodize_point N hh hs)).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    (gamma0_isFundamentalDomain N).lintegral_eq_tsum'' (fun z => ENNReal.ofReal (‖F z‖^2))]
  congr 1
  exact lintegral_tsum fun g => (ENNReal.measurable_ofReal.comp
    (((hF.comp (continuous_const_smul g.val).measurable).norm.pow_const (2:ℕ)))).aemeasurable

theorem periodize_packet (N : ℕ) [NeZero N] {F : ℕ → ℍ → ℂ} {h : ℝ}
    (hh : 0 < h) (S : Finset ℕ)
    (hs : ∀ n ∈ S, ∀ z ∉ peterssonHighStrip h, F n z = 0)
    (a : ℕ → ℂ) (z : ℍ) :
    (∑ n ∈ S, a n * periodize N (F n) z) =
      periodize N (fun w => ∑ n ∈ S, a n * F n w) z := by
  unfold periodize
  rw [Summable.tsum_finsetSum (fun n hn => (periodize_summable N hh (hs n hn) z).mul_left (a n))]
  exact sum_congr rfl fun _ _ => (tsum_mul_left).symm

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R6SpecSeed

-/
section
open MeasureTheory Finset
open scoped UpperHalfPlane ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

open Window

def waveSeed (ε : ℤ) (d U : ℝ) (n : ℕ) (z : ℍ) : ℂ :=
  (Real.sqrt z.im : ℂ) * ordinaryWindowProfile U d (2*Real.pi*n*z.im) *
    cuspPhase (ε*n) z.re

def fullSeed (ε : ℤ) (d U : ℝ) (S : Finset ℕ) (a : ℕ → ℂ) (z : ℍ) : ℂ :=
  ∑ n ∈ S, a n * waveSeed ε d U n z

theorem waveSeed_continuous (ε : ℤ) {d : ℝ} (hd : 0 < d) (U : ℝ) (n : ℕ) :
    Continuous (waveSeed ε d U n) := by
  have h := continuous_ordinaryWindowProfile U hd
  unfold waveSeed cuspPhase
  fun_prop

theorem fullSeed_continuous (ε : ℤ) {d : ℝ} (hd : 0 < d) (U : ℝ)
    (S : Finset ℕ) (a : ℕ → ℂ) : Continuous (fullSeed ε d U S a) :=
  continuous_finsetSum _ (fun i _ => continuous_const.mul (waveSeed_continuous ε hd U i))

private theorem wave_orthogonal (a b : ℂ) (m n : ℤ) :
    (∫ x in Set.Ico (0:ℝ) 1, (a * cuspPhase m x) * conj (b * cuspPhase n x)) =
      if m = n then a * conj b else 0 := by
  have h (x : ℝ) : (a * cuspPhase m x) * conj (b * cuspPhase n x) =
      (a * conj b) * cuspPhase (m-n) x := by
    have h₁ : conj (cuspPhase n x) = cuspPhase (-n) x := by
      rw [cuspPhase,cuspPhase,← Complex.exp_conj]
      congr 1
      simp only [map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I,map_intCast,Int.cast_neg]
      ring
    have h₂ : cuspPhase m x * cuspPhase (-n) x = cuspPhase (m - n) x := by
      simp only [cuspPhase,← Complex.exp_add,Int.cast_sub,Int.cast_neg]
      congr 1
      ring
    rw [map_mul,h₁,← h₂]
    ring
  simp_rw [h]
  rw [integral_const_mul,integral_cuspPhase]
  simp only [sub_eq_zero]
  split <;> simp

theorem wave_parseval (S : Finset ℕ) (a : ℕ → ℂ) (m : ℕ → ℤ) (hm : Function.Injective m) :
    (∫ x in Set.Ico (0:ℝ) 1, ‖∑ n ∈ S, a n * cuspPhase (m n) x‖^2) =
      ∑ n ∈ S, ‖a n‖^2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_sum]
  simp_rw [Complex.sq_norm, ← Complex.mul_conj, map_sum,sum_mul,mul_sum]
  have hInt (n r : ℕ) : IntegrableOn
      (fun x => (a n * cuspPhase (m n) x) * conj (a r * cuspPhase (m r) x))
      (Set.Ico (0:ℝ) 1) :=
    ((show Continuous (fun x => (a n * cuspPhase (m n) x) * conj (a r * cuspPhase (m r) x))
      by unfold cuspPhase; fun_prop).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ico_subset_Icc_self
  rw [integral_finsetSum S (fun n _ => integrable_finsetSum S (fun r _ => hInt n r))]
  apply sum_congr rfl
  intro n hn
  rw [integral_finsetSum S (fun r _ => hInt n r)]
  simp_rw [wave_orthogonal,hm.eq_iff]
  simp [hn]

theorem waveSeed_horizontal {ε : ℤ} (hε : ε ≠ 0) (d U : ℝ)
    (S : Finset ℕ) (a : ℕ → ℂ) {y : ℝ} (hy : 0 < y) :
    (y^2)⁻¹ * (∫ x in Set.Ico (0:ℝ) 1, ‖fullSeed ε d U S a (upperFromCoordinates (x,y))‖^2) ≤
      coeffSq S a / y := by
  let m := fun n : ℕ => ε*n
  have hm : Function.Injective m := fun _ _ h => by exact_mod_cast mul_left_cancel₀ hε h
  let b := fun n : ℕ => a n * ((Real.sqrt y : ℂ) * ordinaryWindowProfile U d (2*Real.pi*n*y))
  have he (x : ℝ) : fullSeed ε d U S a (upperFromCoordinates (x,y)) =
      ∑ n ∈ S, b n * cuspPhase (m n) x := by
    unfold fullSeed waveSeed
    rw [upperFromCoordinates,UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨x,y⟩) hy]
    apply sum_congr rfl
    intro n _
    exact (mul_assoc _ _ _).symm
  simp_rw [he]
  rw [wave_parseval S b m hm,coeffSq,mul_sum,sum_div]
  apply sum_le_sum
  intro n _
  have hb : ‖ordinaryWindowProfile U d (2*Real.pi*n*y)‖ ≤ 1 := by
    unfold ordinaryWindowProfile
    split
    · exact modulatedHat_norm_le U _
    · simp
  unfold b
  rw [norm_mul,norm_mul,mul_pow,mul_pow,Complex.norm_real,Real.norm_of_nonneg
    (Real.sqrt_nonneg _),Real.sq_sqrt hy.le]
  calc
    _ ≤ (y^2)⁻¹ * (‖a n‖^2 * (y * 1^2)) := by gcongr
    _ = _ := by field_simp

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R6SpecMass

-/
section
open MeasureTheory Finset
open scoped UpperHalfPlane ENNReal
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

open Window

def lowHeight (d J : ℝ) := d * Real.exp (-8) / (4*Real.pi*J)
def highHeight (d J : ℝ) := d * Real.exp 8 / (2*Real.pi*J)
def heightLoss := 2 * Real.exp 8 / Real.exp (-8)

def stripSeed (ε : ℤ) (d U : ℝ) (n : ℕ) (z : ℍ) : ℂ :=
  if z.re ∈ Set.Ico (0:ℝ) 1 then waveSeed ε d U n z else 0

theorem waveSeed_support (ε : ℤ) {d : ℝ} (hd : 0 < d) (U : ℝ)
    {J : ℝ} {S : Finset ℕ} (hS : freqBox S J) {n : ℕ} (hn : n ∈ S)
    {z : ℍ} (hz : waveSeed ε d U n z ≠ 0) :
    lowHeight d J ≤ z.im ∧ z.im ≤ highHeight d J := by
  have hJ : 0 < J := by linarith [hS.1]
  have hm := hS.2 n hn
  have hs : 2*Real.pi*n*z.im ∈ Set.Icc (d * Real.exp (-8)) (d * Real.exp 8) := by
    by_contra hp
    exact hz (by simp only [waveSeed,ordinaryWindowProfile_support U hd _ hp,mul_zero,zero_mul])
  have hb := mul_pos Real.pi_pos z.im_pos
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < 4*Real.pi*J)).mpr
    nlinarith [hs.1,mul_le_mul_of_nonneg_right hm.2 hb.le]
  · apply (le_div_iff₀ (by positivity : 0 < 2*Real.pi*J)).mpr
    nlinarith [hs.2,mul_le_mul_of_nonneg_right hm.1.le hb.le]

theorem stripSeed_eq (ε : ℤ) {d : ℝ} (hd : 0 < d) (U : ℝ)
    {J : ℝ} {S : Finset ℕ} (hS : freqBox S J) {n : ℕ} (hn : n ∈ S) (z : ℍ) :
    stripSeed ε d U n z = (peterssonHighStrip (lowHeight d J)).indicator (waveSeed ε d U n) z := by
  by_cases hz : waveSeed ε d U n z = 0
  · simp [stripSeed,hz,Set.indicator]
  have hp := (waveSeed_support ε hd U hS hn hz).1
  simp [stripSeed,Set.indicator,peterssonHighStrip,hp]

theorem stripSeed_support (ε : ℤ) {d : ℝ} (hd : 0 < d) (U : ℝ)
    {J : ℝ} {S : Finset ℕ} (hS : freqBox S J) {n : ℕ} (hn : n ∈ S) :
    ∀ z ∉ peterssonHighStrip (lowHeight d J), stripSeed ε d U n z = 0 :=
  fun z hz => (stripSeed_eq ε hd U hS hn z).trans (Set.indicator_of_notMem hz _)

theorem fullSeed_mass {ε : ℤ} (hε : ε ≠ 0) {d : ℝ} (hd : 0 < d) (U : ℝ)
    {J : ℝ} {S : Finset ℕ} (hS : freqBox S J) (a : ℕ → ℂ) :
    (∫⁻ z in peterssonHighStrip (lowHeight d J), ENNReal.ofReal (‖fullSeed ε d U S a z‖^2)) ≤
      ENNReal.ofReal (heightLoss * coeffSq S a) := by
  have hJ : 0 < J := by linarith [hS.1]
  have hlo : 0 < lowHeight d J := by unfold lowHeight; positivity
  have hhi : 0 < highHeight d J := by unfold highHeight; positivity
  have hQ := coeffSq_nonneg S a
  let C := coeffSq S a / lowHeight d J
  let I := Set.Ioc (0:ℝ) (highHeight d J)
  rw [maass_strip_coordinates hlo (fullSeed_continuous ε hd U S a)]
  calc
    _ ≤ ∫⁻ y in Set.Ioi (lowHeight d J), I.indicator (fun _ => ENNReal.ofReal C) y := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hy
      have hyp : 0 < y := hlo.trans hy
      by_cases h : y ∈ I
      · rw [Set.indicator_of_mem h]
        exact ENNReal.ofReal_le_ofReal ((waveSeed_horizontal hε d U S a hyp).trans
          (div_le_div_of_nonneg_left hQ hlo (le_of_lt hy)))
      rw [Set.indicator_of_notMem h]
      have hz (x : ℝ) : fullSeed ε d U S a (upperFromCoordinates (x,y)) = 0 := by
        apply sum_eq_zero
        intro n hn
        rw [mul_eq_zero]
        right
        by_contra hnz
        have hp := waveSeed_support ε hd U hS hn hnz
        rw [upperFromCoordinates,UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨x,y⟩) hyp] at hp
        exact h ⟨hyp,hp.2⟩
      simp [hz]
    _ ≤ ∫⁻ y, I.indicator (fun _ => ENNReal.ofReal C) y := setLIntegral_le_lintegral _ _
    _ = _ := by
      rw [lintegral_indicator measurableSet_Ioc,setLIntegral_const,Real.volume_Ioc,sub_zero,
        ← ENNReal.ofReal_mul (by unfold C; positivity)]
      congr 1
      unfold C highHeight lowHeight heightLoss
      field_simp
      norm_num

def levelWave (N : ℕ) (ε : ℤ) (d U : ℝ) (n : ℕ) : ℍ → ℂ :=
  periodize N (stripSeed ε d U n)

theorem levelWave_packet_mass (N : ℕ) [NeZero N] {ε : ℤ} (hε : ε ≠ 0)
    {d : ℝ} (hd : 0 < d) (U : ℝ)
    {J : ℝ} {S : Finset ℕ} (hS : freqBox S J) (a : ℕ → ℂ) :
    (∫⁻ z, ENNReal.ofReal (‖∑ n ∈ S, a n * levelWave N ε d U n z‖^2) ∂levelMeasure N) ≤
      ENNReal.ofReal ((2 + 4 / ((N:ℝ)*lowHeight d J)) * (heightLoss * coeffSq S a)) := by
  have hJ : 0 < J := by linarith [hS.1]
  have hlo : 0 < lowHeight d J := by unfold lowHeight; positivity
  let T := peterssonHighStrip (lowHeight d J)
  let F := fullSeed ε d U S a
  have hm : MeasurableSet T := measurableSet_peterssonHighStrip _
  have hs (z : ℍ) : (∑ n ∈ S, a n * stripSeed ε d U n z) = T.indicator F z := by
    by_cases hz : z ∈ T
    · rw [Set.indicator_of_mem hz]
      apply sum_congr rfl
      intro n hn
      rw [stripSeed_eq ε hd U hS hn,Set.indicator_of_mem hz]
    rw [Set.indicator_of_notMem hz]
    exact sum_eq_zero fun n hn => mul_eq_zero_of_right _ (stripSeed_support ε hd U hS hn z hz)
  have he (z : ℍ) : (∑ n ∈ S, a n * levelWave N ε d U n z) = periodize N (T.indicator F) z := by
    rw [show T.indicator F = (fun z => ∑ n ∈ S, a n * stripSeed ε d U n z) from (funext hs).symm]
    exact periodize_packet N hlo S (fun _ hn => stripSeed_support ε hd U hS hn) a z
  simp_rw [he]
  refine (periodize_mass N hlo ((fullSeed_continuous ε hd U S a).measurable.indicator hm)
    (fun _ hz => Set.indicator_of_notMem hz _)).trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' le_rfl ?_
  have hi (z : ℍ) : ENNReal.ofReal (‖T.indicator F z‖^2) =
      T.indicator (fun z => ENNReal.ofReal (‖F z‖^2)) z := by
    by_cases hz : z ∈ T <;> simp [hz]
  refine (lintegral_congr hi).trans_le ?_
  rw [lintegral_indicator hm]
  exact fullSeed_mass hε hd U hS a

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R6SpecChannel

-/
section
open MeasureTheory Finset
open scoped UpperHalfPlane ENNReal
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

def response (d U t : ℝ) := logTransform d (modulatedHat U) (ordinaryK t)

structure waveAnalysis (N : ℕ) (ε : ℤ) (ν : Measure Ω) (t : Ω → ℝ) (B : Ω → ℕ → ℂ) where
  E : Lp ℂ 2 (levelMeasure N) →ₗ[ℂ] Lp ℂ 2 ν
  contract : ∀ V, ‖E V‖ ≤ ‖V‖
  coeff : ∀ n, 0 < n → AEStronglyMeasurable (fun i => B i n) ν
  wave : ∀ d, 0 < d → ∀ U, ∀ n : ℕ, 0 < n → ∃ V : Lp ℂ 2 (levelMeasure N),
    (V : ℍ → ℂ) =ᵐ[levelMeasure N] levelWave N ε d U n ∧
    (E V : Ω → ℂ) =ᵐ[ν] fun i => B i n * response d U (t i)

theorem l2_norm_lintegral (V : Lp ℂ 2 ν) :
    ENNReal.ofReal (‖V‖^2) = ∫⁻ i, ENNReal.ofReal (‖V i‖^2) ∂ν := by
  have he : ‖V‖^2 = ∫ i, ‖V i‖^2 ∂ν := by
    rw [← real_inner_self_eq_norm_sq V,L2.inner_def]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun i => real_inner_self_eq_norm_sq (V i)
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable V)).mp (Lp.memLp V)
  rw [he,ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun _ => sq_nonneg _))]

theorem l2_finite_packet {V : ℕ → Lp ℂ 2 ν} {F : ℕ → Ω → ℂ}
    {S : Finset ℕ} (hV : ∀ n ∈ S, (V n : Ω → ℂ) =ᵐ[ν] F n) (a : ℕ → ℂ) :
    (↑(∑ n ∈ S, a n • V n : Lp ℂ 2 ν) : Ω → ℂ) =ᵐ[ν] fun i => ∑ n ∈ S, a n * F n i := by
  have hTerms : ∀ᵐ i ∂ν, ∀ n : S, (a n • V n) i = a n • F n i :=
    ae_all_iff.mpr fun n => (Lp.coeFn_smul (a n) (V n)).trans
      ((hV n n.property).const_smul (a n))
  filter_upwards [Lp.coeFn_finsetSum S (fun n => a n • V n),hTerms] with i hi hj
  rw [hi,Finset.sum_apply]
  exact sum_congr rfl fun n hn => hj ⟨n,hn⟩

theorem l2_contraction {N : ℕ}
    {E : Lp ℂ 2 (levelMeasure N) →ₗ[ℂ] Lp ℂ 2 ν} (hE : ∀ V, ‖E V‖ ≤ ‖V‖)
    {V : ℕ → Lp ℂ 2 (levelMeasure N)} {F : ℕ → ℍ → ℂ} {G : ℕ → Ω → ℂ}
    {S : Finset ℕ} (hF : ∀ n ∈ S, (V n : ℍ → ℂ) =ᵐ[levelMeasure N] F n)
    (hG : ∀ n ∈ S, (E (V n) : Ω → ℂ) =ᵐ[ν] G n) (a : ℕ → ℂ) :
    MemLp (fun i => ∑ n ∈ S, a n * G n i) 2 ν ∧
    (∫⁻ i, ENNReal.ofReal (‖∑ n ∈ S, a n * G n i‖^2) ∂ν) ≤
      ∫⁻ z, ENNReal.ofReal (‖∑ n ∈ S, a n * F n z‖^2) ∂levelMeasure N := by
  let L := ∑ n ∈ S, a n • V n
  have hf := l2_finite_packet hF a
  have hg : (E L : Ω → ℂ) =ᵐ[ν] fun i => ∑ n ∈ S, a n * G n i := by
    simp only [L,map_sum,map_smul]
    exact l2_finite_packet hG a
  refine ⟨(memLp_congr_ae hg).mp (Lp.memLp (E L)),?_⟩
  have ht := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hE L) 2)
  rw [l2_norm_lintegral,l2_norm_lintegral] at ht
  refine le_trans (le_of_eq ?_) (ht.trans_eq ?_)
  · apply lintegral_congr_ae
    filter_upwards [hg] with i hi
    rw [hi]
  · apply lintegral_congr_ae
    filter_upwards [hf] with z hz
    unfold L
    rw [hz]

theorem waveAnalysis.test {N : ℕ} [NeZero N] {ε : ℤ} (hε : ε ≠ 0)
    {B : Ω → ℕ → ℂ} {t : Ω → ℝ} (w : waveAnalysis N ε ν t B)
    {d : ℝ} (hd : 0 < d) (U : ℝ) {S : Finset ℕ} {J : ℝ}
    (hS : freqBox S J) (a : ℕ → ℂ) :
    let g := fun i => packet B S a 0 i * response d U (t i)
    MemLp g 2 ν ∧ (∫⁻ i, ENNReal.ofReal (‖g i‖^2) ∂ν) ≤
      ENNReal.ofReal ((2 + 4 / ((N:ℝ)*lowHeight d J)) * (heightLoss * coeffSq S a)) := by
  classical
  have hJ : 0 < J := by linarith [hS.1]
  have hn (n : ℕ) (hn : n ∈ S) : 0 < n := by exact_mod_cast hJ.trans (hS.2 n hn).1
  let V (n : ℕ) := if h : n ∈ S then (w.wave d hd U n (hn n h)).choose else 0
  have hf (n : ℕ) (h : n ∈ S) :
      (V n : ℍ → ℂ) =ᵐ[levelMeasure N] levelWave N ε d U n := by
    unfold V
    rw [dite_eq_left h]
    exact (w.wave d hd U n (hn n h)).choose_spec.1
  have hg (n : ℕ) (h : n ∈ S) :
      (w.E (V n) : Ω → ℂ) =ᵐ[ν] fun i => B i n * response d U (t i) := by
    unfold V
    rw [dite_eq_left h]
    exact (w.wave d hd U n (hn n h)).choose_spec.2
  obtain ⟨hi,hq⟩ := l2_contraction (G := fun n i => B i n * response d U (t i)) w.contract hf hg a
  dsimp only
  simp only [packet,pow_zero,one_mul,sum_mul,mul_assoc]
  exact ⟨hi,hq.trans (levelWave_packet_mass N hε hd U hS a)⟩

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R6SpecCoset

-/
section
open MeasureTheory Set
open scoped UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

open Window

private theorem gamma0Translation_zpow_smul (N : ℕ) (j : ℤ) (z : ℍ) :
    gamma0Translation N ^ j • z = ModularGroup.T ^ j • z := by
  change ((gamma0Translation N ^ j : Gamma0Perm N) : ModularPermGroup) • z = _
  rw [Subgroup.coe_zpow]
  change (modularPerm ModularGroup.T ^ j) • z = _
  rw [modularPerm_zpow, modularPerm_smul]

theorem unique_translate (N : ℕ) (z : ℍ) :
    ∃! g : gamma0Infinity N, (g • z).re ∈ Ico (0:ℝ) 1 := by
  let j := -⌊z.re⌋
  have hj : z.re + j ∈ Ico (0 : ℝ) 1 := by
    constructor <;> dsimp only [j] <;> push_cast <;> linarith [Int.floor_le z.re, Int.lt_floor_add_one z.re]
  let g : gamma0Infinity N := ⟨gamma0Translation N ^ j, Subgroup.zpow_mem_zpowers _ _⟩
  refine ⟨g, ?_, ?_⟩
  · change ((gamma0Translation N ^ j) • z).re ∈ Ico (0 : ℝ) 1
    rw [gamma0Translation_zpow_smul, ModularGroup.re_T_zpow_smul]
    exact hj
  · intro h hh
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h.property
    change ((h : Gamma0Perm N) • z).re ∈ Ico (0 : ℝ) 1 at hh
    rw [← hk, gamma0Translation_zpow_smul, ModularGroup.re_T_zpow_smul] at hh
    have hkj : k = j := by
      have hlt : (k : ℝ) - (j : ℝ) < 1 := by linarith [hh.2, hj.1]
      have hgt : (j : ℝ) - (k : ℝ) < 1 := by linarith [hj.2, hh.1]
      have hleft : k - j < 1 := by exact_mod_cast hlt
      have hright : j - k < 1 := by exact_mod_cast hgt
      omega
    exact Subtype.ext (hk.symm.trans (by rw [hkj]))

def cuspPoincareSeed (m : ℤ) (V : ℝ → ℂ) (z : ℍ) : ℂ :=
  V z.im * fourier m (z.re : UnitAddCircle)

theorem cuspPoincareSeed_invariant (N : ℕ) (m : ℤ) (V : ℝ → ℂ) (h : gamma0Infinity N) (z : ℍ) :
    cuspPoincareSeed m V (h • z) = cuspPoincareSeed m V z := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h.property
  change cuspPoincareSeed m V ((h : Gamma0Perm N) • z) = _
  rw [← hk, gamma0Translation_zpow_smul]
  unfold cuspPoincareSeed
  rw [ModularGroup.im_T_zpow_smul, ModularGroup.re_T_zpow_smul]
  congr 2
  rw [AddCircle.coe_add]
  simp

def cuspPoincareSeries (N : ℕ) (m : ℤ) (V : ℝ → ℂ) (z : ℍ) : ℂ :=
  ∑' i : Quotient (QuotientGroup.rightRel (gamma0Infinity N)),
    cuspPoincareSeed m V (rightCosetRep (gamma0Infinity N) i • z)

def scaledPoincareProfile (M : ℝ) (F : ℝ → ℂ) (y : ℝ) : ℂ :=
  (Real.sqrt y : ℂ) * F (M * y)

theorem waveSeed_cusp (ε : ℤ) (d U : ℝ) (n : ℕ) (z : ℍ) :
    waveSeed ε d U n z = cuspPoincareSeed (ε*n)
      (scaledPoincareProfile (2*Real.pi*n) (ordinaryWindowProfile U d)) z := by
  simp [waveSeed,cuspPhase,cuspPoincareSeed,scaledPoincareProfile]

theorem levelWave_cusp (N : ℕ) [NeZero N] (ε : ℤ) {d : ℝ} (hd : 0 < d) (U : ℝ)
    {n : ℕ} (hn : 0 < n) (z : ℍ) :
    levelWave N ε d U n z = cuspPoincareSeries N (ε*n)
      (scaledPoincareProfile (2*Real.pi*n) (ordinaryWindowProfile U d)) z := by
  let Q := Quotient (QuotientGroup.rightRel (gamma0Infinity N))
  let e : Q × gamma0Infinity N ≃ Gamma0Perm N :=
    (Equiv.prodComm _ _).trans (Equiv.ofBijective _ (rightCosetRep_bijective _))
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hS : freqBox {n} (n/2 : ℝ) := by
    refine ⟨by linarith,?_⟩
    intro m hm
    obtain rfl := Finset.mem_singleton.mp hm
    constructor <;> linarith
  let F := fun g : Gamma0Perm N => stripSeed ε d U n (g • z)
  have hf : Summable F := periodize_summable N
    (by unfold lowHeight; positivity : 0 < lowHeight d (n/2 : ℝ))
    (stripSeed_support ε hd U hS (Finset.mem_singleton_self n)) z
  have hcomp : Summable (fun q => F (e q)) := hf.comp_injective e.injective
  change (∑' g, F g) = _
  rw [← e.tsum_eq F,hcomp.tsum_prod]
  unfold cuspPoincareSeries
  refine tsum_congr fun q => ?_
  let w := rightCosetRep (gamma0Infinity N) q • z
  have h (g : gamma0Infinity N) : F (e (q,g)) = stripSeed ε d U n (g • w) := by
    change stripSeed ε d U n (((g:Gamma0Perm N) * rightCosetRep (gamma0Infinity N) q) • z) = _
    rw [mul_smul]
    rfl
  obtain ⟨g,hg,hu⟩ := unique_translate N w
  rw [tsum_eq_single g,h g,stripSeed,ite_eq_left hg,waveSeed_cusp,cuspPoincareSeed_invariant]
  · intro t ht
    rw [h t,stripSeed,ite_eq_right (fun hm => ht (hu t hm))]

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R6SpecResponse

-/
section
open MeasureTheory Set
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

open Window

def lowCenter : ℝ := 32 / Real.exp (-8)
def lowResponse : ℝ := (1/4)/4 * Real.exp (-(lowCenter * Real.exp 8)*Real.cosh (1/4))

theorem lowCenter_pos : 0 < lowCenter := by unfold lowCenter; positivity

theorem lowResponse_pos : 0 < lowResponse := by unfold lowResponse; positivity

theorem low_kernel {t : ℝ} (ht : |t| ≤ 1) {s : ℝ} (hs : s ∈ logBox) :
    lowResponse ≤ ordinaryK t (lowCenter * Real.exp s) := by
  have hp := lowCenter_pos
  have hx : 8 * (1+(1:ℝ))^2 ≤ lowCenter * Real.exp s := by
    have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs.1.le) hp.le
    rw [show lowCenter * Real.exp (-8) = 32 by unfold lowCenter; field_simp] at h
    linarith
  have hh := maassBesselKDerivative_zero_compact_lower zero_le_one ht hx
  dsimp only at hh
  rw [show (1:ℝ)/(2*(1+1)) = 1/4 by norm_num] at hh
  have hc : lowResponse ≤ maassBesselKDerivative t 0 (lowCenter * Real.exp s) := by
    refine le_trans ?_ hh
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr hs.2) hp.le)) (Real.cosh_pos _).le
  have h := Real.sqrt_le_sqrt (Real.one_le_cosh (Real.pi*t))
  rw [Real.sqrt_one] at h
  exact hc.trans (le_mul_of_one_le_left (lowResponse_pos.le.trans hc) h)

private theorem logHat_eq (s : ℝ) (hs : s ∈ Icc (-8 : ℝ) 8) :
    logHat s = 1 - s ^ 2 / 64 := by
  unfold logHat
  have h : s ^ 2 ≤ (8 : ℝ) ^ 2 := by
    rw [← sq_abs s]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hs) _
  exact max_eq_right (by linarith)
private theorem integral_logHat : (∫ s in (-8 : ℝ)..8, logHat s) = 32 / 3 := by
  let Q (s : ℝ) := s - s ^ 3 / 192
  have hD (s : ℝ) : HasDerivAt Q (1 - s ^ 2 / 64) s := by
    convert (hasDerivAt_id s).sub (((hasDerivAt_id s).pow 3).div_const 192) using 1
    · rfl
    · norm_num
      ring
  have hCont : Continuous (fun s : ℝ => 1 - s ^ 2 / 64) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hD s) (hCont.intervalIntegrable (-8) 8)
  calc
    _ = ∫ s in (-8 : ℝ)..8, (1 - s ^ 2 / 64) :=
      intervalIntegral.integral_congr (fun s hs => logHat_eq s
        (by rwa [← uIcc_of_le (by norm_num : (-8 : ℝ) ≤ 8)]))
    _ = _ := by rw [h]; norm_num [Q]

theorem response_lower_compact {t : ℝ} (ht : |t| ≤ 1) :
    lowResponse ≤ ‖response lowCenter 0 t‖ := by
  let g := fun s => logHat s * ordinaryK t (lowCenter * Real.exp s)
  have hg : Continuous g := continuous_logHat.mul (continuous_ordinaryK_log t lowCenter_pos)
  have he : response lowCenter 0 t = ((∫ s in logBox, g s : ℝ) : ℂ) := by
    rw [response,logTransform,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with s
    simp [g,modulatedHat,spectralPhase]
  have h : (∫ s in logBox, logHat s * lowResponse) ≤ ∫ s in logBox, g s :=
    integral_mono_ae (logBox_integrable (continuous_logHat.mul continuous_const))
      (logBox_integrable hg) (ae_restrict_of_forall_mem measurableSet_Ioc
        (fun s hs => mul_le_mul_of_nonneg_left (low_kernel ht hs) (le_max_left _ _)))
  have hh : (∫ s in logBox, logHat s) = 32/3 := by
    rw [← integral_logHat, intervalIntegral.integral_of_le (by norm_num)]
    rfl
  rw [integral_mul_const,hh] at h
  rw [he,Complex.norm_real,Real.norm_eq_abs]
  exact le_trans (by linarith [lowResponse_pos] : lowResponse ≤ 32/3 * lowResponse)
    (h.trans (le_abs_self _))

def highCenter := Classical.choose logTransform_price
theorem highCenter_pos : 0 < highCenter := (Classical.choose_spec logTransform_price).1

def testCenter (l : ℕ) := if l < 64 then lowCenter else highCenter
def testSpeed (l : ℕ) : ℝ := if l < 64 then 0 else (l:ℝ)/64
def testLoss : ℝ := 8 + 1/lowResponse^2

theorem testCenter_pos (l : ℕ) : 0 < testCenter l := by
  unfold testCenter
  split
  · exact lowCenter_pos
  · exact highCenter_pos

theorem testLoss_pos : 0 < testLoss := by
  have := lowResponse_pos
  unfold testLoss
  positivity

theorem selected_test {T : ℕ} (hT : 1 ≤ T) {t : ℝ} (ht : |t| ≤ 4*T) :
    ∃ l ∈ Finset.range (256*T+1),
      1 ≤ testLoss * T * ‖response (testCenter l) (testSpeed l) t‖^2 := by
  let l := ⌊64 * |t|⌋₊
  have h₁ : (l:ℝ) ≤ 64 * |t| := Nat.floor_le (by positivity)
  have h₂ : 64 * |t| < (l:ℝ)+1 := Nat.lt_floor_add_one _
  have hTr : 1 ≤ (T:ℝ) := by exact_mod_cast hT
  have hp := lowResponse_pos
  have hm : l ∈ Finset.range (256*T+1) := by
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.floor_le_of_le
    push_cast
    linarith
  refine ⟨l,hm,?_⟩
  by_cases hl : l < 64
  · have hl' : (l:ℝ)+1 ≤ 64 := by exact_mod_cast show l+1 ≤ 64 by omega
    rw [testCenter,testSpeed,ite_eq_left hl,ite_eq_left hl]
    have hc : 1/lowResponse^2 ≤ testLoss * T :=
      le_trans (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 8))
        (le_mul_of_one_le_right testLoss_pos.le hTr)
    have hk := response_lower_compact (t := t) (by linarith)
    exact (le_of_eq (one_div_mul_cancel (pow_ne_zero 2 hp.ne')).symm).trans
      (mul_le_mul hc (pow_le_pow_left₀ hp.le hk 2) (sq_nonneg _)
        (mul_nonneg testLoss_pos.le (by positivity)))
  rw [testCenter,testSpeed,ite_eq_right hl,ite_eq_right hl]
  have hl' : (64:ℝ) ≤ l := by exact_mod_cast le_of_not_gt hl
  have hK := (Classical.choose_spec logTransform_price).2 ((l:ℝ)/64) t
    (by linarith) (by linarith) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have hc : (8:ℝ) ≤ testLoss := le_add_of_nonneg_right (by positivity)
  exact hK.trans (mul_le_mul_of_nonneg_right
    (le_trans (by linarith : 2*|t| ≤ 8*T) (mul_le_mul_of_nonneg_right hc (by positivity))) (sq_nonneg _))

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R6SpecSieve

-/
section
open MeasureTheory Finset
open scoped ENNReal
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  {N : ℕ} [NeZero N] {ε : ℤ} {B : Ω → ℕ → ℂ} {t : Ω → ℝ}

def heightCost (d : ℝ) := 16*Real.pi / (d * Real.exp (-8))
def testCost := (2 + (heightCost lowCenter + heightCost highCenter)) * heightLoss
def continuousCore := testLoss * 257 * testCost

theorem testCost_pos : 0 < testCost := by
  have := lowCenter_pos
  have := highCenter_pos
  unfold testCost heightCost heightLoss
  positivity

theorem continuousCore_pos : 0 < continuousCore := by
  have := testCost_pos
  have := testLoss_pos
  unfold continuousCore
  positivity

theorem testCost_bound (l : ℕ) {J : ℝ} (hJ : 0 < J) :
    (2 + 4 / ((N:ℝ)*lowHeight (testCenter l) J)) * heightLoss ≤ testCost * (1+J/N) := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have h₁ : 0 ≤ heightCost lowCenter := by have := lowCenter_pos; unfold heightCost; positivity
  have h₂ : 0 ≤ heightCost highCenter := by have := highCenter_pos; unfold heightCost; positivity
  have h₃ : 0 ≤ heightLoss := by unfold heightLoss; positivity
  have hd := testCenter_pos l
  have he : 4 / ((N:ℝ)*lowHeight (testCenter l) J) = heightCost (testCenter l) * (J/N) := by
    unfold lowHeight heightCost
    field_simp
    ring
  have hm : heightCost (testCenter l) ≤ heightCost lowCenter + heightCost highCenter := by
    unfold testCenter
    split
    · exact le_add_of_nonneg_right h₂
    · exact le_add_of_nonneg_left h₁
  rw [he,testCost,mul_right_comm _ heightLoss]
  have hx : 0 ≤ J/N := by positivity
  exact mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right hm hx]) h₃

theorem waveAnalysis.test_integral (hε : ε ≠ 0)
    (w : waveAnalysis N ε ν t B) (l : ℕ) {S : Finset ℕ} {J : ℝ}
    (hS : freqBox S J) (a : ℕ → ℂ) :
    let g := fun i => ‖packet B S a 0 i * response (testCenter l) (testSpeed l) (t i)‖^2
    Integrable g ν ∧ (∫ i, g i ∂ν) ≤ testCost * (1+J/N) * coeffSq S a := by
  obtain ⟨hi,hq⟩ := w.test hε (testCenter_pos l) (testSpeed l) hS a
  have hj := (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi
  refine ⟨hj,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hj (Filter.Eventually.of_forall (fun _ => sq_nonneg _))] at hq
  have hp := coeffSq_nonneg S a
  have hJ : 0 < J := by linarith [hS.1]
  have hc := testCost_pos
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  refine hq.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (testCost_bound l hJ) hp

theorem waveAnalysis.band (hε : ε ≠ 0)
    (w : waveAnalysis N ε ν t B) {T : ℕ} (hT : 1 ≤ T) (ht : ∀ᵐ i ∂ν, |t i| ≤ 4*T)
    {S : Finset ℕ} {J : ℝ} (hS : freqBox S J) (a : ℕ → ℂ) :
    MemLp (packet B S a 0) 2 ν ∧
    (∫ i, ‖packet B S a 0 i‖^2 ∂ν) ≤ continuousCore * (T:ℝ)^2 * (1+J/N) * coeffSq S a := by
  let Q := Finset.range (256*T+1)
  let p := packet B S a 0
  let G (l : ℕ) (i : Ω) := ‖p i * response (testCenter l) (testSpeed l) (t i)‖^2
  have hJ : 0 < J := by linarith [hS.1]
  have hl := testLoss_pos
  have hc := testCost_pos
  have hs := coeffSq_nonneg S a
  have hG (l : ℕ) (_ : l ∈ Q) : Integrable (G l) ν := (w.test_integral hε l hS a).1
  have hf := (integrable_finsetSum Q hG).const_mul (testLoss*T)
  have hpoint : ∀ᵐ i ∂ν, ‖p i‖^2 ≤ testLoss*T * ∑ l ∈ Q, G l i := by
    filter_upwards [ht] with i hi
    obtain ⟨l,hm,hk⟩ := selected_test hT hi
    calc
      _ ≤ (testLoss*T * ‖response (testCenter l) (testSpeed l) (t i)‖^2) * ‖p i‖^2 :=
        le_mul_of_one_le_left (sq_nonneg _) hk
      _ = testLoss*T * G l i := by unfold G; rw [norm_mul,mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun l => G l i)
        (fun _ _ => sq_nonneg _) hm) (by positivity)
  have hp : AEStronglyMeasurable p ν := by
    unfold p packet
    simp only [pow_zero,one_mul]
    exact S.aestronglyMeasurable_fun_sum (fun n hn => aestronglyMeasurable_const.mul
      (w.coeff n (by exact_mod_cast hJ.trans (hS.2 n hn).1)))
  have hp' : Integrable (fun i => ‖p i‖^2) ν := by
    refine hf.mono' (hp.norm.pow 2) ?_
    filter_upwards [hpoint] with i hi
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hi
  refine ⟨(memLp_two_iff_integrable_sq_norm hp).mpr hp', (integral_mono_ae hp' hf hpoint).trans ?_⟩
  rw [integral_const_mul,integral_finsetSum Q hG]
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (fun l _ => (w.test_integral hε l hS a).2)) (by positivity)) ?_
  rw [sum_const,nsmul_eq_mul]
  simp only [Q,card_range,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  have hb : 256*(T:ℝ)+1 ≤ 257*T := by linarith [show 1 ≤ (T:ℝ) by exact_mod_cast hT]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (by positivity))
    (by positivity)) (le_of_eq ?_)
  unfold continuousCore
  ring

theorem waveAnalysis.sieve (hε : ε ≠ 0)
    (w : waveAnalysis N ε ν t B) {j : ℕ} (ht : ∀ᵐ i ∂ν, |t i| ≤ 4 * (2:ℝ)^(2*j))
    {M X : ℝ} (hM : 1 ≤ M) (hX : X ≤ M*N) :
    spectralSieve ν B (2^j * (continuousCore * (1+M))) (2^(2*j)) N X := by
  intro J S hS a
  have hT : 1 ≤ (2:ℕ)^(2*j) := one_le_pow₀ (by norm_num)
  have ht' : ∀ᵐ i ∂ν, |t i| ≤ 4 * ((2^(2*j) : ℕ) : ℝ) := by simpa only [Nat.cast_pow,Nat.cast_ofNat] using ht
  obtain ⟨hi,hq⟩ := w.band hε hT ht' hS a
  refine ⟨hi, fun hJ => ?_⟩
  have hN : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hJ' : J/N ≤ M := (div_le_iff₀ hN).mpr
    (hJ.trans (max_le (le_mul_of_one_le_left hN.le hM) hX))
  push_cast at hq
  have hp := continuousCore_pos
  have hm : 0 < M := zero_lt_one.trans_le hM
  have hj : 0 ≤ J/N := div_nonneg (by linarith [hS.1]) hN.le
  have hs := coeffSq_nonneg S a
  refine hq.trans (mul_le_mul_of_nonneg_right ?_ hs)
  calc
    _ ≤ continuousCore * ((2:ℝ)^(2*j))^2 * (1 + M) := by gcongr
    _ = 1 * (continuousCore * (1 + M)) * ((2:ℝ)^(2*j))^2 := by ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity))
      (le_add_of_nonneg_right hj) (sq_nonneg _) (by positivity)

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R6SpecApply

-/
section
open MeasureTheory Finset
open scoped FourierTransform SchwartzMap ContDiff
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

theorem physical_geometric_projected {μ μd μc : ℕ → Measure Ω}
    (split : ∀ j, μ j = μd j + μc j)
    {B B' : Ω → ℕ → ℂ} {t s : Ω → ℝ}
    {U V C N θ : ℝ} {r σ e : ℕ} (ε τ : ℤ)
    {A G : ℝ → ℂ} (ha : ContDiff ℝ ∞ A) (hg : ContDiff ℝ ∞ G)
    {a₀ b₀ : ℝ} (hmin : 0 < a₀) (hmax : 0 < b₀)
    (hsupp : ∀ x, A x ≠ 0 → a₀ ≤ x ∧ x ≤ b₀)
    (he : 0 < e) (hC : 0 < C) (hN : 0 < N)
    (hB : onRay B t) (hB' : onRay B' t)
    {M : ℝ} (hM : 1 ≤ M) (hMU : U ≤ M*(r*σ:ℕ)) (hMV : V ≤ M*(r*σ:ℕ))
    (dL : ∀ j, discreteBand (r*σ) j B (μd j))
    (dR : ∀ j, discreteBand (r*σ) j B' (μd j))
    {u : Ω → ℝ} (hu : ∀ j, ∀ᵐ i ∂μc j, |u i| ≤ 4 * (2:ℝ)^(2*j))
    {εL εR : ℤ} (heL : εL ≠ 0) (heR : εR ≠ 0)
    (anaL : ∀ j, waveAnalysis (r*σ) εL (μc j) u B)
    (anaR : ∀ j, waveAnalysis (r*σ) εR (μc j) u B')
    (hP : 0 < (r*σ:ℕ)) (hθ : 0 ≤ θ)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ θ) (ht : ∀ i, |t i| ≤ (2:ℝ)^θ + ((2:ℝ)^θ)⁻¹)
    {S S' : Finset ℕ} (hS : freqBox S U) (hS' : freqBox S' V) (a b : ℕ → ℂ)
    (k : ℕ) (hF : ((r*σ:ℕ):ℝ)^2 ≤ 2^k/4) (hU : U < (2:ℝ)^k) (hV : V < (2:ℝ)^k)
    (K : ℂ → Ω → ℂ) (hK : ∀ ξ j, AEStronglyMeasurable (K ξ) (μ j))
    {W : ℂ → ℝ} (hW : ∀ ξ, 0 ≤ W ξ) (hiW : Integrable W volume)
    (hb : ∀ ξ j, ∀ᵐ i ∂μ j, ‖K ξ i‖ ≤ W ξ / (2^j)^6 *
      (max 1 (bessel (2^k*U*V) (r*σ:ℕ) C r))^(s i))
    (htrace : ∀ ξ, ∀ m ∈ S, ∀ n ∈ S', geom r σ ε (fun t => 𝓕 (profile ha hg (dualScale τ e σ C N U) (xScale r σ k C U V) t) ξ) m (2^k*n) =
       ∫ i, atom B B' (K ξ) m (2^k*n) i ∂Measure.sum μ) :
    ‖∑ m ∈ S, ∑ n ∈ S', a m * star (b n) *
      (∑' c : ℕ, A ((c:ℝ)/C) * G (((τ*m:ℤ):ℝ)/(((e*(σ*c):ℕ):ℝ)/N)) *
        geomTerm r σ c ε (fun _ => 1) m (2^k*n))‖ ≤
      (∫ ξ, W ξ) * coefficientFactor (discreteCost M + continuousCore * (1+M)) (r*σ:ℕ) U V (2^k*U*V) r C θ k (k+1) S S' a b := by

  let : NeZero (r*σ) := ⟨hP.ne'⟩
  have hm : 0 < M := zero_lt_one.trans_le hM
  have hp := continuousCore_pos
  exact physical_geometric_discrete split ε τ ha hg hmin hmax hsupp he hC hN hB hB'
    hM hMU hMV dL dR (fun j => (anaL j).sieve heL (hu j) hM hMU)
    (fun j => (anaR j).sieve heR (hu j) hM hMV) (by positivity)
    hP hθ hs ht hS hS' a b k hF hU hV K hK hW hiW hb htrace

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R6SpecEisenstein

-/
section
open MeasureTheory Finset
open scoped UpperHalfPlane ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

open Window

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  {N : ℕ} [NeZero N] {ε : ℤ} {t : Ω → ℝ}

def channelCoeff (A : Ω → ℤ → ℂ) (ε : ℤ) (t : Ω → ℝ) (i : Ω) (n : ℕ) : ℂ :=
  conj (A i (ε*n)) / (Real.sqrt (Real.cosh (Real.pi*t i)) : ℂ)

omit [MeasurableSpace Ω] in
theorem channelCoeff_eq (A : Ω → ℤ → ℂ) (ε : ℤ) (t : Ω → ℝ)
    (i : Ω) (n : ℕ) {d : ℝ} (hd : 0 < d) (U : ℝ) :
    channelCoeff A ε t i n * response d U (t i) =
      conj (A i (ε*n)) * ordinaryPoincareTransform (t i) (ordinaryWindowProfile U d) := by
  have hp : (Real.sqrt (Real.cosh (Real.pi*t i)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Real.cosh_pos _)).ne'
  rw [response,logTransform_eq hd,channelCoeff,← mul_assoc,div_mul_cancel₀ _ hp]

 
 
def waveAnalysis.of_cusp_transform
    (E : Lp ℂ 2 (levelMeasure N) →ₗ[ℂ] Lp ℂ 2 ν) (hE : ∀ V, ‖E V‖ ≤ ‖V‖)
    (A : Ω → ℤ → ℂ) (hm : ∀ n, 0 < n →
      AEStronglyMeasurable (fun i => channelCoeff A ε t i n) ν)
    (hε : |ε| = 1)
    (he : ∀ (m : ℤ), m ≠ 0 → ∀ (F : ℝ → ℂ), Continuous F →
      ∀ l b : ℝ, 0 < l → (∀ x ∉ Set.Icc l b, F x = 0) →
      ∃ V : Lp ℂ 2 (levelMeasure N),
        (V : ℍ → ℂ) =ᵐ[levelMeasure N] cuspPoincareSeries N m
          (scaledPoincareProfile (2*Real.pi*|(m:ℝ)|) F) ∧
        (E V : Ω → ℂ) =ᵐ[ν] fun i => conj (A i m) * ordinaryPoincareTransform (t i) F) :
    waveAnalysis N ε ν t (channelCoeff A ε t) where
  E := E
  contract := hE
  coeff := hm
  wave := by
    intro d hd U n hn
    have h₁ : ε ≠ 0 := fun h => by simp [h] at hε
    have h₂ : |((ε*n:ℤ):ℝ)| = (n:ℝ) := by
      rw [← Int.cast_abs,abs_mul,hε,one_mul,Int.abs_natCast,Int.cast_natCast]
    obtain ⟨V,hv,hq⟩ := he (ε*n) (mul_ne_zero h₁ (by positivity)) (ordinaryWindowProfile U d)
      (continuous_ordinaryWindowProfile U hd) _ _ (by positivity : 0 < d * Real.exp (-8))
      (ordinaryWindowProfile_support U hd)
    rw [h₂] at hv
    exact ⟨V,hv.trans (Filter.Eventually.of_forall (fun z => (levelWave_cusp N ε hd U hn z).symm)),
      hq.trans (Filter.Eventually.of_forall (fun i => (channelCoeff_eq A ε t i n hd U).symm))⟩

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R6SpecRestrict

-/
section
open MeasureTheory
open scoped ComplexConjugate UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

open Window
variable {Ω : Type*} [MeasurableSpace Ω] {ν μ : Measure Ω}
  {N : ℕ} {ε : ℤ} {t : Ω → ℝ} {B : Ω → ℕ → ℂ}

def l2Cut (h : μ ≤ ν) : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := ((Lp.memLp f).mono_measure h).toLp f
  map_add' f g := by
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans ?_
    refine ((Lp.coeFn_add f g).filter_mono (ae_mono h)).trans ?_
    exact (((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _)).symm.trans (Lp.coeFn_add _ _).symm)
  map_smul' c f := by
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans ?_
    refine ((Lp.coeFn_smul c f).filter_mono (ae_mono h)).trans ?_
    exact (((MemLp.coeFn_toLp _).const_smul c).symm.trans (Lp.coeFn_smul _ _).symm)

theorem l2Cut_norm (h : μ ≤ ν) (f : Lp ℂ 2 ν) : ‖l2Cut h f‖ ≤ ‖f‖ := by
  change ‖((Lp.memLp f).mono_measure h).toLp f‖ ≤ _
  rw [Lp.norm_toLp,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure _ h)

def waveAnalysis.cut (w : waveAnalysis N ε ν t B) (h : μ ≤ ν) :
    waveAnalysis N ε μ t B where
  E := (l2Cut h).comp w.E
  contract V := (l2Cut_norm h _).trans (w.contract V)
  coeff n hn := (w.coeff n hn).mono_measure h
  wave := by
    intro d hd U n hn
    obtain ⟨V,hV,hg⟩ := w.wave d hd U n hn
    exact ⟨V,hV,(((Lp.memLp (w.E V)).mono_measure h).coeFn_toLp).trans (hg.filter_mono (ae_mono h))⟩

def waveAnalysis.of_synthesis [NeZero N]
    (J : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 (levelMeasure N))
    (A : Ω → ℤ → ℂ) (hm : ∀ n, 0 < n →
      AEStronglyMeasurable (fun i => channelCoeff A ε t i n) ν)
    (hε : |ε| = 1)
    (he : ∀ (m : ℤ), m ≠ 0 → ∀ (F : ℝ → ℂ), Continuous F →
      ∀ l b : ℝ, 0 < l → (∀ x ∉ Set.Icc l b, F x = 0) →
      ∃ V : Lp ℂ 2 (levelMeasure N),
        (V : ℍ → ℂ) =ᵐ[levelMeasure N] cuspPoincareSeries N m
          (scaledPoincareProfile (2*Real.pi*|(m:ℝ)|) F) ∧
        (J.toContinuousLinearMap.adjoint V : Ω → ℂ) =ᵐ[ν]
          fun i => conj (A i m) * ordinaryPoincareTransform (t i) F) :
    waveAnalysis N ε ν t (channelCoeff A ε t) := by
  let L := J.toContinuousLinearMap
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun f => by simp [L,J.norm_map]
  have hL' : ‖L.adjoint‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  have hc (V : Lp ℂ 2 (levelMeasure N)) : ‖L.adjoint V‖ ≤ ‖V‖ :=
    (L.adjoint.le_opNorm V).trans (by simpa using mul_le_mul_of_nonneg_right hL' (norm_nonneg V))
  exact waveAnalysis.of_cusp_transform L.adjoint.toLinearMap hc A hm hε he

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R7SpecDivisor

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

def powerI (t : ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else (n:ℂ)^((t:ℂ)*Complex.I), by simp⟩

theorem powerI_pos (t : ℝ) {n : ℕ} (hn : 0 < n) :
    powerI t n = (n:ℂ)^((t:ℂ)*Complex.I) := by
  change (if n = 0 then 0 else _) = _
  rw [ite_eq_right hn.ne']

theorem mult_powerI (t : ℝ) : (powerI t).IsMultiplicative := by
  refine ⟨by simp [powerI_pos t Nat.one_pos],?_⟩
  intro m n _
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  rw [powerI_pos t (Nat.pos_of_ne_zero (mul_ne_zero hm hn)),
    powerI_pos t (Nat.pos_of_ne_zero hm),powerI_pos t (Nat.pos_of_ne_zero hn),
    Nat.cast_mul,Complex.natCast_mul_natCast_cpow]

def unitaryDivisor (t : ℝ) := powerI t * powerI (-t)

def continuousEigen (t : ℝ) := 2 * Real.cos (Real.log 2 * t)

theorem continuousEigen_abs (t : ℝ) : |continuousEigen t| ≤ 2 := by
  rw [continuousEigen,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)

theorem powerI_two_mul (t : ℝ) : powerI t 2 * powerI (-t) 2 = 1 := by
  rw [powerI_pos t (by decide),powerI_pos (-t) (by decide),← Complex.cpow_add _ _ (by norm_num)]
  simp

theorem powerI_two_add (t : ℝ) : powerI t 2 + powerI (-t) 2 = (continuousEigen t : ℂ) := by
  rw [powerI_pos t (by decide),powerI_pos (-t) (by decide),continuousEigen,
    Complex.ofReal_mul,Complex.ofReal_cos,Complex.ofReal_mul,Complex.ofReal_log (by norm_num)]
  push_cast
  rw [Complex.two_cos,Complex.cpow_def_of_ne_zero (by norm_num : (2:ℂ) ≠ 0),
    Complex.cpow_def_of_ne_zero (by norm_num : (2:ℂ) ≠ 0)]
  ring_nf

theorem powerI_pow (t : ℝ) (j : ℕ) : powerI t (2^j) = (powerI t 2)^j := by
  rw [powerI_pos t (by positivity),powerI_pos t (by decide),Nat.cast_pow,
    ← Complex.natCast_cpow_natCast_mul,Complex.cpow_nat_mul]

theorem unitaryDivisor_two (t : ℝ) (j : ℕ) :
    unitaryDivisor t (2^j) = (heckePrimePower (continuousEigen t) j : ℂ) := by
  rw [← satakeSum_eq_heckePrimePower (powerI_two_mul t) (powerI_two_add t),
    unitaryDivisor,ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => powerI t a * powerI (-t) b),
    Nat.sum_divisors_prime_pow Nat.prime_two,satakeSum]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [Nat.pow_div h (by decide : 0 < 2),powerI_pow,powerI_pow]

theorem unitaryDivisor_shift (t : ℝ) {n : ℕ} (hn : Odd n) (j : ℕ) :
    unitaryDivisor t (2^j*n) =
      (heckePrimePower (continuousEigen t) j : ℂ) * unitaryDivisor t n := by
  have hm : (unitaryDivisor t).IsMultiplicative := (mult_powerI t).mul (mult_powerI (-t))
  rw [hm.map_mul_of_coprime (hn.coprime_two_left.pow_left j),unitaryDivisor_two]

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R7SpecRaw

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

def unitaryLine (t : ℝ) : ℂ := 1/2 + (t:ℂ)*Complex.I

def levelOneMode (C : ℂ) (t : ℝ) (n : ℕ) : ℂ :=
  C * (∑ d ∈ n.divisors, (d:ℂ) / (d:ℂ)^(2*unitaryLine t)) *
    ((Real.pi * (n:ℝ) : ℝ) : ℂ)^(unitaryLine t - 1/2)

theorem levelOne_factor (t : ℝ) {n d : ℕ} (hd : d ∈ n.divisors) :
    (d:ℂ) / (d:ℂ)^(2*unitaryLine t) * (n:ℂ)^((t:ℂ)*Complex.I) =
      powerI t (n/d) * powerI (-t) d := by
  obtain ⟨hdn,hn⟩ := Nat.mem_divisors.mp hd
  have hd' := Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn)
  have hnd : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn) hd'
  have hdc : (d:ℂ) ≠ 0 := by exact_mod_cast hd'.ne'
  have he : (n:ℂ)^((t:ℂ)*Complex.I) =
      ((n/d:ℕ):ℂ)^((t:ℂ)*Complex.I) * (d:ℂ)^((t:ℂ)*Complex.I) := by
    rw [← Complex.natCast_mul_natCast_cpow,← Nat.cast_mul,Nat.div_mul_cancel hdn]
  rw [he, powerI_pos t hnd,powerI_pos (-t) hd',Complex.ofReal_neg,neg_mul,
    show 2*unitaryLine t = 1+((t:ℂ)*Complex.I+(t:ℂ)*Complex.I) by unfold unitaryLine; ring,
    Complex.cpow_add _ _ hdc,Complex.cpow_one,Complex.cpow_add _ _ hdc,Complex.cpow_neg]
  have hp : (d:ℂ)^((t:ℂ)*Complex.I) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hdc]
    exact Complex.exp_ne_zero _
  field_simp

theorem levelOneMode_eq (C : ℂ) (t : ℝ) (n : ℕ) :
    levelOneMode C t n = (C * (Real.pi:ℂ)^((t:ℂ)*Complex.I)) * unitaryDivisor t n := by
  rw [levelOneMode,show unitaryLine t - 1/2 = (t:ℂ)*Complex.I by unfold unitaryLine; ring,
    Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le (by positivity),
    Complex.ofReal_natCast,unitaryDivisor,ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun a b => powerI t a * powerI (-t) b)]
  rw [mul_sum,sum_mul,mul_sum]
  apply sum_congr rfl
  intro d hd
  rw [← levelOne_factor t hd]
  ring

theorem levelOneMode_shift (C : ℂ) (t : ℝ) {n : ℕ} (hn : Odd n) (j : ℕ) :
    levelOneMode C t (2^j*n) =
      (heckePrimePower (continuousEigen t) j : ℂ) * levelOneMode C t n := by
  rw [levelOneMode_eq,levelOneMode_eq,unitaryDivisor_shift t hn]
  ring

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R7SpecOldforms

-/
section
open Finset
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

def dilatedMode (C : ℂ) (t : ℝ) (d n : ℕ) : ℂ :=
  if d ∣ n then (Real.sqrt (d:ℝ) : ℂ) * levelOneMode C t (n/d) else 0

theorem dilatedMode_shift (C : ℂ) (t : ℝ) {d n : ℕ} (hd : Odd d) (hn : Odd n) (j : ℕ) :
    dilatedMode C t d (2^j*n) =
      (heckePrimePower (continuousEigen t) j : ℂ) * dilatedMode C t d n := by
  by_cases h : d ∣ n
  · have ho : Odd (n/d) := hn.of_dvd_nat (Nat.div_dvd_of_dvd h)
    rw [dilatedMode,dilatedMode,ite_eq_left h,ite_eq_left (dvd_mul_of_dvd_right h _),
      Nat.mul_div_assoc _ h,levelOneMode_shift C t ho]
    ring
  have hp := (Nat.coprime_two_right.mpr hd).pow_right j
  have h' : ¬ d ∣ 2^j * n := fun h₀ => h (hp.dvd_of_dvd_mul_left h₀)
  simp [dilatedMode,h,h']

def oldAmplitude (N : ℕ) (w : ℕ → ℂ) (C : ℂ) (t : ℝ) (m : ℤ) : ℂ :=
  ∑ d ∈ N.divisors, w d * dilatedMode C t d m.natAbs

theorem oldAmplitude_shift {N : ℕ} (hN : Odd N) (w : ℕ → ℂ) (C : ℂ) (t : ℝ)
    {ε : ℤ} (he : Odd ε) {n : ℕ} (hn : Odd n) (j : ℕ) :
    oldAmplitude N w C t (ε*((2^j*n:ℕ):ℤ)) =
      (heckePrimePower (continuousEigen t) j : ℂ) * oldAmplitude N w C t (ε*n) := by
  rw [oldAmplitude,oldAmplitude,mul_sum]
  apply sum_congr rfl
  intro d hd
  rw [Int.natAbs_mul, Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,
    mul_left_comm ε.natAbs,dilatedMode_shift C t
      (hN.of_dvd_nat (Nat.dvd_of_mem_divisors hd)) (he.natAbs.mul hn)]
  ring

theorem oldAmplitude_onRay {Ω : Type*} {N : ℕ} (hN : Odd N)
    (w : Ω → ℕ → ℂ) (C : Ω → ℂ) (t : Ω → ℝ) {ε : ℤ} (he : Odd ε) :
    onRay (channelCoeff (fun i => oldAmplitude N (w i) (C i) (t i)) ε t)
      (fun i => continuousEigen (t i)) := by
  intro i n hn j
  rw [channelCoeff,channelCoeff,oldAmplitude_shift hN _ _ _ he hn,
    map_mul,Complex.conj_ofReal,mul_div_assoc]

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R7SpecDilation

-/
section
open MeasureTheory
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

def circleMode (F : ℝ → ℂ) (m : ℤ) := ∫ x in (0:ℝ)..1, F x * cuspPhase (-m) x

theorem cuspPhase_period (m : ℤ) : Function.Periodic (cuspPhase m) 1 := by
  intro x
  rw [cuspPhase,cuspPhase,Complex.ofReal_add,Complex.ofReal_one,mul_add,mul_one,
    Complex.exp_add,mul_comm _ (m:ℂ),Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem cuspPhase_root {d : ℕ} (hd : 0 < d) {m : ℤ} (hm : ¬d ∣ m.natAbs) :
    cuspPhase (-m) (1/(d:ℝ)) ≠ 1 := by
  intro h
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp h
  push_cast at hk
  have hp : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hq : (2:ℂ)*Real.pi*Complex.I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hh : (m:ℂ) = (d:ℂ) * -(k:ℂ) := by
    apply mul_left_cancel₀ hq
    rw [← mul_div_assoc,mul_one,div_eq_iff hp] at hk
    linear_combination -hk
  apply hm
  apply Int.natCast_dvd.mp
  exact ⟨-k, by exact_mod_cast hh⟩

theorem circleMode_zero {d : ℕ} (hd : 0 < d) {m : ℤ} (hm : ¬d ∣ m.natAbs)
    {F : ℝ → ℂ} (hp : Function.Periodic F 1) :
    circleMode (fun x => F (d*x)) m = 0 := by
  let G := fun x : ℝ => F (d*x) * cuspPhase (-m) x
  let α := cuspPhase (-m) (1/(d:ℝ))
  have he (x : ℝ) : G (x+1/d) = G x * α := by
    have hd' : (d:ℝ) ≠ 0 := by positivity
    unfold G α
    rw [mul_add,mul_one_div,div_self hd',hp,cuspPhase,Complex.ofReal_add,
      mul_add,Complex.exp_add,← mul_assoc]
    rfl
  have hg : Function.Periodic G 1 := by
    intro x
    unfold G
    rw [mul_add,mul_one,(cuspPhase_period _ x)]
    have h := hp.nsmul d ((d:ℝ)*x)
    rw [nsmul_eq_mul,mul_one] at h
    rw [h]
  change (∫ x in (0:ℝ)..1, G x) = 0
  have h : (∫ x in (0:ℝ)..1, G x) * α = ∫ x in (0:ℝ)..1, G x := by
    rw [← intervalIntegral.integral_mul_const]
    simp_rw [← he]
    rw [intervalIntegral.integral_comp_add_right]
    simpa only [zero_add,add_comm (1:ℝ)] using hg.intervalIntegral_add_eq (1/d) 0
  by_contra hh
  exact cuspPhase_root hd hm (mul_left_cancel₀ hh (h.trans (mul_one _).symm))

theorem circleMode_mul {d : ℕ} (hd : 0 < d) (m : ℤ)
    {F : ℝ → ℂ} (hc : Continuous F) (hp : Function.Periodic F 1) :
    circleMode (fun x => F (d*x)) (d*m) = circleMode F m := by
  let G := fun x => F x * cuspPhase (-m) x
  have hg : Function.Periodic G 1 := hp.mul (cuspPhase_period _)
  have hgc : Continuous G := hc.mul (by unfold cuspPhase; fun_prop)
  have h₁ (x : ℝ) : F (d*x) * cuspPhase (-(d*m)) x = G (d*x) := by
    unfold G cuspPhase
    push_cast
    congr 2
    ring
  have he := hg.intervalIntegral_add_zsmul_eq d 0 (fun _ _ => hgc.intervalIntegrable _ _)
  simp only [zsmul_eq_mul,Int.cast_natCast,mul_one,zero_add] at he
  unfold circleMode
  simp_rw [h₁]
  rw [intervalIntegral.integral_comp_mul_left _ (by positivity : (d:ℝ) ≠ 0),mul_zero,mul_one,he,
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast hd.ne' : (d:ℂ) ≠ 0),one_mul]

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R7SpecPermutation

-/
section
open Matrix
open scoped UpperHalfPlane MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

def oldformDilate (d : ℕ) (hd : 0 < d) (z : ℍ) : ℍ :=
  ⟨(d : ℂ) * z, by rw [Complex.mul_im]; simp; positivity⟩

def oldform_realGL (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det ≠ 0) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (M.map (Int.castRingHom ℝ)) (by
    change ((Int.castRingHom ℝ).mapMatrix M).det ≠ 0
    rw [← RingHom.map_det]
    change (M.det : ℝ) ≠ 0
    exact_mod_cast hM)

theorem oldform_realGL_mul (M P : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det ≠ 0) (hP : P.det ≠ 0) :
    oldform_realGL (M * P) (by rw [Matrix.det_mul]; exact mul_ne_zero hM hP) =
      oldform_realGL M hM * oldform_realGL P hP := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change (M * P).map (Int.castRingHom ℝ) i j = (M.map (Int.castRingHom ℝ) * P.map (Int.castRingHom ℝ)) i j
  rw [Matrix.map_mul]

theorem oldform_realGL_SL (U : SL(2, ℤ)) (z : ℍ) :
    oldform_realGL U.val (U.property.symm ▸ one_ne_zero) • z = U • z := by
  change oldform_realGL U.val _ • z = Matrix.SpecialLinearGroup.mapGL ℝ U • z
  congr 1
  ext i j
  rfl

  
def oldformAffine (r b : ℝ) (hr : 0 < r) (z : ℍ) : ℍ :=
  ⟨(r : ℂ) * z + (b : ℂ), by
    rw [Complex.add_im, Complex.ofReal_im, add_zero, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos hr z.im_pos⟩

@[simp] theorem oldformAffine_im (r b : ℝ) (hr : 0 < r) (z : ℍ) : (oldformAffine r b hr z).im = r * z.im := by
  change ((r : ℂ) * (z : ℂ) + (b : ℂ)).im = _
  rw [Complex.add_im, Complex.ofReal_im, add_zero, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rfl

theorem oldform_realGL_upperTriangular (a b d : ℤ) (ha : 0 < a) (hd : 0 < d) (z : ℍ) :
    oldform_realGL !![a, b; 0, d] (by rw [Matrix.det_fin_two]; simpa using mul_ne_zero ha.ne' hd.ne') • z =
      oldformAffine ((a : ℝ) / d) ((b : ℝ) / d) (by positivity) z := by
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; 0, d]
  have hM : 0 < M.det := by
    rw [Matrix.det_fin_two]
    simpa only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one,
      mul_zero, sub_zero] using mul_pos ha hd
  let G := oldform_realGL M hM.ne'
  have hG : 0 < G.det.val := by
    change (0 : ℝ) < ((Int.castRingHom ℝ).mapMatrix M).det
    rw [← RingHom.map_det]
    change (0 : ℝ) < (M.det : ℝ)
    exact_mod_cast hM
  change G • z = _
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul_of_det_pos hG]
  change ((a : ℂ) * (z : ℂ) + (b : ℂ)) / (0 * (z : ℂ) + (d : ℂ)) = _
  change _ = (((a : ℝ) / d : ℝ) : ℂ) * (z : ℂ) + (((b : ℝ) / d : ℝ) : ℂ)
  simp only [zero_mul, zero_add, div_eq_mul_inv]
  push_cast
  ring

private theorem oldform_realGL_diagonal (d : ℕ) (hd : 0 < d) (z : ℍ) :
    oldform_realGL !![(d : ℤ), 0; 0, 1] (by rw [Matrix.det_fin_two]; simpa using (show (d : ℤ) ≠ 0 by exact_mod_cast hd.ne')) • z =
      oldformDilate d hd z := by
  rw [oldform_realGL_upperTriangular (d : ℤ) 0 1 (by exact_mod_cast hd) (by norm_num)]
  apply UpperHalfPlane.ext
  simp [oldformAffine, oldformDilate]

def dyadicAtkinLehnerMatrix (r s a b c d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![r * a, b; r * s * c, r * d]

theorem det_dyadicAtkinLehnerMatrix {r s a b c d : ℤ}
    (had : r * a * d - s * b * c = 1) :
    (dyadicAtkinLehnerMatrix r s a b c d).det = r := by
  rw [Matrix.det_fin_two]
  change (r * a) * (r * d) - b * (r * s * c) = r
  linear_combination r * had

def dyadicAtkinLehnerGL {r s a b c d : ℤ} (hr : r ≠ 0) (had : r * a * d - s * b * c = 1) :
    GL (Fin 2) ℝ :=
  oldform_realGL (dyadicAtkinLehnerMatrix r s a b c d)
    (by rw [det_dyadicAtkinLehnerMatrix had]; exact hr)

def atkinLehnerDifferenceDivisor (r u : ℕ) : ℕ :=
  (r / Nat.gcd r u) * (u / Nat.gcd r u)

private theorem oldform_realGL_smul_intMatrix (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hM : M.det ≠ 0) {q : ℤ} (hq : 0 < q) (hs : (q • M).det ≠ 0) (z : ℍ) :
    oldform_realGL (q • M) hs • z = oldform_realGL M hM • z := by
  let Q : Matrix (Fin 2) (Fin 2) ℤ := !![q, 0; 0, q]
  have hQ : Q.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    change q * q - 0 * 0 ≠ 0
    simpa using mul_ne_zero hq.ne' hq.ne'
  have hQM : Q * M = q • M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
  have hGL : oldform_realGL (q • M) hs = oldform_realGL Q hQ * oldform_realGL M hM := by
    rw [← oldform_realGL_mul]
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    exact congrArg (fun P : Matrix (Fin 2) (Fin 2) ℤ => (P i j : ℝ)) hQM.symm
  rw [hGL, mul_smul]
  have hh := oldform_realGL_upperTriangular q 0 q hq hq (oldform_realGL M hM • z)
  change oldform_realGL Q hQ • (oldform_realGL M hM • z) = _ at hh
  rw [hh]
  apply UpperHalfPlane.ext
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simp [oldformAffine, div_self hqR]

theorem oldformDilate_atkinLehner_exact_permutation {r s n : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hCoprime : r.Coprime s) (hDiv : n ∣ r * s) {a b c d : ℤ}
    (hW : (r : ℤ) * a * d - (s : ℤ) * b * c = 1) :
    let q := atkinLehnerDifferenceDivisor n r
    let hn := Nat.pos_of_dvd_of_pos hDiv (mul_pos hr hs)
    ∃ (hq : 0 < q) (A : SL(2, ℤ)), q ∣ r * s ∧ ∀ z : ℍ,
      oldformDilate n hn (dyadicAtkinLehnerGL (by exact_mod_cast hr.ne') hW • z) =
        A • oldformDilate q hq z := by
  let g := Nat.gcd n r
  let p := n / g
  let t := r / g
  let q := atkinLehnerDifferenceDivisor n r
  have hn := Nat.pos_of_dvd_of_pos hDiv (mul_pos hr hs)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn
  have hp : 0 < p := Nat.div_pos (Nat.gcd_le_left _ hn) hg
  have ht : 0 < t := Nat.div_pos (Nat.gcd_le_right _ hr) hg
  have hq : 0 < q := mul_pos hp ht
  have hgn : g * p = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hgr : g * t = r := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hgcd : g * Nat.gcd n s = n := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hCoprime).mpr hDiv
  have hp' : p = Nat.gcd n s := Nat.eq_of_mul_eq_mul_left hg (hgn.trans hgcd.symm)
  have hpS : p ∣ s := hp' ▸ Nat.gcd_dvd_right n s
  have htR : t ∣ r := ⟨g, by rw [mul_comm, hgr]⟩
  have hqN : q ∣ r * s := by
    change p * t ∣ r * s
    rw [mul_comm p t]
    exact Nat.mul_dvd_mul htR hpS
  let X : Matrix (Fin 2) (Fin 2) ℤ := !![(n : ℤ), 0; 0, 1]
  let W := dyadicAtkinLehnerMatrix r s a b c d
  let B : Matrix (Fin 2) (Fin 2) ℤ := !![(g : ℤ) * a, (p : ℤ) * b; ((s / p : ℕ) : ℤ) * c, (t : ℤ) * d]
  let J : Matrix (Fin 2) (Fin 2) ℤ := !![(q : ℤ), 0; 0, 1]
  have hnZ : (g : ℤ) * p = n := by exact_mod_cast hgn
  have hrZ : (g : ℤ) * t = r := by exact_mod_cast hgr
  have hqZ : (q : ℤ) = (p : ℤ) * t := by norm_cast
  have hsZ : (p : ℤ) * ((s / p : ℕ) : ℤ) = (s : ℤ) := by exact_mod_cast Nat.mul_div_cancel' hpS
  have hsDiv : (p : ℤ) * ((s : ℤ) / (p : ℤ)) = (s : ℤ) := by simpa using hsZ
  have hMat : X * W = (g : ℤ) • (B * J) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, W, B, J, dyadicAtkinLehnerMatrix, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.smul_apply] <;>
      (try rw [← hnZ]) <;> (try rw [← hrZ]) <;> (try rw [hqZ]) <;>
      first | (solve | ring) | linear_combination -((g : ℤ) * t * c) * hsDiv
  have hXD : X.det = n := by simp [X, Matrix.det_fin_two]
  have hJD : J.det = q := by simp [J, Matrix.det_fin_two]
  have hWD : W.det = r := det_dyadicAtkinLehnerMatrix hW
  have hXZ : X.det ≠ 0 := by rw [hXD]; exact_mod_cast hn.ne'
  have hJZ : J.det ≠ 0 := by rw [hJD]; exact_mod_cast hq.ne'
  have hWZ : W.det ≠ 0 := by rw [hWD]; exact_mod_cast hr.ne'
  have hgZ : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hQZ : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hD := congrArg Matrix.det hMat
  rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, hXD, hWD, hJD] at hD
  have hnr : (n : ℤ) * r = (g : ℤ) ^ 2 * q := by rw [← hnZ, ← hrZ, hqZ]; ring
  rw [hnr] at hD
  have hD' := mul_left_cancel₀ (pow_ne_zero 2 hgZ) hD
  have hBD : B.det = 1 := (mul_right_cancel₀ hQZ (show (1 : ℤ) * q = B.det * q by simpa using hD')).symm
  have hBZ : B.det ≠ 0 := hBD ▸ one_ne_zero
  let A : SL(2, ℤ) := ⟨B, hBD⟩
  refine ⟨hq, A, hqN, fun z => ?_⟩
  have hL := oldform_realGL_diagonal n hn (oldform_realGL W hWZ • z)
  change oldform_realGL X hXZ • (oldform_realGL W hWZ • z) =
    oldformDilate n hn (oldform_realGL W hWZ • z) at hL
  change oldformDilate n hn (oldform_realGL W hWZ • z) = _
  rw [← hL, ← mul_smul, ← oldform_realGL_mul]
  have hBJ : (B * J).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hBZ hJZ
  have hScale : ((g : ℤ) • (B * J)).det ≠ 0 := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hgZ) hBJ
  have hGL : oldform_realGL (X * W) (by rw [Matrix.det_mul]; exact mul_ne_zero hXZ hWZ) =
      oldform_realGL ((g : ℤ) • (B * J)) hScale := by
    apply Matrix.GeneralLinearGroup.ext
    intro i k
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => (M i k : ℝ)) hMat
  rw [hGL, oldform_realGL_smul_intMatrix (B * J) hBJ (by exact_mod_cast hg) hScale,
    oldform_realGL_mul B J hBZ hJZ, mul_smul]
  change oldform_realGL A.val hBZ • (oldform_realGL J hJZ • z) = _
  rw [oldform_realGL_SL A, oldform_realGL_diagonal q hq]

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R7SpecMode

-/
section
open Matrix MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

def modeKernel (t : ℝ) (m : ℤ) (y : ℝ) : ℂ :=
  ((Real.sqrt y * maassBesselKDerivative t 0 (2*Real.pi*|(m:ℝ)| *y) : ℝ) : ℂ)

structure unitaryLevelOne (F : ℍ → ℂ) (C : ℂ) (t : ℝ) : Prop where
  cont : Continuous F
  modular : ∀ (A : SL(2,ℤ)) z, F (A • z) = F z
  expansion : ∀ m : ℤ, m ≠ 0 → ∀ y, 0 < y →
    horizontal F m y = levelOneMode C t m.natAbs * modeKernel t m y

variable {F : ℍ → ℂ} {C : ℂ} {t : ℝ}

theorem unitaryLevelOne.periodic (h : unitaryLevelOne F C t) {y : ℝ} (hy : 0 < y) :
    Function.Periodic (fun x => F (upperFromCoordinates (x,y))) 1 := by
  intro x
  have he : upperFromCoordinates (x+1,y) = ModularGroup.T ^ (1:ℤ) • upperFromCoordinates (x,y) := by
    apply UpperHalfPlane.ext_re_im
    · rw [ModularGroup.re_T_zpow_smul]
      simp [upperFromCoordinates,UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨x,y⟩) hy,
        UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨x+1,y⟩) hy]
    · rw [ModularGroup.im_T_zpow_smul]
      simp [upperFromCoordinates,UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨x,y⟩) hy,
        UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨x+1,y⟩) hy]
  dsimp only
  rw [he,h.modular]

theorem oldformDilate_coor {d : ℕ} (hd : 0 < d) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    oldformDilate d hd (upperFromCoordinates (x,y)) =
      upperFromCoordinates (d*x,d*y) := by
  have hp : 0 < (d:ℝ)*y := by positivity
  unfold upperFromCoordinates
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨x,y⟩) hy,
    UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨d*x,d*y⟩) hp]
  apply UpperHalfPlane.ext
  change (d:ℂ) * ⟨x,y⟩ = ⟨d*x,d*y⟩
  apply Complex.ext <;> simp

theorem oldformDilate_cont {d : ℕ} (hd : 0 < d) : Continuous (oldformDilate d hd) := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  exact continuous_const.mul UpperHalfPlane.continuous_coe

theorem circleMode_horizontal (f : ℍ → ℂ) (m : ℤ) (y : ℝ) :
    horizontal f m y = circleMode (fun x => f (upperFromCoordinates (x,y))) m := by
  rw [horizontal,circleMode,intervalIntegral.integral_of_le zero_le_one,integral_Ico_eq_integral_Ioc]

theorem modeKernel_mul (t : ℝ) (m : ℤ) (d : ℕ) (y : ℝ) :
    modeKernel t m (d*y) = (Real.sqrt (d:ℝ):ℂ) * modeKernel t (d*m) y := by
  rw [modeKernel,modeKernel,Real.sqrt_mul (by positivity),Int.cast_mul,Int.cast_natCast,
    abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ d)]
  rw [show 2*Real.pi*((d:ℝ)*|(m:ℝ)|)*y = 2*Real.pi*|(m:ℝ)| *(d*y) by ring,
    ← Complex.ofReal_mul,mul_assoc]

theorem unitaryLevelOne.dilate (h : unitaryLevelOne F C t)
    {d : ℕ} (hd : 0 < d) {m : ℤ} (hm : m ≠ 0) {y : ℝ} (hy : 0 < y) :
    horizontal (fun z => F (oldformDilate d hd z)) m y =
      dilatedMode C t d m.natAbs * modeKernel t m y := by
  rw [circleMode_horizontal]
  simp_rw [oldformDilate_coor hd _ hy]
  have hp : 0 < (d:ℝ)*y := by positivity
  by_cases hdv : d ∣ m.natAbs
  · rw [dilatedMode,ite_eq_left hdv]
    obtain ⟨k,rfl⟩ := Int.natCast_dvd.mpr hdv
    have hk : k ≠ 0 := fun he => hm (by rw [he,mul_zero])
    rw [circleMode_mul (F := fun x => F (upperFromCoordinates (x,d*y))) hd k (h.cont.comp (continuous_horocycle hp)) (h.periodic hp),
      ← circleMode_horizontal,h.expansion k hk _ hp,modeKernel_mul,Int.natAbs_mul,
      Int.natAbs_natCast,Nat.mul_div_cancel_left _ hd]
    ring
  rw [circleMode_zero hd hdv (h.periodic hp),dilatedMode,ite_eq_right hdv,zero_mul]

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R7SpecSpan

-/
section
open Finset Matrix
open scoped UpperHalfPlane MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

def oldSpan (N : ℕ) (F f : ℍ → ℂ) : Prop :=
  ∃ (q : N.divisors → ℕ) (w : N.divisors → ℂ) (hq : ∀ i, 0 < q i),
    (∀ i, q i ∣ N) ∧ f = maassPacket (fun i z => F (oldformDilate (q i) (hq i) z)) w

variable {N : ℕ} {F f : ℍ → ℂ} {C : ℂ} {t : ℝ}

theorem oldSpan.of_quotients (hN : 0 < N) (w : N.divisors → ℂ) {D : ℂ} (hD : D ≠ 0)
    (he : ∀ z, D * f z = ∑ i : N.divisors, w i * F (oldformDilate (N/i.val)
      (Nat.div_pos (Nat.le_of_dvd hN (Nat.dvd_of_mem_divisors i.property))
        (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors i.property) hN)) z)) :
    oldSpan N F f := by
  let q (i : N.divisors) := N / i.val
  have hq (i : N.divisors) : 0 < q i := Nat.div_pos
    (Nat.le_of_dvd hN (Nat.dvd_of_mem_divisors i.property))
    (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors i.property) hN)
  refine ⟨q,fun i => w i / D,hq,fun i => Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors i.property),?_⟩
  funext z
  apply mul_left_cancel₀ hD
  rw [he,maassPacket,mul_sum]
  apply sum_congr rfl
  intro i _
  dsimp only [q]
  field_simp

theorem oldSpan.atkin (hf : oldSpan N F f) (hF : unitaryLevelOne F C t)
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (hL : r*s = N) (hc : r.Coprime s)
    {a b c d : ℤ} (hW : (r:ℤ)*a*d-(s:ℤ)*b*c=1) :
    oldSpan N F (fun z => f (dyadicAtkinLehnerGL (by exact_mod_cast hr.ne') hW • z)) := by
  obtain ⟨q,w,hq,hd,rfl⟩ := hf
  let p (i : N.divisors) := atkinLehnerDifferenceDivisor (q i) r
  have ht (i : N.divisors) := oldformDilate_atkinLehner_exact_permutation hr hs hc
    (show q i ∣ r*s by rw [hL]; exact hd i) hW
  choose hp A hd' hA using ht
  refine ⟨p,w,hp,fun i => by rw [← hL]; exact hd' i,?_⟩
  funext z
  unfold maassPacket
  apply sum_congr rfl
  intro i _
  dsimp only [p]
  rw [hA i z,hF.modular]

theorem modeKernel_nonzero (t : ℝ) {m : ℤ} (hm : m ≠ 0) :
    ∃ y : ℝ, 0 < y ∧ modeKernel t m y ≠ 0 := by
  let Y := 8*(1+|t|)^2
  let L := 2*Real.pi*|(m:ℝ)|
  have hY : 0 < Y := by unfold Y; positivity
  have hL : 0 < L := by
    unfold L
    have h : (m:ℝ) ≠ 0 := by exact_mod_cast hm
    positivity
  have hy : 0 < Y/L := by positivity
  have hK : 0 < maassBesselKDerivative t 0 Y := by
    have h := maassBesselKDerivative_zero_compact_lower (abs_nonneg t) (le_refl |t|) (le_refl Y)
    exact lt_of_lt_of_le (by positivity) h
  refine ⟨Y/L,hy,?_⟩
  unfold modeKernel
  rw [show 2*Real.pi*|(m:ℝ)| * (Y/L) = Y from mul_div_cancel₀ Y hL.ne']
  exact_mod_cast (mul_pos (Real.sqrt_pos.mpr hy) hK).ne'

theorem oldSpan.coeff (hf : oldSpan N F f) (hF : unitaryLevelOne F C t)
    {A : ℤ → ℂ} (ha : ∀ m : ℤ, m ≠ 0 → ∀ y, 0 < y →
      horizontal f m y = A m * modeKernel t m y) :
    ∃ (q : N.divisors → ℕ) (w : N.divisors → ℂ), (∀ i, q i ∣ N) ∧
      ∀ m : ℤ, m ≠ 0 → A m = ∑ i, w i * dilatedMode C t (q i) m.natAbs := by
  obtain ⟨q,w,hq,hd,rfl⟩ := hf
  refine ⟨q,w,hd,?_⟩
  intro m hm
  obtain ⟨y,hy,hk⟩ := modeKernel_nonzero t hm
  apply mul_right_cancel₀ hk
  rw [← ha m hm y hy, horizontal_packet (f := fun i z => F (oldformDilate (q i) (hq i) z))
    (fun i => hF.cont.comp (oldformDilate_cont (hq i))) w m hy,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [hF.dilate (hq i) hm hy,mul_assoc]

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R7SpecExact

-/
section
open Finset
open scoped UpperHalfPlane ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

def unitaryChannel (N : ℕ) (A : ℤ → ℂ) (t : ℝ) : Prop :=
  ∃ (F f : ℍ → ℂ) (C : ℂ), unitaryLevelOne F C t ∧ oldSpan N F f ∧
    ∀ m : ℤ, m ≠ 0 → ∀ y, 0 < y → horizontal f m y = A m * modeKernel t m y

variable {N : ℕ} {A : ℤ → ℂ} {t : ℝ}

theorem unitaryChannel.of_two_cusp
    {F f : ℍ → ℂ} {C : ℂ} (hF : unitaryLevelOne F C t) (hf : oldSpan N F f)
    {r s u v : ℕ} (hr : 0 < r) (hs : 0 < s) (hu : 0 < u) (hv : 0 < v)
    (hL : r*s = N) (hR : u*v = N) (hc : r.Coprime s) (hc' : u.Coprime v)
    {a b c d e g h j : ℤ} (hW : (r:ℤ)*a*d-(s:ℤ)*b*c=1) (hU : (u:ℤ)*e*j-(v:ℤ)*g*h=1)
    (ha : ∀ m : ℤ, m ≠ 0 → ∀ y, 0 < y →
      let W := dyadicAtkinLehnerGL (by exact_mod_cast hr.ne') hW
      let U := dyadicAtkinLehnerGL (by exact_mod_cast hu.ne') hU
      orbitFourier (fun x => f (U • (W • upperFromCoordinates (x,y)))) m = A m * modeKernel t m y) :
    unitaryChannel N A t := by
  have h₁ := hf.atkin hF hu hv hR hc' hU
  refine ⟨F,_,C,hF,h₁.atkin hF hr hs hL hc hW,?_⟩
  intro m hm y hy
  rw [horizontal_orbit]
  exact ha m hm y hy

theorem unitaryChannel.shift (h : unitaryChannel N A t) (hN : Odd N)
    {ε : ℤ} (he : Odd ε) {n : ℕ} (hn : Odd n) (j : ℕ) :
    A (ε*((2^j*n:ℕ):ℤ)) = (heckePrimePower (continuousEigen t) j : ℂ) * A (ε*n) := by
  obtain ⟨F,f,C,hF,hf,ha⟩ := h
  obtain ⟨q,w,hq,hEq⟩ := hf.coeff hF ha
  have hε : ε ≠ 0 := by obtain ⟨_,h⟩ := he; omega
  have hn' : n ≠ 0 := by obtain ⟨_,h⟩ := hn; omega
  rw [hEq _ (mul_ne_zero hε (by exact_mod_cast mul_ne_zero (by positivity) hn')),
    hEq _ (mul_ne_zero hε (by exact_mod_cast hn')),mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,
    mul_left_comm ε.natAbs,dilatedMode_shift C t
      (hN.of_dvd_nat (hq i)) (he.natAbs.mul hn)]
  ring

theorem unitaryChannel.onRay {Ω : Type*} (hN : Odd N)
    {A : Ω → ℤ → ℂ} {t : Ω → ℝ} (h : ∀ i, unitaryChannel N (A i) (t i))
    {ε : ℤ} (he : Odd ε) :
    BilateralLocal.onRay (channelCoeff A ε t) (fun i => continuousEigen (t i)) := by
  intro i n hn j
  rw [channelCoeff,channelCoeff,(h i).shift hN he hn,map_mul,Complex.conj_ofReal,mul_div_assoc]

theorem continuousEigen_bound {θ : ℝ} (t : ℝ) :
    |continuousEigen t| ≤ (2:ℝ)^θ + ((2:ℝ)^θ)⁻¹ := by
  have hp : 0 < (2:ℝ)^θ := by positivity
  refine (continuousEigen_abs t).trans ?_
  rw [← mul_le_mul_iff_right₀ hp,mul_add,mul_inv_cancel₀ hp.ne']
  nlinarith [sq_nonneg ((2:ℝ)^θ-1)]

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R7SpecCharacter

-/
section
open Finset
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

variable {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)

def twistedPower : ArithmeticFunction ℂ :=
  ⟨fun n => χ (n:ZMod q) * powerI t n, by simp⟩

theorem twistedPower_apply (n : ℕ) : twistedPower χ t n = χ (n:ZMod q) * powerI t n := rfl

theorem mult_twistedPower : (twistedPower χ t).IsMultiplicative := by
  refine ⟨by simp [twistedPower_apply,(mult_powerI t).map_one],?_⟩
  intro m n hmn
  rw [twistedPower_apply,twistedPower_apply,twistedPower_apply,Nat.cast_mul,map_mul,
    (mult_powerI t).map_mul_of_coprime hmn]
  ring

theorem twistedPower_pow (j : ℕ) : twistedPower χ t (2^j) = twistedPower χ t 2 ^ j := by
  rw [twistedPower_apply,twistedPower_apply,Nat.cast_pow,map_pow,powerI_pow,mul_pow]

def twistedDivisor := twistedPower χ t * twistedPower χ⁻¹ (-t)

def twistedEigen : ℝ := 2 * (twistedPower χ t 2).re

theorem twistedPower_two_norm (hq : Odd q) : ‖twistedPower χ t 2‖ = 1 := by
  have hu : IsUnit ((2:ℕ):ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr hq.coprime_two_left
  have hχ : ‖χ ((2:ℕ):ZMod q)‖ = 1 := χ.unit_norm_eq_one hu.unit
  rw [twistedPower_apply,norm_mul,hχ,one_mul,powerI_pos _ (by decide),
    Complex.norm_natCast_cpow_of_pos (by decide)]
  simp

theorem twistedPower_two_conj (hq : Odd q) :
    twistedPower χ⁻¹ (-t) 2 = conj (twistedPower χ t 2) := by
  rw [← Complex.inv_eq_conj (twistedPower_two_norm χ t hq),twistedPower_apply,
    twistedPower_apply,MulChar.inv_apply_eq_inv',mul_inv_rev,mul_comm _ ((χ ((2:ℕ):ZMod q))⁻¹),powerI_pos _ (by decide),
    powerI_pos _ (by decide),Complex.ofReal_neg,neg_mul,Complex.cpow_neg]

theorem twistedEigen_abs (hq : Odd q) : |twistedEigen χ t| ≤ 2 := by
  rw [twistedEigen,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_of_le_one_right (by norm_num) ((Complex.abs_re_le_norm _).trans_eq
    (twistedPower_two_norm χ t hq))

theorem twistedEigen_dual (hq : Odd q) : twistedEigen χ⁻¹ (-t) = twistedEigen χ t := by
  rw [twistedEigen,twistedPower_two_conj χ t hq,Complex.conj_re]
  rfl

theorem twistedDivisor_dual : twistedDivisor χ⁻¹ (-t) = twistedDivisor χ t := by
  rw [twistedDivisor,inv_inv,neg_neg,mul_comm]
  rfl

theorem twistedDivisor_two (hq : Odd q) (j : ℕ) :
    twistedDivisor χ t (2^j) = (heckePrimePower (twistedEigen χ t) j : ℂ) := by
  have h₁ : twistedPower χ t 2 * twistedPower χ⁻¹ (-t) 2 = 1 := by
    rw [twistedPower_two_conj χ t hq,Complex.mul_conj,← Complex.sq_norm,
      twistedPower_two_norm χ t hq,one_pow,Complex.ofReal_one]
  have h₂ : twistedPower χ t 2 + twistedPower χ⁻¹ (-t) 2 = (twistedEigen χ t : ℂ) := by
    rw [twistedPower_two_conj χ t hq,Complex.add_conj]
    rfl
  rw [← satakeSum_eq_heckePrimePower h₁ h₂,twistedDivisor,ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => twistedPower χ t a * twistedPower χ⁻¹ (-t) b),
    Nat.sum_divisors_prime_pow Nat.prime_two,satakeSum]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [Nat.pow_div h (by decide : 0 < 2),twistedPower_pow,twistedPower_pow]

theorem twistedDivisor_shift (hq : Odd q) {n : ℕ} (hn : Odd n) (j : ℕ) :
    twistedDivisor χ t (2^j*n) =
      (heckePrimePower (twistedEigen χ t) j : ℂ) * twistedDivisor χ t n := by
  have hm : (twistedDivisor χ t).IsMultiplicative :=
    (mult_twistedPower χ t).mul (mult_twistedPower χ⁻¹ (-t))
  rw [hm.map_mul_of_coprime (hn.coprime_two_left.pow_left j),twistedDivisor_two χ t hq]

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R7SpecTwists

-/
section
open Finset
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

variable {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)

theorem twistedDivisor_formula [NeZero q] (n : ℕ) :
    twistedDivisor χ t n = ∑ p ∈ n.divisorsAntidiagonal,
      χ (p.1 : ZMod q) * conj (χ (p.2 : ZMod q)) *
        (((p.1:ℝ):ℂ) / ((p.2:ℝ):ℂ))^((t:ℂ)*Complex.I) := by
  rw [twistedDivisor,ArithmeticFunction.mul_apply]
  apply sum_congr rfl
  intro p hp
  obtain ⟨he,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  have ha : 0 < p.1 := Nat.pos_of_ne_zero (fun h => hn (by rw [← he,h,zero_mul]))
  have hb : 0 < p.2 := Nat.pos_of_ne_zero (fun h => hn (by rw [← he,h,mul_zero]))
  have hc : conj (χ (p.2 : ZMod q)) = χ⁻¹ (p.2 : ZMod q) := MulChar.star_apply' _ _
  rw [twistedPower_apply,twistedPower_apply,powerI_pos _ ha,powerI_pos _ hb,
    Complex.div_cpow_ofReal_nonneg (by positivity) (by positivity),hc,
    Complex.ofReal_natCast,Complex.ofReal_natCast,Complex.ofReal_neg,neg_mul,Complex.cpow_neg]
  ring

def twistedDilate (d n : ℕ) : ℂ :=
  if d ∣ n then (Real.sqrt (d:ℝ) : ℂ) * twistedDivisor χ t (n/d) else 0

theorem twistedDilate_shift (hq : Odd q) {d n : ℕ} (hd : Odd d) (hn : Odd n) (j : ℕ) :
    twistedDilate χ t d (2^j*n) =
      (heckePrimePower (twistedEigen χ t) j : ℂ) * twistedDilate χ t d n := by
  by_cases h : d ∣ n
  · have ho : Odd (n/d) := hn.of_dvd_nat (Nat.div_dvd_of_dvd h)
    rw [twistedDilate,twistedDilate,ite_eq_left h,ite_eq_left (dvd_mul_of_dvd_right h _),
      Nat.mul_div_assoc _ h,twistedDivisor_shift χ t hq ho]
    ring
  have hp := (Nat.coprime_two_right.mpr hd).pow_right j
  have h' : ¬ d ∣ 2^j * n := fun h₀ => h (hp.dvd_of_dvd_mul_left h₀)
  simp [twistedDilate,h,h']

def twistedOld (N : ℕ) (w : ℕ → ℤ → ℂ) (m : ℤ) :=
  ∑ d ∈ N.divisors, w d m.sign * twistedDilate χ t d m.natAbs

theorem twistedOld_dual (N : ℕ) (w : ℕ → ℤ → ℂ) :
    twistedOld χ⁻¹ (-t) N w = twistedOld χ t N w := by
  funext m
  simp only [twistedOld,twistedDilate,twistedDivisor_dual]

theorem twistedOld_shift {N : ℕ} (hN : Odd N) (hq : Odd q) (w : ℕ → ℤ → ℂ)
    {m : ℤ} (hm : Odd m) (j : ℕ) :
    twistedOld χ t N w (2^j*m) =
      (heckePrimePower (twistedEigen χ t) j : ℂ) * twistedOld χ t N w m := by
  have hsg : ((2:ℤ)^j*m).sign = m.sign := by
    rcases lt_trichotomy m 0 with h | h | h
    · rw [Int.sign_eq_neg_one_of_neg h,Int.sign_eq_neg_one_of_neg (mul_neg_of_pos_of_neg (by positivity) h)]
    · simp [h]
    · rw [Int.sign_eq_one_of_pos h,Int.sign_eq_one_of_pos (by positivity)]
  rw [twistedOld,twistedOld,mul_sum]
  apply sum_congr rfl
  intro d hd
  rw [hsg,Int.natAbs_mul,Int.natAbs_pow,show (2:ℤ).natAbs = 2 by rfl,
    twistedDilate_shift χ t hq (hN.of_dvd_nat (Nat.dvd_of_mem_divisors hd)) hm.natAbs]
  ring

theorem twistedOld_onRay {Ω : Type*} {N : ℕ} (hN : Odd N)
    {q : Ω → ℕ} (hq : ∀ i, q i ^ 2 ∣ N) (χ : ∀ i, DirichletCharacter ℂ (q i))
    (w : Ω → ℕ → ℤ → ℂ) (t : Ω → ℝ) {ε : ℤ} (he : Odd ε) :
    onRay (channelCoeff (fun i => twistedOld (χ i) (t i) N (w i)) ε t)
      (fun i => twistedEigen (χ i) (t i)) := by
  intro i n hn j
  have hod : Odd (q i) := hN.of_dvd_nat ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (hq i))
  rw [channelCoeff,channelCoeff,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_left_comm ε,
    twistedOld_shift _ _ hN hod _ (he.mul ((Int.odd_natCast _).mpr hn)),map_mul,
    Complex.conj_ofReal,mul_div_assoc]

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R7SpecTransport

-/
section
open Finset Matrix
open scoped MatrixGroups UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section
private theorem cancel_scalar_matrix {r : ℤ} (hr : r ≠ 0)
    {A B : Matrix (Fin 2) (Fin 2) ℤ} (h : r • A = r • B) : A = B := by
  ext i j
  have hij : r * A i j = r * B i j := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M i j) h
  exact mul_left_cancel₀ hr hij

 
 
theorem dyadicAtkinLehner_conjugate {r s a b c d : ℤ} (hr : r ≠ 0)
    (had : r * a * d - s * b * c = 1) (X : Matrix (Fin 2) (Fin 2) ℤ)
    (hX : r * s ∣ X 1 0) :
    ∃ Y : Matrix (Fin 2) (Fin 2) ℤ,
      r * s ∣ Y 1 0 ∧ Y.det = X.det ∧
        X * dyadicAtkinLehnerMatrix r s a b c d = dyadicAtkinLehnerMatrix r s a b c d * Y := by
  obtain ⟨z, hz⟩ := hX
  let x := X 0 0
  let y := X 0 1
  let t := X 1 1
  let W := dyadicAtkinLehnerMatrix r s a b c d
  let Y : Matrix (Fin 2) (Fin 2) ℤ :=
    !![r * a * d * x + r * s * c * d * y - r * s * a * b * z - s * b * c * t,
      b * d * x + r * d^2 * y - s * b^2 * z - b * d * t;
      (r * s) * (-c * a * x - s * c^2 * y + r * a^2 * z + a * c * t),
      -s * b * c * x - r * s * c * d * y + r * s * a * b * z + r * a * d * t]
  have hdet : W.det = r := det_dyadicAtkinLehnerMatrix had
  have hY : r • Y = W.adjugate * X * W := by
    rw [Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Y, W, dyadicAtkinLehnerMatrix, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two, hz, x, y, t] <;> ring
  have hmul : X * W = W * Y := by
    apply cancel_scalar_matrix hr
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => W * M) hY
    change W * (r • Y) = W * (W.adjugate * X * W) at h
    rw [Matrix.mul_smul, ← mul_assoc W, ← mul_assoc W, Matrix.mul_adjugate,
      hdet, Matrix.smul_mul, Matrix.smul_mul, one_mul] at h
    exact h.symm
  have hYdet : Y.det = X.det := by
    have he := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_mul, hdet, mul_comm X.det] at he
    exact (mul_left_cancel₀ hr he).symm
  exact ⟨Y, ⟨_, rfl⟩, hYdet, hmul⟩

  
theorem dyadicAtkinLehner_conjugate_reverse {r s a b c d : ℤ} (hr : r ≠ 0)
    (had : r * a * d - s * b * c = 1) (X : Matrix (Fin 2) (Fin 2) ℤ)
    (hX : r * s ∣ X 1 0) :
    ∃ Y : Matrix (Fin 2) (Fin 2) ℤ,
      r * s ∣ Y 1 0 ∧ Y.det = X.det ∧
        dyadicAtkinLehnerMatrix r s a b c d * X = Y * dyadicAtkinLehnerMatrix r s a b c d := by
  let W := dyadicAtkinLehnerMatrix r s a b c d
  have had' : r * d * a - s * (-b) * (-c) = 1 := by linear_combination had
  obtain ⟨Y, hYL, hYdet, hY⟩ := dyadicAtkinLehner_conjugate hr had' X hX
  have hW' : dyadicAtkinLehnerMatrix r s d (-b) (-c) a = W.adjugate := by
    rw [Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W, dyadicAtkinLehnerMatrix]
  have hdet : W.det = r := det_dyadicAtkinLehnerMatrix had
  rw [hW'] at hY
  refine ⟨Y, hYL, hYdet, cancel_scalar_matrix hr ?_⟩
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => W * M * W) hY
  change W * (X * W.adjugate) * W = W * (W.adjugate * Y) * W at h
  calc
    r • (W * X) = (W * X) * (W.adjugate * W) := by
      rw [Matrix.adjugate_mul, hdet, Matrix.mul_smul, mul_one]
    _ = (W * W.adjugate) * (Y * W) := by simpa only [mul_assoc] using h
    _ = _ := by rw [Matrix.mul_adjugate, hdet, Matrix.smul_mul, one_mul]

  
def dyadicHeckeMatrix (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℤ :=
  ![!![2, 0; 0, 1], !![1, 0; 0, 2], !![1, 1; 0, 2]] i

theorem det_dyadicHeckeMatrix (i : Fin 3) : (dyadicHeckeMatrix i).det = 2 := by
  fin_cases i <;> norm_num [dyadicHeckeMatrix, Matrix.det_fin_two]

theorem dyadicHeckeMatrix_lower_left (i : Fin 3) : dyadicHeckeMatrix i 1 0 = 0 := by
  fin_cases i <;> rfl

private def modTwoMatrix (M : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  M.map (Int.castRingHom (ZMod 2))

private theorem modTwoMatrix_mul (M N : Matrix (Fin 2) (Fin 2) ℤ) :
    modTwoMatrix (M * N) = modTwoMatrix M * modTwoMatrix N := Matrix.map_mul

private theorem modTwoMatrix_adjugate (M : Matrix (Fin 2) (Fin 2) ℤ) :
    modTwoMatrix M.adjugate = (modTwoMatrix M).adjugate :=
  (Int.castRingHom (ZMod 2)).map_adjugate M

private def dyadicKernelVector (i : Fin 3) : Fin 2 → ZMod 2 :=
  ![![1, 0], ![0, 1], ![1, 1]] i

private theorem dyadicKernelVector_cases :
    ∀ v : Fin 2 → ZMod 2, v ≠ 0 → ∃ i : Fin 3, dyadicKernelVector i = v := by decide

private theorem dyadicKernelVector_ne_zero : ∀ i : Fin 3, dyadicKernelVector i ≠ 0 := by decide

private theorem dyadicKernelVector_inj : ∀ i j : Fin 3,
    dyadicKernelVector i = dyadicKernelVector j → i = j := by decide

private theorem dyadicHeckeMatrix_mulVec_kernel : ∀ i : Fin 3,
    (modTwoMatrix (dyadicHeckeMatrix i)).mulVec (dyadicKernelVector i) = 0 := by decide

private theorem mul_adjugate_eq_zero_of_dyadic_kernel :
    ∀ (Y : Matrix (Fin 2) (Fin 2) (ZMod 2)) (i : Fin 3), Y.mulVec (dyadicKernelVector i) = 0 →
      Y * (modTwoMatrix (dyadicHeckeMatrix i)).adjugate = 0 := by decide

private theorem modTwoMatrix_mulVec_injective {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : Odd M.det) : Function.Injective (modTwoMatrix M).mulVec := by
  let A := modTwoMatrix M
  have hdet : A.det = 1 := by
    calc
      A.det = (M.det : ZMod 2) := by
        rw [Matrix.det_fin_two, Matrix.det_fin_two]
        simp [A, modTwoMatrix]
      _ = 1 := by
        obtain ⟨u, hu⟩ := hM
        rw [hu, Int.cast_add, Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide,
          zero_mul, zero_add, Int.cast_one]
  intro x y h
  change A.mulVec x = A.mulVec y at h
  have h' := congrArg A.adjugate.mulVec h
  simpa only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hdet, one_smul, Matrix.one_mulVec] using h'

private theorem dyadicHecke_factor {N : ℤ} (hN : Odd N)
    (Y : Matrix (Fin 2) (Fin 2) ℤ) (hYdet : Y.det = 2) (hY : N ∣ Y 1 0)
    (i : Fin 3) (hi : (modTwoMatrix Y).mulVec (dyadicKernelVector i) = 0) :
    ∃ γ : Matrix (Fin 2) (Fin 2) ℤ,
      N ∣ γ 1 0 ∧ γ.det = 1 ∧ Y = γ * dyadicHeckeMatrix i := by
  let A := dyadicHeckeMatrix i
  let K := Y * A.adjugate
  let γ : Matrix (Fin 2) (Fin 2) ℤ := fun a b => K a b / 2
  have hmodK : modTwoMatrix K = 0 := by
    rw [show K = Y * A.adjugate by rfl, modTwoMatrix_mul, modTwoMatrix_adjugate]
    exact mul_adjugate_eq_zero_of_dyadic_kernel (modTwoMatrix Y) i hi
  have hγtwo : (2 : ℤ) • γ = K := by
    ext a b
    have hab := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) => M a b) hmodK
    change ((K a b : ℤ) : ZMod 2) = 0 at hab
    exact Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hab)
  have hdecomp : γ * A = Y := by
    apply cancel_scalar_matrix (r := 2) (by decide)
    rw [← Matrix.smul_mul, hγtwo, show K = Y * A.adjugate by rfl,
      mul_assoc, Matrix.adjugate_mul, det_dyadicHeckeMatrix i, Matrix.mul_smul, mul_one]
  have hγdet : γ.det = 1 := by
    have h := congrArg Matrix.det hdecomp
    rw [Matrix.det_mul, det_dyadicHeckeMatrix i, hYdet] at h
    omega
  have hAadj : A.adjugate 1 0 = 0 := by
    rw [Matrix.adjugate_fin_two]
    change -(dyadicHeckeMatrix i 1 0) = 0
    rw [dyadicHeckeMatrix_lower_left, neg_zero]
  have hK : N ∣ K 1 0 := by
    simp only [K, Matrix.mul_apply, Fin.sum_univ_two, hAadj, mul_zero, add_zero]
    exact dvd_mul_of_dvd_left hY _
  have hcop : IsCoprime N (2 : ℤ) := by
    obtain ⟨u, hu⟩ := hN
    exact ⟨1, -u, by linarith⟩
  have hγleft : N ∣ γ 1 0 := by
    apply hcop.dvd_of_dvd_mul_left
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 0) hγtwo
    change (2 : ℤ) * γ 1 0 = K 1 0 at h
    rwa [h]
  exact ⟨γ, hγleft, hγdet, hdecomp.symm⟩

 

 
theorem dyadicAtkinLehner_permutes_hecke {r s a b c d : ℤ} (hr : Odd r) (hs : Odd s)
    (had : r * a * d - s * b * c = 1) :
    ∃ π : Equiv.Perm (Fin 3), ∀ i : Fin 3, ∃ γ : Matrix (Fin 2) (Fin 2) ℤ,
      r * s ∣ γ 1 0 ∧ γ.det = 1 ∧
        dyadicHeckeMatrix (π i) * dyadicAtkinLehnerMatrix r s a b c d =
          γ * (dyadicAtkinLehnerMatrix r s a b c d * dyadicHeckeMatrix i) := by
  let W := dyadicAtkinLehnerMatrix r s a b c d
  have hdet := det_dyadicAtkinLehnerMatrix had
  have hr0 : r ≠ 0 := by
    obtain ⟨u, hu⟩ := hr
    omega
  have hinj : Function.Injective (modTwoMatrix W).mulVec :=
    modTwoMatrix_mulVec_injective (by rw [show W.det = r from hdet]; exact hr)
  have hline (i : Fin 3) : (modTwoMatrix W).mulVec (dyadicKernelVector i) ≠ 0 := by
    intro h
    exact dyadicKernelVector_ne_zero i (hinj (h.trans (Matrix.mulVec_zero _).symm))
  choose p hp using fun i : Fin 3 => dyadicKernelVector_cases _ (hline i)
  have hpinj : Function.Injective p := by
    intro i j h
    exact dyadicKernelVector_inj i j (hinj ((hp i).symm.trans ((congrArg dyadicKernelVector h).trans (hp j))))
  let π := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hpinj)
  refine ⟨π, fun i => ?_⟩
  obtain ⟨Y, hY, hDetY, hConj⟩ := dyadicAtkinLehner_conjugate hr0 had
    (dyadicHeckeMatrix (π i)) (by rw [dyadicHeckeMatrix_lower_left]; exact dvd_zero _)
  have hKerY : (modTwoMatrix Y).mulVec (dyadicKernelVector i) = 0 := by
    apply hinj
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← modTwoMatrix_mul, ← hConj,
      modTwoMatrix_mul, ← Matrix.mulVec_mulVec, ← hp i]
    exact dyadicHeckeMatrix_mulVec_kernel (π i)
  obtain ⟨γ, hγ, hγdet, hFactor⟩ := dyadicHecke_factor (hr.mul hs) Y
    (hDetY.trans (det_dyadicHeckeMatrix (π i))) hY i hKerY
  obtain ⟨δ, hδ, hδdet, hRev⟩ := dyadicAtkinLehner_conjugate_reverse hr0 had γ hγ
  refine ⟨δ, hδ, hδdet.trans hγdet, ?_⟩
  calc
    _ = W * Y := hConj
    _ = W * (γ * dyadicHeckeMatrix i) := by rw [hFactor]
    _ = _ := by rw [← mul_assoc, hRev, mul_assoc]

  
def dyadicHeckeGL (i : Fin 3) : GL (Fin 2) ℝ :=
  oldform_realGL (dyadicHeckeMatrix i) (by rw [det_dyadicHeckeMatrix]; decide)

  
def dyadicHeckeOnHalfPlane (f : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  (Real.sqrt 2 : ℂ)⁻¹ * ∑ i : Fin 3, f (dyadicHeckeGL i • z)

 
 
theorem dyadicAtkinLehner_hecke_on_halfPlane {r s : ℕ} {a b c d : ℤ}
    (hr : Odd r) (hs : Odd s) (hr₀ : r ≠ 0)
    (had : (r : ℤ) * a * d - (s : ℤ) * b * c = 1)
    (f : UpperHalfPlane → ℂ)
    (hf : ∀ γ ∈ CongruenceSubgroup.Gamma0 (r * s), ∀ z : UpperHalfPlane, f (γ • z) = f z)
    (z : UpperHalfPlane) :
    let W := dyadicAtkinLehnerGL (by exact_mod_cast hr₀) had
    dyadicHeckeOnHalfPlane f (W • z) =
      dyadicHeckeOnHalfPlane (fun w => f (W • w)) z := by
  let Wm := dyadicAtkinLehnerMatrix r s a b c d
  let W := dyadicAtkinLehnerGL (by exact_mod_cast hr₀) had
  have hrZ : Odd (r : ℤ) := by exact_mod_cast hr
  have hsZ : Odd (s : ℤ) := by exact_mod_cast hs
  have hW : Wm.det ≠ 0 := by
    rw [det_dyadicAtkinLehnerMatrix had]
    exact_mod_cast hr₀
  obtain ⟨π, hπ⟩ := dyadicAtkinLehner_permutes_hecke hrZ hsZ had
  change (Real.sqrt 2 : ℂ)⁻¹ * (∑ i : Fin 3, f (dyadicHeckeGL i • (W • z))) =
    (Real.sqrt 2 : ℂ)⁻¹ * (∑ i : Fin 3, f (W • (dyadicHeckeGL i • z)))
  congr 1
  rw [← Equiv.sum_comp π (fun i => f (dyadicHeckeGL i • (W • z)))]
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
  rw [← mul_smul, hGL, mul_smul, oldform_realGL_SL ⟨γ, hγdet⟩, hf _ hγGamma, mul_smul]

  
theorem dyadicAtkinLehner_preserves_hecke_eigenvalue {r s : ℕ} {a b c d : ℤ}
    (hr : Odd r) (hs : Odd s) (hr₀ : r ≠ 0)
    (had : (r : ℤ) * a * d - (s : ℤ) * b * c = 1)
    (f : UpperHalfPlane → ℂ)
    (hf : ∀ γ ∈ CongruenceSubgroup.Gamma0 (r * s), ∀ z : UpperHalfPlane, f (γ • z) = f z)
    (lam : ℂ) (heigen : ∀ z, dyadicHeckeOnHalfPlane f z = lam * f z) (z : UpperHalfPlane) :
    let W := dyadicAtkinLehnerGL (by exact_mod_cast hr₀) had
    dyadicHeckeOnHalfPlane (fun w => f (W • w)) z = lam * f (W • z) := by
  exact (dyadicAtkinLehner_hecke_on_halfPlane hr hs hr₀ had f hf z).symm.trans (heigen _)

  
def dyadicHeckeHorocycle (f : UpperHalfPlane → ℂ) (y x : ℝ) : ℂ :=
  if hy : 0 < y then f ⟨⟨x, y⟩, hy⟩ else 0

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

 
 
theorem dyadicHeckeOnHalfPlane_eq_weightZeroHeckeTwo
    (f : UpperHalfPlane → ℂ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    dyadicHeckeOnHalfPlane f ⟨⟨x, y⟩, hy⟩ = weightZeroHeckeTwo (dyadicHeckeHorocycle f) y x := by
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
  change dyadicHeckeOnHalfPlane f z = _
  rw [dyadicHeckeOnHalfPlane]
  simp [Fin.sum_univ_three, hz₀, hz₁, hz₂, weightZeroHeckeTwo, normalizedU2, twiceDilated,
    dyadicHeckeHorocycle, h₂, hhalf]
  ring

theorem dyadicAtkinLehner_preserves_Gamma0 {r s : ℕ} {a b c d : ℤ}
    (hr₀ : r ≠ 0) (had : (r : ℤ) * a * d - (s : ℤ) * b * c = 1)
    (f : UpperHalfPlane → ℂ)
    (hf : ∀ γ ∈ CongruenceSubgroup.Gamma0 (r * s), ∀ z : UpperHalfPlane, f (γ • z) = f z)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hγ : γ ∈ CongruenceSubgroup.Gamma0 (r * s))
    (z : UpperHalfPlane) :
    let W := dyadicAtkinLehnerGL (by exact_mod_cast hr₀) had
    f (W • (γ • z)) = f (W • z) := by
  let Wm := dyadicAtkinLehnerMatrix r s a b c d
  let W := dyadicAtkinLehnerGL (by exact_mod_cast hr₀) had
  have hW : Wm.det ≠ 0 := by
    rw [det_dyadicAtkinLehnerMatrix had]
    exact_mod_cast hr₀
  have hγL : (r : ℤ) * s ∣ γ.val 1 0 := by
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ.val 1 0) (r * s)).mp
      (CongruenceSubgroup.Gamma0_mem.mp hγ)
    simpa only [Nat.cast_mul] using hh
  obtain ⟨δ, hδL, hδdet, heq⟩ := dyadicAtkinLehner_conjugate_reverse
    (by exact_mod_cast hr₀) had γ.val hγL
  have hδGamma : (⟨δ, hδdet.trans γ.property⟩ : Matrix.SpecialLinearGroup (Fin 2) ℤ) ∈
      CongruenceSubgroup.Gamma0 (r * s) := by
    apply CongruenceSubgroup.Gamma0_mem.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    exact_mod_cast hδL
  have hδ₀ : δ.det ≠ 0 := (hδdet.trans γ.property).symm ▸ one_ne_zero
  have hγ₀ : γ.val.det ≠ 0 := γ.property.symm ▸ one_ne_zero
  have hGL : W * oldform_realGL γ.val hγ₀ = oldform_realGL δ hδ₀ * W := by
    change oldform_realGL Wm hW * oldform_realGL γ.val hγ₀ =
      oldform_realGL δ hδ₀ * oldform_realGL Wm hW
    rw [← oldform_realGL_mul, ← oldform_realGL_mul]
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => (M i j : ℝ)) heq
  change f (W • (γ • z)) = f (W • z)
  rw [← oldform_realGL_SL γ, ← mul_smul, hGL, mul_smul,
    oldform_realGL_SL ⟨δ, hδdet.trans γ.property⟩, hf _ hδGamma]

theorem dyadicHeckeHorocycle_continuous (f : UpperHalfPlane → ℂ) (hf : Continuous f)
    (y : ℝ) : Continuous (dyadicHeckeHorocycle f y) := by
  by_cases hy : 0 < y
  · rw [show dyadicHeckeHorocycle f y = (fun x => f ⟨⟨x, y⟩, hy⟩) from
      funext fun x => by simp [dyadicHeckeHorocycle, hy]]
    apply hf.comp
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun x : ℝ => (⟨x, y⟩ : ℂ))
    have heq : (fun x : ℝ => (⟨x, y⟩ : ℂ)) = fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I := by
      funext x
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    rw [heq]
    fun_prop
  · rw [show dyadicHeckeHorocycle f y = (fun _ => 0) from
      funext fun x => by simp [dyadicHeckeHorocycle, hy]]
    exact continuous_const

theorem dyadicHeckeHorocycle_periodic {N : ℕ} (f : UpperHalfPlane → ℂ)
    (hf : ∀ γ ∈ CongruenceSubgroup.Gamma0 N, ∀ z : UpperHalfPlane, f (γ • z) = f z)
    (y : ℝ) : Function.Periodic (dyadicHeckeHorocycle f y) 1 := by
  intro x
  by_cases hy : 0 < y
  · simp only [dyadicHeckeHorocycle, dite_eq_left hy]
    have hT : ModularGroup.T ∈ CongruenceSubgroup.Gamma0 N :=
      CongruenceSubgroup.Gamma0_mem.mpr (by simp [ModularGroup.T])
    have heq : ModularGroup.T • (⟨⟨x, y⟩, hy⟩ : UpperHalfPlane) = ⟨⟨x + 1, y⟩, hy⟩ := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      change ((1 : ℂ) * ⟨x, y⟩ + 1) / (0 * ⟨x, y⟩ + 1) = ⟨x + 1, y⟩
      simp only [one_mul, zero_mul, zero_add, div_one]
      apply Complex.ext <;> simp
    rw [← heq, hf ModularGroup.T hT]
  · simp [dyadicHeckeHorocycle, hy]

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

