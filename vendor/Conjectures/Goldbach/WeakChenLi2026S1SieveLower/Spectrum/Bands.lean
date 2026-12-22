import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Spectrum.Diagonal
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part053
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Spectrum.Petersson

section

/-!
Adapted from Dyadic2kLitHighModulusGhClosure, logtrusoul,
commit ff8607e35d06ec684a7780f05b7d294d93a72f90. Specific changes
retain the divisibility by the level in the single-frequency estimate.
-/
section
open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

open WeakChenS1.Spectral

def tile (U d x : ℝ) : ℂ :=
  (Real.sqrt x : ℂ) * profile U d (2*Real.pi*x)

def edge (d x : ℝ) : ℝ := d * Real.exp x / (2*Real.pi)

theorem tile_cont (U : ℝ) {d : ℝ} (hd : 0 < d) :
    Continuous (tile U d) := by
  unfold tile
  exact (Complex.continuous_ofReal.comp Real.continuous_sqrt).mul
    ((profile_smooth U hd).continuous.comp (continuous_const.mul continuous_id))

theorem tile_support (U : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ x ∉ Set.Icc (edge d (-8)) (edge d 8), tile U d x = 0 := by
  intro x hx
  have h : 2*Real.pi*x ∉ Set.Icc (d*Real.exp (-8)) (d*Real.exp 8) := by
    intro h
    apply hx
    have hp : 0 < 2*Real.pi := by positivity
    rw [mul_comm (2*Real.pi)] at h
    exact ⟨(div_le_iff₀ hp).mpr h.1,(le_div_iff₀ hp).mpr h.2⟩
  unfold tile
  rw [profile_support U hd _ h,mul_zero]

theorem tile_norm (U : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ x, ‖tile U d x‖ ≤ Real.sqrt (edge d 8) := by
  intro x
  by_cases h : x ∈ Set.Icc (edge d (-8)) (edge d 8)
  · rw [tile,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) (R15Gram.profile_bound ..)).trans
      (Real.sqrt_le_sqrt h.2)
  rw [tile_support U hd _ h,norm_zero]
  exact Real.sqrt_nonneg _

theorem tile_scaled {n : ℕ} (hn : 0 < n) (U d : ℝ) :
    R13Mass.fixedModeProfile n (tile U d) =
      scaledPoincareProfile (2*Real.pi*n) (profile U d) := by
  funext y
  rw [R13Mass.fixedModeProfile,tile,scaledPoincareProfile,Real.sqrt_mul
    (by positivity : 0 ≤ (n:ℝ)),Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_mul,
    ← mul_assoc (2*Real.pi) (n:ℝ) y]
  have h : (Real.sqrt (n:ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (by positivity : 0 < Real.sqrt (n:ℝ)).ne'
  field_simp

theorem cost_single {N n : ℕ} (hn : 0 < n) (ε : ℤ) (U : ℝ) {d : ℝ} (hd : 0 < d) :
    cost N ε (profile U d) {n} (fun _ => 1) =
      ‖R13Mass.fixedModePoincareLp N (ε*n) n hn (tile_cont U hd)
        (show 0 < edge d (-8) by unfold edge; positivity) (tile_support U hd)‖^2 := by
  let hP := R13Mass.memLp_cuspPoincareSeries N (ε*n)
    (R13Mass.continuous_fixedModeProfile n (tile_cont U hd))
    (div_pos (show 0 < edge d (-8) by unfold edge; positivity)
      (by exact_mod_cast hn)) (R13Mass.fixedModeProfile_support hn (tile_support U hd))
  let P : Lp ℂ 2 (levelMeasure N) := hP.toLp
    (R13Mass.cuspPoincareSeries N (ε*n) (R13Mass.fixedModeProfile n (tile U d)))
  have hp : (P : ℍ → ℂ) =ᵐ[levelMeasure N] seed N ε (profile U d) n := by
    have he : (P : ℍ → ℂ) =ᵐ[levelMeasure N]
        R13Mass.cuspPoincareSeries N (ε*n) (R13Mass.fixedModeProfile n (tile U d)) :=
      hP.coeFn_toLp
    rw [tile_scaled hn] at he
    exact he
  have eq := packet_mass (N:=N) (ε:=ε) (F:=profile U d) (P:=fun _ => P) (S:={n})
    (by intro m hm; rw [Finset.mem_singleton.mp hm]; exact hp) (fun _ => 1)
  rw [Finset.sum_singleton,one_smul] at eq
  exact eq.symm

def tested (N n : ℕ) (Q : ℝ) : Prop :=
  ∀ ε : ℤ, |ε| = 1 → ∀ U d : ℝ, d = small ∨ d = lowCenter →
    cost N ε (profile U d) {n} (fun _ => 1) ≤ Q

theorem tile_price {B : ℕ} (hB : 0 < B) {d : ℝ} (hd : 0 < d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {N n : ℕ}, 0 < N → 0 < n → ∀ ε : ℤ, |ε| = 1 →
      ∀ U, cost N ε (profile U d) {n} (fun _ => 1) ≤ K * (1 + charge B N n) := by
  have ha : 0 < edge d (-8) := by unfold edge; positivity
  have hab : edge d (-8) ≤ edge d 8 := by unfold edge; gcongr; norm_num
  obtain ⟨K,hK,h⟩ := R13Mass.fixed_level_uniform (C:=Real.sqrt (edge d 8)) ha hab hB
  refine ⟨K,hK,?_⟩
  intro N n hN hn ε he U
  have he' : ε.natAbs = 1 := by exact_mod_cast (show (ε.natAbs : ℤ) = 1 by simpa using he)
  rw [cost_single hn ε U hd]
  exact h (tile_cont U hd) (tile_support U hd) (tile_norm U hd) hN hn _
    (by simp [Int.natAbs_mul,he'])

theorem tested_uniform {B : ℕ} (hB : 0 < B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {N n : ℕ}, 0 < N → 0 < n → tested N n (K * (1 + charge B N n)) := by
  obtain ⟨a,ha,h⟩ := tile_price hB small_pos
  obtain ⟨b,hb,g⟩ := tile_price hB lowCenter_pos
  refine ⟨max a b,ha.trans (le_max_left _ _),?_⟩
  intro N n hN hn ε he U d hd
  have hq := charge_nn B N n
  rcases hd with rfl | rfl
  · exact (h hN hn ε he U).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  exact (g hN hn ε he U).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

variable {N n T j : ℕ} {Q : ℝ} {ε : ℤ}

theorem tested.ordinary (h : tested N n Q) (hQ : 0 ≤ Q) (he : |ε| = 1) (hT : 1 ≤ T) :
    ordinaryCost N ε T {n} (fun _ => 1) ≤ (4*testLoss*257) * (T:ℝ)^3 * Q := by
  have hl := testLoss_pos
  have hT' : 1 ≤ (T:ℝ) := by exact_mod_cast hT
  have htest (l : ℕ) (_ : l ∈ range (256*T+1)) :
      cost N ε (probe l) {n} (fun _ => 1) ≤ Q := by
    unfold probe
    exact h ε he _ _ (by split <;> simp)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum htest) (by positivity : 0 ≤ 4*testLoss*T)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_range]
  push_cast
  have ht₁ : 256*(T:ℝ)+1 ≤ 257*T := by linarith
  calc
    _ ≤ 4*testLoss*T * ((257*T)*Q) := by gcongr
    _ = (4*testLoss*257) * (T:ℝ)^2 * Q := by ring
    _ ≤ _ := by gcongr; norm_num


theorem tested.exc (h : tested N n Q) (hQ : 0 ≤ Q) (he : |ε| = 1) (j : ℕ) :
    exceptionalCost N ε {n} (fun _ => 1) ≤
      (exceptionalMinimum^2)⁻¹ * ((2:ℝ)^(2*j))^3 * Q := by
  have hb := h ε he 0 small (Or.inl rfl)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb.trans (le_mul_of_one_le_left hQ
    (one_le_pow₀ (one_le_pow₀ (by norm_num))))) (by positivity)

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

end

section

/-!
Adapted from Dyadic2kLitHighModulusGhClosure, logtrusoul,
commit ff8607e35d06ec684a7780f05b7d294d93a72f90. Specific changes
retain the divisibility by the level in the single-frequency estimate.
-/
section
open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

open WeakChenS1.Spectral

variable {N n k : ℕ} [NeZero N] {ι : Type} [Fintype ι] {Q : ℝ}

/-- The R10 norm of a vector in an orthogonal holomorphic packet. -/
theorem hol_pair_mass (F : ι → PeterssonCuspSpace N k)
    (hF : orthogonalFamily F) (d : ι → ℂ) :
    let f := ∑ i, d i • F i
    (r10Pair f f).re = ∑ i, ‖d i‖^2 := by
  intro f
  have he : r10Pair f f =
      ((∫ z, ‖holForm f z‖^2 ∂levelMeasure N : ℝ) : ℂ) := by
    rw [r10Pair,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with z
    rw [r8_density_eq,hol_norm]
  rw [he,Complex.ofReal_re]
  exact (hol_mass hF d).2

def singleDiag (N n : ℕ) (Q : ℝ) : Prop :=
  ∀ (hN : 0 < N) (k : ℕ), 2 ≤ k →
    ‖R13Mass.peterssonInfinityDiagonal hN k n‖ ≤ Q

theorem hol_point_even (hd : singleDiag N n Q) (hQ : 0 ≤ Q) (hn : 0 < n)
    {l : ℕ} (hl : 0 < l) (F : ι → PeterssonCuspSpace N (2*l))
    (hF : orthogonalFamily F) :
    (∑ i, ‖holCoeff (F i) n‖^2) ≤ ((2*l:ℕ):ℝ) * Q := by
  let k := 2*l
  have hk : 2 ≤ k := by unfold k; omega
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  let d (i : ι) := conj (holCoeff (F i) n)
  let f := ∑ i, d i • F i
  let Y := ∑ i, ‖holCoeff (F i) n‖^2
  have hy : 0 ≤ Y := sum_nonneg fun _ _ => sq_nonneg _
  have hpair : (r10Pair f f).re = Y := by
    simpa only [d,Y,Complex.norm_conj] using (hol_pair_mass F hF d)
  have hcoeff : holCoeff f n = (Y : ℂ) := by
    unfold f Y
    rw [hol_sum,Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.sq_norm,← Complex.mul_conj]
    exact mul_comm _ _
  have hnorm : Y^2 = ((k:ℝ)-1) * ‖peterssonNormalizedCoefficient f n‖^2 := by
    have e : ‖holCoeff f n‖ = Y := by
      rw [hcoeff,Complex.norm_real,Real.norm_of_nonneg hy]
    rw [← e,holCoeff,norm_mul,mul_pow,Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (show (0:ℝ) ≤ (k:ℝ)-1 by linarith)]
    rfl
  have hc := R13Mass.norm_peterssonNormalizedCoefficient_sq_le_diagonal_general hl f hn
  rw [hpair] at hc
  have hh := hc.trans (mul_le_mul_of_nonneg_left (hd (NeZero.pos N) k hk) hy)
  have ht : Y * Y ≤ Y * ((k:ℝ) * Q) := by
    rw [← sq,hnorm]
    calc
      _ ≤ (k:ℝ) * (Y * Q) :=
        mul_le_mul (by linarith) hh (sq_nonneg _) (by positivity)
      _ = _ := by ring
  rcases eq_or_lt_of_le hy with h|h
  · change Y ≤ (k:ℝ)*Q
    rw [← h]
    positivity
  exact le_of_mul_le_mul_left ht h

theorem hol_point (hd : singleDiag N n Q) (hQ : 0 ≤ Q) (hn : 0 < n)
    (hk : 2 ≤ k) (F : ι → PeterssonCuspSpace N k)
    (hF : orthogonalFamily F) :
    (∑ i, ‖holCoeff (F i) n‖^2) ≤ (k:ℝ) * Q := by
  rcases Nat.even_or_odd k with ⟨l,hl⟩|ho
  · rw [← two_mul] at hl
    subst k
    exact hol_point_even hd hQ hn (by omega) F hF
  rw [sum_eq_zero (fun i _ => (r8_hol_ne hF i (r9_hol_odd ho (F i))).elim)]
  positivity

structure SingleRating (N n : ℕ) (Q : ℝ) : Prop where
  nn : 0 ≤ Q
  profiles : tested N n Q
  diag : singleDiag N n Q

theorem rating_uniform {B : ℕ} (hB : 3 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {N n : ℕ}, 0 < N → 0 < n →
      SingleRating N n (K * (1 + charge B N n)) := by
  obtain ⟨a,ha,h⟩ := tested_uniform (show 0 < B by omega)
  obtain ⟨b,hb,g⟩ := R13Mass.uniform_petersson_diagonal hB
  have hm : 0 ≤ max a b := ha.trans (le_max_left _ _)
  refine ⟨max a b,hm,?_⟩
  intro M m hM hm'
  have hq := charge_nn B M m
  refine ⟨by positivity,?_,?_⟩
  · intro ε he U d hd
    exact (h hM hm' ε he U d hd).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  intro hM' k hk
  exact (g hM' hm' hk).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

end

section

/-!
Adapted from Dyadic2kLitHighModulusGhClosure, logtrusoul,
commit ff8607e35d06ec684a7780f05b7d294d93a72f90. Specific changes
retain the divisibility by the level in the single-frequency estimate.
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
    {p : R8Spectrum Ω} {B : Ω → ℕ → ℂ} {n : ℕ} {Q : ℝ}

def Solo (N : ℕ) (μ : ℕ → Measure Ω) (B : Ω → ℕ → ℂ) : Prop :=
  ∀ j n : ℕ, 0 < n → ∀ Q : ℝ, SingleRating N n Q →
    Bound (μ j) B {n} (fun _ => 1) (priceConstant * ((2:ℝ)^(2*j))^3 * Q)

variable [MeasurableSingletonClass Ω]

theorem single_hol_band (d : p.Expansion N ε B)
    (hn : 0 < n) (hr : SingleRating N n Q) (j : ℕ) :
    Bound (holBand p.hol j) B {n} (fun _ => 1)
      (3*128^2 * ((2:ℝ)^(2*j))^3 * Q) := by
  obtain ⟨hi,hj⟩ := holBand_integral p.hol j (packet B {n} (fun _ => 1) 0)
  refine ⟨hi,hj.trans_le ?_⟩
  let T : ℕ := 2^(2*j)
  have hT : 0 < T := by unfold T; positivity
  have ht : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hQ := hr.nn
  have hm (k : ℕ) (hk : k ∈ weightSet j) :
      (∑ i, ‖packet B {n} (fun _ => 1) 0 (p.hol k i)‖^2) ≤ (128*(T:ℝ))^2 * Q := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hk
    have hk' : 2 ≤ k := by change T+1 ≤ k at hl; omega
    have hu' : (k:ℝ) ≤ 4*T := by exact_mod_cast Nat.le_of_lt_succ hu
    simp only [packet,pow_zero,one_mul,d.holTable k hk',sum_singleton]
    exact (hol_point hr.diag hQ hn hk' (d.F k) (d.holOrtho k hk')).trans
      (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((T:ℝ)-1)]) hQ)
  refine (sum_le_sum hm).trans ?_
  rw [sum_const,nsmul_eq_mul,weightSet,Nat.card_Ico,
    show 4*2^(2*j)+1-(2^(2*j)+1) = 3*T by change 4*T+1-(T+1) = 3*T;omega]
  unfold T
  push_cast
  exact le_of_eq (by ring)


theorem single_band (d : p.Expansion N ε B) (w : R7Synthesis N (-ε) p.ν p.u B)
    (ha : ∀ i, p.a i ≤ 1/4) (he : |ε| = 1) :
    Solo N (fun j => p.μd j + p.μc j) B := by
  intro j n hn Q hr
  let S : Finset ℕ := {n}
  let c : ℕ → ℂ := fun _ => 1
  have hS : ∀ m ∈ S, 0 < m := by simpa [S] using hn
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
  have ho' := hr.profiles.ordinary hr.nn he hT
  have hc' := hr.profiles.ordinary hr.nn (show |-ε| = 1 by simpa) hT
  have hx' := hr.profiles.exc hr.nn he j
  push_cast at ho' hc'
  have hh := (((single_hol_band d hn hr j).add ho).add hx).add hc
  refine ⟨hh.1,hh.2.trans ?_⟩
  simp only [S,c,map_one]
  refine (add_le_add (add_le_add (add_le_add le_rfl ho') hx') hc').trans_eq ?_
  unfold priceConstant
  ring

def SoloPriced {r s : ℕ} [NeZero (r*s)] (P : R7Classical r s ε) : Prop :=
  let _ := P.mΩ
  Solo (r*s) (fun j => P.μd j + P.μc j) P.B ∧ Side (r*s) ε (fun j => P.μd j + P.μc j) P.B'

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

end

section

/-!
Adapted from Dyadic2kLitHighModulusGhClosure, logtrusoul,
commit ff8607e35d06ec684a7780f05b7d294d93a72f90. Specific changes
retain the divisibility by the level in the single-frequency estimate.
-/
section
open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.R15Spec
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
noncomputable section

open R9MS
set_option maxHeartbeats 1300000 in
theorem solo_priced_classical {r s : ℕ} {ε : ℤ} [NeZero (r*s)] (D : R9System r s ε)
    (hr : Odd r) (hs : Odd s) (hc : r.Coprime s) (he : |ε| = 1)
    (ha : let _ := D.mΩ; ∀ i, D.p.a i ≤ 1/4)
    (hg : let _ := D.mΩ; D.w.PairInput PhysicalPair)
    (hcpl : let _ := D.mΩ; ε = 1 → D.e.HolComplete) (hi : R11Horizontal D hr.pos) :
    ∃ P : R7Classical r s ε, (∀ i, P.a i ≤ 1/4) ∧ SoloPriced P := by
  let _ := D.mΩ
  let _ := D.mS
  have hh : D.w.PairInput GreenPair := fun b d => PhysicalPair.greenPair (hg b d)
  let a := D.w.incoming (D.w.family hh)
  let j := D.e.joint he
  obtain ⟨t,hm⟩ := a.channels.modes he j a.modes
  obtain ⟨⟨wL⟩,⟨wR⟩⟩ := a.synthesis he (D.w.plancherel hh)
  have hD : ε ≠ 0 := by intro h; simp [h] at he
  have hleft := single_band (p:=D.p) j.d wL ha (by norm_num)
  refine ⟨D.p.classicalQuarter ha hm j.d (j.right he) one_ne_zero hD wL wR ?_,ha,
    hleft,fun l _ hS c => band (j.right he) wR ha l hS c⟩
  exact (hi.common hs.pos hc he).formulaQuarter he j ha wL wR D.w.q
    (fun h => D.e.complete_petersson he (hcpl h))

set_option maxHeartbeats 1400000 in
theorem solo_trace : ∀ r s : ℕ, Odd r → Odd s → r.Coprime s →
    ∀ ε : ℤ, |ε| = 1 → ∀ [NeZero (r*s)], ∃ P : R7Classical r s ε,
      (∀ i, P.a i ≤ 1/4) ∧ SoloPriced P := by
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
  exact solo_priced_classical D hr hs hc he (V.spectrum_quarter hr hs) hP (fun _ => M.complete hr hs he) hh

def SoloResolved {r s : ℕ} [NeZero (r*s)] {ε : ℤ} {A : ℝ} {L : ℕ} (P : R7Resolution r s ε A L) : Prop :=
  let _ := P.mΩ
  Solo (r*s) (fun j => P.μd j + P.μc j) P.B ∧ Side (r*s) ε (fun j => P.μd j + P.μc j) P.B'

theorem solo_resolution : ∃ A : ℝ, 0 ≤ A ∧ ∀ r s : ℕ, Odd r → Odd s → r.Coprime s →
    ∀ ε : ℤ, |ε| = 1 → ∀ [NeZero (r*s)], ∃ P : R7Resolution r s ε A 1,
      (∀ i, P.a i ≤ 1/4) ∧ SoloResolved P := by
  obtain ⟨B,hB,hb⟩ := r7_bessel_bounds
  obtain ⟨A,hA,ha⟩ := r7_kernel_apply hB hb
  refine ⟨A,zero_le_one.trans hA,?_⟩
  intro r s hr hs hc ε he h0
  obtain ⟨p,hp,hq⟩ := solo_trace r s hr hs hc ε he
  exact ⟨p.convert (hr.mul hs) ha,hp,hq⟩

end
end Goldbach.Dyadic2k.HighModulus.R15Spec
end

end
