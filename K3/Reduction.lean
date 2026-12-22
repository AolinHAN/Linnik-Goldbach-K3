import K3.Data.ScoresData
import K3.Correlations.SingularSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! # Correlations in residue classes and the restricted mean square -/

/-! Partition the shifted integers into classes modulo q = Q/2.
The sum in one class below has no w factor. With odd input sequences
only the odd lift of that class modulo 2q occurs. -/
noncomputable section
open Filter Finset
open scoped Classical
namespace K3

def classMean (N q : ℕ) (s : Finset ℕ) (f : ℕ → ℝ) (x : ZMod q) : ℝ :=
  (q:ℝ) * (∑ a ∈ s, if (a:ZMod q) = x then f a else 0) / (2*(N:ℝ))

theorem restore_weight {q : ℕ} [NeZero q] (N : ℕ) (s : Finset ℕ)
    (f : ℕ → ℝ) (u : ZMod q → ℝ) :
    average q (fun x => u x * classMean N q s f x) =
      (∑ a ∈ s, u a * f a)/(2*(N:ℝ)) := by
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  simp only [average, classMean, ← mul_div_assoc, ← sum_div, mul_sum]
  rw [sum_comm]
  refine congrArg (fun v : ℝ => v / (2*(N:ℝ))) (sum_congr rfl fun a _ => ?_)
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  field_simp

def classD (N q : ℕ) (a b : ℕ → ℝ) (i j : ℕ) : ZMod q → ℝ :=
  classMean N q (range (cutoff N (length N)+1)) fun n =>
    tr a (2^i) n * tr b (2^j) n

def classS (N q : ℕ) (a b : ℕ → ℝ) (δ i j : ℕ) : ZMod q → ℝ :=
  classMean N q (range (N-δ+1)) fun n =>
    tr a (2^i) n * tr b (2^j) (N-δ-n)

def kernelD (q i j : ℕ) (x : ZMod q) : ℝ :=
  series (2*q) (difPower i j) * (rho q i x * rho q j x)

def kernelS (N q δ i j : ℕ) (x : ZMod q) : ℝ :=
  series (2*q) (N-δ-2^i-2^j) * (rho q i x * rho q j (N-δ-x))

def wfD (q : ℕ) (x : ZMod q) := w0 q x ^2

def wfS (N q δ : ℕ) (x : ZMod q) := w0 q x * w0 q (N-δ-x)

theorem restore_D {q : ℕ} [NeZero q] (N : ℕ) (a b : ℕ → ℝ) (i j : ℕ) :
    average q (fun x => wfD q x * classD N q a b i j x) =
    diffEntry N (length N) q a b i j := by
  rw [classD,restore_weight,diffEntry]
  refine congrArg (fun v : ℝ => v / (2*(N:ℝ))) (sum_congr rfl fun n _ => ?_)
  unfold wfD w0 term weight
  ring

theorem restore_S {q : ℕ} [NeZero q] (N : ℕ) (a b : ℕ → ℝ) (δ i j : ℕ)
    (hδ : δ ≤ N) :
    average q (fun x => wfS N q δ x * classS N q a b δ i j x) =
    sumEntry N q a b δ i j := by
  rw [classS,restore_weight,sumEntry,tr,ite_eq_left hδ,conv,
      ← sum_range_reflect (fun k => term q a i (N-δ-k) * term q b j k)]
  refine congrArg (fun v : ℝ => v / (2*(N:ℝ))) (sum_congr rfl fun n hn => ?_)
  have h : n ≤ N-δ := Nat.le_of_lt_succ (mem_range.mp hn)
  rw [Nat.add_sub_cancel,Nat.sub_sub_self h]
  unfold wfS w0 term weight
  rw [Nat.cast_sub h, Nat.cast_sub hδ]
  ring

theorem restore_kernelD {q : ℕ} [NeZero q] {i j : ℕ} (h : i ≠ j) :
    average q (fun x => wfD q x * kernelD q i j x) = refD q i j := by
  rw [refD,ite_eq_right h,← avg_smul]
  congr 1
  funext x
  unfold wfD kernelD localShift
  ring

theorem restore_kernelS {q : ℕ} [NeZero q] (N δ i j : ℕ) :
    average q (fun x => wfS N q δ x * kernelS N q δ i j x) = refS N q δ i j := by
  rw [refS,← avg_smul]
  congr 1
  funext x
  unfold wfS kernelS localShift
  ring

theorem restore_kernelB {q : ℕ} [NeZero q] (c : ℝ) (i : ℕ) :
    average q (fun x => wfD q x * (c * rho q i x)) = c * refB q i := by
  rw [refB,← avg_smul]
  congr 1
  funext x
  unfold wfD
  ring

def maxW2 : ℝ := ((0.03465:ℝ)⁻¹)^2

theorem maxW2_pos : 0 < maxW2 := by unfold maxW2; positivity

theorem w0_bounds (q : ℕ) (x : ZMod q) :
    0 ≤ w0 q x ∧ w0 q x ≤ (0.03465:ℝ)⁻¹ := by
  have h := density_nonneg q x
  refine ⟨by unfold w0; positivity,?_⟩
  rw [← one_div (0.03465:ℝ)]
  exact one_div_le_one_div_of_le (by norm_num) (le_add_of_nonneg_left h)

theorem wfS_bounds (N q δ : ℕ) (x : ZMod q) :
    0 ≤ wfS N q δ x ∧ wfS N q δ x ≤ maxW2 := by
  unfold wfS maxW2
  rw [sq]
  obtain ⟨hp,h⟩ := w0_bounds q x
  obtain ⟨hp',h'⟩ := w0_bounds q ((N:ZMod q)-δ-x)
  exact ⟨mul_nonneg hp hp', mul_le_mul h h' hp' (by positivity)⟩

theorem wfD_bounds (q : ℕ) (x : ZMod q) :
    0 ≤ wfD q x ∧ wfD q x ≤ maxW2 := by
  exact ⟨sq_nonneg _,pow_le_pow_left₀ (w0_bounds q x).1 (w0_bounds q x).2 _⟩

theorem restore_absolute {q : ℕ} [NeZero q] {f g w : ZMod q → ℝ} {ε : ℝ}
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ maxW2) (he : ∀ x, |f x - g x| ≤ ε) :
    |average q (fun x => w x * f x) - average q (fun x => w x * g x)| ≤ maxW2 * ε := by
  have h x : |w x * f x - w x * g x| ≤ maxW2 * ε := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (hw x).1]
    exact mul_le_mul (hw x).2 (he x) (abs_nonneg _) maxW2_pos.le
  rw [← avg_sub, abs_le]
  exact ⟨(avg_const q _).symm.le.trans (avg_mono fun x => (abs_le.mp (h x)).1),
    (avg_mono fun x => (abs_le.mp (h x)).2).trans (avg_const q _).le⟩

end K3
end

/-! §3. Uniform estimates in fixed classes imply all the weighted
estimates used in the proof of Proposition 1. Each entry carries q/(2N). -/
noncomputable section
open Filter Finset
open scoped Classical
namespace K3

def DApprox (N q : ℕ) (a b : ℕ → ℝ) (i j : ℕ) (ε : ℝ) : Prop :=
  ∀ x, |classD N q a b i j x - kernelD q i j x| ≤ ε

def SApprox (N q : ℕ) (a b : ℕ → ℝ) (δ i j : ℕ) (ε : ℝ) : Prop :=
  ∀ x, |classS N q a b δ i j x - kernelS N q δ i j x| ≤ ε

def BApprox (N q : ℕ) (a b : ℕ → ℝ) (i : ℕ) (c ε : ℝ) : Prop :=
  ∀ x, |classD N q a b i i x - c * logn N * rho q i x| ≤ ε * length N

def DUpper (N q : ℕ) (a b : ℕ → ℝ) (i j : ℕ) (c : ℝ) : Prop :=
  ∀ x, classD N q a b i j x ≤ c * kernelD q i j x

theorem DApprox.weighted {N q i j : ℕ} [NeZero q] {a b : ℕ → ℝ} {ε : ℝ}
    (h : DApprox N q a b i j ε) (hij : i ≠ j) :
    |diffEntry N (length N) q a b i j - refD q i j| ≤ maxW2 * ε := by
  rw [← restore_D,← restore_kernelD hij]
  exact restore_absolute (wfD_bounds _) h

theorem SApprox.weighted {N q δ i j : ℕ} [NeZero q] {a b : ℕ → ℝ} {ε : ℝ}
    (h : SApprox N q a b δ i j ε) (hδ : δ ≤ N) :
    |sumEntry N q a b δ i j - refS N q δ i j| ≤ maxW2 * ε := by
  rw [← restore_S _ _ _ _ _ _ hδ, ← restore_kernelS]
  exact restore_absolute (wfS_bounds _ _ _) h

theorem BApprox.weighted {N q i : ℕ} [NeZero q] {a b : ℕ → ℝ} {c ε : ℝ}
    (h : BApprox N q a b i c ε) :
    |diffEntry N (length N) q a b i i - c * logn N * refB q i| ≤
      maxW2 * ε * length N := by
  rw [← restore_D,← restore_kernelB,mul_assoc maxW2]
  exact restore_absolute (wfD_bounds _) h

theorem DUpper.weighted {N q i j : ℕ} [NeZero q] {a b : ℕ → ℝ} {c : ℝ}
    (h : DUpper N q a b i j c) (hij : i ≠ j) :
    diffEntry N (length N) q a b i j ≤ c * refD q i j := by
  rw [← restore_D, ← restore_kernelD hij, ← avg_smul]
  refine avg_mono (fun x => ?_)
  rw [mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (h x) (wfD_bounds q x).1

def MixedClasses (q : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → EventuallyEven fun N =>
    ∀ i ∈ Icc 1 (length N), ∀ j ∈ Icc 1 (length N),
      (i ≠ j → DApprox N q (P N) (model N q) i j ε ∧
        DApprox N q (model N q) (model N q) i j ε) ∧
      (∀ δ, shifts N δ →
        SApprox N q (P N) (model N q) δ i j ε ∧
        SApprox N q (model N q) (model N q) δ i j ε)

def DiagonalClasses (q : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → EventuallyEven fun N =>
    ∀ i ∈ Icc 1 (length N),
      BApprox N q (P N) (P N) i (1/2) ε ∧
      BApprox N q (P N) (model N q) i (1/4-0.001/2) ε ∧
      BApprox N q (model N q) (model N q) i (1/4-0.001/2) ε

def PairClasses (q : ℕ) : Prop :=
  EventuallyEven fun N => ∀ i ∈ Icc 1 (length N), ∀ j ∈ Icc 1 (length N), i ≠ j →
    DUpper N q (P N) (P N) i j 3.415

theorem sumEntry_swap (N q δ i j : ℕ) (a b : ℕ → ℝ) :
    sumEntry N q a b δ i j = sumEntry N q b a δ j i := by
  have he : conv (term q a i) (term q b j) = conv (term q b j) (term q a i) := by
    funext m
    rw [conv,conv,← sum_range_reflect (fun k => term q b j (m-k) * term q a i k)]
    refine sum_congr rfl (fun n hn => ?_)
    rw [Nat.add_sub_cancel,Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hn)),mul_comm]
  rw [sumEntry,he,sumEntry]

theorem refS_swap {q : ℕ} [NeZero q] (N δ i j : ℕ) :
    refS N q δ i j = refS N q δ j i := by
  let c := (N:ZMod q) - δ
  rw [refS,refS,show N-δ-2^i-2^j = N-δ-2^j-2^i by
      rw [Nat.sub_sub (N-δ) (2^i) (2^j), Nat.sub_sub (N-δ) (2^j) (2^i), add_comm (2^i) (2^j)]]
  congr 1
  have h := avg_reflect q (fun x => localShift q i x * localShift q j (c-x)) c
  exact h.symm.trans (by simp only [sub_sub_cancel,mul_comm];rfl)

theorem mixed_diff_classes {q : ℕ} [NeZero q] (h : MixedClasses q) :
    Asymp (fun N ε => MixedDiffAt N q ε) := by
  intro ε hε
  refine ev_mono (h (ε/maxW2) (div_pos hε maxW2_pos)) ?_
  intro N hN i hi j hj hij
  have h1 := (hN i hi j hj).1 hij
  have e := mul_div_cancel₀ ε maxW2_pos.ne'
  exact ⟨(h1.1.weighted hij).trans_eq e,(h1.2.weighted hij).trans_eq e⟩

theorem mixed_sum_classes {q : ℕ} [NeZero q] (h : MixedClasses q) :
    Asymp (fun N ε => MixedSumAt N q ε) := by
  intro ε hε
  have he := h (ε/maxW2) (div_pos hε maxW2_pos)
  unfold EventuallyEven at *
  filter_upwards [he,three_small] with N hN hn hev
  intro δ hd i hi j hj
  have hδ : δ ≤ N := ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (shifts_range N δ i j hn hd hi hj).le
  have h1 := (hN hev i hi j hj).2 δ hd
  have h2 := (hN hev j hj i hi).2 δ hd
  have e := mul_div_cancel₀ ε maxW2_pos.ne'
  refine ⟨(h1.1.weighted hδ).trans_eq e,?_,(h1.2.weighted hδ).trans_eq e⟩
  rw [sumEntry_swap,refS_swap]
  exact (h2.1.weighted hδ).trans_eq e

theorem diagonal_classes {q : ℕ} [NeZero q] (h : DiagonalClasses q) :
    DiagAsymptotic q := by
  intro ε hε
  refine ev_mono (h (ε/maxW2) (div_pos hε maxW2_pos)) ?_
  intro N hN i hi
  obtain ⟨h1,h2,h3⟩ := hN i hi
  have e := congrArg (fun v : ℝ => v * length N) (mul_div_cancel₀ ε maxW2_pos.ne')
  exact ⟨h1.weighted.trans_eq e,h2.weighted.trans_eq e,h3.weighted.trans_eq e⟩

theorem pairs_classes {q : ℕ} [NeZero q] (h : PairClasses q) :
    EventuallyEven (fun N => PrimePairsAt N q) :=
  ev_mono h (fun _ hn i hi j hj hij => (hn i hi j hj hij).weighted hij)

end K3
end

/-! Step functions and the arithmetic of (8.1).
The row index in Lean begins at zero, so y corresponds to row 31. -/
noncomputable section
namespace K3

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

def mixing (i : ℕ) : ℝ := (fNum i : ℝ) / 100
def sieveUpper (i : ℕ) : ℝ := (sieveNum i : ℝ) / 1000000000000
def scoreG (i : ℕ) : ℝ := (gNum i : ℝ) / 10000000000
def scoreD (i : ℕ) : ℝ := (dNum i : ℝ) / 10000000000
def meshT (i : ℕ) : ℝ := (tNum i : ℝ) / 800
def meshH (i : ℕ) : ℝ := (1 + meshT i) / 2
def meshY := meshT 31
def cStar (i : ℕ) (x : ℝ) : ℝ :=
  if x < 0 then 0 else (cNum i ⌊800*x⌋₊ : ℝ)/4194304

theorem y_exact : meshY = 122/800 := by norm_num [meshY, meshT, tNum]

theorem t_range {i : ℕ} (hi : i < 104) : 0.075 ≤ meshT i ∧ meshT i ≤ 0.3325 := by
  have hi' : (i:ℝ) ≤ 103 := by exact_mod_cast Nat.le_of_lt_succ hi
  unfold meshT tNum
  push_cast
  constructor <;> linarith only [hi',Nat.cast_nonneg (α:=ℝ) i]

theorem h_cut (i : ℕ) : (hNum i : ℝ) = 800 * meshH i := by
  have h : hNum i = 430+i := by unfold hNum tNum;omega
  rw [h,meshH,meshT,tNum]
  push_cast
  ring

theorem cStar_bound (i : ℕ) (x : ℝ) : 0 ≤ cStar i x ∧ cStar i x < 1 := by
  have hc : cNum i ⌊800*x⌋₊ < 4194304 := by
    unfold cNum
    split
    · exact Nat.mod_lt _ (by decide)
    · decide
  have he : (cNum i ⌊800*x⌋₊ : ℝ) < 4194304 := by exact_mod_cast hc
  unfold cStar
  split
  · norm_num
  · exact ⟨by positivity,(div_lt_one (by norm_num : (0:ℝ)<4194304)).mpr he⟩

theorem cStar_out {i : ℕ} {x : ℝ} (h : meshH i ≤ x) : cStar i x = 0 := by
  have h1 : hNum i ≤ ⌊800*x⌋₊ := Nat.le_floor (by rw [h_cut]; gcongr)
  unfold cStar cNum
  simp [not_lt.mpr h1]

theorem score_row : ∀ i : Fin 104,
    0 < fNum i ∧ fNum i ≤ 100 ∧ (122 ≤ tNum i → fNum i = 100) ∧
      bNum i = dNum i ∧
      aNum i = (fNum i * sieveNum i + (100-fNum i) * sieveNum 31) * gNum i := by
  decide +kernel

theorem mix_range {i : ℕ} (hi : i < 104) : 0 < mixing i ∧ mixing i ≤ 1 := by
  obtain ⟨hf,hu,_⟩ := score_row ⟨i,hi⟩
  change 0 < fNum i at hf
  change fNum i ≤ 100 at hu
  unfold mixing
  exact ⟨by positivity,(div_le_one (by norm_num : (0:ℝ)<100)).mpr (by exact_mod_cast hu)⟩

theorem mix_one {i : ℕ} (hi : i < 104) (ht : meshY ≤ meshT i) : mixing i = 1 := by
  rw [y_exact,meshT,div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<800)] at ht
  have he : fNum i = 100 := (score_row ⟨i,hi⟩).2.2.1 (by change 122 ≤ tNum i;exact_mod_cast ht)
  norm_num [mixing,he]

theorem score_D_eq {i : ℕ} (hi : i < 104) : coeffB i = scoreD i := by
  have he : bNum i = dNum i := (score_row ⟨i,hi⟩).2.2.2.1
  rw [coeffB, he, scoreD]

theorem score_A_eq {i : ℕ} (hi : i < 104) :
    coeffA i = (mixing i * sieveUpper i + (1-mixing i) * sieveUpper 31) * scoreG i := by
  have he : aNum i = (fNum i*sieveNum i+(100-fNum i)*sieveNum 31)*gNum i :=
    (score_row ⟨i,hi⟩).2.2.2.2
  have hu : fNum i ≤ 100 := (score_row ⟨i,hi⟩).2.1
  rw [coeffA, he]
  unfold sieveUpper mixing scoreG
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hu]
  norm_num
  ring

theorem sieveUpper_nonneg (i : ℕ) : 0 ≤ sieveUpper i := by unfold sieveUpper;positivity
theorem scoreG_nonneg (i : ℕ) : 0 ≤ scoreG i := by unfold scoreG;positivity
theorem scoreD_nonneg (i : ℕ) : 0 ≤ scoreD i := by unfold scoreD;positivity

end K3
end

/-! §§6–7. The actual divisor sum from the table and the residual.
The formula uses squarefree divisors, including for integers having a square
factor. Its score agrees with (7.8) on squarefree inputs. -/
noncomputable section
open Finset Filter
open scoped Classical Topology
namespace K3

def inWindow (N n : ℕ) : Prop :=
  n ≤ N ∧ (N:ℝ)/(Real.log N)^10 < n

def rough (N : ℕ) (t : ℝ) (n : ℕ) : Prop :=
  inWindow N n ∧ ∀ p : ℕ, p.Prime → p ∣ n → (N:ℝ)^t ≤ p

def flag (N : ℕ) (i n : ℕ) : ℝ := if rough N (meshT i) n then 1 else 0

def divisorSum (N i n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, mu d * cStar i (Real.log d / logn N)

def W (N i n : ℕ) : ℝ := logn N * flag N i n * divisorSum N i n

def score (N i n : ℕ) : ℝ := (if n.Prime then 1 else 0) - divisorSum N i n

def residual (N i n : ℕ) := logn N * flag N i n * score N i n

def Bstar (N i n : ℕ) := mixing i + (1-mixing i) * flag N 31 n

def sifted (N i n : ℕ) : ℝ := logn N * flag N i n

def squared (N i n : ℕ) : ℝ := logn N * flag N i n * score N i n ^ 2

def firstSift (N i n : ℕ) : ℝ := squared N i n / Bstar N i n

def secondSift (N i n : ℕ) : ℝ :=
  mixing i * sifted N i n + (1-mixing i) * sifted N 31 n

theorem flag_bounds (N i n : ℕ) : 0 ≤ flag N i n ∧ flag N i n ≤ 1 := by
  unfold flag
  split <;> norm_num

theorem flag_sq (N i n : ℕ) : flag N i n ^2 = flag N i n := by
  unfold flag
  split <;> norm_num

theorem Bstar_pos {i : ℕ} (hi : i < 104) (N n : ℕ) : 0 < Bstar N i n :=
  add_pos_of_pos_of_nonneg (mix_range hi).1
    (mul_nonneg (sub_nonneg.mpr (mix_range hi).2) (flag_bounds _ _ _).1)

theorem sqrt_cut : ∀ᶠ N : ℕ in atTop, Real.sqrt N ≤ (N:ℝ)/(Real.log N)^10 := by
  have h := (logn_pow 20).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [h,logn_pos,eventually_gt_atTop 0] with N hx hl hn
  have hu : (Real.log N)^20/(N:ℝ) < 1 := hx
  have ht : (Real.log N)^20 ≤ (N:ℝ) := (div_le_one (by positivity)).mp hu.le
  have hw : (Real.log N)^10 ≤ Real.sqrt N := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [← pow_mul]
    exact ht
  rw [le_div_iff₀ (by have : 0 < Real.log N := hl;positivity)]
  exact (mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (Nat.cast_nonneg _))

theorem prime_rough {i N : ℕ} (hi : i < 104) (hn : 1 ≤ N)
    (hs : Real.sqrt N ≤ (N:ℝ)/(Real.log N)^10) (n : ℕ) :
    admissible N n ↔ n.Prime ∧ rough N (meshT i) n := by
  constructor
  · rintro ⟨hp,hw⟩
    refine ⟨hp,hw,?_⟩
    intro p hpp hd
    obtain h|h := (Nat.dvd_prime hp).mp hd
    · exact (hpp.ne_one h).elim
    subst p
    have ht : meshT i ≤ (1:ℝ)/2 := (t_range hi).2.trans (by norm_num)
    rw [Real.sqrt_eq_rpow] at hs
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ht).trans
      (hs.trans hw.2.le)
  · exact fun h => ⟨h.1,h.2.1⟩

theorem residual_eq {i : ℕ} (hi : i < 104) :
    ∀ᶠ N : ℕ in atTop, (fun n => P N n - W N i n) = residual N i := by
  filter_upwards [sqrt_cut, eventually_ge_atTop 1] with N hs hn
  funext n
  simp only [P,primeCount,prime_rough hi hn hs, W,residual,score,flag,logn]
  by_cases hp : n.Prime <;> by_cases hr : rough N (meshT i) n <;>
    simp [hp,hr]
  ring

theorem residual_sq (N i n : ℕ) :
    residual N i n ^ 2 = logn N * squared N i n := by
  rw [residual,mul_pow,mul_pow,flag_sq,squared];ring

theorem residual_sq_B {i : ℕ} (hi : i < 104) (N n : ℕ) :
    residual N i n ^ 2 = firstSift N i n * Bstar N i n * sifted N i n := by
  rw [firstSift,div_mul_cancel₀ _ (Bstar_pos hi N n).ne',sifted,residual_sq,squared]
  linear_combination -(logn N)^2 * score N i n ^ 2 * flag_sq N i n

end K3
end

/-! Signed AM–GM (7.10) and its exact consequences for the off-diagonal
part. No absolute value is imposed on the prime-minus-divisor weight. -/
noncomputable section
open Finset Filter
namespace K3

theorem first_nonneg {i : ℕ} (hi : i < 104) (N n : ℕ) :
    0 ≤ firstSift N i n :=
  div_nonneg (mul_nonneg (mul_nonneg (Real.log_natCast_nonneg _) (flag_bounds _ _ _).1)
    (sq_nonneg _)) (Bstar_pos hi N n).le

theorem sift_nonneg (N i n : ℕ) : 0 ≤ sifted N i n :=
  mul_nonneg (Real.log_natCast_nonneg _) (flag_bounds _ _ _).1

theorem second_nonneg {i : ℕ} (hi : i < 104) (N n : ℕ) :
    0 ≤ secondSift N i n :=
  add_nonneg (mul_nonneg (mix_range hi).1.le (sift_nonneg _ _ _))
    (mul_nonneg (sub_nonneg.mpr (mix_range hi).2) (sift_nonneg _ _ _))

theorem sift_compare {i : ℕ} (hi : i < 104) (N n : ℕ) :
    Bstar N i n * sifted N i n ≤ secondSift N i n := by
  have h := mul_le_mul_of_nonneg_left (flag_bounds N i n).2
    (mul_nonneg (sub_nonneg.mpr (mix_range hi).2) (sift_nonneg N 31 n))
  unfold secondSift Bstar
  unfold sifted at *
  linarith only [h]

theorem residual_ineq {i : ℕ} (hi : i < 104) (N n : ℕ) :
    residual N i n ^2 ≤ firstSift N i n * secondSift N i n := by
  rw [residual_sq_B hi,mul_assoc]
  exact mul_le_mul_of_nonneg_left (sift_compare hi N n) (first_nonneg hi N n)

theorem signed_amgm {a b c d r s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hr : r^2 ≤ a * b) (hs : s^2 ≤ c * d) :
    2*r*s ≤ a*d + c*b := by
  have hu := mul_le_mul hr hs (sq_nonneg _) (mul_nonneg ha hb)
  have he : (2*r*s)^2 ≤ (a*d+c*b)^2 := by
    nlinarith only [hu,sq_nonneg (a*d-c*b)]
  exact le_of_sq_le_sq he (add_nonneg (mul_nonneg ha hd) (mul_nonneg hc hb))

theorem residual_amgm {i : ℕ} (hi : i < 104) (N n m : ℕ) :
    2 * residual N i n * residual N i m ≤
      firstSift N i n * secondSift N i m + firstSift N i m * secondSift N i n :=
  signed_amgm (first_nonneg hi _ _) (second_nonneg hi _ _)
    (first_nonneg hi _ _) (second_nonneg hi _ _) (residual_ineq hi N n) (residual_ineq hi N m)

theorem shift_amgm {i : ℕ} (hi : i < 104) (N q j k n : ℕ) :
    2 * (term q (residual N i) j n * term q (residual N i) k n) ≤
    term q (firstSift N i) j n * term q (secondSift N i) k n +
    term q (firstSift N i) k n * term q (secondSift N i) j n := by
  unfold term tr
  by_cases hj : 2^j ≤ n
  · by_cases hk : 2^k ≤ n
    · simp only [ite_eq_left hj, ite_eq_left hk]
      have h := mul_le_mul_of_nonneg_left (residual_amgm hi N (n-2^j) (n-2^k))
        (sq_nonneg (weight q n))
      linarith only [h]
    · simp [hk]
  · simp [hj]

theorem entry_amgm {i : ℕ} (hi : i < 104) (N q j k : ℕ) :
    2 * diffEntry N (length N) q (residual N i) (residual N i) j k ≤
    diffEntry N (length N) q (firstSift N i) (secondSift N i) j k +
    diffEntry N (length N) q (firstSift N i) (secondSift N i) k j := by
  unfold diffEntry
  rw [← mul_div_assoc,← add_div,mul_sum,← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum fun n _ => shift_amgm hi N q j k n)
    (by positivity)

theorem off_amgm {i : ℕ} (hi : i < 104) (N q : ℕ) :
    Eoff N q (residual N i) (residual N i) ≤
      Eoff N q (firstSift N i) (secondSift N i) := by
  let f := fun j k => if j=k then 0 else
    diffEntry N (length N) q (firstSift N i) (secondSift N i) j k
  have h : 2 * Eoff N q (residual N i) (residual N i) ≤
      exPair (length N) f + exPair (length N) (fun j k => f k j) := by
    rw [Eoff, ← exPair_mul, ← exPair_add]
    apply exPair_mono
    intro j _ k _
    by_cases hj : j = k
    · simp [f,hj]
    · simp only [f,ite_eq_right hj,ite_eq_right (Ne.symm hj)]
      exact entry_amgm hi N q j k
  rw [← exPair_comm (length N) f] at h
  change _ ≤ exPair (length N) f
  linarith only [h]

theorem term_blend (N i q j n : ℕ) :
    term q (secondSift N i) j n =
      mixing i * term q (sifted N i) j n + (1-mixing i) * term q (sifted N 31) j n := by
  unfold term tr
  split
  · unfold secondSift;ring
  · ring

theorem entry_blend (N i q j k : ℕ) (a : ℕ → ℝ) :
    diffEntry N (length N) q a (secondSift N i) j k =
    mixing i * diffEntry N (length N) q a (sifted N i) j k +
      (1-mixing i) * diffEntry N (length N) q a (sifted N 31) j k := by
  unfold diffEntry
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div,mul_sum,mul_sum,← sum_add_distrib]
  refine congrArg (fun v : ℝ => v / (2*(N:ℝ))) (sum_congr rfl fun n _ => ?_)
  rw [term_blend]
  ring

theorem off_blend (N i q : ℕ) (a : ℕ → ℝ) :
    Eoff N q a (secondSift N i) =
    mixing i * Eoff N q a (sifted N i) +
      (1-mixing i) * Eoff N q a (sifted N 31) := by
  unfold Eoff
  rw [← exPair_mul,← exPair_mul,← exPair_add]
  congr 1
  funext j k
  split
  · simp
  · exact entry_blend _ _ _ _ _ _

theorem off_classes {q N : ℕ} [NeZero q] {a b : ℕ → ℝ} {c : ℝ}
    (h : ∀ j ∈ Icc 1 (length N), ∀ k ∈ Icc 1 (length N), j ≠ k →
      DUpper N q a b j k c) :
    Eoff N q a b ≤ c * mainD N q := by
  rw [mainD, ← exPair_mul]
  apply exPair_mono
  intro j hj k hk
  by_cases he : j = k
  · subst k; simp [refD_eq]
  · rw [ite_eq_right he]
    exact (h j hj k hk he).weighted he

end K3
end

/-! §7. From the mass and upper sieve for products of primes in a fixed
residue class to the residual mean square, retaining the relative error
at every nonzero shift. -/
noncomputable section
open Finset Filter
open scoped Topology
namespace K3

def classMass (N q : ℕ) (a : ℕ → ℝ) (j : ℕ) : ZMod q → ℝ :=
  classMean N q (range (cutoff N (length N)+1)) (tr a (2^j))

/-- Upper half of (7.4) for the squared score, including the
quadrature bound. The normalization is q/(2N), as in classMean. -/
def RoughMass (q i : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → EventuallyEven fun N =>
    ∀ j ∈ Icc 1 (length N), ∀ x,
      classMass N q (squared N i) j x ≤ scoreD i / 2 * rho q j x + ε

/-- (7.5) for the two sifting limits and the squared score divided
by B*. The sieve and quadrature upper sums are used here. -/
def RoughUpper (q i : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → EventuallyEven fun N =>
    ∀ l, l = i ∨ l = 31 →
    ∀ j ∈ Icc 1 (length N), ∀ k ∈ Icc 1 (length N), j ≠ k →
      DUpper N q (firstSift N i) (sifted N l) j k (sieveUpper l * scoreG i + ε)

def roughMean (N q i : ℕ) : ℝ := diffMean N (length N) q (residual N i) (residual N i)
def layerTarget (q i : ℕ) [NeZero q] : ℝ :=
  coeffA i * offDiag q + 1/2 * Real.log 2 * coeffB i * diagonal q

def RoughBound (q i : ℕ) [NeZero q] : Prop :=
  ∀ ε : ℝ, 0 < ε → EventuallyEven fun N => roughMean N q i ≤ layerTarget q i + ε

theorem rough_off_entry {i q : ℕ} [NeZero q] (hi : i < 104)
    (h : RoughUpper q i) (ε : ℝ) (hε : 0 < ε) :
    EventuallyEven fun N => Eoff N q (residual N i) (residual N i) ≤
      (coeffA i + ε) * mainD N q := by
  refine ev_mono (h ε hε) ?_
  intro N hN
  have hx := off_classes (hN i (Or.inl rfl))
  have hy := off_classes (hN 31 (Or.inr rfl))
  have hu := mul_le_mul_of_nonneg_left hx (mix_range hi).1.le
  have hv := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr (mix_range hi).2)
  refine le_trans (off_amgm hi N q) ?_
  rw [off_blend,score_A_eq hi]
  exact (add_le_add hu hv).trans_eq (by ring)

theorem rough_off {i q : ℕ} [NeZero q] (hi : i < 104)
    (h : RoughUpper q i) (hd : Asymp fun N ε => DifferenceAt N q ε)
    (ε : ℝ) (hε : 0 < ε) : EventuallyEven fun N =>
      Eoff N q (residual N i) (residual N i) ≤ coeffA i * offDiag q + ε := by
  have hA := coeffA_nonneg i
  have hB := offDiag_nonneg q
  let u := min 1 (ε / (coeffA i + offDiag q + 1))
  have hp : 0 < u := lt_min (by norm_num) (by positivity)
  have hu : u ≤ 1 := min_le_left _ _
  have hv : u * (coeffA i + offDiag q + 1) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ev_mono (ev_and (rough_off_entry hi h u hp) (hd u hp)) ?_
  intro N hN
  have he := mul_le_mul_of_nonneg_left (show mainD N q ≤ offDiag q + u from hN.2)
    (show 0 ≤ coeffA i + u by positivity)
  exact hN.1.trans (he.trans (by nlinarith only [hv, mul_le_mul_of_nonneg_left hu hp.le]))

theorem classD_diag (N q i j : ℕ) (x : ZMod q) :
    classD N q (residual N i) (residual N i) j j x =
    logn N * classMass N q (squared N i) j x := by
  unfold classD classMass classMean
  rw [← mul_div_assoc,mul_left_comm, mul_sum _ _ (logn N)]
  refine congrArg (fun v : ℝ => (q:ℝ)*v/(2*N)) (sum_congr rfl fun n _ => ?_)
  by_cases h : 2^j ≤ n
  · simp only [tr,ite_eq_left h, ← sq,residual_sq,mul_ite,mul_zero]
  · simp [tr,h]

theorem classMass_weighted {q : ℕ} [NeZero q] {N i j : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x, classMass N q (squared N i) j x ≤ scoreD i / 2 * rho q j x + ε) :
    diffEntry N (length N) q (residual N i) (residual N i) j j ≤
      logn N * (scoreD i / 2 * refB q j + maxW2*ε) := by
  rw [← restore_D,← restore_kernelB,← avg_const q (maxW2*ε), ← avg_add,← avg_smul]
  apply avg_mono
  intro x
  rw [classD_diag,mul_left_comm (wfD q x) (logn N)]
  have hw := wfD_bounds q x
  apply mul_le_mul_of_nonneg_left _ (Real.log_natCast_nonneg N)
  have he := mul_le_mul_of_nonneg_left (h x) hw.1
  rw [mul_add] at he
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hw.2 hε))

theorem rough_diag_entry {i q : ℕ} [NeZero q] (h : RoughMass q i)
    (ε : ℝ) (hε : 0 < ε) :
    EventuallyEven fun N => Ediag N q (residual N i) (residual N i) ≤
      scoreD i / 2 * (logn N / (length N:ℝ) * exAvg (length N) (refB q)) +
      (logn N / (length N:ℝ)) * (maxW2 * ε) := by
  have H := h ε hε
  unfold EventuallyEven at *
  filter_upwards [H,length_pos] with N hN hL hev
  have hu := exAvg_mono (fun j hj => classMass_weighted hε.le (hN hev j hj))
  rw [exAvg_mul, exAvg_add, exAvg_mul, exAvg_const _ _ hL] at hu
  exact (div_le_div_of_nonneg_right hu (Nat.cast_nonneg _)).trans_eq (by ring)

theorem rough_diag {i q : ℕ} [NeZero q] (hi : i < 104)
    (hq : Odd q) (h : RoughMass q i)
    (ε : ℝ) (hε : 0 < ε) : EventuallyEven fun N =>
      Ediag N q (residual N i) (residual N i) ≤
      1/2 * Real.log 2 * coeffB i * diagonal q + ε := by
  let u := ε / (2*maxW2)
  have hM := maxW2_pos
  have hu : 0 < u := by unfold u;positivity
  have he : maxW2 * u = ε/2 := by unfold u;field_simp
  have hlim := ((B_scaled_limit q hq).const_mul (scoreD i / 2)).add
    (inverse_ratio.mul_const (maxW2 * u))
  have hb : scoreD i / 2 * (Real.log 2 * diagonal q) + Real.log 2 * (maxW2 * u) <
      1/2 * Real.log 2 * coeffB i * diagonal q + ε := by
    rw [score_D_eq hi,he]
    nlinarith only [mul_lt_mul_of_pos_right Real.log_two_lt_d9 hε,hε]
  have hh := rough_diag_entry h u hu
  unfold EventuallyEven at *
  filter_upwards [hh,hlim.eventually (gt_mem_nhds hb)] with N hN hh' hev
  exact (hN hev).trans (le_of_lt hh')

theorem rough_bound {i q : ℕ} [NeZero q] (hi : i < 104) (hq : Odd q)
    (hm : RoughMass q i) (hs : RoughUpper q i)
    (hd : Asymp (fun N ε => DifferenceAt N q ε)) : RoughBound q i := by
  intro ε hε
  have hu : 0 < ε/2 := by positivity
  refine ev_mono (ev_and (rough_off hi hs hd _ hu) (rough_diag hi hq hm _ hu)) ?_
  intro N h
  rw [roughMean,diff_split,layerTarget]
  linarith only [h.1,h.2]

end K3
end

/-! §§6–8. The approximation and the test integral suffice for the
restricted estimate. All functions and all normalizations are fixed. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped ComplexConjugate
namespace K3

def layerSet (N i : ℕ) := {x : Torus | radius i < height N x}

theorem layerSet_meas (N i : ℕ) : MeasurableSet (layerSet N i) :=
  measurableSet_lt measurable_const (height_meas N)

def shiftedPoly (N q : ℕ) (a : ℕ → ℝ) :=
  poly (cutoff N (length N)) (shifted N (length N) q a)

def remainder (N q i : ℕ) := shiftedPoly N q (residual N i)

def discrepancy (N q i : ℕ) := shiftedPoly N q (W N i) - shiftedPoly N q (model N q)

theorem shiftedPoly_cont (N q : ℕ) (a : ℕ → ℝ) :
    Continuous (shiftedPoly N q a) := continuous_poly _ _

theorem shiftedPoly_sub (N q : ℕ) (a b : ℕ → ℝ) :
    shiftedPoly N q (fun k => a k - b k) = shiftedPoly N q a - shiftedPoly N q b := by
  have he : shifted N (length N) q (fun k => a k - b k) =
      fun n => shifted N (length N) q a n - shifted N (length N) q b n := by
    funext n
    rw [shifted,conv_sub_left,mul_sub]
    rfl
  funext x
  rw [shiftedPoly,he,poly_sub]
  rfl

theorem error_sub (N q : ℕ) :
    fourierError N q = shiftedPoly N q (P N) - shiftedPoly N q (model N q) := by
  ext1 x
  exact poly_sub _ (A N (length N) (weight q)) _ x

theorem discrepancy_eq (N q i : ℕ) (h : (fun n => P N n - W N i n) = residual N i) :
    fourierError N q - remainder N q i = discrepancy N q i := by
  rw [remainder, ← h, shiftedPoly_sub,error_sub,discrepancy]
  abel

theorem tail_eq (N q i : ℕ) :
    tailEnergy N q (radius i) = onSet (layerSet N i) (fourierError N q) / (2*(N:ℝ)) := by
  unfold tailEnergy mass energy
  rw [integral_div]
  rfl

theorem rough_parseval (N q i : ℕ) :
    whole (remainder N q i) / (2*(N:ℝ)) = roughMean N q i := by
  rw [roughMean,diffMean_eq,whole,remainder,shiftedPoly,parseval]
  simp only [sq]

def HasTests (q i : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → EventuallyEven fun N =>
    ∃ f : Torus → ℂ, OnCircle f ∧ (∀ x ∉ layerSet N i, f x = 0) ∧
      onSet (layerSet N i) (fourierError N q - f) ≤ ε * N ∧
      ‖testIntegral (discrepancy N q i) f‖ ≤ ε * N

def Replacement (q i : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → EventuallyEven fun N =>
    tailEnergy N q (radius i) ≤ roughMean N q i + ε

theorem transfer {q i : ℕ} (hi : i < 104) (h : HasTests q i) : Replacement q i := by
  intro ε hε
  have hh := h (ε/2) (by positivity)
  unfold EventuallyEven at *
  filter_upwards [hh,residual_eq hi,eventually_gt_atTop 0] with N ht hr hn hev
  obtain ⟨f,hf,h0,ha,hb⟩ := ht hev
  have he := test_le (F:=fourierError N q) (G:=remainder N q i)
    (continuous_L2 (continuous_poly _ _)) (continuous_L2 (continuous_poly _ _))
    hf _ h0
  rw [discrepancy_eq _ _ _ hr] at he
  have hp : 0 < 2*(N:ℝ) := by positivity
  rw [tail_eq,← rough_parseval,div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  linarith only [he,ha,hb, mul_pos hε (show (0:ℝ)<N by positivity)]

theorem restricted_from_transfer {b : ℕ} (hb : 2 ≤ b) (ho : OrderBound b)
    (ht : ∀ i < 104, Replacement (primorialOdd b) i)
    (hm : ∀ i < 104, RoughMass (primorialOdd b) i)
    (hs : ∀ i < 104, RoughUpper (primorialOdd b) i) :
    Restricted (primorialOdd b) := by
  intro i h ε hε
  have hi := mem_range.mp h
  have hr := rough_bound hi (primorialOdd_odd b) (hm i hi) (hs i hi) (difference_law hb ho)
  have hu : 0 < ε/2 := by positivity
  refine ev_mono (ev_and (ht i hi _ hu) (hr _ hu)) ?_
  intro N hN
  change _ ≤ layerTarget (primorialOdd b) i + ε
  linarith only [hN.1,hN.2]

end K3
end
