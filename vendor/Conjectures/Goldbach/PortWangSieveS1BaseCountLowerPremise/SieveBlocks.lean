import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.BrunBlocks
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.SieveCharacters
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.SieveLayers
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.SupportLevels
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.SieveRegions
import Conjectures.Goldbach.ReflectedLowerTailDensity

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/SieveBlocks.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
# Brun weights for small primes

Adapted from logtrusoul, Dyadic2kLitRiNarrowStripSieve (Apache-2.0).
These excerpts use the shared Fourier and character lemmas from
Dyadic2kLitHighModulusGhClosure to avoid duplicate declarations.
-/

/- BrunWeights -/
section
namespace Dyadic2k.RI
noncomputable section

open Finset
open ErdosStraus.BrunHooley ErdosStraus.RoughEstimates

private theorem odd_prod_of_odd (S : Finset ℕ) (hs : ∀ p ∈ S, Odd p) : Odd (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    rw [prod_insert hp]
    exact (hs p (mem_insert_self _ _)).mul (ih (fun q hq => hs q (mem_insert_of_mem hq)))

open scoped Classical in
def brunBlockWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (k : ι → ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else ∑ f ∈ choices P k, if selectedProduct f = n then sign f else 0,
    by simp⟩

private theorem brunBlockWeight_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (k : ι → ℕ) {n : ℕ} (hn : n ≠ 0) :
    brunBlockWeight P k n = ∑ f ∈ choices P k, if selectedProduct f = n then sign f else 0 := by
  classical
  simp [brunBlockWeight, hn]

theorem brunBlockWeight_abs_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (k : ι → ℕ) (hP : ∀ j p, p ∈ P j → p.Prime)
    (hdisj : Pairwise (fun j k => Disjoint (P j) (P k))) (n : ℕ) :
    |brunBlockWeight P k n| ≤ 1 := by
  classical
  by_cases hn : n = 0
  · simp [hn]
  rw [brunBlockWeight_apply P k hn]
  by_cases h : ∃ f ∈ choices P k, selectedProduct f = n
  · obtain ⟨f, hf, hfn⟩ := h
    rw [sum_eq_single_of_mem f hf, ite_eq_left hfn, abs_sign]
    intro g hg hgf
    exact ite_eq_right (fun he => hgf (choices_product_injOn P hP hdisj k hg hf (he.trans hfn.symm)))
  · rw [sum_eq_zero (fun f hf => ite_eq_right (fun he => h ⟨f, hf, he⟩))]
    norm_num

theorem brunBlockWeight_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (k : ι → ℕ) (hP : ∀ j p, p ∈ P j → p.Prime ∧ Odd p)
    (hdisj : Pairwise (fun j k => Disjoint (P j) (P k))) (U : ℕ) (B : ι → ℝ)
    (hB : ∀ j, 1 ≤ B j) (hbound : ∀ j p, p ∈ P j → (p : ℝ) ≤ B j)
    (hbudget : (∏ j, B j ^ k j) ≤ U) :
    ∀ n, ¬ (Odd n ∧ n ≤ U) → brunBlockWeight P k n = 0 := by
  classical
  intro n hn
  by_cases hzero : n = 0
  · simp [hzero]
  rw [brunBlockWeight_apply P k hzero]
  apply sum_eq_zero
  intro f hf
  apply ite_eq_right
  rintro rfl
  have hodd : Odd (selectedProduct f) := by
    apply odd_prod_of_odd
    intro p hp
    obtain ⟨j, _, hpf⟩ := mem_biUnion.mp hp
    exact (hP j p ((mem_choices.mp hf j).1 hpf)).2
  exact hn ⟨hodd, by exact_mod_cast (selectedProduct_le_block_budget P hdisj k B hB hbound hf).trans hbudget⟩

private theorem sum_brunBlockWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (k : ι → ℕ) (S : Finset ℕ) (a : ℕ → ℝ)
    (hS : ∀ n ∈ S, n ≠ 0) :
    ∑ n ∈ S, brunBlockWeight P k n * a n =
      ∑ f ∈ choices P k, if selectedProduct f ∈ S then sign f * a (selectedProduct f) else 0 := by
  classical
  calc
    _ = ∑ n ∈ S, ∑ f ∈ choices P k, (if selectedProduct f = n then sign f else 0) * a n := by
      apply sum_congr rfl
      intro n hn
      rw [brunBlockWeight_apply P k (hS n hn), sum_mul]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro f _
      by_cases h : selectedProduct f ∈ S
      · rw [sum_eq_single_of_mem _ h, ite_eq_left h, ite_eq_left rfl]
        intro n _ hne
        simp [Ne.symm hne]
      · rw [ite_eq_right h]
        apply sum_eq_zero
        intro n hn
        have hne : selectedProduct f ≠ n := fun e => h (e ▸ hn)
        simp [hne]

theorem brunBlockWeight_divisorSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (k : ι → ℕ) (hP : ∀ j p, p ∈ P j → p.Prime)
    {m : ℕ} (hm : m ≠ 0) :
    divisorSum (brunBlockWeight P k) m = FareyBrun.box P (fun p => if p ∣ m then 1 else 0) k := by
  classical
  have hsum := sum_brunBlockWeight P k m.divisors (fun _ => 1) (fun n hn =>
    (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hn).1 (Nat.pos_of_ne_zero hm)).ne')
  simp only [mul_one] at hsum
  rw [divisorSum, hsum, FareyBrun.box, prod_truncation_eq_sum_choices]
  apply sum_congr rfl
  intro f hf
  have hiff : selectedProduct f ∈ m.divisors ↔ ∀ j p, p ∈ f j → p ∣ m := by
    rw [Nat.mem_divisors, and_iff_left hm]
    constructor
    · intro h j p hp
      exact (dvd_prod_of_mem _ (mem_biUnion.mpr ⟨j, mem_univ _, hp⟩)).trans h
    · intro h
      have hsub : selected f ⊆ m.primeFactors := by
        intro p hp
        obtain ⟨j, _, hpj⟩ := mem_biUnion.mp hp
        exact Nat.mem_primeFactors.mpr ⟨selected_primes hP hf p hp, h j p hpj, hm⟩
      exact (prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd m)
  by_cases h : selectedProduct f ∈ m.divisors
  · have hp : (∏ j, ∏ p ∈ f j, if p ∣ m then (1 : ℝ) else 0) = 1 :=
      prod_eq_one (fun j _ => prod_eq_one (fun p hp => ite_eq_left (hiff.mp h j p hp)))
    rw [ite_eq_left h, hp, mul_one]
  · have hfail : ¬ ∀ j p, p ∈ f j → p ∣ m := fun hn => h (hiff.mpr hn)
    push Not at hfail
    obtain ⟨j, p, hp, hpn⟩ := hfail
    have hp0 : (∏ j, ∏ p ∈ f j, if p ∣ m then (1 : ℝ) else 0) = 0 :=
      prod_eq_zero (mem_univ j) (prod_eq_zero hp (ite_eq_right hpn))
    rw [ite_eq_right h, hp0, mul_zero]

def brunUpperWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (r : ι → ℕ) : ArithmeticFunction ℝ :=
  brunBlockWeight P (fun j => 2 * r j)

def brunLowerWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (r : ι → ℕ) : ArithmeticFunction ℝ :=
  let k := fun j => 2 * r j
  ⟨fun n => brunBlockWeight P k n - ∑ j,
    (brunBlockWeight P k n - brunBlockWeight P (Function.update k j (k j + 1)) n), by simp⟩

/-- The block coefficients satisfy the two pointwise sieve inequalities. -/
theorem brunWeights_pointwise {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (r : ι → ℕ) (hP : ∀ j p, p ∈ P j → p.Prime)
    {m : ℕ} (hm : m ≠ 0) :
    divisorSum (brunLowerWeight P r) m ≤ (if ∀ j p, p ∈ P j → ¬ p ∣ m then 1 else 0) ∧
    (if ∀ j p, p ∈ P j → ¬ p ∣ m then 1 else 0) ≤ divisorSum (brunUpperWeight P r) m := by
  classical
  let k := fun j => 2 * r j
  let w := fun p : ℕ => if p ∣ m then (1 : ℝ) else 0
  have hLower : divisorSum (brunLowerWeight P r) m = FareyBrun.lower P w r := by
    change (∑ d ∈ m.divisors, (brunBlockWeight P k d - ∑ j,
      (brunBlockWeight P k d - brunBlockWeight P (Function.update k j (k j + 1)) d))) = _
    rw [sum_sub_distrib, sum_comm]
    have hs : (∑ j, ∑ d ∈ m.divisors,
        (brunBlockWeight P k d - brunBlockWeight P (Function.update k j (k j + 1)) d)) =
        ∑ j, (divisorSum (brunBlockWeight P k) m -
          divisorSum (brunBlockWeight P (Function.update k j (k j + 1))) m) :=
      sum_congr rfl (fun _ _ => sum_sub_distrib _ _)
    rw [hs]
    change divisorSum (brunBlockWeight P k) m - ∑ j,
      (divisorSum (brunBlockWeight P k) m - divisorSum (brunBlockWeight P (Function.update k j (k j + 1))) m) = _
    simp only [brunBlockWeight_divisorSum P _ hP hm, FareyBrun.lower, k, w]
  refine ⟨hLower ▸ FareyBrun.lower_indicator P (fun p => p ∣ m) r, ?_⟩
  rw [brunUpperWeight, brunBlockWeight_divisorSum P _ hP hm]
  change _ ≤ ∏ j, truncation (P j) w (2 * r j)
  have hw (p : ℕ) : 0 ≤ w p ∧ w p ≤ 1 := by unfold w; split <;> norm_num
  have hlocal (j : ι) : (∏ p ∈ P j, (1 - w p)) ≤ truncation (P j) w (2 * r j) := by
    simpa [pow_mul, sub_nonneg] using (bonferroni (P j) w (fun p _ => hw p) (2 * r j)).1
  have hprod := prod_le_prod₀ (s := (univ : Finset ι))
    (fun j _ => prod_nonneg (fun p _ => sub_nonneg.mpr (hw p).2)) (fun j _ => hlocal j)
  by_cases hall : ∀ j p, p ∈ P j → ¬ p ∣ m
  · have he : (∏ j, ∏ p ∈ P j, (1 - w p)) = 1 := by
      apply prod_eq_one
      intro j _
      apply prod_eq_one
      intro p hp
      simp [w, hall j p hp]
    rw [ite_eq_left hall]
    rwa [he] at hprod
  · rw [ite_eq_right hall]
    have hz : 0 ≤ ∏ j, ∏ p ∈ P j, (1 - w p) :=
      prod_nonneg (fun j _ => prod_nonneg (fun p _ => sub_nonneg.mpr (hw p).2))
    exact hz.trans hprod

theorem brunBlockWeight_totient_mass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (k : ι → ℕ) (hP : ∀ j p, p ∈ P j → p.Prime ∧ Odd p)
    (hdisj : Pairwise (fun j k => Disjoint (P j) (P k))) (U : ℕ) (B : ι → ℝ)
    (hB : ∀ j, 1 ≤ B j) (hbound : ∀ j p, p ∈ P j → (p : ℝ) ≤ B j)
    (hbudget : (∏ j, B j ^ k j) ≤ U) :
    oddTotientMass U (brunBlockWeight P k) = FareyBrun.box P (fun p => 1 / ((p : ℝ) - 1)) k := by
  classical
  have hsum := sum_brunBlockWeight P k (oddModuli U) (fun n => 1 / n.totient)
    (fun n hn => (by have := (mem_Icc.mp (mem_filter.mp hn).1).1; omega))
  simp only [mul_one_div] at hsum
  rw [oddTotientMass, hsum, FareyBrun.box, prod_truncation_eq_sum_choices]
  apply sum_congr rfl
  intro f hf
  have hpr := selected_primes (fun j p hp => (hP j p hp).1) hf
  have hodd (p : ℕ) (hp : p ∈ selected f) : Odd p := by
    obtain ⟨j, _, hpf⟩ := mem_biUnion.mp hp
    exact (hP j p ((mem_choices.mp hf j).1 hpf)).2
  have hmem : selectedProduct f ∈ oddModuli U := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨selectedProduct_pos (fun j p hp => (hP j p hp).1) hf,
      by exact_mod_cast (selectedProduct_le_block_budget P hdisj k B hB hbound hf).trans hbudget⟩,
      odd_prod_of_odd _ hodd⟩
  rw [ite_eq_left hmem]
  have htot (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
      (∏ p ∈ s, p).totient = ∏ p ∈ s, (p - 1) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert p s hp ih =>
      have hps (q : ℕ) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
      have hpp := hs p (mem_insert_self _ _)
      have hcop : p.Coprime (∏ q ∈ s, q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        exact (Nat.coprime_primes hpp (hps q hq)).mpr (fun e => hp (e ▸ hq))
      rw [prod_insert hp, prod_insert hp, Nat.totient_mul hcop, Nat.totient_prime hpp, ih hps]
  have hdis' : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint f := by
    intro j _ k' _ hjk
    exact disjoint_left.mpr (fun p hpj hpk =>
      disjoint_left.mp (hdisj hjk) ((mem_choices.mp hf j).1 hpj) ((mem_choices.mp hf k').1 hpk))
  have hmass : (1 : ℝ) / (selectedProduct f).totient =
      ∏ j, ∏ p ∈ f j, 1 / ((p : ℝ) - 1) := by
    calc
      _ = ∏ p ∈ selected f, 1 / ((p : ℝ) - 1) := by
        unfold selectedProduct
        rw [htot _ hpr, Nat.cast_prod, one_div, ← prod_inv_distrib]
        apply prod_congr rfl
        intro p hp
        rw [Nat.cast_sub (hpr p hp).one_lt.le, Nat.cast_one, one_div]
      _ = _ := prod_biUnion hdis'
  rw [← mul_one_div, hmass]

private theorem block_budget_mono {ι : Type*} [Fintype ι] (B : ι → ℝ) (hB : ∀ j, 1 ≤ B j)
    {k l : ι → ℕ} (h : ∀ j, k j ≤ l j) : (∏ j, B j ^ k j) ≤ ∏ j, B j ^ l j :=
  prod_le_prod₀ (fun j _ => pow_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans (hB j)) _)
    (fun j _ => pow_le_pow_right₀ (hB j) (h j))

private theorem update_budget_le {ι : Type*} [DecidableEq ι] (k : ι → ℕ) (j i : ι) :
    Function.update k j (k j + 1) i ≤ k i + 1 := by
  by_cases h : i = j
  · subst i; simp
  · simp [Function.update_of_ne h]

theorem brunWeights_supported {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (r : ι → ℕ) (hP : ∀ j p, p ∈ P j → p.Prime ∧ Odd p)
    (hdisj : Pairwise (fun j k => Disjoint (P j) (P k))) (U : ℕ) (B : ι → ℝ)
    (hB : ∀ j, 1 ≤ B j) (hbound : ∀ j p, p ∈ P j → (p : ℝ) ≤ B j)
    (hbudget : (∏ j, B j ^ (2 * r j + 1)) ≤ U) :
    ∀ n, ¬ (Odd n ∧ n ≤ U) → brunLowerWeight P r n = 0 ∧ brunUpperWeight P r n = 0 := by
  intro n hn
  let k := fun j => 2 * r j
  have hbase := brunBlockWeight_support P k hP hdisj U B hB hbound
    ((block_budget_mono B hB (fun j => Nat.le_succ (k j))).trans hbudget) n hn
  have hstep (j : ι) := brunBlockWeight_support P (Function.update k j (k j + 1)) hP hdisj U B hB hbound
    ((block_budget_mono B hB (update_budget_le k j)).trans hbudget) n hn
  refine ⟨?_, hbase⟩
  change brunBlockWeight P k n - ∑ j,
      (brunBlockWeight P k n - brunBlockWeight P (Function.update k j (k j + 1)) n) = 0
  simp [hbase, hstep]

/-- The two arithmetic-function weights inherit the precise relative Euler
    product bounds from the finite block sieve. -/
theorem brunWeights_totient_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (r : ι → ℕ) (hP : ∀ j p, p ∈ P j → p.Prime ∧ Odd p)
    (hdisj : Pairwise (fun j k => Disjoint (P j) (P k))) (U : ℕ) (B : ι → ℝ)
    (hB : ∀ j, 1 ≤ B j) (hbound : ∀ j p, p ∈ P j → (p : ℝ) ≤ B j)
    (hbudget : (∏ j, B j ^ (2 * r j + 1)) ≤ U) (e : ℝ)
    (htail : let w := fun p : ℕ => 1 / ((p : ℝ) - 1);
      (∑ j, ((∑ p ∈ P j, w p) ^ (2 * r j + 1) / ((2 * r j + 1).factorial : ℝ)) /
        (∏ p ∈ P j, (1 - w p))) ≤ e) :
    let V := ∏ j, ∏ p ∈ P j, (1 - 1 / ((p : ℝ) - 1))
    V * (1 - e * Real.exp e) ≤ oddTotientMass U (brunLowerWeight P r) ∧
      oddTotientMass U (brunUpperWeight P r) ≤ V * Real.exp e ∧
      V ≤ oddTotientMass U (brunUpperWeight P r) ∧
      oddTotientMass U (brunLowerWeight P r) ≤ oddTotientMass U (brunUpperWeight P r) := by
  let k := fun j => 2 * r j
  let w := fun p : ℕ => 1 / ((p : ℝ) - 1)
  have hw (j : ι) (p : ℕ) (hp : p ∈ P j) : 0 ≤ w p ∧ w p < 1 := by
    have hp3 : 2 < p := by
      rcases (hP j p hp).1.eq_two_or_odd with h | _
      · have ho := (hP j p hp).2
        rw [h] at ho
        exact ((by decide : ¬ Odd (2 : ℕ)) ho).elim
      · have hl := (hP j p hp).1.two_le
        have hodd := (hP j p hp).2
        omega
    have hp3' : (2 : ℝ) < p := by exact_mod_cast hp3
    have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    exact ⟨one_div_nonneg.mpr hpos.le, (div_lt_one hpos).mpr (by linarith)⟩
  have hbase := brunBlockWeight_totient_mass P k hP hdisj U B hB hbound
    ((block_budget_mono B hB (fun j => Nat.le_succ (k j))).trans hbudget)
  have hstep (j : ι) := brunBlockWeight_totient_mass P (Function.update k j (k j + 1)) hP hdisj U B hB hbound
    ((block_budget_mono B hB (update_budget_le k j)).trans hbudget)
  have hLower : oddTotientMass U (brunLowerWeight P r) = FareyBrun.lower P w r := by
    change (∑ d ∈ oddModuli U, (brunBlockWeight P k d - ∑ j,
      (brunBlockWeight P k d - brunBlockWeight P (Function.update k j (k j + 1)) d)) / d.totient) = _
    simp_rw [sub_div, sum_div]
    rw [sum_sub_distrib, sum_comm]
    simp_rw [sub_div]
    have hs : (∑ j, ∑ d ∈ oddModuli U,
        (brunBlockWeight P k d / d.totient - brunBlockWeight P (Function.update k j (k j + 1)) d / d.totient)) =
        ∑ j, (oddTotientMass U (brunBlockWeight P k) -
          oddTotientMass U (brunBlockWeight P (Function.update k j (k j + 1)))) :=
      sum_congr rfl (fun _ _ => sum_sub_distrib _ _)
    rw [hs]
    change oddTotientMass U (brunBlockWeight P k) - ∑ j,
      (oddTotientMass U (brunBlockWeight P k) -
        oddTotientMass U (brunBlockWeight P (Function.update k j (k j + 1)))) = _
    simp only [hbase, hstep, FareyBrun.lower, k, w]
  have hUpper : oddTotientMass U (brunUpperWeight P r) = FareyBrun.box P w k := hbase
  rw [hLower, hUpper]
  have hprod (j : ι) : 0 ≤ ∏ p ∈ P j, (1 - w p) :=
    prod_nonneg (fun p hp => sub_nonneg.mpr (hw j p hp).2.le)
  have hloc (j : ι) : (∏ p ∈ P j, (1 - w p)) ≤ truncation (P j) w (2 * r j) := by
    simpa [pow_mul, sub_nonneg] using
      (bonferroni (P j) w (fun p hp => ⟨(hw j p hp).1, (hw j p hp).2.le⟩) (2 * r j)).1
  refine ⟨FareyBrun.lower_model P r w hw e htail, ?_, ?_, ?_⟩
  · exact (product_truncation_upper P w hw r).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htail) (prod_nonneg (fun j _ => hprod j)))
  · exact prod_le_prod₀ (fun j _ => hprod j) (fun j _ => hloc j)
  · rw [FareyBrun.lower_as_error]
    exact sub_le_self _ (sum_nonneg (fun j _ => mul_nonneg
      (elementary_nonneg _ _ (fun p hp => (hw j p hp).1) _)
      (prod_nonneg (fun i _ => (hprod i).trans (hloc i)))))

private theorem brun_choices_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) {k l : ι → ℕ} (h : ∀ j, k j ≤ l j) : choices P k ⊆ choices P l := by
  intro f hf
  exact mem_choices.mpr (fun j => ⟨(mem_choices.mp hf j).1, (mem_choices.mp hf j).2.trans (h j)⟩)

theorem brunLowerWeight_abs_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (r : ι → ℕ) (hP : ∀ j p, p ∈ P j → p.Prime)
    (hdisj : Pairwise (fun j k => Disjoint (P j) (P k))) (n : ℕ) :
    |brunLowerWeight P r n| ≤ 1 := by
  classical
  by_cases hn : n = 0
  · simp [hn]
  let k := fun j => 2 * r j
  let l := fun j => k j + 1
  let extend := fun j => Function.update k j (k j + 1)
  have hkl : ∀ j, k j ≤ l j := fun _ => Nat.le_succ _
  have hle (j i : ι) : extend j i ≤ l i := update_budget_le k j i
  have hge (j i : ι) : k i ≤ extend j i := by
    by_cases hi : i = j
    · subst i; simp [extend]
    · simp [extend, Function.update_of_ne hi]
  change |brunBlockWeight P k n - ∑ j,
    (brunBlockWeight P k n - brunBlockWeight P (extend j) n)| ≤ 1
  by_cases h : ∃ f ∈ choices P l, selectedProduct f = n
  · obtain ⟨f, hf, hfn⟩ := h
    have he (s : ι → ℕ) (hs : ∀ j, s j ≤ l j) :
        brunBlockWeight P s n = if f ∈ choices P s then sign f else 0 := by
      rw [brunBlockWeight_apply P s hn]
      have huniq (g : ι → Finset ℕ) (hg : g ∈ choices P s) (hgn : selectedProduct g = n) : g = f :=
        choices_product_injOn P hP hdisj l (brun_choices_mono P hs hg) hf (hgn.trans hfn.symm)
      by_cases hf' : f ∈ choices P s
      · rw [sum_eq_single_of_mem f hf', ite_eq_left hf', ite_eq_left hfn]
        exact fun g hg hgf => ite_eq_right (fun hgn => hgf (huniq g hg hgn))
      · rw [ite_eq_right hf']
        exact sum_eq_zero (fun g hg => ite_eq_right (fun hgn => hf' ((huniq g hg hgn) ▸ hg)))
    simp_rw [he k hkl, he (extend _) (hle _)]
    by_cases hk : f ∈ choices P k
    · have hu (j : ι) : f ∈ choices P (extend j) := brun_choices_mono P (hge j) hk
      simp [hk, hu, abs_sign]
    · by_cases hsome : ∃ j, f ∈ choices P (extend j)
      · obtain ⟨j, hj⟩ := hsome
        have huniq (i : ι) (hne : i ≠ j) : f ∉ choices P (extend i) := by
          intro hi
          apply hk
          apply mem_choices.mpr
          intro a
          refine ⟨(mem_choices.mp hj a).1, ?_⟩
          by_cases ha : a = j
          · subst a
            simpa only [extend, Function.update_of_ne (Ne.symm hne)] using (mem_choices.mp hi j).2
          · simpa only [extend, Function.update_of_ne ha] using (mem_choices.mp hj a).2
        simp only [hk, ite_false, zero_sub]
        rw [sum_eq_single_of_mem j (mem_univ _), ite_eq_left hj, neg_neg, abs_sign]
        exact fun i _ hij => by simp only [ite_eq_right (huniq i hij), neg_zero]
      · have hout (j : ι) : f ∉ choices P (extend j) := fun hj => hsome ⟨j, hj⟩
        simp [hk, hout]
  · have he (s : ι → ℕ) (hs : ∀ j, s j ≤ l j) : brunBlockWeight P s n = 0 := by
      rw [brunBlockWeight_apply P s hn]
      exact sum_eq_zero (fun f hf => ite_eq_right (fun hfn => h ⟨f, brun_choices_mono P hs hf, hfn⟩))
    simp [he k hkl, fun j => he (extend j) (hle j)]

private theorem brunBlockWeight_primeSupport {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (k : ι → ℕ) (hP : ∀ j p, p ∈ P j → p.Prime)
    {n p : ℕ} (hp : p ∈ n.primeFactors) (hn : brunBlockWeight P k n ≠ 0) :
    p ∈ univ.biUnion P := by
  classical
  have hn0 : n ≠ 0 := fun h => hn (by simp [h])
  rw [brunBlockWeight_apply P k hn0] at hn
  obtain ⟨f, hf, hterm⟩ := exists_ne_zero_of_sum_ne_zero hn
  have he : selectedProduct f = n := by by_contra! h; exact hterm (ite_eq_right h)
  have hpf : n.primeFactors = selected f := he ▸ Nat.primeFactors_prod (selected_primes hP hf)
  obtain ⟨j, _, hpj⟩ := mem_biUnion.mp (hpf ▸ hp)
  exact mem_biUnion.mpr ⟨j, mem_univ _, (mem_choices.mp hf j).1 hpj⟩

theorem brunWeights_primeSupport {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (r : ι → ℕ) (hP : ∀ j p, p ∈ P j → p.Prime)
    {n p : ℕ} (hp : p ∈ n.primeFactors) :
    ¬ p ∈ univ.biUnion P → brunLowerWeight P r n = 0 ∧ brunUpperWeight P r n = 0 := by
  classical
  intro hnot
  have hzero (k : ι → ℕ) : brunBlockWeight P k n = 0 := by
    by_contra! hne
    exact hnot (brunBlockWeight_primeSupport P k hP hp hne)
  constructor
  · let k := fun j => 2 * r j
    change brunBlockWeight P k n - ∑ j,
      (brunBlockWeight P k n - brunBlockWeight P (Function.update k j (k j + 1)) n) = 0
    simp [hzero]
  · exact hzero _

end
end Dyadic2k.RI
end

/- BrunControls -/
section
namespace Dyadic2k.RI
noncomputable section

open Filter Finset
open ErdosStraus.BrunHooley

private theorem exp_neg_bound_of_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ p ∈ s, 0 ≤ w p ∧ w p ≤ 1 / 2) {C : ℝ} (hC : (∑ p ∈ s, w p) ≤ C) :
    Real.exp (-2 * C) ≤ ∏ p ∈ s, (1 - w p) := by
  have hpoint (p : ι) (hp : p ∈ s) : Real.exp (-2 * w p) ≤ 1 - w p := by
    obtain ⟨h₀, h₁⟩ := hw p hp
    have hpos : 0 < 1 - w p := by linarith
    have hs := Real.one_sub_inv_le_log_of_pos hpos
    apply (Real.le_log_iff_exp_le hpos).mp
    apply le_trans _ hs
    have hAlg : 1 / (1 - w p) ≤ 1 + 2 * w p := by
      apply (div_le_iff₀ hpos).mpr
      nlinarith only [mul_nonneg h₀ (show 0 ≤ 1 - 2 * w p by linarith)]
    rw [inv_eq_one_div]
    linarith
  calc
    _ ≤ Real.exp (∑ p ∈ s, -2 * w p) := by
      rw [← mul_sum]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hC (by norm_num))
    _ = ∏ p ∈ s, Real.exp (-2 * w p) := Real.exp_sum _ _
    _ ≤ _ := prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) hpoint

private theorem factorial_tail_uniform {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ L : ℕ, ∀ M : ℕ, (∑ j ∈ range M,
      C ^ (2 * (L + j) + 1) / ((2 * (L + j) + 1).factorial : ℝ)) ≤ ε := by
  let f := fun j : ℕ => C ^ j / (j.factorial : ℝ)
  have hf : Summable f := Real.summable_pow_div_factorial C
  have hnon (j : ℕ) : 0 ≤ f j := by dsimp [f]; positivity
  obtain ⟨L, hL⟩ := eventually_atTop.mp
    (hf.hasSum.tendsto_sum_nat.eventually_const_lt (show (∑' n, f n) - ε < ∑' n, f n by linarith))
  refine ⟨L, fun M => ?_⟩
  let g := fun j : ℕ => 2 * (L + j) + 1
  let T := (range M).image g
  have hg : Function.Injective g := by intro i j h; dsimp [g] at h; omega
  have hdis : Disjoint (range L) T := by
    rw [disjoint_left]
    intro j hj hi
    obtain ⟨i, _, hij⟩ := mem_image.mp hi
    have hjL := mem_range.mp hj
    dsimp [g] at hij
    omega
  have hsum := hf.sum_le_tsum (range L ∪ T) (fun n _ => hnon n)
  rw [sum_union hdis] at hsum
  change (∑ j ∈ range M, f (g j)) ≤ ε
  rw [← sum_image (fun a _ b _ hab => hg hab)]
  exact (by linarith only [hsum, hL L le_rfl] : (∑ n ∈ T, f n) ≤ ε)

/-- A common bound on each block's local density gives an arbitrarily small
    total omitted factorial tail with truncation ranks increasing by one. -/
theorem brun_tail_arbitrarily_small (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ L : ℕ, ∀ M : ℕ, ∀ (P : Fin M → Finset ℕ) (w : ℕ → ℝ),
      (∀ j p, p ∈ P j → 0 ≤ w p ∧ w p ≤ 1 / 2) →
      (∀ j, (∑ p ∈ P j, w p) ≤ C) →
      (∑ j, ((∑ p ∈ P j, w p) ^ (2 * (L + j.val) + 1) /
        ((2 * (L + j.val) + 1).factorial : ℝ)) / (∏ p ∈ P j, (1 - w p))) ≤ ε := by
  obtain ⟨L, hL⟩ := factorial_tail_uniform hC (mul_pos hε (Real.exp_pos (-2 * C)))
  refine ⟨L, ?_⟩
  intro M P w hw hbound
  have hV (j : Fin M) := exp_neg_bound_of_sum (P j) w (hw j) (hbound j)
  calc
    _ ≤ ∑ j : Fin M, (C ^ (2 * (L + j.val) + 1) /
        ((2 * (L + j.val) + 1).factorial : ℝ)) / Real.exp (-2 * C) := by
      apply sum_le_sum
      intro j _
      have hn : 0 ≤ ∑ p ∈ P j, w p := sum_nonneg (fun p hp => (hw j p hp).1)
      apply div_le_div₀ (by positivity) _ (Real.exp_pos _) (hV j)
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hn (hbound j) _) (by positivity)
    _ ≤ _ := by
      rw [← sum_div, Fin.sum_univ_eq_sum_range (fun j : ℕ =>
        C ^ (2 * (L + j) + 1) / ((2 * (L + j) + 1).factorial : ℝ)) M]
      exact (div_le_iff₀ (Real.exp_pos _)).mpr (hL M)

/-- Geometric prime blocks with these truncation ranks have bounded total
    multiplicative support, uniformly in the number of blocks. -/
theorem brun_geometric_budget (z : ℝ) (hz : 1 ≤ z) (L M : ℕ) :
    (∏ j : Fin M, FareyBrun.edge z j.val ^ (2 * (L + j.val) + 1)) ≤
      z ^ (8 * ((L : ℝ) + 1)) := by
  have hz0 : 0 < z := zero_lt_one.trans_le hz
  simp only [FareyBrun.edge, ← Real.exp_nat_mul, ← Real.exp_sum]
  rw [Real.rpow_def_of_pos hz0]
  apply Real.exp_le_exp.mpr
  have hsum : (∑ j : Fin M, (2 * ((L : ℝ) + j.val) + 1) / 2 ^ j.val) ≤
      8 * ((L : ℝ) + 1) := by
    calc
      _ ≤ ∑ j : Fin M, ((L : ℝ) + 1) * ((2 * (j.val + 1 : ℝ)) / 2 ^ j.val) := by
        apply sum_le_sum
        intro j _
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (Nat.cast_nonneg (α := ℝ) j.val)]
      _ ≤ _ := by
        rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun j : ℕ =>
          (2 * (j + 1 : ℝ)) / 2 ^ j) M, mul_comm (8 : ℝ)]
        exact mul_le_mul_of_nonneg_left (weighted_geometric_budget M) (by positivity)
  calc
    _ = Real.log z * (∑ j : Fin M, (2 * ((L : ℝ) + j.val) + 1) / 2 ^ j.val) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (Real.log_nonneg hz)

end
end Dyadic2k.RI
end

/- SmallPrimeSieve -/
section
namespace Dyadic2k.RI
noncomputable section

open Filter Finset
open Dyadic2k.P3star (primeInterval primeInterval_reciprocal_le primeCounting_eventually_le)

def oddPrimesUpTo (z : ℕ) : Finset ℕ := (range (z + 1)).filter (fun p => p.Prime ∧ Odd p)

def primePresieveBlock (z : ℕ) (j : Fin (FareyBrun.blockCount z)) : Finset ℕ :=
  (oddPrimesUpTo z).filter (fun p =>
    FareyBrun.edge z (j.val + 1) < (p : ℝ) ∧ (p : ℝ) ≤ FareyBrun.edge z j.val)

theorem primePresieveBlock_disjoint {z : ℕ} (hz : 1 ≤ z) :
    Pairwise (fun i j : Fin (FareyBrun.blockCount z) =>
      Disjoint (primePresieveBlock z i) (primePresieveBlock z j)) := by
  intro i j hne
  refine disjoint_left.mpr fun p hi hj => ?_
  have hi2 := (mem_filter.mp hi).2
  have hj2 := (mem_filter.mp hj).2
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hne (Fin.ext h)) with hlt | hlt
  · exact (not_lt_of_ge (hj2.2.trans (FareyBrun.edge_antitone hz (by omega : i.val + 1 ≤ j.val)))) hi2.1
  · exact (not_lt_of_ge (hi2.2.trans (FareyBrun.edge_antitone hz (by omega : j.val + 1 ≤ i.val)))) hj2.1

theorem primePresieveBlock_cover {z : ℕ} (hz : 2 ≤ z) :
    Finset.univ.biUnion (primePresieveBlock z) = oddPrimesUpTo z := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp hj).1
  · intro hp
    have hpPrime := (mem_filter.mp hp).2.1
    have hpLez := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)
    have h2p : (2 : ℝ) ≤ p := by exact_mod_cast hpPrime.two_le
    let Q : ℕ → Prop := fun j => FareyBrun.edge (z : ℝ) (j + 1) < p
    let M := FareyBrun.blockCount z
    have hM : 0 < M := by dsimp [M, FareyBrun.blockCount]; omega
    have hlast : Q (M - 1) := by
      dsimp [Q]
      rw [Nat.sub_add_cancel hM]
      exact (FareyBrun.last_edge hz).trans_le h2p
    have hex : ∃ j, Q j := ⟨M - 1, hlast⟩
    let j := Nat.find hex
    have hlow : Q j := Nat.find_spec hex
    have hjle : j ≤ M - 1 := Nat.find_min' hex hlast
    have hupp : (p : ℝ) ≤ FareyBrun.edge z j := by
      by_cases hj0 : j = 0
      · rw [hj0, FareyBrun.edge]
        simp only [pow_zero, div_one, Real.exp_log (show (0 : ℝ) < z by exact_mod_cast (by omega : 0 < z))]
        exact_mod_cast hpLez
      · have hmin := Nat.find_min hex (show j - 1 < j by omega)
        change ¬ FareyBrun.edge z (j - 1 + 1) < (p : ℝ) at hmin
        rw [Nat.sub_add_cancel (by omega)] at hmin
        exact le_of_not_gt hmin
    exact mem_biUnion.mpr ⟨⟨j, by omega⟩, mem_univ _, mem_filter.mpr ⟨hp, hlow, hupp⟩⟩

private theorem primeDensity_bounds {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    0 ≤ 1 / ((p : ℝ) - 1) ∧ 1 / ((p : ℝ) - 1) ≤ 1 / 2 ∧
      1 / ((p : ℝ) - 1) ≤ 2 / p := by
  have hp3 : (3 : ℕ) ≤ p := by
    by_contra! hlt
    have heq : p = 2 := by have h := hp.two_le; omega
    exact (by decide : ¬ Odd (2 : ℕ)) (heq ▸ hodd)
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hpos : 0 < (p : ℝ) - 1 := by linarith
  refine ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith), ?_⟩
  apply (div_le_div_iff₀ hpos (by linarith : (0 : ℝ) < p)).mpr
  linarith

private theorem primeSquareBlock_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ), 1 ≤ L → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ Odd p ∧ L < (p : ℝ) ∧ (p : ℝ) ≤ L ^ 2) →
      (∑ p ∈ P, 1 / ((p : ℝ) - 1)) ≤ C := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp (primeCounting_eventually_le 1 (by norm_num))
  let B := max X (Real.exp 1)
  let C : ℝ := max 8 ((⌊B ^ 2⌋₊ + 1 : ℕ) : ℝ)
  have hB : 1 < B := (Real.one_lt_exp_iff.mpr (by norm_num)).trans_le (le_max_right _ _)
  refine ⟨C, (by norm_num : (0 : ℝ) ≤ 8).trans (le_max_left _ _), ?_⟩
  intro L hL P hp
  by_cases hLB : B ≤ L
  · have hL' := hB.trans_le hLB
    have hLsq : L ≤ L ^ 2 := by nlinarith only [hL, mul_nonneg (by linarith : 0 ≤ L) (by linarith : 0 ≤ L - 1)]
    have hpi := primeInterval_reciprocal_le hL' hLsq (B := 2)
      (fun x hx => by norm_num at hX; exact hX x ((le_max_left _ _).trans (hLB.trans hx.1)))
    have hsub : P ⊆ primeInterval ⌊L⌋₊ ⌊L ^ 2⌋₊ := by
      intro p hp'
      obtain ⟨hpr, _, hlo, hhi⟩ := hp p hp'
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt' hpr.ne_zero).mpr hlo,
        (Nat.le_floor_iff' hpr.ne_zero).mpr hhi⟩, hpr⟩
    have hlog : 1 ≤ Real.log L := by
      have h := Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hLB)
      simpa using h
    have hlog2 : Real.log (L ^ 2) = 2 * Real.log L := by rw [Real.log_pow]; norm_num
    rw [hlog2, Real.log_mul (by norm_num) (by linarith : Real.log L ≠ 0), add_sub_cancel_right] at hpi
    have hcap : (2 * Real.log L)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hlogtwo : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h
      exact h
    calc
      _ ≤ ∑ p ∈ P, 2 * (p : ℝ)⁻¹ := by
        apply sum_le_sum
        intro p hp'
        exact (primeDensity_bounds (hp p hp').1 (hp p hp').2.1).2.2.trans_eq (div_eq_mul_inv ..)
      _ ≤ ∑ p ∈ primeInterval ⌊L⌋₊ ⌊L ^ 2⌋₊, 2 * (p : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 8 := by rw [← mul_sum]; linarith
      _ ≤ _ := le_max_left _ _
  · have hsub : P ⊆ range (⌊B ^ 2⌋₊ + 1) := by
      intro p hp'
      have hp0 := (hp p hp').1.ne_zero
      have hpB : (p : ℝ) ≤ B ^ 2 := (hp p hp').2.2.2.trans
        (pow_le_pow_left₀ (zero_le_one.trans hL) (le_of_lt (lt_of_not_ge hLB)) 2)
      exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff' hp0).mpr hpB))
    calc
      _ ≤ ∑ p ∈ P, (1 : ℝ) := sum_le_sum (fun p hp' =>
        ((primeDensity_bounds (hp p hp').1 (hp p hp').2.1).2.1).trans (by norm_num))
      _ ≤ ∑ p ∈ range (⌊B ^ 2⌋₊ + 1), (1 : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => zero_le_one)
      _ = (⌊B ^ 2⌋₊ + 1 : ℕ) := by simp
      _ ≤ _ := le_max_right _ _

theorem primePresieveBlock_uniform_density :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℕ, 2 ≤ z → ∀ j : Fin (FareyBrun.blockCount z),
      (∑ p ∈ primePresieveBlock z j, 1 / ((p : ℝ) - 1)) ≤ C := by
  obtain ⟨C, hC, h⟩ := primeSquareBlock_bound
  refine ⟨C, hC, fun z hz j => ?_⟩
  let L := FareyBrun.edge z (j.val + 1)
  have hL : 1 ≤ L := Real.one_le_exp_iff.mpr
    (div_nonneg (Real.log_natCast_nonneg z) (by positivity))
  have he : FareyBrun.edge (z : ℝ) j.val = L ^ 2 := by
    unfold L FareyBrun.edge
    rw [← Real.exp_nat_mul]
    congr 1
    rw [pow_succ]
    ring
  apply h L hL
  intro p hp
  obtain ⟨hp', hlo, hhi⟩ := mem_filter.mp hp
  exact ⟨(mem_filter.mp hp').2.1, (mem_filter.mp hp').2.2, hlo, he ▸ hhi⟩

end
end Dyadic2k.RI
end

end

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/SieveDensity.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
# Presieving and the normalized Euler product

Adapted from logtrusoul, Dyadic2kLitRiNarrowStripSieve (Apache-2.0).
These excerpts use the shared Fourier and character lemmas from
Dyadic2kLitHighModulusGhClosure to avoid duplicate declarations.
-/

/- PresievedRosser -/
section
namespace Dyadic2k.RI
noncomputable section

open Finset

def HasPrimeSupport (P : Finset ℕ) (f : ArithmeticFunction ℝ) : Prop :=
  ∀ n, f n ≠ 0 → n.primeFactors ⊆ P

theorem coprime_of_disjoint_prime_support {P Q : Finset ℕ} {f g : ArithmeticFunction ℝ}
    (hPQ : Disjoint P Q) (hf : HasPrimeSupport P f) (hg : HasPrimeSupport Q g)
    {n m : ℕ} (hn : f n ≠ 0) (hm : g m ≠ 0) : n.Coprime m := by
  have hn' : n ≠ 0 := fun h => hn (by simp [h])
  have hm' : m ≠ 0 := fun h => hm (by simp [h])
  apply Nat.coprime_of_dvd
  intro p hp hpn hpm
  exact disjoint_left.mp hPQ (hf n hn (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn'⟩))
    (hg m hm (Nat.mem_primeFactors.mpr ⟨hp, hpm, hm'⟩))

def presievedUpper (smallUpper largeUpper : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  smallUpper * largeUpper

def presievedLower (smallLower smallUpper largeLower largeUpper : ArithmeticFunction ℝ) :
    ArithmeticFunction ℝ := smallUpper * largeLower + (smallLower - smallUpper) * largeUpper

private theorem sieveSetIndicator_union (P Q : Finset ℕ) (m : ℕ) :
    sieveSetIndicator P m * sieveSetIndicator Q m = sieveSetIndicator (P ∪ Q) m := by
  classical
  have h (p : ℕ) : p ∈ P ∪ Q ↔ p ∈ P ∨ p ∈ Q := mem_union
  have he : (∀ p ∈ P ∪ Q, ¬p ∣ m) ↔ (∀ p ∈ P, ¬p ∣ m) ∧ (∀ p ∈ Q, ¬p ∣ m) := by
    simp only [h, or_imp, forall_and]
  unfold sieveSetIndicator
  by_cases hP : ∀ p ∈ P, ¬p ∣ m <;> by_cases hQ : ∀ p ∈ Q, ¬p ∣ m
  · rw [ite_eq_left hP, ite_eq_left hQ, ite_eq_left (he.mpr ⟨hP, hQ⟩), one_mul]
  · rw [ite_eq_left hP, ite_eq_right hQ, ite_eq_right (fun h' => hQ (he.mp h').2), mul_zero]
  · rw [ite_eq_right hP, ite_eq_left hQ, ite_eq_right (fun h' => hP (he.mp h').1), zero_mul]
  · rw [ite_eq_right hP, ite_eq_right hQ, ite_eq_right (fun h' => hP (he.mp h').1), zero_mul]

private theorem sieveSetIndicator_nonneg (P : Finset ℕ) (m : ℕ) : 0 ≤ sieveSetIndicator P m := by
  unfold sieveSetIndicator
  split <;> norm_num

private theorem primeSupport_sub {P : Finset ℕ} {f g : ArithmeticFunction ℝ}
    (hf : HasPrimeSupport P f) (hg : HasPrimeSupport P g) : HasPrimeSupport P (f - g) := by
  intro n hn p hp
  by_cases h : f n = 0
  · apply hg n _ hp
    intro hgn
    exact hn (by simp [sub_apply, h, hgn])
  · exact hf n h hp

/-- An auxiliary sieve on the small primes and a Rosser sieve on the remaining
    primes combine pointwise when their prime sets are disjoint. -/
theorem presievedRosser_pointwise {P Q : Finset ℕ} (hPQ : Disjoint P Q)
    (smallLower smallUpper largeLower largeUpper : ArithmeticFunction ℝ)
    (hsl : HasPrimeSupport P smallLower) (hsu : HasPrimeSupport P smallUpper)
    (hll : HasPrimeSupport Q largeLower) (hlu : HasPrimeSupport Q largeUpper)
    {m : ℕ} (hm : m ≠ 0)
    (hs : divisorSum smallLower m ≤ sieveSetIndicator P m ∧
      sieveSetIndicator P m ≤ divisorSum smallUpper m)
    (hl : divisorSum largeLower m ≤ sieveSetIndicator Q m ∧
      sieveSetIndicator Q m ≤ divisorSum largeUpper m) :
    divisorSum (presievedLower smallLower smallUpper largeLower largeUpper) m ≤
      sieveSetIndicator (P ∪ Q) m ∧
    sieveSetIndicator (P ∪ Q) m ≤ divisorSum (presievedUpper smallUpper largeUpper) m := by
  have h₁ := divisorSum_convolution_of_coprime
    (fun _ _ => coprime_of_disjoint_prime_support hPQ hsu hll) hm
  have h₂ := divisorSum_convolution_of_coprime
    (fun _ _ => coprime_of_disjoint_prime_support hPQ (primeSupport_sub hsl hsu) hlu) hm
  have h₃ := divisorSum_convolution_of_coprime
    (fun _ _ => coprime_of_disjoint_prime_support hPQ hsu hlu) hm
  have hadd : divisorSum (presievedLower smallLower smallUpper largeLower largeUpper) m =
      divisorSum smallUpper m * divisorSum largeLower m +
        (divisorSum smallLower m - divisorSum smallUpper m) * divisorSum largeUpper m := by
    unfold presievedLower
    change (∑ d ∈ m.divisors, ((smallUpper * largeLower) + (smallLower - smallUpper) * largeUpper) d) = _
    simp only [add_apply, sum_add_distrib]
    change divisorSum (↑(smallUpper * largeLower) : ℕ → ℝ) m +
      divisorSum (↑((smallLower - smallUpper) * largeUpper) : ℕ → ℝ) m = _
    rw [h₁, h₂]
    simp only [divisorSum, sub_apply, sum_sub_distrib]
  rw [hadd, presievedUpper, h₃, ← sieveSetIndicator_union]
  constructor
  · simpa only [mul_comm] using vector_sieve_lower (sieveSetIndicator_nonneg Q m)
      (sieveSetIndicator_nonneg P m) hl.1 hl.2 hs.1 hs.2
  · exact vector_sieve_upper (sieveSetIndicator_nonneg P m) (sieveSetIndicator_nonneg Q m) hs.2 hl.2

private theorem oddTotientMass_add (D : ℕ) (f g : ArithmeticFunction ℝ) :
    oddTotientMass D (f + g) = oddTotientMass D f + oddTotientMass D g := by
  simp only [oddTotientMass, add_apply, add_div, sum_add_distrib]

private theorem oddTotientMass_sub (D : ℕ) (f g : ArithmeticFunction ℝ) :
    oddTotientMass D (f - g) = oddTotientMass D f - oddTotientMass D g := by
  simp only [oddTotientMass, sub_apply, sub_div, sum_sub_distrib]

theorem presievedRosser_totient_mass {P Q : Finset ℕ} (hPQ : Disjoint P Q)
    (smallLower smallUpper largeLower largeUpper : ArithmeticFunction ℝ)
    (hsl : HasPrimeSupport P smallLower) (hsu : HasPrimeSupport P smallUpper)
    (hll : HasPrimeSupport Q largeLower) (hlu : HasPrimeSupport Q largeUpper)
    {A B D : ℕ} (hD : A * B ≤ D)
    (hslA : ∀ n, ¬ (Odd n ∧ n ≤ A) → smallLower n = 0)
    (hsuA : ∀ n, ¬ (Odd n ∧ n ≤ A) → smallUpper n = 0)
    (hllB : ∀ n, ¬ (Odd n ∧ n ≤ B) → largeLower n = 0)
    (hluB : ∀ n, ¬ (Odd n ∧ n ≤ B) → largeUpper n = 0) :
    oddTotientMass D (presievedLower smallLower smallUpper largeLower largeUpper) =
      oddTotientMass A smallUpper * oddTotientMass B largeLower +
        (oddTotientMass A smallLower - oddTotientMass A smallUpper) * oddTotientMass B largeUpper ∧
    oddTotientMass D (presievedUpper smallUpper largeUpper) =
      oddTotientMass A smallUpper * oddTotientMass B largeUpper := by
  have hdiff : ∀ n, ¬ (Odd n ∧ n ≤ A) → (smallLower - smallUpper) n = 0 := by
    intro n hn
    rw [sub_apply, hslA n hn, hsuA n hn, sub_zero]
  have h₁ := oddTotientMass_convolution hD hsuA hllB
    (fun _ _ => coprime_of_disjoint_prime_support hPQ hsu hll)
  have h₂ := oddTotientMass_convolution hD hdiff hluB
    (fun _ _ => coprime_of_disjoint_prime_support hPQ (primeSupport_sub hsl hsu) hlu)
  have h₃ := oddTotientMass_convolution hD hsuA hluB
    (fun _ _ => coprime_of_disjoint_prime_support hPQ hsu hlu)
  refine ⟨?_, h₃⟩
  rw [presievedLower, oddTotientMass_add, h₁, h₂, oddTotientMass_sub]

theorem presievedRosser_density_bounds {V W e f F aL aU bL bU : ℝ}
    (hV : 0 ≤ V) (hW : 0 ≤ W) (hf : 0 ≤ f) (hF : 0 ≤ F)
    (haL : V * (1 - e * Real.exp e) ≤ aL) (haU : aU ≤ V * Real.exp e)
    (ha : V ≤ aU) (haLU : aL ≤ aU) (hbL : W * f ≤ bL) (hbU : bU ≤ W * F) :
    V * W * (f - (Real.exp e - 1 + e * Real.exp e) * F) ≤ aU * bL + (aL - aU) * bU ∧
    aU * bU ≤ V * W * (Real.exp e * F) := by
  have ha0 : 0 ≤ aU := hV.trans ha
  have hb0 : 0 ≤ W * F := mul_nonneg hW hF
  have hgap : aU - aL ≤ V * (Real.exp e - 1 + e * Real.exp e) := by
    calc
      _ ≤ V * Real.exp e - V * (1 - e * Real.exp e) := sub_le_sub haU haL
      _ = _ := by ring
  have herr : (aU - aL) * bU ≤ V * (Real.exp e - 1 + e * Real.exp e) * (W * F) := by
    calc
      _ ≤ (aU - aL) * (W * F) := mul_le_mul_of_nonneg_left hbU (sub_nonneg.mpr haLU)
      _ ≤ _ := mul_le_mul_of_nonneg_right hgap hb0
  have hmain : V * (W * f) ≤ aU * bL := mul_le_mul ha hbL (mul_nonneg hW hf) ha0
  constructor
  · calc
      _ = V * (W * f) - V * (Real.exp e - 1 + e * Real.exp e) * (W * F) := by ring
      _ ≤ aU * bL - (aU - aL) * bU := sub_le_sub hmain herr
      _ = _ := by ring
  · calc
      _ ≤ aU * (W * F) := mul_le_mul_of_nonneg_left hbU ha0
      _ ≤ V * Real.exp e * (W * F) := mul_le_mul_of_nonneg_right haU hb0
      _ = _ := by ring

theorem presievedRosser_support (smallLower smallUpper largeLower largeUpper : ArithmeticFunction ℝ)
    {A B D : ℕ} (hD : A * B ≤ D)
    (hsl : ∀ n, ¬ (Odd n ∧ n ≤ A) → smallLower n = 0)
    (hsu : ∀ n, ¬ (Odd n ∧ n ≤ A) → smallUpper n = 0)
    (hll : ∀ n, ¬ (Odd n ∧ n ≤ B) → largeLower n = 0)
    (hlu : ∀ n, ¬ (Odd n ∧ n ≤ B) → largeUpper n = 0) :
    ∀ n, ¬ (Odd n ∧ n ≤ D) → presievedLower smallLower smallUpper largeLower largeUpper n = 0 ∧
      presievedUpper smallUpper largeUpper n = 0 := by
  intro n hn
  have hdiff (d : ℕ) (hd : ¬ (Odd d ∧ d ≤ A)) : (smallLower - smallUpper) d = 0 := by
    rw [sub_apply, hsl _ hd, hsu _ hd, sub_zero]
  refine ⟨?_, oddSupport_convolution hD hsu hlu n hn⟩
  rw [presievedLower, add_apply, oddSupport_convolution hD hsu hll n hn,
    oddSupport_convolution hD hdiff hlu n hn, zero_add]

theorem presievedRosser_abs_bounds (smallLower smallUpper largeLower largeUpper : ArithmeticFunction ℝ)
    (hsl : ∀ n, |smallLower n| ≤ 1) (hsu : ∀ n, |smallUpper n| ≤ 1)
    (hll : ∀ n, |largeLower n| ≤ 1) (hlu : ∀ n, |largeUpper n| ≤ 1) (n : ℕ) :
    |presievedLower smallLower smallUpper largeLower largeUpper n| ≤ 3 * (n.divisors.card : ℝ) ∧
      |presievedUpper smallUpper largeUpper n| ≤ (n.divisors.card : ℝ) := by
  have hc {f g : ArithmeticFunction ℝ} (hf : ∀ n, |f n| ≤ 1) (hg : ∀ n, |g n| ≤ 1) :
      |(f * g) n| ≤ (n.divisors.card : ℝ) := by
    simpa using convolution_abs_le_divisors_pow (J := 0) (K := 0)
      (fun m => by simpa using hf m) (fun m => by simpa using hg m) n
  have hu := hc hsu hlu
  refine ⟨?_, hu⟩
  unfold presievedLower
  rw [sub_mul, add_apply, sub_apply]
  have h₁ := abs_add_le ((smallUpper * largeLower) n)
    (((smallLower * largeUpper) n) - ((smallUpper * largeUpper) n))
  have h₂ : |(smallLower * largeUpper) n - (smallUpper * largeUpper) n| ≤
      |(smallLower * largeUpper) n| + |(smallUpper * largeUpper) n| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le ((smallLower * largeUpper) n) (- (smallUpper * largeUpper) n)
  linarith only [h₁, h₂, hc hsu hll, hc hsl hlu, hu]

end
end Dyadic2k.RI
end

/- FullDensity -/
section
namespace Dyadic2k.RI
noncomputable section

open Filter Finset
open scoped Topology

open Dyadic2k.P3star (twinDefect twinFactor twinConstant twinFactor_multipliable)
open GoldbachReflectedMertens (oddPrimeProduct all_prime_mertens scaled_limit)

def goldbachEulerProduct (z : ℕ) : ℝ :=
  ∏ p ∈ oddPrimesUpTo z, (1 - 1 / ((p : ℝ) - 1))

theorem goldbachEulerProduct_factorization (z : ℕ) :
    goldbachEulerProduct z = oddPrimeProduct z * ∏ p ∈ range (z + 1), twinFactor p := by
  classical
  have hset : ((range (z + 1)).filter Nat.Prime).erase 2 = oddPrimesUpTo z := by
    ext p
    simp only [oddPrimesUpTo, mem_erase, mem_filter, mem_range]
    constructor
    · intro h
      exact ⟨h.2.1, h.2.2, Nat.odd_iff.mpr (h.2.2.eq_two_or_odd.resolve_left h.1)⟩
    · intro h
      refine ⟨?_, h.1, h.2.1⟩
      intro he
      exact (by decide : ¬ Odd (2 : ℕ)) (he ▸ h.2.2)
  have htw : (∏ p ∈ oddPrimesUpTo z, twinFactor p) = ∏ p ∈ range (z + 1), twinFactor p := by
    apply prod_subset (filter_subset _ _)
    intro p hp hnot
    have hno : ¬ (p.Prime ∧ 2 < p) := by
      rintro ⟨hpr, hgt⟩
      exact hnot (mem_filter.mpr ⟨hp, hpr, Nat.odd_iff.mpr (hpr.eq_two_or_odd.resolve_left (by omega))⟩)
    simp [twinFactor, twinDefect, hno]
  rw [oddPrimeProduct, hset, ← htw, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  obtain ⟨_, hpr, hodd⟩ := mem_filter.mp hp
  have hp2 : 2 < p := by
    obtain ⟨m, hm⟩ := hodd
    have h := hpr.two_le
    omega
  have hr : (2 : ℝ) < p := by exact_mod_cast hp2
  rw [twinFactor, twinDefect, ite_eq_left ⟨hpr, hp2⟩]
  field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]
  ring

theorem goldbachEulerProduct_log_tendsto :
    Tendsto (fun z : ℕ => Real.log (z : ℝ) * goldbachEulerProduct z) atTop
      (𝓝 (2 * Real.exp (-Real.eulerMascheroniConstant) * twinConstant)) := by
  have hOdd := (scaled_limit all_prime_mertens (K := 1) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hOdd' : Tendsto (fun z : ℕ => Real.log (z : ℝ) * oddPrimeProduct z) atTop
      (𝓝 (2 * Real.exp (-Real.eulerMascheroniConstant))) := by
    change Tendsto (fun z : ℕ => Real.log (z : ℝ) * oddPrimeProduct ⌊1 * (z : ℝ)⌋₊) atTop _ at hOdd
    simpa only [one_mul, Nat.floor_natCast] using hOdd
  have hRange : Tendsto (fun z : ℕ => range (z + 1)) atTop atTop :=
    tendsto_atTop_finset_of_monotone
      (fun _ _ h => range_mono (Nat.succ_le_succ h)) (fun p => ⟨p, mem_range.mpr (by omega)⟩)
  have hTw : Tendsto (fun z : ℕ => ∏ p ∈ range (z + 1), twinFactor p) atTop (𝓝 twinConstant) :=
    twinFactor_multipliable.hasProd.comp hRange
  simpa only [goldbachEulerProduct_factorization, ← mul_assoc] using hOdd'.mul hTw

end
end Dyadic2k.RI
end

/- RosserDesign -/
section
namespace Dyadic2k.RI
noncomputable section

open Finset

def largeRosserPrimes (z z₀ : ℕ) : Finset ℕ := oddPrimesUpTo (z₀ - 1) \ oddPrimesUpTo z

end
end Dyadic2k.RI
end

/- PresievedMassBasics -/
section
/-! Density and normalization for the two disjoint sets of sieving primes. -/

open Filter Finset
open scoped Topology
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

namespace Dyadic2k.RI
noncomputable section

open Dyadic2k.P3star (twinConstant)

theorem rosserDensityProduct_nonneg (P : Finset ℕ) (hP : ∀ p ∈ P, 2 < p) :
    0 ≤ rosserDensityProduct P := by
  unfold rosserDensityProduct
  apply prod_nonneg
  intro p hp
  have h : (2 : ℝ) < p := by exact_mod_cast hP p hp
  exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < (p : ℝ) - 1)).mpr (by linarith))

theorem goldbachEulerProduct_nonneg (z : ℕ) : 0 ≤ goldbachEulerProduct z := by
  change 0 ≤ rosserDensityProduct (oddPrimesUpTo z)
  apply rosserDensityProduct_nonneg
  intro p hp
  obtain ⟨_, hP, hodd⟩ := mem_filter.mp hp
  have h := hP.two_le
  exact lt_of_le_of_ne h fun he => by subst p; exact (by decide : ¬ Odd (2 : ℕ)) hodd

theorem largeRosserPrimes_mem {z z₀ p : ℕ} (hp : p ∈ largeRosserPrimes z z₀) :
    p.Prime ∧ 2 < p ∧ p < z₀ := by
  obtain ⟨hrange, hP, hodd⟩ := mem_filter.mp (mem_sdiff.mp hp).1
  have h₂ := hP.two_le
  have hlt : 2 < p := lt_of_le_of_ne h₂ fun he => by subst p; exact (by decide : ¬ Odd (2 : ℕ)) hodd
  exact ⟨hP, hlt, by have := mem_range.mp hrange; omega⟩

theorem goldbachEulerProduct_mul_large {z z₀ : ℕ} (hz : z < z₀) :
    goldbachEulerProduct z * rosserDensityProduct (largeRosserPrimes z z₀) =
      goldbachEulerProduct (z₀ - 1) := by
  classical
  have hsub : oddPrimesUpTo z ⊆ oddPrimesUpTo (z₀ - 1) := by
    intro p hp
    obtain ⟨hr, hpr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hr; omega), hpr⟩
  unfold goldbachEulerProduct rosserDensityProduct largeRosserPrimes
  rw [mul_comm, prod_sdiff hsub]

end
end Dyadic2k.RI
end

/- DesignedBilinear -/
section
namespace Dyadic2k.RI
noncomputable section

open Finset

def wholeRosserCost (k R : ℕ) : ℝ := ∑ r : Fin (R + 1), rosserExpansionCost (2 ^ k) r.val

theorem presievedLower_real_expansion {k D u R A B : ℕ} {η : ℝ}
    (hη : 0 < η) (hD : 2 ≤ D) (hDN : D ≤ 2 ^ k) (hR : ⌈1 / η⌉₊ ≤ R)
    (Q : Finset ℕ) (hPr : ∀ p ∈ Q, p.Prime ∧ (((2 ^ k : ℕ) : ℝ) ^ η) ≤ p ∧ p ≤ 2 ^ k)
    (hhead : ∀ p ∈ Q, p ^ 2 ≤ D) (hlevel : u * (2 ^ (R + 2) * D) ≤ A * B)
    (sL sU : ArithmeticFunction ℝ) (S : Finset ℕ) (hu : u ≤ A) (hB : 1 ≤ B)
    (hsL : ∀ n, u < n → sL n = 0) (hsU : ∀ n, u < n → sU n = 0)
    (hbL : ∀ n, |sL n| ≤ 1) (hbU : ∀ n, |sU n| ≤ 1) :
    RealBilinearExpansion S (presievedLower sL sU (rosserArithmeticWeight Q D false)
      (rosserArithmeticWeight Q D true)) A B (R + 1) (3 * wholeRosserCost k R) := by
  have h₁ := seeded_rosser_real_split (J := 0) hη hD hDN hR false Q hPr (fun _ => hhead)
    hlevel sU S hu hB hsU (fun n => by simpa using hbU n)
  have h₂ := seeded_rosser_real_split (J := 0) hη hD hDN hR true Q hPr (by simp)
    hlevel sL S hu hB hsL (fun n => by simpa using hbL n)
  have h₃ := seeded_rosser_real_split (J := 0) hη hD hDN hR true Q hPr (by simp)
    hlevel sU S hu hB hsU (fun n => by simpa using hbU n)
  have h := (h₁.add h₂).add (h₃.scale (-1))
  simp only [Nat.zero_add] at h
  refine (h.cost_mono ?_).congr ?_
  · simp only [wholeRosserCost, abs_neg, abs_one, one_mul]
    ring_nf
    rfl
  · intro n _
    rw [presievedLower, sub_mul, add_apply, sub_apply]
    ring

theorem presievedFirstSwitchCoeff_real_expansion {k u R A B : ℕ} {η : ℝ}
    (hη : 0 < η) (hR : ⌈1 / η⌉₊ ≤ R)
    (Q : Finset ℕ) (hPr : ∀ p ∈ Q, p.Prime ∧ (((2 ^ k : ℕ) : ℝ) ^ η) ≤ p ∧ p ≤ 2 ^ k)
    (hD : ∀ j ∈ firstSwitchBins k, 2 ≤ firstSwitchLevel k j ∧ firstSwitchLevel k j ≤ 2 ^ k)
    (hlevel : ∀ j ∈ firstSwitchBins k,
      (binEnd j * u) * (2 ^ (R + 2) * firstSwitchLevel k j) ≤ A * B)
    (sU : ArithmeticFunction ℝ) (S : Finset ℕ) (hLeft : ∀ j ∈ firstSwitchBins k, binEnd j * u ≤ A)
    (hB : 1 ≤ B) (hsU : ∀ n, u < n → sU n = 0) (hbU : ∀ n, |sU n| ≤ 1) :
    let w := fun j => presievedUpper sU (rosserArithmeticWeight Q (firstSwitchLevel k j) true)
    RealBilinearExpansion S (switchCoeff (cutoffLo k) (cutoffMid k) (firstSwitchUpper k w))
      A B (R + 2) ((firstSwitchBins k).card * wholeRosserCost k R) := by
  classical
  intro w
  let F := firstSwitchBins k
  let c (j : F) (n : ℕ) := (mark (firstSwitchBin k j.val) * w j.val) n
  have hc (j : F) : RealBilinearExpansion S (c j) A B (R + 2) (wholeRosserCost k R) := by
    let seed := mark (firstSwitchBin k j.val) * sU
    have hseed (n : ℕ) (hn : binEnd j.val * u < n) : seed n = 0 :=
      mark_convolution_support (fun q hq => by
        rw [← hq.2.2]
        exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).le) hsU hn
    have hseedB (n : ℕ) : |seed n| ≤ (n.divisors.card : ℝ) ^ 1 := by
      simpa [seed] using mark_convolution_abs_le_divisors (firstSwitchBin k j.val) sU hbU n
    have h := seeded_rosser_real_split hη (hD j.val j.property).1 (hD j.val j.property).2 hR
      true Q hPr (by simp) (hlevel j.val j.property) seed S (hLeft j.val j.property) hB hseed hseedB
    apply (show RealBilinearExpansion S (↑(seed * rosserArithmeticWeight Q (firstSwitchLevel k j.val) true) : ℕ → ℝ)
      A B (R + 2) (wholeRosserCost k R) from by
        simpa [wholeRosserCost, Nat.add_comm 1 R, Nat.add_assoc] using h).congr
    intro n _
    change (mark (firstSwitchBin k j.val) *
      (sU * rosserArithmeticWeight Q (firstSwitchLevel k j.val) true)) n =
      ((mark (firstSwitchBin k j.val) * sU) * rosserArithmeticWeight Q (firstSwitchLevel k j.val) true) n
    rw [mul_assoc]
  have hsum := realBilinearExpansion_sum c (fun _ => wholeRosserCost k R) hc
  have hC : (∑ _ : F, wholeRosserCost k R) = (F.card : ℝ) * wholeRosserCost k R := by
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe]
  rw [hC] at hsum
  apply hsum.congr
  intro n _
  rw [firstSwitchCoeff_eq_sum]
  rw [← sum_attach F]
  rfl

end
end Dyadic2k.RI
end

end
