import K3.Sifted.Sections

/-! # Step weights in Lemma 7

A finite partition by partial sums is encoded by successively inserting
strict or weak cuts. Complements are obtained by subtraction. Full-sum
tests may occur away from the section, as allowed in §7.1. -/

noncomputable section
open Finset Filter MeasureTheory K3.Slice
open scoped Classical Topology
namespace K3.SectionWeight

variable {k : ℕ}

abbrev FunctionOn (k : ℕ) := (Fin k → ℝ) → ℝ

inductive Step : FunctionOn k → Prop where
  | const (c : ℝ) : Step (fun _ => c)
  | add {f g} : Step f → Step g → Step (fun x => f x + g x)
  | lt (s : Finset (Fin k)) (a : ℝ) {f} : (s = univ → a ≠ 1) → Step f →
      Step (fun x => if (∑ j ∈ s, x j) < a then f x else 0)
  | le (s : Finset (Fin k)) (a : ℝ) {f} : (s = univ → a ≠ 1) → Step f →
      Step (fun x => if (∑ j ∈ s, x j) ≤ a then f x else 0)

/-- Nonnegative symmetric step weights for Lemma 7, one for each dimension. -/
structure Profile where
  val : ∀ k : ℕ, FunctionOn k
  step : ∀ k, Step (val k)
  nonneg : ∀ k x, 0 ≤ val k x
  symm : ∀ k x (e : Equiv.Perm (Fin k)), val k (x ∘ e) = val k x

variable {f : FunctionOn k}

theorem Step.measurable (h : Step f) : Measurable f := by
  induction h with
  | const _ => exact measurable_const
  | add _ _ hf hg => exact hf.add hg
  | lt s a _ _ hf =>
    exact Measurable.ite (measurableSet_lt
      (Finset.measurable_fun_sum s fun j _ => measurable_pi_apply j) measurable_const)
      hf measurable_const
  | le s a _ _ hf =>
    exact Measurable.ite (measurableSet_le
      (Finset.measurable_fun_sum s fun j _ => measurable_pi_apply j) measurable_const)
      hf measurable_const

theorem Step.ceiling (h : Step f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, f x ≤ C := by
  induction h with
  | const c => exact ⟨|c|,abs_nonneg _,fun _ => le_abs_self _⟩
  | add _ _ hf hg =>
    obtain ⟨C,hC,hf⟩ := hf
    obtain ⟨D,hD,hg⟩ := hg
    exact ⟨C+D,add_nonneg hC hD,fun x => add_le_add (hf x) (hg x)⟩
  | lt _ _ _ _ hf | le _ _ _ _ hf =>
    obtain ⟨C,hC,hf⟩ := hf
    exact ⟨C,hC,fun x => by dsimp only; split <;> first | exact hf x | exact hC⟩

theorem Profile.bounded (P : Profile) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ 13, ∀ x, P.val k x ≤ C := by
  choose c hc ht using fun k => (P.step k).ceiling
  exact ⟨∑ k ∈ range 14, c k, sum_nonneg fun i _ => hc i,
    fun k hk x => (ht k x).trans (single_le_sum (fun i _ => hc i) (mem_range.mpr (Nat.lt_succ_of_le hk)))⟩

private theorem cut_stable (j : Fin k) (s : Finset (Fin k)) (a : ℝ)
    (ha : s = univ → a ≠ 1) : ∀ᵐ x : Fin k → ℝ,
    ∀ᶠ y in 𝓝 (fill j x),
      ((∑ r ∈ s, y r) < a ↔ (∑ r ∈ s, fill j x r) < a) ∧
      ((∑ r ∈ s, y r) ≤ a ↔ (∑ r ∈ s, fill j x r) ≤ a) := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp
  have hne : ∀ᵐ x : Fin k → ℝ, (∑ r ∈ s, fill j x r) ≠ a := by
    by_cases he : s = univ
    · exact Eventually.of_forall fun x => by rw [he,fill_sum]; exact (ha he).symm
    exact avoid_section j hs he a
  have hc : Continuous (fun y : Fin k → ℝ => ∑ r ∈ s, y r) := by fun_prop
  filter_upwards [hne] with x hx
  rcases hx.lt_or_gt with h|h
  · filter_upwards [hc.continuousAt.tendsto.eventually_lt_const h] with y hy
    exact ⟨iff_of_true hy h,iff_of_true hy.le h.le⟩
  · filter_upwards [hc.continuousAt.tendsto.eventually_const_lt h] with y hy
    exact ⟨iff_of_false hy.not_gt h.not_gt,iff_of_false hy.not_ge h.not_ge⟩

theorem Step.stable (h : Step f) (j : Fin k) :
    ∀ᵐ x : Fin k → ℝ, ∀ᶠ y in 𝓝 (fill j x), f y = f (fill j x) := by
  induction h with
  | const c => simp
  | add _ _ hf hg =>
    filter_upwards [hf,hg] with x h1 h2
    filter_upwards [h1,h2] with y e1 e2
    rw [e1,e2]
  | lt s a ha _ hf =>
    filter_upwards [cut_stable j s a ha,hf] with x h1 h2
    filter_upwards [h1,h2] with y e1 e2
    rw [if_congr e1.1 e2 rfl]
  | le s a ha _ hf =>
    filter_upwards [cut_stable j s a ha,hf] with x h1 h2
    filter_upwards [h1,h2] with y e1 e2
    rw [if_congr e1.2 e2 rfl]

def contribution (P : Profile) (N : ℕ) (p : Fin k → ℕ) := logn N * P.val k (logs N p)

def ordered (P : Profile) (i N n : ℕ) :=
  ∑ k ∈ listLengths i, (∑ p ∈ tupleAt N i k n, contribution P N p)/(k.factorial:ℝ)

theorem contribution_nonneg (P : Profile) (N : ℕ) (p : Fin k → ℕ) :
    0 ≤ contribution P N p :=
  mul_nonneg (Real.log_natCast_nonneg _) (P.nonneg _ _)

theorem ordered_nonneg (P : Profile) (i N n : ℕ) : 0 ≤ ordered P i N n :=
  sum_nonneg fun _ _ => div_nonneg (sum_nonneg fun _ _ => contribution_nonneg ..) (Nat.cast_nonneg _)

end K3.SectionWeight
end
