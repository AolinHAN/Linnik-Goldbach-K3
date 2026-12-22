import K3.Article.Auxiliary
import K3.Article.LemmaThree
import K3.Article.PrimePairs
import K3.Article.PrimeSums
import K3.Article.Translations
import K3.Counting.Tuples
import K3.Distribution.PrimeDistribution
import K3.LargeValues.MaskChecks
import K3.LargeValues.PressureChecks
import K3.LocalFactors.InverseMean
import K3.LocalFactors.OrderChecks
import K3.Quadrature.CellChecks
import K3.Quadrature.DensityChecks
import K3.Quadrature.SectionBounds
import K3.SectionWeights.LemmaSeven
import K3.Sieve.OrdinarySieve
import K3.Sieve.SieveLimit

/-! # Two primes and three powers of two

The proof uses the fixed odd modulus `base` throughout. The two mean squares
share the same local moments. The final count is of ordered five-tuples. -/

open Filter
namespace K3

attribute [local irreducible] primorialOdd

/-! ## Prime sums and the sieve in Appendix A -/

theorem progression_error (grh : Paper.GRH) : ProgressionError := progression_of_grh grh

theorem step_bound (grh : Paper.GRH) : StepBound := step_of_grh grh

/-- Lemma 8. The bound also holds for an odd fixed class modulus. -/
theorem lemma_eight (grh : Paper.GRH) {Q : ℕ} (hQ : 0 < Q) :
    Pair.Factors.DistributionStatement Q :=
  Pair.Factors.prime_distribution hQ grh

/-- Lemma 9 with arbitrary interval widths and the original quantity X_ℬ. -/
theorem lemma_nine (grh : Paper.GRH) {Y : ℕ} (hY : 2 ≤ Y) :
    Pair.Rectangles.Statement (2*primorialOdd Y) :=
  Pair.Rectangles.of_distribution hY
    (lemma_eight grh (Nat.mul_pos (by decide) (primorialOdd_pos Y)))

/-- Lemma 4 for every fixed primorial and the full shift range. -/
theorem lemma_four (grh : Paper.GRH) {Y : ℕ} (hY : 2 ≤ Y) :
    ∀ᶠ N : ℕ in atTop, FixedPairUpper N (2*primorialOdd Y) (P N) (P N) 3.415 :=
  Pair.fixed_class hY (progression_error grh) (lemma_nine grh hY)

theorem base_pairs (grh : Paper.GRH) : PairClasses base :=
  Pair.binary_shifts (b:=50000) (lemma_four grh (by decide))

/-! ## Proposition 1 and the Romanoff second moment -/

theorem base_mixed (grh : Paper.GRH) : MixedClasses base :=
  mixed_classes (b := 50000) (by decide) (progression_error grh)

theorem base_diagonal (grh : Paper.GRH) : DiagonalClasses base :=
  diagonal_asymptotics base (primorialOdd_odd 50000) (progression_error grh)

theorem order_bound : OrderBound 50000 := order_from_blocks Tail.all_blocks

theorem lemma_one : LocalStatement := local_statement inverse_bound order_bound

private theorem ordinary_mean (grh : Paper.GRH) : MeanArithmetic base (fun N => mainD N base) :=
  ordinary_from_classes (b := 50000) (by decide) order_bound (base_mixed grh) (base_diagonal grh) (base_pairs grh)

/-- Combining this with `signed_lower` gives (2.13). -/
theorem cross_bound (grh : Paper.GRH) : CrossLower base :=
  cross_from_sums (mixed_sum_classes (base_mixed grh)) (reflection_law (b := 50000) (by decide) order_bound)

/-- The full mean square in (2.14). -/
theorem whole_circle (grh : Paper.GRH) : FullBound base := full_of_arithmetic (ordinary_mean grh)

/-- Proposition 1, both inequalities (2.13) and (2.14) at the same even N. -/
theorem proposition_one (grh : Paper.GRH) : GlobalBound base := by
  intro ε hε
  refine ev_mono (ev_and (cross_bound grh ε hε) (whole_circle grh ε hε)) ?_
  intro N h
  exact ⟨(sub_le_sub h.1 le_rfl).trans (signed_lower N base), h.2⟩

/-- Equation (8.7), used for the upper bound and for removing repetitions. -/
theorem romanoff_bound (grh : Paper.GRH) : RomanoffBound := roman_of_arithmetic (ordinary_mean grh)

/-! ## The restricted mean square in §§4–7 -/

theorem mask_tables : MaskTables :=
  Mask.Exact.tables Mask.Exact.all_slopes Mask.Exact.all_masks

/-- Proposition 3. Index i corresponds to row i+1 of the paper. -/
theorem majorants {i : ℕ} (hi : i < 104) : LayerMeasure i ∧ SpectralCover i :=
  have hc := table_cover mask_tables hi
  ⟨measure_from_cover hi hc, hc⟩

/-- Proposition 3, uniformly over all real translates on the circle. -/
theorem translated_majorants {i : ℕ} (hi : i < 104) : TranslatedBounds i :=
  translated_bounds (majorants hi).1 (majorants hi).2

theorem section_tables {i : ℕ} (hi : i < 104) : Gram.Quadrature i :=
  Gram.Grid.certified hi (Gram.Grid.all_prepared hi) Gram.Grid.profiles
    (Gram.Grid.all_bounds i (Nat.zero_le i) hi)

theorem product_mass (grh : Paper.GRH) {i : ℕ} (hi : i < 104) : ProductMass i :=
  section_mass (progression_error grh) hi (Gram.section_bounds hi (section_tables hi))

theorem layer_tests (grh : Paper.GRH) {i : ℕ} (hi : i < 104) : HasTests base i :=
  have hc := majorants hi
  have ht := tube base i
  tests_from_arcs (step_bound grh) (whole_circle grh) (low_approx base (progression_error grh))
    (high_from_tube trimExponent_pos ht) ⟨trimExponent, trimExponent_pos, ht⟩
    hc.1 hc.2

/-- Proposition 4, inequality (6.2) for the divisor sum of the chosen row. -/
theorem replacement (grh : Paper.GRH) {i : ℕ} (hi : i < 104) : Replacement base i :=
  transfer hi (layer_tests grh hi)

/-- Proposition 2, inequality (2.16) for all 104 levels with the same local weight. -/
theorem restricted_bound (grh : Paper.GRH) : Restricted base :=
  restricted_from_transfer (b := 50000) (by decide) order_bound
    (fun _ hi => replacement grh hi)
    (fun _ hi => base_rough_mass grh hi (product_mass grh hi))
    (fun _ hi => base_rough_upper grh hi (product_mass grh hi)
      (fun _ h => Pair.ordinary_sieve.ordinary h))

/-! ## Theorem 1 and its consequences -/

theorem theorem_one (grh : Paper.GRH) : TheoremOne :=
  theorem_one_of_estimates lemma_one.1 (proposition_one grh) (restricted_bound grh) (romanoff_bound grh)

theorem distinct (grh : Paper.GRH) : EventuallyEven StrongRepresentation := (theorem_one grh).distinct

theorem three (grh : Paper.GRH) : LinnikThree := (theorem_one grh).linnik

theorem order_of_magnitude (grh : Paper.GRH) : OrderOfMagnitude := order_of_bounds (theorem_one grh) (romanoff_bound grh)

end K3

/-- Theorem 1 under (1.5), with the count and both bounds from Statement.lean. -/
theorem Paper.theorem_one : Paper.TheoremOne :=
  fun grh => Paper.of_estimates (K3.theorem_one grh) (K3.order_of_magnitude grh)
