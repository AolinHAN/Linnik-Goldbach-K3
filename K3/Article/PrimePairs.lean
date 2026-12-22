import K3.Article.Cubes

/-! # From Lemma 9 to Lemma 4, then to the differences of powers of two -/

noncomputable section
open Filter
namespace K3.Pair

theorem fixed_class {b : ℕ} (hb : 2 ≤ b) (primes : ProgressionError)
    (h : Rectangles.Statement (2*primorialOdd b)) :
    ∀ᶠ N : ℕ in atTop, FixedPairUpper N (2*primorialOdd b) (P N) (P N) 3.415 :=
  combine primes hb (ordinary_sieve.head hb) (Triples.allocation_bound hb (h.cubes hb))
    (combined_bound canonical) pair_constant

theorem binary_shifts {b : ℕ}
    (h : ∀ᶠ N : ℕ in atTop, FixedPairUpper N (2*primorialOdd b) (P N) (P N) 3.415) :
    PairClasses (primorialOdd b) := by
  unfold PairClasses EventuallyEven
  filter_upwards [h,prime_support (primorialOdd b),max_power,three_small]
    with N hh hp hl hn _
  intro i hi j hj hij
  exact both_D (primorialOdd_odd b) hn hl hp hp hh hh hi hj hij

end K3.Pair
end
