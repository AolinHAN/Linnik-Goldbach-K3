import K3.Correlations.SingularSeries

/-! # Lemma 2, including both families of shifts

The divisor set of zero is empty in Lean. Thus the sum at the zero
shift vanishes with the same denominator as at every other shift.
The quantified tail is equivalent here to the iterated limit in §3
because all terms are nonnegative. -/

noncomputable section
open Finset Filter
namespace K3

theorem lemma_two :
    Summable Orders.orderTerm ∧
      ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ᶠ N : ℕ in atTop,
        (exPair (length N) (fun i j => largeDiv J (difPower i j)) ≤ ε) ∧
        (∀ δ, shifts N δ →
          exPair (length N) (fun i j => largeDiv J (N-δ-2^i-2^j)) ≤ ε) := by
  refine ⟨orderSummable,?_⟩
  intro ε he
  obtain ⟨J₀,hJ₀⟩ := uniform_largeDiv ε he
  refine ⟨J₀,fun J hJ => ?_⟩
  filter_upwards [hJ₀ J hJ,three_small,length_pos] with N hu hn hL
  constructor
  · exact exPair_column hL _ _ fun j hj =>
      hu (fun i => difPower i j) (single_diff _ j) (fun i hi => diff_power_le N hn hi hj)
  · intro δ hδ
    apply exPair_column hL
    intro j hj
    have hs := single_sum N (length N) δ j (fun i hi => shifts_range _ _ _ _ hn hδ hi hj)
    exact hu _ hs (fun i _ => (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))

end K3
end
