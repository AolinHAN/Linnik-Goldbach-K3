import K3.Article.LocalMoments
import K3.Article.OrderTail

/-! # Lemma 1 at the cutoff of the article -/

noncomputable section
namespace K3

attribute [local irreducible] primorialOdd

/-- A real cutoff Y is represented by its integer part. -/
def LocalStatement : Prop :=
  InverseBound base ∧
    ∀ Y : ℕ, ∀ hY : 50000 ≤ Y, ∀ a : ZMod (primorialOdd 50000),
      LocalMoments.variance (primorial_dvd hY) a ≤ 0.00078 * density (primorialOdd 50000) a

theorem local_statement (hi : InverseBound base) (ho : OrderBound 50000) : LocalStatement :=
  ⟨hi,fun _ hY => LocalMoments.bound (by decide) hY ho⟩

end K3
end
