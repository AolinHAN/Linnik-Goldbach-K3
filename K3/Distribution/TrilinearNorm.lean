import K3.Distribution.ModulusBlocks

/-! # The supremum in (A.2)

The proof of the sieve uses arbitrary upper bounds for the trilinear
form. Here we show that this formulation is equivalent to (A.3), with
the supremum over actual finite coefficient sequences. -/

noncomputable section
open Finset K3.Rosser
open scoped Classical
namespace K3.Pair.Factors

variable {N L k : ℕ} {z w C : ℝ} {f : Test} {v : Form}

def values (N L : ℕ) (w z : ℝ) (f : Test) : Set ℝ :=
  {b | ∃ J R S, Scale z J R S ∧ ∃ (X Y Z : Bag) (γ b₁ ν : Test),
    Within L 0 (power N J) X ∧ Within L (power N w) (power N R) Y ∧
    Within L (power N w) (power N S) Z ∧ (∀ s ∈ Z, Squarefree s) ∧
    (∀ q ∈ X, ‖γ q‖ ≤ cap N 3) ∧ (∀ r ∈ Y, ‖b₁ r‖ ≤ cap N 3) ∧
    (∀ s ∈ Z, ‖ν s‖ ≤ cap N 3) ∧ b = ‖trilinear X Y Z γ b₁ ν f‖}

def trilinearSup (N L : ℕ) (w z : ℝ) (f : Test) : ℝ :=
  sSup (values N L w z f)

lemma zero_value (hz : medium z) : 0 ∈ values N L w z f := by
  have h : Scale z 0 0 0 := by
    obtain ⟨hl,hu⟩ := hz
    constructor <;> linarith
  refine ⟨0,0,0,h,∅,∅,∅,0,0,0,?_⟩
  simp [Within,trilinear]

private lemma extend_sum {X : Bag} {a g : Test} {G : ℕ → ℝ}
    (hs : X ⊆ Icc 1 N) (ha : ∀ i ∈ X, ‖a i‖ ≤ C) (hc : 0 ≤ C)
    (hg : ∀ i, ‖g i‖ ≤ G i) :
    ‖series X a g‖ ≤ ∑ i ∈ Icc 1 N, C * G i := by
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans
    (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ =>
      mul_nonneg hc ((norm_nonneg _).trans (hg i)))))
  intro i hi
  rw [norm_mul]
  exact mul_le_mul (ha i hi) (hg i) (norm_nonneg _) hc

lemma values_bounded (hn : 0 < N) : BddAbove (values N L w z f) := by
  refine ⟨∑ q ∈ Icc 1 N, cap N 3 * ∑ r ∈ Icc 1 N, cap N 3 *
    ∑ s ∈ Icc 1 N, cap N 3 * ‖f (q*r*s)‖, ?_⟩
  rintro _ ⟨J,R,S,hs,X,Y,Z,a,b,c,hx,hy,hz,_,ha,hb,hc,rfl⟩
  have h : 0 ≤ cap N 3 := by unfold cap; positivity
  have he : trilinear X Y Z a b c f = three (series X a) (series Y b) (series Z c) f := by
    simp only [three,series,trilinear,mul_sum,mul_assoc]
  rw [he]
  refine extend_sum (hx.bound hn (by linarith only [hs.size,hs.middle,hs.right])) ha h fun q =>
    extend_sum (hy.bound hn (by linarith only [hs.size,hs.left,hs.right])) hb h fun r =>
    extend_sum (hz.bound hn (by linarith only [hs.size,hs.left,hs.middle])) hc h fun s => le_rfl

theorem tested_iff_bound :
    Tested N L (power N w) C z f ↔ ∀ t ∈ values N L w z f, t ≤ C := by
  constructor
  · rintro h _ ⟨J,R,S,hs,X,Y,Z,a,b,c,hx,hy,hz,hf,ha,hb,hc,rfl⟩
    have hd : Depends (series Z c) Squarefree := fun f g e =>
      sum_congr rfl fun i hi => by rw [e i (hf i hi)]
    have hu := h J R S hs _ _ _ ⟨X,a,hx,ha,rfl⟩ ⟨Y,b,hy,hb,rfl⟩ ⟨Z,c,hz,hc,rfl⟩ hd
    simpa only [three,series,trilinear,mul_sum,mul_assoc] using hu
  · intro h J R S hs q r s hq hr hS hd
    obtain ⟨X,a,hx,ha,rfl⟩ := hq
    obtain ⟨Y,b,hy,hb,rfl⟩ := hr
    obtain ⟨Z,c,hz,hc,hf,rfl⟩ := restrict_last hS hd
    exact h _ ⟨J,R,S,hs,X,Y,Z,a,b,c,hx,hy,hz,hf,ha,hb,hc,by
      simp only [three,series,trilinear,mul_sum,mul_assoc]⟩

/-- The same support, coefficient cap and trilinear supremum as in (A.3). -/
theorem factored_iff (hn : 0 < N) :
    Factored N L w k v ↔ Control L 0 (power N 0.60) (cap N 3) v ∧
      ∀ z, medium z → ∀ f, ‖v f‖ ≤ logn N^k * trilinearSup N L w z f := by
  constructor
  · intro h
    refine ⟨h.support,fun z hz f => h.decompose z hz f _
      (le_csSup (values_bounded hn) (zero_value hz)) ?_⟩
    exact tested_iff_bound.mpr fun _ ht => le_csSup (values_bounded hn) ht
  · rintro ⟨hs,h⟩
    refine ⟨hs, fun z hz f C _ ht => (h z hz f).trans ?_⟩
    exact mul_le_mul_of_nonneg_left
      (csSup_le ⟨_,zero_value hz⟩ (tested_iff_bound.mp ht))
      (pow_nonneg (Real.log_natCast_nonneg _) _)

end K3.Pair.Factors
end
