import K3.Distribution.BilinearBlock
import K3.Distribution.RowBounds

/-! # The moving-residue estimate (A.6)

Here the modulus Q may grow with H. The hypothesis on R*S follows
from the dyadic assumptions of (A.5). An arbitrary integer saving
exponent p suffices for any fixed real exponent by rounding up. -/

noncomputable section
open Finset Filter Goldbach.Dyadic2k.HighModulus
open Wang2.Pack (Weight save)
open BB.Blocks (dyadic logs)
open scoped Classical
namespace K3.Pair.Factors

theorem moving_residue (grh : Goldbach.GRH) (p : ℕ) :
    ∀ᶠ j : ℕ in atTop, let H := (2^j:ℕ)
      ∀ h Q : ℕ, 0 < h → Even h → (h:ℝ) ≤ power H (1+0.30*r6η) →
        0 < Q → (Q:ℝ) ≤ power H r6η →
      ∀ M U J R S : ℕ, Lengths H M U J R S → (∃ i : ℕ, R*S = 2^i) →
      ∀ Y c : ℕ, Y ≤ 2*U → c ∈ classes Q → ∀ f : ℕ → ℝ, R4Kind f →
      ∀ B : Weight, (∀ m, B m ≠ 0 → m ∈ Ioc M (2*M)) →
        (∀ m, |B m| ≤ (logn H*(m.divisors.card:ℝ))^7) →
      let α := shortClass Q c (shortInterval H h U Y f)
      (∀ n m, α n ≠ 0 → B m ≠ 0 → m*n < H) →
      ∀ a b : ℕ → ℝ, (∀ r ∈ roughBand H h R, |a r| ≤ 1) →
        (∀ s ∈ (roughBand H h S).filter Squarefree, |b s| ≤ 1) →
        weightedBlock H h Q M U J R S B α a b ≤ 2*save H p := by
  obtain ⟨u,hu⟩ := row_estimates p
  filter_upwards [dyadic.eventually r6_large,logs.eventually_ge_atTop 10000,
    dyadic.eventually (eventually_ge_atTop 8),MR.Mid.budget (ε:=r6η) grh u,hu]
    with j hH hl h8 hg hw H h Q hh he hs hp hq M U J R S lengths ht Y c hy hc
      f hf B hB hB' α hi a b ha hb
  have : R6Large H := hH
  change 10000 ≤ logn H at hl
  have sx := block_site h8 hh hs Q
  have ha' := short_spec (by linarith only [hl]) lengths hy hf h
  have box := block_rect hl lengths ha' hB hB' hi
  have bd := hg _ sx U (shortInterval H h U Y f) f
    (by rw [MR.Shell.W,block_shift]; exact ha') hf
  exact block_estimate sx he lengths ht box (hw _ sx hp hq M U B _ bd c hc box) ha hb

end K3.Pair.Factors
end
