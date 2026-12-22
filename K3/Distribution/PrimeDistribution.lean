import K3.Distribution.DistributionStatement
import K3.Distribution.MovingEstimate
import K3.Distribution.LongProgressions
import K3.Distribution.PrimeRemainder
import K3.PrimeSums.Approximation
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrMedium
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrPrime

/-! # The prime distribution estimate (A.4)

The three cases of the cubic identity have the same upper level and
the same fixed class. In the middle range the short factor is handled
by dispersion, in the other two ranges the target is lifted modulo dQ.
The passage back to unweighted primes takes place on the original interval.
-/

noncomputable section
open Finset Filter Goldbach.Dyadic2k.HighModulus
open BB.Blocks (dyadic)
open scoped Classical
namespace K3.Pair.Factors

variable {Q k : ℕ} {w : ℝ}

theorem one_long : MR.SingleBound r6η (Fixed Q w k) := by
  intro p
  filter_upwards [dyadic.eventually r6_large, r6_slow 1,
    dyadic.eventually (long_saving (w:=w) (k:=k) p)]
    with j hH hs hsave H x sx hx A V ha hv hu hc a b
  have : R6Large H := hH
  exact hsave x sx hx.2 _ (MR.Long.linear_term hs sx ha hv hu hc a b)

theorem two_long : MR.WideBound r6η (Fixed Q w k) := by
  intro p
  filter_upwards [dyadic.eventually r6_large, r6_slow 1, MR.site_mesh p,
    dyadic.eventually (long_saving (w:=w) (k:=k) (MR.pay p)), MR.sparse (p+1)]
    with j hH hs hm hsave hp H x sx hx A B V ha hb ta tb hv hu hc
  have : R6Large H := hH
  rw [← MR.cut_full_congr]
  refine MR.use_cells sx hp hm (Or.inl rfl) (BB.Blocks.large_edge (by omega))
    ((ta.kept _).kept _) ((tb.kept _).kept _) hv ?_
  intro i
  exact hsave x sx hx.2 _ (MR.Long.active_pair sx hs ha hb hv hu hc _ i)

theorem prime_shells (grh : Goldbach.GRH) (Q : ℕ) {w : ℝ} (hw : 0 < w) (k : ℕ) :
    MR.ShellBound r6η (Fixed Q w k) :=
  MR.shell_of_cases one_long two_long
    (MR.medium_leaf_saving grh (medium_distribution Q hw row_estimates))

/-- Lemma 8, in the unweighted form (A.4). -/
theorem prime_distribution (hq : 0 < Q) (grh : Goldbach.GRH) : DistributionStatement Q :=
  (primeLaw_iff Q).mp
    (prime_law_of_shells hq (progression_of_grh grh) (fun hw k => prime_shells grh Q hw k))

end K3.Pair.Factors
end
