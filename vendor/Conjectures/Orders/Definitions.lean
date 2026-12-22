/- Adapted from Andrew D. Droll's goldbach-frontier, revision b9a1090c996159da138958e0939535a836e49d63.
Apache License 2.0. See vendor/README.md and vendor/Orders-LICENSE.
Changes in this supplement: extracted order lemmas, changed imports and namespace,
generalized the product bound, and stopped before the numerical order sample. -/
import Mathlib
namespace K3.Orders
noncomputable section
open Finset
open scoped Classical
def shiftFactor (h : ℕ) : ℝ :=
  ∏ p ∈ h.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
def eligible (d : ℕ) : Prop := Odd d ∧ Squarefree d
/-- h(1) = 1 by the empty product. Ineligible indices have weight zero. -/
def hWeight (d : ℕ) : ℝ :=
  if eligible d then ∏ p ∈ d.primeFactors, (1 / ((p : ℝ)-2)) else 0
def ord (d : ℕ) : ℕ := if d = 1 then 1 else orderOf (2 : ZMod d)
def orderTerm (d : ℕ) : ℝ := hWeight d / (ord d : ℝ)
/-- d of positive order at most t divides some 2^j-1 with j ≤ t. The endpoint
2^t is just a finite indexing bound for the analytic prefix. -/
def orderPrefix (t : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 (2^t)).filter (fun d => eligible d ∧ ord d ≤ t), hWeight d
def localMass (n : ℕ) : ℝ := ∑ d ∈ n.divisors, hWeight d
def lk_order_growth : Prop :=
  ∀ t : ℕ, 2^14 ≤ t → orderPrefix t ≤ 12*Real.log t

end
end K3.Orders
