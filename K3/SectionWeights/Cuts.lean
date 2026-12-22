import K3.SectionWeights.Profile

/-! # Mellin cutoffs for arbitrary partial-sum comparisons -/

noncomputable section
open Filter Finset K3.Slice K3.Mellin
open scoped Classical
namespace K3.SectionWeight

variable {N i k : ℕ} {p : Fin k → ℕ} {f : FunctionOn k}

/-- Retain the product cutoff when inserting a test. Partial products then
do not exceed N, even if a specified threshold is larger. -/
def capped (f : FunctionOn k) : Weight k := fun N p =>
  if (∏ j, p j) ≤ N then f (logs N p) else 0

lemma partial_le (hp : p ∈ box N k) (s : Finset (Fin k))
    (hn : (∏ j, p j) ≤ N) : (∏ j ∈ s, p j) ≤ N :=
  (Nat.le_of_dvd (box_product_pos hp univ)
    (Finset.prod_dvd_prod_of_subset _ _ _ (subset_univ s))).trans hn

lemma log_le (hp : p ∈ box N k) (s : Finset (Fin k)) (a : ℝ)
    (hn : 0 < N) (hl : 0 < logn N) :
    (∑ j ∈ s, logs N p j) ≤ a ↔ (∏ j ∈ s, p j) ≤ ⌊power N a⌋₊ := by
  change slice N s p ≤ a ↔ _
  rw [slice_eq hp, factorLog,Nat.le_floor_iff (power_nonneg _ _),
    ← Real.log_le_log_iff (Nat.cast_pos.mpr (box_product_pos hp s)) (power_pos hn _),
    power,Real.log_rpow (by positivity),div_le_iff₀ hl]

lemma log_lt (hp : p ∈ box N k) (s : Finset (Fin k)) (a : ℝ)
    (hn : 0 < N) (hl : 0 < logn N) :
    (∑ j ∈ s, logs N p j) < a ↔ (∏ j ∈ s, p j) ≤ ⌈power N a⌉₊-1 := by
  change slice N s p < a ↔ _
  rw [slice_eq hp, factorLog,←strict_product (power_pos hn a),
    ← Real.log_lt_log_iff (Nat.cast_pos.mpr (box_product_pos hp s)) (power_pos hn _),
    power,Real.log_rpow (by positivity),div_lt_iff₀ hl]

theorem Step.twist (grh : Goldbach.GRH) (hf : Step f) : Bound (capped f) := by
  induction hf with
  | const a =>
    apply (((initial_bound grh k).scale a).cut univ id (Eventually.of_forall fun _ => le_rfl)).congr
    exact Eventually.of_forall fun N p _ => by simp [capped]
  | add _ _ h g =>
    exact (h.add g).congr (Eventually.of_forall fun N p _ => by
      simp only [capped]; split <;> simp)
  | lt s a _ _ h =>
    apply (h.cut s (fun N => min N (⌈power N a⌉₊-1))
      (Eventually.of_forall fun _ => min_le_left ..)).congr
    filter_upwards [logn_pos,eventually_gt_atTop 0] with N hl hn p hp
    by_cases ht : (∏ j, p j) ≤ N
    · simp only [capped,ite_eq_left ht,le_min_iff,partial_le hp s ht,true_and,log_lt hp s a hn hl]
    · simp [capped,ht]
  | le s a _ _ h =>
    apply (h.cut s (fun N => min N ⌊power N a⌋₊)
      (Eventually.of_forall fun _ => min_le_left ..)).congr
    filter_upwards [logn_pos,eventually_gt_atTop 0] with N hl hn p hp
    by_cases ht : (∏ j, p j) ≤ N
    · simp only [capped,ite_eq_left ht,le_min_iff,partial_le hp s ht,true_and,log_le hp s a hn hl]
    · simp [capped,ht]

def polynomial (P : Profile) (i : ℕ) : Weight k := fun N p =>
  if ∀ j, power N (meshT i) ≤ (p j:ℝ) then capped (P.val k) N p else 0

theorem polynomial_bound (grh : Goldbach.GRH) (P : Profile) (hi : i < 104) :
    Bound (k:=k) (polynomial P i) :=
  ((P.step k).twist grh).minimum (by linarith only [(t_range hi).2])

end K3.SectionWeight
end
