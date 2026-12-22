import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CountTarget

/-!
A prime window with a lower edge at one hundred thousandth of the target.
The logarithmic cost of primes dividing the target follows logtrusoul,
PortWangSieveS1BaseCountLowerPremise/Prefixes.lean, Goldbach-Proofs,
commit 535756d182695a46dcc52db63def774131db933d, Apache-2.0.
-/

open Finset Filter Real Chebyshev
open scoped Topology
noncomputable section
namespace Wang2.Count

private lemma union_log (A B : Finset ℕ) :
    ∑ p ∈ A ∪ B, log p ≤ (∑ p ∈ A, log p) + ∑ p ∈ B, log p := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun p _ => Real.log_natCast_nonneg p)

private lemma pool_cover {L : ℕ} (hl : 0 < L) :
    Nat.primesLE L ⊆ pool L ∪ Nat.primesLE ⌊(L:ℝ) / 100000⌋₊ ∪ L.primeFactors := by
  intro p hp
  obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
  by_cases hd : p ∣ L
  · exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpr, hd, hl.ne'⟩)
  have hlt : p < L := lt_of_le_of_ne hle (fun h => hd (h ▸ dvd_refl _))
  refine mem_union_left _ ?_
  by_cases hv : L < 100000 * p
  · exact mem_union_left _ (mem_pool.mpr ⟨⟨hv,hlt⟩, hpr, (hpr.coprime_iff_not_dvd.mpr hd).symm⟩)
  refine mem_union_right _ (Nat.mem_primesLE.mpr ⟨Nat.le_floor ?_, hpr⟩)
  rw [le_div_iff₀ (by norm_num),mul_comm]
  exact_mod_cast le_of_not_gt hv

theorem volume_floor {L : ℕ} (hl : 0 < L) :
    theta L ≤ volume L + theta ((L:ℝ) / 100000) + log L := by
  have hp (p : ℕ) (h : p ∈ L.primeFactors) : 0 < (p:ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).pos
  have hdiv : ∑ p ∈ L.primeFactors, log p ≤ log L := by
    rw [← log_prod (fun p h => (hp p h).ne')]
    exact log_le_log (prod_pos hp)
      (by rw [← Nat.cast_prod]; exact_mod_cast Nat.le_of_dvd hl (Nat.prod_primeFactors_dvd L))
  rw [theta_eq_sum_primesLE_log, theta_eq_sum_primesLE]
  refine (sum_le_sum_of_subset_of_nonneg (pool_cover hl)
    (fun p _ _ => Real.log_natCast_nonneg p)).trans ?_
  exact (union_log _ _).trans (add_le_add (union_log _ _) hdiv)

theorem volume_lower {c : ℝ} (hc : c < 1 - 1/100000) :
    ∀ᶠ L : ℕ in atTop, c * (L:ℝ) ≤ volume L := by
  have hc' : c < 1 - 1 / (100000:ℝ) - 0 := by simpa using hc
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hf := tendsto_theta_div_atTop.comp (hn.atTop_div_const (by norm_num : (0:ℝ) < 100000))
  have hb := tendsto_theta_div_atTop.comp hn
  have he := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hn
  have h := (hb.sub (hf.div_const (100000:ℝ))).sub he
  filter_upwards [h.eventually (eventually_gt_nhds hc'),eventually_gt_atTop (0:ℕ)] with L hL hl
  have hpos : 0 < (L:ℝ) := by exact_mod_cast hl
  change c < theta L / L - theta ((L:ℝ) / 100000) / ((L:ℝ) / 100000) / 100000 - log L / L at hL
  have hdiv : theta ((L:ℝ)/100000) / ((L:ℝ)/100000) / 100000 =
      theta ((L:ℝ)/100000) / L := by field_simp
  rw [hdiv, ← sub_div, ← sub_div, lt_div_iff₀ hpos] at hL
  linarith only [hL, volume_floor hl]

end Wang2.Count
