/- Adapted from Andrew D. Droll's goldbach-frontier, revision b9a1090c996159da138958e0939535a836e49d63.
Apache License 2.0. See vendor/README.md and vendor/Orders-LICENSE.
Changes in this supplement: extracted order lemmas, changed imports and namespace,
generalized the product bound, and stopped before the numerical order sample. -/
import Conjectures.Orders.Estimates
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! A uniform upper bound for the mass of small multiplicative orders. -/

namespace K3.Orders

open Finset MeasureTheory
open scoped Classical
noncomputable section

private lemma log_over_prime_le {s : Finset ℕ} {w : ℕ} (hw : 1 ≤ w)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≤ w) :
    (∑ p ∈ s, Real.log p / (p : ℝ)) ≤ 2 * Real.log w := by
  have hw' : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  have hsub : s ⊆ w.factorial.primeFactors := by
    intro p hp
    obtain ⟨hprime, hle⟩ := hs p hp
    exact Nat.mem_primeFactors.mpr ⟨hprime, Nat.dvd_factorial hprime.pos hle,
      Nat.factorial_ne_zero w⟩
  have hd (p : ℕ) (hp : p ∈ s) :
      (w : ℝ) * (Real.log p / (p : ℝ)) ≤
        2 * ((w.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
    obtain ⟨hprime, hpw⟩ := hs p hp
    have hpf : w / p ≤ w.factorial.factorization p := by
      rw [Nat.factorization_factorial hprime (b := Nat.log p w + 2) (by omega)]
      have hmem : 1 ∈ Ico 1 (Nat.log p w + 2) := mem_Ico.mpr ⟨le_rfl, by omega⟩
      simpa using (single_le_sum (f := fun i => w / p ^ i) (fun i _ => Nat.zero_le _) hmem)
    have hwp : w ≤ 2 * (w / p) * p := by
      have hquot := Nat.div_pos hpw hprime.pos
      have hm := Nat.div_add_mod w p
      have hmod := Nat.mod_lt w hprime.pos
      have hge : p ≤ (w / p) * p := by
        simpa using Nat.mul_le_mul_right p hquot
      nlinarith
    have hwp' : (w : ℝ) / (p : ℝ) ≤ 2 * ((w / p : ℕ) : ℝ) := by
      apply (div_le_iff₀ (Nat.cast_pos.mpr hprime.pos)).mpr
      exact_mod_cast hwp
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)
    calc
      _ = ((w : ℝ) / (p : ℝ)) * Real.log p := by ring
      _ ≤ (2 * ((w / p : ℕ) : ℝ)) * Real.log p := mul_le_mul_of_nonneg_right hwp' hlog
      _ ≤ _ := by gcongr
  have hfac : Real.log (w.factorial : ℝ) =
      ∑ p ∈ w.factorial.primeFactors, (w.factorial.factorization p : ℝ) * Real.log p := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero w)]
    rw [Nat.cast_prod, Real.log_prod]
    · simp only [Nat.cast_pow, Real.log_pow]
    · intro p hp
      exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hlogfac : Real.log (w.factorial : ℝ) ≤ (w : ℝ) * Real.log w := by
    rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod, Real.log_prod]
    · calc
        _ ≤ ∑ _j ∈ range w, Real.log w := by
          apply sum_le_sum fun j hj => Real.log_le_log (by positivity) ?_
          exact_mod_cast (show j + 1 ≤ w from mem_range.mp hj)
        _ = _ := by simp
    · intro j _
      positivity
  have hnon (p : ℕ) (hp : p ∈ w.factorial.primeFactors) :
      0 ≤ (w.factorial.factorization p : ℝ) * Real.log p :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg
      (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))
  calc
    _ ≤ 2 * Real.log (w.factorial : ℝ) / (w : ℝ) := by
      apply (le_div_iff₀ hw').mpr
      rw [mul_comm _ (w : ℝ), mul_sum, hfac, mul_sum]
      refine (sum_le_sum fun p hp => ?_).trans
        (sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => mul_nonneg (by norm_num) (hnon p hp))
      rw [← mul_assoc]
      exact hd p hp
    _ ≤ _ := (div_le_iff₀ hw').mpr (by nlinarith)

private lemma log_over_gap_le {s : Finset ℕ} {w : ℕ} (hw : 1 ≤ w)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≤ w) :
    (∑ p ∈ s, Real.log p / ((p : ℝ) - 1)) ≤ 2 * Real.log w + 2 := by
  let g : ℕ → ℝ := fun j => (2 + Real.log j) / (j : ℝ)
  have hstep (j : ℕ) (hj : 1 ≤ j) :
      Real.log (j + 1 : ℕ) / (((j + 1 : ℕ) : ℝ) * (j : ℝ)) ≤ g j - g (j + 1) := by
    have hpos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have he := Real.log_le_sub_one_of_pos (div_pos (show 0 < (j : ℝ) + 1 by positivity) hpos)
    rw [Real.log_div (by positivity : (j : ℝ) + 1 ≠ 0) hpos.ne'] at he
    have ha : Real.log ((j : ℝ) + 1) - Real.log j ≤ 1 / (j : ℝ) := by
      convert he using 1
      field_simp
      ring
    have hb := mul_le_mul_of_nonneg_left ha (show 0 ≤ (j : ℝ) + 1 by positivity)
    have hc : ((j : ℝ) + 1) * (1 / j) ≤ 2 := by
      have hrewrite : ((j : ℝ) + 1) * (1 / j) = 1 + 1 / j := by field_simp
      rw [hrewrite]
      linarith [div_le_one hpos |>.mpr hj']
    dsimp [g]
    push_cast
    field_simp [hpos, show 0 < (j : ℝ) + 1 by positivity]
    nlinarith
  have hsum : (∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 2 := by
    have hge (p : ℕ) (hp : p ∈ s) : 2 ≤ p := (hs p hp).1.two_le
    calc
      _ = ∑ j ∈ s.image (· - 1),
          Real.log (j + 1 : ℕ) / (((j + 1 : ℕ) : ℝ) * (j : ℝ)) := by
        rw [sum_image]
        · refine sum_congr rfl fun p hp => ?_
          rw [Nat.sub_add_cancel (show 1 ≤ p by have := hge p hp; omega),
            Nat.cast_sub (show 1 ≤ p by have := hge p hp; omega), Nat.cast_one]
        · intro p hp q hq h
          change p - 1 = q - 1 at h
          have := hge p hp
          have := hge q hq
          omega
      _ ≤ g 1 := by
        apply sum_telescope_le (g := g)
        · intro j hj
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
          have := hge p hp
          omega
        · intro j hj
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
          exact hstep _ (by have := hge p hp; omega)
        · intro j hj
          exact div_nonneg (by linarith [Real.log_nonneg (by exact_mod_cast hj : (1 : ℝ) ≤ j)])
            (Nat.cast_nonneg _)
        · intro j hj
          have hpos : 0 ≤ Real.log (j + 1 : ℕ) / (((j + 1 : ℕ) : ℝ) * (j : ℝ)) :=
            div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ j + 1 by omega))) (by positivity)
          exact sub_nonneg.mp (hpos.trans (hstep j hj))
      _ = 2 := by simp [g]
  have he (p : ℕ) (hp : p ∈ s) :
      Real.log p / ((p : ℝ) - 1) = Real.log p / (p : ℝ) +
        Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by
    have hp' : (1 : ℝ) < p := by exact_mod_cast (hs p hp).1.one_lt
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
    ring
  rw [sum_congr rfl he, sum_add_distrib]
  exact add_le_add (log_over_prime_le hw hs) hsum

private lemma rpow_series_le (η : ℝ) (hη : 0 < η) :
    (∑' n : ℕ, (n : ℝ) ^ (-1 - η)) ≤ 1 + 1 / η := by
  have hα : (-1 - η : ℝ) < -1 := by linarith
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-1 - η)) := Real.summable_nat_rpow.mpr hα
  have hi := AntitoneOn.tsum_comp_add_le_integral (f := fun x : ℝ => x ^ (-1 - η)) 1
    (fun a ha b _ hab => Real.rpow_le_rpow_of_nonpos
      (show 0 < a by exact zero_lt_one.trans_le (by simpa using ha)) hab (by linarith))
    (integrableOn_Ioi_rpow_of_lt hα (by norm_num : (0 : ℝ) < (1 : ℕ)))
    (fun x hx => by
      have h : (1 : ℝ) < x := by simpa using hx
      exact Real.rpow_nonneg (zero_le_one.trans h.le) _)
  rw [integral_Ioi_rpow_of_lt hα (by norm_num : (0 : ℝ) < (1 : ℕ))] at hi
  have ht : (∑' n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) ^ (-1 - η)) ≤ 1 / η := by
    simpa only [Nat.cast_one, Real.one_rpow, show (-1 - η + 1) = -η by ring,
      div_neg, neg_div, neg_neg] using hi
  have htail : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-1 - η)) :=
    hs.comp_injective Nat.succ_injective
  rw [hs.tsum_eq_zero_add, htail.tsum_eq_zero_add]
  simpa [Real.zero_rpow (show -1 - η ≠ 0 by linarith)] using add_le_add_left ht 1

private lemma finite_zeta_le {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    {η : ℝ} (hη : 0 < η) :
    (∏ p ∈ s, (1 - (p : ℝ) ^ (-1 - η))⁻¹) ≤ 1 + 1 / η := by
  let f : ℕ →* ℝ := {
    toFun := fun n => (n : ℝ) ^ (-1 - η)
    map_one' := by simp
    map_mul' := fun a b => by
      simp only [Nat.cast_mul]
      exact Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b) }
  have hsf : Summable f := Real.summable_nat_rpow.mpr (by linarith)
  have he := EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers hsf s
  rw [filter_true_of_mem hs] at he
  change (∏ p ∈ s, (1 - f p)⁻¹) ≤ _
  rw [he]
  exact (tsum_comp_le_tsum_of_inj hsf (fun _ => by exact Real.rpow_nonneg (Nat.cast_nonneg _) _)
    Subtype.val_injective).trans (rpow_series_le _ hη)

private lemma inverse_factor_le {p η : ℝ} (hp : 1 < p) (hη : 0 < η) :
    (1 - 1 / p)⁻¹ ≤ (1 - p ^ (-1 - η))⁻¹ * Real.exp (η * Real.log p / (p - 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have ha : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  have hb : 0 < 1 - p ^ (-1 - η) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith))
  have he : p ^ (-1 - η) = p⁻¹ * Real.exp (-(η * Real.log p)) := by
    rw [sub_eq_add_neg, Real.rpow_add hp0, Real.rpow_neg_one, Real.rpow_def_of_pos hp0]
    ring_nf
  have hfrac : (1 - p ^ (-1 - η)) / (1 - 1 / p) =
      1 + (1 - Real.exp (-(η * Real.log p))) / (p - 1) := by
    rw [he]
    field_simp [hp0.ne', (sub_pos.mpr hp).ne', ha.ne']
    <;> ring
  calc
    _ = (1 - p ^ (-1 - η))⁻¹ * ((1 - p ^ (-1 - η)) / (1 - 1 / p)) := by
      field_simp [hb.ne', ha.ne']
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hb.le)
      rw [hfrac]
      have h := div_le_div_of_nonneg_right
        (show 1 - Real.exp (-(η * Real.log p)) ≤ η * Real.log p by
          linarith [Real.add_one_le_exp (-(η * Real.log p))]) (sub_nonneg.mpr hp.le)
      linarith [Real.add_one_le_exp (η * Real.log p / (p - 1))]

private lemma exp_five_thirds_lt : Real.exp ((5 : ℝ) / 3) < 11 / 2 := by
  have h : Real.exp ((5 : ℝ) / 3) ^ 3 < ((11 : ℝ) / 2) ^ 3 := by
    rw [← Real.exp_nat_mul]
    have he : Real.exp ((↑(3 : ℕ) : ℝ) * (5 / 3)) = Real.exp 1 ^ 5 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he]
    exact (pow_lt_pow_left₀ Real.exp_one_lt_d9 (by positivity) (by decide : 5 ≠ 0)).trans
      (by norm_num)
  exact (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp h

private lemma small_prime_product {w : ℕ} {s : Finset ℕ}
    (hw : 2 ≤ w) (ht : 19 < Real.log w)
    (hs : ∀ p ∈ s, p.Prime ∧ 2 < p ∧ p ≤ w) :
    (∏ p ∈ s, (1 + 1 / ((p : ℝ) - 2))) ≤
      (51 / 100 : ℝ) * (1 + 2 * Real.log w) * Real.exp (3 / 2 + 1 / Real.log w) := by
  let t := Real.log (w : ℝ)
  let η := 1 / (2 * t)
  have ht0 : 0 < t := by linarith
  have hη : 0 < η := by positivity
  have hsum := log_over_gap_le (w := w) (by omega)
    (fun p hp => ⟨(hs p hp).1, (hs p hp).2.2⟩)
  have hcorr : (∏ p ∈ s, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))) ≤ Real.exp (1 / 2) :=
    (prod_one_add_le_exp _ _ (fun p hp => by
      have hp' : (2 : ℝ) < p := by exact_mod_cast (hs p hp).2.1
      positivity)).trans (Real.exp_le_exp.mpr (sum_odd_reciprocal_gap
        (fun p hp => ⟨(hs p hp).1.odd_iff.mpr (hs p hp).2.1, (hs p hp).2.1⟩)))
  have h2 : 2 ∉ s := fun h => by have := (hs 2 h).2.1; omega
  have hF : 0 < 1 - (2 : ℝ) ^ (-1 - η) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hz := finite_zeta_le (s := insert 2 s)
    (by intro p hp; rcases mem_insert.mp hp with rfl | hp <;> first | exact Nat.prime_two | exact (hs p hp).1)
    hη
  rw [prod_insert h2] at hz
  simp only [Nat.cast_ofNat] at hz
  have hz' := (inv_mul_le_iff₀ hF).mp hz
  have hη' : η ≤ 1 / 38 := by
    exact one_div_le_one_div_of_le (by norm_num) (by dsimp [t]; linarith)
  have hfzero : 1 - (2 : ℝ) ^ (-1 - η) ≤ 51 / 100 := by
    have he : (2 : ℝ) ^ (-1 - η) = 1 / 2 * Real.exp (-(η * Real.log 2)) := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg_one,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), one_div]
      ring_nf
    have hηlog : η * Real.log 2 ≤ (694 / 1000) / 38 := by
      calc
        _ ≤ (1 / 38 : ℝ) * (694 / 1000) :=
          mul_le_mul hη' log_two_upper.le (Real.log_nonneg (by norm_num)) (by norm_num)
        _ = _ := by ring
    rw [he]
    linarith [Real.add_one_le_exp (-(η * Real.log 2))]
  have hsum' : η * (∑ p ∈ s, Real.log p / ((p : ℝ) - 1)) ≤ 1 + 1 / t := by
    refine (mul_le_mul_of_nonneg_left hsum hη.le).trans_eq ?_
    dsimp [η, t]
    field_simp [show Real.log (w : ℝ) ≠ 0 from ht0.ne']
  have heta : 1 + 1 / η = 1 + 2 * t := by dsimp [η]; field_simp
  have hval (p : ℕ) (hp : p ∈ s) :
      1 + 1 / ((p : ℝ) - 2) =
        (1 - 1 / (p : ℝ))⁻¹ * (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
    have hp' : (2 : ℝ) < p := by exact_mod_cast (hs p hp).2.1
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith,
      show (p : ℝ) - 1 ≠ 0 by linarith]
    <;> ring
  calc
    _ = (∏ p ∈ s, (1 - 1 / (p : ℝ))⁻¹) *
        (∏ p ∈ s, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))) := by
          rw [prod_congr rfl hval, prod_mul_distrib]
    _ ≤ ((51 / 100) * (1 + 2 * t) * Real.exp (1 + 1 / t)) * Real.exp (1 / 2) := by
      refine mul_le_mul ?_ hcorr ?_ ?_
      · calc
          _ ≤ ∏ p ∈ s, ((1 - (p : ℝ) ^ (-1 - η))⁻¹ *
              Real.exp (η * Real.log p / ((p : ℝ) - 1))) := by
            apply prod_le_prod₀
            · intro p hp
              have hp' : (1 : ℝ) < p := by exact_mod_cast (hs p hp).1.one_lt
              exact inv_nonneg.mpr (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hp'.le))
            · intro p hp
              exact inverse_factor_le (by exact_mod_cast (hs p hp).1.one_lt) hη
          _ = (∏ p ∈ s, (1 - (p : ℝ) ^ (-1 - η))⁻¹) *
              Real.exp (η * (∑ p ∈ s, Real.log p / ((p : ℝ) - 1))) := by
            rw [prod_mul_distrib, ← Real.exp_sum, mul_sum]
            simp_rw [mul_div_assoc]
          _ ≤ _ := by
            apply mul_le_mul (hz'.trans ?_) (Real.exp_le_exp.mpr hsum') (by positivity)
              (by positivity)
            rw [heta]
            exact mul_le_mul_of_nonneg_right hfzero (by positivity)
      · exact prod_nonneg fun p hp => by
          have hp' : (2 : ℝ) < p := by exact_mod_cast (hs p hp).2.1
          positivity
      · positivity
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2 <;> ring

private def orderModulus (t : ℕ) : ℕ := ∏ k ∈ Icc 1 t, (2 ^ k - 1)

private lemma pow_sub_one_pos {k : ℕ} (hk : 1 ≤ k) : 0 < (2 : ℕ) ^ k - 1 :=
  Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (by omega))

private lemma orderModulus_pos (t : ℕ) : 0 < orderModulus t :=
  prod_pos fun k hk => pow_sub_one_pos (mem_Icc.mp hk).1

private lemma orderPrefix_le_localMass (t : ℕ) : orderPrefix t ≤ localMass (orderModulus t) := by
  unfold orderPrefix localMass
  apply sum_le_sum_of_subset_of_nonneg
  · intro d hd
    obtain ⟨_, he, ho⟩ := mem_filter.mp hd
    have hmem : ord d ∈ Icc 1 t := mem_Icc.mpr ⟨ord_pos he.1, ho⟩
    exact Nat.mem_divisors.mpr ⟨(ord_dvd_iff.mp dvd_rfl).trans (dvd_prod_of_mem _ hmem),
      (orderModulus_pos t).ne'⟩
  · intro d _ _
    exact hWeight_nonneg d

private lemma log_orderModulus_le (t : ℕ) : Real.log (orderModulus t) ≤ (t : ℝ)^2 := by
  unfold orderModulus
  rw [Nat.cast_prod, Real.log_prod]
  · calc
      _ ≤ ∑ _k ∈ Icc 1 t, (t : ℝ) := by
        apply sum_le_sum
        intro k hk
        have hpos := pow_sub_one_pos (mem_Icc.mp hk).1
        calc
          _ ≤ Real.log (((2 : ℕ) ^ k : ℕ) : ℝ) :=
            Real.log_le_log (Nat.cast_pos.mpr hpos) (by exact_mod_cast Nat.sub_le _ _)
          _ = (k : ℝ) * Real.log 2 := by simp [Real.log_pow]
          _ ≤ _ := by
            have h := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by
              linarith [log_two_upper]) (Nat.cast_nonneg k)
            rw [mul_one] at h
            exact h.trans (by exact_mod_cast (mem_Icc.mp hk).2)
      _ = _ := by simp [Nat.card_Icc, pow_two]
  · intro k hk
    exact Nat.cast_ne_zero.mpr (pow_sub_one_pos (mem_Icc.mp hk).1).ne'

theorem product_bound (t n : ℕ) (ht : 2 ^ 14 ≤ t) (hn : n ≠ 0)
    (hnlog' : Real.log n ≤ (t:ℝ)^2) : localMass n ≤ 12*Real.log t := by
  let w := t ^ 2
  have hw : 2 ≤ w := by
    dsimp [w]
    have : 2 ≤ t := by omega
    nlinarith
  have hwlog : Real.log w = 2 * Real.log t := by
    simp [w, Real.log_pow]
  have h19 : 19 < Real.log w := by
    have h := Real.log_le_log (show (0 : ℝ) < ((2 : ℕ) ^ 14 : ℕ) by norm_num)
      (show (((2 : ℕ) ^ 14 : ℕ) : ℝ) ≤ t by exact_mod_cast ht)
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_ofNat] at h
    rw [hwlog]
    linarith [log_two_lower]
  have hnlog : Real.log n ≤ (w : ℝ) := by simpa [w] using hnlog'
  let s := n.primeFactors.filter (2 < ·)
  let small := s.filter (· ≤ w)
  let large := s.filter (fun p => ¬p ≤ w)
  have hsmall : ∀ p ∈ small, p.Prime ∧ 2 < p ∧ p ≤ w := by
    intro p hp
    obtain ⟨hp, hpw⟩ := mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1, (mem_filter.mp hp).2, hpw⟩
  have hlarge' (p : ℕ) (hp : p ∈ large) : p ∈ n.primeFactors ∧ w < p ∧ 2 < p := by
    obtain ⟨hp, hpw⟩ := mem_filter.mp hp
    exact ⟨(mem_filter.mp hp).1, lt_of_not_ge hpw, (mem_filter.mp hp).2⟩
  have hcard := prime_count_log_le (s := large) hn (fun p hp => (hlarge' p hp).1)
    (show (0 : ℝ) < w by positivity)
    (fun p hp => by exact_mod_cast (hlarge' p hp).2.1.le)
  have hw4 : (4 : ℝ) ≤ w := by
    have h2 : 2 ≤ t := by omega
    exact_mod_cast (show 4 ≤ w by dsimp [w]; nlinarith)
  have hlarge : (∏ p ∈ large, (1 + 1 / ((p : ℝ) - 2))) ≤ Real.exp (2 / Real.log w) := by
    refine (prod_one_add_le_exp _ _ ?_).trans (Real.exp_le_exp.mpr ?_)
    · intro p hp
      exact div_nonneg zero_le_one
        (sub_nonneg.mpr (by exact_mod_cast (hlarge' p hp).2.2.le))
    · calc
        _ ≤ ∑ _p ∈ large, 2 / (w : ℝ) := by
          apply sum_le_sum
          intro p hp
          have hpw : (w : ℝ) ≤ p := by exact_mod_cast (hlarge' p hp).2.1.le
          rw [show (2 : ℝ) / w = 1 / ((w : ℝ) / 2) by ring]
          exact one_div_le_one_div_of_le (by linarith) (by linarith)
        _ = (large.card : ℝ) * (2 / (w : ℝ)) := by simp
        _ ≤ _ := by
          rw [← mul_div_assoc, div_le_div_iff₀ (by linarith : (0 : ℝ) < w) (by linarith : 0 < Real.log w)]
          nlinarith [hcard.trans hnlog]
  have hbound := small_prime_product hw h19 hsmall
  have hlargeExp : Real.exp (3 / 2 + 3 / Real.log w) < 11 / 2 := by
    refine (Real.exp_lt_exp.mpr ?_).trans exp_five_thirds_lt
    have hh : (3 : ℝ) / Real.log w < 3 / 19 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) h19
    linarith
  calc
    localMass n = ∏ p ∈ s, (1 + 1 / ((p : ℝ) - 2)) := by
      unfold localMass hWeight
      rw [← sum_filter, sum_squarefree_divisors _ hn]
    _ = (∏ p ∈ small, (1 + 1 / ((p : ℝ) - 2))) *
        ∏ p ∈ large, (1 + 1 / ((p : ℝ) - 2)) :=
      (prod_filter_mul_prod_filter_not s (· ≤ w) _).symm
    _ ≤ ((51 / 100 : ℝ) * (1 + 2 * Real.log w) * Real.exp (3 / 2 + 1 / Real.log w)) *
        Real.exp (2 / Real.log w) := by
      apply mul_le_mul hbound hlarge
      · exact prod_nonneg fun p hp => by
          have hp' : (2 : ℝ) < p := by exact_mod_cast (hlarge' p hp).2.2
          positivity
      · positivity
    _ = (51 / 100 : ℝ) * (1 + 2 * Real.log w) * Real.exp (3 / 2 + 3 / Real.log w) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ (51 / 100 : ℝ) * (1 + 2 * Real.log w) * (11 / 2) :=
      mul_le_mul_of_nonneg_left hlargeExp.le (by positivity)
    _ ≤ 12 * Real.log t := by
      rw [show 12 * Real.log t = 6 * Real.log w by rw [hwlog]; ring]
      linarith


theorem order_growth : lk_order_growth := by
  intro t ht
  exact (orderPrefix_le_localMass t).trans (product_bound t _ ht
    (orderModulus_pos t).ne' (log_orderModulus_le t))
end
end K3.Orders
