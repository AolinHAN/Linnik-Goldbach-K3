import Mathlib
import Conjectures.Goldbach.LinnikK3GrhOutsideL2Mass.SelbergGrhMeanSquare

/-!
Unweighted Selberg mean square for arbitrary Dirichlet characters.
Adapted from WeightedSelberg and GallagherCore in SingleNGeneral2sEnergyGrh.
-/

open Complex Real MeasureTheory Set Filter Finset DirichletCharacter
open SingleN2sSelberg
open scoped BigOperators

noncomputable section

namespace LinnikK3Outside.SteppedVariance

lemma intervalIntegrable_sum_finset {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) (a b : ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x : ℝ => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma intervalIntegral_sum_finset {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (f : ι → ℝ → E) (a b : ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (h i (Finset.mem_insert_self i s))
      (intervalIntegrable_sum_finset s f a b fun j hj => h j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

lemma euler_loss_sum_le {X : ℕ} (hX : 100 ≤ X) {m : ℕ} (hm1 : 1 ≤ m) (hmX : m ≤ X) :
    ∑ n ∈ (Finset.Icc 1 (4 * X)).filter (fun n => ¬ Nat.Coprime n m),
      ArithmeticFunction.vonMangoldt n ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  let S := ((Finset.Icc 1 (4 * X)).filter (fun n => ¬ Nat.Coprime n m)).filter IsPrimePow
  have hsum_S :
      ∑ n ∈ (Finset.Icc 1 (4 * X)).filter (fun n => ¬ Nat.Coprime n m), ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ S, Real.log (n.minFac : ℝ) := by
    rw [← Finset.sum_subset (s₁ := S) (Finset.filter_subset _ _) (fun n hn hns => ?_)]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_left (Finset.mem_filter.mp hn).2]
    · have hnp : ¬ IsPrimePow n := fun hp => hns (Finset.mem_filter.mpr ⟨hn, hp⟩)
      rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_right hnp]
  rw [hsum_S]
  let K : ℕ := ⌊3 * Real.log (X : ℝ)⌋₊
  let f : ℕ → ℕ × ℕ := fun n => (n.minFac, n.factorization n.minFac)
  have hpow_eq : ∀ n ∈ S, n.minFac ^ (n.factorization n.minFac) = n ∧ Nat.Prime n.minFac ∧
      1 ≤ n.factorization n.minFac := by
    intro n hn
    obtain ⟨p, k, hp, hk, rfl⟩ := (Finset.mem_filter.mp hn).2
    have hpN : Nat.Prime p := Nat.prime_iff.mpr hp
    have hmf : (p ^ k).minFac = p := by
      have hdvd : (p ^ k).minFac ∣ p ^ k := Nat.minFac_dvd (p ^ k)
      have hne1 : p ^ k ≠ 1 := by
        have hp2 : 2 ≤ p := hpN.two_le
        have : 2 ^ 1 ≤ p ^ k := (Nat.pow_le_pow_left hp2 1).trans (Nat.pow_le_pow_right (by omega) hk)
        omega
      have hpm : Nat.Prime (p ^ k).minFac := Nat.minFac_prime hne1
      have hdp : (p ^ k).minFac ∣ p := hpm.dvd_of_dvd_pow hdvd
      exact (hpN.eq_one_or_self_of_dvd _ hdp).resolve_left hpm.ne_one
    have hfac : (p ^ k).factorization p = k := by
      rw [Nat.Prime.factorization_pow hpN, Finsupp.single_eq_same]
    rw [hmf, hfac]
    exact ⟨rfl, hpN, hk⟩
  calc ∑ n ∈ S, Real.log (n.minFac : ℝ)
      = ∑ n ∈ S, Real.log ((f n).1 : ℝ) := rfl
    _ = ∑ pk ∈ S.image f, Real.log (pk.1 : ℝ) := by
        symm; refine Finset.sum_image fun a ha b hb hab => ?_
        have h1 := (hpow_eq a ha).1
        have h2 := (hpow_eq b hb).1
        have hpair := Prod.mk.inj hab
        rw [← h1, ← h2, hpair.2, hpair.1]
    _ ≤ ∑ pk ∈ m.primeFactors ×ˢ Finset.Icc 1 K, Real.log (pk.1 : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun pk hpk => ?_) (fun pk hpk _ => ?_)
        · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hpk
          obtain ⟨heq, hp, hk1⟩ := hpow_eq n hn
          have hnf := Finset.mem_filter.mp (Finset.mem_filter.mp hn).1
          have hnle : n ≤ 4 * X := (Finset.mem_Icc.mp hnf.1).2
          have hncop : ¬ Nat.Coprime n m := hnf.2
          have hpm : n.minFac ∣ m := by
            by_contra hnd
            have hcop_p : Nat.Coprime n.minFac m := hp.coprime_iff_not_dvd.mpr hnd
            have hcop_n : Nat.Coprime n m := by rw [← heq]; exact hcop_p.pow_left _
            exact hncop hcop_n
          have hmem_pf : n.minFac ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩
          have hk_le : n.factorization n.minFac ≤ K := by
            have h2pow : 2 ^ (n.factorization n.minFac) ≤ 4 * X := by
              calc 2 ^ (n.factorization n.minFac) ≤ n.minFac ^ (n.factorization n.minFac) :=
                    Nat.pow_le_pow_left hp.two_le _
                _ = n := heq
                _ ≤ 4 * X := hnle
            have h4X : (4 * X : ℝ) ≤ (X : ℝ) ^ 2 := by
              have hX100 : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
              nlinarith only [hX100]
            have h2R : ((2 : ℝ) ^ (n.factorization n.minFac)) ≤ (X : ℝ) ^ 2 := by
              have : ((2 ^ (n.factorization n.minFac) : ℕ) : ℝ) ≤ ((4 * X : ℕ) : ℝ) := by exact_mod_cast h2pow
              push_cast at this; linarith
            have hlog_ineq : (n.factorization n.minFac : ℝ) * Real.log 2 ≤ 2 * Real.log (X : ℝ) := by
              have h := Real.log_le_log (by positivity) h2R
              rwa [Real.log_pow, Real.log_pow] at h
            have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
            have hkR : (n.factorization n.minFac : ℝ) ≤ 3 * Real.log (X : ℝ) := by
              nlinarith only [hlog_ineq, hlog2, Nat.cast_nonneg (α := ℝ) (n.factorization n.minFac)]
            exact Nat.le_floor hkR
          exact Finset.mem_product.mpr ⟨hmem_pf, Finset.mem_Icc.mpr ⟨hk1, hk_le⟩⟩
        · have hp := (Nat.mem_primeFactors.mp (Finset.mem_product.mp hpk).1).1
          exact Real.log_nonneg (by exact_mod_cast hp.one_le)
    _ = (K : ℝ) * ∑ p ∈ m.primeFactors, Real.log (p : ℝ) := by
        rw [Finset.sum_product]
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        rw [← Finset.mul_sum]
    _ ≤ (3 * Real.log (X : ℝ)) * Real.log (X : ℝ) := by
        have hK_le : (K : ℝ) ≤ 3 * Real.log (X : ℝ) := Nat.floor_le (by positivity)
        have hprod_le : ∑ p ∈ m.primeFactors, Real.log (p : ℝ) ≤ Real.log (X : ℝ) := by
          have hne0 : ∀ p ∈ m.primeFactors, (p : ℝ) ≠ 0 := fun p hp => by
            exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero
          rw [← Real.log_prod hne0]
          have hprod_nat : (∏ p ∈ m.primeFactors, (p : ℝ)) = ((∏ p ∈ m.primeFactors, p : ℕ) : ℝ) := by
            push_cast; rfl
          rw [hprod_nat]
          have hdvd : (∏ p ∈ m.primeFactors, p) ∣ m := Nat.prod_primeFactors_dvd m
          have hpos : 0 < ∏ p ∈ m.primeFactors, p :=
            Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp hp).1.pos
          have hle_X : (∏ p ∈ m.primeFactors, p) ≤ X := (Nat.le_of_dvd hm1 hdvd).trans hmX
          exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle_X)
        have hsum_nn : 0 ≤ ∑ p ∈ m.primeFactors, Real.log (p : ℝ) :=
          Finset.sum_nonneg fun p hp => Real.log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_le)
        exact mul_le_mul hK_le hprod_le hsum_nn (by positivity)
    _ ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by nlinarith only [sq_nonneg (Real.log (X : ℝ))]

/-- Unweighted imprimitive Selberg mean square on `[X/8, 2X]` for ALL `0 ≤ L ≤ h` (`1 ≤ h ≤ X/100`). -/
theorem selberg_imprimitive_unweighted_L2 (hGRH : GRHProp) :
    ∃ C_U : ℝ, 0 < C_U ∧ ∀ (X M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) (h L : ℝ),
      1000 ≤ X → M ≤ X → 1 ≤ h → h ≤ (X : ℝ) / 100 → 0 ≤ L → L ≤ h →
      let U (z : ℝ) : ℂ :=
        ∑ n ∈ Finset.Icc 1 (4 * X),
          if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then
            (χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ) - if χ = 1 then 1 else 0) else 0
      ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), ‖U z‖ ^ 2 ≤ C_U * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨C_S, hCS_pos, hCS⟩ := selberg_primitive_mean_square hGRH
  refine ⟨4 * C_S + 1000, by positivity, ?_⟩
  intro X M _ χ h L hX hMX hh1 hhX hL0 hLh U
  have hXR : (1000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlogX_ge4 : 4 ≤ Real.log (X : ℝ) := by
    have h2 : Real.exp 4 < 100 := by
      have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      calc (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 := pow_lt_pow_left₀ he1 (Real.exp_pos _).le (by omega)
        _ < 100 := by norm_num
    have h3 : 4 < Real.log 100 := by rw [← Real.log_exp 4]; exact Real.log_lt_log (Real.exp_pos 4) h2
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 100) (show (100 : ℝ) ≤ (X : ℝ) by linarith)]
  have hlog_sq_le : (Real.log (X : ℝ)) ^ 2 ≤ 4 * (X : ℝ) := by
    have hsq : Real.log (X : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
      have h1 : Real.log (Real.sqrt (X : ℝ)) ≤ Real.sqrt (X : ℝ) :=
        (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hXpos)).trans (by linarith)
      rw [Real.log_sqrt hXpos.le] at h1; linarith
    have h2 := pow_le_pow_left₀ (by linarith) hsq 2
    rw [mul_pow, Real.sq_sqrt hXpos.le] at h2; linarith
  have hU_int : IntervalIntegrable (fun z : ℝ => ‖U z‖ ^ 2) volume ((X : ℝ) / 8) (2 * (X : ℝ)) := by
    have hmeas : Measurable U := Finset.measurable_sum _ fun n _ =>
      Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
        (measurableSet_le measurable_const (measurable_id.add measurable_const))) measurable_const measurable_const
    refine (intervalIntegrable_const (c := (∑ n ∈ Finset.Icc 1 (4 * X), (ArithmeticFunction.vonMangoldt n + 1)) ^ 2)).mono_fun'
      (hmeas.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)) 2
    by_cases hc : z < (n : ℝ) ∧ (n : ℝ) ≤ z + L
    · rw [ite_eq_left hc]
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤ ArithmeticFunction.vonMangoldt n := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact (mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (one_mul _)
      have h2 : ‖(if χ = 1 then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
      linarith
    · rw [ite_eq_right hc, norm_zero]; linarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
  by_cases hL1 : L < 1
  · have hpt : ∀ z ∈ Set.Icc ((X : ℝ) / 8) (2 * (X : ℝ)), ‖U z‖ ^ 2 ≤ (3 * Real.log (X : ℝ)) ^ 2 := by
      intro z _
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have hcard : ((Finset.Icc (1 : ℕ) (4 * X)).filter (fun n : ℕ => z < (n : ℝ) ∧ (n : ℝ) ≤ z + L)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb => ?_
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have hab1 : (a : ℝ) < (b : ℝ) + 1 := by linarith
        have hab2 : (b : ℝ) < (a : ℝ) + 1 := by linarith
        have hlt1 : a < b + 1 := by exact_mod_cast hab1
        have hlt2 : b < a + 1 := by exact_mod_cast hab2
        omega
      dsimp only [U]; rw [← Finset.sum_filter]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ (Finset.Icc (1 : ℕ) (4 * X)).filter (fun n : ℕ => z < (n : ℝ) ∧ (n : ℝ) ≤ z + L),
            ‖χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ) - if χ = 1 then 1 else 0‖
          ≤ ∑ _n ∈ (Finset.Icc (1 : ℕ) (4 * X)).filter (fun n : ℕ => z < (n : ℝ) ∧ (n : ℝ) ≤ z + L), (3 * Real.log (X : ℝ)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
            have h4X : (4 * X : ℝ) ≤ (X : ℝ) ^ 2 := by nlinarith only [hXR]
            have hv : ArithmeticFunction.vonMangoldt n ≤ 2 * Real.log (X : ℝ) := by
              have h1 := ArithmeticFunction.vonMangoldt_le_log (n := n)
              have h2 : (n : ℝ) ≤ (X : ℝ) ^ 2 := (show (n : ℝ) ≤ (4 * X : ℝ) by exact_mod_cast hnI.2).trans h4X
              have h3 := Real.log_le_log (by exact_mod_cast hnI.1) h2
              rw [Real.log_pow] at h3; push_cast at h3; linarith
            refine (norm_sub_le _ _).trans ?_
            have h1 : ‖χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤ ArithmeticFunction.vonMangoldt n := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
              exact (mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (one_mul _)
            have h2 : ‖(if χ = 1 then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
            linarith
        _ = ((Finset.Icc (1 : ℕ) (4 * X)).filter (fun n : ℕ => z < (n : ℝ) ∧ (n : ℝ) ≤ z + L)).card * (3 * Real.log (X : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * (3 * Real.log (X : ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by linarith)
        _ = 3 * Real.log (X : ℝ) := one_mul _
    calc ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), ‖U z‖ ^ 2
        ≤ ∫ _z in ((X : ℝ) / 8)..(2 * (X : ℝ)), (3 * Real.log (X : ℝ)) ^ 2 :=
          intervalIntegral.integral_mono_on (by linarith) hU_int intervalIntegrable_const hpt
      _ = (2 * (X : ℝ) - (X : ℝ) / 8) * (9 * (Real.log (X : ℝ)) ^ 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ (4 * C_S + 1000) * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
          have hsq_nn : 0 ≤ (Real.log (X : ℝ)) ^ 2 := sq_nonneg _
          have h1 : (2 * (X : ℝ) - (X : ℝ) / 8) * 9 ≤ 1000 * h * (X : ℝ) := by nlinarith only [hXR, hh1]
          have h2 : (2 * (X : ℝ) - (X : ℝ) / 8) * (9 * (Real.log (X : ℝ)) ^ 2) ≤
              1000 * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by nlinarith only [h1, hsq_nn]
          have hnn : 0 ≤ h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
          nlinarith only [h2, hCS_pos, hnn]
  · push Not at hL1
    let q₀ : ℕ := χ.conductor
    have : NeZero q₀ := ⟨χ.conductor_ne_zero⟩
    let χ₀ : DirichletCharacter ℂ q₀ := χ.primitiveCharacter
    have hq₀_dvd : q₀ ∣ M := χ.conductor_dvd_level
    have hMpos : 1 ≤ M := Nat.pos_of_ne_zero (NeZero.ne M)
    have hq₀_leX : (q₀ : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Nat.le_of_dvd hMpos hq₀_dvd).trans hMX
    have hχ_one_iff : χ = 1 ↔ q₀ = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one
    have hfloor4X : ⌊4 * (X : ℝ)⌋₊ = 4 * X := by
      have : (4 * (X : ℝ)) = ((4 * X : ℕ) : ℝ) := by push_cast; ring
      rw [this, Nat.floor_natCast]
    have hprim := hCS q₀ χ₀ χ.primitiveCharacter_isPrimitive (X : ℝ) L hXR hq₀_leX hL1 (hLh.trans hhX)
    simp only [hfloor4X] at hprim
    let S_prim (z : ℝ) : ℂ :=
      ∑ n ∈ Finset.Icc 1 (4 * X),
        if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then
          (χ₀ (n : ZMod q₀) * (ArithmeticFunction.vonMangoldt n : ℂ)) else 0
    let Bad : Finset ℕ := (Finset.Icc 1 (4 * X)).filter (fun n => ¬ Nat.Coprime n M)
    let B (z : ℝ) : ℝ := ∑ n ∈ Bad, if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then ArithmeticFunction.vonMangoldt n else 0
    have hpt : ∀ z ∈ Set.Icc ((X : ℝ) / 8) (2 * (X : ℝ)),
        ‖U z‖ ^ 2 ≤ 4 * ‖S_prim z - (if q₀ = 1 then (L : ℂ) else 0)‖ ^ 2 + 4 * (B z) ^ 2 + 4 := by
      intro z hz
      have hcnt : ‖(∑ n ∈ Finset.Icc 1 (4 * X), if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then (if χ = 1 then (1 : ℂ) else 0) else 0) -
          (if q₀ = 1 then (L : ℂ) else 0)‖ ≤ 1 := by
        by_cases h1 : χ = 1
        · have hq1 : q₀ = 1 := hχ_one_iff.mp h1
          rw [ite_eq_left hq1]
          simp only [ite_eq_left h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcard_eq : ((Finset.Icc (1 : ℕ) (4 * X)).filter (fun n : ℕ => z < (n : ℝ) ∧ (n : ℝ) ≤ z + L)).card =
              ⌊z + L⌋₊ - ⌊z⌋₊ := by
            have hset : (Finset.Icc (1 : ℕ) (4 * X)).filter (fun n : ℕ => z < (n : ℝ) ∧ (n : ℝ) ≤ z + L) =
                Finset.Ioc ⌊z⌋₊ ⌊z + L⌋₊ := by
              ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
              have hz_nn : 0 ≤ z := by linarith [hz.1]
              have hzL_nn : 0 ≤ z + L := by linarith [hz.1]
              constructor
              · rintro ⟨_, hlt, hle⟩
                exact ⟨(Nat.floor_lt hz_nn).mpr hlt, (Nat.le_floor_iff hzL_nn).mpr hle⟩
              · rintro ⟨h1', h2'⟩
                have hlt : z < (n : ℝ) := (Nat.floor_lt hz_nn).mp h1'
                have hle : (n : ℝ) ≤ z + L := (Nat.le_floor_iff hzL_nn).mp h2'
                have hn1 : 1 ≤ n := by omega
                have hn4 : (n : ℝ) ≤ ((4 * X : ℕ) : ℝ) := by push_cast; linarith [hz.2]
                exact ⟨⟨hn1, by exact_mod_cast hn4⟩, hlt, hle⟩
            rw [hset, Nat.card_Ioc]
          rw [hcard_eq]
          have hfl_le : ⌊z⌋₊ ≤ ⌊z + L⌋₊ := Nat.floor_mono (by linarith)
          have hcast : ((⌊z + L⌋₊ - ⌊z⌋₊ : ℕ) : ℂ) - (L : ℂ) = (((⌊z + L⌋₊ : ℝ) - (⌊z⌋₊ : ℝ) - L : ℝ) : ℂ) := by
            rw [Nat.cast_sub hfl_le]; push_cast; ring
          rw [hcast, Complex.norm_real, Real.norm_eq_abs]
          have h1a : (⌊z⌋₊ : ℝ) ≤ z := Nat.floor_le (by linarith [hz.1])
          have h1b : z < (⌊z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one z
          have h2a : (⌊z + L⌋₊ : ℝ) ≤ z + L := Nat.floor_le (by linarith [hz.1])
          have h2b : z + L < (⌊z + L⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (z + L)
          rw [abs_le]; constructor <;> linarith
        · have hqne : q₀ ≠ 1 := fun hq1 => h1 (hχ_one_iff.mpr hq1)
          simp [ite_eq_right h1, ite_eq_right hqne]
      have hdiff_eu : ‖(∑ n ∈ Finset.Icc 1 (4 * X),
            if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then
              (χ (n : ZMod M) - χ₀ (n : ZMod q₀)) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0)‖ ≤ B z := by
        refine (norm_sum_le _ _).trans ?_
        have hsub :
            (∑ n ∈ Finset.Icc 1 (4 * X),
              ‖if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then
                (χ (n : ZMod M) - χ₀ (n : ZMod q₀)) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0‖) =
            ∑ n ∈ Bad,
              ‖if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then
                (χ (n : ZMod M) - χ₀ (n : ZMod q₀)) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0‖ := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnb => ?_
          have hcop : Nat.Coprime n M := by
            by_contra hnc; exact hnb (Finset.mem_filter.mpr ⟨hn, hnc⟩)
          have hcopZ : IsCoprime (n : ℤ) (M : ℤ) := by exact_mod_cast hcop.isCoprime
          have heq := DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ hcopZ
          simp only [Int.cast_natCast] at heq
          dsimp only [χ₀]; rw [heq, sub_self, zero_mul]; split_ifs <;> simp
        rw [hsub]
        refine Finset.sum_le_sum fun n hn => ?_
        have hncop : ¬ Nat.Coprime n M := (Finset.mem_filter.mp hn).2
        have hχ0 : χ (n : ZMod M) = 0 := by
          apply MulChar.map_nonunit
          intro hu
          exact hncop ((ZMod.isUnit_iff_coprime n M).mp hu)
        rw [hχ0, zero_sub]
        split_ifs
        · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact (mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ₀ _) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (one_mul _)
        · rw [norm_zero]
      have hdecomp : U z =
          (S_prim z - (if q₀ = 1 then (L : ℂ) else 0)) +
          (∑ n ∈ Finset.Icc 1 (4 * X),
            if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then
              (χ (n : ZMod M) - χ₀ (n : ZMod q₀)) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0) -
          ((∑ n ∈ Finset.Icc 1 (4 * X), if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then (if χ = 1 then (1 : ℂ) else 0) else 0) -
            (if q₀ = 1 then (L : ℂ) else 0)) := by
        dsimp only [U, S_prim]
        have hcancel : ∀ a b c d : ℂ, (a - c) + b - (d - c) = a + b - d := fun a b c d => by ring
        rw [hcancel, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        split_ifs <;> ring
      have htri : ‖U z‖ ≤ ‖S_prim z - (if q₀ = 1 then (L : ℂ) else 0)‖ + B z + 1 := by
        rw [hdecomp]
        have h1 := norm_sub_le
          ((S_prim z - (if q₀ = 1 then (L : ℂ) else 0)) +
            ∑ n ∈ Finset.Icc 1 (4 * X),
              if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then
                (χ (n : ZMod M) - χ₀ (n : ZMod q₀)) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0)
          ((∑ n ∈ Finset.Icc 1 (4 * X), if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then (if χ = 1 then (1 : ℂ) else 0) else 0) -
            (if q₀ = 1 then (L : ℂ) else 0))
        have h2 := norm_add_le
          (S_prim z - (if q₀ = 1 then (L : ℂ) else 0))
          (∑ n ∈ Finset.Icc 1 (4 * X),
            if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then
              (χ (n : ZMod M) - χ₀ (n : ZMod q₀)) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0)
        linarith only [h1, h2, hdiff_eu, hcnt]
      have h3sq : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 4 * a ^ 2 + 4 * b ^ 2 + 4 * c ^ 2 := fun a b c => by
        nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c),
          sq_nonneg a, sq_nonneg b, sq_nonneg c]
      calc ‖U z‖ ^ 2 ≤ (‖S_prim z - (if q₀ = 1 then (L : ℂ) else 0)‖ + B z + 1) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ 4 * ‖S_prim z - (if q₀ = 1 then (L : ℂ) else 0)‖ ^ 2 + 4 * (B z) ^ 2 + 4 * 1 ^ 2 := h3sq _ _ _
        _ = _ := by ring
    -- Bound ∫ B(z)^2 dz ≤ L * (∑_{n ∈ Bad} Λ n)^2 ≤ 16 L (log X)^4 ≤ 64 h X (log X)^2!
    have hB_int : IntervalIntegrable (fun z : ℝ => (B z) ^ 2) volume ((X : ℝ) / 8) (2 * (X : ℝ)) := by
      have hmeas : Measurable B := Finset.measurable_sum _ fun n _ =>
        Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
          (measurableSet_le measurable_const (measurable_id.add measurable_const))) measurable_const measurable_const
      refine (intervalIntegrable_const (c := (∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n) ^ 2)).mono_fun'
        (hmeas.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hBnn : 0 ≤ B z := Finset.sum_nonneg fun n _ => by split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]
      exact pow_le_pow_left₀ hBnn (Finset.sum_le_sum fun n _ => by split_ifs <;> [exact le_rfl; exact ArithmeticFunction.vonMangoldt_nonneg]) 2
    have hB_L2 : ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), (B z) ^ 2 ≤ 64 * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
      have hexpB : ∀ z : ℝ, (B z) ^ 2 ≤
          (∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n) * B z := fun z => by
        have hBnn : 0 ≤ B z := Finset.sum_nonneg fun n _ => by split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]
        have hBle : B z ≤ ∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n :=
          Finset.sum_le_sum fun n _ => by split_ifs <;> [exact le_rfl; exact ArithmeticFunction.vonMangoldt_nonneg]
        nlinarith only [hBnn, hBle]
      have hB1_int : ∀ n ∈ Bad, IntervalIntegrable
          (fun z : ℝ => if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then ArithmeticFunction.vonMangoldt n else 0)
          volume ((X : ℝ) / 8) (2 * (X : ℝ)) := fun n _ => by
        have hmeas : Measurable (fun z : ℝ => if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then ArithmeticFunction.vonMangoldt n else 0) :=
          Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
            (measurableSet_le measurable_const (measurable_id.add measurable_const))) measurable_const measurable_const
        refine (intervalIntegrable_const (c := ArithmeticFunction.vonMangoldt n)).mono_fun' hmeas.aestronglyMeasurable
          (Filter.Eventually.of_forall fun z => ?_)
        dsimp only
        split_ifs
        · rw [Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        · rw [norm_zero]; exact ArithmeticFunction.vonMangoldt_nonneg
      have hB_int1 : IntervalIntegrable B volume ((X : ℝ) / 8) (2 * (X : ℝ)) :=
        intervalIntegrable_sum_finset Bad _ _ _ hB1_int
      have hB_L1 : ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), B z ≤ L * ∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n := by
        dsimp only [B]
        rw [intervalIntegral_sum_finset Bad _ _ _ hB1_int, Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ => ?_
        rw [intervalIntegral.integral_of_le (by linarith)]
        have hind : ∀ z : ℝ, (if z < (n : ℝ) ∧ (n : ℝ) ≤ z + L then ArithmeticFunction.vonMangoldt n else 0) =
            (Set.Ico ((n : ℝ) - L) (n : ℝ)).indicator (fun _ => ArithmeticFunction.vonMangoldt n) z := fun z => by
          by_cases hc : z < (n : ℝ) ∧ (n : ℝ) ≤ z + L
          · rw [ite_eq_left hc, Set.indicator_of_mem (s := Set.Ico ((n : ℝ) - L) (n : ℝ)) ⟨by linarith [hc.2], hc.1⟩]
          · rw [ite_eq_right hc, Set.indicator_of_notMem (s := Set.Ico ((n : ℝ) - L) (n : ℝ)) (fun hx => hc ⟨hx.2, by linarith [hx.1]⟩)]
        simp_rw [hind]
        calc ∫ z in Set.Ioc ((X : ℝ) / 8) (2 * (X : ℝ)), (Set.Ico ((n : ℝ) - L) (n : ℝ)).indicator (fun _ => ArithmeticFunction.vonMangoldt n) z
            ≤ ∫ z in Set.Ico ((n : ℝ) - L) (n : ℝ), ArithmeticFunction.vonMangoldt n := by
              rw [MeasureTheory.setIntegral_indicator measurableSet_Ico]
              exact MeasureTheory.setIntegral_mono_set
                (integrableOn_const (by simp [Real.volume_Ico]))
                (Filter.Eventually.of_forall fun _ => ArithmeticFunction.vonMangoldt_nonneg)
                (Filter.Eventually.of_forall fun _ hx => hx.2)
          _ = L * ArithmeticFunction.vonMangoldt n := by
              rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ico,
                ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
      have heu := euler_loss_sum_le (by omega : 100 ≤ X) hMpos hMX
      have hBad_nn : 0 ≤ ∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n :=
        Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
      calc ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), (B z) ^ 2
          ≤ ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), (∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n) * B z :=
            intervalIntegral.integral_mono_on (by linarith) hB_int (hB_int1.const_mul _) fun z _ => hexpB z
        _ = (∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n) * ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), B z :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n) * (L * ∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n) :=
            mul_le_mul_of_nonneg_left hB_L1 hBad_nn
        _ = L * (∑ n ∈ Bad, ArithmeticFunction.vonMangoldt n) ^ 2 := by ring
        _ ≤ h * (4 * (Real.log (X : ℝ)) ^ 2) ^ 2 :=
            mul_le_mul hLh (pow_le_pow_left₀ hBad_nn heu 2) (sq_nonneg _) (by linarith)
        _ = 16 * h * (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ 2 := by ring
        _ ≤ 16 * h * (4 * (X : ℝ)) * (Real.log (X : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_sq_le (by positivity)) (sq_nonneg _)
        _ = 64 * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring
    have hSp_int : IntervalIntegrable (fun z : ℝ => ‖S_prim z - (if q₀ = 1 then (L : ℂ) else 0)‖ ^ 2)
        volume ((X : ℝ) / 8) (2 * (X : ℝ)) := by
      have hmeas : Measurable S_prim := Finset.measurable_sum _ fun n _ =>
        Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
          (measurableSet_le measurable_const (measurable_id.add measurable_const))) measurable_const measurable_const
      refine (intervalIntegrable_const (c := ((∑ n ∈ Finset.Icc 1 (4 * X), ArithmeticFunction.vonMangoldt n) + L) ^ 2)).mono_fun'
        ((hmeas.sub measurable_const).norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
      have h1 : ‖S_prim z‖ ≤ ∑ n ∈ Finset.Icc 1 (4 * X), ArithmeticFunction.vonMangoldt n :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by
          split_ifs
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact (mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ₀ _) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (one_mul _)
          · rw [norm_zero]; exact ArithmeticFunction.vonMangoldt_nonneg)
      have h2 : ‖if q₀ = 1 then (L : ℂ) else 0‖ ≤ L := by split_ifs <;> [rw [Complex.norm_real, Real.norm_of_nonneg hL0]; simp [hL0]]
      linarith
    have hmono := intervalIntegral.integral_mono_on (by linarith : (X : ℝ) / 8 ≤ 2 * (X : ℝ)) hU_int
      (((hSp_int.const_mul 4).add (hB_int.const_mul 4)).add intervalIntegrable_const) hpt
    rw [intervalIntegral.integral_add ((hSp_int.const_mul 4).add (hB_int.const_mul 4)) intervalIntegrable_const,
      intervalIntegral.integral_add (hSp_int.const_mul 4) (hB_int.const_mul 4),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hprim_h : ∫ z in ((X : ℝ) / 8)..(2 * (X : ℝ)), ‖S_prim z - (if q₀ = 1 then (L : ℂ) else 0)‖ ^ 2 ≤
        C_S * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 :=
      hprim.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLh hCS_pos.le) hXpos.le) (sq_nonneg _))
    have h4_bd : (2 * (X : ℝ) - (X : ℝ) / 8) * 4 ≤ 10 * h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
      have hsq : 1 ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hlogX_ge4]
      have h1 : 1 ≤ h * (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hh1, hsq]
      nlinarith only [h1, hXpos]
    have hnn_tot : 0 ≤ h * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
    linarith only [hmono, hprim_h, hB_L2, h4_bd, hnn_tot]

end LinnikK3Outside.SteppedVariance
