import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common

open Finset BigOperators

namespace FouvryRadziwill

noncomputable def tau (n : ℕ) : ℝ :=
  (n.divisors.card : ℝ)

lemma tau_nonneg (n : ℕ) : 0 ≤ tau n :=
  Nat.cast_nonneg _

lemma tau_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ tau n := by
  unfold tau
  have h1 : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
  have hcard : 1 ≤ n.divisors.card := Finset.card_pos.mpr ⟨1, h1⟩
  exact_mod_cast hcard

lemma tau_mul_le (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : tau (a * b) ≤ tau a * tau b := by
  unfold tau
  have hsub : (a * b).divisors ⊆
      (a.divisors ×ˢ b.divisors).image (fun p : ℕ × ℕ => p.1 * p.2) := by
    intro d hd
    obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
    obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := Nat.dvd_mul.mp hdvd
    exact Finset.mem_image.mpr ⟨(d₁, d₂),
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd₁, by omega⟩,
        Nat.mem_divisors.mpr ⟨hd₂, by omega⟩⟩, rfl⟩
  have hcard : (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
    calc
      (a * b).divisors.card
        ≤ ((a.divisors ×ˢ b.divisors).image (fun p : ℕ × ℕ => p.1 * p.2)).card :=
          Finset.card_le_card hsub
      _ ≤ (a.divisors ×ˢ b.divisors).card := Finset.card_image_le
      _ = a.divisors.card * b.divisors.card := Finset.card_product _ _
  exact_mod_cast hcard

lemma two_pow_card_primeFactors_le_tau {n : ℕ} (hn : 1 ≤ n) :
    ((2 : ℝ) ^ n.primeFactors.card) ≤ tau n := by
  unfold tau
  have hn0 : n ≠ 0 := by omega
  have hnat : 2 ^ n.primeFactors.card ≤ n.divisors.card := by
    rw [Nat.card_divisors hn0]
    calc
      2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
        refine Finset.prod_le_prod fun p hp => ?_
        have hpos : 1 ≤ n.factorization p := Nat.Prime.factorization_pos_of_dvd
          (Nat.prime_of_mem_primeFactors hp) hn0 (Nat.dvd_of_mem_primeFactors hp)
        omega
  exact_mod_cast hnat

noncomputable def dyadic2 (X : ℝ) : Finset ℕ :=
  Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊

lemma dyadic2_eq_dyadic (X : ℝ) : dyadic2 X = BettinChandee.dyadic (2 * X) := by
  unfold dyadic2 BettinChandee.dyadic
  have h : 2 * X / 2 = X := by ring
  rw [h]

lemma dyadic2_pos {X : ℝ} (hX : 1 ≤ X) {n : ℕ} (hn : n ∈ dyadic2 X) : 1 ≤ n := by
  have _ : 0 ≤ X := by linarith
  rw [dyadic2_eq_dyadic] at hn
  exact BettinChandee.dyadic_pos hn

lemma dyadic2_gt {X : ℝ} (hX : 0 ≤ X) {n : ℕ} (hn : n ∈ dyadic2 X) : X < (n : ℝ) := by
  have _ : 0 ≤ 2 * X := by linarith
  rw [dyadic2_eq_dyadic] at hn
  have h := BettinChandee.dyadic_gt_half hn
  linarith

lemma dyadic2_le {X : ℝ} (hX : 0 ≤ X) {n : ℕ} (hn : n ∈ dyadic2 X) : (n : ℝ) ≤ 2 * X := by
  rw [dyadic2_eq_dyadic] at hn
  exact BettinChandee.dyadic_le (by linarith) hn

lemma dyadic2_card_le {X : ℝ} (hX : 0 ≤ X) : ((dyadic2 X).card : ℝ) ≤ 2 * X := by
  rw [dyadic2_eq_dyadic]
  exact BettinChandee.dyadic_card_le (by linarith)

lemma dyadic2_subset_Icc {X : ℝ} (hX : 1 ≤ X) : dyadic2 X ⊆ Finset.Icc 1 ⌊2 * X⌋₊ := by
  intro n hn
  exact Finset.mem_Icc.mpr ⟨dyadic2_pos hX hn, (Finset.mem_Ioc.mp hn).2⟩

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → ℝ)
    (hf : ∀ i ∈ s, ∀ x ∈ t i, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hun := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x :=
      Finset.sum_nonneg fun x hx =>
        hf a (Finset.mem_insert_self a s) x (Finset.mem_inter.mp hx).1
    have hih := ih (fun i hi x hx => hf i (Finset.mem_insert_of_mem hi) x hx)
    linarith

private lemma sum_tau_pow_div_of_sum_tau_pow (r : ℕ) {A : ℝ} (hA : 0 < A)
    (hsum : ∀ Y : ℝ, 1 ≤ Y →
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, tau n ^ r ≤ A * Y * (Real.log (2 * Y)) ^ (2 ^ r - 1)) :
    ∀ Y : ℝ, 1 ≤ Y →
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, tau n ^ r / (n : ℝ) ≤
        (A * (2 : ℝ) ^ (2 ^ r) / Real.log 2) * (Real.log (2 * Y)) ^ (2 ^ r) := by
  intro Y hY
  set M : ℕ := ⌊Y⌋₊
  have hM1 : 1 ≤ M := Nat.le_floor (by norm_cast)
  set K : ℕ := Nat.log 2 M
  have h2r_pos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2Y_nn : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have hcov : Finset.Icc 1 M ⊆
      (Finset.range (K + 1)).biUnion (fun k => Finset.Ico (2 ^ k) (2 ^ (k + 1))) := by
    intro n hn
    obtain ⟨hn1, hnM⟩ := Finset.mem_Icc.mp hn
    refine Finset.mem_biUnion.mpr ⟨Nat.log 2 n, ?_, ?_⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hnM))
    · exact Finset.mem_Ico.mpr
        ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) n⟩
  have hblock : ∀ k ∈ Finset.range (K + 1),
      ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), tau n ^ r / (n : ℝ) ≤
        A * (2 : ℝ) ^ (2 ^ r) * (Real.log (2 * Y)) ^ (2 ^ r - 1) := by
    intro k hk
    have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h2k_le_M : 2 ^ k ≤ M :=
      (Nat.pow_le_pow_right (by norm_num) hkK).trans (Nat.pow_log_le_self 2 (by omega))
    have h2k_le_Y : (2 : ℝ) ^ k ≤ Y := by
      have h1 : ((2 ^ k : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h2k_le_M
      have h2 : (M : ℝ) ≤ Y := Nat.floor_le (by linarith)
      push_cast at h1
      linarith
    have hstep1 : ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), tau n ^ r / (n : ℝ) ≤
        (∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), tau n ^ r) / (2 : ℝ) ^ k := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun n hn => ?_
      have hn_lo : 2 ^ k ≤ n := (Finset.mem_Ico.mp hn).1
      have hn_loR : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hn_lo
      exact div_le_div_of_nonneg_left (pow_nonneg (tau_nonneg n) r) (by positivity) hn_loR
    have hsub_k : Finset.Ico (2 ^ k) (2 ^ (k + 1)) ⊆ Finset.Icc 1 ⌊(2 : ℝ) ^ (k + 1)⌋₊ := by
      intro n hn
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hn
      have hfl : ⌊(2 : ℝ) ^ (k + 1)⌋₊ = 2 ^ (k + 1) := by
        have hcast : (2 : ℝ) ^ (k + 1) = ((2 ^ (k + 1) : ℕ) : ℝ) := by norm_cast
        rw [hcast, Nat.floor_natCast]
      rw [hfl]
      exact Finset.mem_Icc.mpr ⟨(Nat.one_le_pow k 2 (by norm_num)).trans hlo, by omega⟩
    have hstep2 : ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), tau n ^ r ≤
        A * (2 : ℝ) ^ (k + 1) * (Real.log (2 * (2 : ℝ) ^ (k + 1))) ^ (2 ^ r - 1) := by
      calc
        ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), tau n ^ r
          ≤ ∑ n ∈ Finset.Icc 1 ⌊(2 : ℝ) ^ (k + 1)⌋₊, tau n ^ r :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_k fun _ _ _ => pow_nonneg (tau_nonneg _) r
        _ ≤ A * (2 : ℝ) ^ (k + 1) * (Real.log (2 * (2 : ℝ) ^ (k + 1))) ^ (2 ^ r - 1) :=
            hsum ((2 : ℝ) ^ (k + 1)) (by
              have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by norm_num)
              exact_mod_cast this)
    have hlog_le : Real.log (2 * (2 : ℝ) ^ (k + 1)) ≤ 2 * Real.log (2 * Y) := by
      have harg : 2 * (2 : ℝ) ^ (k + 1) ≤ (2 * Y) ^ 2 := by
        have hpow : 2 * (2 : ℝ) ^ (k + 1) = 4 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
        rw [hpow]
        nlinarith
      have h1 := Real.log_le_log (by positivity) harg
      rw [Real.log_pow] at h1
      simpa using h1
    have hlog_nn : 0 ≤ Real.log (2 * (2 : ℝ) ^ (k + 1)) := by
      refine Real.log_nonneg ?_
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
        have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by norm_num)
        exact_mod_cast h1
      linarith
    have hlog_pow : (Real.log (2 * (2 : ℝ) ^ (k + 1))) ^ (2 ^ r - 1) ≤
        (2 : ℝ) ^ (2 ^ r - 1) * (Real.log (2 * Y)) ^ (2 ^ r - 1) := by
      calc
        (Real.log (2 * (2 : ℝ) ^ (k + 1))) ^ (2 ^ r - 1)
          ≤ (2 * Real.log (2 * Y)) ^ (2 ^ r - 1) := pow_le_pow_left₀ hlog_nn hlog_le _
        _ = (2 : ℝ) ^ (2 ^ r - 1) * (Real.log (2 * Y)) ^ (2 ^ r - 1) := mul_pow _ _ _
    have h2pow_eq : 2 * (2 : ℝ) ^ (2 ^ r - 1) = (2 : ℝ) ^ (2 ^ r) := by
      have heq : 2 ^ r = (2 ^ r - 1) + 1 := by omega
      conv_rhs => rw [heq, pow_succ']
    calc
      ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), tau n ^ r / (n : ℝ)
        ≤ (∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), tau n ^ r) / (2 : ℝ) ^ k := hstep1
      _ ≤ (A * (2 : ℝ) ^ (k + 1) * (Real.log (2 * (2 : ℝ) ^ (k + 1))) ^ (2 ^ r - 1)) /
            (2 : ℝ) ^ k := div_le_div_of_nonneg_right hstep2 (by positivity)
      _ = 2 * A * (Real.log (2 * (2 : ℝ) ^ (k + 1))) ^ (2 ^ r - 1) := by
            rw [pow_succ]; field_simp
      _ ≤ 2 * A * ((2 : ℝ) ^ (2 ^ r - 1) * (Real.log (2 * Y)) ^ (2 ^ r - 1)) :=
            mul_le_mul_of_nonneg_left hlog_pow (by positivity)
      _ = A * (2 * (2 : ℝ) ^ (2 ^ r - 1)) * (Real.log (2 * Y)) ^ (2 ^ r - 1) := by ring
      _ = A * (2 : ℝ) ^ (2 ^ r) * (Real.log (2 * Y)) ^ (2 ^ r - 1) := by rw [h2pow_eq]
  have hK_le : ((K + 1 : ℕ) : ℝ) ≤ Real.log (2 * Y) / Real.log 2 := by
    have h2K : 2 ^ K ≤ M := Nat.pow_log_le_self 2 (by omega)
    have h2K1 : (2 : ℝ) ^ (K + 1) ≤ 2 * Y := by
      have h1 : ((2 ^ K : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h2K
      have h2 : (M : ℝ) ≤ Y := Nat.floor_le (by linarith)
      push_cast at h1
      rw [pow_succ]
      linarith
    have hlog := Real.log_le_log (by positivity) h2K1
    rw [Real.log_pow] at hlog
    exact (le_div_iff₀ hlog2_pos).mpr (by exact_mod_cast hlog)
  have hlog_combine : Real.log (2 * Y) * (Real.log (2 * Y)) ^ (2 ^ r - 1) =
      (Real.log (2 * Y)) ^ (2 ^ r) := by
    have heq : 2 ^ r = (2 ^ r - 1) + 1 := by omega
    conv_rhs => rw [heq, pow_succ']
  calc
    ∑ n ∈ Finset.Icc 1 M, tau n ^ r / (n : ℝ)
      ≤ ∑ n ∈ (Finset.range (K + 1)).biUnion (fun k => Finset.Ico (2 ^ k) (2 ^ (k + 1))),
          tau n ^ r / (n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ =>
          div_nonneg (pow_nonneg (tau_nonneg _) r) (Nat.cast_nonneg _)
    _ ≤ ∑ k ∈ Finset.range (K + 1),
          ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), tau n ^ r / (n : ℝ) :=
        sum_biUnion_le_of_nonneg _ _ _ fun _ _ _ _ =>
          div_nonneg (pow_nonneg (tau_nonneg _) r) (Nat.cast_nonneg _)
    _ ≤ ∑ _k ∈ Finset.range (K + 1),
          (A * (2 : ℝ) ^ (2 ^ r) * (Real.log (2 * Y)) ^ (2 ^ r - 1)) :=
        Finset.sum_le_sum hblock
    _ = ((K + 1 : ℕ) : ℝ) * (A * (2 : ℝ) ^ (2 ^ r) * (Real.log (2 * Y)) ^ (2 ^ r - 1)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (Real.log (2 * Y) / Real.log 2) *
          (A * (2 : ℝ) ^ (2 ^ r) * (Real.log (2 * Y)) ^ (2 ^ r - 1)) :=
        mul_le_mul_of_nonneg_right hK_le (by positivity)
    _ = (A * (2 : ℝ) ^ (2 ^ r) / Real.log 2) *
          (Real.log (2 * Y) * (Real.log (2 * Y)) ^ (2 ^ r - 1)) := by ring
    _ = (A * (2 : ℝ) ^ (2 ^ r) / Real.log 2) * (Real.log (2 * Y)) ^ (2 ^ r) := by
        rw [hlog_combine]

private lemma sum_tau_pow_succ_split (r : ℕ) {Y : ℝ} (hY : 1 ≤ Y) :
    ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, tau n ^ (r + 1) ≤
      ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, tau d ^ r * ∑ m ∈ Finset.Icc 1 ⌊Y / (d : ℝ)⌋₊, tau m ^ r := by
  have hstep1 : ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, tau n ^ (r + 1) =
      ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊,
        ∑ n ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun n => d ∣ n), tau n ^ r := by
    calc
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, tau n ^ (r + 1)
        = ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, ∑ d ∈ n.divisors, tau n ^ r := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [pow_succ', tau, ← nsmul_eq_mul, ← Finset.sum_const]
      _ = ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
            ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, if d ∣ n then tau n ^ r else 0 := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hdiv : n.divisors = (Finset.Icc 1 ⌊Y⌋₊).filter (fun d => d ∣ n) := by
            ext d
            simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
            have hn1 := (Finset.mem_Icc.mp hn).1
            have hnY := (Finset.mem_Icc.mp hn).2
            constructor
            · rintro ⟨hdn, hn0⟩
              exact ⟨⟨Nat.pos_of_dvd_of_pos hdn (by omega),
                (Nat.le_of_dvd (by omega) hdn).trans hnY⟩, hdn⟩
            · rintro ⟨_, hdn⟩
              exact ⟨hdn, by omega⟩
          rw [hdiv, Finset.sum_filter]
      _ = ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊,
            ∑ n ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun n => d ∣ n), tau n ^ r := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_filter]
  rw [hstep1]
  refine Finset.sum_le_sum fun d hd => ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hsub : (Finset.Icc 1 ⌊Y⌋₊).filter (fun n => d ∣ n) ⊆
      (Finset.Icc 1 ⌊Y / (d : ℝ)⌋₊).image (fun m => d * m) := by
    intro n hn
    obtain ⟨hnI, hdn⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnY⟩ := Finset.mem_Icc.mp hnI
    obtain ⟨m, rfl⟩ := hdn
    refine Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra hm0
      push Not at hm0
      interval_cases m
      simp at hn1
    · have hdmY : (d : ℝ) * (m : ℝ) ≤ Y := by
        have h1 : ((d * m : ℕ) : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by exact_mod_cast hnY
        push_cast at h1
        exact h1.trans (Nat.floor_le (by linarith))
      have hm_le : (m : ℝ) ≤ Y / (d : ℝ) := (le_div_iff₀ hd_pos).mpr (by linarith)
      exact (Nat.le_floor_iff (by positivity)).mpr hm_le
  calc
    ∑ n ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun n => d ∣ n), tau n ^ r
      ≤ ∑ n ∈ (Finset.Icc 1 ⌊Y / (d : ℝ)⌋₊).image (fun m => d * m), tau n ^ r :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg (tau_nonneg _) r
    _ ≤ ∑ m ∈ Finset.Icc 1 ⌊Y / (d : ℝ)⌋₊, tau (d * m) ^ r :=
        Finset.sum_image_le_of_nonneg fun _ _ => pow_nonneg (tau_nonneg _) r
    _ ≤ ∑ m ∈ Finset.Icc 1 ⌊Y / (d : ℝ)⌋₊, tau d ^ r * tau m ^ r := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        rw [← mul_pow]
        exact pow_le_pow_left₀ (tau_nonneg _) (tau_mul_le d m hd1 hm1) r
    _ = tau d ^ r * ∑ m ∈ Finset.Icc 1 ⌊Y / (d : ℝ)⌋₊, tau m ^ r := by
        rw [Finset.mul_sum]

private lemma sum_tau_pow_le_sharp (r : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ Y : ℝ, 1 ≤ Y →
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, tau n ^ r ≤ A * Y * (Real.log (2 * Y)) ^ (2 ^ r - 1) := by
  induction r with
  | zero =>
    refine ⟨1, by norm_num, fun Y hY => ?_⟩
    simp only [pow_zero, Nat.sub_self, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_one, one_mul]
    exact Nat.floor_le (by linarith)
  | succ r ih =>
    obtain ⟨A, hA, hA_bound⟩ := ih
    have hB_bound := sum_tau_pow_div_of_sum_tau_pow r hA hA_bound
    set B : ℝ := A * (2 : ℝ) ^ (2 ^ r) / Real.log 2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hB : 0 < B := by positivity
    refine ⟨A * B, mul_pos hA hB, fun Y hY => ?_⟩
    have hlog2Y_nn : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
    have hinner : ∀ d ∈ Finset.Icc 1 ⌊Y⌋₊,
        tau d ^ r * ∑ m ∈ Finset.Icc 1 ⌊Y / (d : ℝ)⌋₊, tau m ^ r ≤
          (A * Y * (Real.log (2 * Y)) ^ (2 ^ r - 1)) * (tau d ^ r / (d : ℝ)) := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdY_nat : d ≤ ⌊Y⌋₊ := (Finset.mem_Icc.mp hd).2
      have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hdY : (d : ℝ) ≤ Y := (Nat.le_floor_iff (by linarith)).mp hdY_nat
      have hYd1 : 1 ≤ Y / (d : ℝ) := (one_le_div (by linarith)).mpr hdY
      have hlog_le : Real.log (2 * (Y / (d : ℝ))) ≤ Real.log (2 * Y) := by
        refine Real.log_le_log (by positivity) ?_
        have h1 : Y / (d : ℝ) ≤ Y := div_le_self (by linarith) hd1R
        linarith
      have hlog_nn : 0 ≤ Real.log (2 * (Y / (d : ℝ))) := Real.log_nonneg (by linarith)
      have hsub := hA_bound (Y / (d : ℝ)) hYd1
      have hsub2 : ∑ m ∈ Finset.Icc 1 ⌊Y / (d : ℝ)⌋₊, tau m ^ r ≤
          A * (Y / (d : ℝ)) * (Real.log (2 * Y)) ^ (2 ^ r - 1) :=
        hsub.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hlog_nn hlog_le _) (by positivity))
      calc
        tau d ^ r * ∑ m ∈ Finset.Icc 1 ⌊Y / (d : ℝ)⌋₊, tau m ^ r
          ≤ tau d ^ r * (A * (Y / (d : ℝ)) * (Real.log (2 * Y)) ^ (2 ^ r - 1)) :=
            mul_le_mul_of_nonneg_left hsub2 (pow_nonneg (tau_nonneg d) r)
        _ = (A * Y * (Real.log (2 * Y)) ^ (2 ^ r - 1)) * (tau d ^ r / (d : ℝ)) := by ring
    have hexp : (2 ^ r - 1) + 2 ^ r = 2 ^ (r + 1) - 1 := by
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
      rw [pow_succ]
      omega
    calc
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, tau n ^ (r + 1)
        ≤ ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, tau d ^ r * ∑ m ∈ Finset.Icc 1 ⌊Y / (d : ℝ)⌋₊, tau m ^ r :=
          sum_tau_pow_succ_split r hY
      _ ≤ ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊,
            (A * Y * (Real.log (2 * Y)) ^ (2 ^ r - 1)) * (tau d ^ r / (d : ℝ)) :=
          Finset.sum_le_sum hinner
      _ = (A * Y * (Real.log (2 * Y)) ^ (2 ^ r - 1)) *
            ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, tau d ^ r / (d : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (A * Y * (Real.log (2 * Y)) ^ (2 ^ r - 1)) * (B * (Real.log (2 * Y)) ^ (2 ^ r)) :=
          mul_le_mul_of_nonneg_left (hB_bound Y hY) (by positivity)
      _ = A * B * Y * ((Real.log (2 * Y)) ^ (2 ^ r - 1) * (Real.log (2 * Y)) ^ (2 ^ r)) := by ring
      _ = A * B * Y * (Real.log (2 * Y)) ^ (2 ^ (r + 1) - 1) := by rw [← pow_add, hexp]

theorem sum_tau_pow_le (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, tau n ^ r ≤ C * Y * (Real.log (2 * Y)) ^ (2 ^ r) := by
  obtain ⟨A, hA, hA_bound⟩ := sum_tau_pow_le_sharp r
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨A / Real.log 2, div_pos hA hlog2_pos, fun Y hY => ?_⟩
  have hlog_ge : Real.log 2 ≤ Real.log (2 * Y) := Real.log_le_log (by norm_num) (by linarith)
  have hone_le : 1 ≤ Real.log (2 * Y) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog_ge
  have h2r : 2 ^ r = (2 ^ r - 1) + 1 := by
    have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
    omega
  have hlog_nn : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  calc
    ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, tau n ^ r
      ≤ A * Y * (Real.log (2 * Y)) ^ (2 ^ r - 1) := hA_bound Y hY
    _ = A * Y * (Real.log (2 * Y)) ^ (2 ^ r - 1) * 1 := (mul_one _).symm
    _ ≤ A * Y * (Real.log (2 * Y)) ^ (2 ^ r - 1) * (Real.log (2 * Y) / Real.log 2) :=
        mul_le_mul_of_nonneg_left hone_le (by positivity)
    _ = (A / Real.log 2) * Y * ((Real.log (2 * Y)) ^ (2 ^ r - 1) * Real.log (2 * Y)) := by ring
    _ = (A / Real.log 2) * Y * (Real.log (2 * Y)) ^ (2 ^ r) := by
        conv_rhs => rw [h2r, pow_succ]

theorem sum_tau_pow_div_le (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, tau n ^ r / (n : ℝ) ≤
        C * (Real.log (2 * Y)) ^ (2 ^ r + 1) := by
  obtain ⟨A, hA, hA_bound⟩ := sum_tau_pow_le_sharp r
  have hB_bound := sum_tau_pow_div_of_sum_tau_pow r hA hA_bound
  set B : ℝ := A * (2 : ℝ) ^ (2 ^ r) / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : 0 < B := by positivity
  refine ⟨B / Real.log 2, div_pos hB hlog2_pos, fun Y hY => ?_⟩
  have hlog_ge : Real.log 2 ≤ Real.log (2 * Y) := Real.log_le_log (by norm_num) (by linarith)
  have hone_le : 1 ≤ Real.log (2 * Y) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog_ge
  have hlog_nn : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  calc
    ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, tau n ^ r / (n : ℝ)
      ≤ B * (Real.log (2 * Y)) ^ (2 ^ r) := hB_bound Y hY
    _ = B * (Real.log (2 * Y)) ^ (2 ^ r) * 1 := (mul_one _).symm
    _ ≤ B * (Real.log (2 * Y)) ^ (2 ^ r) * (Real.log (2 * Y) / Real.log 2) :=
        mul_le_mul_of_nonneg_left hone_le (by positivity)
    _ = (B / Real.log 2) * ((Real.log (2 * Y)) ^ (2 ^ r) * Real.log (2 * Y)) := by ring
    _ = (B / Real.log 2) * (Real.log (2 * Y)) ^ (2 ^ r + 1) := by rw [pow_succ]

theorem sum_tau_pow_div_sq_tail (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ D N : ℝ, 1 ≤ D → D ≤ N →
      ∑ d ∈ (Finset.Icc 1 ⌊N⌋₊).filter (fun d : ℕ => D < (d : ℝ)), tau d ^ r / ((d : ℝ) ^ 2) ≤
        C * (Real.log (2 * N)) ^ (2 ^ r + 1) / D := by
  obtain ⟨C, hC, hbound⟩ := sum_tau_pow_div_le r
  refine ⟨C, hC, fun D N hD hDN => ?_⟩
  have hD_pos : 0 < D := by linarith
  have hN1 : 1 ≤ N := hD.trans hDN
  calc
    ∑ d ∈ (Finset.Icc 1 ⌊N⌋₊).filter (fun d : ℕ => D < (d : ℝ)), tau d ^ r / ((d : ℝ) ^ 2)
      ≤ ∑ d ∈ (Finset.Icc 1 ⌊N⌋₊).filter (fun d : ℕ => D < (d : ℝ)), (tau d ^ r / (d : ℝ)) / D := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd_gt : D < (d : ℝ) := (Finset.mem_filter.mp hd).2
        rw [sq, ← div_div]
        exact div_le_div_of_nonneg_left
          (div_nonneg (pow_nonneg (tau_nonneg d) r) (Nat.cast_nonneg d)) hD_pos hd_gt.le
    _ = (∑ d ∈ (Finset.Icc 1 ⌊N⌋₊).filter (fun d : ℕ => D < (d : ℝ)), tau d ^ r / (d : ℝ)) / D := by
        rw [Finset.sum_div]
    _ ≤ (∑ d ∈ Finset.Icc 1 ⌊N⌋₊, tau d ^ r / (d : ℝ)) / D :=
        div_le_div_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            div_nonneg (pow_nonneg (tau_nonneg _) r) (Nat.cast_nonneg _)) hD_pos.le
    _ ≤ C * (Real.log (2 * N)) ^ (2 ^ r + 1) / D :=
        div_le_div_of_nonneg_right (hbound N hN1) hD_pos.le

theorem sum_tau_pow_div_sq_all (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      ∑ d ∈ Finset.Icc 1 N, tau d ^ r / ((d : ℝ) ^ 2) ≤ C := by
  set ε : ℝ := 1 / (2 * ((r : ℝ) + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨C₀, hC₀, hdiv⟩ := BettinChandee.divisor_bound ε hε
  have hsum : Summable (fun d : ℕ => ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  set S : ℝ := ∑' d : ℕ, ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹
  refine ⟨max 1 (C₀ ^ r * S), by positivity, fun N => ?_⟩
  have hterm : ∀ d ∈ Finset.Icc 1 N,
      tau d ^ r / ((d : ℝ) ^ 2) ≤ C₀ ^ r * ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    have htau : tau d ≤ C₀ * (d : ℝ) ^ ε := hdiv d hd1
    have hpow : tau d ^ r ≤ C₀ ^ r * (d : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : tau d ^ r ≤ (C₀ * (d : ℝ) ^ ε) ^ r :=
        pow_le_pow_left₀ (tau_nonneg d) htau r
      have h2 : ((d : ℝ) ^ ε) ^ r = (d : ℝ) ^ (ε * (r : ℝ)) := by
        rw [← Real.rpow_natCast ((d : ℝ) ^ ε) r, ← Real.rpow_mul hd_pos.le]
      have hexp : ε * (r : ℝ) ≤ 1 / 2 := by
        dsimp [ε]
        rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
        linarith
      have h3 : (d : ℝ) ^ (ε * (r : ℝ)) ≤ (d : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hd1R hexp
      rw [mul_pow, h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    have hdiv_eq : (d : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ 2 = ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
      have hsq : (d : ℝ) ^ 2 = (d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_add hd_pos]
        have : (1 / 2 : ℝ) + 3 / 2 = (2 : ℕ) := by norm_num
        rw [this, Real.rpow_natCast]
      rw [hsq, div_mul_eq_div_div, div_self (Real.rpow_pos_of_pos hd_pos _).ne', one_div]
    calc
      tau d ^ r / ((d : ℝ) ^ 2)
        ≤ (C₀ ^ r * (d : ℝ) ^ (1 / 2 : ℝ)) / ((d : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hpow (by positivity)
      _ = C₀ ^ r * ((d : ℝ) ^ (1 / 2 : ℝ) / ((d : ℝ) ^ 2)) := by ring
      _ = C₀ ^ r * ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [hdiv_eq]
  have hle_tsum : ∑ d ∈ Finset.Icc 1 N, ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤ S :=
    hsum.sum_le_tsum (Finset.Icc 1 N) fun d _ => by positivity
  calc
    ∑ d ∈ Finset.Icc 1 N, tau d ^ r / ((d : ℝ) ^ 2)
      ≤ ∑ d ∈ Finset.Icc 1 N, C₀ ^ r * ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹ := Finset.sum_le_sum hterm
    _ = C₀ ^ r * ∑ d ∈ Finset.Icc 1 N, ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [← Finset.mul_sum]
    _ ≤ C₀ ^ r * S := mul_le_mul_of_nonneg_left hle_tsum (by positivity)
    _ ≤ max 1 (C₀ ^ r * S) := le_max_right _ _

def IsSmoothOver (d m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ m → p ∣ d

private lemma isSmoothOver_iff (d m : ℕ) :
    IsSmoothOver d m ↔ (if m = 0 then d = 0 else ∀ p ∈ m.primeFactors, p ∣ d) := by
  split_ifs with hm
  · subst hm
    constructor
    · intro h
      by_contra hd0
      obtain ⟨p, hpgt, hp⟩ := Nat.exists_infinite_primes (d + 1)
      have hpd : p ∣ d := h p hp (dvd_zero p)
      have hple : p ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hpd
      omega
    · intro hd0 p _ _
      subst hd0
      exact dvd_zero p
  · constructor
    · intro h p hp
      exact h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    · intro h p hp hpm
      exact h p (Nat.mem_primeFactors.mpr ⟨hp, hpm, hm⟩)

instance instDecidableIsSmoothOver (d m : ℕ) : Decidable (IsSmoothOver d m) :=
  decidable_of_iff _ (isSmoothOver_iff d m).symm

private lemma tau_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    tau (p ^ e) = ((e + 1 : ℕ) : ℝ) := by
  unfold tau
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

private lemma sum_poly_div_sqrt_two_pow_le (r : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ N : ℕ,
      ∑ e ∈ Finset.range (N + 1), ((e + 1 : ℕ) : ℝ) ^ r / (Real.sqrt 2) ^ e ≤ K := by
  set δ : ℝ := Real.log 2 / 4
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδ : 0 < δ := by positivity
  set α : ℝ := Real.exp δ
  have hα_gt1 : 1 < α := Real.one_lt_exp_iff.mpr hδ
  have hα_pos : 0 < α := by linarith
  have hα_sq : α ^ 2 = Real.sqrt 2 := by
    have h4 : (α ^ 2) ^ 2 = 2 := by
      dsimp [α, δ]
      rw [← pow_mul, ← Real.exp_nat_mul]
      have h1 : ((2 * 2 : ℕ) : ℝ) * (Real.log 2 / 4) = Real.log 2 := by push_cast; ring
      rw [h1, Real.exp_log (by norm_num)]
    rw [← h4, Real.sqrt_sq (by positivity)]
  set C₁ : ℝ := (r.factorial : ℝ) * α / δ ^ r
  have hC₁ : 0 < C₁ := by positivity
  have hinv_lt1 : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα_gt1
  have h1sub_pos : 0 < 1 - α⁻¹ := by linarith
  refine ⟨max 1 (C₁ / (1 - α⁻¹)), le_max_left _ _, fun N => ?_⟩
  have hterm : ∀ e ∈ Finset.range (N + 1),
      ((e + 1 : ℕ) : ℝ) ^ r / (Real.sqrt 2) ^ e ≤ C₁ * (α⁻¹) ^ e := by
    intro e _
    have hexp_le : (((e + 1 : ℕ) : ℝ) * δ) ^ r / (r.factorial : ℝ) ≤
        Real.exp (((e + 1 : ℕ) : ℝ) * δ) :=
      Real.pow_div_factorial_le_exp _ (by positivity) r
    have hexp_eq : Real.exp (((e + 1 : ℕ) : ℝ) * δ) = α ^ e * α := by
      push_cast
      rw [add_mul, one_mul, Real.exp_add, Real.exp_nat_mul]
    have hnum : ((e + 1 : ℕ) : ℝ) ^ r ≤ C₁ * α ^ e := by
      rw [mul_pow, div_le_iff₀ (by positivity), hexp_eq] at hexp_le
      dsimp [C₁]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have hden : (Real.sqrt 2) ^ e = α ^ e * α ^ e := by
      rw [← hα_sq, sq, mul_pow]
    rw [hden]
    calc
      ((e + 1 : ℕ) : ℝ) ^ r / (α ^ e * α ^ e)
        ≤ (C₁ * α ^ e) / (α ^ e * α ^ e) := div_le_div_of_nonneg_right hnum (by positivity)
      _ = C₁ * (α⁻¹) ^ e := by
          rw [inv_pow]
          field_simp
  have hgeom : ∑ e ∈ Finset.range (N + 1), (α⁻¹) ^ e ≤ 1 / (1 - α⁻¹) := by
    rw [geom_sum_eq hinv_lt1.ne]
    have heq : ((α⁻¹) ^ (N + 1) - 1) / (α⁻¹ - 1) = (1 - (α⁻¹) ^ (N + 1)) / (1 - α⁻¹) := by
      have hne1 : α⁻¹ - 1 ≠ 0 := by linarith
      have hne2 : 1 - α⁻¹ ≠ 0 := by linarith
      rw [div_eq_div_iff hne1 hne2]
      ring
    rw [heq]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (inv_nonneg.mpr hα_pos.le) (N + 1)])
      h1sub_pos.le
  calc
    ∑ e ∈ Finset.range (N + 1), ((e + 1 : ℕ) : ℝ) ^ r / (Real.sqrt 2) ^ e
      ≤ ∑ e ∈ Finset.range (N + 1), C₁ * (α⁻¹) ^ e := Finset.sum_le_sum hterm
    _ = C₁ * ∑ e ∈ Finset.range (N + 1), (α⁻¹) ^ e := by rw [← Finset.mul_sum]
    _ ≤ C₁ * (1 / (1 - α⁻¹)) := mul_le_mul_of_nonneg_left hgeom hC₁.le
    _ = C₁ / (1 - α⁻¹) := by ring
    _ ≤ max 1 (C₁ / (1 - α⁻¹)) := le_max_right _ _

private lemma sum_smooth_primeSet_le (r : ℕ) {K : ℝ} (hK1 : 1 ≤ K)
    (hK : ∀ N : ℕ, ∑ e ∈ Finset.range (N + 1), ((e + 1 : ℕ) : ℝ) ^ r / (Real.sqrt 2) ^ e ≤ K) :
    ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ∀ N : ℕ,
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m.primeFactors ⊆ S),
        tau m ^ r / Real.sqrt (m : ℝ) ≤ K ^ S.card := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ N
    simp only [Finset.card_empty, pow_zero]
    have hsub : (Finset.Icc 1 N).filter (fun m => m.primeFactors ⊆ ∅) ⊆ {1} := by
      intro m hm
      obtain ⟨hmI, hpf⟩ := Finset.mem_filter.mp hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmI).1
      have hpf_empty : m.primeFactors = ∅ := Finset.subset_empty.mp hpf
      have hprod := Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)
      rw [Finsupp.prod, Nat.support_factorization, hpf_empty, Finset.prod_empty] at hprod
      exact Finset.mem_singleton.mpr hprod.symm
    calc
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m.primeFactors ⊆ ∅),
          tau m ^ r / Real.sqrt (m : ℝ)
        ≤ ∑ m ∈ ({1} : Finset ℕ), tau m ^ r / Real.sqrt (m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            div_nonneg (pow_nonneg (tau_nonneg _) r) (Real.sqrt_nonneg _)
      _ = 1 := by simp [tau]
  | insert p S hpS ih =>
    intro hprimes N
    have hp : p.Prime := hprimes p (Finset.mem_insert_self p S)
    have hS_primes : ∀ q ∈ S, q.Prime := fun q hq => hprimes q (Finset.mem_insert_of_mem hq)
    set T := (Finset.Icc 1 N).filter (fun m => m.primeFactors ⊆ S)
    have hcov : (Finset.Icc 1 N).filter (fun m => m.primeFactors ⊆ insert p S) ⊆
        (Finset.range (N + 1) ×ˢ T).image (fun x : ℕ × ℕ => p ^ x.1 * x.2) := by
      intro m hm
      obtain ⟨hmI, hpf⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hmI
      have hm0 : m ≠ 0 := by omega
      set e := m.factorization p
      have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
      obtain ⟨m₀, hm_eq⟩ := hpe_dvd
      have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
      have hm₀_pos : 1 ≤ m₀ := by
        by_contra h0
        push Not at h0
        interval_cases m₀
        simp at hm_eq
        omega
      have hm₀_le : m₀ ≤ N := by
        have h1 : m₀ ≤ p ^ e * m₀ := Nat.le_mul_of_pos_left m₀ hpe_pos
        omega
      have he_lt : e < N + 1 := by
        have h1 : e < 2 ^ e := Nat.lt_two_pow_self
        have h2 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
        have h3 : p ^ e ≤ m := Nat.le_of_dvd (by omega) ⟨m₀, hm_eq⟩
        omega
      have hm₀_pf : m₀.primeFactors ⊆ S := by
        intro q hq
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hqm₀ : q ∣ m₀ := Nat.dvd_of_mem_primeFactors hq
        have hqm : q ∣ m := by rw [hm_eq]; exact dvd_mul_of_dvd_right hqm₀ _
        have hq_mem : q ∈ insert p S := hpf (Nat.mem_primeFactors.mpr ⟨hqp, hqm, hm0⟩)
        rcases Finset.mem_insert.mp hq_mem with rfl | hqS
        · exfalso
          have hfac : m.factorization q = (q ^ e).factorization q + m₀.factorization q := by
            rw [hm_eq, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
          rw [Nat.Prime.factorization_pow hqp, Finsupp.single_eq_same] at hfac
          have hpos : 1 ≤ m₀.factorization q :=
            Nat.Prime.factorization_pos_of_dvd hqp (by omega) hqm₀
          omega
        · exact hqS
      exact Finset.mem_image.mpr ⟨(e, m₀),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr he_lt,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm₀_pos, hm₀_le⟩, hm₀_pf⟩⟩,
        hm_eq.symm⟩
    have hterm : ∀ x ∈ Finset.range (N + 1) ×ˢ T,
        tau (p ^ x.1 * x.2) ^ r / Real.sqrt ((p ^ x.1 * x.2 : ℕ) : ℝ) ≤
          (((x.1 + 1 : ℕ) : ℝ) ^ r / (Real.sqrt 2) ^ x.1) *
            (tau x.2 ^ r / Real.sqrt (x.2 : ℝ)) := by
      intro x hx
      obtain ⟨_, hxT⟩ := Finset.mem_product.mp hx
      have hx2_pos : 1 ≤ x.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hxT).1).1
      have hpe_pos : 1 ≤ p ^ x.1 := Nat.one_le_pow x.1 p hp.pos
      have htau_le : tau (p ^ x.1 * x.2) ^ r ≤ ((x.1 + 1 : ℕ) : ℝ) ^ r * tau x.2 ^ r := by
        rw [← mul_pow, ← tau_prime_pow hp x.1]
        exact pow_le_pow_left₀ (tau_nonneg _) (tau_mul_le (p ^ x.1) x.2 hpe_pos hx2_pos) r
      have hsqrt_ge : (Real.sqrt 2) ^ x.1 * Real.sqrt (x.2 : ℝ) ≤
          Real.sqrt ((p ^ x.1 * x.2 : ℕ) : ℝ) := by
        have hsq_le : (Real.sqrt 2) ^ x.1 ≤ Real.sqrt ((p ^ x.1 : ℕ) : ℝ) := by
          rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _),
            ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
          have : 2 ^ x.1 ≤ p ^ x.1 := Nat.pow_le_pow_left hp.two_le x.1
          exact_mod_cast this
        rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_right hsq_le (Real.sqrt_nonneg _)
      have hden_pos : 0 < (Real.sqrt 2) ^ x.1 * Real.sqrt (x.2 : ℝ) := by
        have hx2R : (0 : ℝ) < (x.2 : ℝ) := by exact_mod_cast hx2_pos
        positivity
      calc
        tau (p ^ x.1 * x.2) ^ r / Real.sqrt ((p ^ x.1 * x.2 : ℕ) : ℝ)
          ≤ (((x.1 + 1 : ℕ) : ℝ) ^ r * tau x.2 ^ r) /
              ((Real.sqrt 2) ^ x.1 * Real.sqrt (x.2 : ℝ)) :=
            div_le_div₀ (mul_nonneg (by positivity) (pow_nonneg (tau_nonneg x.2) r))
              htau_le hden_pos hsqrt_ge
        _ = (((x.1 + 1 : ℕ) : ℝ) ^ r / (Real.sqrt 2) ^ x.1) *
              (tau x.2 ^ r / Real.sqrt (x.2 : ℝ)) := by ring
    rw [Finset.card_insert_of_notMem hpS, pow_succ']
    calc
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m.primeFactors ⊆ insert p S),
          tau m ^ r / Real.sqrt (m : ℝ)
        ≤ ∑ m ∈ (Finset.range (N + 1) ×ˢ T).image (fun x : ℕ × ℕ => p ^ x.1 * x.2),
            tau m ^ r / Real.sqrt (m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ =>
            div_nonneg (pow_nonneg (tau_nonneg _) r) (Real.sqrt_nonneg _)
      _ ≤ ∑ x ∈ Finset.range (N + 1) ×ˢ T,
            tau (p ^ x.1 * x.2) ^ r / Real.sqrt ((p ^ x.1 * x.2 : ℕ) : ℝ) :=
          Finset.sum_image_le_of_nonneg fun _ _ =>
            div_nonneg (pow_nonneg (tau_nonneg _) r) (Real.sqrt_nonneg _)
      _ ≤ ∑ x ∈ Finset.range (N + 1) ×ˢ T,
            (((x.1 + 1 : ℕ) : ℝ) ^ r / (Real.sqrt 2) ^ x.1) *
              (tau x.2 ^ r / Real.sqrt (x.2 : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (∑ e ∈ Finset.range (N + 1), ((e + 1 : ℕ) : ℝ) ^ r / (Real.sqrt 2) ^ e) *
            (∑ m ∈ T, tau m ^ r / Real.sqrt (m : ℝ)) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.mul_sum]
      _ ≤ K * K ^ S.card :=
          mul_le_mul (hK N) (ih hS_primes N)
            (Finset.sum_nonneg fun _ _ =>
              div_nonneg (pow_nonneg (tau_nonneg _) r) (Real.sqrt_nonneg _))
            (by linarith)

theorem sum_smooth_tau_div_sqrt_le (r : ℕ) :
    ∃ (C : ℝ) (E : ℕ), 0 < C ∧ ∀ (d N : ℕ), 1 ≤ d →
      ∑ d₁ ∈ (Finset.Icc 1 N).filter (fun d₁ => IsSmoothOver d d₁),
        tau d₁ ^ r / Real.sqrt (d₁ : ℝ) ≤ C * tau d ^ E := by
  obtain ⟨K, hK1, hK⟩ := sum_poly_div_sqrt_two_pow_le r
  set E : ℕ := ⌈K⌉₊
  have hK_le : K ≤ (2 : ℝ) ^ E := by
    have h1 : K ≤ (E : ℝ) := Nat.le_ceil K
    have h2 : (E : ℝ) ≤ (2 : ℝ) ^ E := by
      have : E ≤ 2 ^ E := Nat.lt_two_pow_self.le
      exact_mod_cast this
    exact h1.trans h2
  refine ⟨1, E, by norm_num, fun d N hd => ?_⟩
  rw [one_mul]
  have hsub : (Finset.Icc 1 N).filter (fun d₁ => IsSmoothOver d d₁) ⊆
      (Finset.Icc 1 N).filter (fun d₁ => d₁.primeFactors ⊆ d.primeFactors) := by
    intro d₁ hd₁
    obtain ⟨hd₁I, hsm⟩ := Finset.mem_filter.mp hd₁
    refine Finset.mem_filter.mpr ⟨hd₁I, fun p hp => ?_⟩
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp,
        hsm p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp),
        by omega⟩
  have hprimes : ∀ p ∈ d.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  calc
    ∑ d₁ ∈ (Finset.Icc 1 N).filter (fun d₁ => IsSmoothOver d d₁),
        tau d₁ ^ r / Real.sqrt (d₁ : ℝ)
      ≤ ∑ d₁ ∈ (Finset.Icc 1 N).filter (fun d₁ => d₁.primeFactors ⊆ d.primeFactors),
          tau d₁ ^ r / Real.sqrt (d₁ : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          div_nonneg (pow_nonneg (tau_nonneg _) r) (Real.sqrt_nonneg _)
    _ ≤ K ^ d.primeFactors.card := sum_smooth_primeSet_le r hK1 hK d.primeFactors hprimes N
    _ ≤ ((2 : ℝ) ^ E) ^ d.primeFactors.card := pow_le_pow_left₀ (by linarith) hK_le _
    _ = ((2 : ℝ) ^ d.primeFactors.card) ^ E := by rw [← pow_mul, mul_comm, pow_mul]
    _ ≤ tau d ^ E := pow_le_pow_left₀ (by positivity) (two_pow_card_primeFactors_le_tau hd) E

lemma card_prime_dvd_le_log2 {m : ℕ} (hm : 1 ≤ m) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ m) :
    (S.card : ℝ) ≤ Real.log (2 * (m : ℝ)) / Real.log 2 := by
  have hsub : S ⊆ m.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(hS p hp).1, (hS p hp).2, by omega⟩
  have hcard : (S.card : ℝ) ≤ (m.primeFactors.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hlog : Real.log (m : ℝ) ≤ Real.log (2 * (m : ℝ)) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    exact Real.log_le_log hm_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc
    (S.card : ℝ) ≤ (m.primeFactors.card : ℝ) := hcard
    _ ≤ Real.log (m : ℝ) / Real.log 2 := BettinChandee.primeFactors_card_le_log2 hm
    _ ≤ Real.log (2 * (m : ℝ)) / Real.log 2 := div_le_div_of_nonneg_right hlog hlog2_pos.le

theorem log_pow_le_const_mul_exp_log_rpow {ε c B : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      (Real.log x) ^ B ≤ C * Real.exp (c * (Real.log x) ^ ε) := by
  set k : ℕ := ⌈B / ε⌉₊
  have hBk : B ≤ (k : ℝ) * ε := by
    have h1 : B / ε ≤ (k : ℝ) := Nat.le_ceil (B / ε)
    exact (div_le_iff₀ hε).mp h1
  set C : ℝ := max 1 ((k.factorial : ℝ) / c ^ k)
  refine ⟨C, by positivity, fun x hx => ?_⟩
  set t : ℝ := Real.log x
  have ht_pos : 0 < t := Real.log_pos (by linarith)
  by_cases ht1 : 1 ≤ t
  · have h1 : t ^ B ≤ t ^ ((k : ℝ) * ε) := Real.rpow_le_rpow_of_exponent_le ht1 hBk
    have h2 : (c * t ^ ε) ^ k / (k.factorial : ℝ) ≤ Real.exp (c * t ^ ε) :=
      Real.pow_div_factorial_le_exp (c * t ^ ε) (by positivity) k
    have hpow : (c * t ^ ε) ^ k = c ^ k * t ^ ((k : ℝ) * ε) := by
      rw [mul_pow, ← Real.rpow_natCast (t ^ ε) k, ← Real.rpow_mul ht_pos.le, mul_comm ε (k : ℝ)]
    rw [hpow, div_le_iff₀ (by positivity)] at h2
    have h3 : t ^ ((k : ℝ) * ε) ≤ ((k.factorial : ℝ) / c ^ k) * Real.exp (c * t ^ ε) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have h4 : ((k.factorial : ℝ) / c ^ k) * Real.exp (c * t ^ ε) ≤ C * Real.exp (c * t ^ ε) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    exact h1.trans (h3.trans h4)
  · push Not at ht1
    have h1 : t ^ B ≤ 1 := Real.rpow_le_one ht_pos.le ht1.le hB
    have h2 : 1 ≤ Real.exp (c * t ^ ε) := Real.one_le_exp (by positivity)
    have h3 : 1 * Real.exp (c * t ^ ε) ≤ C * Real.exp (c * t ^ ε) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    linarith

theorem exp_log_rpow_le_const_mul_rpow {ε c δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hc : 0 ≤ c) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      Real.exp (c * (Real.log x) ^ ε) ≤ C * x ^ δ := by
  have h1mε : 0 < 1 - ε := by linarith
  set T₀ : ℝ := max 1 ((c / δ) ^ (1 / (1 - ε)))
  have hT₀_ge1 : 1 ≤ T₀ := le_max_left _ _
  set M : ℝ := c * T₀ ^ ε
  have hM_nn : 0 ≤ M := by positivity
  refine ⟨Real.exp M, Real.exp_pos M, fun x hx => ?_⟩
  set t : ℝ := Real.log x
  have ht_pos : 0 < t := Real.log_pos (by linarith)
  have hxrpow : x ^ δ = Real.exp (δ * t) := by
    rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < x), mul_comm]
  rw [hxrpow, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_mul]
    exact add_nonneg hM_nn (by positivity)
  · by_cases ht : t ≤ T₀
    · have h1 : c * t ^ ε ≤ M :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht_pos.le ht hε0.le) hc_pos.le
      linarith [mul_pos hδ ht_pos]
    · push Not at ht
      have hcd_le : (c / δ) ^ (1 / (1 - ε)) ≤ t := (le_max_right _ _).trans ht.le
      have hpow_le : c / δ ≤ t ^ (1 - ε) := by
        have h1 := Real.rpow_le_rpow (by positivity) hcd_le h1mε.le
        rw [← Real.rpow_mul (by positivity)] at h1
        have heq : 1 / (1 - ε) * (1 - ε) = 1 := one_div_mul_cancel h1mε.ne'
        rw [heq, Real.rpow_one] at h1
        exact h1
      have hmul : c * t ^ ε ≤ δ * t := by
        have h1 := mul_le_mul_of_nonneg_right hpow_le (mul_pos hδ (Real.rpow_pos_of_pos ht_pos ε)).le
        have hlhs : c / δ * (δ * t ^ ε) = c * t ^ ε := by field_simp
        have hrhs : t ^ (1 - ε) * (δ * t ^ ε) = δ * t := by
          calc
            t ^ (1 - ε) * (δ * t ^ ε) = δ * (t ^ (1 - ε) * t ^ ε) := by ring
            _ = δ * t := by rw [← Real.rpow_add ht_pos, sub_add_cancel, Real.rpow_one]
        linarith
      linarith

private lemma sqrt_nat_le_self (m : ℕ) : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
  have hm : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    have : m ≤ m * m := Nat.le_mul_self m
    rw [sq]
    exact_mod_cast this
  exact (Real.sqrt_le_iff).mpr ⟨Nat.cast_nonneg m, hm⟩

lemma sum_gcd_sqrt_Icc_le (k : ℕ) (hk : 1 ≤ k) (X : ℕ) :
    ∑ n ∈ Finset.Icc 1 X, Real.sqrt ((Nat.gcd n k : ℕ) : ℝ) ≤ (X : ℝ) * tau k := by
  calc
    ∑ n ∈ Finset.Icc 1 X, Real.sqrt ((Nat.gcd n k : ℕ) : ℝ)
      ≤ ∑ n ∈ Finset.Icc 1 X, (Nat.gcd n k : ℝ) :=
        Finset.sum_le_sum fun n _ => sqrt_nat_le_self (Nat.gcd n k)
    _ ≤ ((Nat.divisors k).card : ℝ) * (X : ℝ) := BettinChandee.sum_gcd_Icc_le k hk X
    _ = (X : ℝ) * tau k := by unfold tau; ring

lemma sum_gcd_sqrt_signed_le (k : ℕ) (hk : 1 ≤ k) (H : ℕ) :
    ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h => h ≠ 0),
      Real.sqrt ((Nat.gcd h.natAbs k : ℕ) : ℝ) ≤ 2 * (H : ℝ) * tau k := by
  calc
    ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h => h ≠ 0),
        Real.sqrt ((Nat.gcd h.natAbs k : ℕ) : ℝ)
      ≤ ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h => h ≠ 0),
          (Nat.gcd h.natAbs k : ℝ) :=
        Finset.sum_le_sum fun h _ => sqrt_nat_le_self (Nat.gcd h.natAbs k)
    _ ≤ 2 * ((Nat.divisors k).card : ℝ) * (H : ℝ) := BettinChandee.sum_gcd_signed_le k hk H
    _ = 2 * (H : ℝ) * tau k := by unfold tau; ring

end FouvryRadziwill
