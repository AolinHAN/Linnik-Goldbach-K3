import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part007
import Conjectures.Goldbach.FareyCubeSqrtDensityRatio


/- Source module ABLRoughSiegelWalfisz

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Finset
open scoped ArithmeticFunction.Moebius

noncomputable section

private theorem abl_coprime_iff_no_common_prime (n j : ℕ) :
    n.Coprime j ↔ ∀ p : ℕ, p.Prime → p ∣ n → ¬p ∣ j := by
  constructor
  · intro h p hp hpn hpj
    have hgd := Nat.dvd_gcd hpn hpj
    rw [h.gcd_eq_one] at hgd
    exact hp.ne_one (Nat.dvd_one.mp hgd)
  · intro h
    change n.gcd j = 1
    by_contra h1
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
    exact h p hp (hpd.trans (Nat.gcd_dvd_left _ _)) (hpd.trans (Nat.gcd_dvd_right _ _))

 
 
theorem abl_roughMask_union_primeFactors (P : Set ℕ) {j : ℕ} (hj : 0 < j) (n : ℕ) :
    roughMask (P ∪ (j.primeFactors : Set ℕ)) n = if n.Coprime j then roughMask P n else 0 := by
  classical
  have h (p : ℕ) (hp : p.Prime) : p ∈ j.primeFactors ↔ p ∣ j := by
    simp [Nat.mem_primeFactors, hp, hj.ne']
  by_cases hc : n.Coprime j
  · rw [ite_eq_left hc, roughMask_apply, roughMask_apply]
    congr 1
    apply propext
    constructor
    · intro hn
      exact ⟨hn.1, fun p hp hpn hpP => hn.2 p hp hpn (Or.inl hpP)⟩
    · intro hn
      refine ⟨hn.1, fun p hp hpn => ?_⟩
      rintro (hpP | hpj)
      · exact hn.2 p hp hpn hpP
      · exact (abl_coprime_iff_no_common_prime n j).mp hc p hp hpn ((h p hp).mp hpj)
  · rw [ite_eq_right hc, roughMask_apply]
    refine ite_eq_right (fun hn => hc ((abl_coprime_iff_no_common_prime n j).mpr ?_))
    intro p hp hpn hpj
    exact hn.2 p hp hpn (Or.inr ((h p hp).mpr hpj))

theorem abl_coprimeCharacterMoment_roughMoebius_eq {q j : ℕ} (hj : 0 < j)
    (χ : DirichletCharacter ℂ q) (P : Set ℕ) (I : Finset ℕ) :
    coprimeCharacterMoment χ j I (fun n => (roughMask P n : ℂ) * (μ n : ℂ)) =
      ∑ n ∈ I, (roughMask (P ∪ (j.primeFactors : Set ℕ)) n : ℂ) * ablMoebiusTwist χ n := by
  rw [coprimeCharacterMoment, sum_filter]
  refine sum_congr rfl fun n _ => ?_
  rw [abl_roughMask_union_primeFactors P hj]
  split_ifs <;> simp [ablMoebiusTwist, mul_assoc]

private theorem abl_sum_Ioc_eq_sum_prefix_sub {A X : ℕ} (h : A ≤ X) (f : ℕ → ℂ) :
    ∑ n ∈ Ioc A X, f n = (∑ n ∈ Ioc 0 X, f n) - ∑ n ∈ Ioc 0 A, f n := by
  have hsub : Ioc 0 A ⊆ Ioc 0 X := Ioc_subset_Ioc_right h
  have he : Ioc A X = Ioc 0 X \ Ioc 0 A := by
    ext n
    simp only [mem_Ioc, mem_sdiff]
    omega
  rw [he]
  exact eq_sub_of_add_eq (sum_sdiff hsub)

def ablRoughMoebiusTruncationBudget (C : ℝ) (J q A X : ℕ) (P : Set ℕ) : ℝ :=
  (C * Real.log (2 * (q : ℝ)) ^ 2 * X / Real.log (2 * ((X / A : ℕ) : ℝ)) ^ J) *
    (∑ d ∈ Ioc 0 A, smoothMask P d / d) + (X : ℝ) * ∑ d ∈ Ioc A X, smoothMask P d / d

 
 
theorem grh_abl_coprime_roughMoebius_interval_le (hGRH : Goldbach.GRH) (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (P : Set ℕ) {j L X A B : ℕ}, 0 < j → L ≤ X → 0 < A → A ≤ L → 0 < B → B ≤ X →
        ‖coprimeCharacterMoment χ j (Ioc L X) (fun n => (roughMask P n : ℂ) * (μ n : ℂ))‖ ≤
          ablRoughMoebiusTruncationBudget C J q A L (P ∪ (j.primeFactors : Set ℕ)) +
            ablRoughMoebiusTruncationBudget C J q B X (P ∪ (j.primeFactors : Set ℕ)) := by
  obtain ⟨C, hC, h⟩ := grh_abl_roughMoebiusTwist_truncation hGRH J
  refine ⟨C, hC, ?_⟩
  intro q _ χ hχ P j L X A B hj hLX hA hAL hB hBX
  rw [abl_coprimeCharacterMoment_roughMoebius_eq hj, abl_sum_Ioc_eq_sum_prefix_sub hLX]
  refine (norm_sub_le _ _).trans ?_
  rw [add_comm (ablRoughMoebiusTruncationBudget C J q A L _)]
  exact add_le_add (h q χ hχ _ hB hBX) (h q χ hχ _ hA hAL)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module ABLRoughCoprimeRemoval

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Finset
open scoped Classical

noncomputable section

private theorem abl_card_dvd_fiber_le {X p : ℕ} (hp : 0 < p) (I : Finset ℕ)
    (hI : I ⊆ Ioc 0 X) : (I.filter (fun n => p ∣ n)).card ≤ X / p := by
  rw [← Nat.sub_zero (X / p), ← Nat.card_Ioc]
  refine card_le_card_of_injOn (fun n => n / p) ?_ ?_
  · intro n hn
    obtain ⟨hnI, hpd⟩ := mem_filter.mp hn
    obtain ⟨hn₀, hnX⟩ := mem_Ioc.mp (hI hnI)
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn₀ hpd) hp, Nat.div_le_div_right hnX⟩
  · intro a ha b hb he
    change a / p = b / p at he
    exact (Nat.mul_div_cancel' (mem_filter.mp ha).2).symm.trans
      ((congrArg (p * ·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hb).2))

 
 
theorem abl_rough_coprime_truncation_error {q j X z : ℕ} (hj : 0 < j) (hz : 0 < z)
    (χ : DirichletCharacter ℂ q) (I : Finset ℕ) (a : ℕ → ℂ) (hI : I ⊆ Ioc 0 X)
    {M : ℝ} (hM : 0 ≤ M) (ha : ∀ n ∈ I, ‖a n‖ ≤ M) :
    ‖coprimeCharacterMoment χ j I (fun n => (roughMask (Nat.primesLE z : Set ℕ) n : ℂ) * a n) -
      ∑ n ∈ I, (roughMask (Nat.primesLE z : Set ℕ) n : ℂ) * a n * χ (n : ZMod q)‖ ≤
      M * (X : ℝ) * j.primeFactors.card / (z : ℝ) := by
  let R := j.primeFactors.filter (fun p => z < p)
  let G (n : ℕ) : ℂ := (roughMask (Nat.primesLE z : Set ℕ) n : ℂ) * a n * χ (n : ZMod q)
  let F (n : ℕ) : ℂ := if n.Coprime j then 0 else -G n
  have he : coprimeCharacterMoment χ j I (fun n => (roughMask (Nat.primesLE z : Set ℕ) n : ℂ) * a n) -
      (∑ n ∈ I, G n) = ∑ n ∈ I, F n := by
    rw [coprimeCharacterMoment, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    dsimp only [G, F]
    split_ifs <;> simp
  change ‖coprimeCharacterMoment χ j I _ - ∑ n ∈ I, G n‖ ≤ _
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  have hPoint (n : ℕ) (hn : n ∈ I) : ‖F n‖ ≤ ∑ p ∈ R, if p ∣ n then M else 0 := by
    dsimp only [F]
    by_cases hc : n.Coprime j
    · rw [ite_eq_left hc, norm_zero]
      exact sum_nonneg fun _ _ => by split_ifs <;> positivity
    · rw [ite_eq_right hc, norm_neg]
      by_cases hrough : ∀ p : ℕ, p.Prime → p ∣ n → p ∉ Nat.primesLE z
      · have hn₀ := (mem_Ioc.mp (hI hn)).1
        have hmask : roughMask (Nat.primesLE z : Set ℕ) n = 1 := by
          rw [roughMask_apply, ite_eq_left ⟨hn₀.ne', hrough⟩]
        have hg : n.gcd j ≠ 1 := hc
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hg
        have hpn := hpd.trans (Nat.gcd_dvd_left n j)
        have hpj := hpd.trans (Nat.gcd_dvd_right n j)
        have hpz : z < p := lt_of_not_ge fun hz' => hrough p hp hpn (Nat.mem_primesLE.mpr ⟨hz', hp⟩)
        have hpR : p ∈ R := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpj, hj.ne'⟩, hpz⟩
        calc
          _ ≤ M := by
            dsimp only [G]
            rw [hmask, Complex.ofReal_one, one_mul, norm_mul]
            exact (mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)).trans (ha n hn)
          _ ≤ _ := by
            have h := single_le_sum (f := fun p : ℕ => if p ∣ n then M else 0)
              (fun _ _ => by split_ifs <;> positivity) hpR
            simpa only [ite_eq_left hpn] using h
      · have hmask : roughMask (Nat.primesLE z : Set ℕ) n = 0 := by
          rw [roughMask_apply]
          exact ite_eq_right (fun h => hrough h.2)
        simp only [G, hmask, Complex.ofReal_zero, zero_mul, norm_zero]
        exact sum_nonneg fun _ _ => by split_ifs <;> positivity
  calc
    _ ≤ ∑ n ∈ I, ∑ p ∈ R, if p ∣ n then M else 0 := sum_le_sum hPoint
    _ = ∑ p ∈ R, ((I.filter (fun n => p ∣ n)).card : ℝ) * M := by
      rw [sum_comm]
      simp only [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ _ ∈ R, (X : ℝ) / (z : ℝ) * M := by
      refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_right ?_ hM
      have hzp := (mem_filter.mp hp).2
      have hp₀ := hz.trans hzp
      calc
        _ ≤ ((X / p : ℕ) : ℝ) := by exact_mod_cast abl_card_dvd_fiber_le hp₀ I hI
        _ ≤ (X : ℝ) / p := Nat.cast_div_le
        _ ≤ _ := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hz)
          (by exact_mod_cast hzp.le)
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      have hcard : (R.card : ℝ) ≤ j.primeFactors.card := by
        exact_mod_cast card_filter_le (s := j.primeFactors) (p := fun p => z < p)
      exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)

theorem abl_coprimeCharacterMoment_rough_le_of_unmasked {q j X z : ℕ} (hj : 0 < j) (hz : 0 < z)
    (χ : DirichletCharacter ℂ q) (I : Finset ℕ) (a : ℕ → ℂ) (hI : I ⊆ Ioc 0 X)
    {M E : ℝ} (hM : 0 ≤ M) (ha : ∀ n ∈ I, ‖a n‖ ≤ M)
    (hE : ‖∑ n ∈ I, (roughMask (Nat.primesLE z : Set ℕ) n : ℂ) * a n * χ (n : ZMod q)‖ ≤ E) :
    ‖coprimeCharacterMoment χ j I (fun n => (roughMask (Nat.primesLE z : Set ℕ) n : ℂ) * a n)‖ ≤
      E + M * (X : ℝ) * j.primeFactors.card / (z : ℝ) := by
  let A := coprimeCharacterMoment χ j I (fun n => (roughMask (Nat.primesLE z : Set ℕ) n : ℂ) * a n)
  let B := ∑ n ∈ I, (roughMask (Nat.primesLE z : Set ℕ) n : ℂ) * a n * χ (n : ZMod q)
  calc
    ‖A‖ = ‖B + (A - B)‖ := by congr 1; abel
    _ ≤ ‖B‖ + ‖A - B‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hE (abl_rough_coprime_truncation_error hj hz χ I a hI hM ha)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module ABLSmoothMaskEulerProduct

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Finset

 
 
theorem abl_smoothMask_eulerProduct_le (P : Finset ℕ) {w σ : ℝ}
    (_hw : 0 < w) (hσ : 0 ≤ σ) (hσ' : σ ≤ 1 / 2) (hLog : σ * Real.log w ≤ 1)
    (hP : ∀ p ∈ P, (p : ℝ) ≤ w) :
    (∏ p ∈ P.filter Nat.Prime, (1 - (p : ℝ) ^ (σ - 1))⁻¹) ≤
      Real.exp (4 * Real.exp 1 * ∑ p ∈ P.filter Nat.Prime, (p : ℝ)⁻¹) := by
  let Q := P.filter Nat.Prime
  have hFactor (p : ℕ) (hp : p ∈ Q) :
      (1 - (p : ℝ) ^ (σ - 1))⁻¹ ≤ Real.exp (4 * Real.exp 1 * (p : ℝ)⁻¹) := by
    let t := (p : ℝ) ^ (σ - 1)
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
    have hp₀ : (0 : ℝ) < p := by linarith
    have ht₀ : 0 ≤ t := Real.rpow_nonneg hp₀.le _
    have ht : t ≤ 3 / 4 := by
      calc
        _ ≤ (p : ℝ) ^ (-(1 / 2) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = (Real.sqrt (p : ℝ))⁻¹ := by rw [Real.rpow_neg hp₀.le, ← Real.sqrt_eq_rpow]
        _ ≤ _ := by
          rw [inv_le_comm₀ (Real.sqrt_pos.mpr hp₀) (by norm_num : (0 : ℝ) < 3 / 4)]
          apply (Real.le_sqrt (by norm_num) hp₀.le).mpr
          norm_num
          linarith
    have ht₂ : t ≤ Real.exp 1 * (p : ℝ)⁻¹ := by
      have hLogp : σ * Real.log (p : ℝ) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (Real.log_le_log hp₀ (hP p (mem_filter.mp hp).1)) hσ).trans hLog
      dsimp only [t]
      rw [Real.rpow_sub hp₀, Real.rpow_one, div_eq_mul_inv, Real.rpow_def_of_pos hp₀]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hLogp])) (by positivity)
    have hden : 0 < 1 - t := by linarith
    have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hden)
    have hRatio : (1 - t)⁻¹ - 1 = t / (1 - t) := by
      field_simp
      ring
    have hMajor : t / (1 - t) ≤ 4 * t := (div_le_iff₀ hden).mpr (by
      nlinarith only [mul_nonneg ht₀ (show 0 ≤ 3 - 4 * t by linarith)])
    have hExp : Real.log ((1 - t)⁻¹) ≤ 4 * Real.exp 1 * (p : ℝ)⁻¹ :=
      (hl.trans_eq hRatio).trans (hMajor.trans (by linarith only [ht₂]))
    calc
      _ = Real.exp (Real.log ((1 - t)⁻¹)) := (Real.exp_log (inv_pos.mpr hden)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hExp
  calc
    _ ≤ ∏ p ∈ Q, Real.exp (4 * Real.exp 1 * (p : ℝ)⁻¹) := by
      apply prod_le_prod₀
      · intro p hp
        apply inv_nonneg.mpr
        have hp' : (1 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
        exact sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos hp'.le (by linarith))
      · exact hFactor
    _ = _ := by rw [← Real.exp_sum, ← mul_sum]

theorem abl_smoothMask_reciprocal_tail_le (S P : Finset ℕ) {Y σ : ℝ} (hY : 0 < Y)
    (hσ : 0 ≤ σ) (hσ' : σ < 1) :
    (∑ d ∈ S.filter (fun d : ℕ => Y < (d : ℝ)), smoothMask (P : Set ℕ) d / (d : ℝ)) ≤
      Y ^ (-σ) * ∏ p ∈ P.filter Nat.Prime, (1 - (p : ℝ) ^ (σ - 1))⁻¹ := by
  classical
  let U := S.filter (fun d => d ∈ Nat.factoredNumbers P)
  have hU : ∀ d ∈ U, d ∈ Nat.factoredNumbers P := fun d hd => (mem_filter.mp hd).2
  have hMask (d : ℕ) : smoothMask (P : Set ℕ) d = if d ∈ Nat.factoredNumbers P then 1 else 0 := by
    have hEq : (d ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ d → p ∈ P) ↔ d ∈ Nat.factoredNumbers P := by
      rw [Nat.mem_factoredNumbers_iff_primeFactors_subset]
      constructor
      · rintro ⟨hd, hP⟩
        exact ⟨hd, fun p hp => hP p (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1⟩
      · rintro ⟨hd, hP⟩
        exact ⟨hd, fun p hp hdiv => hP (Nat.mem_primeFactors.mpr ⟨hp, hdiv, hd⟩)⟩
    simp only [smoothMask_apply, mem_coe, hEq]
  have hSum : (∑ d ∈ S.filter (fun d : ℕ => Y < (d : ℝ)), smoothMask (P : Set ℕ) d / (d : ℝ)) =
      ∑ d ∈ U.filter (fun d : ℕ => Y < (d : ℝ)), (d : ℝ)⁻¹ := by
    simp only [U, filter_filter, sum_filter]
    refine sum_congr rfl fun d _ => ?_
    simp only [hMask]
    by_cases hy : Y < (d : ℝ) <;> by_cases hf : d ∈ Nat.factoredNumbers P <;> simp [hy, hf, one_div]
  rw [hSum]
  exact factored_reciprocal_tail_le_eulerProduct U P hY hσ hσ' hU

end Goldbach.Dyadic2k.HighModulus
end

/- Source module ABLRoughEulerBudget

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Finset

noncomputable section

private theorem abl_inv_one_sub_le_exp {x : ℝ} (hx : 0 ≤ x) (hmax : x ≤ 3 / 4) :
    (1 - x)⁻¹ ≤ Real.exp (4 * x) := by
  have hb : 0 < 1 - x := by linarith
  have he : (1 - x)⁻¹ - 1 = x / (1 - x) := by
    rw [← one_div, sub_eq_iff_eq_add]
    field_simp
    ring
  rw [← Real.exp_log (inv_pos.mpr hb)]
  apply Real.exp_le_exp.mpr
  refine (Real.log_le_sub_one_of_pos (inv_pos.mpr hb)).trans ?_
  rw [he, div_le_iff₀ hb]
  nlinarith [mul_nonneg hx (show 0 ≤ 3 - 4 * x by linarith)]

private theorem abl_prime_rpow_le_three_quarter {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : σ ≤ 1 / 2) :
    (p : ℝ) ^ (σ - 1) ≤ 3 / 4 := by
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  calc
    _ ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos (by norm_num) hp₂ (by norm_num)
    _ ≤ _ := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow, ← one_div,
        div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
      have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      nlinarith [Real.sqrt_nonneg (2 : ℝ)]

  
theorem abl_roughRankinEuler_le {z : ℕ} (hz : 2 ≤ z) (j : ℕ) {σ : ℝ}
    (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1 / 2) (hlog : σ * Real.log (z : ℝ) ≤ 1) :
    (∏ p ∈ Nat.primesLE z ∪ j.primeFactors, (1 - (p : ℝ) ^ (σ - 1))⁻¹) ≤
      Real.exp (4 * Real.exp 1 * ((∑ p ∈ Nat.primesLE z, (p : ℝ)⁻¹) + (j.primeFactors.card : ℝ) / (z : ℝ))) := by
  classical
  let Y (p : ℕ) : ℝ := (p : ℝ) ^ (σ - 1)
  have hzR : (0 : ℝ) < z := by exact_mod_cast zero_lt_two.trans_le hz
  have hzExp : (z : ℝ) ^ (σ - 1) ≤ Real.exp 1 / (z : ℝ) := by
    rw [Real.rpow_sub hzR, Real.rpow_one]
    apply div_le_div_of_nonneg_right _ hzR.le
    rw [Real.rpow_def_of_pos hzR, mul_comm (Real.log (z : ℝ))]
    exact Real.exp_le_exp.mpr hlog
  let P := Nat.primesLE z
  let Q := j.primeFactors \ P
  let F (p : ℕ) : ℝ := (1 - Y p)⁻¹
  let M : ℝ := 4 * Real.exp 1
  have hQ (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ z < p := by
    have hp₀ := (Nat.mem_primeFactors.mp (mem_sdiff.mp hp).1).1
    exact ⟨hp₀, lt_of_not_ge fun hpz => (mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨hpz, hp₀⟩)⟩
  have hsmall : (∏ p ∈ P, F p) ≤ Real.exp (M * ∑ p ∈ P, (p : ℝ)⁻¹) := by
    have hf : P.filter Nat.Prime = P := filter_eq_self.mpr fun p hp => (Nat.mem_primesLE.mp hp).2
    have h := abl_smoothMask_eulerProduct_le P hzR hσ hσ₁ hlog
      (fun p hp => by exact_mod_cast (Nat.mem_primesLE.mp hp).1)
    simpa only [hf] using h
  have hlarge : (∏ p ∈ Q, F p) ≤ Real.exp (M * (j.primeFactors.card : ℝ) / (z : ℝ)) := by
    calc
      _ ≤ ∏ p ∈ Q, Real.exp (M / (z : ℝ)) := by
        apply prod_le_prod₀
        · intro p hp
          exact inv_nonneg.mpr (by linarith [abl_prime_rpow_le_three_quarter (hQ p hp).1 hσ₁])
        · intro p hp
          have h := (Real.rpow_le_rpow_of_nonpos hzR (show (z : ℝ) ≤ (p : ℝ) by exact_mod_cast (hQ p hp).2.le)
            (by linarith : σ - 1 ≤ 0)).trans hzExp
          refine (abl_inv_one_sub_le_exp (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (abl_prime_rpow_le_three_quarter (hQ p hp).1 hσ₁)).trans ?_
          apply Real.exp_le_exp.mpr
          dsimp only [M]
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left h (by norm_num)
      _ ≤ _ := by
        rw [← Real.exp_sum, sum_const, nsmul_eq_mul]
        apply Real.exp_le_exp.mpr
        have hc : (Q.card : ℝ) ≤ j.primeFactors.card := by
          exact_mod_cast card_le_card (sdiff_subset (s := j.primeFactors) (t := P))
        have hM : 0 ≤ M / (z : ℝ) := by dsimp only [M]; positivity
        exact (mul_le_mul_of_nonneg_right hc hM).trans_eq (by ring)
  have hEq : P ∪ j.primeFactors = P ∪ Q := by ext p; simp [Q]
  have hd : Disjoint P Q := by
    refine disjoint_left.mpr fun p hp hp' => ?_
    exact (mem_sdiff.mp hp').2 hp
  change (∏ p ∈ P ∪ j.primeFactors, F p) ≤ Real.exp (M * _)
  rw [hEq, prod_union hd, mul_add, Real.exp_add, ← mul_div_assoc]
  apply mul_le_mul hsmall hlarge
  · apply prod_nonneg
    intro p hp
    exact inv_nonneg.mpr (by linarith [abl_prime_rpow_le_three_quarter (hQ p hp).1 hσ₁])
  · exact Real.exp_nonneg _

theorem abl_primeFactors_card_le_log {j : ℕ} (hj : 0 < j) :
    (j.primeFactors.card : ℝ) ≤ Real.log (j : ℝ) / Real.log 2 := by
  have hprod : 2 ^ j.primeFactors.card ≤ j := by
    rw [← prod_const]
    calc
      _ ≤ ∏ p ∈ j.primeFactors, p := prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ j := Nat.le_of_dvd hj (Nat.prod_primeFactors_dvd j)
  rw [le_div_iff₀ (Real.log_pos (by norm_num))]
  have h := Real.log_le_log (show 0 < (2 : ℝ) ^ j.primeFactors.card by positivity)
    (show (2 : ℝ) ^ j.primeFactors.card ≤ j by exact_mod_cast hprod)
  simpa only [Real.log_pow] using h

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module ABLRoughPlainTwist

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable section

private theorem abl_character_full_period_zero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) : (∑ n ∈ range q, χ (n : ZMod q)) = 0 := by
  calc
    _ = ∑ i : Fin q, χ ((i.val : ℕ) : ZMod q) := (Fin.sum_univ_eq_sum_range (fun n : ℕ => χ (n : ZMod q)) q).symm
    _ = ∑ v : ZMod q, χ v := by
      refine Fintype.sum_equiv (ZMod.finEquiv q).toEquiv _ _ fun i => ?_
      cases q with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ q =>
          congr 1
          apply ZMod.val_injective (q + 1)
          rw [ZMod.val_natCast_of_lt i.isLt]
          rfl
    _ = 0 := MulChar.sum_eq_zero_of_ne_one hχ

 
 
theorem abl_norm_nonprincipal_plain_prefix_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (X : ℕ) :
    ‖∑ n ∈ Ioc 0 X, χ (n : ZMod q)‖ ≤ q := by
  let f (n : ℕ) := χ (n : ZMod q)
  have hp : (∑ n ∈ range q, f (n + 1)) = 0 := by
    have h₁ := sum_range_succ f q
    have h₂ := sum_range_succ' f q
    have hq : f q = f 0 := by simp [f]
    rw [hq, abl_character_full_period_zero χ hχ, zero_add] at h₁
    exact add_right_cancel (h₂.symm.trans (h₁.trans (zero_add _).symm))
  have hperiod (n : ℕ) : f (q + n + 1) = f (n + 1) := by simp [f, Nat.cast_add]
  have hle (L : ℕ) : ‖∑ n ∈ range L, f (n + 1)‖ ≤ q := by
    induction L using Nat.strong_induction_on with
    | ind L ih =>
        by_cases hq : q ≤ L
        · have hL : L = q + (L - q) := by omega
          rw [hL, sum_range_add (fun n => f (n + 1)), hp, zero_add]
          simp only [hperiod]
          exact ih (L - q) (by have hpq := NeZero.pos q; omega)
        · calc
            _ ≤ ∑ n ∈ range L, ‖f (n + 1)‖ := norm_sum_le _ _
            _ ≤ ∑ _ ∈ range L, (1 : ℝ) := sum_le_sum fun n _ => DirichletCharacter.norm_le_one χ _
            _ ≤ _ := by simp only [sum_const, nsmul_eq_mul, card_range, mul_one]; exact_mod_cast le_of_lt (lt_of_not_ge hq)
  have hI : Ioc 0 X = Ico 1 (X + 1) := by
    ext n
    simp only [mem_Ioc, mem_Ico]
    omega
  rw [hI, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simpa only [Nat.add_comm 1] using hle X

private theorem abl_norm_plain_prefix_le {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) :
    ‖∑ n ∈ Ioc 0 X, χ (n : ZMod q)‖ ≤ X := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => (1 : ℝ)) fun n _ =>
    DirichletCharacter.norm_le_one χ _).trans_eq ?_)
  simp [Nat.card_Ioc]

theorem abl_roughPlainTwist_prefix_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (P : Set ℕ) (X : ℕ) :
    (∑ n ∈ Ioc 0 X, (roughMask P n : ℂ) * χ (n : ZMod q)) =
      ∑ d ∈ Ioc 0 X, (smoothMask P d : ℂ) * (μ d : ℂ) * χ (d : ZMod q) *
        ∑ n ∈ Ioc 0 (X / d), χ (n : ZMod q) := by
  let M : ArithmeticFunction ℂ := ⟨fun n => (smoothMask P n : ℂ) * (μ n : ℂ) * χ (n : ZMod q), by simp⟩
  let Z : ArithmeticFunction ℂ := ⟨fun n => if n = 0 then 0 else χ (n : ZMod q), by simp⟩
  have hpoint (n : ℕ) : (roughMask P n : ℂ) * χ (n : ZMod q) = (M * Z) n := by
    rw [← zeta_moebius_smoothMask P, mul_comm (ArithmeticFunction.zeta : ArithmeticFunction ℝ)]
    simp only [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, sum_mul]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hprod, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    have hp₀ : p.2 ≠ 0 := fun he => hn (by simpa [he] using hprod.symm)
    rw [← hprod, Nat.cast_mul, map_mul]
    change (↑(((μ p.1 : ℤ) : ℝ) * smoothMask P p.1) * (ArithmeticFunction.zeta p.2 : ℂ)) *
      (χ (p.1 : ZMod q) * χ (p.2 : ZMod q)) =
      ((smoothMask P p.1 : ℂ) * (μ p.1 : ℂ) * χ (p.1 : ZMod q)) *
        (if p.2 = 0 then 0 else χ (p.2 : ZMod q))
    simp only [ite_eq_right hp₀, ArithmeticFunction.zeta_apply, Complex.ofReal_mul, Complex.ofReal_intCast]
    simp only [Nat.cast_one, mul_one]
    ring
  calc
    _ = ∑ n ∈ Ioc 0 X, (M * Z) n := sum_congr rfl fun n _ => hpoint n
    _ = ∑ d ∈ Ioc 0 X, M d * ∑ n ∈ Ioc 0 (X / d), Z n := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum M Z X
    _ = _ := by
      refine sum_congr rfl fun d _ => congrArg (M d * ·) ?_
      exact sum_congr rfl fun n hn => ite_eq_right (mem_Ioc.mp hn).1.ne'

 
 
theorem abl_roughPlainTwist_prefix_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (P : Set ℕ) {A X : ℕ} (hAX : A ≤ X) :
    ‖∑ n ∈ Ioc 0 X, (roughMask P n : ℂ) * χ (n : ZMod q)‖ ≤
      (q : ℝ) * A + (X : ℝ) * ∑ d ∈ Ioc A X, smoothMask P d / (d : ℝ) := by
  rw [abl_roughPlainTwist_prefix_eq]
  let F (d : ℕ) : ℂ := (smoothMask P d : ℂ) * (μ d : ℂ) * χ (d : ZMod q) *
    ∑ n ∈ Ioc 0 (X / d), χ (n : ZMod q)
  have hmask (d : ℕ) : 0 ≤ smoothMask P d ∧ smoothMask P d ≤ 1 := by
    rw [smoothMask_apply]
    split_ifs <;> norm_num
  have hb (d : ℕ) : ‖(smoothMask P d : ℂ) * (μ d : ℂ) * χ (d : ZMod q)‖ ≤ smoothMask P d := by
    have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hmask d).1]
    exact (mul_le_of_le_one_right (mul_nonneg (hmask d).1 (norm_nonneg _))
      (DirichletCharacter.norm_le_one χ _)).trans (mul_le_of_le_one_right (hmask d).1 hμ)
  have hSplit : (∑ d ∈ Ioc 0 X, F d) = (∑ d ∈ Ioc 0 A, F d) + ∑ d ∈ Ioc A X, F d := by
    have he : Ioc A X = Ioc 0 X \ Ioc 0 A := by ext d; simp only [mem_Ioc, mem_sdiff]; omega
    rw [he, add_comm]
    exact (sum_sdiff (Ioc_subset_Ioc_right hAX)).symm
  change ‖∑ d ∈ Ioc 0 X, F d‖ ≤ _
  rw [hSplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => (q : ℝ)) fun d _ => ?_).trans_eq ?_)
    · simp only [F, norm_mul] at ⊢
      have hb' := (hb d).trans (hmask d).2
      rw [norm_mul, norm_mul] at hb'
      exact (mul_le_mul hb' (abl_norm_nonprincipal_plain_prefix_le χ hχ (X / d)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · simp [Nat.card_Ioc, mul_comm]
  · rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
    dsimp only [F]
    rw [norm_mul]
    calc
      _ ≤ smoothMask P d * (X / d : ℕ) := mul_le_mul (hb d) (abl_norm_plain_prefix_le χ (X / d)) (norm_nonneg _) (hmask d).1
      _ ≤ smoothMask P d * ((X : ℝ) / d) := mul_le_mul_of_nonneg_left Nat.cast_div_le (hmask d).1
      _ = _ := by ring

  
theorem abl_roughPlainTwist_euler_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (P : Finset ℕ) {A X : ℕ} (hA : 0 < A) (hAX : A ≤ X)
    {w σ : ℝ} (hw : 0 < w) (hσ : 0 ≤ σ) (hσ' : σ ≤ 1 / 2)
    (hLog : σ * Real.log w ≤ 1) (hP : ∀ p ∈ P, (p : ℝ) ≤ w) :
    ‖∑ n ∈ Ioc 0 X, (roughMask (P : Set ℕ) n : ℂ) * χ (n : ZMod q)‖ ≤
      (q : ℝ) * A + (X : ℝ) * ((A : ℝ) ^ (-σ) *
        Real.exp (4 * Real.exp 1 * ∑ p ∈ P.filter Nat.Prime, (p : ℝ)⁻¹)) := by
  have hA' : 0 < (A : ℝ) := by exact_mod_cast hA
  have ht := abl_smoothMask_reciprocal_tail_le (Ioc A X) P hA' hσ (by linarith)
  have hfilter : (Ioc A X).filter (fun d : ℕ => (A : ℝ) < (d : ℝ)) = Ioc A X :=
    filter_eq_self.mpr fun d hd => by exact_mod_cast (mem_Ioc.mp hd).1
  rw [hfilter] at ht
  have he := abl_smoothMask_eulerProduct_le P hw hσ hσ' hLog hP
  exact (abl_roughPlainTwist_prefix_le χ hχ (P : Set ℕ) hAX).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (ht.trans (mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hA'.le _))) (Nat.cast_nonneg X)))

 

 
theorem abl_roughPlainTwist_log_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (P : Finset ℕ) {A X : ℕ} (hA : 0 < A) (hAX : A ≤ X)
    {H a : ℝ} (hH : 1 < H) (ha : 0 < a) (B J : ℕ) :
    let L := Real.log H
    let U := Real.log L
    let σ := U ^ 2 / L
    let w := Real.exp (L / U ^ 2)
    0 < U → σ ≤ 1 / 2 → (B + J : ℝ) ≤ a * U →
    a * L ≤ Real.log (A : ℝ) → (q : ℝ) * A ≤ (X : ℝ) / L ^ J →
    (∀ p ∈ P, (p : ℝ) ≤ w) →
    4 * Real.exp 1 * (∑ p ∈ P.filter Nat.Prime, (p : ℝ)⁻¹) ≤ (B : ℝ) * U →
    ‖∑ n ∈ Ioc 0 X, (roughMask (P : Set ℕ) n : ℂ) * χ (n : ZMod q)‖ ≤ 2 * (X : ℝ) / L ^ J := by
  intro L U σ w hU hσ₁ hLarge hLogA hQA hP hHarm
  have hL : 0 < L := Real.log_pos hH
  have hA' : 0 < (A : ℝ) := by exact_mod_cast hA
  have hσ : 0 ≤ σ := by dsimp only [σ]; positivity
  have hw : 0 < w := Real.exp_pos _
  have hLog : σ * Real.log w ≤ 1 := by
    dsimp only [σ, w]
    rw [Real.log_exp]
    exact le_of_eq (by field_simp [hL.ne', hU.ne'])
  have hE : Real.exp (4 * Real.exp 1 * ∑ p ∈ P.filter Nat.Prime, (p : ℝ)⁻¹) ≤ L ^ B := by
    exact (Real.exp_le_exp.mpr hHarm).trans_eq (by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hL]
      congr 1
      exact mul_comm ..)
  have hTail : (A : ℝ) ^ (-σ) * L ^ B ≤ (L ^ J)⁻¹ := by
    have hGain : (B + J : ℝ) * U ≤ a * U ^ 2 := by
      simpa only [mul_assoc, pow_two] using mul_le_mul_of_nonneg_right hLarge hU.le
    have hσLog : a * U ^ 2 ≤ σ * Real.log (A : ℝ) := by
      calc
        _ = σ * (a * L) := by dsimp only [σ]; field_simp [hL.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hLogA hσ
    rw [← Real.rpow_natCast (x := L), ← Real.rpow_natCast (x := L), ← Real.rpow_neg hL.le,
      Real.rpow_def_of_pos hA', Real.rpow_def_of_pos hL, Real.rpow_def_of_pos hL, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change Real.log (A : ℝ) * (-σ) + U * (B : ℝ) ≤ U * (-(J : ℝ))
    linarith only [hσLog, hGain]
  refine (abl_roughPlainTwist_euler_le χ hχ P hA hAX hw hσ hσ₁ hLog hP).trans ?_
  calc
    _ ≤ (X : ℝ) / L ^ J + (X : ℝ) * ((L ^ J)⁻¹) := add_le_add hQA
      (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hE (Real.rpow_nonneg hA'.le _)).trans hTail) (Nat.cast_nonneg X))
    _ = _ := by ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module ABLSharpTwistPartialSummation

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Finset

 
 
theorem abl_norm_abel_monotone_le (f : ℕ → ℂ) (g : ℕ → ℝ) (n : ℕ) {M : ℝ}
    (hM : 0 ≤ M) (hg : Monotone g) (hg₀ : 0 ≤ g 0)
    (hf : ∀ i ≤ n, ‖∑ j ∈ range (i + 1), f j‖ ≤ M) :
    ‖∑ i ∈ range (n + 1), g i • f i‖ ≤ 2 * g n * M := by
  let F (i : ℕ) := ∑ j ∈ range (i + 1), f j
  have he : (∑ i ∈ range (n + 1), g i • f i) =
      g n • F n - ∑ i ∈ range n, (g (i + 1) - g i) • F i := by
    simpa only [F, Nat.add_sub_cancel] using sum_range_by_parts g f (n + 1)
  have ht (k : ℕ) : ∑ i ∈ range k, (g (i + 1) - g i) = g k - g 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; ring
  have hgn : 0 ≤ g n := hg₀.trans (hg (Nat.zero_le _))
  rw [he]
  calc
    _ ≤ ‖g n • F n‖ + ‖∑ i ∈ range n, (g (i + 1) - g i) • F i‖ := norm_sub_le _ _
    _ ≤ ‖g n • F n‖ + ∑ i ∈ range n, ‖(g (i + 1) - g i) • F i‖ := add_le_add le_rfl (norm_sum_le _ _)
    _ ≤ g n * M + ∑ i ∈ range n, (g (i + 1) - g i) * M := by
      apply add_le_add
      · rw [norm_smul, Real.norm_of_nonneg hgn]
        exact mul_le_mul_of_nonneg_left (hf n le_rfl) hgn
      · refine sum_le_sum fun i hi => ?_
        have hi₀ := sub_nonneg.mpr (hg (Nat.le_succ i))
        rw [norm_smul, Real.norm_of_nonneg hi₀]
        exact mul_le_mul_of_nonneg_left (hf i (mem_range.mp hi).le) hi₀
    _ ≤ _ := by
      rw [← sum_mul, ht]
      nlinarith [mul_nonneg hg₀ hM]

private theorem abl_sum_Ioc_shift {A X : ℕ} (f : ℕ → ℂ) :
    (∑ n ∈ Ioc A X, f n) = ∑ n ∈ range (X - A), f (A + 1 + n) := by
  have he : Ioc A X = Ico (A + 1) (X + 1) := by
    ext n
    simp only [mem_Ioc, mem_Ico]
    omega
  rw [he, sum_Ico_eq_sum_range]
  congr 1
  exact congrArg range (Nat.succ_sub_succ_eq_sub X A)

 
 
theorem abl_norm_logWeighted_interval_le {A X : ℕ} (f : ℕ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ Y : ℕ, A < Y → Y ≤ X → ‖∑ n ∈ Ioc A Y, f n‖ ≤ M) :
    ‖∑ n ∈ Ioc A X, Real.log (n : ℝ) • f n‖ ≤ 2 * Real.log (X : ℝ) * M := by
  by_cases hAX : A < X
  · let N := X - A - 1
    have hN : X - A = N + 1 := by dsimp only [N]; omega
    let F (n : ℕ) := f (A + 1 + n)
    let G (n : ℕ) := Real.log ((A + 1 + n : ℕ) : ℝ)
    have hG : Monotone G := by
      intro i j hij
      apply Real.log_le_log (by positivity)
      exact_mod_cast Nat.add_le_add_left hij (A + 1)
    have hG₀ : 0 ≤ G 0 := Real.log_natCast_nonneg _
    have hF (i : ℕ) (hi : i ≤ N) : ‖∑ j ∈ range (i + 1), F j‖ ≤ M := by
      have he : A + 1 + i - A = i + 1 := by omega
      simpa only [F, abl_sum_Ioc_shift, he] using hf (A + 1 + i) (by omega)
        (by dsimp only [N] at hi; omega)
    rw [abl_sum_Ioc_shift, hN]
    have hEnd : A + 1 + N = X := by dsimp only [N]; omega
    simpa only [F, G, hEnd] using abl_norm_abel_monotone_le F G N hM hG hG₀ hF
  · have he : Ioc A X = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      have h := mem_Ioc.mp hn
      omega
    rw [he, sum_empty, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.log_natCast_nonneg X)) hM

end Goldbach.Dyadic2k.HighModulus
end

/- Source module ABLSiegelWalfiszConvolution

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Finset

noncomputable section

def ablBoxWeight (S T : Finset ℕ) (f g : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ x ∈ S, ∑ y ∈ T, if x * y = n then f x * g y else 0

 
 
theorem abl_coprimeCharacterMoment_mask_mul {d j r : ℕ} (χ : DirichletCharacter ℂ d)
    (I : Finset ℕ) (f : ℕ → ℂ) :
    coprimeCharacterMoment χ j I (fun n => if n.Coprime r then f n else 0) =
      coprimeCharacterMoment χ (j * r) I f := by
  classical
  simp only [coprimeCharacterMoment, sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases hj : n.Coprime j <;> by_cases hr : n.Coprime r
  · rw [ite_eq_left hj, ite_eq_left hr, ite_eq_left (Nat.coprime_mul_iff_right.mpr ⟨hj, hr⟩)]
  · rw [ite_eq_left hj, ite_eq_right hr, ite_eq_right (fun h => hr (Nat.coprime_mul_iff_right.mp h).2), zero_mul]
  · rw [ite_eq_right hj, ite_eq_right (fun h => hj (Nat.coprime_mul_iff_right.mp h).1)]
  · rw [ite_eq_right hj, ite_eq_right (fun h => hj (Nat.coprime_mul_iff_right.mp h).1)]

theorem abl_Ioc_inter_Ioc (A X B Y : ℕ) : Ioc A X ∩ Ioc B Y = Ioc (max A B) (min X Y) := by
  ext n
  simp only [mem_inter, mem_Ioc, max_lt_iff, le_min_iff]
  tauto

private theorem abl_mul_mem_Ioc_iff {x y A X : ℕ} (hx : 0 < x) :
    x * y ∈ Ioc A X ↔ y ∈ Ioc (A / x) (X / x) := by
  have hlo : y ≤ A / x ↔ y * x ≤ A := Nat.le_div_iff_mul_le hx
  have hhi : y ≤ X / x ↔ y * x ≤ X := Nat.le_div_iff_mul_le hx
  simp only [mem_Ioc]
  rw [← not_le, ← not_le]
  simpa only [mul_comm x y] using and_congr (not_congr hlo.symm) hhi.symm

 

 
theorem abl_coprimeCharacterMoment_boxWeight_eq {d j A X : ℕ} (χ : DirichletCharacter ℂ d)
    (S T : Finset ℕ) (f g : ℕ → ℂ) (hS : ∀ x ∈ S, 0 < x) :
    coprimeCharacterMoment χ j (Ioc A X) (ablBoxWeight S T f g) =
      ∑ x ∈ S.filter (fun x => x.Coprime j), f x * χ (x : ZMod d) *
        coprimeCharacterMoment χ j (T ∩ Ioc (A / x) (X / x)) g := by
  classical
  let U := (Ioc A X).filter (fun n => n.Coprime j)
  let F (x y n : ℕ) : ℂ := (if x * y = n then f x * g y else 0) * χ (n : ZMod d)
  have he (x y : ℕ) : (∑ n ∈ U, F x y n) =
      if x * y ∈ U then f x * g y * χ ((x * y : ℕ) : ZMod d) else 0 := by
    simp only [F, ite_mul, zero_mul]
    rw [show (fun n : ℕ => if x * y = n then f x * g y * χ (n : ZMod d) else 0) =
      (fun n : ℕ => if n = x * y then f x * g y * χ (n : ZMod d) else 0) by
        funext n
        by_cases h : x * y = n
        · simp [h]
        · simp [h, Ne.symm h]]
    rw [sum_ite_eq']
  have hT (x : ℕ) : T ∩ Ioc (A / x) (X / x) = T.filter (fun y => y ∈ Ioc (A / x) (X / x)) := by
    ext y
    simp
  change (∑ n ∈ U, ablBoxWeight S T f g n * χ (n : ZMod d)) = _
  calc
    _ = ∑ n ∈ U, ∑ x ∈ S, ∑ y ∈ T, F x y n := by
      simp only [ablBoxWeight, sum_mul, F]
    _ = ∑ x ∈ S, ∑ y ∈ T, ∑ n ∈ U, F x y n := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_comm
    _ = _ := by
      simp only [he, coprimeCharacterMoment, hT, filter_filter, sum_filter]
      refine sum_congr rfl fun x hx => ?_
      by_cases hcop : x.Coprime j
      · rw [ite_eq_left hcop, mul_sum]
        refine sum_congr rfl fun y _ => ?_
        have hprod : x * y ∈ U ↔ y ∈ Ioc (A / x) (X / x) ∧ y.Coprime j := by
          simp only [U, mem_filter, abl_mul_mem_Ioc_iff (hS x hx), Nat.coprime_mul_iff_left]
          exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hcop, h.2⟩⟩
        by_cases hy : y ∈ Ioc (A / x) (X / x) ∧ y.Coprime j
        · rw [ite_eq_left (hprod.mpr hy), ite_eq_left hy, Nat.cast_mul, map_mul]
          ring
        · rw [ite_eq_right (fun ht => hy (hprod.mp ht)), ite_eq_right hy, mul_zero]
      · rw [ite_eq_right hcop]
        refine sum_eq_zero fun y _ => ?_
        rw [ite_eq_right]
        intro hp
        exact hcop (Nat.coprime_mul_iff_left.mp (mem_filter.mp hp).2).1

 
 
theorem abl_coprimeCharacterMoment_boxWeight_le {d j A X : ℕ} (χ : DirichletCharacter ℂ d)
    (S T : Finset ℕ) (f g : ℕ → ℂ) (hS : ∀ x ∈ S, 0 < x) {E : ℝ} (hE : 0 ≤ E)
    (hSW : ∀ x ∈ S, ‖coprimeCharacterMoment χ j (T ∩ Ioc (A / x) (X / x)) g‖ ≤ E) :
    ‖coprimeCharacterMoment χ j (Ioc A X) (ablBoxWeight S T f g)‖ ≤ E * ∑ x ∈ S, ‖f x‖ := by
  rw [abl_coprimeCharacterMoment_boxWeight_eq χ S T f g hS]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  apply (sum_le_sum (g := fun x => E * ‖f x‖) ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity))
  intro x hx
  simp only [norm_mul]
  calc
    _ ≤ (‖f x‖ * 1) * E := mul_le_mul (mul_le_mul_of_nonneg_left
      (DirichletCharacter.norm_le_one χ _) (norm_nonneg _)) (hSW x (mem_filter.mp hx).1) (norm_nonneg _) (by positivity)
    _ = _ := by ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module GRHRoughMoebiusEuler

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Finset

theorem grh_abl_roughMoebiusTwist_euler_bound (hGRH : Goldbach.GRH) (J : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (P : Finset ℕ) {A X : ℕ}, 0 < A → A ≤ X →
      ∀ {w σ : ℝ}, 0 < w → 0 ≤ σ → σ ≤ 1 / 2 → σ * Real.log w ≤ 1 →
      (∀ p ∈ P, (p : ℝ) ≤ w) →
      ‖∑ n ∈ Ioc 0 X, (roughMask (P : Set ℕ) n : ℂ) * ablMoebiusTwist χ n‖ ≤
        ((K * Real.log (2 * (q : ℝ)) ^ 2 * X / Real.log (2 * ((X / A : ℕ) : ℝ)) ^ J) +
          (X : ℝ) * (A : ℝ) ^ (-σ)) *
          Real.exp (4 * Real.exp 1 * ∑ p ∈ P.filter Nat.Prime, (p : ℝ)⁻¹) := by
  obtain ⟨K, hK, hB⟩ := grh_abl_roughMoebiusTwist_truncation hGRH J
  refine ⟨K, hK, ?_⟩
  intro q inst χ hχ P A X hA hAX w σ hw hσ hσ' hLog hP
  let F := Real.exp (4 * Real.exp 1 * ∑ p ∈ P.filter Nat.Prime, (p : ℝ)⁻¹)
  let D := K * Real.log (2 * (q : ℝ)) ^ 2 * X / Real.log (2 * ((X / A : ℕ) : ℝ)) ^ J
  have hSub : 1 ≤ X / A := (Nat.le_div_iff_mul_le hA).mpr (by simpa using hAX)
  have hReal : (1 : ℝ) ≤ (X / A : ℕ) := by exact_mod_cast hSub
  have hLog' : 0 ≤ Real.log (2 * ((X / A : ℕ) : ℝ)) := Real.log_nonneg (by linarith)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hA' : 0 < (A : ℝ) := by exact_mod_cast hA
  have hFirst := abl_smoothMask_reciprocal_tail_le (Ioc 0 A) P (Y := (1 / 2 : ℝ)) (σ := 0)
    (by norm_num) le_rfl (by norm_num)
  have hAll : (Ioc 0 A).filter (fun d : ℕ => (1 / 2 : ℝ) < (d : ℝ)) = Ioc 0 A := by
    apply filter_eq_self.mpr
    intro d hd
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (mem_Ioc.mp hd).1
    linarith
  rw [hAll, neg_zero, Real.rpow_zero, one_mul] at hFirst
  have hFirst' := hFirst.trans (abl_smoothMask_eulerProduct_le P hw (σ := 0) le_rfl (by norm_num) (by norm_num) hP)
  have hSecond := abl_smoothMask_reciprocal_tail_le (Ioc A X) P hA' hσ (hσ'.trans_lt (by norm_num : (1 / 2 : ℝ) < 1))
  have hAll' : (Ioc A X).filter (fun d : ℕ => (A : ℝ) < (d : ℝ)) = Ioc A X := by
    exact filter_eq_self.mpr fun d hd => by exact_mod_cast (mem_Ioc.mp hd).1
  rw [hAll'] at hSecond
  have hSecond' := hSecond.trans (mul_le_mul_of_nonneg_left (abl_smoothMask_eulerProduct_le P hw hσ hσ' hLog hP)
    (Real.rpow_nonneg hA'.le _))
  refine (hB q χ hχ (P : Set ℕ) hA hAX).trans ((add_le_add
    (mul_le_mul_of_nonneg_left hFirst' hD) (mul_le_mul_of_nonneg_left hSecond' (Nat.cast_nonneg X))).trans_eq ?_)
  change D * F + (X : ℝ) * ((A : ℝ) ^ (-σ) * F) = _
  ring

 
 
theorem grh_abl_roughMoebiusTwist_log_bound (hGRH : Goldbach.GRH) (J B : ℕ)
    {a D : ℝ} (ha : 0 < a) (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (P : Finset ℕ) {A X : ℕ}, 0 < A → A ≤ X →
      ∀ H : ℝ, 1 < H →
      let L := Real.log H
      let U := Real.log L
      let σ := U ^ 2 / L
      let w := Real.exp (L / U ^ 2)
      0 < U → σ ≤ 1 / 2 → (B + J : ℝ) ≤ a * U →
      a * L ≤ Real.log (A : ℝ) → a * L ≤ Real.log (2 * ((X / A : ℕ) : ℝ)) →
      Real.log (2 * (q : ℝ)) ≤ D * L →
      (∀ p ∈ P, (p : ℝ) ≤ w) →
      4 * Real.exp 1 * (∑ p ∈ P.filter Nat.Prime, (p : ℝ)⁻¹) ≤ (B : ℝ) * U →
      ‖∑ n ∈ Ioc 0 X, (roughMask (P : Set ℕ) n : ℂ) * ablMoebiusTwist χ n‖ ≤
        K * X / L ^ J := by
  let J₀ := B + J + 2
  obtain ⟨C, hC, hBound⟩ := grh_abl_roughMoebiusTwist_euler_bound hGRH J₀
  refine ⟨C * D ^ 2 / a ^ J₀ + 1, by positivity, ?_⟩
  intro q inst χ hχ P A X hA hAX H hH L U σ w hU hσ' hLarge hLogA hLogX hLogq hP hHarm
  have hL : 0 < L := Real.log_pos hH
  have hA' : 0 < (A : ℝ) := by exact_mod_cast hA
  have hX' : 0 ≤ (X : ℝ) := Nat.cast_nonneg X
  have hq : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg (by
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.pos q)
    linarith)
  have hσ : 0 ≤ σ := by dsimp only [σ]; positivity
  have hw : 0 < w := Real.exp_pos _
  have hProd : σ * Real.log w ≤ 1 := by
    dsimp only [σ, w]
    rw [Real.log_exp]
    exact le_of_eq (by field_simp [hL.ne', hU.ne'])
  have hExp : Real.exp (4 * Real.exp 1 * ∑ p ∈ P.filter Nat.Prime, (p : ℝ)⁻¹) ≤ L ^ B := by
    exact (Real.exp_le_exp.mpr hHarm).trans_eq (by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hL]
      congr 1
      exact mul_comm _ _)
  have h₁ : C * Real.log (2 * (q : ℝ)) ^ 2 * X / Real.log (2 * ((X / A : ℕ) : ℝ)) ^ J₀ ≤
      C * (D * L) ^ 2 * X / (a * L) ^ J₀ := by
    have ht : 0 < a * L := mul_pos ha hL
    exact div_le_div₀ (by positivity) (by gcongr) (pow_pos ht _) (pow_le_pow_left₀ ht.le hLogX _)
  have h₂ : (A : ℝ) ^ (-σ) * L ^ B ≤ (L ^ J)⁻¹ := by
    have hσLog : a * U ^ 2 ≤ σ * Real.log (A : ℝ) := by
      calc
        _ = σ * (a * L) := by dsimp only [σ]; field_simp [hL.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hLogA hσ
    have hGain : (B + J : ℝ) * U ≤ a * U ^ 2 := by
      simpa only [mul_assoc, pow_two] using mul_le_mul_of_nonneg_right hLarge hU.le
    rw [← Real.rpow_natCast (x := L), ← Real.rpow_natCast (x := L), ← Real.rpow_neg hL.le,
      Real.rpow_def_of_pos hA', Real.rpow_def_of_pos hL, Real.rpow_def_of_pos hL, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change Real.log (A : ℝ) * (-σ) + U * (B : ℝ) ≤ U * (-(J : ℝ))
    linarith only [hσLog, hGain]
  refine (hBound q χ hχ P hA hAX hw hσ hσ' hProd hP).trans ?_
  calc
    _ ≤ (C * (D * L) ^ 2 * X / (a * L) ^ J₀ + (X : ℝ) * (A : ℝ) ^ (-σ)) * L ^ B := by
      exact mul_le_mul (add_le_add h₁ le_rfl) hExp (Real.exp_nonneg _) (by positivity)
    _ = (C * D ^ 2 / a ^ J₀) * X / L ^ J + (X : ℝ) * ((A : ℝ) ^ (-σ) * L ^ B) := by
      rw [add_mul, mul_pow, mul_pow]
      congr 1
      · dsimp only [J₀]
        simp only [pow_add]
        field_simp
      · ring
    _ ≤ _ := by
      rw [add_mul, add_div, one_mul, div_eq_mul_inv (X : ℝ)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ hX')

end Goldbach.Dyadic2k.HighModulus
end

/- Source module ABLRoughSWAsymptotic

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Finset Filter ErdosStraus.PrimeEstimates.Mertens
open scoped ArithmeticFunction.Moebius

noncomputable section

private theorem abl_primesLE_harmonic_eq (w : ℝ) :
    (∑ p ∈ Nat.primesLE ⌊w⌋₊, (p : ℝ)⁻¹) = primeReciprocalSum ⌊w⌋₊ := by
  have he : Nat.primesLE ⌊w⌋₊ = primesUpTo ⌊w⌋₊ := by
    ext p
    simp [Nat.mem_primesLE, mem_primesUpTo, and_comm]
  simp [he, primeReciprocalSum, one_div]

theorem abl_eventually_roughPrime_harmonic : ∃ B : ℕ, ∀ᶠ H : ℝ in atTop,
    (∀ p ∈ Nat.primesLE (ablRoughPrimeBound H), (p : ℝ) ≤ ablRoughCutoff H) ∧
      4 * Real.exp 1 * (∑ p ∈ (Nat.primesLE (ablRoughPrimeBound H)).filter Nat.Prime, (p : ℝ)⁻¹) ≤
        (B : ℝ) * Real.log (Real.log H) := by
  obtain ⟨C, hC, hM⟩ := mertensSecond
  let T := |mertensSecondConstant| + C / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hT : 0 ≤ T := add_nonneg (abs_nonneg _) (div_nonneg hC.le hlog2.le)
  obtain ⟨B, hB⟩ := exists_nat_gt (4 * Real.exp 1 * (1 + T))
  refine ⟨B, ?_⟩
  have hw := abl_eventually_logPower_le_roughCutoff 0 (C := 2) (by norm_num)
  have hU := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1
  filter_upwards [hw, hU, eventually_gt_atTop (1 : ℝ)] with H hW hU hH
  let w := ablRoughCutoff H
  let P := Nat.primesLE (ablRoughPrimeBound H)
  have hw₂ : 2 ≤ w := by simpa only [pow_zero, mul_one] using hW
  have hw₀ := zero_lt_two.trans_le hw₂
  have hU₀ : 0 < Real.log (Real.log H) := zero_lt_one.trans_le hU
  change 1 ≤ Real.log (Real.log H) at hU
  have hwH : w ≤ H := by
    calc
      _ ≤ Real.exp (Real.log H) := by
        apply Real.exp_le_exp.mpr
        have hden : 1 ≤ Real.log (Real.log H) ^ 2 := one_le_pow₀ hU
        exact div_le_self (Real.log_nonneg hH.le) hden
      _ = H := Real.exp_log (zero_lt_one.trans hH)
  have hlogw : 0 < Real.log w := Real.log_pos (one_lt_two.trans_le hw₂)
  have hsum : (∑ p ∈ P, (p : ℝ)⁻¹) ≤ Real.log (Real.log H) + T := by
    change (∑ p ∈ Nat.primesLE ⌊w⌋₊, (p : ℝ)⁻¹) ≤ _
    rw [abl_primesLE_harmonic_eq]
    have hErr := (abs_le.mp (hM w hw₂)).2
    have hLog := Real.log_le_log hlogw (Real.log_le_log hw₀ hwH)
    have hrem := div_le_div_of_nonneg_left hC.le hlog2 (Real.log_le_log (by norm_num) hw₂)
    unfold T
    linarith [le_abs_self mertensSecondConstant]
  have hP : P.filter Nat.Prime = P := filter_eq_self.mpr fun p hp => (Nat.mem_primesLE.mp hp).2
  refine ⟨?_, ?_⟩
  · intro p hp
    have hle : (p : ℝ) ≤ (ablRoughPrimeBound H : ℕ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).1
    exact hle.trans (Nat.floor_le hw₀.le)
  · change 4 * Real.exp 1 * (∑ p ∈ P.filter Nat.Prime, (p : ℝ)⁻¹) ≤ _
    rw [hP]
    calc
      _ ≤ 4 * Real.exp 1 * (Real.log (Real.log H) + T) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ 4 * Real.exp 1 * ((1 + T) * Real.log (Real.log H)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [mul_nonneg hT (sub_nonneg.mpr hU)]
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hB.le hU₀.le

theorem abl_eventually_roughPrime_omega_budget (G J : ℕ) : ∀ᶠ H : ℝ in atTop,
    0 < ablRoughPrimeBound H ∧ ∀ j : ℕ, 0 < j → (j : ℝ) ≤ H ^ G →
      (j.primeFactors.card : ℝ) / (ablRoughPrimeBound H : ℝ) ≤ (Real.log H ^ J)⁻¹ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := 2 * ((G : ℝ) + 1) / Real.log 2
  have hC : 0 < C := by dsimp only [C]; positivity
  filter_upwards [abl_eventually_logPower_le_roughCutoff (J + 1) hC,
    abl_eventually_logPower_le_roughCutoff 0 (C := 2) (by norm_num),
    eventually_gt_atTop (1 : ℝ)] with H hCut hW hH
  let w := ablRoughCutoff H
  let z := ablRoughPrimeBound H
  let L := Real.log H
  have hL₀ : 0 < L := Real.log_pos hH
  have hw : 2 ≤ w := by simpa only [pow_zero, mul_one] using hW
  have hz : w / 2 ≤ z := by
    have hf := Nat.lt_floor_add_one w
    change w < (z : ℝ) + 1 at hf
    linarith
  have hz₀ : (0 : ℝ) < z := (show 0 < w / 2 by linarith).trans_le hz
  refine ⟨by exact_mod_cast hz₀, ?_⟩
  intro j hj hjH
  have hCard : (j.primeFactors.card : ℝ) ≤ ((G : ℝ) + 1) / Real.log 2 * L := by
    have hlogj := Real.log_le_log (show (0 : ℝ) < j by exact_mod_cast hj) hjH
    rw [Real.log_pow] at hlogj
    refine (abl_primeFactors_card_le_log hj).trans ?_
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hlog2.le
    exact hlogj.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) hL₀.le)
  have hpow : 0 < L ^ J := pow_pos hL₀ _
  rw [← one_div, div_le_div_iff₀ hz₀ hpow, one_mul]
  calc
    _ ≤ (((G : ℝ) + 1) / Real.log 2 * L) * L ^ J := mul_le_mul_of_nonneg_right hCard hpow.le
    _ = (C * L ^ (J + 1)) / 2 := by rw [pow_succ]; unfold C; ring
    _ ≤ w / 2 := div_le_div_of_nonneg_right hCut (by norm_num)
    _ ≤ _ := hz

def ablRoughMobiusCoefficient (H : ℝ) (n : ℕ) : ℂ :=
  (roughMask (Nat.primesLE (ablRoughPrimeBound H) : Set ℕ) n : ℂ) * (μ n : ℂ)

def ablRoughPlainCoefficient (H : ℝ) (n : ℕ) : ℂ :=
  (roughMask (Nat.primesLE (ablRoughPrimeBound H) : Set ℕ) n : ℂ)

 
 
theorem grh_abl_roughMasked_prefix_uniform (hGRH : Goldbach.GRH) {η : ℝ} (hη : 0 < η)
    (u G J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      (q : ℝ) ≤ Real.log H ^ u → ∀ j X : ℕ, 0 < j → (j : ℝ) ≤ H ^ G → H ^ η ≤ (X : ℝ) →
      ‖coprimeCharacterMoment χ j (Ioc 0 X) (ablRoughMobiusCoefficient H)‖ ≤ C * (X : ℝ) / Real.log H ^ J ∧
      ‖coprimeCharacterMoment χ j (Ioc 0 X) (ablRoughPlainCoefficient H)‖ ≤ C * (X : ℝ) / Real.log H ^ J := by
  obtain ⟨B, hB⟩ := abl_eventually_roughPrime_harmonic
  let a : ℝ := η / 4
  have ha : 0 < a := by dsimp only [a]; positivity
  obtain ⟨K, hK, hM⟩ := grh_abl_roughMoebiusTwist_log_bound hGRH J B ha (D := 2) (by norm_num)
  refine ⟨K + 4, by linarith, ?_⟩
  have hLarge := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop ((B + J : ℝ) / a)
  have hUpos := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1
  have hSig := Real.tendsto_log_atTop.eventually
    (abl_eventually_logPower_mul_le_rpow 2 (C := 2) (η := 1) (by norm_num) (by norm_num))
  filter_upwards [hB, hLarge, hUpos, hSig, abl_eventually_roughSW_scales hη u J,
    abl_eventually_roughPrime_omega_budget G J, eventually_gt_atTop (1 : ℝ)] with H hB hLarge hUpos hSig hScale hO hH
  intro q _ χ hχ hq j X hj hjH hX
  let L := Real.log H
  let U := Real.log L
  let σ := U ^ 2 / L
  let z := ablRoughPrimeBound H
  let P := Nat.primesLE z
  have hL : 0 < L := Real.log_pos hH
  have hU : 0 < U := zero_lt_one.trans_le hUpos
  have hσ : σ ≤ 1 / 2 := by
    rw [div_le_iff₀ hL]
    rw [Real.rpow_one] at hSig
    linarith
  have hLg : (B + J : ℝ) ≤ a * U := by
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp hLarge
  obtain ⟨hA, hAX, hLogA, hLogX, hLogq, hqa⟩ := hScale q X (NeZero.pos q) hq hX
  obtain ⟨hP, hHarm⟩ := hB
  obtain ⟨hz, homega⟩ := hO
  have hp := abl_roughPlainTwist_log_le χ hχ P hA hAX hH ha B J hU hσ hLg hLogA hqa hP hHarm
  have hm := hM q χ hχ P hA hAX H hH hU hσ hLg hLogA hLogX hLogq hP hHarm
  change ‖∑ n ∈ Ioc 0 X, (roughMask (P : Set ℕ) n : ℂ) * ((μ n : ℂ) * χ (n : ZMod q))‖ ≤
    K * (X : ℝ) / L ^ J at hm
  have herr : 1 * (X : ℝ) * j.primeFactors.card / (z : ℝ) ≤ (X : ℝ) / L ^ J := by
    rw [one_mul, mul_div_assoc, div_eq_mul_inv (X : ℝ)]
    exact mul_le_mul_of_nonneg_left (homega j hj hjH) (Nat.cast_nonneg _)
  constructor
  · have hμ (n : ℕ) (_ : n ∈ Ioc 0 X) : ‖(μ n : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
    have hB := abl_coprimeCharacterMoment_rough_le_of_unmasked hj hz χ (Ioc 0 X) (fun n => (μ n : ℂ))
      Subset.rfl (by norm_num) hμ (by simpa only [mul_assoc] using hm)
    refine hB.trans ((add_le_add le_rfl herr).trans ?_)
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) X]
  · have h₁ (n : ℕ) (_ : n ∈ Ioc 0 X) : ‖(fun _ : ℕ => (1 : ℂ)) n‖ ≤ 1 := by simp
    have hB := abl_coprimeCharacterMoment_rough_le_of_unmasked hj hz χ (Ioc 0 X) (fun _ => (1 : ℂ))
      Subset.rfl (by norm_num) h₁ (by simpa only [mul_one] using hp)
    unfold ablRoughPlainCoefficient
    simp only [mul_one] at hB
    refine hB.trans ((add_le_add le_rfl herr).trans ?_)
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) X, mul_nonneg hK.le (Nat.cast_nonneg (α := ℝ) X)]

def ablRoughLogCoefficient (H : ℝ) (n : ℕ) : ℂ := (Real.log (n : ℝ) : ℂ) * ablRoughPlainCoefficient H n

private theorem abl_coprimeCharacterMoment_interval_eq_sub {q j A X : ℕ} (hAX : A ≤ X)
    (χ : DirichletCharacter ℂ q) (f : ℕ → ℂ) :
    coprimeCharacterMoment χ j (Ioc A X) f =
      coprimeCharacterMoment χ j (Ioc 0 X) f - coprimeCharacterMoment χ j (Ioc 0 A) f := by
  classical
  let A₁ := (Ioc 0 A).filter (fun n => n.Coprime j)
  let X₁ := (Ioc 0 X).filter (fun n => n.Coprime j)
  have hsub : A₁ ⊆ X₁ := filter_subset_filter _ (Ioc_subset_Ioc_right hAX)
  have he : (Ioc A X).filter (fun n => n.Coprime j) = X₁ \ A₁ := by
    ext n
    constructor
    · intro hn
      obtain ⟨hn, hc⟩ := mem_filter.mp hn
      obtain ⟨hAn, hnX⟩ := mem_Ioc.mp hn
      exact Finset.mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.zero_lt_of_lt hAn, hnX⟩, hc⟩,
        fun h => (not_le_of_gt hAn) (mem_Ioc.mp (mem_filter.mp h).1).2⟩
    · intro hn
      obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hn
      obtain ⟨h₁, hc⟩ := mem_filter.mp h₁
      obtain ⟨hn₀, hnX⟩ := mem_Ioc.mp h₁
      have hAn : A < n := lt_of_not_ge fun hnA => h₂ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hn₀, hnA⟩, hc⟩)
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hAn, hnX⟩, hc⟩
  unfold coprimeCharacterMoment
  rw [he]
  exact eq_sub_of_add_eq (sum_sdiff hsub)

 
 
theorem grh_abl_roughMasked_interval_uniform (hGRH : Goldbach.GRH) {η : ℝ} (hη : 0 < η)
    (u G J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      (q : ℝ) ≤ Real.log H ^ u → ∀ j A X : ℕ, 0 < j → (j : ℝ) ≤ H ^ G →
      H ^ η ≤ (A : ℝ) → A ≤ X → (X : ℝ) ≤ H ^ G →
      ‖coprimeCharacterMoment χ j (Ioc A X) (ablRoughMobiusCoefficient H)‖ ≤ C * (X : ℝ) / Real.log H ^ J ∧
      ‖coprimeCharacterMoment χ j (Ioc A X) (ablRoughPlainCoefficient H)‖ ≤ C * (X : ℝ) / Real.log H ^ J ∧
      ‖coprimeCharacterMoment χ j (Ioc A X) (ablRoughLogCoefficient H)‖ ≤ C * (X : ℝ) / Real.log H ^ J := by
  obtain ⟨K, hK, h⟩ := grh_abl_roughMasked_prefix_uniform hGRH hη u G (J + 1)
  refine ⟨(4 * (G : ℝ) + 4) * K, by positivity, ?_⟩
  filter_upwards [h, Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop (1 : ℝ)] with H h hL hH
  intro q _ χ hχ hq j A X hj hjH hA hAX hXH
  let L := Real.log H
  let C := 2 * K * (X : ℝ) / L ^ (J + 1)
  have hL₀ := zero_lt_one.trans_le hL
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have ht (f : ℕ → ℂ) (hf : ∀ Y : ℕ, A ≤ Y →
      ‖coprimeCharacterMoment χ j (Ioc 0 Y) f‖ ≤ K * (Y : ℝ) / L ^ (J + 1))
      (Y : ℕ) (hAY : A ≤ Y) (hYX : Y ≤ X) :
      ‖coprimeCharacterMoment χ j (Ioc A Y) f‖ ≤ C := by
    rw [abl_coprimeCharacterMoment_interval_eq_sub hAY]
    refine (norm_sub_le _ _).trans ((add_le_add (hf Y hAY) (hf A le_rfl)).trans ?_)
    rw [← add_div, ← mul_add]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hYX' : (Y : ℝ) ≤ X := by exact_mod_cast hYX
    have hAX' : (A : ℝ) ≤ X := by exact_mod_cast hAX
    nlinarith [mul_nonneg hK.le (sub_nonneg.mpr hYX'), mul_nonneg hK.le (sub_nonneg.mpr hAX')]
  have hPre (Y : ℕ) (hAY : A ≤ Y) := h q χ hχ hq j Y hj hjH (hA.trans (by exact_mod_cast hAY))
  have hμ := ht (ablRoughMobiusCoefficient H) (fun Y hAY => (hPre Y hAY).1) X hAX le_rfl
  have hPlain (Y : ℕ) (hAY : A ≤ Y) (hYX : Y ≤ X) :=
    ht (ablRoughPlainCoefficient H) (fun Y hAY => (hPre Y hAY).2) Y hAY hYX
  have hBudget : C ≤ (4 * (G : ℝ) + 4) * K * (X : ℝ) / L ^ J := by
    dsimp only [C]
    rw [pow_succ]
    calc
      _ ≤ 2 * K * (X : ℝ) / L ^ J :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hL₀ _) (le_mul_of_one_le_right (by positivity) hL)
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hG : 0 ≤ (G : ℝ) := Nat.cast_nonneg _
        nlinarith [mul_nonneg hK.le (Nat.cast_nonneg (α := ℝ) X),
          mul_nonneg hG (mul_nonneg hK.le (Nat.cast_nonneg (α := ℝ) X))]
  refine ⟨hμ.trans hBudget, (hPlain X hAX le_rfl).trans hBudget, ?_⟩
  let f (n : ℕ) : ℂ := if n.Coprime j then ablRoughPlainCoefficient H n * χ (n : ZMod q) else 0
  have hWeighted : coprimeCharacterMoment χ j (Ioc A X) (ablRoughLogCoefficient H) =
      ∑ n ∈ Ioc A X, Real.log (n : ℝ) • f n := by
    simp only [coprimeCharacterMoment, sum_filter, ablRoughLogCoefficient, f]
    refine sum_congr rfl fun n _ => ?_
    split_ifs <;> simp [Complex.real_smul, mul_assoc]
  rw [hWeighted]
  have hLog := abl_norm_logWeighted_interval_le f hC (fun Y hAY hYX => by
    simpa only [coprimeCharacterMoment, sum_filter, f] using hPlain Y hAY.le hYX)
  have hX₀ : (0 : ℝ) < X := (Real.rpow_pos_of_pos (zero_lt_one.trans hH) _).trans_le
    (hA.trans (by exact_mod_cast hAX))
  have hLogX : Real.log (X : ℝ) ≤ (G : ℝ) * L := by
    exact (Real.log_le_log hX₀ hXH).trans_eq (Real.log_pow H G)
  calc
    _ ≤ 2 * Real.log (X : ℝ) * C := hLog
    _ ≤ 2 * ((G : ℝ) * L) * C := by gcongr
    _ = 4 * (G : ℝ) * K * (X : ℝ) / L ^ J := by
      dsimp only [C]
      rw [pow_succ]
      field_simp [show L ≠ 0 from hL₀.ne']
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [mul_nonneg hK.le (Nat.cast_nonneg (α := ℝ) X)]

 
 
theorem grh_abl_groupedRoughMasked_interval_uniform (hGRH : Goldbach.GRH) {η : ℝ}
    (hη : 0 < η) (u G J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      (q : ℝ) ≤ Real.log H ^ u → ∀ j A X B Y : ℕ, 0 < j → (j : ℝ) ≤ H ^ G →
      H ^ η ≤ (B : ℝ) → (Y : ℝ) ≤ H ^ G →
      ∀ (S : Finset ℕ) (f g : ℕ → ℂ), (∀ x ∈ S, 0 < x) →
        (g = ablRoughMobiusCoefficient H ∨ g = ablRoughPlainCoefficient H ∨ g = ablRoughLogCoefficient H) →
      ‖coprimeCharacterMoment χ j (Ioc A X) (ablBoxWeight S (Ioc B Y) f g)‖ ≤
        (C * (Y : ℝ) / Real.log H ^ J) * ∑ x ∈ S, ‖f x‖ := by
  obtain ⟨C, hC, h⟩ := grh_abl_roughMasked_interval_uniform hGRH hη u G J
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with H h hH
  intro q _ χ hχ hq j A X B Y hj hjH hB hY S f g hS hg
  have hLg : 0 < Real.log H := Real.log_pos hH
  refine abl_coprimeCharacterMoment_boxWeight_le χ S (Ioc B Y) f g hS (by positivity) ?_
  intro x _
  rw [abl_Ioc_inter_Ioc]
  let B' := max B (A / x)
  let Y' := min Y (X / x)
  change ‖coprimeCharacterMoment χ j (Ioc B' Y') g‖ ≤ _
  by_cases hB'Y' : B' ≤ Y'
  · have hBB' : (B : ℝ) ≤ B' := by exact_mod_cast le_max_left B (A / x)
    have hY'Y : (Y' : ℝ) ≤ Y := by exact_mod_cast min_le_left Y (X / x)
    obtain ⟨hμ, hPlain, hLog⟩ := h q χ hχ hq j B' Y' hj hjH (hB.trans hBB') hB'Y' (hY'Y.trans hY)
    have he : C * (Y' : ℝ) / Real.log H ^ J ≤ C * (Y : ℝ) / Real.log H ^ J :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hY'Y hC.le) (pow_nonneg hLg.le _)
    rcases hg with rfl | rfl | rfl
    · exact hμ.trans he
    · exact hPlain.trans he
    · exact hLog.trans he
  · have he : Ioc B' Y' = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hB'Y' ((mem_Ioc.mp hy).1.le.trans (mem_Ioc.mp hy).2)
    rw [he, coprimeCharacterMoment, filter_empty, sum_empty, norm_zero]
    positivity

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module ABLSmoothPartDiscard

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Finset Filter

noncomputable section

def ablHighSmoothDivisors (P : Finset ℕ) (X : ℕ) (Y : ℝ) : Finset ℕ :=
  (Ioc 0 X).filter (fun d => d ∈ Nat.factoredNumbers P ∧ Y < (d : ℝ))

def ablHighSmoothModuli (P : Finset ℕ) (X : ℕ) (Y : ℝ) : Finset ℕ :=
  (Ioc 0 X).filter (fun r => ∃ d ∈ ablHighSmoothDivisors P X Y, d ∣ r)

def ablHighSmoothReciprocalMass (P : Finset ℕ) (X : ℕ) (Y : ℝ) : ℝ :=
  ∑ d ∈ ablHighSmoothDivisors P X Y, (d : ℝ)⁻¹

 
 
theorem abl_mem_highSmoothModuli_of_smoothFactor {P : Finset ℕ} {X d r : ℕ} {Y : ℝ}
    (hr : r ∈ Ioc 0 X) (hd : d ∣ r) (hY : Y < (d : ℝ))
    (hmask : smoothMask (P : Set ℕ) d ≠ 0) : r ∈ ablHighSmoothModuli P X Y := by
  have hs : d ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ d → p ∈ (P : Set ℕ) := by
    by_contra hf
    exact hmask (by rw [smoothMask_apply, ite_eq_right hf])
  have hFact := Nat.mem_factoredNumbers_of_primeFactors_subset hs.1
    (fun p hp => hs.2 p (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1)
  have hdX := (Nat.le_of_dvd (mem_Ioc.mp hr).1 hd).trans (mem_Ioc.mp hr).2
  exact mem_filter.mpr ⟨hr, d, mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hs.1, hdX⟩, hFact, hY⟩, hd⟩

private theorem abl_sum_highSmooth_reciprocal_le_euler (P : Finset ℕ) (X : ℕ) {Y σ : ℝ}
    (hY : 0 < Y) (hσ : 0 ≤ σ) (hσ' : σ < 1) :
    ablHighSmoothReciprocalMass P X Y ≤
      Y ^ (-σ) * ∏ p ∈ P.filter Nat.Prime, (1 - (p : ℝ) ^ (σ - 1))⁻¹ := by
  classical
  let S := (Ioc 0 X).filter (fun d => d ∈ Nat.factoredNumbers P)
  have he : S.filter (fun d : ℕ => Y < (d : ℝ)) = ablHighSmoothDivisors P X Y := by
    simp only [S, filter_filter, ablHighSmoothDivisors]
  have h := factored_reciprocal_tail_le_eulerProduct S P hY hσ hσ'
    (fun d hd => (mem_filter.mp hd).2)
  simpa only [he, ablHighSmoothReciprocalMass] using h

 
 
theorem abl_eventually_highSmoothReciprocalMass_le {η : ℝ} (hη : 0 < η) (J : ℕ) :
    ∀ᶠ H : ℝ in atTop, ∀ X : ℕ,
      ablHighSmoothReciprocalMass (Nat.primesLE (ablRoughPrimeBound H)) X (H ^ η) ≤ (Real.log H ^ J)⁻¹ := by
  obtain ⟨B, hB⟩ := abl_eventually_roughPrime_harmonic
  have hLarge := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop ((B + J : ℝ) / η)
  have hUpos := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1
  have hSig := Real.tendsto_log_atTop.eventually
    (abl_eventually_logPower_mul_le_rpow 2 (C := 2) (η := 1) (by norm_num) (by norm_num))
  filter_upwards [hB, hLarge, hUpos, hSig, eventually_gt_atTop (1 : ℝ)] with H hB hLarge hUpos hSig hH X
  let L := Real.log H
  let U := Real.log L
  let σ := U ^ 2 / L
  let w := ablRoughCutoff H
  let P := Nat.primesLE (ablRoughPrimeBound H)
  have hH₀ := zero_lt_one.trans hH
  have hL := Real.log_pos hH
  have hU : 0 < U := zero_lt_one.trans_le hUpos
  have hσ₀ : 0 ≤ σ := by dsimp only [σ]; positivity
  have hσ : σ ≤ 1 / 2 := by
    rw [div_le_iff₀ hL]
    rw [Real.rpow_one] at hSig
    linarith
  have hw : 0 < w := Real.exp_pos _
  have hLog : σ * Real.log w ≤ 1 := by
    dsimp only [σ, w, ablRoughCutoff]
    rw [Real.log_exp]
    change U ^ 2 / L * (L / U ^ 2) ≤ 1
    exact le_of_eq (by field_simp [show L ≠ 0 from hL.ne', hU.ne'])
  obtain ⟨hP, hHarm⟩ := hB
  have hE : (∏ p ∈ P.filter Nat.Prime, (1 - (p : ℝ) ^ (σ - 1))⁻¹) ≤ L ^ B :=
    (abl_smoothMask_eulerProduct_le P hw hσ₀ hσ hLog hP).trans
      ((Real.exp_le_exp.mpr hHarm).trans_eq (by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hL]
        congr 1
        exact mul_comm ..))
  have hY := Real.rpow_pos_of_pos hH₀ η
  refine (abl_sum_highSmooth_reciprocal_le_euler P X hY hσ₀ (by linarith)).trans ?_
  apply (mul_le_mul_of_nonneg_left hE (Real.rpow_nonneg hY.le _)).trans
  rw [← Real.rpow_natCast (x := L), ← Real.rpow_natCast (x := L), ← Real.rpow_neg hL.le,
    Real.rpow_def_of_pos hY, Real.rpow_def_of_pos hL, Real.rpow_def_of_pos hL, ← Real.exp_add,
    Real.log_rpow hH₀]
  apply Real.exp_le_exp.mpr
  have hUbound : (B + J : ℝ) ≤ η * U := by
    rw [mul_comm]
    exact (div_le_iff₀ hη).mp hLarge
  have hGain : (B + J : ℝ) * U ≤ η * U ^ 2 := by
    simpa only [mul_assoc, pow_two] using mul_le_mul_of_nonneg_right hUbound hU.le
  have hσL : (η * L) * σ = η * U ^ 2 := by dsimp only [σ]; field_simp [show L ≠ 0 from hL.ne']
  change (η * L) * (-σ) + U * (B : ℝ) ≤ U * (-(J : ℝ))
  linarith only [hGain, hσL]

private theorem abl_card_multiples_le {X d : ℕ} (hd : 0 < d) :
    ((Ioc 0 X).filter (fun r => d ∣ r)).card ≤ X / d := by
  rw [← Nat.sub_zero (X / d), ← Nat.card_Ioc]
  refine card_le_card_of_injOn (fun r => r / d) ?_ ?_
  · intro r hr
    obtain ⟨hr, hdiv⟩ := mem_filter.mp hr
    obtain ⟨hr₀, hrX⟩ := mem_Ioc.mp hr
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hr₀ hdiv) hd, Nat.div_le_div_right hrX⟩
  · intro r hr s hs he
    change r / d = s / d at he
    exact (Nat.mul_div_cancel' (mem_filter.mp hr).2).symm.trans
      ((congrArg (d * ·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hs).2))

 
 
theorem abl_card_highSmoothModuli_le (P : Finset ℕ) (X : ℕ) (Y : ℝ) :
    ((ablHighSmoothModuli P X Y).card : ℝ) ≤ (X : ℝ) * ablHighSmoothReciprocalMass P X Y := by
  classical
  let S := ablHighSmoothDivisors P X Y
  let U (d : ℕ) := (Ioc 0 X).filter (fun r => d ∣ r)
  have hsub : ablHighSmoothModuli P X Y ⊆ S.biUnion U := by
    intro r hr
    obtain ⟨hr, d, hd, hdiv⟩ := mem_filter.mp hr
    exact mem_biUnion.mpr ⟨d, hd, mem_filter.mpr ⟨hr, hdiv⟩⟩
  have hc : (ablHighSmoothModuli P X Y).card ≤ ∑ d ∈ S, (U d).card := (card_le_card hsub).trans card_biUnion_le
  calc
    _ ≤ ∑ d ∈ S, ((U d).card : ℝ) := by exact_mod_cast hc
    _ ≤ ∑ d ∈ S, (X : ℝ) * (d : ℝ)⁻¹ := by
      refine sum_le_sum fun d hd => ?_
      have hd₀ := (mem_Ioc.mp (mem_filter.mp hd).1).1
      rw [← div_eq_mul_inv]
      exact (show ((U d).card : ℝ) ≤ ((X / d : ℕ) : ℝ) by exact_mod_cast abl_card_multiples_le hd₀).trans Nat.cast_div_le
    _ = _ := (mul_sum ..).symm

 
 
theorem abl_highSmoothModuli_harmonic_le (P : Finset ℕ) (X : ℕ) (Y : ℝ) :
    (∑ r ∈ ablHighSmoothModuli P X Y, (r : ℝ)⁻¹) ≤
      ablHighSmoothReciprocalMass P X Y * ∑ r ∈ Ioc 0 X, (r : ℝ)⁻¹ := by
  classical
  let S := ablHighSmoothDivisors P X Y
  let f : ArithmeticFunction ℝ := ⟨fun n => if n ∈ S then (n : ℝ)⁻¹ else 0, by simp⟩
  let g : ArithmeticFunction ℝ := ⟨fun n => (n : ℝ)⁻¹, by simp⟩
  have hf (n : ℕ) : 0 ≤ f n := by dsimp only [f, ArithmeticFunction.coe_mk]; split_ifs <;> positivity
  have hp (r : ℕ) (hr : r ∈ ablHighSmoothModuli P X Y) : (r : ℝ)⁻¹ ≤ (f * g) r := by
    obtain ⟨hr, d, hd, hdiv⟩ := mem_filter.mp hr
    have hrd : d ∈ r.divisors := Nat.mem_divisors.mpr ⟨hdiv, (mem_Ioc.mp hr).1.ne'⟩
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun d q => f d * g q)]
    have he : f d * g (r / d) = (r : ℝ)⁻¹ := by
      change (if d ∈ S then (d : ℝ)⁻¹ else 0) * ((r / d : ℕ) : ℝ)⁻¹ = _
      rw [ite_eq_left hd, ← mul_inv, ← Nat.cast_mul, Nat.mul_div_cancel' hdiv]
    rw [← he]
    exact single_le_sum (fun d _ => mul_nonneg (hf d) (by change 0 ≤ (((r / d : ℕ) : ℝ))⁻¹; positivity)) hrd
  have hnonneg (r : ℕ) : 0 ≤ (f * g) r := by
    rw [ArithmeticFunction.mul_apply]
    exact sum_nonneg fun p _ => mul_nonneg (hf p.1) (by change 0 ≤ (p.2 : ℝ)⁻¹; positivity)
  calc
    _ ≤ ∑ r ∈ ablHighSmoothModuli P X Y, (f * g) r := sum_le_sum hp
    _ ≤ ∑ r ∈ Ioc 0 X, (f * g) r :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun r _ _ => hnonneg r)
    _ = ∑ d ∈ Ioc 0 X, f d * ∑ r ∈ Ioc 0 (X / d), g r := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum f g X
    _ ≤ ∑ d ∈ Ioc 0 X, f d * ∑ r ∈ Ioc 0 X, g r := by
      refine sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (hf d)
      exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (Nat.div_le_self X d))
        (fun r _ _ => by change 0 ≤ (r : ℝ)⁻¹; positivity)
    _ = _ := by
      rw [← sum_mul]
      change (∑ d ∈ Ioc 0 X, if d ∈ S then (d : ℝ)⁻¹ else 0) * (∑ r ∈ Ioc 0 X, (r : ℝ)⁻¹) = _
      rw [← sum_filter]
      have he : (Ioc 0 X).filter (fun d => d ∈ S) = S := by
        ext d
        exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨(mem_filter.mp h).1, h⟩⟩
      rw [he, ablHighSmoothReciprocalMass]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3SparseLimit

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r3Power (J b : ℕ) := (r3Loss J b + 3) * 2

private theorem r3_limit_aux {X L v ε : ℝ} (hx : 0 < X) (hl : 1 ≤ L) (hv : 0 ≤ v)
    (he : 0 < ε) (J D : ℕ)
    (hc : v ≤ 4 * X / L^((D+3)*2)) (hsize : 16*(J+1:ℝ)*2^D / ε ≤ L) :
    4*(J+1:ℝ)*(2*L)*Real.sqrt (v*X)*(1+L)^D ≤ ε * (X / L) := by
  have hl₀ := zero_lt_one.trans_le hl
  have hsq : Real.sqrt (v*X) ≤ 2 * X / L^(D+3) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity), div_pow, ← pow_mul]
    exact (mul_le_mul_of_nonneg_right hc hx.le).trans_eq (by ring)
  have h2 : (1 + L)^D ≤ (2*L)^D := pow_le_pow_left₀ (by positivity) (by linarith) _
  have hk := (div_le_iff₀ he).mp hsize
  calc
    _ ≤ 4*(J+1:ℝ)*(2*L)*(2*X/L^(D+3))*(2*L)^D := by gcongr
    _ = (16*(J+1:ℝ)*2^D)*(X/L^2) := by
      rw [pow_add, mul_pow]; field_simp; ring
    _ ≤ L*ε*(X/L^2) := mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := by field_simp

theorem r3_sparse_saving (J b : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ (S V : Finset ℕ) (c f : ℕ → ℝ),
      S ⊆ Ioc 0 H → V ⊆ Ico 1 H →
      (∀ r ∈ S, |c r| ≤ (J+1:ℝ)*(r.divisors.card : ℝ)^J) →
      (∀ n ∈ V, |f n| ≤ (2*Real.log H)*(n.divisors.card:ℝ)^b) →
      (V.card:ℝ) ≤ 4*(H:ℝ)/(Real.log H)^r3Power J b →
      |weightedError S c (fun r => ∑ n ∈ V, f n * hbKernel H r n)| ≤
        ε * ((H:ℝ)/Real.log H) := by
  have ht := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [eventually_gt_atTop 0, ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop (16*(J+1:ℝ)*2^r3Loss J b / ε)] with H hH h1 h2 S V c f hs hv hc hf hcard
  have hl : 1 ≤ Real.log H := h1
  exact (r3_sparse_finite hH hs hv hc (by have := zero_lt_one.trans_le hl; positivity) hf).trans
    (r3_limit_aux (by positivity) hl (by positivity) he J (r3Loss J b) hcard h2)

def r3Rare (H : ℕ) :=
  ablHighSmoothModuli (Nat.primesLE (ablRoughPrimeBound (H:ℝ))) H ((H:ℝ)^(1/1000000:ℝ))

def r3Core (H P n : ℕ) : Prop :=
  let U := (H:ℝ) / (Real.log H)^P
  U < (n:ℝ) ∧ U < ((H-n:ℕ):ℝ) ∧ n ∉ r3Rare H

open scoped Classical in
def r3Drop (H P : ℕ) := ((Ico 1 H).filter Odd).filter (fun n => ¬r3Core H P n)

theorem r3_rare_card (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ((r3Rare H).card:ℝ) ≤ (H:ℝ)/(Real.log H)^P := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (abl_eventually_highSmoothReciprocalMass_le (η := 1/1000000) (by norm_num) P)]
    with H hH
  unfold r3Rare
  rw [div_eq_mul_inv]
  exact (abl_card_highSmoothModuli_le _ _ _).trans
    (mul_le_mul_of_nonneg_left (hH H) (by positivity))

theorem r3_drop_card (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ((r3Drop H P).card:ℝ) ≤ 3*(H:ℝ)/(Real.log H)^P := by
  classical
  filter_upwards [r3_rare_card P, eventually_gt_atTop 1] with H hh hH
  let U := (H:ℝ)/(Real.log H)^P
  let A := Ioc 0 ⌊U⌋₊
  have hl : 0 < Real.log H := Real.log_pos (by exact_mod_cast hH)
  have hu : 0 ≤ U := by unfold U; positivity
  have ha : (A.card:ℝ) ≤ U := by simpa [A] using Nat.floor_le hu
  have hs : r3Drop H P ⊆ A ∪ (A.image (fun n => H-n)) ∪ r3Rare H := by
    intro n hn
    obtain ⟨hn,hh'⟩ := mem_filter.mp hn
    obtain ⟨hn₀,hnH⟩ := mem_Ico.mp (mem_filter.mp hn).1
    change ¬ (U < (n:ℝ) ∧ U < ((H-n:ℕ):ℝ) ∧ n ∉ r3Rare H) at hh'
    by_cases h₁ : (n:ℝ) ≤ U
    · exact mem_union_left _ (mem_union_left _ (mem_Ioc.mpr ⟨hn₀,Nat.le_floor h₁⟩))
    by_cases h₂ : ((H-n:ℕ):ℝ) ≤ U
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨H-n,mem_Ioc.mpr ⟨by omega,Nat.le_floor h₂⟩,by omega⟩))
    exact mem_union_right _ (by by_contra h; exact hh' ⟨not_le.mp h₁,not_le.mp h₂,h⟩)
  have hb : (r3Drop H P).card ≤ A.card+A.card+(r3Rare H).card :=
    (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _))
  have hw : ((r3Drop H P).card:ℝ) ≤ (A.card:ℝ)+A.card+(r3Rare H).card := by exact_mod_cast hb
  rw [mul_div_assoc]
  change ((r3Drop H P).card:ℝ) ≤ 3*U
  change ((r3Rare H).card:ℝ) ≤ U at hh
  linarith

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module ABLSmoothFactorizationSplit

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Finset

noncomputable section

def ablLargeSmoothFactorMass (P : Set ℕ) (Y : ℝ) (u : ℕ) : ℝ :=
  ∑ d ∈ u.divisors.filter (fun d : ℕ => Y < (d : ℝ)), smoothMask P d * roughMask P (u / d)

def ablSmallSmoothFactorMass (P : Set ℕ) (Y : ℝ) (u : ℕ) : ℝ :=
  ∑ d ∈ u.divisors.filter (fun d : ℕ => (d : ℝ) ≤ Y), smoothMask P d * roughMask P (u / d)

private theorem abl_smoothRough_product_nonneg (P : Set ℕ) (u d : ℕ) :
    0 ≤ smoothMask P d * roughMask P (u / d) := by
  rw [smoothMask_apply, roughMask_apply]
  split_ifs <;> norm_num

theorem abl_small_add_large_smoothFactorMass (P : Set ℕ) (Y : ℝ) {u : ℕ} (hu : 0 < u) :
    ablSmallSmoothFactorMass P Y u + ablLargeSmoothFactorMass P Y u = 1 := by
  have he : u.divisors.filter (fun d : ℕ => (d : ℝ) ≤ Y) = u.divisors.filter (fun d : ℕ => ¬Y < (d : ℝ)) := by
    ext d
    simp only [mem_filter, not_lt]
  rw [ablSmallSmoothFactorMass, ablLargeSmoothFactorMass, he, add_comm, sum_filter_add_sum_filter_not]
  simpa only [mul_one] using sum_smooth_rough_factorization_weight P hu (fun _ => 1)

theorem abl_largeSmoothFactorMass_mem_Icc (P : Set ℕ) (Y : ℝ) {u : ℕ} (hu : 0 < u) :
    ablLargeSmoothFactorMass P Y u ∈ Set.Icc (0 : ℝ) 1 := by
  have h₀ : 0 ≤ ablLargeSmoothFactorMass P Y u := sum_nonneg fun d _ => abl_smoothRough_product_nonneg P u d
  have h₁ : 0 ≤ ablSmallSmoothFactorMass P Y u := sum_nonneg fun d _ => abl_smoothRough_product_nonneg P u d
  exact ⟨h₀, by linarith [abl_small_add_large_smoothFactorMass P Y hu]⟩

theorem abl_factorConvolution_split_smooth (P : Set ℕ) (Y : ℝ) {r : ℕ} (hr : 0 < r)
    (α β : ℕ → ℝ) :
    (∑ q ∈ r.divisors, α q * β (r / q)) =
      (∑ q ∈ r.divisors, α q * β (r / q) * ablSmallSmoothFactorMass P Y (r / q)) +
        ∑ q ∈ r.divisors, α q * β (r / q) * ablLargeSmoothFactorMass P Y (r / q) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun q hq => ?_
  have hdiv := Nat.dvd_of_mem_divisors hq
  have hu : 0 < r / q := Nat.div_pos (Nat.le_of_dvd hr hdiv) (Nat.pos_of_mem_divisors hq)
  rw [← mul_add, abl_small_add_large_smoothFactorMass P Y hu, mul_one]

theorem abl_largeSmoothFactorMass_eq_zero_of_modulus_support {P : Finset ℕ} {Y : ℝ} {D r q : ℕ}
    (hr : r ∈ Ioc 0 D) (hq : q ∣ r) (hrare : r ∉ ablHighSmoothModuli P D Y) :
    ablLargeSmoothFactorMass (P : Set ℕ) Y (r / q) = 0 := by
  refine sum_eq_zero fun d hd => ?_
  obtain ⟨hd, hdY⟩ := mem_filter.mp hd
  have hqd : r / q ∣ r := by
    have he : r / q ∣ q * (r / q) := dvd_mul_left _ _
    rwa [Nat.mul_div_cancel' hq] at he
  have hdr := (Nat.dvd_of_mem_divisors hd).trans hqd
  have hzero : smoothMask (P : Set ℕ) d = 0 := by
    by_contra! hne
    exact hrare (abl_mem_highSmoothModuli_of_smoothFactor hr hdr hdY hne)
  rw [hzero, zero_mul]

theorem abl_largeSmoothWeightedConvolution_eq_zero {P : Finset ℕ} {Y : ℝ} {D r : ℕ}
    (hr : r ∈ Ioc 0 D) (hrare : r ∉ ablHighSmoothModuli P D Y) (α β : ℕ → ℝ) :
    (∑ q ∈ r.divisors, α q * β (r / q) * ablLargeSmoothFactorMass (P : Set ℕ) Y (r / q)) = 0 := by
  refine sum_eq_zero fun q hq => ?_
  rw [abl_largeSmoothFactorMass_eq_zero_of_modulus_support hr (Nat.dvd_of_mem_divisors hq) hrare, mul_zero]

 
 
theorem abl_abs_largeSmoothWeightedConvolution_le {P : Set ℕ} {Y : ℝ} {r J K : ℕ}
    (hr : 0 < r) (α β : ℕ → ℝ) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hα : ∀ q, |α q| ≤ C * (q.divisors.card : ℝ) ^ J)
    (hβ : ∀ u, |β u| ≤ M * (u.divisors.card : ℝ) ^ K) :
    |∑ q ∈ r.divisors, α q * β (r / q) * ablLargeSmoothFactorMass P Y (r / q)| ≤
      C * M * (r.divisors.card : ℝ) ^ (J + K + 1) := by
  let D : ℝ := r.divisors.card
  have hD (d : ℕ) (hd : d ∣ r) : (d.divisors.card : ℝ) ≤ D := by
    dsimp only [D]
    exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hr.ne' hd)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ r.divisors, (C * D ^ J) * (M * D ^ K) := by
      refine sum_le_sum fun q hq => ?_
      have hdiv := Nat.dvd_of_mem_divisors hq
      have hu := Nat.div_pos (Nat.le_of_dvd hr hdiv) (Nat.pos_of_mem_divisors hq)
      have hqdiv : r / q ∣ r := by
        have h := dvd_mul_left (r / q) q
        rwa [Nat.mul_div_cancel' hdiv] at h
      obtain ⟨h₀, h₁⟩ := abl_largeSmoothFactorMass_mem_Icc P Y hu
      rw [abs_mul, abs_of_nonneg h₀]
      refine (mul_le_of_le_one_right (abs_nonneg _) h₁).trans ?_
      rw [abs_mul]
      exact mul_le_mul ((hα q).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (hD _ hdiv) _) hC))
        ((hβ (r / q)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (hD _ hqdiv) _) hM))
        (abs_nonneg _) (by dsimp only [D]; positivity)
    _ = _ := by simp only [sum_const, nsmul_eq_mul, pow_add, pow_one, D]; ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3Clean

-/
section
open ArithmeticFunction Finset Filter
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r3Primes (H : ℕ) := Nat.primesLE (ablRoughPrimeBound (H:ℝ))
def r3Y (H : ℕ) := (H:ℝ)^(1/1000000:ℝ)
def r3Clean (H : ℕ) (A : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => A n * ablSmallSmoothFactorMass (r3Primes H : Set ℕ) (r3Y H) n, by simp⟩

def r3Near (H : ℕ) (M : ℝ) (j : ℕ) (A B : ArithmeticFunction ℝ) : Prop :=
  0 ≤ M ∧ ∀ n ∈ Ioc 0 H, |A n| ≤ M*(n.divisors.card:ℝ)^j ∧
    |B n| ≤ M*(n.divisors.card:ℝ)^j ∧ (n ∉ r3Rare H → A n = B n)

theorem r3_clean_near {H : ℕ} {A : ArithmeticFunction ℝ} {M : ℝ} (hm : 0 ≤ M)
    (ha : ∀ n ∈ Ioc 0 H, |A n| ≤ M) : r3Near H M 0 A (r3Clean H A) := by
  refine ⟨hm,fun n hn => ?_⟩
  have h := (mem_Ioc.mp hn).1
  let P := (r3Primes H : Set ℕ)
  have hs := abl_small_add_large_smoothFactorMass P (r3Y H) h
  obtain ⟨h₀,h₁⟩ := abl_largeSmoothFactorMass_mem_Icc P (r3Y H) h
  have hu : |ablSmallSmoothFactorMass P (r3Y H) n| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [pow_zero,mul_one]
  change _ ∧ |A n * ablSmallSmoothFactorMass P (r3Y H) n| ≤ M ∧
    (n ∉ r3Rare H → A n = A n * ablSmallSmoothFactorMass P (r3Y H) n)
  refine ⟨ha n hn,?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans (ha n hn)
  · intro hv
    have hz := abl_largeSmoothFactorMass_eq_zero_of_modulus_support
      (P := r3Primes H) (Y := r3Y H) hn (one_dvd n) hv
    rw [Nat.div_one] at hz
    rw [show ablSmallSmoothFactorMass P (r3Y H) n = 1 by linarith, mul_one]

private theorem r3_near_input {n H : ℕ} (hn : n ∈ Ioc 0 H) (p : ℕ × ℕ)
    (hp : p ∈ n.divisorsAntidiagonal) :
    p.1 ∣ n ∧ p.2 ∣ n ∧ p.1 ∈ Ioc 0 H ∧ p.2 ∈ Ioc 0 H := by
  obtain ⟨he,h₀⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  have h₁ : p.1 ∣ n := ⟨p.2,he.symm⟩
  have h₂ : p.2 ∣ n := ⟨p.1,by rw [mul_comm]; exact he.symm⟩
  have hm (a : ℕ) (ha : a ∣ n) : a ∈ Ioc 0 H := mem_Ioc.mpr
    ⟨Nat.pos_of_dvd_of_pos ha (mem_Ioc.mp hn).1,
      (Nat.le_of_dvd (mem_Ioc.mp hn).1 ha).trans (mem_Ioc.mp hn).2⟩
  exact ⟨h₁,h₂,hm _ h₁,hm _ h₂⟩

private theorem r3_conv_bound {H n i j : ℕ} {A B : ArithmeticFunction ℝ} {M N : ℝ}
    (hn : n ∈ Ioc 0 H) (hm : 0 ≤ M) (hk : 0 ≤ N)
    (ha : ∀ u ∈ Ioc 0 H, |A u| ≤ M*(u.divisors.card:ℝ)^i)
    (hb : ∀ u ∈ Ioc 0 H, |B u| ≤ N*(u.divisors.card:ℝ)^j) :
    |(A*B) n| ≤ M*N*(n.divisors.card:ℝ)^(i+j+1) := by
  rw [ArithmeticFunction.mul_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ n.divisorsAntidiagonal, M*(n.divisors.card:ℝ)^i * (N*(n.divisors.card:ℝ)^j) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨h₁,h₂,h₃,h₄⟩ := r3_near_input hn p hp
      have ht (u k : ℕ) (hu : u ∣ n) : (u.divisors.card:ℝ)^k ≤ (n.divisors.card:ℝ)^k := by
        apply pow_le_pow_left₀ (by positivity)
        exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd (mem_Ioc.mp hn).1.ne' hu)
      rw [abs_mul]
      exact mul_le_mul ((ha _ h₃).trans (mul_le_mul_of_nonneg_left (ht _ i h₁) hm))
        ((hb _ h₄).trans (mul_le_mul_of_nonneg_left (ht _ j h₂) hk)) (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [Nat.sum_divisorsAntidiagonal (fun _ _ => M*(n.divisors.card:ℝ)^i * (N*(n.divisors.card:ℝ)^j)),
        sum_const,nsmul_eq_mul,pow_succ,pow_add]
      ring

theorem r3Near.mul {H i j : ℕ} {A B A' B' : ArithmeticFunction ℝ} {M N : ℝ}
    (ha : r3Near H M i A A') (hb : r3Near H N j B B') :
    r3Near H (M*N) (i+j+1) (A*B) (A'*B') := by
  refine ⟨mul_nonneg ha.1 hb.1,fun n hn => ⟨r3_conv_bound hn ha.1 hb.1
    (fun u hu => (ha.2 u hu).1) (fun u hu => (hb.2 u hu).1),r3_conv_bound hn ha.1 hb.1
    (fun u hu => (ha.2 u hu).2.1) (fun u hu => (hb.2 u hu).2.1),?_⟩⟩
  intro hv
  have hr (a : ℕ) (hd : a ∣ n) : a ∉ r3Rare H := by
    intro h
    obtain ⟨_,d,hd',hd''⟩ := mem_filter.mp h
    exact hv (mem_filter.mpr ⟨hn,d,hd',hd''.trans hd⟩)
  rw [ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨h₁,h₂,h₃,h₄⟩ := r3_near_input hn p hp
  rw [(ha.2 _ h₃).2.2 (hr _ h₁),(hb.2 _ h₄).2.2 (hr _ h₂)]

def r3M (H : ℕ) := truncatedMoebius (Nat.sqrt H)
def r3L (H : ℕ) := r3Short H log
def r3Z (H : ℕ) := r3Short H (ζ : ArithmeticFunction ℝ)
def r3Pair (H : ℕ) := r3L H * r3M H
def r3Quad (H : ℕ) := r3Pair H * (r3Z H * r3M H)
def r3PairClean (H : ℕ) := r3Clean H (r3L H) * r3Clean H (r3M H)
def r3QuadClean (H : ℕ) := r3PairClean H * (r3Clean H (r3Z H) * r3Clean H (r3M H))

theorem r3_m_near (H : ℕ) : r3Near H 1 0 (r3M H) (r3Clean H (r3M H)) := by
  apply r3_clean_near zero_le_one
  intro n _
  change |if n ≤ Nat.sqrt H then (↑(μ n) : ℝ) else 0| ≤ 1
  split
  · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
  · norm_num

theorem r3_pair_near {H : ℕ} (hh : 0 < H) :
    r3Near H (Real.log H) 1 (r3Pair H) (r3PairClean H) := by
  have h₀ := Real.log_nonneg (show (1:ℝ) ≤ H by exact_mod_cast hh)
  have h : r3Near H (Real.log H) 0 (r3L H) (r3Clean H (r3L H)) := by
    apply r3_clean_near h₀
    intro n hn
    obtain ⟨hp,hu⟩ := mem_Ioc.mp hn
    change |if n ≤ r3Cut H then Real.log n else 0| ≤ Real.log H
    split
    · rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp))]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hu)
    · rwa [abs_zero]
  simpa only [mul_one,r3Pair,r3PairClean] using h.mul (r3_m_near H)

theorem r3_quad_near {H : ℕ} (hh : 0 < H) :
    r3Near H (Real.log H) 3 (r3Quad H) (r3QuadClean H) := by
  have h : r3Near H 1 0 (r3Z H) (r3Clean H (r3Z H)) := by
    apply r3_clean_near zero_le_one
    intro n hn
    have hn' := (mem_Ioc.mp hn).1.ne'
    by_cases hn₀ : n ≤ r3Cut H <;> simp [r3Z,r3Short,hn₀,hn']
  simpa only [mul_one,r3Quad,r3QuadClean] using (r3_pair_near hh).mul (h.mul (r3_m_near H))

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module TypeICounting

-/
section
open Filter Finset

namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def residuePrefix (N q a : ℕ) : Finset ℕ :=
  (range N).filter (fun n => n % q = a % q)

theorem residuePrefix_card_bounds {q : ℕ} (hq : 0 < q) (N a : ℕ) :
    N / q ≤ (residuePrefix N q a).card ∧ (residuePrefix N q a).card ≤ N / q + 1 := by
  let b := a % q
  have hb : b < q := Nat.mod_lt _ hq
  have hlow : (range (N / q)).card ≤ (residuePrefix N q a).card := by
    apply card_le_card_of_injOn (fun j : ℕ => b + q * j)
    · intro j hj
      have hj' : j < N / q := mem_range.mp hj
      apply mem_filter.mpr
      refine ⟨mem_range.mpr ?_, ?_⟩
      · calc
          b + q * j < q * (j + 1) := by rw [Nat.mul_succ]; omega
          _ ≤ q * (N / q) := Nat.mul_le_mul_left _ hj'
          _ ≤ N := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
      · simp only [Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod]
        exact Nat.mod_eq_of_lt hb
    · intro i _ j _ h
      have hmul : q * i = q * j := Nat.add_left_cancel h
      exact Nat.eq_of_mul_eq_mul_left hq hmul
  have hhigh : (residuePrefix N q a).card ≤ (range (N / q + 1)).card := by
    apply card_le_card_of_injOn (fun n : ℕ => n / q)
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hn).1).le))
    · intro m hm n hn h
      change m / q = n / q at h
      have hr : m % q = n % q := (mem_filter.mp hm).2.trans (mem_filter.mp hn).2.symm
      calc
        m = m % q + q * (m / q) := (Nat.mod_add_div m q).symm
        _ = n % q + q * (n / q) := by rw [hr, h]
        _ = n := Nat.mod_add_div n q
  simpa only [card_range] using And.intro hlow hhigh

theorem residuePrefix_error_abs_le_one {q : ℕ} (hq : 0 < q) (N a : ℕ) :
    |((residuePrefix N q a).card : ℝ) - (N : ℝ) / q| ≤ 1 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hlo : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / q := by
    apply (le_div_iff₀ hqR).mpr
    exact_mod_cast Nat.div_mul_le_self N q
  have hhi : (N : ℝ) / q < ((N / q : ℕ) : ℝ) + 1 := by
    apply (div_lt_iff₀ hqR).mpr
    have hmod := Nat.mod_lt N hq
    have heq := Nat.mod_add_div N q
    rw [← Nat.cast_one, ← Nat.cast_add]
    exact_mod_cast (show N < (N / q + 1) * q by rw [Nat.add_mul, one_mul, Nat.mul_comm (N / q)]; omega)
  obtain ⟨h₁, h₂⟩ := residuePrefix_card_bounds hq N a
  have h₁R : ((N / q : ℕ) : ℝ) ≤ ((residuePrefix N q a).card : ℝ) := by exact_mod_cast h₁
  have h₂R : ((residuePrefix N q a).card : ℝ) ≤ ((N / q : ℕ) : ℝ) + 1 := by exact_mod_cast h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def typeIPrefix (N q a e : ℕ) : Finset ℕ :=
  (range N).filter (fun n => (e * n) % q = a % q)

theorem typeIPrefix_double_eq {H r : ℕ} (hH : Even H) (hr : Odd r) (N e : ℕ) :
    typeIPrefix N (2 * r) (H + r) e =
      (range N).filter (fun n => Odd (e * n) ∧ (e * n) % r = H % r) := by
  have hs : H ≡ H + r [MOD r] := Nat.add_modEq_right.symm
  have ha : Odd (H + r) := hH.add_odd hr
  have hclass (x : ℕ) : x ≡ H + r [MOD 2 * r] ↔ Odd x ∧ x % r = H % r := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hr.coprime_two_left]
    constructor
    · rintro ⟨hp, hq⟩
      have hp' : x % 2 = (H + r) % 2 := hp
      exact ⟨Nat.odd_iff.mpr (hp'.trans (Nat.odd_iff.mp ha)), hq.trans hs.symm⟩
    · rintro ⟨hp, hq⟩
      refine ⟨?_, (show x ≡ H [MOD r] from hq).trans hs⟩
      unfold Nat.ModEq
      rw [Nat.odd_iff.mp hp, Nat.odd_iff.mp ha]
  ext n
  change (n ∈ (range N).filter (fun n => e * n ≡ H + r [MOD 2 * r])) ↔ _
  simp only [mem_filter, hclass]

theorem typeIPrefix_error_abs_le_one {q e : ℕ} (hq : 0 < q) (he : e.Coprime q) (N a : ℕ) :
    |((typeIPrefix N q a e).card : ℝ) - (N : ℝ) / q| ≤ 1 := by
  have : NeZero q := ⟨hq.ne'⟩
  let u := ZMod.unitOfCoprime e he
  let b : ZMod q := ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (a : ZMod q)
  have hu : (u : ZMod q) = (e : ZMod q) := ZMod.coe_unitOfCoprime e he
  have hsub (n : ℕ) : (e * n) % q = a % q ↔ n % q = b.val % q := by
    rw [← ZMod.natCast_eq_natCast_iff', ← ZMod.natCast_eq_natCast_iff',
      Nat.cast_mul, ← hu, ZMod.natCast_zmod_val]
    constructor
    · intro h
      calc
        (n : ZMod q) = (↑u⁻¹ : ZMod q) * ((u : ZMod q) * (n : ZMod q)) := by
          simp only [← mul_assoc, Units.inv_mul, one_mul]
        _ = b := congrArg (fun y => (↑u⁻¹ : ZMod q) * y) h
    · intro h
      rw [h]
      simp only [b, ← mul_assoc, Units.mul_inv, one_mul]
  have hset : typeIPrefix N q a e = residuePrefix N q b.val := by
    ext n
    simp only [typeIPrefix, residuePrefix, mem_filter, hsub]
  rw [hset]
  exact residuePrefix_error_abs_le_one hq N b.val

 
 
def typeIModulusError (E : Finset ℕ) (v : ℕ → ℝ) (length : ℕ → ℕ) (a q : ℕ) : ℝ :=
  ∑ e ∈ E.filter (fun e => e.Coprime q),
    v e * (((typeIPrefix (length e) q a e).card : ℝ) - (length e : ℝ) / q)

theorem typeIModulusError_abs_le (E : Finset ℕ) (v : ℕ → ℝ) (length : ℕ → ℕ) (a : ℕ)
    {q : ℕ} (hq : 0 < q) :
    |typeIModulusError E v length a q| ≤ ∑ e ∈ E, |v e| := by
  unfold typeIModulusError
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ e ∈ E.filter (fun e => e.Coprime q), |v e| := by
      apply sum_le_sum
      intro e he
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (typeIPrefix_error_abs_le_one hq (mem_filter.mp he).2 (length e) a) (abs_nonneg (v e))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun e _ _ => abs_nonneg (v e))

theorem typeI_weightedError_abs_le (S E : Finset ℕ) (c v : ℕ → ℝ) (length a modulus : ℕ → ℕ)
    (hS : ∀ q ∈ S, 0 < modulus q) :
    |weightedError S c (fun q => typeIModulusError E v length (a q) (modulus q))| ≤
      (∑ q ∈ S, |c q|) * (∑ e ∈ E, |v e|) := by
  unfold weightedError
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro q hq
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (typeIModulusError_abs_le E v length (a q) (hS q hq)) (abs_nonneg _)

private theorem divisor_envelope (J : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H → ∀ n : ℕ, 0 < n → (n : ℝ) ≤ H →
      (J + 1 : ℝ) * (n.divisors.card : ℝ) ^ J ≤ C * H ^ η := by
  obtain ⟨B, hB⟩ := exists_nat_gt ((J + 1 : ℝ) / η)
  have hB₀ : (0 : ℝ) < B := (div_nonneg (by positivity) hη.le).trans_lt hB
  have hB₁ : 0 < B := by exact_mod_cast hB₀
  have hPow : 1 / (B : ℝ) * J ≤ η := by
    rw [one_div, inv_mul_eq_div]
    apply (div_le_iff₀ hB₀).mpr
    have hh := (div_lt_iff₀ hη).mp hB
    linarith
  let C := (J + 1 : ℝ) * ((B : ℝ) ^ (2 ^ B : ℕ)) ^ J
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro H hH n hn hnH
  have hd := card_divisors_le_rpow B n hB₁ hn.ne'
  calc
    _ ≤ (J + 1 : ℝ) * ((B : ℝ) ^ (2 ^ B : ℕ) * H ^ (1 / (B : ℝ))) ^ J := by
      gcongr
      exact hd.trans (by gcongr)
    _ = C * H ^ (1 / (B : ℝ) * J) := by
      rw [mul_pow, ← Real.rpow_natCast (H ^ (1 / (B : ℝ))), ← Real.rpow_mul (zero_le_one.trans hH)]
      ring
    _ ≤ C * H ^ η :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH hPow) hC.le

 
 
theorem typeI_high_saving (J : ℕ) {ρ ε : ℝ} (hρ : ρ < 11 / 25) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ (E : Finset ℕ) (c v : ℕ → ℝ) (length a modulus : ℕ → ℕ),
      (∀ q ∈ highModuli k, 0 < modulus q) →
      (∀ q ∈ highModuli k, |c q| ≤ (J + 1 : ℝ) * (q.divisors.card : ℝ) ^ J) →
      (∑ e ∈ E, |v e|) ≤ ((2 ^ k : ℕ) : ℝ) ^ ρ →
      |weightedError (highModuli k) c (fun q => typeIModulusError E v length (a q) (modulus q))| ≤
        ε * scale k := by
  let H (k : ℕ) : ℝ := (2 ^ k : ℕ)
  let η := (11 / 25 - ρ) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨C, hC, hEnvelope⟩ := divisor_envelope J hη
  have hH : Tendsto H atTop atTop := by
    simpa only [H, Nat.cast_pow, Nat.cast_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have hlog : ∀ᶠ x : ℝ in atTop, Real.log x ≤ (ε / C) * x ^ η := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop 1 hη).bound (div_pos hε hC),
      eventually_ge_atTop (1 : ℝ)] with x hx hx₁
    simpa only [Real.norm_eq_abs, Real.rpow_one, abs_of_nonneg (Real.log_nonneg hx₁),
      abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx₁) _)] using hx
  filter_upwards [hH.eventually_gt_atTop 1, hH.eventually hlog] with k hk hlogk E c v length a modulus hm hc hv
  let D := ⌊H k ^ (14 / 25 : ℝ)⌋₊
  have hD : (D : ℝ) ≤ H k ^ (14 / 25 : ℝ) := Nat.floor_le (by positivity)
  have hHD : H k ^ (14 / 25 : ℝ) ≤ H k :=
    Real.rpow_le_self_of_one_le hk.le (by norm_num)
  have hq (q : ℕ) (hq : q ∈ highModuli k) : 0 < q ∧ q ≤ D := by
    have h := mem_Ioc.mp (mem_filter.mp hq).1
    exact ⟨zero_le.trans_lt h.1, h.2⟩
  have hcard : ((highModuli k).card : ℝ) ≤ H k ^ (14 / 25 : ℝ) := by
    have hN : (highModuli k).card ≤ D := by
      calc
        _ ≤ (Ioc 0 D).card := card_le_card fun q h => mem_Ioc.mpr (hq q h)
        _ = D := by simp
    exact (by exact_mod_cast hN : ((highModuli k).card : ℝ) ≤ D).trans hD
  have hterm (q : ℕ) (hqmem : q ∈ highModuli k) : |c q| ≤ C * H k ^ η := by
    obtain ⟨hq₀, hqD⟩ := hq q hqmem
    have hqH : (q : ℝ) ≤ H k := (by exact_mod_cast hqD : (q : ℝ) ≤ D).trans (hD.trans hHD)
    exact (hc q hqmem).trans (hEnvelope (H k) hk.le q hq₀ hqH)
  have hCsum : (∑ q ∈ highModuli k, |c q|) ≤ C * H k ^ (14 / 25 + η) := by
    calc
      _ ≤ ∑ _q ∈ highModuli k, C * H k ^ η := sum_le_sum hterm
      _ = ((highModuli k).card : ℝ) * (C * H k ^ η) := by simp [nsmul_eq_mul]
      _ ≤ H k ^ (14 / 25 : ℝ) * (C * H k ^ η) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by
        rw [Real.rpow_add (zero_lt_one.trans hk)]
        ring
  have hmain := (typeI_weightedError_abs_le (highModuli k) E c v length a modulus hm).trans
    (mul_le_mul hCsum hv (sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
  have hpositive := Real.log_pos hk
  change |weightedError _ _ _| ≤ ε * (H k / Real.log (H k))
  refine hmain.trans ?_
  change C * H k ^ (14 / 25 + η) * H k ^ ρ ≤ _
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hpositive).mpr
  calc
    _ ≤ (C * H k ^ (14 / 25 + η) * H k ^ ρ) * ((ε / C) * H k ^ η) :=
      mul_le_mul_of_nonneg_left hlogk (by positivity)
    _ = ε * (H k ^ ((14 / 25 + η) + ρ + η)) := by
      repeat rw [Real.rpow_add (zero_lt_one.trans hk)]
      field_simp [hC.ne']
    _ = _ := by
      rw [show (14 / 25 + η) + ρ + η = (1 : ℝ) by dsimp [η]; ring, Real.rpow_one]

theorem typeI_high_interval_saving (J : ℕ) {ρ ε : ℝ} (hρ : ρ < 11 / 25) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ (E : Finset ℕ) (c v : ℕ → ℝ) (lower upper : ℕ → ℕ),
      (∀ q ∈ highModuli k, |c q| ≤ (J + 1 : ℝ) * (q.divisors.card : ℝ) ^ J) →
      (∑ e ∈ E, |v e|) ≤ ((2 ^ k : ℕ) : ℝ) ^ ρ →
      |weightedError (highModuli k) c (fun q =>
        typeIModulusError E v upper (2 ^ k + q) (2 * q) -
          typeIModulusError E v lower (2 ^ k + q) (2 * q))| ≤ ε * scale k := by
  filter_upwards [typeI_high_saving J hρ (half_pos hε)] with k hk E c v lower upper hc hv
  have hpos (q : ℕ) (hq : q ∈ highModuli k) : 0 < 2 * q :=
    Nat.mul_pos (by decide) (zero_le.trans_lt (mem_Ioc.mp (mem_filter.mp hq).1).1)
  have hl := hk E c v lower (fun q => 2 ^ k + q) (fun q => 2 * q) hpos hc hv
  have hu := hk E c v upper (fun q => 2 ^ k + q) (fun q => 2 * q) hpos hc hv
  have heq :
      weightedError (highModuli k) c (fun q =>
        typeIModulusError E v upper (2 ^ k + q) (2 * q) -
          typeIModulusError E v lower (2 ^ k + q) (2 * q)) =
      weightedError (highModuli k) c (fun q => typeIModulusError E v upper (2 ^ k + q) (2 * q)) -
        weightedError (highModuli k) c (fun q => typeIModulusError E v lower (2 ^ k + q) (2 * q)) := by
    simp only [weightedError, mul_sub, sum_sub_distrib]
  rw [heq]
  exact (abs_sub _ _).trans (by linarith)

 
 
theorem typeI_high_of_small_cofactors (J : ℕ) {γ ε : ℝ} (hγ : γ < 11 / 25) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ (E : Finset ℕ) (c v : ℕ → ℝ) (lower upper : ℕ → ℕ),
      (∀ q ∈ highModuli k, |c q| ≤ (J + 1 : ℝ) * (q.divisors.card : ℝ) ^ J) →
      (∀ e ∈ E, 0 < e ∧ (e : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ γ ∧
        |v e| ≤ (J + 1 : ℝ) * (e.divisors.card : ℝ) ^ J) →
      |weightedError (highModuli k) c (fun q =>
        typeIModulusError E v upper (2 ^ k + q) (2 * q) -
          typeIModulusError E v lower (2 ^ k + q) (2 * q))| ≤ ε * scale k := by
  let H (k : ℕ) : ℝ := (2 ^ k : ℕ)
  let η := (11 / 25 - γ) / 4
  have hη : 0 < η := by dsimp [η]; linarith
  have hγ' : γ + 2 * η < 11 / 25 := by dsimp [η]; linarith
  obtain ⟨C, hC, hEnvelope⟩ := divisor_envelope J hη
  have hH : Tendsto H atTop atTop := by
    simpa only [H, Nat.cast_pow, Nat.cast_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  filter_upwards [hH.eventually_ge_atTop 1, ((tendsto_rpow_atTop hη).comp hH).eventually_ge_atTop C,
    typeI_high_interval_saving J hγ' hε] with k hk hCk hsave E c v lower upper hc hv
  change C ≤ H k ^ η at hCk
  have hH₀ := zero_lt_one.trans_le hk
  have hcard : (E.card : ℝ) ≤ H k ^ γ := by
    have hsub : E ⊆ Ioc 0 ⌊H k ^ γ⌋₊ := by
      intro e he
      exact mem_Ioc.mpr ⟨(hv e he).1, Nat.le_floor (hv e he).2.1⟩
    have h := card_le_card hsub
    rw [Nat.card_Ioc, Nat.sub_zero] at h
    exact (by exact_mod_cast h : (E.card : ℝ) ≤ (⌊H k ^ γ⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
  have hterm (e : ℕ) (he : e ∈ E) : |v e| ≤ C * H k ^ η := by
    obtain ⟨he₀, heH, heV⟩ := hv e he
    exact heV.trans (hEnvelope (H k) hk e he₀
      (heH.trans (Real.rpow_le_self_of_one_le hk (by linarith))))
  apply hsave E c v lower upper hc
  change (∑ e ∈ E, |v e|) ≤ H k ^ (γ + 2 * η)
  calc
    _ ≤ ∑ _e ∈ E, C * H k ^ η := sum_le_sum hterm
    _ = (E.card : ℝ) * (C * H k ^ η) := by simp [nsmul_eq_mul]
    _ ≤ H k ^ γ * (H k ^ η * H k ^ η) := by
      gcongr
    _ = _ := by rw [show 2 * η = η + η by ring, Real.rpow_add hH₀ γ, Real.rpow_add hH₀ η]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3TypePrefix

-/
section
open Filter Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta

namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

private theorem r3_unit_sum {q : ℕ} [NeZero q] (m : ℕ) :
    (∑ v : (ZMod q)ˣ, if m % q = (v : ZMod q).val % q then (1 : ℝ) else 0) =
      if m.Coprime q then 1 else 0 := by
  simp only [← ZMod.natCast_eq_natCast_iff', ZMod.natCast_zmod_val]
  by_cases hc : m.Coprime q
  · obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime m q).2 hc
    rw [ite_eq_left hc, ← hu]
    simp only [Units.val_inj, sum_ite_eq, mem_univ, ite_true]
  · rw [ite_eq_right hc]
    exact sum_eq_zero fun v _ => ite_eq_right fun h =>
      hc ((ZMod.isUnit_iff_coprime m q).1 ⟨v, h.symm⟩)

private theorem r3_nonunit_prefix {q a u : ℕ} [NeZero q]
    (ha : a.Coprime q) (hu : ¬ u.Coprime q) (N : ℕ) :
    typeIPrefix N q a u = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => hu ?_
  have h : (↑(u*x) : ZMod q) = (a : ZMod q) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).2 (mem_filter.mp hx).2
  have hx' : (u*x).Coprime q := by
    rw [← ZMod.isUnit_iff_coprime, h, ZMod.isUnit_iff_coprime]
    exact ha
  exact (Nat.coprime_mul_iff_left.mp hx').1

private theorem r3_prefix_sum {q a : ℕ} [NeZero q] (ha : a.Coprime q) (N u : ℕ) :
    |∑ x ∈ range N, ((if (u*x) % q = a % q then (1 : ℝ) else 0) -
       if (u*x).Coprime q then (q.totient : ℝ)⁻¹ else 0)| ≤ 2 := by
  have hq : 0 < q := NeZero.pos _
  let T (b : ℕ) : ℝ := (typeIPrefix N q b u).card
  have he (b : ℕ) :
      (∑ x ∈ range N, if (u*x) % q = b % q then (1:ℝ) else 0) = T b := by
    simp [T, typeIPrefix]
  have hb (v : (ZMod q)ˣ) : |T a - T (v : ZMod q).val| ≤ 2 := by
    by_cases hu : u.Coprime q
    · have h1 := abs_le.mp (typeIPrefix_error_abs_le_one hq hu N a)
      have h2 := abs_le.mp (typeIPrefix_error_abs_le_one hq hu N (v : ZMod q).val)
      unfold T
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hv : (v : ZMod q).val.Coprime q := by
        rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
        exact v.isUnit
      simp [T, r3_nonunit_prefix ha hu, r3_nonunit_prefix hv hu]
  have hi (m : ℕ) : (if m.Coprime q then (q.totient : ℝ)⁻¹ else 0) =
      (∑ v : (ZMod q)ˣ, if m % q = (v : ZMod q).val % q then (1:ℝ) else 0) *
        (q.totient : ℝ)⁻¹ := by
    rw [r3_unit_sum]
    split <;> simp
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [sum_sub_distrib, he]
  simp only [hi, ← sum_mul]
  rw [sum_comm]
  simp only [he]
  rw [← div_eq_mul_inv, sub_div' hφ.ne', abs_div, abs_of_pos hφ, div_le_iff₀ hφ]
  have hs := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) (fun v _ => hb v))
  rw [sum_sub_distrib, sum_const, sum_const, card_univ, ZMod.card_units_eq_totient,
    nsmul_eq_mul, nsmul_eq_mul] at hs
  simpa [mul_comm] using hs

def r3OddKernel (H r n : ℕ) : ℝ := if Odd n then hbKernel H r n else 0

theorem r3_odd_kernel_prefix {H r : ℕ} (hH : Even H) (hr : Odd r) (hc : H.Coprime r)
    (N u : ℕ) : |∑ x ∈ range N, r3OddKernel H r (u*x)| ≤ 2 := by
  have hq : 0 < 2*r := Nat.mul_pos (by decide) hr.pos
  letI : NeZero (2*r) := ⟨hq.ne'⟩
  have he (x : ℕ) : (u*x) % (2*r) = (H+r) % (2*r) ↔
      Odd (u*x) ∧ (u*x) % r = H % r := by
    have h := Set.ext_iff.mp (congrArg (fun s : Finset ℕ => (s : Set ℕ))
      (typeIPrefix_double_eq hH hr (x+1) u)) x
    simpa [typeIPrefix] using h
  have ht : (2*r).totient = r.totient := by
    rw [Nat.totient_mul hr.coprime_two_left, Nat.totient_two, one_mul]
  refine le_trans (le_of_eq (congrArg abs (Finset.sum_congr rfl ?_)))
    (r3_prefix_sum (coprime_doubled_modulus hH hr hc) N u)
  intro x _
  simp only [he, Nat.coprime_mul_iff_right, Nat.coprime_two_right, ht]
  by_cases ho : Odd (u*x) <;> simp [r3OddKernel, hbKernel, ho]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3TypeAbel

-/
section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta

namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r3_abel_bound (w f : ℕ → ℝ) (hw : Monotone w) (h0 : w 0 = 0)
    (hf : ∀ N, |∑ x ∈ range N, f x| ≤ 2) (B : ℕ) :
    |∑ x ∈ range (B+1), w x * f x| ≤ 4 * w B := by
  let S (j : ℕ) := ∑ x ∈ range (j+1), f x
  have hi (j : ℕ) : (∑ x ∈ range (j+1), w x * f x) =
      w j * S j - ∑ x ∈ range j, (w (x+1) - w x) * S x := by
    induction j with
    | zero => simp [S]
    | succ j ih =>
      have hs : S (j+1) = S j + f (j+1) := sum_range_succ _ _
      rw [sum_range_succ, ih, hs, sum_range_succ (fun x => (w (x+1)-w x)*S x)]
      ring
  have h₁ : |w B * S B| ≤ w B * 2 := by
    have hn : 0 ≤ w B := h0 ▸ hw (Nat.zero_le B)
    rw [abs_mul, abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left (hf _) hn
  have h₂ : |∑ x ∈ range B, (w (x+1)-w x)*S x| ≤ w B * 2 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hb (x : ℕ) (_ : x ∈ range B) :
        |(w (x+1)-w x)*S x| ≤ (w (x+1)-w x)*2 := by
      have hn := sub_nonneg.mpr (hw (Nat.le_succ x))
      rw [abs_mul, abs_of_nonneg hn]
      exact mul_le_mul_of_nonneg_left (hf _) hn
    refine (sum_le_sum hb).trans_eq ?_
    rw [← sum_mul, sum_range_sub, h0, sub_zero]
  rw [hi]
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

def R3Increasing (A : ArithmeticFunction ℝ) : Prop :=
  Monotone A ∧ ∀ n, A n ≤ 1 + Real.log n

theorem r3_log_increasing : R3Increasing log := by
  constructor
  · intro m n h
    by_cases hm : m = 0
    · simpa [hm, log_apply] using Real.log_natCast_nonneg n
    · simp only [log_apply]
      exact Real.log_le_log (by positivity) (by exact_mod_cast h)
  · intro n
    rw [log_apply]
    linarith

theorem r3_zeta_increasing : R3Increasing (ζ : ArithmeticFunction ℝ) := by
  constructor
  · intro m n h
    by_cases hm : m = 0
    · simp [hm, natCoe_apply]
      split <;> norm_num
    · have hn : n ≠ 0 := by omega
      simp [natCoe_apply, zeta_apply_ne hm, zeta_apply_ne hn]
  · intro n
    rw [natCoe_apply, zeta_apply]
    split <;> push_cast <;> linarith [Real.log_natCast_nonneg n]

theorem r3_long_increasing (H : ℕ) {A : ArithmeticFunction ℝ} (ha : R3Increasing A) :
    Monotone (r3Long H A) := by
  intro m n h
  change (if m ≤ r3Cut H then 0 else A m) ≤ (if n ≤ r3Cut H then 0 else A n)
  have hn := ha.1 (Nat.zero_le n)
  simp only [ArithmeticFunction.map_zero] at hn
  split <;> split
  · exact le_rfl
  · exact hn
  · omega
  · exact ha.1 h

theorem r3_long_interval {H r : ℕ} (hH : Even H) (hr : Odd r) (hc : H.Coprime r)
    (hpos : 0 < H) {u : ℕ} (hu : 0 < u)
    {A : ArithmeticFunction ℝ} (ha : R3Increasing A) :
    |∑ x ∈ Ioc 0 H, r3Long H A x * hbMask H r (u*x)| ≤ 4 * (1 + Real.log H) := by
  let B := (H-1) / u
  have hB : B ≤ H := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have hm : Monotone (r3Long H A) := r3_long_increasing H ha
  have hl : r3Long H A B ≤ 1 + Real.log H := by
    refine (hm hB).trans ?_
    change (if H ≤ r3Cut H then 0 else A H) ≤ _
    split
    · linarith [Real.log_natCast_nonneg H]
    · exact ha.2 H
  have he : (∑ x ∈ Ioc 0 H, r3Long H A x * hbMask H r (u*x)) =
      (∑ x ∈ range (B+1), r3Long H A x * r3OddKernel H r (u*x)) := by
    have hs : Ioc 0 B ⊆ Ioc 0 H := Ioc_subset_Ioc_right hB
    have ht : Ioc 0 B ⊆ range (B+1) := fun x hx =>
      mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hx).2)
    have hxB (x : ℕ) : x ≤ B ↔ u*x < H := by
      unfold B
      rw [Nat.le_div_iff_mul_le hu, Nat.mul_comm]
      omega
    rw [← sum_subset hs, ← sum_subset ht]
    · apply sum_congr rfl
      intro x hx
      simp [hbMask, (hxB x).1 (mem_Ioc.mp hx).2, r3OddKernel]
    · intro x hx hx'
      have h0 : x = 0 := by
        simp only [mem_Ioc, mem_range] at hx hx'
        omega
      simp [h0]
    · intro x hx hx'
      have h : ¬ u*x < H := fun h => hx' (mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1,(hxB x).2 h⟩)
      simp [hbMask,h]
  rw [he]
  exact (r3_abel_bound _ (fun x => r3OddKernel H r (u*x)) hm ArithmeticFunction.map_zero
    (fun N => r3_odd_kernel_prefix hH hr hc N u) B).trans
      (mul_le_mul_of_nonneg_left hl (by norm_num))

end
end Goldbach.Dyadic2k.HighModulus
end

