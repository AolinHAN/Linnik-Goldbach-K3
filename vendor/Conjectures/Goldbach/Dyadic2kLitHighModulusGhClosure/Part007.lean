import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part006
import Conjectures.Goldbach.GrhProgressionError


/- Source module MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDivisorMean

-/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Finset

  
def fouvryTau (k : ℕ) : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ k

@[simp] theorem fouvryTau_zero (k : ℕ) : fouvryTau k 0 = 0 :=
  ArithmeticFunction.map_zero

theorem fouvryTau_multiplicative (k : ℕ) : (fouvryTau k).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.pow

@[simp] theorem fouvryTau_one (k : ℕ) : fouvryTau k 1 = 1 :=
  (fouvryTau_multiplicative k).map_one

theorem fouvryTau_order_one {n : ℕ} (hn : n ≠ 0) : fouvryTau 1 n = 1 := by
  simp [fouvryTau, ArithmeticFunction.zeta_apply, hn]

theorem fouvryTau_succ (k n : ℕ) :
    fouvryTau (k + 1) n = ∑ d ∈ n.divisors, fouvryTau k d := by
  exact ArithmeticFunction.coe_mul_zeta_apply (f := fouvryTau k)

theorem fouvryTau_two (n : ℕ) : fouvryTau 2 n = n.divisors.card := by
  rw [show 2 = 1 + 1 from rfl, fouvryTau_succ]
  trans ∑ _d ∈ n.divisors, 1
  · exact sum_congr rfl (fun d hd => fouvryTau_order_one (Nat.pos_of_mem_divisors hd).ne')
  · simp

theorem fouvryTau_prime_pow {p : ℕ} (hp : p.Prime) (k a : ℕ) :
    fouvryTau k (p ^ a) = k.multichoose a := by
  induction k generalizing a with
  | zero =>
    cases a with
    | zero => simp
    | succ a =>
      simp [fouvryTau, hp.ne_one]
  | succ k ih =>
    rw [fouvryTau_succ, Nat.sum_divisors_prime_pow hp]
    simp_rw [ih]
    rw [Nat.sum_range_multichoose, Nat.multichoose_eq]
    rw [show k + 1 + a - 1 = a + k by omega]
    exact Nat.choose_symm_of_eq_add (by omega)

private theorem multichoose_step (k a : ℕ) :
    k.multichoose (a + 1) * (a + 1) = k.multichoose a * (k + a) := by
  cases k with
  | zero => cases a <;> simp
  | succ k =>
    simp only [Nat.multichoose_eq]
    rw [show k + 1 + (a + 1) - 1 = k + a + 1 by omega,
      show k + 1 + a - 1 = k + a by omega,
      show k + 1 + a = k + a + 1 by omega]
    exact (Nat.add_one_mul_choose_eq (k + a) a).symm.trans (Nat.mul_comm _ _)

private theorem multichoose_mul_le (k l a : ℕ) :
    k.multichoose a * l.multichoose a ≤ (k * l).multichoose a := by
  cases k with
  | zero => cases a <;> simp
  | succ k =>
    cases l with
    | zero => cases a <;> simp
    | succ l =>
    induction a with
    | zero => simp
    | succ a ih =>
      have hstep := multichoose_step (k + 1) a
      have hstep' := multichoose_step (l + 1) a
      have hstep'' := multichoose_step ((k + 1) * (l + 1)) a
      have hratio : (k + 1 + a) * (l + 1 + a) ≤
          ((k + 1) * (l + 1) + a) * (a + 1) := by
        nlinarith [Nat.zero_le (a * k * l)]
      apply le_of_mul_le_mul_right (a := (a + 1) ^ 2) _ (by positivity)
      calc
        (k + 1).multichoose (a + 1) * (l + 1).multichoose (a + 1) * (a + 1) ^ 2 =
            ((k + 1).multichoose a * (l + 1).multichoose a) *
              ((k + 1 + a) * (l + 1 + a)) := by
              calc
                _ = ((k + 1).multichoose (a + 1) * (a + 1)) *
                    ((l + 1).multichoose (a + 1) * (a + 1)) := by ring
                _ = _ := by rw [hstep, hstep']; ring
        _ ≤ ((k + 1) * (l + 1)).multichoose a *
            (((k + 1) * (l + 1) + a) * (a + 1)) := Nat.mul_le_mul ih hratio
        _ = ((k + 1) * (l + 1)).multichoose (a + 1) * (a + 1) ^ 2 := by
              rw [← mul_assoc, ← hstep'']
              ring
        _ ≤ _ := le_rfl

 
 
theorem fouvryTau_mul_le (k l n : ℕ) :
    fouvryTau k n * fouvryTau l n ≤ fouvryTau (k * l) n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  rw [(fouvryTau_multiplicative k).multiplicative_factorization _ hn,
    (fouvryTau_multiplicative l).multiplicative_factorization _ hn,
    (fouvryTau_multiplicative (k * l)).multiplicative_factorization _ hn]
  simp only [Finsupp.prod, Nat.support_factorization]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro p hp
  simp only [fouvryTau_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  exact multichoose_mul_le _ _ _

 
 
theorem fouvryTau_sq_le (k n : ℕ) : fouvryTau k n ^ 2 ≤ fouvryTau (k ^ 2) n := by
  simpa only [pow_two] using fouvryTau_mul_le k k n

 
 
theorem fouvryTau_pow_le (k r : ℕ) {n : ℕ} (hn : n ≠ 0) :
    fouvryTau k n ^ r ≤ fouvryTau (k ^ r) n := by
  induction r with
  | zero => simp [fouvryTau_order_one hn]
  | succ r ih =>
    calc
      _ = fouvryTau k n ^ r * fouvryTau k n := pow_succ _ _
      _ ≤ fouvryTau (k ^ r) n * fouvryTau k n := Nat.mul_le_mul_right _ ih
      _ ≤ fouvryTau (k ^ r * k) n := fouvryTau_mul_le _ _ _
      _ = _ := by rw [pow_succ]

  
theorem le_totient_mul_fouvryTau_two (n : ℕ) :
    n ≤ n.totient * fouvryTau 2 n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  calc
    n = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
    _ ≤ ∑ _d ∈ n.divisors, n.totient := by
      apply sum_le_sum
      intro d hd
      exact Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn))
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = n.totient * fouvryTau 2 n := by simp [fouvryTau_two, Nat.mul_comm]

 
 
theorem fouvryTau_div_totient_le (k n : ℕ) :
    (fouvryTau k n : ℝ) / n.totient ≤ (fouvryTau (2 * k) n : ℝ) / n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hφpos : (0 : ℝ) < n.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have hbound : (n : ℝ) ≤ (n.totient : ℝ) * fouvryTau 2 n := by
    exact_mod_cast le_totient_mul_fouvryTau_two n
  have hprod : (fouvryTau 2 n : ℝ) * fouvryTau k n ≤ fouvryTau (2 * k) n := by
    exact_mod_cast fouvryTau_mul_le 2 k n
  apply (div_le_div_iff₀ hφpos hnpos).mpr
  calc
    (fouvryTau k n : ℝ) * n ≤
        (fouvryTau k n : ℝ) * (n.totient * (fouvryTau 2 n : ℝ)) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ((fouvryTau 2 n : ℝ) * fouvryTau k n) * n.totient := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hprod hφpos.le

private noncomputable def reciprocalSum (N : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 N, (d : ℝ)⁻¹

private theorem reciprocalSum_nonneg (N : ℕ) : 0 ≤ reciprocalSum N :=
  Finset.sum_nonneg (fun _ _ => by positivity)

private theorem reciprocalSum_mono {M N : ℕ} (h : M ≤ N) :
    reciprocalSum M ≤ reciprocalSum N :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right h)
    (fun _ _ _ => by positivity)

private theorem reciprocalSum_le_log (N : ℕ) :
    reciprocalSum N ≤ 1 + Real.log N := by
  convert harmonic_le_one_add_log N using 1
  have heq : Ioc 0 N = Icc 1 N := by ext; simp only [mem_Ioc, mem_Icc]; omega
  simp [reciprocalSum, harmonic_eq_sum_Icc, heq]

private noncomputable def reciprocalTau (k : ℕ) : ArithmeticFunction ℝ where
  toFun n := (fouvryTau k n : ℝ) / n
  map_zero' := by simp

private theorem reciprocalTau_succ (k : ℕ) :
    reciprocalTau (k + 1) = reciprocalTau k * reciprocalTau 1 := by
  ext n
  change (fouvryTau (k + 1) n : ℝ) / n = _
  rw [show fouvryTau (k + 1) = fouvryTau k * fouvryTau 1 by
    change ArithmeticFunction.zeta ^ (k + 1) =
      ArithmeticFunction.zeta ^ k * ArithmeticFunction.zeta ^ 1
    rw [pow_one, pow_succ]]
  rw [ArithmeticFunction.mul_apply, Nat.cast_sum, sum_div, ArithmeticFunction.mul_apply]
  apply sum_congr rfl
  intro d hd
  have heq : (n : ℝ) = (d.1 : ℝ) * d.2 := by
    exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hd).1.symm
  change ((fouvryTau k d.1 * fouvryTau 1 d.2 : ℕ) : ℝ) / n =
    ((fouvryTau k d.1 : ℝ) / d.1) * ((fouvryTau 1 d.2 : ℝ) / d.2)
  rw [heq, Nat.cast_mul, div_mul_div_comm]

private theorem sum_reciprocalTau_le (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, reciprocalTau k n) ≤ reciprocalSum N ^ k := by
  induction k with
  | zero =>
    simp only [reciprocalTau, fouvryTau, pow_zero, ArithmeticFunction.one_apply]
    simp [ite_div]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [reciprocalTau_succ, ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter]
    calc
      _ ≤ ∑ d ∈ Ioc 0 N ×ˢ Ioc 0 N, reciprocalTau k d.1 * reciprocalTau 1 d.2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun d _ _ => by
            change 0 ≤ ((fouvryTau k d.1 : ℝ) / d.1) *
              ((fouvryTau 1 d.2 : ℝ) / d.2)
            positivity)
      _ = (∑ d ∈ Ioc 0 N, reciprocalTau k d) * reciprocalSum N := by
        rw [sum_product, reciprocalSum, sum_mul_sum]
        apply sum_congr rfl
        intro d _
        apply sum_congr rfl
        intro e he
        change _ * ((fouvryTau 1 e : ℝ) / e) = _ * (e : ℝ)⁻¹
        rw [fouvryTau_order_one (mem_Ioc.mp he).1.ne', Nat.cast_one, one_div]
      _ ≤ reciprocalSum N ^ (k + 1) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right ih (reciprocalSum_nonneg _)

  
theorem sum_fouvryTau_div_le_real (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) / n) ≤ (1 + Real.log x) ^ k := by
  have heq : reciprocalSum ⌊x⌋₊ = (harmonic ⌊x⌋₊ : ℝ) := by
    have hI : Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ := by
      ext; simp only [mem_Ioc, mem_Icc]; omega
    simp [reciprocalSum, harmonic_eq_sum_Icc, hI]
  exact (sum_reciprocalTau_le k ⌊x⌋₊).trans
    (pow_le_pow_left₀ (reciprocalSum_nonneg _)
      (heq ▸ harmonic_floor_le_one_add_log x hx) _)

 
 
theorem sum_fouvryTau_div_totient_le_real (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) / n.totient) ≤
      (1 + Real.log x) ^ (2 * k) := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau (2 * k) n : ℝ) / n :=
      sum_le_sum (fun n _ => fouvryTau_div_totient_le k n)
    _ ≤ _ := sum_fouvryTau_div_le_real _ hx

private theorem sum_fouvryTau_le_harmonic (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, (fouvryTau (k + 1) n : ℝ)) ≤
      N * reciprocalSum N ^ k := by
  induction k generalizing N with
  | zero =>
    simp only [zero_add, pow_zero, mul_one]
    have : ∑ n ∈ Ioc 0 N, fouvryTau 1 n = N := by
      simpa [fouvryTau] using ArithmeticFunction.sum_Ioc_zeta N
    exact_mod_cast this.le
  | succ k ih =>
    have hrec : ∑ n ∈ Ioc 0 N, fouvryTau (k + 1 + 1) n =
        ∑ d ∈ Ioc 0 N, ∑ n ∈ Ioc 0 (N / d), fouvryTau (k + 1) n := by
      change (∑ n ∈ Ioc 0 N,
        (ArithmeticFunction.zeta ^ (k + 1 + 1)) n) = _
      rw [pow_succ', ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
      apply sum_congr rfl
      intro d hd
      rw [ArithmeticFunction.zeta_apply_ne (mem_Ioc.mp hd).1.ne', one_mul]
      rfl
    rw [show (∑ n ∈ Ioc 0 N, (fouvryTau (k + 1 + 1) n : ℝ)) =
        ∑ d ∈ Ioc 0 N, ∑ n ∈ Ioc 0 (N / d), (fouvryTau (k + 1) n : ℝ) by
          exact_mod_cast hrec]
    calc
      _ ≤ ∑ d ∈ Ioc 0 N, (N / d : ℕ) * reciprocalSum (N / d) ^ k :=
        sum_le_sum (fun d _ => ih (N / d))
      _ ≤ ∑ d ∈ Ioc 0 N, ((N : ℝ) / d) * reciprocalSum N ^ k := by
        apply sum_le_sum
        intro d hd
        apply mul_le_mul
        · exact Nat.cast_div_le
        · exact pow_le_pow_left₀ (reciprocalSum_nonneg _) (reciprocalSum_mono (Nat.div_le_self _ _)) _
        · exact pow_nonneg (reciprocalSum_nonneg _) _
        · positivity
      _ = N * reciprocalSum N ^ (k + 1) := by
        simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum, reciprocalSum, pow_succ]
        ring

  
theorem sum_fouvryTau_le (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, (fouvryTau (k + 1) n : ℝ)) ≤
      N * (1 + Real.log N) ^ k := by
  refine (sum_fouvryTau_le_harmonic k N).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (reciprocalSum_nonneg _) (reciprocalSum_le_log _) _) (by positivity)

  
theorem sum_fouvryTau_le_real {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ)) ≤
      x * (1 + Real.log x) ^ (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hfloor : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hlog : 1 + Real.log (⌊x⌋₊ : ℝ) ≤ 1 + Real.log x := by
    have := Real.log_le_log (by exact_mod_cast (show 0 < ⌊x⌋₊ by omega))
      (Nat.floor_le (by linarith : 0 ≤ x))
    linarith
  have hnonneg : 0 ≤ 1 + Real.log (⌊x⌋₊ : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ ⌊x⌋₊ by exact_mod_cast hfloor)
    linarith
  simpa only [Nat.succ_sub_one] using
    (sum_fouvryTau_le j ⌊x⌋₊).trans
      (mul_le_mul (Nat.floor_le (by linarith)) (pow_le_pow_left₀ hnonneg hlog j)
        (pow_nonneg hnonneg j) (by linarith : 0 ≤ x))

  
theorem sum_fouvryTau_pow_le_real {k : ℕ} (hk : 1 ≤ k) (r : ℕ)
    {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) ^ r) ≤
      x * (1 + Real.log x) ^ (k ^ r - 1) := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau (k ^ r) n : ℝ) := by
      apply sum_le_sum
      intro n hn
      exact_mod_cast fouvryTau_pow_le k r (mem_Ioc.mp hn).1.ne'
    _ ≤ _ := sum_fouvryTau_le_real (Nat.one_le_pow r k hk) hx

  
theorem sum_fouvryTau_sq_le_real {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) ^ 2) ≤
      x * (1 + Real.log x) ^ (k ^ 2 - 1) := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau (k ^ 2) n : ℝ) := by
      apply sum_le_sum
      intro n _
      exact_mod_cast fouvryTau_sq_le k n
    _ ≤ _ := sum_fouvryTau_le_real (by nlinarith) hx

 
 
theorem sum_alpha_sq_le_fouvryTau {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 1 ≤ x)
    (S : Finset ℕ) (hS : S ⊆ Ioc 0 ⌊x⌋₊) (α : ℕ → ℝ)
    (hα : ∀ n ∈ S, |α n| ≤ (fouvryTau k n : ℝ)) :
    (∑ n ∈ S, α n ^ 2) ≤ x * (1 + Real.log x) ^ (k ^ 2 - 1) := by
  calc
    _ ≤ ∑ n ∈ S, (fouvryTau k n : ℝ) ^ 2 := by
      apply sum_le_sum
      intro n hn
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (α n)) (hα n hn) 2
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := sum_fouvryTau_sq_le_real hk hx

 
 
theorem sum_alpha_sq_dyadic_le {k : ℕ} (hk : 1 ≤ k) {M : ℝ} (hM : 1 ≤ M)
    (S : Finset ℕ) (hS : ∀ n ∈ S, M ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * M)
    (α : ℕ → ℝ) (hα : ∀ n ∈ S, |α n| ≤ (fouvryTau k n : ℝ)) :
    (∑ n ∈ S, α n ^ 2) ≤ 2 * M * (1 + Real.log (2 * M)) ^ (k ^ 2 - 1) := by
  apply sum_alpha_sq_le_fouvryTau hk (by linarith : 1 ≤ 2 * M) S _ α hα
  intro n hn
  have h := hS n hn
  apply mem_Ioc.mpr
  constructor
  · have : (0 : ℝ) < n := by linarith
    exact_mod_cast this
  · exact Nat.le_floor h.2

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end

/- Source module ABLShiftedDivisorMoments

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Finset MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

noncomputable section

def ablShiftedDivisorArgument (a u : ℕ) : ℕ := ((u : ℤ) - (a : ℤ)).natAbs

private theorem abl_divisorPower_sum_le {X : ℕ} (hX : 0 < X) (J : ℕ) :
    (∑ n ∈ Ioc 0 X, (n.divisors.card : ℝ) ^ J) ≤ (X : ℝ) * (1 + Real.log X) ^ (2 ^ J - 1) := by
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  simpa only [fouvryTau_two, Nat.floor_natCast] using sum_fouvryTau_pow_le_real (k := 2) (by decide) J hX'

  
theorem abl_sum_shifted_divisorPower_le {a X : ℕ} (ha : a ≤ X) (J : ℕ) :
    (∑ u ∈ (Ioc 0 X).erase a, ((ablShiftedDivisorArgument a u).divisors.card : ℝ) ^ J) ≤
      2 * ∑ v ∈ Ioc 0 X, (v.divisors.card : ℝ) ^ J := by
  classical
  let I := (Ioc 0 X).erase a
  let L := I.filter (fun u => u ≤ a)
  let R := I.filter (fun u => ¬u ≤ a)
  let g := ablShiftedDivisorArgument a
  let f (u : ℕ) : ℝ := (u.divisors.card : ℝ) ^ J
  have hMaps : ∀ u ∈ I, g u ∈ Ioc 0 X := by
    intro u hu
    obtain ⟨hne, hu⟩ := mem_erase.mp hu
    obtain ⟨_, huX⟩ := mem_Ioc.mp hu
    dsimp only [g, ablShiftedDivisorArgument]
    apply mem_Ioc.mpr
    omega
  have hInjL : Set.InjOn g L := by
    intro u hu v hv he
    have hu' := (mem_filter.mp hu).2
    have hv' := (mem_filter.mp hv).2
    dsimp only [g, ablShiftedDivisorArgument] at he
    omega
  have hInjR : Set.InjOn g R := by
    intro u hu v hv he
    have hu' := (mem_filter.mp hu).2
    have hv' := (mem_filter.mp hv).2
    dsimp only [g, ablShiftedDivisorArgument] at he
    omega
  have hfiber (S : Finset ℕ) (hS : S ⊆ I) (hInj : Set.InjOn g S) :
      (∑ u ∈ S, f (g u)) ≤ ∑ u ∈ Ioc 0 X, f u := by
    rw [← sum_image hInj]
    exact sum_le_sum_of_subset_of_nonneg
      (fun _ hu => by obtain ⟨v, hv, rfl⟩ := mem_image.mp hu; exact hMaps v (hS hv))
      (fun _ _ _ => by dsimp only [f]; positivity)
  change (∑ u ∈ I, f (g u)) ≤ 2 * ∑ v ∈ Ioc 0 X, f v
  rw [← sum_filter_add_sum_filter_not I (fun u => u ≤ a)]
  exact (add_le_add (hfiber L (filter_subset _ _) hInjL) (hfiber R (filter_subset _ _) hInjR)).trans_eq (by ring)

 
 
theorem abl_sq_sum_shifted_divisor_factorPairs_le {a X J K : ℕ} (ha : a ≤ X) (hX : 0 < X)
    (S : Finset (ℕ × ℕ)) (hS : ∀ p ∈ S, p.1 * p.2 ∈ (Ioc 0 X).erase a) :
    (∑ p ∈ S, ((ablShiftedDivisorArgument a (p.1 * p.2)).divisors.card : ℝ) ^ J *
      (p.2.divisors.card : ℝ) ^ K) ^ 2 ≤
      2 * (X : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) ^ ((2 ^ (2 * J) - 1) + (2 ^ (2 * (K + 1)) - 1)) := by
  classical
  let I := (Ioc 0 X).erase a
  let g (p : ℕ × ℕ) := p.1 * p.2
  let A (u : ℕ) : ℝ := ((ablShiftedDivisorArgument a u).divisors.card : ℝ) ^ J
  let B (u : ℕ) : ℝ := (u.divisors.card : ℝ) ^ (K + 1)
  let F (p : ℕ × ℕ) : ℝ := A (g p) * (p.2.divisors.card : ℝ) ^ K
  have hsum : (∑ p ∈ S, F p) ≤ ∑ u ∈ I, A u * B u := by
    rw [← sum_fiberwise_of_maps_to (g := g) hS F]
    refine sum_le_sum fun u hu => ?_
    let T := S.filter (fun p => g p = u)
    have hu₀ := (mem_Ioc.mp (mem_erase.mp hu).2).1
    have hmap (p : ℕ × ℕ) (hp : p ∈ T) : p.2 ∣ u := by
      have he := (mem_filter.mp hp).2
      exact he ▸ dvd_mul_left p.2 p.1
    have hcard : T.card ≤ u.divisors.card := by
      refine card_le_card_of_injOn Prod.snd (fun p hp => Nat.mem_divisors.mpr ⟨hmap p hp, hu₀.ne'⟩) ?_
      rintro ⟨m, n⟩ hp ⟨m', n'⟩ hp' hn
      change n = n' at hn
      subst n'
      have h₁ : m * n = u := (mem_filter.mp hp).2
      have h₂ : m' * n = u := (mem_filter.mp hp').2
      have hn₀ : 0 < n := Nat.pos_of_dvd_of_pos (hmap _ hp) hu₀
      have hm := Nat.eq_of_mul_eq_mul_right hn₀ (h₁.trans h₂.symm)
      subst m'
      rfl
    calc
      _ ≤ ∑ _ ∈ T, A u * (u.divisors.card : ℝ) ^ K := by
        refine sum_le_sum fun p hp => ?_
        have he := (mem_filter.mp hp).2
        dsimp only [F]
        rw [he]
        apply mul_le_mul_of_nonneg_left _ (by dsimp only [A]; positivity)
        apply pow_le_pow_left₀ (Nat.cast_nonneg _) _
        exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hu₀.ne' (hmap p hp))
      _ ≤ (u.divisors.card : ℝ) * (A u * (u.divisors.card : ℝ) ^ K) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by dsimp only [A]; positivity)
      _ = _ := by dsimp only [B]; rw [pow_succ]; ring
  have hF : 0 ≤ ∑ p ∈ S, F p := sum_nonneg fun _ _ => by dsimp only [F, A]; positivity
  refine (pow_le_pow_left₀ hF hsum 2).trans ((sum_mul_sq_le_sq_mul_sq I A B).trans ?_)
  have hA : (∑ u ∈ I, A u ^ 2) ≤ 2 * ((X : ℝ) * (1 + Real.log X) ^ (2 ^ (2 * J) - 1)) := by
    dsimp only [A]
    simp only [← pow_mul, Nat.mul_comm J 2]
    exact (abl_sum_shifted_divisorPower_le ha (2 * J)).trans
      (mul_le_mul_of_nonneg_left (abl_divisorPower_sum_le hX _) (by norm_num))
  have hB : (∑ u ∈ I, B u ^ 2) ≤ (X : ℝ) * (1 + Real.log X) ^ (2 ^ (2 * (K + 1)) - 1) := by
    dsimp only [B]
    simp only [← pow_mul, Nat.mul_comm (K + 1) 2]
    exact (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)).trans
      (abl_divisorPower_sum_le hX _)
  exact (mul_le_mul hA hB (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq (by rw [pow_add]; ring)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3Sparse

-/
section
open Finset Filter MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
private theorem r3_absMass_divisorPower_sum {X : ℕ} (hX : 0 < X) (J : ℕ) :
    (∑ u ∈ Ioc 0 X, (u.divisors.card : ℝ) ^ J) ≤ (X : ℝ) * (1 + Real.log X) ^ (2 ^ J - 1) := by
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  simpa only [fouvryTau_two, Nat.floor_natCast] using sum_fouvryTau_pow_le_real (k := 2) (by decide) J hX'

private theorem r3_absMass_divisorPower_totient_sum {X : ℕ} (hX : 0 < X) (J : ℕ) :
    (∑ q ∈ Ioc 0 X, (q.divisors.card : ℝ) ^ J / (q.totient : ℝ)) ≤ (1 + Real.log X) ^ (2 * 2 ^ J) := by
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  calc
    _ ≤ ∑ q ∈ Ioc 0 X, (fouvryTau (2 ^ J) q : ℝ) / (q.totient : ℝ) := by
      refine sum_le_sum fun q hq => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rw [← fouvryTau_two]
      exact_mod_cast fouvryTau_pow_le 2 J (mem_Ioc.mp hq).1.ne'
    _ ≤ _ := by simpa only [Nat.floor_natCast] using sum_fouvryTau_div_totient_le_real (2 ^ J) hX'

theorem r3_kernel_bound {H n : ℕ} (hn : n < H) {S : Finset ℕ} (hs : S ⊆ Ioc 0 H)
    {c : ℕ → ℝ} {J : ℕ} (hc : ∀ r ∈ S, |c r| ≤ (J+1:ℝ) * (r.divisors.card : ℝ)^J) :
    |∑ r ∈ S, c r * hbKernel H r n| ≤
      (J+1:ℝ) * ((((H-n).divisors.card:ℝ) ^ (J+1)) + (1+Real.log H)^(2*2^J)) := by
  let f (r : ℕ) : ℝ := (r.divisors.card : ℝ)^J
  let U := S.filter fun r => n % r = H % r
  have hU : U ⊆ (H-n).divisors := by
    intro r hr
    exact Nat.mem_divisors.mpr ⟨(Nat.modEq_iff_dvd' hn.le).mp (mem_filter.mp hr).2, by omega⟩
  have ha : ∑ r ∈ U, f r ≤ ((H-n).divisors.card : ℝ)^(J+1) := by
    calc
      _ ≤ ∑ _ ∈ (H-n).divisors, ((H-n).divisors.card : ℝ)^J := by
        apply (sum_le_sum_of_subset_of_nonneg hU (f := f) (fun _ _ _ => by unfold f; positivity)).trans
        refine sum_le_sum fun r hr => pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
        exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd (by omega : H - n ≠ 0)
          (Nat.dvd_of_mem_divisors hr))
      _ = _ := by rw [sum_const, nsmul_eq_mul,pow_succ',mul_comm]
  have hb : ∑ r ∈ S, f r / (r.totient:ℝ) ≤ (1+Real.log H)^(2*2^J) :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by unfold f; positivity)).trans
      (r3_absMass_divisorPower_totient_sum (by omega) J)
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ r ∈ S, (J+1:ℝ) * ((if n % r = H % r then f r else 0) + f r / r.totient) := by
      refine sum_le_sum fun r hr => ?_
      rw [abs_mul]
      have ht : |hbKernel H r n| ≤
          (if n % r = H % r then (1:ℝ) else 0) + (r.totient:ℝ)⁻¹ := by
        unfold hbKernel
        apply (abs_sub _ _).trans
        split_ifs <;> simp [abs_of_nonneg, inv_nonneg]
      apply (mul_le_mul (hc r hr) ht (abs_nonneg _) (by positivity)).trans_eq
      dsimp only [f]
      rw [mul_assoc, mul_add, mul_ite, mul_one, mul_zero, div_eq_mul_inv]
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, ← sum_filter]
      exact mul_le_mul_of_nonneg_left (add_le_add ha hb) (by positivity)

private theorem r3_sparse_moment {H : ℕ} (hH : 0 < H)
    (V : Finset ℕ) (g : ℕ → ℕ) (hg : Set.InjOn g V) (hm : ∀ n ∈ V, g n ∈ Ioc 0 H)
    (N : ℕ) :
    (∑ n ∈ V, ((g n).divisors.card : ℝ)^N) ≤
      Real.sqrt ((V.card:ℝ) * H) * (1+Real.log H)^(2^(N*2)) := by
  let f (n : ℕ) : ℝ := (n.divisors.card : ℝ)^N
  have hl : 1 ≤ 1 + Real.log H := le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hH))
  have hmom : ∑ n ∈ V, f (g n)^2 ≤ (H:ℝ) * (1+Real.log H) ^ (2 ^ (N*2) - 1) := by
    rw [← sum_image hg (f := fun n => f n ^ 2)]
    simp only [f, ← pow_mul]
    exact (sum_le_sum_of_subset_of_nonneg (show V.image g ⊆ Ioc 0 H from by
      intro n hn; obtain ⟨a,ha,rfl⟩ := mem_image.mp hn; exact hm a ha)
        (fun _ _ _ => by positivity)).trans (r3_absMass_divisorPower_sum hH _)
  have hs := sum_mul_sq_le_sq_mul_sq V (fun _ => (1:ℝ)) (fun n => f (g n))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hs
  have hp : 0 ≤ 1 + Real.log H := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity), ← pow_mul, mul_assoc]
  exact hs.trans (mul_le_mul_of_nonneg_left
    (hmom.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hl (by omega)) (by positivity))) (by positivity))

theorem r3_tau_one {n : ℕ} (hn : 0 < n) : (1:ℝ) ≤ n.divisors.card := by
  exact_mod_cast (card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hn.ne'⟩ : 0 < n.divisors.card)

private theorem r3_dom {a d z : ℝ} (ha : 1 ≤ a) (hd : 1 ≤ d) (hz : 1 ≤ z)
    (b j : ℕ) : a^b*(d^j + z) ≤ 2*z*(a^(b+j)+d^(b+j)) := by
  have ha₀ : 0 < a := by linarith
  have hd₀ : 0 < d := by linarith
  have hz₀ : 0 < z := by linarith
  let m := max a d
  have hm := ha.trans (le_max_left a d)
  have hm₀ : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hu : m^(b+j) ≤ a^(b+j)+d^(b+j) := by
    unfold m
    rcases le_total a d with h|h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ m^b*(m^j*z + m^j*z) := by
      refine mul_le_mul (pow_le_pow_left₀ ha₀.le (le_max_left _ _) _) (add_le_add ?_ ?_)
        (by positivity) (by positivity)
      · exact (pow_le_pow_left₀ hd₀.le (le_max_right a d) j).trans
          (le_mul_of_one_le_right (by positivity) hz)
      · exact le_mul_of_one_le_left hz₀.le (one_le_pow₀ hm)
    _ = 2*z*m^(b+j) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)

def r3Loss (J b : ℕ) := 2*2^J + 2^((b+(J+1))*2)

  
theorem r3_sparse_finite {H : ℕ} (hH : 0 < H) {S V : Finset ℕ}
    (hs : S ⊆ Ioc 0 H) (hv : V ⊆ Ico 1 H) {c f : ℕ → ℝ} {J b : ℕ} {M : ℝ}
    (hc : ∀ r ∈ S, |c r| ≤ (J+1:ℝ)*(r.divisors.card : ℝ)^J)
    (hM : 0 ≤ M) (hf : ∀ n ∈ V, |f n| ≤ M*(n.divisors.card:ℝ)^b) :
    |weightedError S c (fun r => ∑ n ∈ V, f n * hbKernel H r n)| ≤
      4*(J+1:ℝ)*M*Real.sqrt ((V.card:ℝ)*H)*(1+Real.log H)^r3Loss J b := by
  let Z := 1 + Real.log H
  let N := b+(J+1)
  let B := 2*2^J
  let F (n : ℕ) : ℝ := (n.divisors.card:ℝ)^N
  have hz : 1 ≤ Z := le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hH))
  have hz₀ := zero_lt_one.trans_le hz
  have hv' (n : ℕ) (hn : n ∈ V) : 1 ≤ n ∧ n < H := mem_Ico.mp (hv hn)
  have hi : Set.InjOn (fun n => H-n) V := by
    intro n hn m hm he
    have := hv' n hn
    have := hv' m hm
    dsimp at he; omega
  have hu := r3_sparse_moment hH V id (Set.injOn_id _) (fun n hn => by
    obtain ⟨h,h'⟩ := hv' n hn; exact mem_Ioc.mpr ⟨h,h'.le⟩) N
  have hw := r3_sparse_moment hH V (fun n => H-n) hi (fun n hn => by
    obtain ⟨h,h'⟩ := hv' n hn; exact mem_Ioc.mpr ⟨by omega,by omega⟩) N
  have he : weightedError S c (fun r => ∑ n ∈ V, f n * hbKernel H r n) =
      ∑ n ∈ V, f n * ∑ r ∈ S, c r * hbKernel H r n := by
    simp only [weightedError,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun n _ => sum_congr rfl fun r _ => by ring
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ n ∈ V, 2*(J+1:ℝ)*M*Z^B*(F n+F (H-n)) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨h,h'⟩ := hv' n hn
      rw [abs_mul]
      apply (mul_le_mul (hf _ hn) (r3_kernel_bound h' hs hc) (abs_nonneg _) (by positivity)).trans
      have hh := r3_dom (r3_tau_one h) (r3_tau_one (show 0 < H-n by omega))
        (one_le_pow₀ hz (n := B)) b (J+1)
      change M*(_^b)*((J+1:ℝ)*(_^(J+1) + Z^B)) ≤ _
      dsimp only [F,N]
      linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ M*(J+1:ℝ) by positivity)]
    _ ≤ 2*(J+1:ℝ)*M*Z^B * (Real.sqrt ((V.card:ℝ)*H)*Z^(2^(N*2)) +
          Real.sqrt ((V.card:ℝ)*H)*Z^(2^(N*2))) := by
      rw [← mul_sum, sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add hu hw) (by positivity)
    _ = _ := by unfold r3Loss; rw [pow_add]; dsimp only [Z,B,N]; ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module ConductorProjection

-/
section
open Finset

namespace Goldbach.Dyadic2k.HighModulus

noncomputable section

  
def coprimeCharacterMoment {d : ℕ} (χ : DirichletCharacter ℂ d) (j : ℕ)
    (s : Finset ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ n ∈ s.filter (fun n => n.Coprime j), f n * χ (n : ZMod d)

theorem changeLevel_natCast_mul_level {d j n : ℕ} (χ : DirichletCharacter ℂ d) :
    χ.changeLevel (dvd_mul_right d j) (n : ZMod (d * j)) =
      if n.Coprime j then χ (n : ZMod d) else 0 := by
  have hcop : IsCoprime (n : ℤ) ((d * j : ℕ) : ℤ) ↔ n.Coprime d ∧ n.Coprime j := by
    rw [Nat.isCoprime_iff_coprime, Nat.coprime_mul_iff_right]
  have vanish (h : ¬ IsCoprime (n : ℤ) ((d * j : ℕ) : ℤ)) :
      χ.changeLevel (dvd_mul_right d j) (n : ZMod (d * j)) = 0 := by
    simpa only [Int.cast_natCast] using
      ((χ.changeLevel (dvd_mul_right d j)).apply_eq_zero_iff (n : ℤ)).mpr h
  by_cases hj : n.Coprime j
  · rw [ite_eq_left hj]
    by_cases hd : n.Coprime d
    · simpa only [Int.cast_natCast] using
        χ.changeLevel_eq_cast_of_dvd' (dvd_mul_right d j) (hcop.mpr ⟨hd, hj⟩)
    · have hz : χ (n : ZMod d) = 0 := by
        simpa only [Int.cast_natCast] using
          (χ.apply_eq_zero_iff (n : ℤ)).mpr (fun h => hd (Nat.isCoprime_iff_coprime.mp h))
      rw [hz]
      exact vanish (fun h => hd (hcop.mp h).1)
  · rw [ite_eq_right hj]
    exact vanish (fun h => hj (hcop.mp h).2)

theorem sum_changeLevel_natCast {d j : ℕ} (χ : DirichletCharacter ℂ d)
    (s : Finset ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ s, f n * χ.changeLevel (dvd_mul_right d j) (n : ZMod (d * j))) =
      coprimeCharacterMoment χ j s f := by
  unfold coprimeCharacterMoment
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  rw [changeLevel_natCast_mul_level]
  split_ifs <;> simp

 
 
theorem bilinear_changeLevel_moment {d j : ℕ} (χ : DirichletCharacter ℂ d)
    (s t : Finset ℕ) (f g : ℕ → ℂ) :
    (∑ m ∈ s, ∑ n ∈ t,
      f m * g n * χ.changeLevel (dvd_mul_right d j) ((m * n : ℕ) : ZMod (d * j))) =
    coprimeCharacterMoment χ j s f * coprimeCharacterMoment χ j t g := by
  rw [← sum_changeLevel_natCast, ← sum_changeLevel_natCast, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [Nat.cast_mul, map_mul]
  ring

 
 
def primitiveConductorEquiv (q : ℕ) [NeZero q] :
    (Σ d : {d : ℕ // d ∈ q.divisors}, {χ : DirichletCharacter ℂ d.1 // χ.IsPrimitive}) ≃
      DirichletCharacter ℂ q := by
  let lift : (Σ d : {d : ℕ // d ∈ q.divisors},
      {χ : DirichletCharacter ℂ d.1 // χ.IsPrimitive}) → DirichletCharacter ℂ q :=
    fun x => x.2.1.changeLevel (Nat.dvd_of_mem_divisors x.1.2)
  refine Equiv.ofBijective lift ⟨?_, ?_⟩
  · rintro ⟨⟨d, hd⟩, χ, hχ⟩ ⟨⟨e, he⟩, ψ, hψ⟩ h
    change χ.changeLevel (Nat.dvd_of_mem_divisors hd) =
      ψ.changeLevel (Nat.dvd_of_mem_divisors he) at h
    have hde : d = e := by
      have hc := congrArg DirichletCharacter.conductor h
      rwa [DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_changeLevel,
        hχ, hψ] at hc
    subst e
    have hχψ := DirichletCharacter.changeLevel_injective (Nat.dvd_of_mem_divisors hd) h
    subst ψ
    rfl
  · intro χ
    exact ⟨⟨⟨χ.conductor, Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne q⟩⟩,
      χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive⟩, χ.changeLevel_primitiveCharacter⟩

theorem primitiveConductorEquiv_apply {q : ℕ} [NeZero q]
    (x : Σ d : {d : ℕ // d ∈ q.divisors}, {χ : DirichletCharacter ℂ d.1 // χ.IsPrimitive}) :
    primitiveConductorEquiv q x = x.2.1.changeLevel (Nat.dvd_of_mem_divisors x.1.2) := rfl

theorem primitiveConductorEquiv_conductor {q : ℕ} [NeZero q]
    (x : Σ d : {d : ℕ // d ∈ q.divisors}, {χ : DirichletCharacter ℂ d.1 // χ.IsPrimitive}) :
    (primitiveConductorEquiv q x).conductor = x.1.1 := by
  rw [primitiveConductorEquiv_apply, DirichletCharacter.conductor_changeLevel]
  exact x.2.2

local instance (d : ℕ) : Fintype {χ : DirichletCharacter ℂ d // χ.IsPrimitive} :=
  Fintype.ofFinite _

  
theorem sum_by_primitive_conductor {q : ℕ} [NeZero q] (F : DirichletCharacter ℂ q → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, F χ =
      ∑ x : (Σ d : {d : ℕ // d ∈ q.divisors}, {χ : DirichletCharacter ℂ d.1 // χ.IsPrimitive}),
        F (primitiveConductorEquiv q x) := by
  classical
  exact (Fintype.sum_equiv (primitiveConductorEquiv q) _ _ (fun _ => rfl)).symm

  
theorem nonprincipal_character_sum {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a)
    (b : ZMod q) [Decidable (IsUnit b)] :
    (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
      (fun χ => 1 < χ.conductor), χ a⁻¹ * χ b) =
      (if a = b then (q.totient : ℂ) else 0) - (if IsUnit b then 1 else 0) := by
  classical
  let s : Finset (DirichletCharacter ℂ q) := Finset.univ
  have hfilter : s.filter (fun χ => 1 < χ.conductor) = s.erase 1 := by
    ext χ
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    have hc := Nat.pos_of_ne_zero χ.conductor_ne_zero
    simp only [ne_eq, DirichletCharacter.eq_one_iff_conductor_eq_one]
    omega
  have hp : (1 : DirichletCharacter ℂ q) a⁻¹ * (1 : DirichletCharacter ℂ q) b =
      if IsUnit b then 1 else 0 := by
    have haInv : IsUnit a⁻¹ := by
      obtain ⟨u, rfl⟩ := ha
      rw [ZMod.inv_coe_unit]
      exact (u⁻¹).isUnit
    rw [MulChar.one_apply haInv, one_mul]
    split_ifs with h
    · exact MulChar.one_apply h
    · exact MulChar.map_nonunit _ h
  change ∑ χ ∈ s.filter (fun χ => 1 < χ.conductor), χ a⁻¹ * χ b = _
  rw [hfilter, Finset.sum_erase_eq_sub (Finset.mem_univ _), hp]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) ha b]

theorem nonprincipal_projection_split {q : ℕ} [NeZero q] {U : ℕ} (hU : 1 ≤ U)
    (F : DirichletCharacter ℂ q → ℂ) :
    (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
      (fun χ => 1 < χ.conductor), F χ) =
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
        (fun χ => 1 < χ.conductor ∧ χ.conductor ≤ U), F χ) +
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
        (fun χ => U < χ.conductor), F χ := by
  classical
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro χ _
  by_cases hlo : 1 < χ.conductor <;> by_cases hhi : U < χ.conductor
  · simp [hlo, hhi, not_le_of_gt hhi]
  · simp [hlo, hhi, le_of_not_gt hhi]
  · omega
  · simp [hlo, hhi]

 
 
theorem progression_discrepancy_projection {q U : ℕ} [NeZero q] (hU : 1 ≤ U)
    {a : ZMod q} (ha : IsUnit a) (b : ZMod q) [Decidable (IsUnit b)] :
    (if a = b then (1 : ℂ) else 0) - (if IsUnit b then (q.totient : ℂ)⁻¹ else 0) =
      ((∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
         (fun χ => 1 < χ.conductor ∧ χ.conductor ≤ U), χ a⁻¹ * χ b) +
       ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
         (fun χ => U < χ.conductor), χ a⁻¹ * χ b) / (q.totient : ℂ) := by
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  rw [← nonprincipal_projection_split hU, nonprincipal_character_sum ha b, sub_div]
  by_cases hab : a = b <;> by_cases hb : IsUnit b <;> simp [hab, hb, hφ]

end

end Goldbach.Dyadic2k.HighModulus
end

/- Source module MoebiusTwistLogConvolution

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable section

def ablMoebiusTwist {q : ℕ} (χ : DirichletCharacter ℂ q) : ArithmeticFunction ℂ :=
  ⟨fun n => (μ n : ℂ) * χ (n : ZMod q), by simp⟩

def ablMangoldtTwist {q : ℕ} (χ : DirichletCharacter ℂ q) : ArithmeticFunction ℂ :=
  ⟨fun n => (Λ n : ℂ) * χ (n : ZMod q), by simp⟩

private theorem abl_moebius_log_arithmetic :
    (μ : ArithmeticFunction ℝ).pmul ArithmeticFunction.log = -(Λ * μ) := by
  let f := (μ : ArithmeticFunction ℝ).pmul ArithmeticFunction.log
  have h : f * (ζ : ArithmeticFunction ℝ) = -Λ := by
    ext n
    rw [ArithmeticFunction.coe_mul_zeta_apply, neg_apply]
    simpa only [f, ArithmeticFunction.pmul_apply, ArithmeticFunction.intCoe_apply] using
      (ArithmeticFunction.sum_moebius_mul_log_eq (n := n))
  calc
    f = (f * (ζ : ArithmeticFunction ℝ)) * μ := by
      rw [mul_assoc, ArithmeticFunction.coe_zeta_mul_coe_moebius, mul_one]
    _ = _ := by rw [h, neg_mul]

theorem abl_moebiusTwist_log_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ablMoebiusTwist χ n * (Real.log n : ℂ) = -(ablMangoldtTwist χ * ablMoebiusTwist χ) n := by
  have he : (μ n : ℂ) * (Real.log n : ℂ) =
      -(∑ p ∈ n.divisorsAntidiagonal, (Λ p.1 : ℂ) * (μ p.2 : ℂ)) := by
    have h := congrArg (fun f : ArithmeticFunction ℝ => (f n : ℂ)) abl_moebius_log_arithmetic
    simpa only [ArithmeticFunction.pmul_apply, ArithmeticFunction.intCoe_apply,
      ArithmeticFunction.log_apply, neg_apply, ArithmeticFunction.mul_apply,
      Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast] using h
  change (μ n : ℂ) * χ (n : ZMod q) * (Real.log n : ℂ) = _
  rw [mul_right_comm, he, neg_mul, Finset.sum_mul, ArithmeticFunction.mul_apply]
  congr 1
  apply sum_congr rfl
  intro p hp
  have hprod : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
  change ((Λ p.1 : ℂ) * (μ p.2 : ℂ)) * χ (n : ZMod q) =
    ((Λ p.1 : ℂ) * χ (p.1 : ZMod q)) * ((μ p.2 : ℂ) * χ (p.2 : ZMod q))
  rw [← hprod, Nat.cast_mul, map_mul]
  ring

def ablMoebiusTwistPrefix {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) : ℂ :=
  ∑ n ∈ Ioc 0 X, ablMoebiusTwist χ n

theorem abl_moebiusTwist_log_prefix {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) :
    (∑ n ∈ Ioc 0 X, ablMoebiusTwist χ n * (Real.log n : ℂ)) =
      -(∑ d ∈ Ioc 0 X, ablMangoldtTwist χ d * ablMoebiusTwistPrefix χ (X / d)) := by
  simp_rw [abl_moebiusTwist_log_eq]
  change (∑ n ∈ Ioc 0 X, -((ablMangoldtTwist χ * ablMoebiusTwist χ) n)) = _
  rw [Finset.sum_neg_distrib, ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  rfl

 
 
theorem abl_moebiusTwist_log_split {q : ℕ} (χ : DirichletCharacter ℂ q) {A X : ℕ}
    (hA : A ≤ X) :
    (∑ n ∈ Ioc 0 X, ablMoebiusTwist χ n * (Real.log n : ℂ)) =
      -((∑ d ∈ Ioc 0 A, ablMangoldtTwist χ d * ablMoebiusTwistPrefix χ (X / d)) +
        ∑ m ∈ Ioc 0 (X / (A + 1)), ablMoebiusTwist χ m * ∑ d ∈ Ioc A (X / m), ablMangoldtTwist χ d) := by
  classical
  let L : ArithmeticFunction ℂ := ⟨fun d => if A < d then ablMangoldtTwist χ d else 0, by simp⟩
  let Φ (d : ℕ) := ablMangoldtTwist χ d * ablMoebiusTwistPrefix χ (X / d)
  have hAB : Ioc 0 A ⊆ Ioc 0 X := fun d hd => mem_Ioc.mpr ⟨(mem_Ioc.mp hd).1, (mem_Ioc.mp hd).2.trans hA⟩
  have hI (B : ℕ) : Ioc A B = (Ioc 0 B).filter (fun d => A < d) := by
    ext d
    simp only [mem_Ioc, mem_filter]
    omega
  have hdiff : Ioc A X = Ioc 0 X \ Ioc 0 A := by
    ext d
    simp only [mem_Ioc, mem_sdiff]
    omega
  have hcut : (∑ d ∈ Ioc 0 X, Φ d) = (∑ d ∈ Ioc 0 A, Φ d) + (∑ d ∈ Ioc A X, Φ d) := by
    rw [hdiff, add_comm]
    exact (sum_sdiff hAB).symm
  have hlarge : (∑ d ∈ Ioc A X, Φ d) =
      ∑ m ∈ Ioc 0 (X / (A + 1)), ablMoebiusTwist χ m * ∑ d ∈ Ioc A (X / m), ablMangoldtTwist χ d := by
    calc
      _ = ∑ d ∈ Ioc 0 X, L d * ablMoebiusTwistPrefix χ (X / d) := by
        rw [hI, Finset.sum_filter]
        exact sum_congr rfl fun d _ => by simp only [L, Φ, ArithmeticFunction.coe_mk, ite_mul, zero_mul]
      _ = ∑ n ∈ Ioc 0 X, (L * ablMoebiusTwist χ) n := by
        rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
        rfl
      _ = ∑ m ∈ Ioc 0 X, ablMoebiusTwist χ m * ∑ d ∈ Ioc A (X / m), ablMangoldtTwist χ d := by
        rw [mul_comm L, ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
        exact sum_congr rfl fun m _ => by rw [hI, Finset.sum_filter]; rfl
      _ = _ := by
        symm
        apply sum_subset (fun m hm => mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1,
          (mem_Ioc.mp hm).2.trans (Nat.div_le_self _ _)⟩)
        intro m hm hn
        have hm₀ := (mem_Ioc.mp hm).1
        have hZ : X / m ≤ A := by
          by_contra! h
          have hmA := (Nat.le_div_iff_mul_le hm₀).mp (Nat.succ_le_of_lt h)
          have hmX := (Nat.le_div_iff_mul_le (Nat.succ_pos A)).mpr (by simpa only [mul_comm] using hmA)
          exact hn (mem_Ioc.mpr ⟨hm₀, hmX⟩)
        have he : Ioc A (X / m) = ∅ := eq_empty_iff_forall_notMem.mpr fun d hd =>
          (not_lt_of_ge ((mem_Ioc.mp hd).2.trans hZ)) (mem_Ioc.mp hd).1
        simp [he]
  rw [abl_moebiusTwist_log_prefix χ X]
  change -(∑ d ∈ Ioc 0 X, Φ d) = _
  rw [hcut, hlarge]

private theorem abl_mangoldt_floor_identity (X : ℕ) :
    (∑ d ∈ Ioc 0 X, Λ d * (X / d : ℕ)) = ∑ n ∈ Ioc 0 X, Real.log n := by
  have h (d : ℕ) : (∑ m ∈ Ioc 0 (X / d), (ζ : ArithmeticFunction ℝ) m) = (X / d : ℕ) := by
    calc
      _ = ∑ _m ∈ Ioc 0 (X / d), (1 : ℝ) := sum_congr rfl fun m hm => by
        change ((ζ m : ℕ) : ℝ) = 1
        rw [ArithmeticFunction.zeta_apply_ne (mem_Ioc.mp hm).1.ne', Nat.cast_one]
      _ = _ := by simp
  calc
    _ = ∑ d ∈ Ioc 0 X, Λ d * (∑ m ∈ Ioc 0 (X / d), (ζ : ArithmeticFunction ℝ) m) := by simp only [h]
    _ = ∑ n ∈ Ioc 0 X, (Λ * (ζ : ArithmeticFunction ℝ)) n :=
      (ArithmeticFunction.sum_Ioc_mul_eq_sum_sum _ _ _).symm
    _ = _ := by simp only [ArithmeticFunction.vonMangoldt_mul_zeta, ArithmeticFunction.log_apply]

 
 
theorem abl_sum_mangoldt_div_le (X : ℕ) :
    (∑ d ∈ Ioc 0 X, Λ d / (d : ℝ)) ≤ 2 * Real.log X := by
  by_cases hX : X = 0
  · simp [hX]
  have hXR : (0 : ℝ) < X := by exact_mod_cast Nat.pos_of_ne_zero hX
  apply le_of_mul_le_mul_right _ hXR
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ d ∈ Ioc 0 X, 2 * (Λ d * (X / d : ℕ)) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hd₀, hdX⟩ := mem_Ioc.mp hd
      have hdR : (0 : ℝ) < d := by exact_mod_cast hd₀
      have hdiv : 1 ≤ X / d := (Nat.le_div_iff_mul_le hd₀).mpr (by simpa using hdX)
      have hD : d ≤ d * (X / d) := by simpa using Nat.mul_le_mul_left d hdiv
      have hNat : X ≤ 2 * (X / d) * d := by
        calc
          X = X % d + d * (X / d) := (Nat.mod_add_div _ _).symm
          _ ≤ d * (X / d) + d * (X / d) := add_le_add ((Nat.le_of_lt (Nat.mod_lt X hd₀)).trans hD) le_rfl
          _ = _ := by ring
      have hReal : (X : ℝ) / d ≤ 2 * (↑(X / d : ℕ) : ℝ) := by
        apply (div_le_iff₀ hdR).2
        exact_mod_cast hNat
      calc
        _ = Λ d * ((X : ℝ) / d) := by ring
        _ ≤ Λ d * (2 * (↑(X / d : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hReal vonMangoldt_nonneg
        _ = _ := by ring
    _ = 2 * ∑ n ∈ Ioc 0 X, Real.log n := by rw [← Finset.mul_sum, abl_mangoldt_floor_identity]
    _ ≤ 2 * ((X : ℝ) * Real.log X) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      calc
        _ ≤ ∑ _ ∈ Ioc 0 X, Real.log X := sum_le_sum fun n hn =>
          Real.log_le_log (by exact_mod_cast (mem_Ioc.mp hn).1) (by exact_mod_cast (mem_Ioc.mp hn).2)
        _ = _ := by simp
    _ = _ := by ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module P3star.PrimePowerError

-/
section
open scoped BigOperators
open Filter

namespace Dyadic2k.P3star

def properPowerCover (H : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 H.sqrt) ×ˢ (Finset.Icc 1 (Nat.log 2 H))).image (fun x => x.1 ^ x.2)

theorem mem_properPowerCover {H n : ℕ} (hn : n ≤ H)
    (hp : IsPrimePow n) (hnp : ¬ n.Prime) : n ∈ properPowerCover H := by
  obtain ⟨k, hk, hkpos, p, _, hn_eq, hp⟩ := (isPrimePow_nat_iff_bounded_log n).mp hp
  have hk₂ : 2 ≤ k := by
    by_contra! h
    have hk₁ : k = 1 := by omega
    exact hnp (by simpa [hn_eq, hk₁] using hp)
  have hsq : p * p ≤ H := by
    rw [← pow_two]
    exact (Nat.pow_le_pow_right hp.pos hk₂).trans (hn_eq ▸ hn)
  have hsqrt : p ≤ H.sqrt := Nat.le_sqrt.mpr hsq
  have hkH : k ≤ Nat.log 2 H := hk.trans (Nat.log_mono_right hn)
  exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨hp.pos, hsqrt⟩, Finset.mem_Icc.mpr ⟨hkpos, hkH⟩⟩, hn_eq.symm⟩

theorem card_properPowerCover_le (H : ℕ) :
    (properPowerCover H).card ≤ H.sqrt * Nat.log 2 H := by
  unfold properPowerCover
  exact Finset.card_image_le.trans (by simp)

theorem sum_vonMangoldt_le_primeCount_add_powerError {H : ℕ} (A : Finset ℕ)
    (hA : A ⊆ Finset.Ico 1 H) :
    ∑ n ∈ A, ArithmeticFunction.vonMangoldt n ≤
      (((A.filter Nat.Prime).card : ℝ) + ((H.sqrt * Nat.log 2 H : ℕ) : ℝ)) * Real.log H := by
  have hlog : 0 ≤ Real.log (H : ℝ) := Real.log_natCast_nonneg H
  have hΛ (n : ℕ) (hn : n ∈ A) : ArithmeticFunction.vonMangoldt n ≤ Real.log (H : ℝ) := by
    have hn' := Finset.mem_Ico.mp (hA hn)
    exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
      (by exact_mod_cast (show 0 < n from hn'.1)) (by exact_mod_cast hn'.2.le))
  let B := A.filter (fun n => ¬ n.Prime ∧ IsPrimePow n)
  have hB : B ⊆ properPowerCover H := by
    intro n hn
    obtain ⟨hnA, hnp, hp⟩ := Finset.mem_filter.mp hn
    exact mem_properPowerCover (Finset.mem_Ico.mp (hA hnA)).2.le hp hnp
  have hcard : (B.card : ℝ) ≤ ((H.sqrt * Nat.log 2 H : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hB).trans (card_properPowerCover_le H)
  calc
    _ = ∑ n ∈ A.filter Nat.Prime, ArithmeticFunction.vonMangoldt n +
        ∑ n ∈ B, ArithmeticFunction.vonMangoldt n := by
      symm
      rw [Finset.sum_filter, show (∑ n ∈ B, ArithmeticFunction.vonMangoldt n) =
        ∑ n ∈ A, if ¬ n.Prime ∧ IsPrimePow n then ArithmeticFunction.vonMangoldt n else 0
        from Finset.sum_filter _ _]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n _
      by_cases hn : n.Prime
      · simp [hn]
      · by_cases hpow : IsPrimePow n
        · simp [hn, hpow]
        · simp [hn, hpow, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpow]
    _ ≤ (∑ _n ∈ A.filter Nat.Prime, Real.log H) + (∑ _n ∈ B, Real.log H) := add_le_add (Finset.sum_le_sum (fun n hn => hΛ n (Finset.mem_filter.mp hn).1))
        (Finset.sum_le_sum (fun n hn => hΛ n (Finset.mem_filter.mp hn).1))
    _ = (((A.filter Nat.Prime).card : ℝ) + (B.card : ℝ)) * Real.log H := by
      simp only [Finset.sum_const, nsmul_eq_mul, add_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add le_rfl hcard) hlog

theorem properPowerError_eventually_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      let H : ℕ := 2 ^ k
      ((H.sqrt * Nat.log 2 H : ℕ) : ℝ) * Real.log H ≤ ε * ((H : ℝ) / Real.log H) := by
  have hu : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num))
  have hlog₂ : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hsmall := (isLittleO_log_rpow_rpow_atTop 3 (show 0 < (1 / 2 : ℝ) by norm_num)).bound
    (mul_pos hε hlog₂)
  filter_upwards [hu.eventually hsmall, hu.eventually (eventually_ge_atTop (2 : ℝ))] with k hk hx
  let H : ℕ := 2 ^ k
  change ((H.sqrt * Nat.log 2 H : ℕ) : ℝ) * Real.log H ≤ ε * ((H : ℝ) / Real.log H)
  change ‖Real.log (H : ℝ) ^ (3 : ℝ)‖ ≤ ε * Real.log 2 * ‖(H : ℝ) ^ (1 / 2 : ℝ)‖ at hk
  change (2 : ℝ) ≤ H at hx
  have hlogH : 0 < Real.log (H : ℝ) := Real.log_pos (by linarith)
  have hH : 0 ≤ (H : ℝ) := Nat.cast_nonneg H
  have hs : (H.sqrt : ℝ) ≤ Real.sqrt (H : ℝ) := by
    apply (sq_le_sq₀ (Nat.cast_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hH, pow_two]
    exact_mod_cast Nat.sqrt_le H
  have hlogeq : (k : ℝ) * Real.log 2 = Real.log (H : ℝ) := by
    simp [H, Real.log_pow]
  have hk' : Real.log (H : ℝ) ^ (3 : ℕ) ≤ ε * Real.log 2 * Real.sqrt (H : ℝ) := by
    rw [← Real.sqrt_eq_rpow, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hk
    exact hk
  have hratio : Real.log (H : ℝ) ^ 3 / Real.log 2 ≤ ε * Real.sqrt (H : ℝ) := by
    apply (div_le_iff₀ hlog₂).mpr
    convert hk' using 1
    ring
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hlogH).mpr
  rw [Nat.log_pow (by norm_num : 1 < (2 : ℕ)), Nat.cast_mul]
  calc
    _ ≤ Real.sqrt (H : ℝ) * k * Real.log H * Real.log H := by
      gcongr
    _ = Real.sqrt (H : ℝ) * (Real.log H ^ 3 / Real.log 2) := by
      have hk_eq : (k : ℝ) = Real.log (H : ℝ) / Real.log 2 := (eq_div_iff hlog₂.ne').2 hlogeq
      rw [hk_eq]
      ring
    _ ≤ Real.sqrt (H : ℝ) * (ε * Real.sqrt (H : ℝ)) :=
      mul_le_mul_of_nonneg_left hratio (Real.sqrt_nonneg _)
    _ = ε * (H : ℝ) := by rw [mul_left_comm, Real.mul_self_sqrt hH]

end Dyadic2k.P3star
end

/- Source module P3star.SharpTwists

-/
section
open scoped BigOperators

namespace Dyadic2k.P3star

open GoldbachSmoothing

private theorem log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  norm_num at h
  linarith

private theorem log_envelope {q X : ℕ} [NeZero q] (hX : 2 ≤ X) :
    Real.log (2 * (X : ℝ)) ≤ Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 2 := by
  have hXR : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have harg : 2 * (X : ℝ) ≤ 2 * (q : ℝ) * (X : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have hlog4 : 1 ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [log_two_ge_half]
  let L := Real.log (2 * (q : ℝ) * (X : ℝ))
  have hL : 1 ≤ L := hlog4.trans (Real.log_le_log (by norm_num)
    ((show (4 : ℝ) ≤ 2 * (X : ℝ) by linarith).trans harg))
  exact (Real.log_le_log (by linarith) harg).trans (by
    nlinarith [mul_nonneg (show 0 ≤ L by linarith) (sub_nonneg.mpr hL)])

theorem grh_sharp_nonprincipal (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ X : ℕ, 2 ≤ X →
        ‖∑ n ∈ Finset.range (X + 1), twistedCoefficient χ n‖ ≤
          C * Real.sqrt (X : ℝ) * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 2 := by
  obtain ⟨D, hD, hsmoothed⟩ := Goldbach.uniform_smoothed_dirichlet_estimate hGRH
  refine ⟨D + 1, by linarith, ?_⟩
  intro q _ χ hχ X hX
  let A : ℂ := ∑' n, twistedCoefficient χ n * cutoff (X : ℝ) (Real.sqrt X) n
  let S : ℂ := ∑ n ∈ Finset.range (X + 1), twistedCoefficient χ n
  let L := Real.log (2 * (q : ℝ) * (X : ℝ))
  have hA : ‖A‖ ≤ D * Real.sqrt (X : ℝ) * L ^ 2 := by
    simpa [A, L, Goldbach.principalFlag, hχ] using hsmoothed q χ X hX
  have hAS : ‖S - A‖ ≤ Real.sqrt (X : ℝ) * L ^ 2 := by
    rw [norm_sub_rev]
    exact (norm_twisted_smoothing_error χ X hX).trans
      (mul_le_mul_of_nonneg_left (log_envelope (q := q) hX) (Real.sqrt_nonneg _))
  change ‖S‖ ≤ _
  calc
    _ ≤ ‖S - A‖ + ‖A‖ := by simpa using norm_sub_le_norm_sub_add_norm_sub S A 0
    _ ≤ Real.sqrt (X : ℝ) * L ^ 2 + D * Real.sqrt (X : ℝ) * L ^ 2 := add_le_add hAS hA
    _ = _ := by dsimp [L]; ring

theorem norm_nonprime_twist_le {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) :
    ‖∑ n ∈ (Finset.range (X + 1)).filter (fun n => ¬ n.Prime), twistedCoefficient χ n‖ ≤
      ((X.sqrt * Nat.log 2 X : ℕ) : ℝ) * Real.log X := by
  let A := (Finset.range (X + 1)).filter (fun n => ¬ n.Prime)
  let B := A.filter IsPrimePow
  have hlog : 0 ≤ Real.log (X : ℝ) := Real.log_natCast_nonneg _
  have hfilter : ∑ n ∈ A, twistedCoefficient χ n = ∑ n ∈ B, twistedCoefficient χ n := by
    rw [show (∑ n ∈ B, twistedCoefficient χ n) =
      ∑ n ∈ A, if IsPrimePow n then twistedCoefficient χ n else 0 from Finset.sum_filter _ _]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : IsPrimePow n
    · simp [h]
    · simp [h, twistedCoefficient, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h]
  have hB : B ⊆ properPowerCover X := by
    intro n hn
    obtain ⟨hnA, hpow⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnX, hnprime⟩ := Finset.mem_filter.mp hnA
    exact mem_properPowerCover (Nat.le_of_lt_succ (Finset.mem_range.mp hnX)) hpow hnprime
  have hcard : (B.card : ℝ) ≤ ((X.sqrt * Nat.log 2 X : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hB).trans (card_properPowerCover_le X)
  change ‖∑ n ∈ A, twistedCoefficient χ n‖ ≤ _
  rw [hfilter]
  calc
    _ ≤ ∑ n ∈ B, ‖twistedCoefficient χ n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ B, Real.log (X : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hnA, hpow⟩ := Finset.mem_filter.mp hn
      have hnX := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hnA).1)
      have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
      simp only [twistedCoefficient, Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hΛ]
      have hle : ArithmeticFunction.vonMangoldt n ≤ Real.log (X : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
          (by exact_mod_cast hpow.pos) (by exact_mod_cast hnX))
      simpa only [one_mul] using mul_le_mul (DirichletCharacter.norm_le_one χ (n : ZMod q))
        hle hΛ zero_le_one
    _ = (B.card : ℝ) * Real.log X := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hlog

theorem grh_primeWeighted_prefix_nonprincipal (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ X : ℕ, 2 ≤ X →
        ‖∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime, χ (p : ZMod q) * (Real.log p : ℂ)‖ ≤
          C * Real.sqrt (X : ℝ) * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 2 := by
  obtain ⟨C, hC, hsharp⟩ := grh_sharp_nonprincipal hGRH
  refine ⟨C + 2, by linarith, ?_⟩
  intro q _ χ hχ X hX
  let L := Real.log (2 * (q : ℝ) * (X : ℝ))
  have hXR : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hlogX : 0 ≤ Real.log (X : ℝ) := Real.log_natCast_nonneg _
  have hlogL : Real.log (X : ℝ) ≤ L := Real.log_le_log (by linarith)
    (by nlinarith [mul_nonneg (show (0 : ℝ) ≤ q - 1 by linarith) (show (0 : ℝ) ≤ X by linarith)])
  have hlogNat : (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ) := by
    have hp : (2 : ℝ) ^ Nat.log 2 X ≤ (X : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (show X ≠ 0 by omega)
    have hl := Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at hl
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.log 2 X))
      (sub_nonneg.mpr log_two_ge_half)]
  have hsqrt : (X.sqrt : ℝ) ≤ Real.sqrt (X : ℝ) := by
    apply (sq_le_sq₀ (Nat.cast_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (Nat.cast_nonneg _), pow_two]
    exact_mod_cast Nat.sqrt_le X
  have hpower : ((X.sqrt * Nat.log 2 X : ℕ) : ℝ) * Real.log X ≤
      2 * Real.sqrt (X : ℝ) * L ^ 2 := by
    push_cast
    calc
      _ ≤ Real.sqrt (X : ℝ) * (2 * Real.log X) * Real.log X := by gcongr
      _ = 2 * Real.sqrt (X : ℝ) * Real.log X ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hlogX hlogL 2) (by positivity)
  let A := Finset.range (X + 1)
  have hsplit : (∑ p ∈ A.filter Nat.Prime, χ (p : ZMod q) * (Real.log p : ℂ)) =
      (∑ n ∈ A, twistedCoefficient χ n) -
        ∑ n ∈ A.filter (fun n => ¬ n.Prime), twistedCoefficient χ n := by
    apply eq_sub_of_add_eq
    have heq : (∑ p ∈ A.filter Nat.Prime, χ (p : ZMod q) * (Real.log p : ℂ)) =
        ∑ p ∈ A.filter Nat.Prime, twistedCoefficient χ p := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [twistedCoefficient, Pi.mul_apply, ArithmeticFunction.vonMangoldt_apply_prime
        (Finset.mem_filter.mp hp).2]
    rw [heq]
    exact Finset.sum_filter_add_sum_filter_not A Nat.Prime (twistedCoefficient χ)
  change ‖∑ p ∈ A.filter Nat.Prime, χ (p : ZMod q) * (Real.log p : ℂ)‖ ≤ _
  rw [hsplit]
  calc
    _ ≤ ‖∑ n ∈ A, twistedCoefficient χ n‖ +
        ‖∑ n ∈ A.filter (fun n => ¬ n.Prime), twistedCoefficient χ n‖ := norm_sub_le _ _
    _ ≤ C * Real.sqrt (X : ℝ) * L ^ 2 + 2 * Real.sqrt (X : ℝ) * L ^ 2 := add_le_add (hsharp q χ hχ X hX) ((norm_nonprime_twist_le χ X).trans hpower)
    _ = _ := by dsimp [L]; ring

private theorem norm_abel_sum_le (f : ℕ → ℂ) (g : ℕ → ℝ) (n : ℕ) {M : ℝ}
    (hg : Antitone g) (hg₀ : ∀ i, 0 ≤ g i)
    (hprefix : ∀ i ≤ n, ‖∑ j ∈ Finset.range (i + 1), f j‖ ≤ M) :
    ‖∑ i ∈ Finset.range (n + 1), g i • f i‖ ≤ M * g 0 := by
  let F (i : ℕ) := ∑ j ∈ Finset.range (i + 1), f j
  have hsum : (∑ i ∈ Finset.range (n + 1), g i • f i) =
      g n • F n - ∑ i ∈ Finset.range n, (g (i + 1) - g i) • F i := by
    simpa only [F, Nat.add_sub_cancel] using Finset.sum_range_by_parts g f (n + 1)
  have htel : ∀ k : ℕ, ∑ i ∈ Finset.range k, (g i - g (i + 1)) = g 0 - g k := by
    intro k
    induction k with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [hsum]
  calc
    _ ≤ ‖g n • F n‖ + ‖∑ i ∈ Finset.range n, (g (i + 1) - g i) • F i‖ := norm_sub_le _ _
    _ ≤ ‖g n • F n‖ + ∑ i ∈ Finset.range n, ‖(g (i + 1) - g i) • F i‖ := add_le_add le_rfl (norm_sum_le _ _)
    _ ≤ g n * M + ∑ i ∈ Finset.range n, (g i - g (i + 1)) * M := by
      apply add_le_add
      · rw [norm_smul, Real.norm_of_nonneg (hg₀ n)]
        exact mul_le_mul_of_nonneg_left (hprefix n le_rfl) (hg₀ n)
      · apply Finset.sum_le_sum
        intro i hi
        have hs := hg (Nat.le_succ i)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hs), neg_sub]
        exact mul_le_mul_of_nonneg_left (hprefix i (Finset.mem_range.mp hi).le) (sub_nonneg.mpr hs)
    _ = _ := by rw [← Finset.sum_mul, htel n]; ring

theorem grh_prime_prefix_nonprincipal (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ X : ℕ, 2 ≤ X →
        ‖∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime, χ (p : ZMod q)‖ ≤
          C * Real.sqrt (X : ℝ) * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 2 := by
  obtain ⟨C, hC, hweighted⟩ := grh_primeWeighted_prefix_nonprincipal hGRH
  refine ⟨C / Real.log 2, by positivity, ?_⟩
  intro q _ χ hχ X hX
  let g (n : ℕ) : ℝ := (Real.log ((max 2 n : ℕ) : ℝ))⁻¹
  let L := Real.log (2 * (q : ℝ) * (X : ℝ))
  let f (n : ℕ) : ℂ := if n.Prime then χ (n : ZMod q) * (Real.log n : ℂ) else 0
  have hlogpos (n : ℕ) : 0 < Real.log ((max 2 n : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < max (2 : ℕ) n by omega))
  have hg : Antitone g := by
    intro m n hmn
    exact (inv_le_inv₀ (hlogpos n) (hlogpos m)).mpr (Real.log_le_log
      (by exact_mod_cast (show 0 < max (2 : ℕ) m by omega))
      (by exact_mod_cast (max_le_max_left 2 hmn)))
  have hg₀ (i : ℕ) : 0 ≤ g i := inv_nonneg.mpr (hlogpos i).le
  have hprefix (i : ℕ) (hi : i ≤ X) :
      ‖∑ j ∈ Finset.range (i + 1), f j‖ ≤ C * Real.sqrt (X : ℝ) * L ^ 2 := by
    by_cases hi₂ : 2 ≤ i
    · have hf : (∑ j ∈ Finset.range (i + 1), f j) =
          ∑ p ∈ (Finset.range (i + 1)).filter Nat.Prime, χ (p : ZMod q) * (Real.log p : ℂ) := by
        rw [Finset.sum_filter]
      rw [hf]
      have hiR : (2 : ℝ) ≤ i := by exact_mod_cast hi₂
      have hqR : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
      have harg : (1 : ℝ) ≤ 2 * (q : ℝ) * (i : ℝ) := by
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ q - 1 by linarith)
          (show (0 : ℝ) ≤ (i : ℝ) - 2 by linarith)]
      have hlog := Real.log_le_log (by linarith) (show 2 * (q : ℝ) * (i : ℝ) ≤
        2 * (q : ℝ) * (X : ℝ) from mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (by positivity))
      have hlog₂ := pow_le_pow_left₀ (Real.log_nonneg harg) hlog 2
      exact (hweighted q χ hχ i hi₂).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hi)) hC.le)
        hlog₂ (sq_nonneg _) (by positivity))
    · have hz : (∑ j ∈ Finset.range (i + 1), f j) = 0 := by
        interval_cases i <;> norm_num [f, Finset.sum_range_succ]
      rw [hz, norm_zero]
      dsimp [L]
      positivity
  have hab := norm_abel_sum_le f g X hg hg₀ hprefix
  have hsum : (∑ i ∈ Finset.range (X + 1), g i • f i) =
      ∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime, χ (p : ZMod q) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.Prime
    · have hlog : 0 < Real.log (i : ℝ) := Real.log_pos (by exact_mod_cast hi.one_lt)
      simp only [f, g, ite_eq_left hi, max_eq_right hi.two_le, Complex.real_smul,
        Complex.ofReal_inv]
      rw [mul_left_comm, inv_mul_cancel₀, mul_one]
      · exact_mod_cast hlog.ne'
    · simp [f, hi]
  rw [hsum] at hab
  refine hab.trans_eq ?_
  simp only [g, L, max_eq_left (show (0 : ℕ) ≤ 2 by decide), Nat.cast_ofNat, div_eq_mul_inv]
  ring

def primeInterval (L X : ℕ) : Finset ℕ := (Finset.Ioc L X).filter Nat.Prime

theorem grh_prime_interval_nonprincipal (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ L X : ℕ, 2 ≤ L → L ≤ X →
        ‖∑ p ∈ primeInterval L X, χ (p : ZMod q)‖ ≤
          C * Real.sqrt (X : ℝ) * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 2 := by
  obtain ⟨C, hC, hprefix⟩ := grh_prime_prefix_nonprincipal hGRH
  refine ⟨2 * C, by positivity, ?_⟩
  intro q _ χ hχ L X h₂ hLX
  let S (t : ℕ) := (Finset.range (t + 1)).filter Nat.Prime
  have hS : S L ⊆ S X := by
    intro p hp
    obtain ⟨hpL, hpprime⟩ := Finset.mem_filter.mp hp
    have hp' := Finset.mem_range.mp hpL
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpprime⟩
  have hsets : primeInterval L X = S X \ S L := by
    ext p
    simp only [primeInterval, S, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Ioc,
      Finset.mem_range]
    by_cases hp : p.Prime
    · simp only [hp, and_true]
      omega
    · simp [hp]
  rw [hsets]
  have hsum : (∑ p ∈ S X \ S L, χ (p : ZMod q)) =
      (∑ p ∈ S X, χ (p : ZMod q)) - ∑ p ∈ S L, χ (p : ZMod q) :=
    eq_sub_of_add_eq (Finset.sum_sdiff hS)
  rw [hsum]
  let lim (t : ℕ) := C * Real.sqrt (t : ℝ) * Real.log (2 * (q : ℝ) * (t : ℝ)) ^ 2
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast h₂
  have harg : (1 : ℝ) ≤ 2 * (q : ℝ) * (L : ℝ) := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ q - 1 by linarith) (show (0 : ℝ) ≤ L by linarith)]
  have hmono : lim L ≤ lim X := by
    have hr := mul_le_mul_of_nonneg_left (show (L : ℝ) ≤ X by exact_mod_cast hLX)
      (show (0 : ℝ) ≤ 2 * (q : ℝ) by positivity)
    have hlogs := pow_le_pow_left₀ (Real.log_nonneg harg) (Real.log_le_log (by linarith) hr) 2
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hLX)) hC.le)
      hlogs (sq_nonneg _) (by positivity)
  calc
    _ ≤ ‖∑ p ∈ S X, χ (p : ZMod q)‖ + ‖∑ p ∈ S L, χ (p : ZMod q)‖ := norm_sub_le _ _
    _ ≤ lim X + lim X := add_le_add (hprefix q χ hχ X (h₂.trans hLX)) ((hprefix q χ hχ L h₂).trans hmono)
    _ = _ := by dsimp [lim]; ring

end Dyadic2k.P3star
end

/- Source module GRHMoebiusTwistBootstrap

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius

noncomputable section

private theorem abl_moebiusTwist_norm_le_one {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖ablMoebiusTwist χ n‖ ≤ 1 := by
  change ‖(μ n : ℂ) * χ (n : ZMod q)‖ ≤ 1
  rw [norm_mul, Complex.norm_intCast]
  simpa only [one_mul] using mul_le_mul
    (show |((μ n : ℤ) : ℝ)| ≤ 1 by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n))
    (DirichletCharacter.norm_le_one χ (n : ZMod q)) (norm_nonneg _) zero_le_one

theorem abl_moebiusTwistPrefix_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) :
    ‖ablMoebiusTwistPrefix χ X‖ ≤ X := by
  unfold ablMoebiusTwistPrefix
  calc
    _ ≤ ∑ n ∈ Ioc 0 X, ‖ablMoebiusTwist χ n‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Ioc 0 X, (1 : ℝ) := sum_le_sum fun n _ => abl_moebiusTwist_norm_le_one χ n
    _ = _ := by simp

private theorem abl_sum_inv_sqrt_le (U : ℕ) :
    (∑ m ∈ Ioc 0 U, (Real.sqrt (m : ℝ))⁻¹) ≤ 2 * Real.sqrt U := by
  induction U with
  | zero => simp
  | succ U ih =>
    have hI : Ioc 0 (U + 1) = insert (U + 1) (Ioc 0 U) := by
      ext m
      simp only [mem_Ioc, mem_insert]
      omega
    have hNot : U + 1 ∉ Ioc 0 U := by simp
    rw [hI, sum_insert hNot, Nat.cast_succ]
    let S := Real.sqrt ((U : ℝ) + 1)
    let T := Real.sqrt (U : ℝ)
    have hS : 0 < S := Real.sqrt_pos.mpr (by positivity)
    have hT : T ≤ S := Real.sqrt_le_sqrt (by linarith)
    have he : (S - T) * (S + T) = 1 := by
      have hS₂ : S ^ 2 = (U : ℝ) + 1 := Real.sq_sqrt (by positivity)
      have hT₂ : T ^ 2 = (U : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
      nlinarith only [hS₂, hT₂]
    have hi : S⁻¹ ≤ 2 * (S - T) := by
      rw [← one_div]
      apply (div_le_iff₀ hS).mpr
      calc
        _ = (S - T) * (S + T) := he.symm
        _ ≤ (S - T) * (S + S) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hT) (sub_nonneg.mpr hT)
        _ = _ := by ring
    change S⁻¹ + (∑ m ∈ Ioc 0 U, (Real.sqrt (m : ℝ))⁻¹) ≤ 2 * S
    change (∑ m ∈ Ioc 0 U, (Real.sqrt (m : ℝ))⁻¹) ≤ 2 * T at ih
    linarith only [hi, ih]

 
 
theorem grh_abl_mangoldtTwist_interval (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ A Y X : ℕ, 2 ≤ X → A ≤ Y → Y ≤ X →
      ‖∑ d ∈ Ioc A Y, ablMangoldtTwist χ d‖ ≤
        C * Real.sqrt Y * Real.log (2 * (q : ℝ) * X) ^ 2 := by
  obtain ⟨C, hC, hPrefix⟩ := Dyadic2k.P3star.grh_sharp_nonprincipal hGRH
  refine ⟨2 * C, by positivity, ?_⟩
  intro q inst χ hχ A Y X hX hA hY
  let L := Real.log (2 * (q : ℝ) * X)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hLocal (M : ℕ) (hMY : M ≤ Y) :
      ‖∑ d ∈ Ioc 0 M, ablMangoldtTwist χ d‖ ≤ C * Real.sqrt Y * L ^ 2 := by
    by_cases hM : 2 ≤ M
    · have hs : Ioc 0 M ⊆ range (M + 1) := fun d hd => mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hd).2)
      have he : (∑ d ∈ Ioc 0 M, ablMangoldtTwist χ d) =
          ∑ d ∈ range (M + 1), GoldbachSmoothing.twistedCoefficient χ d := by
        calc
          _ = ∑ d ∈ Ioc 0 M, GoldbachSmoothing.twistedCoefficient χ d := by
            exact sum_congr rfl fun _ _ => by simp [ablMangoldtTwist, GoldbachSmoothing.twistedCoefficient, mul_comm]
          _ = _ := sum_subset hs fun d hd hnot => by
            have hd0 : d = 0 := by
              have hdM := Nat.le_of_lt_succ (mem_range.mp hd)
              by_contra hne
              exact hnot (mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hne, hdM⟩)
            rw [hd0, GoldbachSmoothing.twistedCoefficient_zero]
      have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
      have harg : (1 : ℝ) ≤ 2 * (q : ℝ) * M := by nlinarith [mul_nonneg (sub_nonneg.mpr hqR) (sub_nonneg.mpr hM')]
      have hlog : Real.log (2 * (q : ℝ) * M) ≤ L := Real.log_le_log (by linarith)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hMY.trans hY) (by positivity))
      rw [he]
      exact (hPrefix q χ hχ M hM).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hMY)) hC.le)
        (pow_le_pow_left₀ (Real.log_nonneg harg) hlog 2) (sq_nonneg _) (by positivity))
    · have hz : (∑ d ∈ Ioc 0 M, ablMangoldtTwist χ d) = 0 := by
        apply sum_eq_zero
        intro d hd
        have hd1 : d = 1 := by have := mem_Ioc.mp hd; omega
        simp [hd1, ablMangoldtTwist]
      rw [hz, norm_zero]
      positivity
  have hset : Ioc A Y = Ioc 0 Y \ Ioc 0 A := by
    ext d
    simp only [mem_Ioc, mem_sdiff]
    omega
  have hS : Ioc 0 A ⊆ Ioc 0 Y := fun d hd => mem_Ioc.mpr ⟨(mem_Ioc.mp hd).1, (mem_Ioc.mp hd).2.trans hA⟩
  rw [hset, show (∑ d ∈ Ioc 0 Y \ Ioc 0 A, ablMangoldtTwist χ d) =
    (∑ d ∈ Ioc 0 Y, ablMangoldtTwist χ d) - ∑ d ∈ Ioc 0 A, ablMangoldtTwist χ d from
      eq_sub_of_add_eq (sum_sdiff hS)]
  exact (norm_sub_le _ _).trans ((add_le_add (hLocal Y le_rfl) (hLocal A hA)).trans_eq (by dsimp only [L]; ring))

  
theorem grh_abl_moebiusTwist_large_divisors (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ A X : ℕ, 2 ≤ X →
      ‖∑ m ∈ Ioc 0 (X / (A + 1)), ablMoebiusTwist χ m * ∑ d ∈ Ioc A (X / m), ablMangoldtTwist χ d‖ ≤
        C * ((X : ℝ) / Real.sqrt ((A : ℝ) + 1)) * Real.log (2 * (q : ℝ) * X) ^ 2 := by
  obtain ⟨C, hC, hBound⟩ := grh_abl_mangoldtTwist_interval hGRH
  refine ⟨2 * C, by positivity, ?_⟩
  intro q _ χ hχ A X hX
  let T := Ioc 0 (X / (A + 1))
  let L := Real.log (2 * (q : ℝ) * X)
  have hX₀ : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hSqrtDiv (m : ℕ) : Real.sqrt (X / m : ℕ) ≤ Real.sqrt X / Real.sqrt m :=
    (Real.sqrt_le_sqrt (Nat.cast_div_le (m := X) (n := m))).trans_eq (Real.sqrt_div hX₀ _)
  change ‖∑ m ∈ T, ablMoebiusTwist χ m * ∑ d ∈ Ioc A (X / m), ablMangoldtTwist χ d‖ ≤ _
  calc
    _ ≤ ∑ m ∈ T, C * Real.sqrt X * L ^ 2 * (Real.sqrt (m : ℝ))⁻¹ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
      obtain ⟨hm₀, hm⟩ := mem_Ioc.mp hm
      have hA : A ≤ X / m := by
        have hmA := (Nat.le_div_iff_mul_le (Nat.succ_pos A)).mp hm
        exact (Nat.le_succ _).trans ((Nat.le_div_iff_mul_le hm₀).mpr (by simpa only [mul_comm] using hmA))
      rw [norm_mul]
      calc
        _ ≤ 1 * (C * Real.sqrt (X / m : ℕ) * L ^ 2) := mul_le_mul (abl_moebiusTwist_norm_le_one χ m)
          (hBound q χ hχ A (X / m) X hX hA (Nat.div_le_self _ _)) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (C * (Real.sqrt X / Real.sqrt m) * L ^ 2) := by gcongr; exact hSqrtDiv m
        _ = _ := by ring
    _ ≤ (C * Real.sqrt X * L ^ 2) * (2 * (Real.sqrt X / Real.sqrt ((A : ℝ) + 1))) := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((abl_sum_inv_sqrt_le _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))) (by positivity)
      simpa only [Nat.cast_succ] using hSqrtDiv (A + 1)
    _ = _ := by
      have hXX : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = X := by rw [← pow_two, Real.sq_sqrt hX₀]
      calc
        _ = (2 * C) * ((Real.sqrt X * Real.sqrt X) / Real.sqrt ((A : ℝ) + 1)) * L ^ 2 := by ring
        _ = _ := by rw [hXX]

 
 
theorem abl_moebiusTwist_small_divisors {q : ℕ} (χ : DirichletCharacter ℂ q) {A X : ℕ}
    (hX : 0 < X) {C : ℝ} (hC : 0 ≤ C)
    (hPrev : ∀ Y : ℕ, X / A ≤ Y → Y < X → ‖ablMoebiusTwistPrefix χ Y‖ ≤ C * Y) :
    ‖∑ d ∈ Ioc 0 A, ablMangoldtTwist χ d * ablMoebiusTwistPrefix χ (X / d)‖ ≤
      C * X * (2 * Real.log A) := by
  calc
    _ ≤ ∑ d ∈ Ioc 0 A, (C * X) * (Λ d / (d : ℝ)) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
      obtain ⟨hd₀, hdA⟩ := mem_Ioc.mp hd
      by_cases hd₁ : d = 1
      · simp [hd₁, ablMangoldtTwist]
      have hd₂ : 1 < d := by omega
      have hdiv : X / A ≤ X / d := (Nat.le_div_iff_mul_le hd₀).mpr
        ((Nat.mul_le_mul_left (X / A) hdA).trans (by simpa only [mul_comm] using Nat.mul_div_le X A))
      have hp := hPrev _ hdiv (Nat.div_lt_self hX hd₂)
      have hΛ : ‖ablMangoldtTwist χ d‖ ≤ Λ d := by
        change ‖(Λ d : ℂ) * χ (d : ZMod q)‖ ≤ Λ d
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
        exact mul_le_of_le_one_right vonMangoldt_nonneg (DirichletCharacter.norm_le_one χ _)
      rw [norm_mul]
      calc
        _ ≤ Λ d * (C * (X / d : ℕ)) := mul_le_mul hΛ hp (norm_nonneg _) vonMangoldt_nonneg
        _ ≤ Λ d * (C * ((X : ℝ) / d)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Nat.cast_div_le hC) vonMangoldt_nonneg
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (abl_sum_mangoldt_div_le A) (by positivity)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module GRHMoebiusTwistRecurrence

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius

noncomputable section

private theorem abl_twist_range_succ_eq_Ioc {F : ℕ → ℂ} (hF : F 0 = 0) (X : ℕ) :
    (∑ n ∈ range (X + 1), F n) = ∑ n ∈ Ioc 0 X, F n := by
  symm
  refine sum_subset (fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hn).2)) ?_
  intro n hn hnot
  have hn₀ : n = 0 := by
    have hle := Nat.le_of_lt_succ (mem_range.mp hn)
    by_contra h
    exact hnot (mem_Ioc.mpr ⟨Nat.pos_of_ne_zero h, hle⟩)
  simpa only [hn₀] using hF

private theorem abl_moebiusTwist_log_abel {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) :
    (Real.log X : ℝ) • ablMoebiusTwistPrefix χ X =
      (∑ n ∈ Ioc 0 X, ablMoebiusTwist χ n * (Real.log n : ℂ)) +
        ∑ n ∈ range X, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log n) • ablMoebiusTwistPrefix χ n := by
  have h := Finset.sum_range_by_parts (fun n : ℕ => Real.log (n : ℝ)) (fun n => ablMoebiusTwist χ n) (X + 1)
  simp_rw [Nat.add_sub_cancel, abl_twist_range_succ_eq_Ioc (show ablMoebiusTwist χ 0 = 0 by simp)] at h
  rw [abl_twist_range_succ_eq_Ioc (show (Real.log 0 : ℝ) • ablMoebiusTwist χ 0 = 0 by simp)] at h
  have hSum : (∑ n ∈ Ioc 0 X, (Real.log n : ℝ) • ablMoebiusTwist χ n) =
      ∑ n ∈ Ioc 0 X, ablMoebiusTwist χ n * (Real.log n : ℂ) := by
    exact sum_congr rfl fun _ _ => by rw [Complex.real_smul, mul_comm]
  rw [hSum] at h
  exact (eq_add_of_sub_eq h.symm)

private theorem abl_log_succ_sub_le (n : ℕ) (hn : 0 < n) :
    Real.log ((n + 1 : ℕ) : ℝ) - Real.log n ≤ (n : ℝ)⁻¹ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Nat.cast_succ, ← Real.log_div (by positivity : (n : ℝ) + 1 ≠ 0) hnR.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos (by positivity) hnR)).trans_eq ?_
  field_simp [hnR.ne']; ring

set_option maxHeartbeats 600000 in
 
 
theorem abl_moebiusTwistPrefix_abel_bound {q : ℕ} (χ : DirichletCharacter ℂ q) {X : ℕ}
    (hX : 0 < X) (B : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hPrev : ∀ Y : ℕ, B < Y → Y < X → ‖ablMoebiusTwistPrefix χ Y‖ ≤ C * Y) :
    Real.log X * ‖ablMoebiusTwistPrefix χ X‖ ≤
      ‖∑ n ∈ Ioc 0 X, ablMoebiusTwist χ n * (Real.log n : ℂ)‖ + ((B : ℝ) + C * X) := by
  let F (n : ℕ) := (Real.log ((n + 1 : ℕ) : ℝ) - Real.log n) • ablMoebiusTwistPrefix χ n
  have hLog : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  have hNorm : ‖∑ n ∈ range X, F n‖ ≤ (B : ℝ) + C * X := by
    have hPoint (n : ℕ) (hn : n ∈ range X) : ‖F n‖ ≤ (if 0 < n ∧ n ≤ B then (1 : ℝ) else 0) + C := by
      by_cases hn₀ : n = 0
      · subst n
        simp [F, ablMoebiusTwistPrefix, hC]
      have hnp := Nat.pos_of_ne_zero hn₀
      have hnr : (0 : ℝ) < n := by exact_mod_cast hnp
      have hInc : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log n := by
        apply sub_nonneg.mpr (Real.log_le_log hnr (by exact_mod_cast Nat.le_succ n))
      dsimp only [F]
      rw [norm_smul, Real.norm_of_nonneg hInc]
      by_cases hnB : n ≤ B
      · rw [ite_eq_left ⟨hnp, hnB⟩]
        refine (mul_le_mul (abl_log_succ_sub_le n hnp) (abl_moebiusTwistPrefix_norm_le χ n)
          (norm_nonneg _) (inv_nonneg.mpr hnr.le)).trans ?_
        rw [inv_mul_cancel₀ hnr.ne']
        linarith
      · rw [ite_eq_right (fun h => hnB h.2), zero_add]
        refine (mul_le_mul (abl_log_succ_sub_le n hnp) (hPrev n (lt_of_not_ge hnB) (mem_range.mp hn))
          (norm_nonneg _) (inv_nonneg.mpr hnr.le)).trans_eq ?_
        rw [mul_left_comm, inv_mul_cancel₀ hnr.ne', mul_one]
    calc
      _ ≤ ∑ n ∈ range X, ((if 0 < n ∧ n ≤ B then (1 : ℝ) else 0) + C) :=
        (norm_sum_le _ _).trans (sum_le_sum hPoint)
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_filter]
        have hSub : (range X).filter (fun n => 0 < n ∧ n ≤ B) ⊆ Ioc 0 B :=
          fun _ hn => mem_Ioc.mpr (mem_filter.mp hn).2
        have hCard : ((range X).filter (fun n => 0 < n ∧ n ≤ B)).card ≤ B :=
          (card_le_card hSub).trans (by simp)
        simp only [sum_const, nsmul_eq_mul, mul_one, card_range, mul_comm (X : ℝ)]
        exact add_le_add (by exact_mod_cast hCard) le_rfl
  have hEq : Real.log X * ‖ablMoebiusTwistPrefix χ X‖ =
      ‖(Real.log X : ℝ) • ablMoebiusTwistPrefix χ X‖ := by rw [norm_smul, Real.norm_of_nonneg hLog]
  rw [hEq, abl_moebiusTwist_log_abel]
  exact (norm_add_le _ _).trans (add_le_add le_rfl hNorm)

 
 
theorem grh_abl_moebiusTwist_recurrence (hGRH : Goldbach.GRH) :
    ∃ G : ℝ, 0 < G ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ {A B X : ℕ}, A ≤ X → 2 ≤ X → ∀ {C₁ C₂ : ℝ}, 0 ≤ C₁ → 0 ≤ C₂ →
      (∀ Y : ℕ, X / A ≤ Y → Y < X → ‖ablMoebiusTwistPrefix χ Y‖ ≤ C₁ * Y) →
      (∀ Y : ℕ, B < Y → Y < X → ‖ablMoebiusTwistPrefix χ Y‖ ≤ C₂ * Y) →
      Real.log X * ‖ablMoebiusTwistPrefix χ X‖ ≤ C₁ * X * (2 * Real.log A) +
        G * ((X : ℝ) / Real.sqrt ((A : ℝ) + 1)) * Real.log (2 * (q : ℝ) * X) ^ 2 +
        ((B : ℝ) + C₂ * X) := by
  obtain ⟨G, hG, hLarge⟩ := grh_abl_moebiusTwist_large_divisors hGRH
  refine ⟨G, hG, ?_⟩
  intro q _ χ hχ A B X hA hX C₁ C₂ hC₁ hC₂ hPrev₁ hPrev₂
  refine (abl_moebiusTwistPrefix_abel_bound χ (by omega) B hC₂ hPrev₂).trans ?_
  rw [abl_moebiusTwist_log_split χ hA, norm_neg]
  apply add_le_add _ le_rfl
  exact (norm_add_le _ _).trans (add_le_add (abl_moebiusTwist_small_divisors χ (by omega) hC₁ hPrev₁) (hLarge q χ hχ A X hX))

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module GRHMoebiusTwistLogSaving

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Filter Asymptotics

noncomputable section

private theorem abl_log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  norm_num at h
  linarith

private theorem abl_log_double_nat_pos {n : ℕ} (hn : 0 < n) : 0 < Real.log (2 * (n : ℝ)) := by
  apply Real.log_pos
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

private theorem abl_log_double_le {x : ℝ} (hx : 2 ≤ x) : Real.log (2 * x) ≤ 2 * Real.log x := by
  rw [Real.log_mul (by norm_num) (by linarith)]
  linarith [Real.log_le_log (show (0 : ℝ) < 2 by norm_num) hx]

private theorem abl_floor_lower {x : ℝ} (hx : 1 ≤ x) : x ≤ 2 * (⌊x⌋₊ : ℝ) := by
  have h : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa)
  have h' : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h
  linarith [Nat.lt_floor_add_one x]

private theorem abl_log_pow_le_rpow_eventually (J : ℕ) {D η : ℝ} (hD : 0 < D) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, D * (Real.log (2 * (X : ℝ))) ^ J ≤ (X : ℝ) ^ η := by
  have h := (isLittleO_log_rpow_rpow_atTop (J : ℝ) hη).bound
    (show 0 < (D * (2 : ℝ) ^ J)⁻¹ by positivity)
  suffices hReal : ∀ᶠ x : ℝ in atTop, D * (Real.log (2 * x)) ^ J ≤ x ^ η from
    (show Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop from tendsto_natCast_atTop_atTop).eventually hReal
  filter_upwards [h, eventually_ge_atTop (2 : ℝ)] with x hx hx₂
  have hln : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hr : 0 ≤ x ^ η := Real.rpow_nonneg (by linarith) _
  have hx' : (Real.log x) ^ J ≤ (D * (2 : ℝ) ^ J)⁻¹ * x ^ η := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hln _), abs_of_nonneg hr, ← Real.rpow_natCast] using hx
  calc
    _ ≤ D * (2 * Real.log x) ^ J := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.log_nonneg (by nlinarith)) (abl_log_double_le hx₂) J) hD.le
    _ = (D * (2 : ℝ) ^ J) * (Real.log x) ^ J := by rw [mul_pow, mul_assoc]
    _ ≤ _ := by
      calc
        _ ≤ (D * (2 : ℝ) ^ J) * ((D * (2 : ℝ) ^ J)⁻¹ * x ^ η) := mul_le_mul_of_nonneg_left hx' (by positivity)
        _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ (by positivity : D * (2 : ℝ) ^ J ≠ 0), one_mul]

private theorem abl_div_log_power_ratio (J : ℕ) {C u v : ℝ} (hC : 0 ≤ C) (hu : 0 < u) (hv : 0 < v)
    (h : u ≤ 4 * v) : C / v ^ J ≤ (4 : ℝ) ^ J * (C / u ^ J) := by
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (pow_pos hv _) (pow_pos hu _)).2
  have hJ := pow_le_pow_left₀ hu.le h J
  rw [mul_pow] at hJ
  exact (mul_le_mul_of_nonneg_left hJ hC).trans_eq (by ring)

private theorem abl_twist_logs_product {q X : ℕ} [NeZero q] (hX : 2 ≤ X) :
    Real.log (2 * (q : ℝ) * X) ≤ 4 * Real.log (2 * (q : ℝ)) * Real.log (2 * (X : ℝ)) := by
  let a := Real.log (2 * (q : ℝ))
  let b := Real.log (2 * (X : ℝ))
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have ha : (1 / 2 : ℝ) ≤ a := abl_log_two_ge_half.trans (Real.log_le_log (by norm_num) (by linarith))
  have hb : (1 / 2 : ℝ) ≤ b := abl_log_two_ge_half.trans (Real.log_le_log (by norm_num) (by linarith))
  have hXb : Real.log X ≤ b := Real.log_le_log (by linarith) (by linarith)
  rw [Real.log_mul (by positivity) (by positivity)]
  change a + Real.log X ≤ 4 * a * b
  nlinarith only [ha, hb, hXb, mul_nonneg (show 0 ≤ a by linarith) (show 0 ≤ b - 1 / 2 by linarith),
    mul_nonneg (show 0 ≤ b by linarith) (show 0 ≤ a - 1 / 2 by linarith)]

set_option maxHeartbeats 1000000 in
 
 
theorem grh_abl_moebiusTwist_log_saving (hGRH : Goldbach.GRH) (J : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ X : ℕ, 0 < X → ‖ablMoebiusTwistPrefix χ X‖ ≤
        K * Real.log (2 * (q : ℝ)) ^ 2 * X / Real.log (2 * (X : ℝ)) ^ J := by
  obtain ⟨G, hG, hRec⟩ := grh_abl_moebiusTwist_recurrence hGRH
  let δ : ℝ := 1 / (16 * (4 : ℝ) ^ J)
  have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ J := one_le_pow₀ (by norm_num)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ₁ : δ ≤ 1 / 2 := (div_le_iff₀ (by positivity : 0 < 16 * (4 : ℝ) ^ J)).2 (by linarith)
  have hδscale : (4 : ℝ) ^ J * (2 * δ) = 1 / 8 := by dsimp only [δ]; field_simp; norm_num
  have hEvent : ∀ᶠ X : ℕ in atTop, 2 ≤ X ∧ 8 * (4 : ℝ) ^ J ≤ Real.log (X : ℝ) ∧
      8 * (Real.log (2 * (X : ℝ))) ^ J ≤ (X : ℝ) ^ (1 / 2 : ℝ) ∧
      (128 * G) * (Real.log (2 * (X : ℝ))) ^ (J + 2) ≤ (X : ℝ) ^ (δ / 2) := by
    have hLog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (8 * (4 : ℝ) ^ J)
    filter_upwards [eventually_ge_atTop (2 : ℕ), hLog,
      abl_log_pow_le_rpow_eventually J (by norm_num : 0 < (8 : ℝ)) (by norm_num : 0 < (1 / 2 : ℝ)),
      abl_log_pow_le_rpow_eventually (J + 2) (by positivity : 0 < 128 * G) (half_pos hδ)] with X h₁ h₂ h₃ h₄
    exact ⟨h₁, h₂, h₃, h₄⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hEvent
  let N₀ := max 2 N
  let K := 4 * (1 + Real.log (2 * (N₀ : ℝ)) ^ J)
  have hN₀ : (2 : ℝ) ≤ N₀ := by exact_mod_cast le_max_left 2 N
  have hKN : 4 * Real.log (2 * (N₀ : ℝ)) ^ J ≤ K := by dsimp only [K]; linarith
  have hK : (4 : ℝ) ≤ K := by
    have hL := pow_nonneg (Real.log_nonneg (show (1 : ℝ) ≤ 2 * N₀ by linarith)) J
    dsimp only [K]
    linarith
  refine ⟨K, by linarith, ?_⟩
  intro q _ χ hχ X
  let U := Real.log (2 * (q : ℝ))
  let C := K * U ^ 2
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hU : (1 / 2 : ℝ) ≤ U := abl_log_two_ge_half.trans (Real.log_le_log (by norm_num) (by linarith))
  have hC : (1 : ℝ) ≤ C := by
    have hU₂ : (1 / 4 : ℝ) ≤ U ^ 2 := by nlinarith [sq_nonneg (U - 1 / 2)]
    have h := mul_le_mul hK hU₂ (by norm_num) (by linarith : 0 ≤ K)
    dsimp only [C]
    nlinarith only [h]
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    intro hX
    let L := Real.log (2 * (X : ℝ))
    have hL : 0 < L := abl_log_double_nat_pos hX
    let P := C * (X : ℝ) / L ^ J
    have hP : 0 ≤ P := div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (pow_nonneg hL.le _)
    change ‖ablMoebiusTwistPrefix χ X‖ ≤ P
    by_cases hSmall : X < N₀
    · have hLn : L ≤ Real.log (2 * (N₀ : ℝ)) := Real.log_le_log (by positivity)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hSmall.le) (by norm_num))
      have hLJ := pow_le_pow_left₀ hL.le hLn J
      have h : L ^ J ≤ C := by
        have hU₂ : (1 / 4 : ℝ) ≤ U ^ 2 := by nlinarith [sq_nonneg (U - 1 / 2)]
        have h' := mul_le_mul hKN hU₂ (by norm_num) (by linarith : 0 ≤ K)
        dsimp only [C]
        nlinarith only [hLJ, h']
      refine (abl_moebiusTwistPrefix_norm_le χ X).trans ((le_div_iff₀ (pow_pos hL _)).2 ?_)
      simpa only [mul_comm (X : ℝ)] using mul_le_mul_of_nonneg_right h (Nat.cast_nonneg X)
    · obtain ⟨h₂, hlog, hearly, hlarge⟩ := hN X ((le_max_right 2 N).trans (not_lt.mp hSmall))
      have h₂R : (2 : ℝ) ≤ X := by exact_mod_cast h₂
      have hXR : (0 : ℝ) < X := by linarith
      have hLog₁ : 1 ≤ Real.log (X : ℝ) := by linarith
      let A := ⌊(X : ℝ) ^ δ⌋₊
      let B := ⌊Real.sqrt (X : ℝ)⌋₊
      have hRoot : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      have hA₀ : 0 < A := Nat.le_floor (by simpa using Real.one_le_rpow (show (1 : ℝ) ≤ X by linarith) hδ.le)
      have hAreal : (0 : ℝ) < A := by exact_mod_cast hA₀
      have hAup : (A : ℝ) ≤ (X : ℝ) ^ δ := Nat.floor_le (Real.rpow_nonneg hXR.le _)
      have hAX : A ≤ X := by
        exact_mod_cast hAup.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ X)
          (show δ ≤ 1 by linarith)).trans_eq (Real.rpow_one _))
      have hB₀ : 0 < B := Nat.le_floor (by simpa using hRoot)
      have hAlog : Real.log (A : ℝ) ≤ δ * Real.log X :=
        (Real.log_le_log hAreal hAup).trans_eq (by rw [Real.log_rpow hXR])
      let L₁ := Real.log (2 * ((X / A : ℕ) : ℝ))
      let L₂ := Real.log (2 * (B : ℝ))
      have hL₁ : 0 < L₁ := abl_log_double_nat_pos ((Nat.le_div_iff_mul_le hA₀).2 (by simpa using hAX))
      have hL₂ : 0 < L₂ := abl_log_double_nat_pos hB₀
      have hL₁ratio : L ≤ 4 * L₁ := by
        have hXa : (1 : ℝ) ≤ (X : ℝ) / A := (le_div_iff₀ hAreal).mpr
          (by simpa only [one_mul] using (show (A : ℝ) ≤ X by exact_mod_cast hAX))
        have hf := abl_floor_lower hXa
        rw [Nat.floor_div_natCast, Nat.floor_natCast] at hf
        have hl : Real.log ((X : ℝ) / A) ≤ L₁ := Real.log_le_log (by positivity) hf
        rw [Real.log_div hXR.ne' hAreal.ne'] at hl
        have hδLog := mul_le_mul_of_nonneg_right hδ₁ (Real.log_nonneg (by linarith : (1 : ℝ) ≤ X))
        linarith only [hl, hAlog, hδLog, abl_log_double_le h₂R]
      have hL₂ratio : L ≤ 4 * L₂ := by
        have hl : Real.log (Real.sqrt (X : ℝ)) ≤ L₂ := Real.log_le_log (Real.sqrt_pos.mpr hXR) (abl_floor_lower hRoot)
        rw [Real.sqrt_eq_rpow, Real.log_rpow hXR] at hl
        linarith only [hl, abl_log_double_le h₂R]
      let C₁ := C / L₁ ^ J
      let C₂ := C / L₂ ^ J
      have hC₁ : 0 ≤ C₁ := div_nonneg (by linarith) (pow_nonneg hL₁.le _)
      have hC₂ : 0 ≤ C₂ := div_nonneg (by linarith) (pow_nonneg hL₂.le _)
      have hEarlier {Y Z : ℕ} (hZ : 0 < Z) (hZY : Z ≤ Y) (hYX : Y < X) :
          ‖ablMoebiusTwistPrefix χ Y‖ ≤ C / Real.log (2 * (Z : ℝ)) ^ J * Y := by
        have hlog' : Real.log (2 * (Z : ℝ)) ≤ Real.log (2 * (Y : ℝ)) := Real.log_le_log (by positivity)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hZY) (by norm_num))
        have := (ih Y hYX (hZ.trans_le hZY)).trans (div_le_div_of_nonneg_left
          (by positivity : 0 ≤ C * Y) (pow_pos (abl_log_double_nat_pos hZ) _)
          (pow_le_pow_left₀ (abl_log_double_nat_pos hZ).le hlog' _))
        exact this.trans_eq (by ring)
      have hrec := hRec q χ hχ hAX h₂ hC₁ hC₂
        (fun Y hy hyX => hEarlier ((Nat.le_div_iff_mul_le hA₀).2 (by simpa using hAX)) hy hyX)
        (fun Y hy hyX => hEarlier hB₀ hy.le hyX)
      apply (mul_le_mul_iff_right₀ (Real.log_pos (by linarith : (1 : ℝ) < X))).mp
      refine hrec.trans ?_
      have h₁ : C₁ * X * (2 * Real.log A) ≤ Real.log X * P / 8 := by
        have hh := abl_div_log_power_ratio J (show 0 ≤ C by linarith) hL hL₁ hL₁ratio
        have hAlog₀ := Real.log_nonneg (show (1 : ℝ) ≤ A by exact_mod_cast hA₀)
        calc
          _ ≤ ((4 : ℝ) ^ J * (C / L ^ J) * X) * (2 * (δ * Real.log X)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hh hXR.le) (mul_le_mul_of_nonneg_left hAlog (by norm_num))
              (by positivity) (by positivity)
          _ = (Real.log X * P) * ((4 : ℝ) ^ J * (2 * δ)) := by dsimp only [P]; ring
          _ = _ := by rw [hδscale]; ring
      have h₂tail : C₂ * X ≤ Real.log X * P / 8 := by
        have hh := abl_div_log_power_ratio J (show 0 ≤ C by linarith) hL hL₂ hL₂ratio
        calc
          _ ≤ ((4 : ℝ) ^ J * (C / L ^ J)) * X := mul_le_mul_of_nonneg_right hh hXR.le
          _ = (4 : ℝ) ^ J * P := by dsimp only [P]; ring
          _ ≤ _ := by
            have := mul_le_mul_of_nonneg_right (show (4 : ℝ) ^ J ≤ Real.log X / 8 by linarith) hP
            convert this using 1; ring
      have h₂early : (B : ℝ) ≤ Real.log X * P / 8 := by
        have hE : 8 * L ^ J ≤ Real.sqrt X := by rw [Real.sqrt_eq_rpow]; exact hearly
        have hCut : Real.sqrt X ≤ (X : ℝ) / (8 * L ^ J) := by
          apply (le_div_iff₀ (by positivity)).2
          exact (mul_le_mul_of_nonneg_left hE (Real.sqrt_nonneg _)).trans_eq (by rw [← pow_two, Real.sq_sqrt hXR.le])
        calc
          _ ≤ Real.sqrt X := Nat.floor_le (Real.sqrt_nonneg _)
          _ ≤ _ := by
            refine hCut.trans ?_
            have hCL : 1 ≤ Real.log (X : ℝ) * C := one_le_mul_of_one_le_of_one_le hLog₁ hC
            apply (div_le_iff₀ (by positivity : 0 < 8 * L ^ J)).2
            calc
              _ ≤ (Real.log X * C) * X := le_mul_of_one_le_left hXR.le hCL
              _ = _ := by dsimp only [P]; field_simp [(pow_pos hL J).ne']
      have hGlarge : G * ((X : ℝ) / Real.sqrt ((A : ℝ) + 1)) * Real.log (2 * (q : ℝ) * X) ^ 2 ≤
          Real.log X * P / 8 := by
        let D := Real.sqrt ((A : ℝ) + 1)
        have hD : 0 < D := Real.sqrt_pos.mpr (by positivity)
        have hPower : (X : ℝ) ^ (δ / 2) ≤ D := by
          rw [show δ / 2 = δ * (1 / 2) by ring, Real.rpow_mul hXR.le, ← Real.sqrt_eq_rpow]
          exact Real.sqrt_le_sqrt (Nat.lt_floor_add_one _).le
        have hCost : 16 * G * L ^ 2 / D ≤ (1 / 8) / L ^ J := by
          have hh : 128 * G * L ^ (J + 2) ≤ D := hlarge.trans hPower
          rw [pow_add] at hh
          apply (div_le_div_iff₀ hD (pow_pos hL _)).2
          linarith only [show 128 * G * (L ^ J * L ^ 2) ≤ D from hh]
        have hbig : Real.log (2 * (q : ℝ) * X) ^ 2 ≤ (4 * U * L) ^ 2 :=
          pow_le_pow_left₀ (Real.log_nonneg (by nlinarith)) (abl_twist_logs_product h₂) 2
        calc
          _ ≤ G * ((X : ℝ) / D) * (4 * U * L) ^ 2 := mul_le_mul_of_nonneg_left hbig (by positivity)
          _ = (U ^ 2 * X) * (16 * G * L ^ 2 / D) := by ring
          _ ≤ (U ^ 2 * X) * ((1 / 8) / L ^ J) := mul_le_mul_of_nonneg_left hCost (by positivity)
          _ ≤ _ := by
            have hKL : 1 ≤ Real.log (X : ℝ) * K := one_le_mul_of_one_le_of_one_le hLog₁ (by linarith)
            have hM := mul_le_mul_of_nonneg_right hKL (show 0 ≤ (U ^ 2 * X) * ((1 / 8 : ℝ) / L ^ J) by positivity)
            dsimp only [P, C]
            convert hM using 1 <;> ring
      linarith only [h₁, h₂tail, h₂early, hGlarge,
        mul_nonneg (show 0 ≤ Real.log (X : ℝ) by linarith) hP]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module RoughMask

-/
section
open scoped ArithmeticFunction.Moebius
open ArithmeticFunction

namespace Goldbach.Dyadic2k.HighModulus

noncomputable section
open Classical

  
def smoothMask (P : Set ℕ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun p => if p ∈ P then 1 else 0)

  
def roughMask (P : Set ℕ) : ArithmeticFunction ℝ := smoothMask Pᶜ

theorem smoothMask_apply (P : Set ℕ) (n : ℕ) :
    smoothMask P n = if n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∈ P then 1 else 0 := by
  by_cases hn : n = 0
  · simp [hn]
  rw [smoothMask, ArithmeticFunction.prodPrimeFactors_apply hn]
  have he : (∀ p ∈ n.primeFactors, p ∈ P) ↔ ∀ p : ℕ, p.Prime → p ∣ n → p ∈ P := by
    exact ⟨fun h p hp hpd => h p (Nat.mem_primeFactors.mpr ⟨hp, hpd, hn⟩),
      fun h p hp => h p (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1⟩
  by_cases hP : ∀ p ∈ n.primeFactors, p ∈ P
  · rw [ite_eq_left ⟨hn, he.mp hP⟩]
    exact Finset.prod_eq_one (fun p hp => ite_eq_left (hP p hp))
  · rw [ite_eq_right (fun h => hP (he.mpr h.2))]
    push Not at hP
    obtain ⟨p, hp, hpP⟩ := hP
    exact Finset.prod_eq_zero hp (ite_eq_right hpP)

theorem roughMask_apply (P : Set ℕ) (n : ℕ) :
    roughMask P n = if n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∉ P then 1 else 0 :=
  smoothMask_apply Pᶜ n

private theorem smoothMask_multiplicative (P : Set ℕ) :
    (smoothMask P).IsMultiplicative := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _

private theorem smoothMask_prime_power (P : Set ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    smoothMask P (p ^ k) = if k = 0 ∨ p ∈ P then 1 else 0 := by
  by_cases hk : k = 0
  · simp [hk, (smoothMask_multiplicative P).map_one]
  rw [smoothMask, ArithmeticFunction.prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero),
    Nat.primeFactors_pow p hk, hp.primeFactors, Finset.prod_singleton]
  simp [hk]

private theorem mul_apply_prime_power (f g : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ j ∈ Finset.range (k + 1), f (p ^ (k - j)) * g (p ^ j) := by
  calc
    _ = ∑ d ∈ (p ^ k).divisors, f (p ^ k / d) * g d := by
      rw [ArithmeticFunction.mul_apply]
      exact Nat.sum_divisorsAntidiagonal' (fun a b => f a * g b) (n := p ^ k)
    _ = _ := by
      rw [Nat.sum_divisors_prime_pow hp]
      apply Finset.sum_congr rfl
      intro j hj
      have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hdiv : p ^ k / p ^ j = p ^ (k - j) := by
        apply Nat.div_eq_of_eq_mul_left (pow_pos hp.pos _)
        rw [← pow_add, Nat.sub_add_cancel hjk]
      rw [hdiv]

private theorem mul_congr_prime_power {f g f' g' : ArithmeticFunction ℝ} {p k : ℕ}
    (hp : p.Prime) (hf : ∀ j, f (p ^ j) = f' (p ^ j)) (hg : ∀ j, g (p ^ j) = g' (p ^ j)) :
    (f * g) (p ^ k) = (f' * g') (p ^ k) := by
  rw [mul_apply_prime_power f g hp, mul_apply_prime_power f' g' hp]
  simp_rw [hf, hg]

private theorem smoothMask_on_prime_mem (P : Set ℕ) {p : ℕ} (hp : p.Prime) (hP : p ∈ P) (j : ℕ) :
    smoothMask P (p ^ j) = (ArithmeticFunction.zeta : ArithmeticFunction ℝ) (p ^ j) := by
  rw [smoothMask_prime_power P hp, ite_eq_left (Or.inr hP)]
  simp [hp.ne_zero]

private theorem smoothMask_on_prime_not_mem (P : Set ℕ) {p : ℕ} (hp : p.Prime) (hP : p ∉ P) (j : ℕ) :
    smoothMask P (p ^ j) = (1 : ArithmeticFunction ℝ) (p ^ j) := by
  rw [smoothMask_prime_power P hp]
  cases j with
  | zero => simp
  | succ j =>
    have h := (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero j)).ne'
    rw [ArithmeticFunction.one_apply_ne h]
    simp [hP]

 
 
theorem moebius_roughMask (P : Set ℕ) :
    (μ : ArithmeticFunction ℝ).pmul (roughMask P) = (μ : ArithmeticFunction ℝ) * smoothMask P := by
  unfold roughMask
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    (ArithmeticFunction.isMultiplicative_moebius.intCast.pmul (smoothMask_multiplicative Pᶜ)) _
    (ArithmeticFunction.isMultiplicative_moebius.intCast.mul (smoothMask_multiplicative P))).2
  intro p k hp
  by_cases hP : p ∈ P
  · rw [mul_congr_prime_power hp (fun _ => rfl) (smoothMask_on_prime_mem P hp hP),
      mul_comm, ArithmeticFunction.coe_zeta_mul_coe_moebius, ArithmeticFunction.pmul_apply,
      smoothMask_on_prime_not_mem Pᶜ hp (by simpa)]
    by_cases hk : k = 0
    · simp [hk]
    · have he := (one_lt_pow₀ hp.one_lt hk).ne'
      rw [ArithmeticFunction.one_apply_ne he]
      simp
  · rw [mul_congr_prime_power hp (fun _ => rfl) (smoothMask_on_prime_not_mem P hp hP),
      mul_one, ArithmeticFunction.pmul_apply,
      smoothMask_on_prime_mem Pᶜ hp (by simpa), mul_comm]
    simp [hp.ne_zero]

 
 
theorem zeta_moebius_smoothMask (P : Set ℕ) :
    (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * (μ : ArithmeticFunction ℝ).pmul (smoothMask P) =
      roughMask P := by
  unfold roughMask
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    (ArithmeticFunction.isMultiplicative_zeta.natCast.mul
      (ArithmeticFunction.isMultiplicative_moebius.intCast.pmul (smoothMask_multiplicative P))) _
    (smoothMask_multiplicative Pᶜ)).2
  intro p k hp
  by_cases hP : p ∈ P
  · rw [mul_congr_prime_power (g' := (μ : ArithmeticFunction ℝ)) hp (fun _ => rfl) (fun j => by
      rw [ArithmeticFunction.pmul_apply, smoothMask_on_prime_mem P hp hP]
      simp [hp.ne_zero]), ArithmeticFunction.coe_zeta_mul_coe_moebius,
      smoothMask_on_prime_not_mem Pᶜ hp (by simpa)]
  · rw [mul_congr_prime_power (g' := 1) hp (fun _ => rfl) (fun j => by
      rw [ArithmeticFunction.pmul_apply, smoothMask_on_prime_not_mem P hp hP]
      by_cases hj : j = 0
      · simp [hj]
      · rw [ArithmeticFunction.one_apply_ne (one_lt_pow₀ hp.one_lt hj).ne', mul_zero]), mul_one,
      smoothMask_on_prime_mem Pᶜ hp (by simpa)]

 

 
theorem smoothMask_mul_roughMask_eq_zeta (P : Set ℕ) :
    smoothMask P * roughMask P = (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := by
  unfold roughMask
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    ((smoothMask_multiplicative P).mul (smoothMask_multiplicative Pᶜ)) _
    ArithmeticFunction.isMultiplicative_zeta.natCast).2
  intro p k hp
  by_cases hP : p ∈ P
  · rw [mul_congr_prime_power (f' := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (g' := 1) hp
      (smoothMask_on_prime_mem P hp hP) (smoothMask_on_prime_not_mem Pᶜ hp (by simpa)), mul_one]
  · rw [mul_congr_prime_power (f' := 1) (g' := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) hp
      (smoothMask_on_prime_not_mem P hp hP) (smoothMask_on_prime_mem Pᶜ hp (by simpa)), one_mul]

theorem sum_smooth_rough_factorization_weight (P : Set ℕ) {n : ℕ} (hn : 0 < n) (w : ℕ → ℝ) :
    (∑ d ∈ n.divisors, smoothMask P d * roughMask P (n / d) * w (d * (n / d))) = w n := by
  have h : (∑ d ∈ n.divisors, smoothMask P d * roughMask P (n / d)) = 1 := by
    calc
      _ = (roughMask P * smoothMask P) n := by
        rw [ArithmeticFunction.mul_apply]
        refine (Finset.sum_congr rfl (fun d _ => mul_comm _ _)).trans ?_
        exact (Nat.sum_divisorsAntidiagonal' (fun a b => roughMask P a * smoothMask P b) (n := n)).symm
      _ = 1 := by rw [mul_comm, smoothMask_mul_roughMask_eq_zeta]; simp [hn.ne']
  calc
    _ = (∑ d ∈ n.divisors, smoothMask P d * roughMask P (n / d)) * w n := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun d hd => by rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
    _ = _ := by rw [h, one_mul]

theorem reciprocal_tail_le_rpow_moment (S : Finset ℕ) {Y σ : ℝ}
    (hY : 0 < Y) (hσ : 0 ≤ σ) :
    ∑ d ∈ S.filter (fun (d : ℕ) => Y < (d : ℝ)), (d : ℝ)⁻¹ ≤
      Y ^ (-σ) * ∑ d ∈ S, (d : ℝ) ^ (σ - 1) := by
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (g := fun (d : ℕ) => Y ^ (-σ) * (d : ℝ) ^ (σ - 1)) ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity))
  intro d hd
  have hdY : Y < (d : ℝ) := (Finset.mem_filter.mp hd).2
  have hd₀ := hY.trans hdY
  have hpow : (d : ℝ) ^ (-σ) ≤ Y ^ (-σ) := Real.rpow_le_rpow_of_nonpos hY hdY.le (neg_nonpos.mpr hσ)
  calc
    _ = (d : ℝ) ^ (-σ) * (d : ℝ) ^ (σ - 1) := by
      rw [← Real.rpow_add hd₀, show -σ + (σ - 1) = -1 by ring, Real.rpow_neg_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hd₀.le _)

theorem factored_reciprocal_tail_le_eulerProduct (S P : Finset ℕ) {Y σ : ℝ}
    (hY : 0 < Y) (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1)
    (hS : ∀ d ∈ S, d ∈ Nat.factoredNumbers P) :
    ∑ d ∈ S.filter (fun (d : ℕ) => Y < (d : ℝ)), (d : ℝ)⁻¹ ≤
      Y ^ (-σ) * ∏ p ∈ P.filter Nat.Prime, (1 - (p : ℝ) ^ (σ - 1))⁻¹ := by
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n : ℝ) ^ (σ - 1)
      map_one' := by simp
      map_mul' := fun m n => by
        change ((m * n : ℕ) : ℝ) ^ (σ - 1) = (m : ℝ) ^ (σ - 1) * (n : ℝ) ^ (σ - 1)
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)] }
  have hnonneg (n : ℕ) : 0 ≤ f n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hlocal {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg p)]
    change (p : ℝ) ^ (σ - 1) < 1
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (sub_neg.mpr hσ₁)
  have hprod := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hlocal P).2
  have hsind : Summable ((Nat.factoredNumbers P).indicator (fun n => f n)) :=
    summable_subtype_iff_indicator.mp hprod.summable
  have hmoment : ∑ d ∈ S, (d : ℝ) ^ (σ - 1) ≤
      ∏ p ∈ P.filter Nat.Prime, (1 - (p : ℝ) ^ (σ - 1))⁻¹ := by
    calc
      _ = ∑ d ∈ S, (Nat.factoredNumbers P).indicator (fun n => f n) d := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [Set.indicator_of_mem (hS d hd)]
        rfl
      _ ≤ ∑' d : ℕ, (Nat.factoredNumbers P).indicator (fun n => f n) d :=
        hsind.sum_le_tsum _ (by
          intro d _
          by_cases hd : d ∈ Nat.factoredNumbers P <;>
            simp [Set.indicator, hd, hnonneg])
      _ = ∑' d : Nat.factoredNumbers P, f d := (dyadicClosureGlobalTsumSubtype _ _).symm
      _ = _ := hprod.tsum_eq
  exact (reciprocal_tail_le_rpow_moment S hY hσ₀).trans
    (mul_le_mul_of_nonneg_left hmoment (Real.rpow_nonneg hY.le _))

end

end Goldbach.Dyadic2k.HighModulus
end

/- Source module GRHRoughMoebiusTwist

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable section
open Classical

private def ablRealArithmeticTwist {q : ℕ} (χ : DirichletCharacter ℂ q) (f : ArithmeticFunction ℝ) :
    ArithmeticFunction ℂ := ⟨fun n => (f n : ℂ) * χ (n : ZMod q), by simp⟩

private theorem abl_realArithmeticTwist_mul {q : ℕ} (χ : DirichletCharacter ℂ q)
    (f g : ArithmeticFunction ℝ) : ablRealArithmeticTwist χ (f * g) =
      ablRealArithmeticTwist χ f * ablRealArithmeticTwist χ g := by
  ext n
  change (((f * g) n : ℝ) : ℂ) * χ (n : ZMod q) = _
  simp only [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, sum_mul]
  apply sum_congr rfl
  intro p hp
  have he : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
  change (f p.1 : ℂ) * (g p.2 : ℂ) * χ (n : ZMod q) =
    ((f p.1 : ℂ) * χ (p.1 : ZMod q)) * ((g p.2 : ℂ) * χ (p.2 : ZMod q))
  rw [← he, Nat.cast_mul, map_mul]
  ring

private theorem abl_realArithmeticTwist_moebius {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ablRealArithmeticTwist χ (μ : ArithmeticFunction ℝ) = ablMoebiusTwist χ := by
  ext n
  change (((μ n : ℤ) : ℝ) : ℂ) * χ (n : ZMod q) = (μ n : ℂ) * χ (n : ZMod q)
  rw [Complex.ofReal_intCast]

theorem abl_roughMoebiusTwist_prefix_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (P : Set ℕ) (X : ℕ) :
    (∑ n ∈ Ioc 0 X, (roughMask P n : ℂ) * ablMoebiusTwist χ n) =
      ∑ d ∈ Ioc 0 X, ((smoothMask P d : ℂ) * χ (d : ZMod q)) * ablMoebiusTwistPrefix χ (X / d) := by
  calc
    _ = ∑ n ∈ Ioc 0 X, ablRealArithmeticTwist χ ((μ : ArithmeticFunction ℝ).pmul (roughMask P)) n := by
      refine sum_congr rfl fun n _ => ?_
      change (roughMask P n : ℂ) * ((μ n : ℂ) * χ (n : ZMod q)) =
        ↑(((μ n : ℤ) : ℝ) * roughMask P n) * χ (n : ZMod q)
      push_cast
      ring
    _ = ∑ n ∈ Ioc 0 X, (ablRealArithmeticTwist χ (smoothMask P) * ablMoebiusTwist χ) n := by
      rw [moebius_roughMask, abl_realArithmeticTwist_mul, abl_realArithmeticTwist_moebius, mul_comm (ablMoebiusTwist χ)]
    _ = _ := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum _ _ _

private theorem abl_smoothMask_mul_twist_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q) (P : Set ℕ) (d : ℕ) :
    ‖(smoothMask P d : ℂ) * χ (d : ZMod q)‖ ≤ smoothMask P d := by
  have hp : 0 ≤ smoothMask P d := by rw [smoothMask_apply]; split_ifs <;> norm_num
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
  exact mul_le_of_le_one_right hp (DirichletCharacter.norm_le_one χ _)

 
 
theorem abl_roughMoebiusTwist_prefix_le {q : ℕ} (χ : DirichletCharacter ℂ q) (P : Set ℕ)
    {A X : ℕ} (hA : A ≤ X) {C : ℝ} (hC : 0 ≤ C)
    (hPrev : ∀ Y : ℕ, X / A ≤ Y → Y ≤ X → ‖ablMoebiusTwistPrefix χ Y‖ ≤ C * Y) :
    ‖∑ n ∈ Ioc 0 X, (roughMask P n : ℂ) * ablMoebiusTwist χ n‖ ≤
      (C * X) * (∑ d ∈ Ioc 0 A, smoothMask P d / d) + (X : ℝ) * ∑ d ∈ Ioc A X, smoothMask P d / d := by
  rw [abl_roughMoebiusTwist_prefix_eq]
  let F (d : ℕ) := ((smoothMask P d : ℂ) * χ (d : ZMod q)) * ablMoebiusTwistPrefix χ (X / d)
  have hS : Ioc 0 A ⊆ Ioc 0 X := fun d hd => mem_Ioc.mpr ⟨(mem_Ioc.mp hd).1, (mem_Ioc.mp hd).2.trans hA⟩
  have hI : Ioc A X = Ioc 0 X \ Ioc 0 A := by
    ext d
    simp only [mem_Ioc, mem_sdiff]
    omega
  change ‖∑ d ∈ Ioc 0 X, F d‖ ≤ _
  have hSplit : (∑ d ∈ Ioc 0 X, F d) = ∑ d ∈ Ioc 0 A, F d + ∑ d ∈ Ioc A X, F d := by
    rw [hI, add_comm]
    exact (sum_sdiff hS).symm
  rw [hSplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
    obtain ⟨hd₀, hdA⟩ := mem_Ioc.mp hd
    have hDiv : X / A ≤ X / d := (Nat.le_div_iff_mul_le hd₀).mpr
      ((Nat.mul_le_mul_left (X / A) hdA).trans (by simpa only [mul_comm] using Nat.mul_div_le X A))
    have hP := hPrev _ hDiv (Nat.div_le_self _ _)
    dsimp only [F]
    rw [norm_mul]
    calc
      _ ≤ smoothMask P d * (C * (X / d : ℕ)) := mul_le_mul (abl_smoothMask_mul_twist_norm_le χ P d)
        hP (norm_nonneg _) ((norm_nonneg _).trans (abl_smoothMask_mul_twist_norm_le χ P d))
      _ ≤ smoothMask P d * (C * ((X : ℝ) / d)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left Nat.cast_div_le hC) ((norm_nonneg _).trans (abl_smoothMask_mul_twist_norm_le χ P d))
      _ = _ := by ring
  · rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
    dsimp only [F]
    rw [norm_mul]
    calc
      _ ≤ smoothMask P d * (X / d : ℕ) := mul_le_mul (abl_smoothMask_mul_twist_norm_le χ P d)
        (abl_moebiusTwistPrefix_norm_le χ (X / d)) (norm_nonneg _)
        ((norm_nonneg _).trans (abl_smoothMask_mul_twist_norm_le χ P d))
      _ ≤ smoothMask P d * ((X : ℝ) / d) := mul_le_mul_of_nonneg_left Nat.cast_div_le
        ((norm_nonneg _).trans (abl_smoothMask_mul_twist_norm_le χ P d))
      _ = _ := by ring

 
 
theorem grh_abl_roughMoebiusTwist_truncation (hGRH : Goldbach.GRH) (J : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (P : Set ℕ) {A X : ℕ}, 0 < A → A ≤ X →
      ‖∑ n ∈ Ioc 0 X, (roughMask P n : ℂ) * ablMoebiusTwist χ n‖ ≤
        (K * Real.log (2 * (q : ℝ)) ^ 2 * X / Real.log (2 * ((X / A : ℕ) : ℝ)) ^ J) *
          (∑ d ∈ Ioc 0 A, smoothMask P d / d) + (X : ℝ) * ∑ d ∈ Ioc A X, smoothMask P d / d := by
  obtain ⟨K, hK, hBound⟩ := grh_abl_moebiusTwist_log_saving hGRH J
  refine ⟨K, hK, ?_⟩
  intro q _ χ hχ P A X hA₀ hAX
  let D := K * Real.log (2 * (q : ℝ)) ^ 2
  let L := Real.log (2 * ((X / A : ℕ) : ℝ))
  let C := D / L ^ J
  have hAdiv : 1 ≤ X / A := (Nat.le_div_iff_mul_le hA₀).mpr (by simpa using hAX)
  have hL : 0 < L := Real.log_pos (by
    have h' : (1 : ℝ) ≤ (X / A : ℕ) := by exact_mod_cast hAdiv
    linarith)
  have hp (Y : ℕ) (hY : X / A ≤ Y) (_ : Y ≤ X) : ‖ablMoebiusTwistPrefix χ Y‖ ≤ C * Y := by
    have hLY : L ≤ Real.log (2 * (Y : ℝ)) := Real.log_le_log
      (show (0 : ℝ) < 2 * ((X / A : ℕ) : ℝ) by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hY) (by norm_num))
    calc
      _ ≤ D * Y / Real.log (2 * (Y : ℝ)) ^ J := hBound q χ hχ Y (hAdiv.trans hY)
      _ ≤ D * Y / L ^ J := div_le_div_of_nonneg_left (by positivity) (pow_pos hL _)
        (pow_le_pow_left₀ hL.le hLY _)
      _ = _ := by dsimp only [C]; ring
  refine (abl_roughMoebiusTwist_prefix_le χ P hAX (show 0 ≤ C by positivity) hp).trans_eq ?_
  dsimp only [C, D, L]
  ring

end
end Goldbach.Dyadic2k.HighModulus
end

