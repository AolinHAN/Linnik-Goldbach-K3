import Conjectures.Orders.Estimates
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Chebyshev

/-! # Logarithmically weighted prime sums -/

/-! The estimate of the correction in the logarithmic prime sum
is extracted from the proof of log_over_gap_le in Andrew D. Droll's
LinnikConstantsAuxGrowth, revision b9a1090c, Apache 2.0. See
vendor/Orders-LICENSE. We use it with a different estimate for the
sum of (log p)/p, retaining the coefficient one of log x. -/
noncomputable section
open Finset
open K3.Orders
namespace K3

theorem prime_correction {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 2 := by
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
    have hge (p : ℕ) (hp : p ∈ s) : 2 ≤ p := (hs p hp).two_le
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
  exact hsum

end K3
end

/-! An explicit estimate with coefficient one for the sum of
(log p)/(p-1). We only need a bounded remainder. -/
noncomputable section
open Finset
namespace K3

def logPrimeSum (n : ℕ) := ∑ p ∈ n.primesLE, Real.log p / ((p:ℝ)-1)

theorem cheby_upper (n : ℕ) :
    ∑ p ∈ n.primesLE, Real.log p ≤ 1.4*n := by
  rw [← Chebyshev.theta_eq_sum_primesLE_log]
  apply (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
  push_cast;linarith only [Real.log_two_lt_d9]

theorem factorial_factors (n : ℕ) : n.factorial.primeFactors = n.primesLE := by
  ext p
  rw [Nat.mem_primeFactors,Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.dvd_factorial.mp h.2.1,h.1⟩,fun h =>
    ⟨h.2,h.2.dvd_factorial.mpr h.1,Nat.factorial_ne_zero _⟩⟩

theorem factorial_identity (n : ℕ) :
    Real.log n.factorial =
      ∑ p ∈ n.primesLE, (n.factorial.factorization p:ℝ)*Real.log p := by
  rw [← factorial_factors]
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero n)]
  rw [Nat.cast_prod,Real.log_prod]
  · simp only [Nat.cast_pow,Real.log_pow]
  · exact fun p hp => Nat.cast_ne_zero.mpr
      (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)

theorem factorial_upper {n : ℕ} (_hn : 0 < n) :
    Real.log n.factorial ≤ (n:ℝ)*Real.log n := by
  have he : (n.factorial:ℝ) ≤ (n:ℝ)^n := by
    exact_mod_cast Nat.factorial_le_pow n
  exact (Real.log_le_log (by positivity) he).trans_eq (Real.log_pow _ _)

theorem factorial_lower {n : ℕ} (hn : 0 < n) :
    (n:ℝ)*Real.log n - n ≤ Real.log n.factorial := by
  have h1 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n from hn))
  have h2 : 0 ≤ Real.log (2*Real.pi) :=
    Real.log_nonneg (by linarith only [Real.pi_gt_three])
  exact le_trans (by linarith only [h1,h2]) (Stirling.le_log_factorial_stirling hn.ne')

theorem factor_log_lower (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (n.factorial.factorization p:ℝ) * Real.log p ≤ n*(Real.log p/((p:ℝ)-1)) := by
  have ht : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hu : n.factorial.factorization p * (p-1) ≤ n :=
    (Nat.le_div_iff_mul_le (by have := hp.one_lt;omega : 0 < p-1)).mp
      (Nat.factorization_factorial_le_div_pred hp n)
  have he := Nat.cast_le (α:=ℝ) |>.mpr hu
  rw [Nat.cast_mul,Nat.cast_sub hp.one_le,Nat.cast_one] at he
  rw [← mul_div_assoc,le_div_iff₀ (by linarith : 0 < (p:ℝ)-1),mul_right_comm]
  exact mul_le_mul_of_nonneg_right he (Real.log_nonneg ht.le)

theorem factor_log_upper (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (n:ℝ)*(Real.log p/(p:ℝ)) ≤ (n.factorial.factorization p:ℝ)*Real.log p + Real.log p := by
  have ht : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hf : n/p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (b:=Nat.log p n+2) (by omega)]
    have hh : 1 ∈ Ico 1 (Nat.log p n+2) := mem_Ico.mpr ⟨le_rfl,by omega⟩
    simpa using (single_le_sum (f:=fun i => n/p^i) (fun _ _ => Nat.zero_le _) hh)
  have hm : (n:ℝ)/p ≤ (n.factorial.factorization p:ℝ)+1 := by
    rw [div_le_iff₀ (by linarith : (0:ℝ)<p)]
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hp.pos).mp (Nat.lt_succ_of_le hf)).le
  have hx := mul_le_mul_of_nonneg_right hm (Real.log_nonneg ht.le)
  rw [div_mul_eq_mul_div] at hx
  rw [← mul_div_assoc]
  linarith only [hx]

theorem logPrime_lower {n : ℕ} (hn : 0 < n) : Real.log n-1 ≤ logPrimeSum n := by
  have h := factorial_lower hn
  rw [factorial_identity] at h
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<n)).mp
  rw [mul_sub,mul_one,logPrimeSum,mul_sum]
  exact h.trans (sum_le_sum fun _ hp => factor_log_lower n (Nat.prime_of_mem_primesLE hp))

theorem logPrime_upper {n : ℕ} (hn : 0 < n) : logPrimeSum n ≤ Real.log n+3.4 := by
  have h1 : (∑ p ∈ n.primesLE, Real.log p/(p:ℝ)) ≤ Real.log n+1.4 := by
    apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<n)).mp
    rw [mul_sum]
    apply (sum_le_sum (fun _ hp => factor_log_upper n (Nat.prime_of_mem_primesLE hp))).trans
    rw [sum_add_distrib,← factorial_identity]
    linarith only [factorial_upper hn,cheby_upper n]
  have h2 := prime_correction (s:=n.primesLE) fun _ hp => Nat.prime_of_mem_primesLE hp
  have he (p : ℕ) (hp : p ∈ n.primesLE) :
      Real.log p / ((p:ℝ)-1) =
      Real.log p / p + Real.log p / ((p:ℝ)*((p:ℝ)-1)) := by
    have hp' : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
    have h0 : 0 < (p:ℝ) := by linarith
    have h3 : 0 < (p:ℝ)-1 := by linarith
    field_simp;ring
  rw [logPrimeSum,sum_congr rfl he,sum_add_distrib]
  linarith only [h1,h2]

end K3
end
