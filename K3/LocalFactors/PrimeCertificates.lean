import K3.LocalFactors.LocalLaw
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Eval

/-! # The finite normalizing product and the prime factor tests -/

section
/-! Certificates for primes up to the fixed modulus cutoff. A
coprimality test with a single factorial suffices above 223. -/
open Finset
namespace K3.Seed

def smallPrime (n : ℕ) := 2 ≤ n && n.gcd (min 223 (n-1)).factorial == 1

theorem smallPrime_iff {n : ℕ} (hn : n ≤ 50000) : smallPrime n = true ↔ n.Prime := by
  simp only [smallPrime,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  constructor
  · rintro ⟨hn',hg⟩
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨hn',?_⟩
    intro m hm hmn hdiv
    have hr := Nat.le_sqrt.mp hmn
    have h1 : m ≤ 223 := by nlinarith
    have h2 : m ≤ n-1 := by
      have : m < n := by nlinarith
      omega
    have he := Nat.dvd_gcd hdiv (Nat.dvd_factorial (by omega : 0 < m) (le_min h1 h2))
    rw [hg] at he
    have := Nat.eq_one_of_dvd_one he
    omega
  · intro h
    exact ⟨h.two_le,(h.coprime_factorial_of_lt ((min_le_right _ _).trans_lt
      (by have := h.two_le;omega))).gcd_eq_one⟩

theorem squarefree_primorial (m : ℕ) : Squarefree (primorialOdd m) := by
  unfold primorialOdd
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro i hi j hj hn
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (mem_filter.mp hi).2 (mem_filter.mp hj).2).mpr hn)
  · exact fun i hi => (mem_filter.mp hi).2.squarefree

end K3.Seed
end

section
/-! A prime together with an order and the prime factors of that
order. Repetitions in the factorization do not affect the test. -/
namespace K3.Seed

abbrev Entry := ℕ × ℕ × List ℕ

def exactPower (p k : ℕ) := (2^k:ℕ) % p == 1 % p

def correct (e : Entry) :=
  let (p,k,qs) := e
  3 ≤ p && p ≤ 50000 && smallPrime p && 0 < k && qs.prod == k &&
  exactPower p k && qs.all (fun q => q ≤ 50000 && smallPrime q && !exactPower p (k/q))

theorem exactPower_eq (p k : ℕ) : exactPower p k = true ↔ period p ∣ k := by
  rw [exactPower,beq_iff_eq]
  change 2^k ≡ 1 [MOD p] ↔ _
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
    period,orderOf_dvd_iff_pow_eq_one]

theorem prime_factor {q : ℕ} (hq : q.Prime) (l : List ℕ)
    (h : ∀ r ∈ l, r.Prime) (hd : q ∣ l.prod) : q ∈ l := by
  induction l with
  | nil =>
    rw [List.prod_nil] at hd
    exact False.elim (hq.not_dvd_one hd)
  | cons a l ih =>
    rw [List.prod_cons,hq.dvd_mul] at hd
    rcases hd with ha|hl
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq
        (h a List.mem_cons_self)).mp ha))
    · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => h r (List.mem_cons_of_mem _ hr)) hl))

theorem correct_spec (e : Entry) (hc : correct e = true) :
    e.1.Prime ∧ Odd e.1 ∧ period e.1 = e.2.1 := by
  obtain ⟨p,k,qs⟩ := e
  simp only [correct,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    List.all_eq_true,exactPower_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hp,hu⟩,hp'⟩,hk⟩,he⟩,hd⟩,hf⟩ := hc
  have h := (smallPrime_iff hu).mp hp'
  refine ⟨h,h.odd_of_ne_two (by dsimp;omega),?_⟩
  change period p = k
  obtain ⟨d,hd'⟩ := hd
  by_cases h1 : d=1
  · simpa [h1] using hd'.symm
  obtain ⟨q,hq,hq'⟩ := Nat.exists_prime_and_dvd h1
  have hm : q ∈ qs := prime_factor hq qs (fun r hr =>
    (smallPrime_iff (hf r hr).1.1).mp (hf r hr).1.2) (by
      rw [he,hd'];exact dvd_mul_of_dvd_right hq' _)
  have hh : period p ∣ k/q := Nat.dvd_div_of_mul_dvd (by
    rw [hd',mul_comm q];exact mul_dvd_mul_left _ hq')
  have ha := (exactPower_eq p _).mpr hh
  have hb := (hf q hm).2
  simp [ha] at hb

end K3.Seed
end

section
/-! The exact normalization needed for the initial reciprocal. -/
open Finset
namespace K3.Seed

def factor (d j : ℕ) := if 2 ≤ j && smallPrime (j+1) then j+1-d else 1

def segment (d a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => segment d a n * factor d (a+n)

def product (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => product d n * segment d (250*n) 250

theorem segment_eq (d a n : ℕ) :
    segment d a n = ∏ j ∈ range n, factor d (a+j) := by
  induction n with
  | zero => simp [segment]
  | succ n ih => rw [segment,ih,prod_range_succ]

theorem product_eq (d n : ℕ) :
    product d n = ∏ j ∈ range (250*n), factor d j := by
  induction n with
  | zero => simp [product]
  | succ n ih =>
    rw [product,Nat.mul_succ,prod_range_add,ih,segment_eq]

theorem products {n : ℕ} (hn : n ≤ 50000) :
    (∏ j ∈ range n, factor 0 j) = primorialOdd n ∧
    (∏ j ∈ range n, factor 1 j) = (primorialOdd n).totient := by
  induction n with
  | zero => simp [primorialOdd]
  | succ n ih =>
    obtain ⟨h0,h1⟩ := ih (by omega)
    rw [prod_range_succ,prod_range_succ,h0,h1]
    by_cases he : 2 ≤ n
    · rw [primorial_next n he]
      simp only [factor,Bool.and_eq_true,decide_eq_true_eq,he,true_and,smallPrime_iff hn]
      by_cases hp : (n+1).Prime
      · simp only [hp,ite_true,Nat.sub_zero,Nat.totient_mul (new_coprime n hp),
          Nat.totient_prime hp]
        simp
      · simp [hp]
    · have h : n+1 < 3 := by omega
      have hh : n < 3 := by omega
      simp [factor,he,primorialOdd,Icc_eq_empty_of_lt h,Icc_eq_empty_of_lt hh]

theorem exact_base :
    product 0 200 = base ∧ product 1 200 = base.totient := by
  rw [product_eq,product_eq]
  exact products (by decide)

end K3.Seed
end

section
/-! The interpreter supplies a proposed integer. Its equality with
the finite product and the inequality are checked in the kernel. -/
namespace K3.Seed

def baseValue : ℕ := eval% product 0 200

set_option maxRecDepth 8192
set_option maxHeartbeats 25000000

theorem value_exact : baseValue = product 0 200 := by decide +kernel

theorem normalization_check : 9639 * product 1 200 ≤ 1000 * baseValue := by decide +kernel

theorem kappa_lower : 9.639 ≤ kappa base := by
  have h := normalization_check
  rw [exact_base.2,value_exact,exact_base.1] at h
  have h' : 9639*(base.totient:ℝ) ≤ 1000*(base:ℝ) := by exact_mod_cast h
  have hp : 0 < base.totient := Nat.totient_pos.mpr base_pos
  rw [kappa,le_div_iff₀ (by positivity)]
  linarith only [h']

end K3.Seed
end
