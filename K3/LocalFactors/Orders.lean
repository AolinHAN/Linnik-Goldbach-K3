import K3.FactorialWeights
import K3.LocalFactors.OrderTest
import K3.LocalFactors.PrimeCertificates

/-! # The tail of the sum over multiplicative orders -/

/-! Pointwise bound for the normalizing product above the finite
cutoff. It is propagated from a single finite inequality and the
factorial estimates. No explicit Mertens theorem is needed. -/
noncomputable section
open Finset
namespace K3

theorem logPrime_next (n : ℕ) : logPrimeSum (n+1) = logPrimeSum n +
    if (n+1).Prime then Real.log (↑(n+1:ℕ):ℝ) / ((↑(n+1:ℕ):ℝ)-1) else 0 := by
  have he : (n+1).primesLE = if (n+1).Prime then insert (n+1) n.primesLE else n.primesLE := by
    split
    · next h =>
        ext j;rw [Nat.mem_primesLE,mem_insert,Nat.mem_primesLE]
        constructor
        · rintro ⟨hj,hp⟩
          exact or_iff_not_imp_left.mpr fun he => ⟨by omega,hp⟩
        · rintro (rfl|⟨h1,h2⟩)
          · exact ⟨le_rfl,h⟩
          · exact ⟨by omega,h2⟩
    · next h =>
        ext j;rw [Nat.mem_primesLE,Nat.mem_primesLE]
        exact ⟨fun hv => ⟨by have : j ≠ n+1 := fun he => h (he ▸ hv.2);omega,hv.2⟩,
          fun hv => ⟨hv.1.trans (Nat.le_succ _),hv.2⟩⟩
  rw [logPrimeSum,logPrimeSum,he]
  split
  · rw [sum_insert (by simp [Nat.mem_primesLE]),add_comm]
  · rw [add_zero]

theorem product_step {n : ℕ} (h : 2 ≤ n) (hp : (n+1).Prime) :
    kappa (primorialOdd (n+1)) =
      kappa (primorialOdd n) + kappa (primorialOdd n) / ((↑(n+1:ℕ):ℝ)-1) := by
  rw [primorial_next n h,ite_eq_left hp,kappa_mul (new_coprime _ hp),kappa_prime hp]
  have hm : (1:ℝ) < (↑(n+1:ℕ):ℝ) := by exact_mod_cast hp.one_lt
  have hu : 0 < (↑(n+1:ℕ):ℝ)-1 := by linarith
  field_simp
  ring

theorem product_anchor {Y : ℕ} (hY : 2 ≤ Y) (hl : 17.32 ≤ Real.log Y)
    (hb : kappa (primorialOdd Y) ≤ 15.5) :
    ∀ n ≥ Y, kappa (primorialOdd n) ≤ 1.2*(logPrimeSum n-3.4) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have hm := logPrime_lower (show 0<Y by omega)
    linarith only [hb,hl,hm]
  | succ n hn ih =>
    have ht : 2 ≤ n := hY.trans hn
    rw [logPrime_next]
    by_cases hp : (n+1).Prime
    · have h1 := logPrime_upper (show 0<n by omega)
      have h2 : Real.log n ≤ Real.log (↑(n+1:ℕ):ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)
      have h3 : (1:ℝ) < (↑(n+1:ℕ):ℝ) := by exact_mod_cast hp.one_lt
      have h4 : kappa (primorialOdd n) ≤ 1.2*Real.log (↑(n+1:ℕ):ℝ) := by
        linarith only [ih,h1,h2]
      rw [product_step ht hp,ite_eq_left hp]
      have he := div_le_div_of_nonneg_right h4 (sub_nonneg.mpr h3.le)
      rw [mul_div_assoc] at he
      linarith only [ih,he]
    · rw [primorial_next n ht,ite_eq_right hp,mul_one,ite_eq_right hp,add_zero]
      exact ih

theorem product_from_anchor {Y : ℕ} (hY : 2 ≤ Y) (hl : 17.32 ≤ Real.log Y)
    (hb : kappa (primorialOdd Y) ≤ 15.5) {n : ℕ} (hn : Y ≤ n) :
    kappa (primorialOdd n) ≤ 1.2*Real.log n := by
  have hx := product_anchor hY hl hb n hn
  linarith only [hx,logPrime_upper (show 0<n by omega)]

end K3
end

/-! Grouping odd primes by the order of two. For every k the
product of the primes in that group divides 2^k-1. -/
noncomputable section
open Finset
namespace K3

def oddPrimesLE (x : ℕ) := x.primesLE.filter (fun p => 2 < p)
def orderWeight (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then Real.log p / period p else 0
def orderMass (x : ℕ) := ∑ p ∈ Icc 1 x, orderWeight p

theorem oddPrimes_mem {p x : ℕ} :
    p ∈ oddPrimesLE x ↔ p ≤ x ∧ p.Prime ∧ 2 < p := by
  rw [oddPrimesLE,mem_filter,Nat.mem_primesLE,and_assoc]

theorem odd_prime_period {p : ℕ} (hp : p.Prime) : Orders.ord p = period p := by
  rw [Orders.ord,ite_eq_right hp.ne_one];rfl

theorem orderWeight_nonneg (p : ℕ) : 0 ≤ orderWeight p := by
  rw [orderWeight]
  split
  · next h =>
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast h.1.one_le)) (Nat.cast_nonneg _)
  · exact le_rfl

theorem orderMass_eq (x : ℕ) :
    orderMass x = ∑ p ∈ oddPrimesLE x, Real.log p / period p := by
  have he : (Icc 1 x).filter (fun p => p.Prime ∧ 2<p) = oddPrimesLE x := by
    ext p;rw [mem_filter,mem_Icc,oddPrimes_mem]
    constructor
    · exact fun h => ⟨h.1.2,h.2⟩
    · exact fun h => ⟨⟨h.2.1.one_le,h.1⟩,h.2⟩
  simp only [orderMass,orderWeight,← sum_filter,he]

theorem fixed_order_log (x : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (∑ p ∈ (oddPrimesLE x).filter (fun p => period p = k), Real.log p) ≤
      (k:ℝ)*Real.log 2 := by
  have h1 : 1 < (2:ℕ)^k := one_lt_pow₀ (by decide) (by omega)
  have h2 : 2^k-1 ≠ (0:ℕ) := by omega
  have hs : (oddPrimesLE x).filter (fun p => period p=k) ⊆ (2^k-1:ℕ).primeFactors := by
    intro p hp
    obtain ⟨hv,he⟩ := mem_filter.mp hp
    have hq := (oddPrimes_mem.mp hv).2.1
    exact Nat.mem_primeFactors.mpr ⟨hq,Orders.ord_dvd_iff.mp
      (by rw [odd_prime_period hq,he]),h2⟩
  refine (Orders.log_prime_product_le h2 hs).trans ?_
  have ht := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h2 :
    0 < (↑(2^k-1:ℕ):ℝ)) (Nat.cast_le.mpr (Nat.sub_le (2^k) 1))
  rwa [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at ht

theorem triangular_weight (a : ℝ) (K : ℕ) :
    (∑ k ∈ Icc 1 K, (a-(k:ℝ))) ≤ a^2/2 := by
  have hh : ∑ k ∈ Icc 1 K, (k:ℝ) = (K:ℝ)*(K+1)/2 := by
    have h := Nat.cast_inj (R:=ℝ) |>.mpr (sum_range_id_mul_two (K+1))
    rw [Nat.add_sub_cancel, Nat.cast_mul,Nat.cast_sum,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      Nat.cast_ofNat,show range (K+1)=Icc 0 K by ext;simp,
      ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _),show Ioc 0 K=Icc 1 K by ext;simp;omega,
      Nat.cast_zero,zero_add] at h
    linarith only [h]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,hh]
  nlinarith only [sq_nonneg (a-K),Nat.cast_nonneg (α:=ℝ) K]

theorem order_column (a : ℝ) (x : ℕ) {k : ℕ} (hk : k ∈ Icc 1 ⌊a⌋₊) :
    (∑ p ∈ oddPrimesLE x,
        if period p=k then ((a-k)/k)*Real.log p else 0) ≤ (a-k)*Real.log 2 := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hk
  have h3 : (k:ℝ) ≤ a := (Nat.le_floor_iff (by
    have ht := Nat.floor_pos.mp (h1.trans h2)
    linarith)).mp h2
  have h4 : 0 < (k:ℝ) := by positivity
  rw [← sum_filter,← mul_sum]
  apply (mul_le_mul_of_nonneg_left (fixed_order_log x h1)
    (div_nonneg (sub_nonneg.mpr h3) h4.le)).trans_eq
  rw [← mul_assoc,div_mul_cancel₀ _ h4.ne']

theorem order_row (a : ℝ) {x p : ℕ} (hp : p ∈ oddPrimesLE x) :
    a*(Real.log p/period p) ≤ Real.log p +
      ∑ k ∈ Icc 1 ⌊a⌋₊, if period p=k then ((a-k)/k)*Real.log p else 0 := by
  obtain ⟨_,h1,h2⟩ := oddPrimes_mem.mp hp
  have h3 : 0 < period p := by
    rw [← odd_prime_period h1]
    exact Orders.ord_pos (h1.odd_of_ne_two (by omega))
  have h4 : 0 < (period p:ℝ) := by exact_mod_cast h3
  rw [sum_ite_eq]
  split
  · apply le_of_eq;field_simp;ring
  · next h =>
    have hm : a ≤ (period p:ℝ) := le_of_not_gt
      (fun ht => h (mem_Icc.mpr ⟨h3,Nat.le_floor ht.le⟩))
    rw [add_zero]
    apply (mul_le_mul_of_nonneg_right hm (div_nonneg
      (Real.log_nonneg (by exact_mod_cast h1.one_le)) h4.le)).trans_eq
    rw [mul_div_cancel₀ _ h4.ne']

end K3
end

/-! A square-root bound for the logarithmically weighted order sum
and a discrete partial summation. This argument uses finite prefixes
only. In particular it proves the bound uniformly in the far endpoint. -/
noncomputable section
open Finset
namespace K3

theorem order_bound_aux (a : ℝ) (x : ℕ) :
    a * orderMass x ≤ 1.4*x + a^2/2 * Real.log 2 := by
  have h1 : (∑ p ∈ oddPrimesLE x, Real.log p) ≤ 1.4*x := by
    refine le_trans ?_ (cheby_upper x)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ h _ => Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE h).one_le))
  rw [orderMass_eq,mul_sum]
  apply (sum_le_sum (fun _ hp => order_row a hp)).trans
  rw [sum_add_distrib,sum_comm (s:=oddPrimesLE x) (t:=Icc 1 ⌊a⌋₊)]
  apply add_le_add h1
  apply (sum_le_sum fun _ hk => order_column a x hk).trans
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (triangular_weight _ _) (Real.log_nonneg (by norm_num))

theorem order_bound_sqrt {x : ℕ} (hx : 0 < x) :
    orderMass x ≤ 1.4*Real.sqrt x := by
  have h := order_bound_aux (2*Real.sqrt x) x
  have he := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) x)
  have ht := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 0.7 by
    linarith only [Real.log_two_lt_d9]) (Nat.cast_nonneg (α:=ℝ) x)
  rw [mul_pow,he] at h
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * Real.sqrt x)).mp
  linarith only [ht,h,he]

theorem sqrt_difference {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.sqrt x * (1/x-1/y) ≤ 2*(1/Real.sqrt x - 1/Real.sqrt y) := by
  have h (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      a * (1/a^2 - 1/b^2) ≤ 2*(1/a-1/b) := by
    field_simp
    nlinarith only [sq_nonneg (b-a)]
  have ht := h (Real.sqrt x) (Real.sqrt y) (by positivity) (by positivity)
  rwa [Real.sq_sqrt hx.le,Real.sq_sqrt hy.le] at ht

theorem orderWeight_step {n : ℕ} (hn : 0 < n) :
    orderMass n / n - orderMass n / (↑(n+1:ℕ):ℝ) ≤
      2.8*(1/Real.sqrt n-1/Real.sqrt (↑(n+1:ℕ):ℝ)) := by
  have hp : (0:ℝ) < n := by positivity
  have hq : (n:ℝ) ≤ (↑(n+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ n
  have h := mul_le_mul_of_nonneg_right (order_bound_sqrt hn)
    (sub_nonneg.mpr (one_div_le_one_div_of_le hp hq))
  have h' := sqrt_difference hp (hp.trans_le hq)
  simp only [div_eq_mul_inv,one_mul] at h h' ⊢
  linarith only [h,h']

theorem weighted_order {Y N : ℕ} (hy : 0 < Y) (hN : Y ≤ N) :
    ∑ p ∈ Ioc Y N, orderWeight p / p ≤ 2.8/Real.sqrt Y := by
  have hu : (∑ p ∈ Ioc Y N, orderWeight p / p) - orderMass N / N ≤
      2.8*(1/Real.sqrt Y - 1/Real.sqrt N) := by
    induction N, hN using Nat.le_induction with
    | base =>
      have hn : 0 ≤ orderMass Y := sum_nonneg fun p _ => orderWeight_nonneg p
      simp [div_nonneg hn (Nat.cast_nonneg (α:=ℝ) Y)]
    | succ n hn ih =>
      have ht := orderWeight_step (hy.trans_le hn)
      have he : orderMass (n+1) = orderMass n + orderWeight (n+1) := by
        rw [orderMass,orderMass,sum_Icc_succ_top (by omega)]
      rw [he,sum_Ioc_succ_top hn,add_div]
      linarith only [ht,ih]
  have hn := hy.trans_le hN
  have hh := div_le_div_of_nonneg_right (order_bound_sqrt hn) (Nat.cast_nonneg (α:=ℝ) N)
  have hs : 1.4*Real.sqrt N / (N:ℝ) = 1.4/Real.sqrt N := by
    rw [div_eq_div_iff (by positivity) (by positivity),mul_assoc,← sq,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [hs] at hh
  have ht : 0 ≤ 1 / Real.sqrt N := by positivity
  simp only [div_eq_mul_inv,one_mul] at ht hu hh ⊢
  linarith only [hu,hh,ht]

end K3
end

section
/-! The bit in position j represents a+j. A struck bit must
have a proper divisor, irrespective of how the list was generated. -/
namespace K3.Tail

def comb (q n : ℕ) := (2^(q*n)-1)/(2^q-1)

theorem comb_step {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    comb q (n+1) = 1+2^q * comb q n := by
  have ht := Nat.one_lt_two_pow (n:=q) (by omega)
  have he : comb q n * (2^q-1) = 2^(q*n)-1 :=
    Nat.div_mul_cancel (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right q n))
  rw [comb]
  apply Nat.div_eq_of_eq_mul_left (by omega)
  rw [add_mul,one_mul,mul_assoc,he,Nat.mul_succ,pow_add,Nat.mul_sub,mul_one,
    mul_comm (2^q) (2^(q*n))]
  have := Nat.le_mul_of_pos_left (2^q) (show 0 < (2:ℕ)^(q*n) by positivity)
  omega

theorem comb_bit {q n j : ℕ} (hq : 2 ≤ q) (h : (comb q n).testBit j = true) :
    q ∣ j := by
  induction n generalizing j with
  | zero => simp [comb] at h
  | succ n ih =>
    have he := Nat.one_lt_two_pow (n:=q) (by omega)
    rw [comb_step hq] at h
    rcases lt_or_ge j q with h1|h1
    · have hh := Nat.testBit_mod_two_pow (1+2^q*comb q n) q j
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt he,h,decide_eq_true h1] at hh
      by_cases hz : j = 0
      · rw [hz];exact dvd_zero _
      · rw [Nat.testBit_eq_false_of_lt (Nat.one_lt_two_pow hz)] at hh
        contradiction
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [add_comm q k,Nat.testBit_add,Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt he,zero_add] at h
      exact dvd_add (dvd_refl _) (ih h)

theorem mark_bit {a j q : ℕ} (hq : 2 ≤ q) (h : (mark a q).testBit j = true) :
    q ∣ a+j := by
  rw [mark,Nat.testBit_shiftRight] at h
  have ht : q ∣ a%q+j := comb_bit hq (n:=length/q+2) h
  rwa [Nat.dvd_iff_mod_eq_zero,Nat.mod_add_mod,← Nat.dvd_iff_mod_eq_zero] at ht

theorem struck_prime {a j : ℕ} (ha : 5800 < a) (hp : (a+j).Prime) (s : List ℕ) :
    (struck a s).testBit j = false := by
  induction s with
  | nil => simp [struck]
  | cons q qs ih =>
    rw [struck]
    split
    · next h =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      have hf : (mark a q).testBit j = false := by
        apply Bool.eq_false_iff.mpr
        intro hm
        rcases (Nat.dvd_prime hp).mp (mark_bit h.1 hm) with he|he <;> omega
      rw [Nat.testBit_or,hf,ih];rfl
    · exact ih

theorem found_entry {a j : ℕ} {l : List Record} (h : (found a l).testBit j = true) :
    ∃ e ∈ l, e.1 = a+j := by
  induction l with
  | nil => simp [found] at h
  | cons e es ih =>
    rw [found] at h
    have h' : (found a es).testBit j = true ∨ (a ≤ e.1 ∧ e.1-a=j) := by
      split at h
      · next he =>
        rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
        exact h.symm.imp_right (fun h0 => ⟨he,h0⟩)
      · exact Or.inl h
    rcases h' with he|he
    · obtain ⟨r,hr,hr'⟩ := ih he
      exact ⟨r,List.mem_cons_of_mem _ hr,hr'⟩
    · exact ⟨e,List.mem_cons_self,by omega⟩

theorem cover_bit {x y n j : ℕ} (h : x.testBit j = false)
    (he : (x ||| y)%2^n = 2^n-1) (hj : j < n) : y.testBit j = true := by
  have hh := congrArg (fun a : ℕ => a.testBit j) he
  rw [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,
    Nat.testBit_or,h,decide_eq_true hj] at hh
  simpa using hh

theorem coverage {a p : ℕ} {l : List Record} (ha : 5800 < a)
    (h : cover a l = true) (hp : p.Prime) (hl : a ≤ p) (hu : p < a + length) :
    ∃ e ∈ l, e.1 = p := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hl
  exact found_entry (cover_bit (struck_prime ha hp divisors) (n:=length)
    (beq_iff_eq.mp h) (by omega))

end K3.Tail
end

section
/-! Soundness of the order test. The check of primality is used
for factors of candidate orders, even if a factor is itself large. -/
namespace K3.Tail

set_option maxRecDepth 32000 in
set_option maxHeartbeats 15000000 in
theorem fixed_value : fixed = Nat.factorial 5800 := by decide +kernel

theorem prime_of_test {n : ℕ} (hn : n ≤ 33610000) (h : primeTest n = true) :
    n.Prime := by
  by_cases hs : 50000 < n
  · rw [primeTest,Bool.and_eq_true,decide_eq_true_eq,ite_eq_left hs,beq_iff_eq,
      fixed_value] at h
    refine Nat.prime_def_le_sqrt.mpr ⟨h.1,?_⟩
    intro r hr hl hd
    have := Nat.le_sqrt.mp hl
    have h1 : r ≤ 5800 := by nlinarith
    have he := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega : 0 < r) h1)
    rw [h.2] at he
    have := Nat.eq_one_of_dvd_one he
    omega
  · apply (Seed.smallPrime_iff (Nat.le_of_not_gt hs)).mp
    rwa [primeTest,ite_eq_right hs] at h

set_option exponentiation.threshold 1024 in
theorem power_eq (p k : ℕ) : orderPower p k = 2^k % p := by
  have he : k/1024*1024 + k%1024 = k := by omega
  rw [orderPower,← Nat.pow_mod,Nat.mod_mul_mod,← pow_mul,← pow_add,he]

theorem period_test {p k : ℕ} (hp : 50000 < p) :
    orderPower p k = 1 ↔ period p ∣ k := by
  rw [← Seed.exactPower_eq,Seed.exactPower,beq_iff_eq,power_eq,
    Nat.mod_eq_of_lt (by omega : 1 < p)]

theorem checked_order (e : Record) (h : checkOrder e = true) :
    50000 < e.1 ∧ 0 < e.2.prod ∧ period e.1 = e.2.prod := by
  obtain ⟨p,qs⟩ := e
  simp only [checkOrder,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,
    bne_iff_ne] at h
  obtain ⟨⟨⟨hp,hk⟩,he⟩,hf⟩ := h
  refine ⟨hp,hk,?_⟩
  change period p = qs.prod
  obtain ⟨d,hd⟩ := (period_test hp).mp he
  by_cases h1 : d=1
  · simpa [h1] using hd.symm
  obtain ⟨q,hq,hq'⟩ := Nat.exists_prime_and_dvd h1
  have hm : q ∈ qs := Seed.prime_factor hq qs (fun r hr =>
    prime_of_test (hf r hr).1.1 (hf r hr).1.2) (by rw [hd];exact dvd_mul_of_dvd_right hq' _)
  have hh : period p ∣ qs.prod/q := Nat.dvd_div_of_mul_dvd (by
    rw [hd,mul_comm q];exact mul_dvd_mul_left _ hq')
  exact False.elim ((hf q hm).2 ((period_test hp).mpr hh))

end K3.Tail
end

/-! Bounds on an arbitrary subinterval of a certified block.
Extra entries and repeated entries can only increase the bill. -/
noncomputable section
open Finset
namespace K3.Tail

def Covered (s : Finset ℕ) (l : List Record) := ∀ p ∈ s, ∃ e ∈ l, e.1=p

def rate (p : ℕ) := (p:ℝ)/(p-1:ℝ)

variable {s : Finset ℕ} {l : List Record} {p K a b : ℕ}

theorem reduce {e : Record} (h : Covered s (e::l)) : Covered (s.erase e.1) l := by
  intro p hp
  obtain ⟨hn,hs⟩ := mem_erase.mp hp
  obtain ⟨r,hr,he⟩ := h p hs
  rcases List.mem_cons.mp hr with rfl|hr
  · exact False.elim (hn he.symm)
  · exact ⟨r,hr,he⟩

theorem empty_of_cover (h : Covered s []) : s = ∅ := by
  apply eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨e,he,_⟩ := h p hp
  simp at he

theorem rounded (n d : ℕ) (hd : 0 < d) : (n:ℝ)/d ≤ roundUp n d := by
  have h := Nat.mod_lt (n+(d-1)) hd
  have he := Nat.div_add_mod (n+(d-1)) d
  have ht : n ≤ d*((n+(d-1))/d) := by omega
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast ht

theorem rate_bound {X : ℝ} (hx : X ≤ K) (hp : 50000 < p) :
    X*rate p ≤ update K p := by
  have hp' : (1:ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have h1 := rounded K (p-1) (by omega)
  rw [Nat.cast_sub (by omega),Nat.cast_one] at h1
  have he : (K:ℝ)*rate p = K+K/((p:ℝ)-1) := by
    unfold rate
    have : (p:ℝ)-1 ≠ 0 := by linarith only [hp']
    field_simp
    ring
  apply (mul_le_mul_of_nonneg_right hx
    (div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hp'.le))).trans
  change (K:ℝ)*rate p ≤ update K p
  rw [he,update,Nat.cast_add]
  exact add_le_add le_rfl h1

theorem product_bound {X : ℝ} (hx : X ≤ K) (hc : Covered s l)
    (ht : l.all checkOrder = true) :
    X * ∏ p ∈ s, rate p ≤ advance l K := by
  induction l generalizing s X K with
  | nil => simpa [empty_of_cover hc,advance] using hx
  | cons e l ih =>
    rw [List.all_cons,Bool.and_eq_true] at ht
    have hr := reduce hc
    rw [advance]
    by_cases he : e.1 ∈ s
    · rw [← mul_prod_erase s rate he,← mul_assoc]
      exact ih (rate_bound hx (checked_order e ht.1).1) hr ht.2
    · rw [erase_eq_of_notMem he] at hr
      exact ih (hx.trans (Nat.cast_le.mpr (Nat.le_add_right K _))) hr ht.2

theorem fee_bound (h : (units:ℝ)*kappa (primorialOdd p) ≤ K) (hp : p.Prime)
    {e : Record} (he : e.1=p) (ht : checkOrder e = true) :
    (units:ℝ)*ordCost p ≤ roundUp K ((e.1-1)*e.2.prod) := by
  obtain ⟨hs,hk,ho⟩ := checked_order e ht
  rw [he] at hs ho
  have hl : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < p))
  have hr := rounded K ((e.1-1)*e.2.prod) (by rw [he];exact Nat.mul_pos (by omega) hk)
  rw [he,Nat.cast_mul,Nat.cast_sub hp.one_le,Nat.cast_one] at hr
  rw [ordCost,ite_eq_left hp,ho,← mul_div_assoc]
  rw [he]
  exact (div_le_div_of_nonneg_right h (by positivity)).trans hr

theorem sum_bound (hc : Covered s l) (ht : l.all checkOrder = true)
    (hs : ∀ p ∈ s, p.Prime ∧ (units:ℝ)*kappa (primorialOdd p) ≤ K) :
    (units:ℝ) * ∑ p ∈ s, ordCost p ≤ invoice K l := by
  rw [mul_sum]
  induction l generalizing s with
  | nil => simp [empty_of_cover hc,invoice]
  | cons e l ih =>
    rw [List.all_cons,Bool.and_eq_true] at ht
    have hr := ih (reduce hc) ht.2 (fun p hp => hs _ (mem_erase.mp hp).2)
    rw [invoice,Nat.cast_add]
    by_cases he : e.1 ∈ s
    · rw [← add_sum_erase s _ he]
      exact add_le_add (fee_bound (hs _ he).2 (hs _ he).1 rfl ht.1) hr
    · rw [erase_eq_of_notMem he] at hr
      exact hr.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))

end K3.Tail
end

/-! The two estimates propagated across adjacent blocks. -/
noncomputable section
open Finset
namespace K3.Tail

def blockPrimes (a b : ℕ) := (Ioc a b).filter Nat.Prime

theorem product_eq {a b : ℕ} (ha : 2 ≤ a) (hb : a ≤ b) :
    kappa (primorialOdd b) = kappa (primorialOdd a) * ∏ p ∈ blockPrimes a b, rate p := by
  unfold blockPrimes
  simp only [prod_filter]
  induction b, hb using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [prod_Ioc_succ_top hb,← mul_assoc,← ih,primorial_next b (ha.trans hb)]
    split
    · next h => rw [kappa_mul (new_coprime b h),kappa_prime h];rfl
    · simp

theorem cost_eq (a b : ℕ) :
    costSum a b = ∑ p ∈ blockPrimes a b, ordCost p := by
  symm
  apply sum_filter_of_ne
  intro p _ h
  by_contra hn
  exact h (by rw [ordCost,ite_eq_right hn])

theorem lo_step (i : ℕ) : lo i + length = lo (i+1) := by rw [lo,lo,Nat.mul_succ,add_assoc]

theorem lo_le (i : ℕ) : lo i ≤ lo (i+1) :=
  (Nat.le_add_right _ _).trans_eq (lo_step i)

theorem lo_min (i : ℕ) : 50000 ≤ lo i := Nat.le_add_right _ _

theorem enclosed {i p : ℕ} {l : List Record} (hv : cover (lo i+1) l = true)
    (hu : p ≤ lo (i+1)) : Covered (blockPrimes (lo i) p) l := by
  intro q hq
  obtain ⟨hm,ht⟩ := mem_filter.mp hq
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hm
  have := lo_min i
  apply coverage (by omega) hv ht h1
  rw [← lo_step] at hu
  omega

def Current (i : ℕ) :=
  (units:ℝ)*kappa (primorialOdd (lo i)) ≤ cap i ∧
  (units:ℝ)*costSum 50000 (lo i) ≤ cost i

theorem next_block {i : ℕ} (hi : Checked i) (h : Current i) : Current (i+1) := by
  obtain ⟨xs,ht⟩ := hi
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨ho,hc⟩,hk⟩,hs⟩ := ht
  have hp (p : ℕ) (hl : lo i ≤ p) (hu : p ≤ lo (i+1)) :
      (units:ℝ)*kappa (primorialOdd p) ≤ cap (i+1) := by
    rw [product_eq ((by norm_num : 2 ≤ 50000).trans (lo_min i)) hl,← mul_assoc]
    exact (product_bound h.1 (enclosed hc hu) ho).trans (Nat.cast_le.mpr hk)
  refine ⟨hp _ (lo_le i) le_rfl,?_⟩
  have hb : (units:ℝ)*costSum (lo i) (lo (i+1)) ≤ invoice (cap (i+1)) (data xs) := by
    rw [cost_eq]
    apply sum_bound (enclosed hc le_rfl) ho
    intro p hm
    obtain ⟨h1,h2⟩ := mem_filter.mp hm
    exact ⟨h2,hp p (mem_Ioc.mp h1).1.le (mem_Ioc.mp h1).2⟩
  have he : costSum 50000 (lo i) + costSum (lo i) (lo (i+1)) = costSum 50000 (lo (i+1)) :=
    sum_Ioc_consecutive _ (lo_min i) (lo_le i)
  rw [← he,mul_add]
  exact (add_le_add h.2 hb).trans (by exact_mod_cast hs)

theorem propagate {n : ℕ} (h₀ : Current 0) (h : Span 0 n) : Current n := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    exact next_block (h n (by omega) (by omega)) (ih fun i hi hl => h i hi (by omega))

end K3.Tail
end

section
/-! Exact first and last checkpoints. No estimate for a
Dirichlet series or a prime-counting function enters these bounds. -/
namespace K3.Tail

set_option maxRecDepth 8192
set_option maxHeartbeats 25000000

theorem start_check : 1000 * Seed.baseValue ≤ 9640 * Seed.product 1 200 := by decide +kernel

theorem start_cap : kappa base ≤ 9.64 := by
  have h := start_check
  rw [Seed.value_exact,Seed.exact_base.1,Seed.exact_base.2] at h
  have h' : 1000*(base:ℝ) ≤ 9640*(base.totient:ℝ) := by exact_mod_cast h
  have hp : 0 < base.totient := Nat.totient_pos.mpr base_pos
  rw [kappa,div_le_iff₀ (by positivity)]
  linarith only [h']

theorem begin_bound : Current 0 := by
  have h : cap 0 = 964000000000000 := by decide +kernel
  constructor
  · change (units:ℝ) * kappa base ≤ cap 0
    rw [h,units]
    push_cast
    linarith only [start_cap]
  · change (units:ℝ) * costSum 50000 50000 ≤ cost 0
    simp [costSum]

theorem final_cap : cap 2048 = 1543489318324016 := by decide +kernel
theorem final_cost : cost 2048 = 18212922994 := by decide +kernel

theorem end_bound (h : Span 0 2048) :
    kappa (primorialOdd (lo 2048)) ≤ 15.43489318324016 ∧
      costSum 50000 (lo 2048) ≤ 0.00018212922994 := by
  have ⟨h1,h2⟩ := propagate begin_bound h
  rw [units,final_cap] at h1
  rw [units,final_cost] at h2
  push_cast at h1 h2
  constructor
  · linarith only [h1]
  · linarith only [h2]

end K3.Tail
end

/-! From the finite prefix to all larger cutoffs. -/
noncomputable section
open Finset
namespace K3

def orderLimit : ℕ := Tail.lo 2048

theorem ordCost_nonneg (p : ℕ) : 0 ≤ ordCost p := by
  rw [ordCost]
  split
  · next hp =>
    have hh : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    exact div_nonneg (kappa_pos _).le (mul_nonneg (sub_nonneg.mpr hh.le) (Nat.cast_nonneg _))
  · exact le_rfl

theorem ordCost_le {Y p : ℕ} (hy : 1201 ≤ Y) (hl : 17.32 ≤ Real.log Y)
    (hb : kappa (primorialOdd Y) ≤ 15.5) (hp : Y < p) :
    ordCost p ≤ 1.201 * (orderWeight p / p) := by
  have ht : 2 < p := by omega
  by_cases h : p.Prime
  case neg => simp [ordCost,orderWeight,h]
  rw [ordCost,ite_eq_left h,orderWeight,ite_eq_left ⟨h,ht⟩]
  have hr := product_from_anchor (by omega : 2 ≤ Y) hl hb hp.le
  have he : (1201:ℝ) ≤ p := by exact_mod_cast hy.trans hp.le
  have hm : 0 < (p:ℝ)-1 := by linarith only [he]
  have hn : (0:ℝ) < p := by linarith only [he]
  have ho : 0 < period p := by
    rw [← odd_prime_period h]
    exact Orders.ord_pos (h.odd_of_ne_two (by omega))
  have hw := Real.log_nonneg (by linarith only [he] : (1:ℝ) ≤ p)
  have hs : 1.2*(p:ℝ) ≤ 1.201*((p:ℝ)-1) := by linarith only [he]
  apply (div_le_div_of_nonneg_right hr (by positivity : 0 ≤ ((p:ℝ)-1)*period p)).trans
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hs hw]

theorem order_analytic {Y N : ℕ} (hy : 1201 ≤ Y) (hl : 17.32 ≤ Real.log Y)
    (hb : kappa (primorialOdd Y) ≤ 15.5) (hn : Y ≤ N) :
    costSum Y N ≤ 1.201*(2.8/Real.sqrt Y) := by
  rw [costSum]
  refine (sum_le_sum (fun p hp => ordCost_le hy hl hb (mem_Ioc.mp hp).1)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (weighted_order (by omega) hn) (by norm_num)

theorem order_limit_large : 2^25 ≤ orderLimit := by decide +kernel

theorem order_limit_log : 17.32 ≤ Real.log orderLimit := by
  have h := Real.log_le_log (by positivity : (0:ℝ)<(↑(2^25:ℕ):ℝ)) (Nat.cast_le.mpr order_limit_large)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at h
  push_cast at h
  linarith only [Real.log_two_gt_d9,h]

theorem order_limit_sqrt : 5792 ≤ Real.sqrt orderLimit := by
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  norm_num
  exact_mod_cast (show 33547264 ≤ orderLimit by decide +kernel)

theorem order_from_blocks (h : Tail.Span 0 2048) : OrderBound 50000 := by
  have ⟨hprod,hcost⟩ := Tail.end_bound h
  have hf : costSum 50000 orderLimit ≤ 0.00018212922994 := hcost
  have hk : kappa (primorialOdd orderLimit) ≤ 15.5 := hprod.trans (by norm_num)
  intro N _
  have hy : 50000 ≤ orderLimit := by decide +kernel
  rcases le_total N orderLimit with hn|hn
  · have hs : Ioc 50000 N ⊆ Ioc 50000 orderLimit :=
      fun p hp => mem_Ioc.mpr ⟨(mem_Ioc.mp hp).1,(mem_Ioc.mp hp).2.trans hn⟩
    exact (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => ordCost_nonneg p)).trans
      (hf.trans (by norm_num))
  · have ht := order_analytic (by omega : 1201 ≤ orderLimit) order_limit_log hk hn
    have ht' : costSum orderLimit N ≤ 0.00059 := ht.trans
      ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
        (by norm_num : (0:ℝ)≤2.8) (by norm_num : (0:ℝ)<5792) order_limit_sqrt)
        (by norm_num : (0:ℝ)≤1.201)).trans (by norm_num))
    have he : costSum 50000 orderLimit + costSum orderLimit N = costSum 50000 N :=
      sum_Ioc_consecutive ordCost hy hn
    rw [← he]
    exact (add_le_add hf ht').trans (by norm_num)

end K3
end
