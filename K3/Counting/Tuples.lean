import Statement
import K3.Counting.UpperBound

/-! # Ordered tuples and the convolution count

The bijection pairs the first two powers with the two primes.
It applies once the lower endpoint of the prime interval exceeds 2. -/

noncomputable section
namespace Paper

/-- The two prime orders and the six exponent orders in §1. -/
def orders (p q i j k : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
  ({(p,q), (q,p)} : Finset (ℕ × ℕ)) ×ˢ
    ({(i,j,k), (i,k,j), (j,i,k), (j,k,i), (k,i,j), (k,j,i)} : Finset (ℕ × ℕ × ℕ))

/-- Restoring both orders gives twelve different ordered representations. -/
theorem twelve_orders {N p q i j k : ℕ} (h : Represents N (p,q,i,j,k)) :
    (orders p q i j k).card = 12 ∧
      ∀ v ∈ orders p q i j k, Represents N (v.1.1, v.1.2, v.2) := by
  obtain ⟨hp,hq,op,oq,e,lp,lq,hi,hj,hk,ij,ik,jk,hs⟩ := h
  constructor
  · rw [orders, Finset.card_product]
    simp [Finset.card_insert_of_notMem, e, e.symm, ij, ik, jk, ij.symm, ik.symm, jk.symm]
  · rintro ⟨a,b⟩ hv
    simp only [orders, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with ⟨rfl | rfl, rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
      simp only [Represents, hp, hq, op, oq, lp, lq, hi, hj, hk, true_and] <;> omega

/-- The floor condition is equivalent to the upper bound on the power in the abstract. -/
theorem allowed_iff {N i : ℕ} (hn : 1 < N) :
    Allowed N i ↔ 1 ≤ i ∧ (2 : ℝ)^i ≤ (N : ℝ) / (Real.log N)^20 := by
  symm
  have hlog := Real.log_pos (show (1 : ℝ) < N by exact_mod_cast hn)
  refine and_congr_right fun hi => ?_
  have hi' : i ≠ 0 := Nat.ne_of_gt hi
  rw [L, Nat.le_floor_iff' hi', le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)),
    ← Real.log_pow, Real.log_le_log_iff (by positivity) (by positivity)]

/-- The internal convolution pairs each of the first two powers with a prime. -/
def reindex {N : ℕ} (h : 2 < (N : ℝ) / (Real.log N)^10) :
    {x // Represents N x} ≃ ↥(K3.distinctSet N (K3.length N)) where
  toFun := by
    rintro ⟨⟨p, q, i, j, k⟩, hx⟩
    obtain ⟨hp, hq, _, _, e, ⟨pl, pu⟩, ⟨ql, qu⟩, hi, hj, hk, ij, ik, jk, hs⟩ := hx
    exact ⟨(((p, i), (q, j)), k), (K3.distinct_mem N p q i j k).mpr
      ⟨⟨⟨hp, pu, pl⟩, ⟨hq, qu, ql⟩, hi, hj,
        hk, hs⟩, e, ij, ik, jk⟩⟩
  invFun := by
    rintro ⟨⟨⟨⟨p, i⟩, ⟨q, j⟩⟩, k⟩, hx⟩
    obtain ⟨⟨⟨hp, pu, pl⟩, ⟨hq, qu, ql⟩, hi, hj, hk, hs⟩, e, ij, ik, jk⟩ :=
      (K3.distinct_mem N p q i j k).mp hx
    have p2 : 2 < p := by exact_mod_cast h.trans pl
    have q2 : 2 < q := by exact_mod_cast h.trans ql
    exact ⟨(p, q, i, j, k), hp, hq, hp.odd_of_ne_two p2.ne', hq.odd_of_ne_two q2.ne',
      e, ⟨pl, pu⟩, ⟨ql, qu⟩, hi, hj,
      hk, ij, ik, jk, hs⟩
  left_inv := by rintro ⟨⟨p, q, i, j, k⟩, hx⟩; rfl
  right_inv := by rintro ⟨⟨⟨⟨p, i⟩, ⟨q, j⟩⟩, k⟩, hx⟩; rfl

/-- Count is a finite cardinal for every N, independently of the
asymptotic lower bound on the primes used by the reindexing map. -/
theorem finite_representations (N : ℕ) : Finite {x // Represents N x} := by
  let place : {x // Represents N x} →
      Fin (N+1) × Fin (N+1) × Fin (L N+1) × Fin (L N+1) × Fin (L N+1) := by
    rintro ⟨⟨p,q,i,j,k⟩,hx⟩
    obtain ⟨_,_,_,_,_,hp,hq,hi,hj,hk,_⟩ := hx
    exact (⟨p,Nat.lt_succ_of_le hp.2⟩, ⟨q,Nat.lt_succ_of_le hq.2⟩,
      ⟨i,Nat.lt_succ_of_le hi.2⟩, ⟨j,Nat.lt_succ_of_le hj.2⟩, ⟨k,Nat.lt_succ_of_le hk.2⟩)
  apply Finite.of_injective place
  rintro ⟨⟨p,q,i,j,k⟩,hx⟩ ⟨⟨p',q',i',j',k'⟩,hy⟩ e
  apply Subtype.ext
  simpa only [place,Prod.mk.injEq,Fin.mk.injEq] using e

theorem count_eq : ∀ᶠ N : ℕ in Filter.atTop, Count N = K3.rStar N := by
  filter_upwards [K3.large_prime_cut] with N h
  exact (Nat.card_congr (reindex h)).trans
    (Nat.card_eq_fintype_card.trans (Fintype.card_coe _))

/-- Use the same bijection and a common threshold for both estimates. -/
theorem of_estimates (lower : K3.TheoremOne) (growth : K3.OrderOfMagnitude) :
    Bounds := by
  obtain ⟨m, hm⟩ := lower
  obtain ⟨C, hC, hg⟩ := growth
  obtain ⟨t, ht⟩ := Filter.eventually_atTop.mp (count_eq.and hg)
  refine ⟨C, hC, max 1 (max m t), lt_of_lt_of_le Nat.one_pos (le_max_left ..),
    fun N hn he => ?_⟩
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp (max_le_iff.mp hn).2
  obtain ⟨eq, bounds⟩ := ht N h₂
  rw [eq, show (1 / 10^6 : ℝ) = 0.000001 by norm_num]
  exact ⟨hm N h₁ he, bounds he⟩

end Paper
end
