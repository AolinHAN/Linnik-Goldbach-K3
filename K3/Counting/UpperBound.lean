import K3.Counting.Distinct

/-! # The order of magnitude

After the third exponent is fixed, the remaining coefficient is
bounded by the same second moment for every translate. -/

noncomputable section
open Filter Finset
open scoped Classical
namespace K3

theorem ordered_upper (N L : ℕ) :
    orderedCount N L ≤ (∑ n ∈ range (N+1), C N L n ^ 2) * L := by
  have h : ∑ k ∈ range (N+1), powCount L k ≤ L := by
    unfold powCount
    rw [sum_card_fiberwise_eq_card_filter (Icc 1 L) (range (N+1)) (fun i => 2^i)]
    exact (card_filter_le _ _).trans (by rw [Nat.card_Icc,Nat.add_sub_cancel])
  change (∑ k ∈ range (N+1), conv (C N L) (C N L) (N-k) * powCount L k) ≤ _
  apply le_trans _ (Nat.mul_le_mul_left _ h)
  rw [mul_sum]
  refine sum_le_sum fun k _ => Nat.mul_le_mul_right _ ((conv_square_le _ _).trans ?_)
  exact sum_le_sum_of_subset (range_mono (Nat.succ_le_succ (Nat.sub_le _ _)))

theorem distinct_upper (N : ℕ) : (rStar N:ℝ) ≤ romanSum N * length N := by
  have h : rStar N ≤ orderedCount N (length N) := by
    rw [orderedCount_eq_card]
    exact card_filter_le _ _
  unfold romanSum
  exact_mod_cast h.trans (ordered_upper N (length N))

/-- The implicit constant is independent of the even integer N. -/
def OrderOfMagnitude : Prop :=
  ∃ A : ℝ, 0 < A ∧ EventuallyEven fun N =>
    (0.000001:ℝ) * N * Real.log N < (rStar N:ℝ) ∧
    (rStar N:ℝ) ≤ A * N * Real.log N

theorem order_of_bounds (hl : TheoremOne) (hu : RomanoffBound) : OrderOfMagnitude := by
  obtain ⟨m,hl⟩ := hl
  obtain ⟨K,hK,hu⟩ := hu
  let B := 1 / Real.log 2 + 1
  have hb : 1 / Real.log 2 < B := lt_add_one _
  have hb' := zero_lt_one.trans (one_lt_log2_inv.trans hb)
  refine ⟨(K+1)*B,by positivity,?_⟩
  unfold EventuallyEven at *
  filter_upwards [eventually_ge_atTop m,hu,logn_pos,length_gt_logn,
    length_ratio.eventually (gt_mem_nhds hb)] with N hn h hi h₁ h₂ he
  have hlen : (length N : ℝ) ≤ B * logn N := ((div_lt_iff₀ hi).mp h₂).le
  constructor
  · apply lt_of_le_of_lt _ (hl N hn he)
    rw [le_div_iff₀ (pow_pos hi 2)]
    change 0.000001 * (N:ℝ) * logn N * logn N^2 ≤ _
    rw [mul_assoc,← pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi.le h₁.le _) (by positivity)
  · apply (distinct_upper N).trans
    have hs := (h he).trans (mul_le_mul_of_nonneg_right (lt_add_one K).le (Nat.cast_nonneg N))
    exact (mul_le_mul hs hlen (Nat.cast_nonneg _) (by positivity)).trans_eq (by unfold logn;ring)

end K3
end
