import K3.Moments
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.NormNum

/-! # The quantitative assertion and the exclusion of collisions -/

/-! Removal of coinciding summands in §8.3.
An equality 2^i + 2^i = 2^(i+1) makes this a mean-square
estimate for an actual two-power representation function. -/

noncomputable section
open Finset
namespace K3

def C (N L : ℕ) := conv (primeCount N) (powCount L)

def pairSet (N L : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  let u := primeSet N ×ˢ Icc 1 L
  (u ×ˢ u).filter fun z =>
    z.1.1 + 2^z.1.2 + (z.2.1 + 2^z.2.2) = N

theorem twoCount (N L : ℕ) :
    (pairSet N L).card = conv (C N L) (C N L) N := by
  have hpow : powCount L = countBy (Icc 1 L) (fun i : ℕ => 2^i) := rfl
  simp only [C, primeCount_eq_countBy, hpow, conv_countBy]
  rfl

theorem C_card (N L n : ℕ) :
    C N L n = ((primeSet N ×ˢ Icc 1 L).filter fun z => z.1 + 2^z.2 = n).card := by
  have hpow : powCount L = countBy (Icc 1 L) (fun i : ℕ => 2^i) := rfl
  simp only [C, primeCount_eq_countBy, hpow, conv_countBy]
  rfl

theorem C_step (N L m : ℕ) : C N (L+1) m ≤ C N L m + 1 := by
  rw [C_card, C_card]
  apply le_trans _ (card_insert_le (m - 2^(L+1), L+1) _)
  refine card_le_card ?_
  rintro ⟨p,i⟩ h
  simp only [mem_filter, mem_product, mem_Icc, mem_insert] at *
  obtain ⟨⟨hp,hi,hli⟩,he⟩ := h
  by_cases hl : i ≤ L
  · exact Or.inr ⟨⟨hp,hi,hl⟩,he⟩
  · obtain rfl : i = L+1 := by omega
    exact Or.inl (Prod.ext (show p = m - 2^(L+1) by omega) rfl)

theorem conv_square_le (f : ℕ → ℕ) (N : ℕ) :
    conv f f N ≤ ∑ n ∈ range (N+1), f n ^ 2 := by
  have hle : 2 * conv f f N ≤ ∑ k ∈ range (N+1), (f (N-k)^2 + f k ^2) := by
    rw [conv, mul_sum]
    apply sum_le_sum
    intro k _
    rw [← mul_assoc]
    exact two_mul_le_add_sq (f (N-k)) (f k)
  have hsym : ∑ k ∈ range (N+1), f (N-k)^2 = ∑ k ∈ range (N+1), f k ^2 := by
    simpa using sum_range_reflect (fun i => f i^2) (N+1)
  rw [sum_add_distrib, hsym] at hle
  omega

theorem pairSet_le (N L : ℕ) :
    (pairSet N (L+1)).card ≤
      2 * (∑ n ∈ range (N+1), C N L n ^ 2) + 2*(N+1) := by
  rw [twoCount]
  apply (conv_square_le _ _).trans
  have h : (∑ _k ∈ range (N+1), (2:ℕ)) = 2*(N+1) := by simp [mul_comm]
  rw [← h, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro k _
  refine (Nat.pow_le_pow_left (C_step N L k) 2).trans ?_
  have aux (v : ℕ) : (v+1)^2 ≤ 2*v^2+2 := by
    have he : (0:ℤ) ≤ ((v:ℤ) - 1)^2 := sq_nonneg _
    zify
    linarith
  exact aux _

def samePrime (N L : ℕ) := (orderedSet N L).filter fun z => z.1.1.1 = z.1.2.1
def same12 (N L : ℕ) := (orderedSet N L).filter fun z => z.1.1.2 = z.1.2.2
def same13 (N L : ℕ) := (orderedSet N L).filter fun z => z.1.1.2 = z.2
def same23 (N L : ℕ) := (orderedSet N L).filter fun z => z.1.2.2 = z.2

theorem prime_collisions (N L : ℕ) : (samePrime N L).card ≤ L^3 := by
  have hcard : #((Icc 1 L ×ˢ Icc 1 L) ×ˢ Icc 1 L) = L^3 := by
    simp only [card_product, Nat.card_Icc, Nat.add_sub_cancel]
    ring
  rw [← hcard]
  refine card_le_card_of_injOn (fun z => ((z.1.1.2, z.1.2.2), z.2)) ?_ ?_
  · rintro ⟨⟨⟨p,i⟩,⟨q,j⟩⟩,k⟩ hz
    simp only [samePrime, mem_coe, mem_filter, mem_orderedSet_iff] at hz
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr hz.1.2.2.1,
      mem_Icc.mpr hz.1.2.2.2.1⟩, mem_Icc.mpr hz.1.2.2.2.2.1⟩
  · rintro ⟨⟨⟨p,i⟩,⟨q,j⟩⟩,k⟩ h ⟨⟨⟨u,g⟩,⟨v,b⟩⟩,a⟩ h' he
    simp only [samePrime, mem_coe, mem_filter, mem_orderedSet_iff, Prod.mk.injEq] at *
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := he
    omega

theorem exp12 (N L : ℕ) : (same12 N L).card ≤ (pairSet N (L+1)).card := by
  refine card_le_card_of_injOn
    (fun z => ((z.1.1.1,z.1.1.2+1),(z.1.2.1,z.2))) ?_ ?_
  · rintro ⟨⟨⟨p,i⟩,⟨q,j⟩⟩,k⟩ hz
    simp only [same12, mem_coe, mem_filter, mem_orderedSet_iff] at hz
    obtain ⟨⟨hp,hq,hi,hj,hk,hs⟩,rfl⟩ := hz
    simp only [mem_coe, pairSet, mem_filter, mem_product, mem_Icc, mem_primeSet_iff, pow_succ]
    exact ⟨⟨⟨hp,by omega⟩,⟨hq,by omega⟩⟩,by omega⟩
  · rintro ⟨⟨⟨p,i⟩,⟨q,j⟩⟩,k⟩ h ⟨⟨⟨u,g⟩,⟨v,b⟩⟩,a⟩ h' he
    simp only [same12, mem_coe, mem_filter, Prod.mk.injEq] at *
    omega

theorem exp13 (N L : ℕ) : (same13 N L).card ≤ (pairSet N (L+1)).card := by
  refine card_le_card_of_injOn
    (fun z => ((z.1.1.1,z.1.1.2+1),(z.1.2.1,z.1.2.2))) ?_ ?_
  · rintro ⟨⟨⟨p,i⟩,⟨q,j⟩⟩,k⟩ hz
    simp only [same13, mem_coe, mem_filter, mem_orderedSet_iff] at hz
    obtain ⟨⟨hp,hq,hi,hj,hk,hs⟩,rfl⟩ := hz
    simp only [mem_coe, pairSet, mem_filter, mem_product, mem_Icc, mem_primeSet_iff, pow_succ]
    exact ⟨⟨⟨hp,by omega⟩,⟨hq,by omega⟩⟩,by omega⟩
  · rintro ⟨⟨⟨p,i⟩,⟨q,j⟩⟩,k⟩ h ⟨⟨⟨u,g⟩,⟨v,b⟩⟩,a⟩ h' he
    simp only [same13, mem_coe, mem_filter, Prod.mk.injEq] at *
    omega

theorem exp23 (N L : ℕ) : (same23 N L).card ≤ (pairSet N (L+1)).card := by
  refine card_le_card_of_injOn
    (fun z => ((z.1.1.1,z.1.2.2+1),(z.1.2.1,z.1.1.2))) ?_ ?_
  · rintro ⟨⟨⟨p,i⟩,⟨q,j⟩⟩,k⟩ hz
    simp only [same23, mem_coe, mem_filter, mem_orderedSet_iff] at hz
    obtain ⟨⟨hp,hq,hi,hj,hk,hs⟩,rfl⟩ := hz
    simp only [mem_coe, pairSet, mem_filter, mem_product, mem_Icc, mem_primeSet_iff, pow_succ]
    exact ⟨⟨⟨hp,by omega⟩,⟨hq,by omega⟩⟩,by omega⟩
  · rintro ⟨⟨⟨p,i⟩,⟨q,j⟩⟩,k⟩ h ⟨⟨⟨u,g⟩,⟨v,b⟩⟩,a⟩ h' he
    simp only [same23, mem_coe, mem_filter, Prod.mk.injEq] at *
    omega

theorem collision_card (N L : ℕ) :
    (collisionSet N L).card ≤ L^3 + 6*(∑ k ∈ range (N+1), C N L k ^ 2) + 6*(N+1) := by
  have hs : collisionSet N L ⊆
      samePrime N L ∪ same12 N L ∪ same13 N L ∪ same23 N L := by
    classical
    intro z hz
    obtain ⟨hm, hn⟩ := mem_filter.mp (show z ∈ (orderedSet N L).filter (fun z => ¬separated z) from hz)
    simp only [separated, ne_eq] at hn
    simp only [samePrime, same12, same13, same23, mem_union, mem_filter, hm, true_and]

    tauto
  have he := card_le_card hs
  have h0 := card_union_le (samePrime N L) (same12 N L)
  have h1 := card_union_le (samePrime N L ∪ same12 N L) (same13 N L)
  have h2 := card_union_le (samePrime N L ∪ same12 N L ∪ same13 N L) (same23 N L)
  have hp := prime_collisions N L
  have h12 := exp12 N L
  have h13 := exp13 N L
  have h23 := exp23 N L
  have hb := pairSet_le N L
  omega

end K3
end

section
/-! The limiting exponent range in (1.2) and the little-oh estimate in (8.8).
The bound on the ordinary unweighted square is kept separate from the
combinatorial passage from five-tuples to four-tuples. -/
open Filter Finset
open scoped Topology
noncomputable section
namespace K3

abbrev logn (n : ℕ) := Real.log n

theorem logn_top : Tendsto logn atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem logn_pos : ∀ᶠ N in atTop, 0 < logn N := logn_top.eventually (eventually_gt_atTop 0)

theorem logn_pow (k : ℕ) :
    Tendsto (fun N : ℕ => logn N ^ k / (N : ℝ)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  simpa only [Function.comp_def, one_mul, add_zero] using h

def unrounded (N : ℕ) := Real.log ((N:ℝ)/(Real.log N)^20) / Real.log 2

theorem unrounded_ratio :
    Tendsto (fun N : ℕ => unrounded N / logn N) atTop (𝓝 (1/Real.log 2)) := by
  have h : Tendsto (fun n => Real.log (logn n) / logn n) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp logn_top
  have g : Tendsto (fun N => (1 - 20 * (Real.log (logn N) / logn N)) / Real.log 2)
      atTop (𝓝 (1/Real.log 2)) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub (h.const_mul 20)).div_const (Real.log 2)
  apply g.congr'
  filter_upwards [logn_pos, eventually_gt_atTop 0] with N hN h0
  have hp : (N:ℝ) ≠ 0 := by positivity
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold logn at *
  unfold unrounded
  rw [Real.log_div hp (by positivity), Real.log_pow]
  push_cast
  field_simp

theorem one_lt_log2_inv : (1:ℝ) < 1/Real.log 2 := by
  rw [lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))]
  linarith only [Real.log_two_lt_d9]

theorem unrounded_pos : ∀ᶠ N in atTop, 0 < unrounded N := by
  filter_upwards [unrounded_ratio.eventually (lt_mem_nhds one_lt_log2_inv), logn_pos] with N h hp
  have : (1:ℝ) < unrounded N / logn N := h
  rw [lt_div_iff₀ hp] at this
  linarith

theorem length_ratio :
    Tendsto (fun N : ℕ => (length N : ℝ)/logn N) atTop (𝓝 (1/Real.log 2)) := by
  have hi : Tendsto (fun N : ℕ => (1:ℝ) / logn N) atTop (𝓝 0) := by
    simp only [one_div]
    exact logn_top.inv_tendsto_atTop
  have hlo := unrounded_ratio.sub hi
  rw [sub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo unrounded_ratio ?_ ?_
  · filter_upwards [logn_pos] with N hn
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le) hn.le
  · filter_upwards [logn_pos, unrounded_pos] with N hn hp
    exact div_le_div_of_nonneg_right (Nat.floor_le hp.le) hn.le

theorem length_gt_logn : ∀ᶠ N in atTop, logn N < (length N : ℝ) := by
  filter_upwards [length_ratio.eventually (lt_mem_nhds one_lt_log2_inv), logn_pos] with N h hp
  have e : (1:ℝ) < (length N:ℝ) / logn N := h
  simpa using (lt_div_iff₀ hp).mp e

theorem length_top : Tendsto (fun N => (length N : ℝ)) atTop atTop :=
  tendsto_atTop_mono' atTop (length_gt_logn.mono fun _ h => h.le) logn_top

theorem length_pos : ∀ᶠ N in atTop, 0 < length N := by
  filter_upwards [length_gt_logn, logn_pos] with N hg hp
  exact_mod_cast hp.trans hg

theorem inverse_ratio :
    Tendsto (fun N => logn N / (length N:ℝ)) atTop (𝓝 (Real.log 2)) := by
  simpa only [inv_div, div_one] using
    length_ratio.inv₀ (ne_of_gt ((show (0:ℝ)<1 by norm_num).trans one_lt_log2_inv))

def romanSum (N : ℕ) : ℝ := ∑ n ∈ range (N+1), (C N (length N) n:ℝ)^2

def RomanoffBound : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ EventuallyEven (fun N => romanSum N ≤ K * N)

theorem collision_bound_real (N : ℕ) :
    ((collisionSet N (length N)).card:ℝ) ≤
       (length N:ℝ)^3 + 6*romanSum N + 6*((N:ℝ)+1) := by
  unfold romanSum
  exact_mod_cast collision_card N (length N)

theorem small_discard (h : RomanoffBound) (δ : ℝ) (hδ : 0 < δ) :
    EventuallyEven fun N => ((collisionSet N (length N)).card : ℝ) ≤
       δ * (N:ℝ) * (length N:ℝ)^3 / (logn N)^2 := by
  obtain ⟨K,hK,hb⟩ := h
  have hd : 0 < δ/2 := by positivity
  have h1 := (logn_pow 2).eventually (gt_mem_nhds hd)
  have h2 := length_top.eventually (eventually_ge_atTop ((6*K+12)/(δ/2)))
  unfold EventuallyEven at *
  filter_upwards [h1,h2,hb,logn_pos,length_gt_logn,eventually_ge_atTop 1] with
    N he hle hs hp hl hN hev
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hnp : (0:ℝ) < N := by linarith
  have hLp := hp.trans hl
  have ea : logn N ^ 2 ≤ (δ/2) * N := ((div_lt_iff₀ hnp).mp he).le
  have eb : 6*K+12 ≤ (length N:ℝ)*(δ/2) := (div_le_iff₀ hd).mp hle
  have ec : 6*romanSum N + 6*((N:ℝ)+1) ≤ (δ/2) * N * (length N:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_right eb hnp.le, hs hev, hn]
  apply (collision_bound_real N).trans
  rw [le_div_iff₀ (by positivity : 0 < logn N ^ 2)]
  have ed := mul_le_mul_of_nonneg_right ea (by positivity : 0 ≤ (length N:ℝ)^3)
  have ef := mul_le_mul ec (pow_le_pow_left₀ hp.le hl.le 2) (sq_nonneg _) (by positivity)
  linarith only [ed,ef]

end K3
end
end

section
/-! The exact quantitative statement (1.3) and its qualitative corollaries.
The hypotheses of each reduction are visible in its type. -/
open Finset Filter
noncomputable section
namespace K3

def rStar (N : ℕ) := (distinctSet N (length N)).card

def TheoremOne : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    (0.000001:ℝ) * (N:ℝ) * (length N:ℝ)^3 / (Real.log N)^2 < (rStar N:ℝ)

def StrongRepresentation (N : ℕ) : Prop :=
  ∃ p q i j k : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧
    (N:ℝ)/(Real.log N)^10 < p ∧ (N:ℝ)/(Real.log N)^10 < q ∧
    1 ≤ i ∧ 1 ≤ j ∧ 1 ≤ k ∧ i ≤ length N ∧ j ≤ length N ∧ k ≤ length N ∧
    i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ N = p + q + 2^i + 2^j + 2^k

theorem distinct_mem (N p q i j k : ℕ) :
    (((p,i),(q,j)),k) ∈ distinctSet N (length N) ↔
     (admissible N p ∧ admissible N q ∧
       (1 ≤ i ∧ i ≤ length N) ∧ (1 ≤ j ∧ j ≤ length N) ∧ (1 ≤ k ∧ k ≤ length N) ∧
       N = p + q + 2^i + 2^j + 2^k) ∧
       (p ≠ q ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k) := by
  simp only [distinctSet, mem_filter, mem_orderedSet_iff, separated]

theorem theorem_one_of_estimates {q : ℕ} [NeZero q] (hi : InverseBound q)
    (hg : GlobalBound q) (ht : Restricted q) (hr : RomanoffBound) : TheoremOne := by
  have he := ev_and (raw_count hi hg ht)
    (small_discard hr 0.0000005367968 (by norm_num))
  obtain ⟨N₀,h⟩ := eventually_atTop.mp he
  refine ⟨N₀,fun N hN hev => ?_⟩
  obtain ⟨h1,h2⟩ := h N hN hev
  exact distinctCount_lower N (length N) h1 h2

theorem large_prime_cut : ∀ᶠ N : ℕ in atTop, 2 < (N:ℝ) / (Real.log N)^10 := by
  have ha := (logn_pow 10).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [ha, logn_pos, eventually_gt_atTop 0] with N hg hl hn
  have hu : logn N ^10 / N < (1:ℝ)/2 := hg
  have he := (div_lt_iff₀ (by positivity : (0:ℝ)<N)).mp hu
  unfold logn at *
  rw [lt_div_iff₀ (by positivity : 0 < (Real.log N)^10)]
  linarith only [he]

theorem TheoremOne.distinct (h : TheoremOne) : EventuallyEven StrongRepresentation := by
  obtain ⟨N₀,ht⟩ := h
  unfold EventuallyEven
  filter_upwards [eventually_ge_atTop N₀,large_prime_cut] with N hn hp he
  have hg : (0:ℝ) < rStar N := lt_of_le_of_lt (by positivity) (ht N hn he)
  have hc : 0 < (distinctSet N (length N)).card := by exact_mod_cast hg
  obtain ⟨⟨⟨⟨p,i⟩,⟨q,j⟩⟩,k⟩,hs⟩ := card_pos.mp hc
  obtain ⟨⟨hp1,hq1,hi,hj,hk,hsum⟩,hneq,hab,hac,hbc⟩ := (distinct_mem _ _ _ _ _ _).mp hs
  have hpn : 2 < p := by exact_mod_cast hp.trans hp1.2.2
  have hqn : 2 < q := by exact_mod_cast hp.trans hq1.2.2
  exact ⟨p,q,i,j,k,hp1.1,hq1.1,hp1.1.odd_of_ne_two hpn.ne',hq1.1.odd_of_ne_two hqn.ne',
    hneq,hp1.2.2,hq1.2.2,hi.1,hj.1,hk.1,hi.2,hj.2,hk.2,hab,hac,hbc,hsum⟩

theorem TheoremOne.linnik (h : TheoremOne) : LinnikThree := by
  obtain ⟨N₀,hN⟩ := eventually_atTop.mp h.distinct
  refine ⟨N₀, ?_⟩
  intro N hn he
  obtain ⟨p,q,i,j,k,hp,hq,_,_,_,_,_,hi,hj,hk,_,_,_,_,_,_,hs⟩ := hN N hn he
  exact ⟨p,q,i,j,k,hp,hq,hi,hj,hk,hs⟩

end K3
end
end

/-! Relate the mean square of the uncentred prime sum to the diagonal and
off-diagonal terms, then use it again for (8.7). The period does not grow. -/
noncomputable section
open Filter Finset
namespace K3

def sqMean (N : ℕ) (a : ℕ → ℝ) : ℝ :=
  (∑ n ∈ range (cutoff N (length N) + 1), a n ^ 2) / (2*(N:ℝ))

def primeMean (N q : ℕ) : ℝ := sqMean N (A N (length N) (weight q))

def correction (N q : ℕ) : ℝ :=
  let a := A N (length N) (weight q)
  let g := shifted N (length N) q (model N q)
  (∑ n ∈ range (cutoff N (length N)+1), (2*a n*g n - g n^2)) / (2*(N:ℝ))

theorem total_subtract (N q : ℕ) :
    totalEnergy N q = primeMean N q - correction N q := by
  rw [integral_total,primeMean,sqMean,correction]
  rw [← sub_div, ← sum_sub_distrib]
  apply congrArg (fun v : ℝ => v / (2*(N:ℝ)))
  refine sum_congr rfl fun n _ => ?_
  unfold errorSeq diff
  ring

theorem conv_scale (N L m : ℕ) :
    conv (P N) (D L) m = (C N L m : ℝ) * (Real.log N / (L:ℝ)) := by
  unfold conv C P D
  rw [conv, Nat.cast_sum, sum_mul]
  apply sum_congr rfl
  intro k _
  rw [Nat.cast_mul]
  ring

theorem bound_density (q : ℕ) [NeZero q] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 1 ≤ B * weight q n := by
  let B := (∑ a : ZMod q, density q a) + 0.03465
  have hb : 0 < B := add_pos_of_nonneg_of_pos (sum_nonneg fun i _ => density_nonneg q i)
    (by norm_num)
  refine ⟨B,hb.le,fun n => ?_⟩
  have hle : density q n ≤ ∑ a : ZMod q, density q a :=
    single_le_sum (fun i _ => density_nonneg q i) (mem_univ (n:ZMod q))
  have h0 := add_pos_of_nonneg_of_pos (density_nonneg q n) (by norm_num : (0:ℝ)<0.03465)
  rw [weight, ← mul_div_assoc, mul_one, le_div_iff₀ h0, one_mul]
  exact add_le_add hle le_rfl

theorem C_scale_bound (N L q : ℕ) (B : ℝ)
    (hb : ∀ n : ℕ, 1 ≤ B * weight q n) (hr : 1/2 ≤ Real.log N / (L:ℝ)) (m : ℕ) :
    (C N L m : ℝ) ^ 2 ≤ (2*B)^2 * A N L (weight q) m ^ 2 := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
  rw [A, conv_scale]
  have hp := mul_le_mul (hb m) hr (by norm_num) (by linarith [hb m])
  have hmul := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α:=ℝ) (C N L m))
  linarith only [hmul]

theorem roman_of_prime_mean (q : ℕ) [NeZero q] (U : ℝ)
    (h : EventuallyEven fun N => primeMean N q ≤ U) : RomanoffBound := by
  obtain ⟨B,_,hb⟩ := bound_density q
  refine ⟨(2*B)^2 * (2*|U|), by positivity, ?_⟩
  have hlg : (1:ℝ)/2 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  unfold EventuallyEven at *
  filter_upwards [h, inverse_ratio.eventually (lt_mem_nhds hlg), eventually_gt_atTop 0]
    with N hN hratio hn hev
  have hr : (1:ℝ)/2 < Real.log N / (length N:ℝ) := hratio
  have hp : 0 < 2*(N:ℝ) := by positivity
  have hm := (div_le_iff₀ hp).mp (show primeMean N q ≤ |U| from (hN hev).trans (le_abs_self _))
  calc
    romanSum N ≤ ∑ m ∈ range (N+1), ((2*B)^2 * A N (length N) (weight q) m ^ 2) :=
      sum_le_sum fun i _ => C_scale_bound N (length N) q B hb hr.le i
    _ ≤ ∑ m ∈ range (cutoff N (length N)+1), ((2*B)^2 * A N (length N) (weight q) m ^ 2) := by
      exact sum_le_sum_of_subset_of_nonneg
        (range_mono (Nat.succ_le_succ (Nat.le_add_right _ _))) (fun i _ _ => by positivity)
    _ ≤ (2*B)^2 * (2*|U|) * N := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left hm (sq_nonneg (2*B))).trans_eq (by ring)

/-- Common difference main term before its bound by the local second moment. -/
def MeanArithmetic (q : ℕ) [NeZero q] (d : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → EventuallyEven fun N =>
    d N ≤ offDiag q + ε ∧
    primeMean N q ≤ 3.415 * d N + 1/2 * Real.log 2 * diagonal q + ε ∧
    (d N + (1/4 - 0.001/2) * Real.log 2 * diagonal q) - ε ≤ correction N q

theorem full_of_arithmetic {q : ℕ} [NeZero q] {d : ℕ → ℝ}
    (h : MeanArithmetic q d) : FullBound q := by
  intro ε hε
  refine ev_mono (h (ε/5) (by positivity)) ?_
  rintro N ⟨hd,hp,hc⟩
  rw [total_subtract]
  linarith only [hd, hp, hc, hε]

theorem roman_of_arithmetic {q : ℕ} [NeZero q] {d : ℕ → ℝ}
    (h : MeanArithmetic q d) : RomanoffBound := by
  apply roman_of_prime_mean q (3.415 * (offDiag q + 1) + 1/2 * Real.log 2 * diagonal q + 1)
  refine ev_mono (h 1 (by norm_num)) ?_
  rintro N ⟨hd,hp,_⟩
  linarith only [hd,hp]

end K3
end
