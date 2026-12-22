import K3.SectionWeights.Arithmetic

/-! # The cost of repeated factors, with the exact support of Lemma 7 -/

noncomputable section
open Finset Filter
open scoped Classical
namespace K3.SectionWeight

variable {N i n k : ℕ} {P : Profile}

theorem square_le (hi : i < 104) (P : Profile) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, squarePart (weight P i N) n ≤ ordered P i N n := by
  filter_upwards [logn_pos,large_prime_cut,eventually_gt_atTop 0] with N hl hc hN
  intro n
  by_cases hr : rough N (meshT i) n
  · by_cases hs : Squarefree n
    · have hn : 1 < n := by
        have ht : (2:ℝ) < n := hc.trans hr.1.2
        exact (show 1 < 2 by decide).trans (by exact_mod_cast ht)
      rw [squarePart,ite_eq_left hs,square_identity P hs hr (length_bound hi hN hl hn hr)]
    · rw [squarePart,ite_eq_right hs]
      exact ordered_nonneg ..
  · simpa [squarePart,weight,hr] using ordered_nonneg P i N n

def Ceiling (P : Profile) (N i : ℕ) := ∀ n : ℕ,
    weight P i N n ≤ power N 0.04 ∧
    ∀ l m : ℕ, weight P i N n * sifted N l m ≤ power N 0.04

theorem ceiling (hi : i < 104) (P : Profile) : ∀ᶠ N in atTop, Ceiling P N i := by
  obtain ⟨C,hC,hc⟩ := P.bounded
  filter_upwards [absorb_log 2 C (by norm_num : (0:ℝ)<0.04),large_prime_cut,
    logn_top.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0] with N hg hx hl hN
  intro n
  have hp := zero_lt_one.trans_le hl
  have hm : weight P i N n ≤ C*logn N := by
    by_cases hr : rough N (meshT i) n
    · have hn : 1 < n := by
        have ht : (2:ℝ) < n := hx.trans hr.1.2
        exact (show 1 < 2 by decide).trans (by exact_mod_cast ht)
      have hk := (mem_Icc.mp (mem_filter.mp (length_bound hi hN hp hn hr)).1).2
      rw [weight,ite_eq_left hr,contribution,mul_comm]
      exact mul_le_mul_of_nonneg_right (hc _ hk _) hp.le
    · rw [weight,ite_eq_right hr]
      positivity
  rw [sq,← mul_assoc] at hg
  constructor
  · exact hm.trans ((le_mul_of_one_le_right (by positivity) hl).trans hg)
  · exact fun l m => (mul_le_mul hm (mul_le_of_le_one_right hp.le (flag_bounds N l m).2)
      (sift_nonneg _ _ _) (by positivity)).trans hg

theorem exception_mass {N i : ℕ} (h : Ceiling P N i) (Q a : ℕ) :
    classSum 0 N Q a (weight P i N) ≤
      classSum 0 N Q a (squarePart (weight P i N)) + exceptionalCost N i := by
  apply exception_sum id Function.injective_id
  · exact fun n hn => mem_Ioc.mp (mem_filter.mp hn).1 |> mem_Icc.mpr
  · intro n hn
    simp [weight,show ¬rough N (meshT i) n from hn]
  · exact fun _ => rfl
  · exact fun n _ => (h n).1

theorem exception_first {N i : ℕ} (hc : Ceiling P N i) (Q a h l : ℕ) :
    shiftProduct N Q a h (weight P i N) (sifted N l) ≤
    shiftProduct N Q a h (squarePart (weight P i N)) (sifted N l) + exceptionalCost N i := by
  unfold shiftProduct classSum
  apply exception_sum id Function.injective_id
  · intro n hn
    have hu := mem_Ioc.mp (mem_filter.mp hn).1
    exact mem_Icc.mpr ⟨hu.1,hu.2.trans (Nat.sub_le _ _)⟩
  · intro n hn
    simp [weight,show ¬rough N (meshT i) n from hn]
  · intro n
    simp only [id_eq,squarePart,ite_mul,zero_mul]
  · exact fun n _ => (hc n).2 _ _

theorem exception_second {N i : ℕ} (hc : Ceiling P N i) (Q a h l : ℕ) :
    shiftProduct N Q a h (sifted N l) (weight P i N) ≤
    shiftProduct N Q a h (sifted N l) (squarePart (weight P i N)) + exceptionalCost N i := by
  unfold shiftProduct classSum
  apply exception_sum (fun n => n+h) (fun _ _ he => Nat.add_right_cancel he)
  · intro n hn
    have hu := mem_Ioc.mp (mem_filter.mp hn).1
    exact mem_Icc.mpr (by omega)
  · intro n hn
    simp [weight,hn]
  · intro n
    simp only [squarePart,mul_ite,mul_zero]
  · intro n _
    rw [mul_comm]
    exact (hc (n+h)).2 _ _

end K3.SectionWeight
end
