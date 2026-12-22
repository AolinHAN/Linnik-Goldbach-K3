import K3.Distribution.MovingBlocks

/-! # The actual level and the normalization of the weights

A form satisfying (A.3) vanishes above N^0.5979. This observation is
needed before completing the sums with one or two long factors. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace K3.Pair.Factors

variable {N L k : ℕ} {X : Bag} {v : Form} {w C : ℝ} {a : Test}

def level (N : ℕ) := power N 0.5979
def supportedClass (N L : ℕ) (X : Bag) (d : ℕ) : Prop :=
  d ∈ X ∧ switchLevel N ≤ (d:ℝ) ∧ (d:ℝ) ≤ level N ∧ d.Coprime L

theorem Scale.level_le {z J R S : ℝ} (hs : Scale z J R S) (hn : 0 < N)
    {x y u : ℕ} (hx : (x:ℝ) ≤ power N J) (hy : (y:ℝ) ≤ power N R) (hu : (u:ℝ) ≤ power N S) :
    (↑(x*y*u:ℕ):ℝ) ≤ level N := by
  rw [Nat.cast_mul,Nat.cast_mul]
  refine (mul_le_mul (mul_le_mul hx hy (by positivity) (power_nonneg _ _)) hu
    (by positivity) (mul_nonneg (power_nonneg _ _) (power_nonneg _ _))).trans ?_
  rw [power_mul hn, power_mul hn]
  exact power_mono hn (by linarith only [hs.first,hs.total] : J+R+S ≤ 0.5979)

theorem Factored.zero_above (hf : Factored N L w k v) (hn : 0 < N)
    {g : Test} (hg : ∀ d : ℕ, (d:ℝ) ≤ level N → g d = 0) : v g = 0 := by
  have h : Tested N L (power N w) 0 0.001 g := by
    intro J R S hs q r s hq hr hS _
    obtain ⟨X,a,hx,_,rfl⟩ := hq
    obtain ⟨Y,b,hy,_,rfl⟩ := hr
    obtain ⟨Z,c,hz,_,rfl⟩ := hS
    apply le_of_eq
    rw [norm_eq_zero]
    exact sum_eq_zero fun x ix => mul_eq_zero_of_right _ (sum_eq_zero fun y iy =>
      mul_eq_zero_of_right _ (sum_eq_zero fun u iu => mul_eq_zero_of_right _
        (hg _ (hs.level_le hn (hx _ ix).2.2.2 (hy _ iy).2.2.2 (hz _ iu).2.2.2))))
  have he := hf.decompose _ (by norm_num [medium]) g 0 le_rfl h
  rw [mul_zero,norm_le_zero_iff] at he
  exact he

theorem Factored.coefficient (hv : Factored N L w k (series X a)) (hn : 0 < N)
    {d : ℕ} (hd : d ∈ X) (ha : a d ≠ 0) : (d:ℝ) ≤ level N := by
  by_contra he
  have eq := hv.zero_above hn (g:=fun n => if n=d then 1 else 0)
    (fun n hh => by rw [ite_eq_right (show n ≠ d from fun e => he (e ▸ hh))])
  simp [series,mul_ite,hd] at eq
  exact ha eq

def realWeights (N L : ℕ) (scalarPart : ℂ →ₗ[ℝ] ℝ) (X : Bag) (a : Test) (d : ℕ) : ℝ :=
  if supportedClass N L X d then scalarPart (a d) / cap N 3 else 0

theorem realWeights_ne {scalarPart : ℂ →ₗ[ℝ] ℝ} {d : ℕ} (hd : realWeights N L scalarPart X a d ≠ 0) :
    supportedClass N L X d := by
  by_contra he
  exact hd (ite_eq_right he)

theorem realWeights_bound (hl : 1 ≤ logn N) (ha : ∀ d ∈ X, ‖a d‖ ≤ cap N 3)
    {scalarPart : ℂ →ₗ[ℝ] ℝ} (hpart : ∀ x, |scalarPart x| ≤ ‖x‖) (d : ℕ) :
    |realWeights N L scalarPart X a d| ≤ 1 := by
  unfold realWeights
  split
  · have hp := zero_lt_one.trans_le (cap_le hl 3)
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
    exact (hpart _).trans (ha _ ‹supportedClass N L X d›.1)
  simp

/-- Evaluate a real test on exactly the large moduli. -/
theorem project_sum (hv : Factored N L w k (series X a))
    (hx : Within L 0 (power N 0.60) X) (hn : 0 < N) (scalarPart : ℂ →ₗ[ℝ] ℝ)
    (U : Bag) (hu : ∀ d, supportedClass N L X d → d ∈ U) (g : ℕ → ℝ) :
    (∑ d ∈ U, realWeights N L scalarPart X a d * g d) =
      scalarPart (series X a (high N (fun n => g n))) / cap N 3 := by
  let Y := X.filter (supportedClass N L X)
  have hy : Y ⊆ U := fun d hd => hu d (mem_filter.mp hd).2
  rw [← sum_subset hy (f:=fun d => realWeights N L scalarPart X a d * g d) (by
    intro d _ hd
    have h : ¬ supportedClass N L X d := fun h => hd (mem_filter.mpr ⟨h.1,h⟩)
    simp [realWeights,h]),series,map_sum,sum_div]
  unfold Y
  rw [sum_filter]
  refine sum_congr rfl fun d hd => ?_
  by_cases h : a d = 0
  · simp [realWeights,h]
  have hd' := hv.coefficient hn hd h
  have hmul : scalarPart (a d * (g d:ℂ)) = g d * scalarPart (a d) := by
    rw [mul_comm,← Complex.real_smul,map_smul,smul_eq_mul]
  by_cases he : switchLevel N ≤ (d:ℝ)
  · have hm : supportedClass N L X d := ⟨hd,he,hd',(hx _ hd).2.1⟩
    rw [ite_eq_left hm,realWeights,ite_eq_left hm,high,ite_eq_left he,hmul]
    ring
  have hm : ¬ supportedClass N L X d := fun h => he h.2.1
  simp [hm,high,he]

theorem Factored.box_bound (hv : Factored N L w k v)
    (hn : 0 < N) (hl : 1 ≤ logn N) {t : ℝ} (ht : medium t) {f : Test} (hc : 0 ≤ C)
    (hb : BoxEstimate N L (power N w) t C f) :
    ‖v (high N f)‖ ≤ logn N^k * (cap N 12*C) :=
  hv.decompose t ht _ _ (mul_nonneg (zero_le_one.trans (cap_le hl 12)) hc)
    (hb.tested hn hl hc)

end K3.Pair.Factors
end
