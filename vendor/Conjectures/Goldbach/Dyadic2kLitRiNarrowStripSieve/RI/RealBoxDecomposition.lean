import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.NarrowStripReduction

open Finset

namespace Dyadic2k.RI
noncomputable section

private def component (im : Bool) (z : ℂ) : ℝ := if im then z.im else z.re

private def signedComponent : Bool → Bool → ℂ → ℝ
  | false, false, z => z.re
  | true, true, z => -z.re
  | false, true, z => -z.im
  | true, false, z => -z.im

private theorem component_bound (im : Bool) (z : ℂ) : |component im z| ≤ ‖z‖ := by
  cases im
  · exact Complex.abs_re_le_norm z
  · exact Complex.abs_im_le_norm z

private theorem signedComponent_bound (i j : Bool) (z : ℂ) :
    |signedComponent i j z| ≤ ‖z‖ := by
  cases i <;> cases j <;> simp only [signedComponent, abs_neg]
  all_goals first | exact Complex.abs_re_le_norm z | exact Complex.abs_im_le_norm z

private theorem component_zero (im : Bool) : component im 0 = 0 := by
  cases im <;> simp [component]

private theorem real_part_box (w a b : ℂ) :
    (w * (a * b)).re = ∑ ij : Bool × Bool,
      signedComponent ij.1 ij.2 w * (component ij.1 a * component ij.2 b) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, signedComponent, component,
    Bool.false_eq_true, ite_false, ite_true, Complex.mul_re, Complex.mul_im]
  ring

/-- Turn an exact finite complex box expansion into the real expansion used by
    the workbench. Each complex summand gives four real summands with the same
    support, and the total coefficient cost increases by at most four. -/
theorem real_box_decomposition {ι : Type*} [Fintype ι]
    (S : Finset ℕ) (c : ℕ → ℝ) (w : ι → ℂ) (α β : ι → ℕ → ℂ)
    (left right : ℕ) (bound : ℕ → ℝ)
    (hα : ∀ i n, ‖α i n‖ ≤ bound n) (hβ : ∀ i n, ‖β i n‖ ≤ bound n)
    (hαs : ∀ i n, left < n → α i n = 0) (hβs : ∀ i n, right < n → β i n = 0)
    (heq : ∀ n ∈ S, c n = (∑ i, w i * ∑ d ∈ n.divisors, α i d * β i (n / d)).re) :
    ∃ (N : ℕ) (v : Fin N → ℝ) (a b : Fin N → ℕ → ℝ),
      (∑ j, |v j|) ≤ 4 * ∑ i, ‖w i‖ ∧
      (∀ j n, |a j n| ≤ bound n ∧ |b j n| ≤ bound n) ∧
      (∀ j n, (left < n → a j n = 0) ∧ (right < n → b j n = 0)) ∧
      ∀ n ∈ S, c n = ∑ j, v j * ∑ d ∈ n.divisors, a j d * b j (n / d) := by
  classical
  let ι' := ι × Bool × Bool
  let e : ι' ≃ Fin (Fintype.card ι') := Fintype.equivFin ι'
  let v : ι' → ℝ := fun j => signedComponent j.2.1 j.2.2 (w j.1)
  let a : ι' → ℕ → ℝ := fun j n => component j.2.1 (α j.1 n)
  let b : ι' → ℕ → ℝ := fun j n => component j.2.2 (β j.1 n)
  refine ⟨Fintype.card ι', v ∘ e.symm, fun j => a (e.symm j), fun j => b (e.symm j),
    ?_, ?_, ?_, ?_⟩
  · change (∑ j, |v (e.symm j)|) ≤ _
    rw [e.symm.sum_comp (fun j => |v j|), Fintype.sum_prod_type]
    calc
      _ ≤ ∑ i : ι, ∑ _j : Bool × Bool, ‖w i‖ := by
        apply sum_le_sum
        intro i _
        apply sum_le_sum
        intro j _
        exact signedComponent_bound j.1 j.2 (w i)
      _ = _ := by simp [Fintype.card_prod, mul_sum]
  · intro j n
    exact ⟨(component_bound _ _).trans (hα _ _), (component_bound _ _).trans (hβ _ _)⟩
  · intro j n
    exact ⟨fun h => by simp [a, hαs _ _ h, component_zero],
      fun h => by simp [b, hβs _ _ h, component_zero]⟩
  · intro n hn
    change c n = ∑ j, v (e.symm j) * ∑ d ∈ n.divisors, a (e.symm j) d * b (e.symm j) (n / d)
    rw [e.symm.sum_comp (fun j => v j * ∑ d ∈ n.divisors, a j d * b j (n / d)),
      heq n hn, Fintype.sum_prod_type, Complex.re_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum, Complex.re_sum]
    simp only [a, b, v, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    exact real_part_box (w i) (α i d) (β i (n / d))

def RealBilinearExpansion (S : Finset ℕ) (c : ℕ → ℝ) (A B J : ℕ) (cost : ℝ) : Prop :=
  ∃ (N : ℕ) (w : Fin N → ℝ) (α β : Fin N → ℕ → ℝ),
    (∑ i, |w i|) ≤ cost ∧
    (∀ i n, |α i n| ≤ (n.divisors.card : ℝ) ^ J ∧ |β i n| ≤ (n.divisors.card : ℝ) ^ J) ∧
    (∀ i n, (A < n → α i n = 0) ∧ (B < n → β i n = 0)) ∧
    ∀ n ∈ S, c n = ∑ i, w i * ∑ d ∈ n.divisors, α i d * β i (n / d)

/-- Combining finitely many boxes adds their coefficient costs without
    increasing either factor's support or its divisor exponent. -/
theorem realBilinearExpansion_sum {ι : Type*} [Fintype ι]
    {S : Finset ℕ} {A B J : ℕ} (c : ι → ℕ → ℝ) (cost : ι → ℝ)
    (h : ∀ i, RealBilinearExpansion S (c i) A B J (cost i)) :
    RealBilinearExpansion S (fun n => ∑ i, c i n) A B J (∑ i, cost i) := by
  classical
  choose N w α β hw hsize hsupp heq using h
  let ι' := Σ i, Fin (N i)
  let e : ι' ≃ Fin (Fintype.card ι') := Fintype.equivFin ι'
  let v (j : ι') := w j.1 j.2
  let a (j : ι') := α j.1 j.2
  let b (j : ι') := β j.1 j.2
  refine ⟨Fintype.card ι', v ∘ e.symm, fun j => a (e.symm j), fun j => b (e.symm j),
    ?_, fun j n => hsize (e.symm j).1 (e.symm j).2 n,
    fun j n => hsupp (e.symm j).1 (e.symm j).2 n, ?_⟩
  · change (∑ j, |v (e.symm j)|) ≤ _
    rw [e.symm.sum_comp (fun j => |v j|), Fintype.sum_sigma]
    exact sum_le_sum fun i _ => hw i
  · intro n hn
    change (∑ i, c i n) = ∑ j, v (e.symm j) * ∑ d ∈ n.divisors, a (e.symm j) d * b (e.symm j) (n / d)
    rw [e.symm.sum_comp (fun j => v j * ∑ d ∈ n.divisors, a j d * b j (n / d)),
      Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => heq i n hn

theorem RealBilinearExpansion.congr {S : Finset ℕ} {A B J : ℕ} {cost : ℝ} {c c' : ℕ → ℝ}
    (h : RealBilinearExpansion S c A B J cost)
    (he : ∀ n ∈ S, c' n = c n) : RealBilinearExpansion S c' A B J cost := by
  obtain ⟨N, w, α, β, hw, hh, hs, heq⟩ := h
  exact ⟨N, w, α, β, hw, hh, hs, fun n hn => (he n hn).trans (heq n hn)⟩

theorem RealBilinearExpansion.cost_mono {S : Finset ℕ} {A B J : ℕ} {cost cost' : ℝ}
    {c : ℕ → ℝ} (h : RealBilinearExpansion S c A B J cost) (hle : cost ≤ cost') :
    RealBilinearExpansion S c A B J cost' := by
  obtain ⟨N, w, α, β, hw, hh, hs, heq⟩ := h
  exact ⟨N, w, α, β, hw.trans hle, hh, hs, heq⟩

theorem RealBilinearExpansion.exponent_mono {S : Finset ℕ} {A B J K : ℕ} {cost : ℝ}
    {c : ℕ → ℝ} (h : RealBilinearExpansion S c A B J cost) (hJ : 0 < J) (hJK : J ≤ K) :
    RealBilinearExpansion S c A B K cost := by
  obtain ⟨N, w, α, β, hw, hh, hs, heq⟩ := h
  refine ⟨N, w, α, β, hw, ?_, hs, heq⟩
  intro i n
  have hmono : (n.divisors.card : ℝ) ^ J ≤ (n.divisors.card : ℝ) ^ K := by
    by_cases hn : n = 0
    · simp [hn, hJ.ne', (hJ.trans_le hJK).ne']
    · exact pow_le_pow_right₀ (by exact_mod_cast (card_pos.mpr ⟨1, by simp [hn]⟩)) hJK
  exact ⟨(hh i n).1.trans hmono, (hh i n).2.trans hmono⟩

theorem RealBilinearExpansion.scale {S : Finset ℕ} {A B J : ℕ} {cost : ℝ} {c : ℕ → ℝ}
    (h : RealBilinearExpansion S c A B J cost) (t : ℝ) :
    RealBilinearExpansion S (fun n => t * c n) A B J (|t| * cost) := by
  obtain ⟨N, w, α, β, hw, hh, hs, heq⟩ := h
  refine ⟨N, (fun i => t * w i), α, β, ?_, hh, hs, ?_⟩
  · simp only [abs_mul, ← mul_sum]
    exact mul_le_mul_of_nonneg_left hw (abs_nonneg t)
  · intro n hn
    change t * c n = ∑ i, (t * w i) * ∑ d ∈ n.divisors, α i d * β i (n / d)
    rw [heq n hn, mul_sum]
    exact sum_congr rfl (fun i _ => (mul_assoc ..).symm)

theorem RealBilinearExpansion.add {S : Finset ℕ} {A B J : ℕ} {F G : ℝ} {f g : ℕ → ℝ}
    (hf : RealBilinearExpansion S f A B J F) (hg : RealBilinearExpansion S g A B J G) :
    RealBilinearExpansion S (fun n => f n + g n) A B J (F + G) := by
  let c (i : Bool) := if i then f else g
  let cost (i : Bool) := if i then F else G
  have h (i : Bool) : RealBilinearExpansion S (c i) A B J (cost i) := by
    cases i
    · exact hg
    · exact hf
  simpa [c, cost, Fintype.sum_bool, add_comm] using realBilinearExpansion_sum c cost h

end
end Dyadic2k.RI
