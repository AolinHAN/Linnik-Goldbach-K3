import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrWindowDefs

/-! Finite additivity of the paired, mean-subtracted window, before taking any bounds. -/

noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped Classical FourierTransform SchwartzMap
namespace MR

private theorem winJJ_add (J M b : ℕ) (F G : Windows) :
    winJJ J M b (F+G) = fun x y => winJJ J M b F x y + winJJ J M b G x y := by
  funext x y
  simp only [winJJ,Pi.add_apply,add_apply,add_mul,sum_add_distrib]
  by_cases h : r5IsGood x y
  · simp only [ite_eq_left h]
    split
    · rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe,
        ← SchwartzMap.fourier_coe, FourierTransform.fourier_add, add_apply]
      ring
    · ring
  · simp only [ite_eq_right h,add_zero]

private theorem winPart_add (H M N R : ℕ) (x : Shell) (α : ℕ → ℝ) (S : Finset ℕ)
    (w : Rows) (F G : Windows) :
    winPart H M N R x α S w (F+G) =
      winPart H M N R x α S w F + winPart H M N R x α S w G := by
  simp only [winPart,part,winJJ_add,r5_pairs_add,Complex.add_re,sum_add_distrib]

private theorem winPart_decomp (H M N R : ℕ) (x : Shell) (α : ℕ → ℝ) (S : Finset ℕ)
    (w : Rows) (F : Windows) (s : Finset ℕ) (G : ℕ → Windows)
    (h : ∀ n ∈ Ioc N (2*N), BB.Move.G = F n + ∑ i ∈ s, G i n) :
    part H N R α S w (BB.Move.goodJJ x.J M) =
      winPart H M N R x α S w F + ∑ i ∈ s, winPart H M N R x α S w (G i) := by
  induction s using Finset.induction_on generalizing F with
  | empty =>
    simp only [Finset.sum_empty, add_zero] at h ⊢
    refine sum_congr rfl fun b _ => congrArg Complex.re ?_
    refine sum_congr rfl fun i hi => sum_congr rfl fun j _ => ?_
    have hi' := (mem_product.mp (mem_filter.mp hi).1).1
    simp only [winJJ, ← h i.1 hi',BB.Move.goodJJ,BB.Move.jj,BB.Move.fourier_zero,
      BB.Move.G_apply, BB.Move.weight]
  | @insert i s hi ih =>
    have h' := ih (F+G i) (by
      intro n hn
      rw [h n hn, sum_insert hi, Pi.add_apply, add_assoc])
    rw [h',winPart_add,sum_insert hi,add_assoc]

private theorem cover_pay {H M N Q p : ℕ} {s : Finset ℕ}
    (hL : 2 ≤ Real.log H) (hc : (s.card:ℝ) ≤ (Real.log H)^2) :
    r4V0 H M N Q 1 (p+3) + ∑ _i ∈ s, r4V0 H M N Q 1 (p+3) ≤
      r4V0 H M N Q 1 p := by
  have hl : 0 < Real.log H := by linarith
  have hl' : (1:ℝ) + s.card ≤ (Real.log H)^3 := by
    nlinarith [mul_le_mul_of_nonneg_right hL (sq_nonneg (Real.log H))]
  rw [sum_const,nsmul_eq_mul,← one_add_mul]
  refine (mul_le_mul_of_nonneg_right hl' (by unfold r4V0; positivity)).trans_eq ?_
  unfold r4V0
  rw [pow_add, ← mul_assoc ((Q:ℝ)*_), ← div_div_eq_mul_div]
  field_simp

theorem good_of_windows {ε : ℝ} {P : Admits} (hc : Cover ε P) (hn : StripBound ε)
    (hf : FarBound ε P) : GoodBound ε := by
  intro p
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [hc, hn (p+3), hf (p+3), hlog.eventually_ge_atTop 2] with k h₁ h₂ h₃ hl
  dsimp only
  intro x hx M N B α hr Q R A K hq S w hw hs
  obtain ⟨F,s,G,hF,hcard,hG,he⟩ := h₁ x hx M N hq.fit.mp hq.fit.np hq.fit.mu hr.ml
  rw [winPart_decomp _ _ _ _ _ _ _ _ F s G he]
  refine (add_le_add (h₂ x hx M N B α hr Q R A K hq S w hw F hF)
    (sum_le_sum fun i hi => h₃ x hx M N B α hr Q R A K hq S w hw hs (G i) (hG i hi))).trans ?_
  exact cover_pay hl hcard

end MR
end
