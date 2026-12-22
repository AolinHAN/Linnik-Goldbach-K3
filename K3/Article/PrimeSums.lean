import K3.PrimeSums.RationalGrids

/-! # Lemmas 5 and 6 at the logarithmic and power scales in the article -/

noncomputable section
open Filter
namespace K3

theorem lemma_five (grh : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ N d H : ℕ, 2 ≤ N → 0 < d → 0 < H → d * H ≤ N →
      (∫ x, ‖S N x - uniformSum N d x‖^2 * ‖block d H x‖^2 ∂haar)
        ≤ C * (N:ℝ) * H * logn N ^5 := by
  obtain ⟨C,hC,h⟩ := step_of_grh grh
  refine ⟨C*5^5,by positivity,?_⟩
  intro N d H hn hd hh hv
  have hp : (2:ℝ) ≤ N := by exact_mod_cast hn
  have hl := Real.log_le_log (by norm_num) hp
  have h1 : 0 ≤ logScale4 N ∧ logScale4 N ≤ 5*logn N := by
    have hN : 0 < (N:ℝ) := by positivity
    rw [logScale4,Real.log_mul (by norm_num) (by positivity),Real.log_pow,logn]
    push_cast
    constructor <;> linarith only [hl,Real.log_two_gt_d9]
  refine (h N d H hd hh hv).trans ?_
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1.1 h1.2 5) (by positivity)).trans_eq
  rw [mul_pow]
  ring

theorem lemma_six {q : ℕ} [NeZero q] (j : ZMod q) :
    ∀ᶠ N : ℕ in atTop, ∀ i < 104,
      (∫ x in largeArc N i, (envelope N trimExponent (x+shift j))^2 ∂haar)
        ≤ power N (1-2*trimExponent) := by
  have h := (Filter.eventually_all_finset (Finset.range 104)).mpr
    (fun i _ => tube_rate q i j)
  exact h.mono fun _ he i hi => he i (Finset.mem_range.mpr hi)

end K3
end
