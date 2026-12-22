import K3.Distribution.JointModulus
import K3.Distribution.ModulusDistribution
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrLongCore

/-! # One and two long factors with a prescribed class

For a nonzero weight the product of the sieve modulus d and the
fixed modulus Q is at most H^0.598. Applying the completion once
for each of the two terms in the CRT identity costs a factor two. -/

noncomputable section
open Finset Filter Goldbach.Dyadic2k.HighModulus
open Wang2.Pack (Weight save)
open scoped Classical
namespace K3.Pair.Factors

variable {H k : ℕ} {w : ℝ} {x : MR.Shell} {F : Weight}

theorem long_action [R6Large H] (sx : MR.Site r6η H x) (hx : Admissible w k H x)
    (hF : MR.Long.Tractable H x F) : |MR.action H x F| ≤ 2*power H 0.999 := by
  have hd : (↑(MR.mods H x).card : ℝ) ≤ power H 0.598 := by
    have hs : MR.mods H x ⊆ Ioc 0 ⌊x.D⌋₊ := by
      intro d hm
      have he := mem_Ioc.mp (mem_filter.mp hm).1
      exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt he.1,he.2⟩
    refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
    rw [Nat.card_Ioc,Nat.sub_zero]
    exact (Nat.floor_le (zero_le_one.trans sx.level)).trans sx.cap
  have ht (d : ℕ) (hm : d ∈ MR.mods H x) :
      |x.lam d * MR.centered H x.J d (Wang2.Pack.keep x.inClass F)| ≤ 2*power H (401/1000) := by
    by_cases h : x.lam d = 0
    · rw [h,zero_mul,abs_zero]
      exact mul_nonneg (by norm_num) (power_nonneg _ _)
    obtain ⟨hp,_,hj,_⟩ := MR.Long.mod_size sx hm
    have hu : (↑(d*x.modulus:ℕ):ℝ) ≤ power H 0.598 := by
      rw [Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_right (Nat.le_floor_iff
        (zero_le_one.trans sx.level) |>.mp (mem_Ioc.mp (mem_filter.mp hm).1).2)
        (Nat.cast_nonneg _)).trans hx.joint
    have hh : d*x.modulus ≤ H := Nat.cast_le (α:=ℝ) |>.mp (hu.trans
      ((power_mono (by have := sx.big;omega) (by norm_num : (0.598:ℝ) ≤ 1)).trans_eq (power_one H)))
    rw [abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (sx.bound d).1).trans
    have eq (n : ℕ) : Wang2.Pack.keep x.inClass F n =
        if n % x.modulus = x.residue % x.modulus then F n else 0 := by
      by_cases hn : x.inClass n
      · rw [ite_eq_left (show n%x.modulus = x.residue%x.modulus from hn)]
        simp [Wang2.Pack.keep,hn]
      rw [ite_eq_right (show n%x.modulus ≠ x.residue%x.modulus from hn)]
      simp [Wang2.Pack.keep,hn]
    simp only [MR.centered,eq]
    exact Distribution.joint_modulus hp (hx.supported d h) hx.progress hj
        ((Ico 1 H).filter Odd) F (power H (401/1000))
        (fun b hb => (hF b _ (Nat.mul_pos hp hx.positive) hh hb ⟨by positivity,hu⟩).le)
  unfold MR.action MR.rawAction
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum ht).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_left_comm]
  have he := Nat.zero_lt_of_lt sx.big
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hd (power_nonneg _ _)).trans_eq
    (by rw [power_mul he];norm_num)) (by norm_num)

theorem long_saving (p : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (x : MR.Shell), MR.Site r6η H x → Admissible w k H x →
    ∀ F : Weight, MR.Long.Tractable H x F → |MR.action H x F| ≤ save H p := by
  filter_upwards [r6_large,logn_pos,log_power_small p 2
    (by norm_num : (0.999:ℝ)<1) (by norm_num : (0:ℝ)<1)] with H hH hl he x sx hx F hF
  have : R6Large H := hH
  apply (long_action sx hx hF).trans
  rw [save,le_div_iff₀ (pow_pos hl _)]
  linarith only [he]

end K3.Pair.Factors
end
