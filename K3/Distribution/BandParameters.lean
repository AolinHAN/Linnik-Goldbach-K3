import K3.Distribution.MovingBlocks
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrCellDefs

/-! # Sizes for the dispersion estimate

The product rs occupies two consecutive dyadic bands. In the second
one the base-H exponent increases by log_H 2. The spare ι in the two
conditions involving this exponent pays for that change. -/

noncomputable section
open Goldbach.Dyadic2k.HighModulus
namespace K3.Pair.Factors

variable {H M U J A K R : ℕ} [big : R6Large H]

theorem Lengths.band (h : Lengths H M U J A K) (hr : A*K ≤ R) (hr' : R ≤ 2*(A*K)) :
    MR.Rates.Fit r6η H M U J R A K := by
  have ha := h.a
  have hk := h.k
  have hp := (Nat.mul_pos ha hk).trans_le hr
  have hm : 0 < M := by
    have hl := h.lower
    have hh := Nat.cast_lt (α:=ℝ) |>.mp (by simpa only [Nat.cast_one] using big.large :
      ((1:ℕ):ℝ) < H)
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he] at hl
    simp at hl
    omega
  have hu := ((r6_up (H:=H) ha).times (r6_up hk)).times
    (r6_cst (by norm_num : (0:ℝ) ≤ 2) (by norm_num))
  have ht : r6Log H R ≤ r6Log H A + r6Log H K + r6ι := by
    apply r6_exp_le (H:=H)
    rw [r6_log_eq hp]
    refine le_trans ?_ hu.le
    rw [mul_comm _ (2:ℝ)]
    exact_mod_cast hr'
  refine ⟨hm,h.n,h.q,hp,ha,hk,h.lower,h.upper,?_,h.left,h.right,h.gap,?_,?_,h.dual⟩
  · rw [mul_assoc]
    constructor <;> omega
  · linarith only [ht,h.total]
  · linarith only [ht,h.diag]

theorem fit_parameters (h : MR.Rates.Fit r6η H M U J R A K) :
    MR.Params r6η H M U J R A K := by
  have hj := r6_up (H:=H) h.qp
  have hr := r6_up (H:=H) h.rp
  have ht := hj.times hr
  have htwo := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have h8 := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 8) (by norm_num)
  have hwidth : r6Log H U < 4399/10000 := by linarith only [h.nhi]
  have hs : R6Up H ((J:ℝ)*R) 0.598 := ht.raise (by linarith only [h.qhi,h.total])
  refine ⟨h, ⟨h.qp,Nat.one_pos,h.rp,rfl,?_,?_,hwidth,?_⟩,?_,by exact_mod_cast hs.le⟩
  · exact_mod_cast ((htwo.times hr).raise (b:=1)
      (by unfold r6ι; linarith only [h.nlo,h.total])).le.trans_eq (power_one H)
  · exact_mod_cast ((htwo.times hj).raise (b:=r6Log H U)
      (by unfold r6ι; linarith only [h.qhi])).le.trans_eq (r6_log_eq h.np)
  · unfold r6Log at hwidth
    rw [r4ZeroE,ite_eq_left hwidth,mul_one,mul_one]
    exact ((hj.times (r6_exact H (1/1000000))).raise (b:=r6Log H U)
      (by linarith only [h.qhi])).le.trans_eq (r6_log_eq h.np)
  · have hprice := (((r6_exact H (2*r6η)).times
        (h8.times hs)).times (r6_up h.np)).times
        ((r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 64) le_rfl).power 4)
    have hpay := (hprice.raise (b:=1) (by unfold r6η r6ι; push_cast; linarith only [h.nhi])).le
    rw [Real.rpow_one] at hpay
    have hscale := hpay.trans (Nat.cast_le (α:=ℝ) |>.mpr h.ml)
    unfold JointTenth.Variance.Mixed
    rw [mul_one,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    have hu : (0:ℝ) < U := by exact_mod_cast h.np
    have hm : (0:ℝ) < M := by exact_mod_cast h.mp
    push_cast at hscale
    apply le_of_mul_le_mul_right _ hu
    have pos := mul_pos hm hu
    linarith only [hscale,pos]

theorem fit_width (h : MR.Rates.Fit r6η H M U J R A K)
    {D : ℕ} (hd : (D:ℝ) ≤ power H r6η) :
    (↑(J*D:ℕ):ℝ) * power H (1/1000000) ≤ U := by
  rw [Nat.cast_mul]
  have hd' : R6Up H D r6η := ⟨Nat.cast_nonneg _,hd⟩
  exact ((((r6_up h.qp).times hd').times (r6_exact H (1/1000000))).raise (b:=r6Log H U)
    (by unfold r6η; linarith only [h.qhi])).le.trans_eq (r6_log_eq h.np)

end K3.Pair.Factors
end
