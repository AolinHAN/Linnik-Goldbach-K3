import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrPriceDefs

/-!
Adapted from Goldbach-Proofs, PortWangSieveSbbSameBandPairLowerPremise,
MomentPay (packed in MomentFinal, Apache-2.0). Here the price includes
all selected classes and the whole dyadic interval of outer moduli.
The `R6Slow`/`R6Up` exponent bounds for `r5DispU` and `r5DispV` are adapted from
`Conjectures.Goldbach.RoughSemiprimeJointTenth.SpectralMoment` (`Fit.uv`, `Fit.pay`, Apache-2.0).
-/

open Goldbach.Dyadic2k.HighModulus Filter Real Finset
noncomputable section
namespace MR.Rates

open BB.Rates (quota)
variable {ε : ℝ}

private lemma card_product_le {H M N Q R A K : ℕ} (h : Fit ε H M N Q R A K) :
    (Icc 1 (N/Q)).card * (Ico Q (2*Q)).card * (Ioc N (2*N)).card *
      (Icc R (2*R)).card * (Icc A (2*A)).card ≤ N * N * (2*R) * (2*A) := by
  have h1 : (Icc 1 (N/Q)).card * (Ico Q (2*Q)).card ≤ N := by
    rw [Nat.card_Icc, Nat.add_sub_cancel, Nat.card_Ico,
      show 2*Q-Q = Q by omega]
    exact Nat.div_mul_le_self N Q
  have h2 : (Ioc N (2*N)).card ≤ N := by rw [Nat.card_Ioc]; omega
  have h3 : (Icc R (2*R)).card ≤ 2*R := by rw [Nat.card_Icc]; have := h.rp; omega
  have h4 : (Icc A (2*A)).card ≤ 2*A := by rw [Nat.card_Icc]; have := h.ap; omega
  gcongr

private lemma sqrt_mass_le {H M N Q R A K : ℕ} (h : Fit ε H M N Q R A K) :
    budget H N Q R A K ≤
      4 * (r3Tau (4*H^2) : ℝ) * (H:ℝ)^(-(1/200000:ℝ)) * (N:ℝ)^2 * (R:ℝ)^2 := by
  have hH : (0:ℝ) < H := by
    exact_mod_cast (Nat.mul_pos h.mp h.np).trans_le h.mu
  have hcard : ((Icc 1 (N/Q)).card : ℝ) * (Ico Q (2*Q)).card * (Ioc N (2*N)).card *
      (Icc R (2*R)).card * (Icc A (2*A)).card ≤ (N:ℝ) * N * (2*R) * (2*A) := by
    exact_mod_cast card_product_le h
  have hak : (A:ℝ) * K ≤ 2 * R := by exact_mod_cast h.ad.2
  have hpow : ((H:ℝ)^(-(1/200000:ℝ)))^2 = (H:ℝ)^(-(1/100000:ℝ)) := by
    rw [sq, ← Real.rpow_add hH]
    norm_num
  unfold budget
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  unfold JointTenth.Exchange.mass quota
  have hstep1 :
      ((Icc 1 (N/Q)).card : ℝ) * (Ico Q (2*Q)).card * (Ioc N (2*N)).card *
        (Icc R (2*R)).card * (Icc A (2*A)).card *
        ((r3Tau (4*H^2) : ℝ)^2 *
          ((H:ℝ)^(-(1/100000:ℝ)) * (N*A:ℕ) * (N*R:ℕ) * (K:ℝ)^2)) ≤
      ((N:ℝ) * N * (2*R) * (2*A)) *
        ((r3Tau (4*H^2) : ℝ)^2 *
          ((H:ℝ)^(-(1/100000:ℝ)) * (N*A:ℕ) * (N*R:ℕ) * (K:ℝ)^2)) := by
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  refine hstep1.trans ?_
  push_cast
  have hstep2 :
      (N:ℝ) * N * (2*R) * (2*A) *
        ((r3Tau (4*H^2) : ℝ)^2 *
          ((H:ℝ)^(-(1/100000:ℝ)) * ((N:ℝ)*A) * ((N:ℝ)*R) * (K:ℝ)^2)) =
      4 * (r3Tau (4*H^2) : ℝ)^2 * (H:ℝ)^(-(1/100000:ℝ)) * (N:ℝ)^4 * (R:ℝ)^2 * ((A:ℝ)*K)^2 := by
    ring
  rw [hstep2]
  have hstep3 :
      4 * (r3Tau (4*H^2) : ℝ)^2 * (H:ℝ)^(-(1/100000:ℝ)) * (N:ℝ)^4 * (R:ℝ)^2 * ((A:ℝ)*K)^2 ≤
      4 * (r3Tau (4*H^2) : ℝ)^2 * (H:ℝ)^(-(1/100000:ℝ)) * (N:ℝ)^4 * (R:ℝ)^2 * (2*(R:ℝ))^2 := by
    gcongr
  refine hstep3.trans_eq ?_
  rw [← hpow]
  ring

private lemma disp_uv_up {H k M N Q R A K : ℕ} [R6Large H]
    (h : Fit ε H M N Q R A K) (slow : R6Slow H k 1) :
    R6Up H (r5DispU H N) (9*r6ι) ∧ R6Up H (r5DispV 1 1 R) (3*r6ι) := by
  have hH : R6Up H H 1 := ⟨by positivity, by simp⟩
  have h₂ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have hN : R6Up H N 1 :=
    hH.of_le (Nat.cast_nonneg N) (by exact_mod_cast (Nat.le_mul_of_pos_left N h.mp).trans h.mu)
  have hR : R6Up H R 1 := (r6_up h.rp).raise (by linarith [h.total, h.nlo])
  have hn := slow.tau (2*N) (by
    push_cast; exact (h₂.times hN).raise (by norm_num [r6ι]))
  have hd := slow.tauJ (2*1) (by
    push_cast; exact h₂.raise (by norm_num [r6ι]))
  have hr := slow.tauJ (2*R) (by
    push_cast; exact (h₂.times hR).raise (by norm_num [r6ι]))
  exact ⟨((r6_unit H).plus ((slow.log.times hn).power 4)
    (by norm_num; linarith only [r6_ιpos]) le_rfl).raise (by norm_num; linarith),
    ((r6_unit H).plus (hd.times hr) (by linarith only [r6_ιpos]) le_rfl).raise (by linarith)⟩

private lemma price_pay_at {H k a M N Q R A K : ℕ} {D : ℝ} [hh : R6Large H]
    (hD : 0 ≤ D) (h : Fit ε H M N Q R A K) (slow : R6Slow H k 1)
    (hD_up : 960 * D ≤ (H:ℝ)^r6ι)
    (hlog_up : (Real.log H)^(a + 1) ≤ (H:ℝ)^r6ι) :
    (H:ℝ)^(0.000002 : ℝ) * (2 * (120 * Real.log H * price H M N Q R A K D)) ≤
      r4V0 H M N Q 1 a := by
  have hHpos : (0:ℝ) < H := r6_pos
  have hLpos : 0 < Real.log H := Real.log_pos hh.large
  have hMpos : (0:ℝ) < M := by exact_mod_cast h.mp
  have hQpos : (0:ℝ) < Q := by exact_mod_cast h.qp
  have hRpos : (0:ℝ) < R := by exact_mod_cast h.rp
  have hU_nn : 0 ≤ r5DispU H N := by unfold r5DispU; positivity
  have hV_nn : 0 ≤ r5DispV 1 1 R := by unfold r5DispV; positivity
  have h1 :
      (H:ℝ)^(0.000002 : ℝ) * (2 * (120 * Real.log H * price H M N Q R A K D)) ≤
      (H:ℝ)^(0.000002 : ℝ) * (2 * (120 * Real.log H *
        ((((Q:ℝ)*R^2/M)⁻¹) *
          ((r5DispU H N)^2 * (r5DispV 1 1 R)^2 * (r5DispV 1 1 R)^2 *
            (4 * (r3Tau (4*H^2) : ℝ) * (H:ℝ)^(-(1/200000:ℝ)) * (N:ℝ)^2 * (R:ℝ)^2) * D)))) := by
    unfold price
    have hsm := sqrt_mass_le h
    gcongr
  have h2 :
      (H:ℝ)^(0.000002 : ℝ) * (2 * (120 * Real.log H *
        ((((Q:ℝ)*R^2/M)⁻¹) *
          ((r5DispU H N)^2 * (r5DispV 1 1 R)^2 * (r5DispV 1 1 R)^2 *
            (4 * (r3Tau (4*H^2) : ℝ) * (H:ℝ)^(-(1/200000:ℝ)) * (N:ℝ)^2 * (R:ℝ)^2) * D)))) =
      ((M:ℝ) * (N:ℝ)^2 / (Q:ℝ)) *
        ((H:ℝ)^(0.000002 : ℝ) * (960 * D) * Real.log H * (r5DispU H N)^2 * (r5DispV 1 1 R)^4 *
          (r3Tau (4*H^2) : ℝ) * (H:ℝ)^(-(1/200000:ℝ))) := by
    field_simp [hMpos.ne', hQpos.ne', hRpos.ne']
    ring
  have hH : R6Up H H 1 := ⟨by positivity, by simp⟩
  have h₄ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  have hτH := slow.tau (4*H^2) (by
    push_cast; exact (h₄.times (hH.power 2)).raise (by norm_num [r6ι]))
  obtain ⟨hu, hv⟩ := disp_uv_up h slow
  have hDr : R6Up H (960 * D) r6ι := ⟨by positivity, hD_up⟩
  have hLr : R6Up H ((Real.log H)^(a + 1)) r6ι := ⟨pow_nonneg hLpos.le _, hlog_up⟩
  have hbig :
      (H:ℝ)^(0.000002 : ℝ) * (960 * D) * (Real.log H)^(a + 1) * (r5DispU H N)^2 * (r5DispV 1 1 R)^4 *
        (r3Tau (4*H^2) : ℝ) ≤ (H:ℝ)^(1/200000:ℝ) := by
    have hc := ((r6_exact H (0.000002:ℝ)).times hDr).times hLr
    have hp := ((hc.times (hu.power 2)).times (hv.power 4)).times hτH
    exact (hp.raise (b := 1/200000) (by norm_num [r6ι])).le
  have hfac :
      (H:ℝ)^(0.000002 : ℝ) * (960 * D) * Real.log H * (r5DispU H N)^2 * (r5DispV 1 1 R)^4 *
        (r3Tau (4*H^2) : ℝ) * (H:ℝ)^(-(1/200000:ℝ)) ≤ 1 / (Real.log H)^a := by
    rw [le_div_iff₀ (pow_pos hLpos a), Real.rpow_neg hHpos.le]
    have hmul :
        (H:ℝ)^(0.000002 : ℝ) * (960 * D) * Real.log H * (r5DispU H N)^2 * (r5DispV 1 1 R)^4 *
          (r3Tau (4*H^2) : ℝ) * ((H:ℝ)^(1/200000:ℝ))⁻¹ * (Real.log H)^a =
        ((H:ℝ)^(0.000002 : ℝ) * (960 * D) * (Real.log H)^(a + 1) * (r5DispU H N)^2 * (r5DispV 1 1 R)^4 *
          (r3Tau (4*H^2) : ℝ)) / (H:ℝ)^(1/200000:ℝ) := by
      rw [pow_add, div_eq_mul_inv]
      ring
    rw [hmul, div_le_one (Real.rpow_pos_of_pos hHpos _)]
    exact hbig
  refine (h1.trans_eq h2).trans ?_
  have hrhs : r4V0 H M N Q 1 a = ((M:ℝ) * (N:ℝ)^2 / (Q:ℝ)) * (1 / (Real.log H)^a) := by
    unfold r4V0
    rw [Nat.cast_one, mul_one, mul_one_div, div_div]
  rw [hrhs]
  exact mul_le_mul_of_nonneg_left hfac (by positivity)

theorem price_pay (a : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
      ∀ {M N Q R A K : ℕ}, Fit ε H M N Q R A K →
        (H:ℝ)^(0.000002 : ℝ) * (2 * (120 * Real.log H * price H M N Q R A K D)) ≤
          r4V0 H M N Q 1 a := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [ht.eventually r6_large, r6_slow 1,
    hu.eventually ((tendsto_rpow_atTop r6_ιpos).eventually_ge_atTop (960 * D)),
    hu.eventually (abl_eventually_logPower_mul_le_rpow (a + 1) (C := 1) one_pos r6_ιpos)] with
    k h₀ h₁ h₂ h₃
  intro H M N Q R A K h
  have : R6Large H := h₀
  exact price_pay_at hD h h₁ h₂ (by simpa only [Function.comp_apply, one_mul] using h₃)

end MR.Rates
end
