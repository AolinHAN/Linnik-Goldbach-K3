import Mathlib
import Conjectures.Goldbach.LinnikK3GrhOutsideL2Mass.CharacterProjection

open MeasureTheory Finset
open scoped Interval

namespace LinnikK3Outside.SteppedVariance

noncomputable section

def SΛ (N : ℕ) : ℝ → ℂ := sharpSum N ArithmeticFunction.vonMangoldt

def E (N d : ℕ) : ℝ → ℂ := sharpSum N (errorCoeff d)

private lemma log_add_one_le {d N : ℕ} (hd : 0 < d) (hdN : d ≤ N) :
    1 + Real.log (d : ℝ) ≤ logScale N := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hd.trans_le hdN
  have hdl : (d : ℝ) ≤ N := by exact_mod_cast hdN
  exact add_le_add_right
    (Real.log_le_log (Nat.cast_pos.mpr hd) (by nlinarith only [hN, hdl, sq_nonneg ((N : ℝ) - 1)])) 1

private lemma ratio_bound {d N : ℕ} (hd : 0 < d) (hdN : d ≤ N) :
    (d : ℝ) / (d.totient : ℝ) ≤ 2 * logScale N := by
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog := Real.log_nonneg hd1
  have hlog' : Real.log (d : ℝ) / Real.log 2 ≤ 2 * Real.log (d : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_right h2 hlog]
  exact (totient_ratio_le d hd).trans (by linarith only [hlog', log_add_one_le hd hdN])

set_option maxHeartbeats 800000 in
/-- Stepped square energy for all positive lengths with total span at most N. -/
private lemma stepped_variance_large (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ N d H : ℕ, 100 ≤ N → 0 < d → 0 < H → d * H ≤ N →
      (∫ t in (0 : ℝ)..1, ‖E N d t * B H (-(d : ℝ) * t)‖ ^ 2) ≤
        C * (N : ℝ) * (H : ℝ) * logScale N ^ 5 := by
  classical
  obtain ⟨C, hC, hchar⟩ := charWindow_mean_square hGRH
  refine ⟨3 * C + 120, by positivity, ?_⟩
  intro N d H hN hd hH hh
  have : NeZero d := ⟨hd.ne'⟩
  let h := d * H
  let L := logScale N
  let φ : ℝ := d.totient
  have hL : 1 ≤ L := one_le_logScale (by omega)
  have hLp : 0 ≤ L := by linarith
  have hφ : 0 < φ := by dsimp [φ]; exact_mod_cast Nat.totient_pos.mpr hd
  have hdN : d ≤ N := (Nat.le_mul_of_pos_right _ hH).trans hh
  have hdh : d ≤ h := Nat.le_mul_of_pos_right _ hH
  have hsum : ∑ s ∈ range (N + h), ∑ r : ZMod d, (window N d H (errorCoeff d) s r) ^ 2 ≤
      (3 / φ) * (∑ χ : DirichletCharacter ℂ d, ∑ s ∈ range (N + h), ‖charWindow χ N h s‖ ^ 2) +
        ((N + h : ℕ) : ℝ) * (3 * (d : ℝ) * ((d : ℝ) / φ) ^ 2 + 48 * Real.log (N : ℝ) ^ 4) := by
    have ht := sum_le_sum (s := range (N + h))
      (fun s hs => window_energy N d H s hN hh hH (mem_range.mp hs))
    change _ ≤ ∑ s ∈ range (N + h),
      ((3 / φ) * (∑ χ : DirichletCharacter ℂ d, ‖charWindow χ N h s‖ ^ 2) +
        3 * (d : ℝ) * ((d : ℝ) / φ) ^ 2 + 48 * Real.log (N : ℝ) ^ 4) at ht
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at ht
    rw [sum_comm (s := range (N + h)) (t := (univ : Finset (DirichletCharacter ℂ d)))] at ht
    exact ht.trans_eq (by ring)
  have hχsum : (3 / φ) * (∑ χ : DirichletCharacter ℂ d, ∑ s ∈ range (N + h),
      ‖charWindow χ N h s‖ ^ 2) ≤ 3 * C * (N : ℝ) * (h : ℝ) * L ^ 5 := by
    calc
      _ ≤ (3 / φ) * ∑ _χ : DirichletCharacter ℂ d, C * (N : ℝ) * (h : ℝ) * L ^ 5 :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun χ _ => hchar N d h χ hdh hh) (by positivity)
      _ = _ := by
        have hc : Fintype.card (DirichletCharacter ℂ d) = d.totient := by
          rw [← Nat.card_eq_fintype_card]
          exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
        rw [sum_const, card_univ, nsmul_eq_mul, hc]
        change (3 / φ) * (φ * _) = _
        field_simp [hφ.ne']
  have hm : 3 * (d : ℝ) * ((d : ℝ) / φ) ^ 2 ≤ 12 * (d : ℝ) * L ^ 5 := by
    have hb := ratio_bound hd hdN
    have ht := pow_le_pow_left₀ (show 0 ≤ (d : ℝ) / φ by positivity) hb 2
    have hp : L ^ 2 ≤ L ^ 5 := pow_le_pow_right₀ hL (by decide)
    nlinarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ 3 * (d : ℝ) by positivity),
      mul_le_mul_of_nonneg_left hp (show 0 ≤ 12 * (d : ℝ) by positivity)]
  have hn : 48 * Real.log (N : ℝ) ^ 4 ≤ 48 * (d : ℝ) * L ^ 5 := by
    have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have hlog' : Real.log (N : ℝ) ≤ L := log_le_logScale (by omega) le_rfl
    have ht := (pow_le_pow_left₀ hlog hlog' 4).trans (pow_le_pow_right₀ hL (by decide : 4 ≤ 5))
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith only [ht, mul_le_mul_of_nonneg_right hd1 (show 0 ≤ L ^ 5 by positivity)]
  have hbnd : ((N + h : ℕ) : ℝ) *
        (3 * (d : ℝ) * ((d : ℝ) / φ) ^ 2 + 48 * Real.log (N : ℝ) ^ 4) ≤
      120 * (N : ℝ) * (h : ℝ) * L ^ 5 := by
    have hN2 : ((N + h : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (show N + h ≤ 2 * N by omega)
    have hs : 3 * (d : ℝ) * ((d : ℝ) / φ) ^ 2 + 48 * Real.log (N : ℝ) ^ 4 ≤
        60 * (h : ℝ) * L ^ 5 := by
      have hdr : (d : ℝ) ≤ h := by exact_mod_cast hdh
      nlinarith only [hm, hn, mul_le_mul_of_nonneg_right hdr (show 0 ≤ 60 * L ^ 5 by positivity)]
    have hmult := mul_le_mul hN2 hs (by positivity) (by positivity)
    nlinarith only [hmult]
  have hL2 := (stepped_parseval_le N d H (errorCoeff d) hH).trans hsum
  have hfinal := hL2.trans (add_le_add hχsum hbnd)
  change (d : ℝ) * (∫ t in (0 : ℝ)..1, ‖E N d t * B H (-(d : ℝ) * t)‖ ^ 2) ≤ _ at hfinal
  have hgoal : (d : ℝ) * (∫ t in (0 : ℝ)..1, ‖E N d t * B H (-(d : ℝ) * t)‖ ^ 2) ≤
      (d : ℝ) * ((3 * C + 120) * (N : ℝ) * (H : ℝ) * L ^ 5) := by
    refine hfinal.trans_eq ?_
    dsimp only [h]
    push_cast
    ring
  exact le_of_mul_le_mul_left hgoal (Nat.cast_pos.mpr hd)

private lemma stepped_variance_small (N d H : ℕ) (hN : N < 100) (hd : 0 < d)
    (hH : 0 < H) (hh : d * H ≤ N) :
    (∫ t in (0 : ℝ)..1, ‖E N d t * B H (-(d : ℝ) * t)‖ ^ 2) ≤
      4000000000000 * (N : ℝ) * (H : ℝ) * logScale N ^ 5 := by
  have hdN : d ≤ N := (Nat.le_mul_of_pos_right _ hH).trans hh
  have hHN : H ≤ N := (Nat.le_mul_of_pos_left _ hd).trans hh
  have hφ : (1 : ℝ) ≤ d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hN' : (N : ℝ) ≤ 100 := by exact_mod_cast hN.le
  have htrans (n : ℕ) (hn : n ∈ Icc 1 N) : ‖(errorCoeff d n : ℂ)‖ ≤ 2 * (N : ℝ) := by
    have ⟨hn1, hnN⟩ := mem_Icc.mp hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hΛ := ArithmeticFunction.vonMangoldt_le_log (n := n)
    have hlog := Real.log_le_sub_one_of_pos hnpos
    have hm : 0 ≤ model d n ∧ model d n ≤ (d : ℝ) := by
      unfold model
      split_ifs
      · exact ⟨by positivity, div_le_self (by positivity) hφ⟩
      · exact ⟨le_rfl, by positivity⟩
    rw [Complex.norm_real, Real.norm_eq_abs, errorCoeff]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, abs_of_nonneg hm.1]
    linarith only [hm.2, hΛ, hlog, show (n : ℝ) ≤ N by exact_mod_cast hnN,
      show (d : ℝ) ≤ N by exact_mod_cast hdN]
  have hE (t : ℝ) : ‖E N d t‖ ≤ 2 * (N : ℝ) ^ 2 := by
    unfold E sharpSum
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _n ∈ Icc 1 N, 2 * (N : ℝ) := by
        refine sum_le_sum fun n hn => ?_
        rw [norm_mul, norm_phase, mul_one]
        exact htrans n hn
      _ = _ := by rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
  have hp (t : ℝ) : ‖E N d t * B H (-(d : ℝ) * t)‖ ^ 2 ≤ (4000000000000 : ℝ) := by
    have hbound : ‖E N d t * B H (-(d : ℝ) * t)‖ ≤ (2000000 : ℝ) := by
      rw [norm_mul]
      have hB := norm_B_le H (-(d : ℝ) * t)
      calc
        _ ≤ (2 * (N : ℝ) ^ 2) * (N : ℝ) :=
          mul_le_mul (hE t) (hB.trans (by exact_mod_cast hHN)) (norm_nonneg _) (by positivity)
        _ = 2 * (N : ℝ) ^ 3 := by ring
        _ ≤ 2 * (100 : ℝ) ^ 3 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hN' 3) (by norm_num)
        _ = _ := by norm_num
    exact (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans_eq (by norm_num)
  have hc : Continuous (fun t => ‖E N d t * B H (-(d : ℝ) * t)‖ ^ 2) :=
    (((continuous_sharpSum _ _).mul ((continuous_B _).comp (by fun_prop))).norm.pow 2)
  calc
    _ ≤ ∫ _t in (0 : ℝ)..1, (4000000000000 : ℝ) :=
      intervalIntegral.integral_mono_on (by norm_num) (hc.intervalIntegrable 0 1)
        intervalIntegrable_const (fun t _ => hp t)
    _ = (4000000000000 : ℝ) := by simp
    _ ≤ _ := by
      have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hd.trans_le hdN
      have h2 : (1 : ℝ) ≤ H := by exact_mod_cast hH
      have hl := one_le_logScale (hd.trans_le hdN)
      have h3 : (1 : ℝ) ≤ logScale N ^ 5 := one_le_pow₀ hl
      have h4 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
      nlinarith only [mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 4000000000000)]

/-- The uniform stepped square bound, including spans of length one and small N. -/
theorem stepped_variance (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ N d H : ℕ, 0 < d → 0 < H → d * H ≤ N →
      (∫ t in (0 : ℝ)..1, ‖E N d t * B H (-(d : ℝ) * t)‖ ^ 2) ≤
        C * (N : ℝ) * (H : ℝ) * logScale N ^ 5 := by
  obtain ⟨C, hC, h⟩ := stepped_variance_large hGRH
  refine ⟨C + 4000000000000, by positivity, ?_⟩
  intro N d H hd hH hh
  have hN : 0 < N := (Nat.mul_pos hd hH).trans_le hh
  have hl := one_le_logScale hN
  have widen (A : ℝ) (hA : A ≤ C + 4000000000000) :
      A * (N : ℝ) * (H : ℝ) * logScale N ^ 5 ≤
        (C + 4000000000000) * (N : ℝ) * (H : ℝ) * logScale N ^ 5 := by
    gcongr
  by_cases hN' : 100 ≤ N
  · exact (h N d H hN' hd hH hh).trans (widen _ (by linarith))
  · exact (stepped_variance_small N d H (by omega) hd hH hh).trans (widen _ (by linarith))

theorem bad_set_weighted_variance (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ N d Z : ℕ, 0 < d → 0 < Z → d * Z ≤ N →
      ∀ G : Set ℝ, MeasurableSet G → (∀ t ∈ G, ‖SΛ N t‖ ≤ 2 * ‖E N d t‖) →
      (∫ t in (0 : ℝ)..1, G.indicator (fun t => ‖SΛ N t‖ ^ 2 * ‖B Z ((d : ℝ) * t)‖) t) ≤
        C * (N : ℝ) * logScale N ^ 6 := by
  obtain ⟨C, hC, hvar⟩ := stepped_variance hGRH
  refine ⟨256 * C, by positivity, ?_⟩
  intro N d Z hd hZ hdZ G hG hdom
  have hn0 : 0 < N := (Nat.mul_pos hd hZ).trans_le hdZ
  have hv (H : ℕ) (hH : 0 < H) (hHZ : H ≤ Z) :
      (∫ t in (0 : ℝ)..1, ‖E N d t * B H (-(d : ℝ) * t)‖ ^ 2) ≤
        (C * (N : ℝ) * logScale N ^ 5) * (H : ℝ) :=
    (hvar N d H hd hH ((Nat.mul_le_mul_left d hHZ).trans hdZ)).trans_eq (by ring)
  have hh := dyadic_transfer Z hZ d (SΛ N) (E N d) (continuous_sharpSum _ _)
    (continuous_sharpSum _ _) G hG hdom _ hv
  have hZN : Z ≤ N := (Nat.le_mul_of_pos_left Z hd).trans hdZ
  have hlog : (Nat.log 2 Z : ℝ) + 1 ≤ 2 * logScale N := by
    have hx : (Nat.log 2 Z : ℝ) ≤ Nat.log 2 N := by exact_mod_cast Nat.log_mono_right hZN
    linarith only [hx, count_dyadic_le hn0]
  refine hh.trans ?_
  have hLn := one_le_logScale hn0
  calc
    _ ≤ 128 * (C * (N : ℝ) * logScale N ^ 5) * (2 * logScale N) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by ring

end

end LinnikK3Outside.SteppedVariance
