import Mathlib

open MeasureTheory Finset
open scoped Interval

namespace LinnikK3Outside.SteppedVariance

noncomputable section

def phase (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

lemma phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp] lemma norm_phase (t : ℝ) : ‖phase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma phase_neg (t : ℝ) : phase (-t) = (starRingEnd ℂ) (phase t) := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

def B (H : ℕ) (t : ℝ) : ℂ := ∑ j ∈ range H, phase t ^ j

lemma B_eq_sum (H : ℕ) (t : ℝ) : B H t = ∑ j ∈ range H, phase ((j : ℝ) * t) := by
  unfold B
  refine sum_congr rfl fun j hj => ?_
  clear hj
  induction j with
  | zero => simp [phase]
  | succ j ih =>
    rw [pow_succ, ih, ← phase_add]
    push_cast
    congr 1
    ring

@[simp] lemma norm_B_neg (H : ℕ) (t : ℝ) : ‖B H (-t)‖ = ‖B H t‖ := by
  have h : B H (-t) = (starRingEnd ℂ) (B H t) := by
    simp only [B, phase_neg, map_sum, map_pow]
  rw [h]
  exact Complex.norm_conj _

lemma continuous_B (H : ℕ) : Continuous (B H) := by
  unfold B phase
  fun_prop

lemma norm_B_le (H : ℕ) (t : ℝ) : ‖B H t‖ ≤ (H : ℝ) := by
  exact (norm_sum_le _ _).trans_eq (by simp)

private lemma geom_upper (H : ℕ) (t : ℝ) :
    ‖B H t‖ * ‖phase t - 1‖ ≤ 2 := by
  rw [← norm_mul, B, geom_sum_mul]
  exact (norm_sub_le _ _).trans_eq (by norm_num)

private lemma pow_sub_one_le (t : ℝ) (j : ℕ) :
    ‖phase t ^ j - 1‖ ≤ (j : ℝ) * ‖phase t - 1‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, show phase t ^ j * phase t - 1 =
      phase t ^ j * (phase t - 1) + (phase t ^ j - 1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, norm_phase, one_pow, one_mul, Nat.cast_succ]
    linarith

private lemma half_le_norm_B (H : ℕ) (t : ℝ) (ht : (H : ℝ) * ‖phase t - 1‖ ≤ 1 / 2) :
    (H : ℝ) / 2 ≤ ‖B H t‖ := by
  have hsum : ‖B H t - (H : ℂ)‖ ≤ (H : ℝ) / 2 := by
    unfold B
    rw [show (H : ℂ) = ∑ j ∈ range H, (1 : ℂ) by simp, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ range H, (1 / 2 : ℝ) := by
        refine sum_le_sum fun j hj => (pow_sub_one_le t j).trans ?_
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hj).le) (norm_nonneg _)).trans ht
      _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]
  have hh : ‖(H : ℂ)‖ ≤ ‖B H t‖ + ‖B H t - (H : ℂ)‖ := by
    convert norm_sub_le (B H t) (B H t - (H : ℂ)) using 1
    ring_nf
  simp at hh
  linarith

/-- A sum of normalized dyadic squares majorizes the absolute value of the long geometric sum. -/
theorem dyadic_majorant (Z : ℕ) (_hZ : 0 < Z) (t : ℝ) :
    ‖B Z t‖ ≤ 32 * ∑ k ∈ range (Nat.log 2 Z + 1), ‖B (2 ^ k) t‖ ^ 2 / ((2 ^ k : ℕ) : ℝ) := by
  let K := range (Nat.log 2 Z + 1)
  let δ := ‖phase t - 1‖
  have h0 : 0 ∈ K := by simp [K]
  have hterm (k : ℕ) (hk : k ∈ K) :
      ‖B (2 ^ k) t‖ ^ 2 / ((2 ^ k : ℕ) : ℝ) ≤
        ∑ j ∈ K, ‖B (2 ^ j) t‖ ^ 2 / ((2 ^ j : ℕ) : ℝ) :=
    single_le_sum (f := fun j : ℕ => ‖B (2 ^ j) t‖ ^ 2 / ((2 ^ j : ℕ) : ℝ))
      (fun _ _ => by positivity) hk
  by_cases hδ : (1 / 2 : ℝ) < δ
  · have hb : ‖B Z t‖ ≤ 4 := by
      have hh := geom_upper Z t
      change ‖B Z t‖ * δ ≤ 2 at hh
      nlinarith only [hh, mul_le_mul_of_nonneg_left hδ.le (norm_nonneg (B Z t))]
    have h1 := hterm 0 h0
    simp only [pow_zero, Nat.cast_one, div_one, show B 1 t = 1 by simp [B], norm_one, one_pow] at h1
    exact hb.trans (by linarith only [h1])
  · have hδ' : δ ≤ 1 / 2 := le_of_not_gt hδ
    let D := K.filter (fun k => (((2 ^ k : ℕ) : ℝ)) * δ ≤ 1 / 2)
    have h0D : 0 ∈ D := mem_filter.mpr ⟨h0, by simpa using hδ'⟩
    let k := D.max' ⟨0, h0D⟩
    have hkD : k ∈ D := max'_mem D _
    obtain ⟨hk, hshort⟩ := mem_filter.mp hkD
    let H : ℕ := 2 ^ k
    have hH : (0 : ℝ) < H := by dsimp [H]; positivity
    have hlong : ‖B Z t‖ ≤ 8 * (H : ℝ) := by
      by_cases hnext : Z < 2 ^ (k + 1)
      · have hz : (Z : ℝ) ≤ 2 * (H : ℝ) := by
          rw [pow_succ] at hnext
          exact_mod_cast (by simpa [H, mul_comm 2] using hnext.le : Z ≤ 2 * H)
        linarith only [norm_B_le Z t, hz, hH]
      · have hk1 : k + 1 ∈ K := mem_range.mpr (Nat.lt_succ_of_le
          (Nat.le_log_of_pow_le (by decide) (le_of_not_gt hnext)))
        have hb : (1 / 2 : ℝ) < 2 * (H : ℝ) * δ := by
          by_contra! h
          have hm : k + 1 ∈ D := mem_filter.mpr ⟨hk1, by
            simpa only [pow_succ, Nat.cast_mul, Nat.cast_ofNat, mul_comm, H] using h⟩
          exact (Nat.not_succ_le_self k) (le_max' D _ hm)
        have h1 := geom_upper Z t
        change ‖B Z t‖ * δ ≤ 2 at h1
        by_contra! h
        have hδpos : 0 < δ := by
          by_contra! hn
          have hp := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ 2 * H by positivity) hn
          linarith only [hp, hb]
        have hh := mul_lt_mul_of_pos_right h hδpos
        nlinarith only [hb, h1, hh]
    have hlower := half_le_norm_B H t hshort
    have hsq : (H : ℝ) / 4 ≤ ‖B H t‖ ^ 2 / (H : ℝ) := by
      rw [le_div_iff₀ hH]
      nlinarith only [pow_le_pow_left₀ (show (0 : ℝ) ≤ (H : ℝ) / 2 by positivity) hlower 2]
    exact hlong.trans (by linarith only [hsq, hterm k hk])

/-- The weighted integral on a high-amplitude subset is bounded by the stepped variances. -/
theorem dyadic_transfer (Z : ℕ) (hZ : 0 < Z) (d : ℕ) (S E : ℝ → ℂ)
    (hS : Continuous S) (hE : Continuous E) (G : Set ℝ) (hG : MeasurableSet G)
    (hdom : ∀ t ∈ G, ‖S t‖ ≤ 2 * ‖E t‖) (C : ℝ)
    (hvar : ∀ H : ℕ, 0 < H → H ≤ Z →
      (∫ t in (0 : ℝ)..1, ‖E t * B H (-(d : ℝ) * t)‖ ^ 2) ≤ C * (H : ℝ)) :
    (∫ t in (0 : ℝ)..1, G.indicator (fun t => ‖S t‖ ^ 2 * ‖B Z ((d : ℝ) * t)‖) t)
      ≤ 128 * C * ((Nat.log 2 Z : ℝ) + 1) := by
  let K := range (Nat.log 2 Z + 1)
  let W (k : ℕ) (t : ℝ) := ‖E t * B (2 ^ k) (-(d : ℝ) * t)‖ ^ 2 / ((2 ^ k : ℕ) : ℝ)
  have hW (k : ℕ) : Continuous (W k) := by
    dsimp only [W]
    exact ((hE.mul ((continuous_B _).comp (by fun_prop))).norm.pow 2).div_const _
  have hSz : Continuous (fun t : ℝ => ‖S t‖ ^ 2 * ‖B Z ((d : ℝ) * t)‖) :=
    (hS.norm.pow 2).mul (((continuous_B _).comp (by fun_prop)).norm)
  have hI : IntervalIntegrable (G.indicator (fun t => ‖S t‖ ^ 2 * ‖B Z ((d : ℝ) * t)‖))
      volume (0 : ℝ) 1 :=
    ⟨(hSz.intervalIntegrable 0 1).1.indicator hG, (hSz.intervalIntegrable 0 1).2.indicator hG⟩
  have hF : Continuous (fun t : ℝ => 128 * ∑ k ∈ K, W k t) := by fun_prop
  have hpoint (t : ℝ) : G.indicator (fun t => ‖S t‖ ^ 2 * ‖B Z ((d : ℝ) * t)‖) t ≤
      128 * ∑ k ∈ K, W k t := by
    by_cases ht : t ∈ G
    · rw [Set.indicator_of_mem ht]
      have hfirst := pow_le_pow_left₀ (norm_nonneg _) (hdom t ht) 2
      have hsecond := dyadic_majorant Z hZ ((d : ℝ) * t)
      refine (mul_le_mul hfirst hsecond (norm_nonneg _) (sq_nonneg _)).trans_eq ?_
      simp only [mul_pow, W, norm_mul, neg_mul, norm_B_neg, Finset.mul_sum]
      refine sum_congr rfl fun k _ => ?_
      ring
    · rw [Set.indicator_of_notMem ht]
      exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => by positivity)
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, 128 * ∑ k ∈ K, W k t :=
      intervalIntegral.integral_mono_on (by norm_num) hI (hF.intervalIntegrable 0 1) (fun t _ => hpoint t)
    _ = 128 * ∑ k ∈ K, ∫ t in (0 : ℝ)..1, W k t := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
      exact fun k _ => (hW k).intervalIntegrable 0 1
    _ ≤ 128 * ∑ _k ∈ K, C := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun k hk => ?_) (by norm_num)
      have hH : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
      have hk' : k ≤ Nat.log 2 Z := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hle : 2 ^ k ≤ Z := (Nat.le_log_iff_pow_le (by decide) hZ.ne').mp hk'
      simp only [W, intervalIntegral.integral_div]
      exact (div_le_iff₀ hH).mpr (hvar _ (by positivity) hle)
    _ = _ := by simp [K, nsmul_eq_mul]; ring

end

end LinnikK3Outside.SteppedVariance
