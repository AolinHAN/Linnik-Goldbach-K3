import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrTailDefs
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.LandreauShiu

/-! Divisor moments on both sides of a moving integer. -/
noncomputable section
open Finset Filter
namespace MR

private theorem shifts_in_interval {r : ℕ} (hr : 1 ≤ r) (H : ℕ) (a : ℤ) :
    (∑ n ∈ Icc 1 (6*H), (((n:ℤ)-a).natAbs.divisors.card:ℝ)^r) ≤
      2 * ∑ m ∈ Ioc (a.natAbs - 7*H) (a.natAbs - 7*H + 14*H), (m.divisors.card:ℝ)^r := by
  let f (m : ℕ) := (m.divisors.card:ℝ)^r
  let g (n : ℕ) := ((n:ℤ) - a).natAbs
  let S := (Icc 1 (6*H)).filter fun n : ℕ => (n:ℤ) ≠ a
  let U := Ioc (a.natAbs - 7*H) (a.natAbs - 7*H + 14*H)
  have hg (s : Finset ℕ) (hs : s ⊆ S) (hi : Set.InjOn g ↑s) :
      (∑ n ∈ s, f (g n)) ≤ ∑ m ∈ U, f m := by
    rw [← sum_image hi]
    apply sum_le_sum_of_subset_of_nonneg
    · intro m hm
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
      obtain ⟨hn, ha⟩ := mem_filter.mp (hs hn)
      obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
      exact mem_Ioc.mpr (by unfold g; omega)
    · intro m _ _
      unfold f
      positivity
  have he : (∑ n ∈ S, f (g n)) = ∑ n ∈ Icc 1 (6*H), f (g n) := by
    apply sum_filter_of_ne
    intro n _ hn he
    apply hn
    simp [f, g, he, zero_pow (show r ≠ 0 by omega)]
  change (∑ n ∈ Icc 1 (6*H), f (g n)) ≤ 2 * ∑ m ∈ U, f m
  rw [← he, ← sum_filter_add_sum_filter_not S (fun n : ℕ => (n:ℤ) < a), two_mul]
  apply add_le_add
  · apply hg _ (filter_subset _ _)
    intro m hm n hn h
    have hm' := (mem_filter.mp hm).2
    have hn' := (mem_filter.mp hn).2
    unfold g at h
    omega
  · apply hg _ (filter_subset _ _)
    intro m hm n hn h
    have hm' := (mem_filter.mp hm).2
    have hn' := (mem_filter.mp hn).2
    unfold g at h
    omega

private theorem short_to_shift {r : ℕ} (hr : 1 ≤ r)
    (hshort : ∃ (C : ℝ) (κ : ℕ), 0 < C ∧
      ∀ (Y Δ : ℝ), 0 ≤ Y → 1 ≤ Δ → (Y + Δ) ^ ((1 : ℝ) / 4) ≤ Δ →
        ∑ n ∈ Ioc ⌊Y⌋₊ ⌊Y + Δ⌋₊, ((n.divisors.card : ℝ) ^ r) ≤
          C * Δ * (Real.log (2 * (Y + Δ) + 2)) ^ κ) :
    ∃ D : ℕ, ShiftBound r D := by
  obtain ⟨C, j, hC, hs⟩ := hshort
  refine ⟨j+1, ?_⟩
  unfold ShiftBound
  filter_upwards [eventually_ge_atTop (16:ℕ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (28 * C * 4^j))] with H hH hlog
  change 28 * C * 4^j ≤ Real.log H at hlog
  intro a ha
  let Y := a.natAbs - 7*H
  have hh : (16:ℝ) ≤ H := by exact_mod_cast hH
  have hy : (Y:ℝ) ≤ (H:ℝ)^2 := by
    exact_mod_cast (Nat.sub_le a.natAbs (7*H)).trans ha
  have hhi : 2 * ((Y:ℝ) + 14*H) + 2 ≤ (H:ℝ)^4 := by
    nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (H:ℝ)),
      mul_le_mul_of_nonneg_right hh (show (0 : ℝ) ≤ H by positivity),
      mul_le_mul_of_nonneg_right hh (show 0 ≤ (H:ℝ)^3 by positivity)]
  have hroot : ((Y:ℝ) + 14*H)^((1:ℝ)/4) ≤ 14*H := by
    calc
      _ ≤ ((H:ℝ)^4)^((1:ℝ)/4) :=
        Real.rpow_le_rpow (by positivity) (by linarith [(show (0:ℝ) ≤ Y by positivity)]) (by norm_num)
      _ = (H:ℝ) := by
        rw [← Real.rpow_natCast_mul (by positivity)]
        norm_num
      _ ≤ _ := by linarith
  have hlog' : Real.log (2*((Y:ℝ)+14*H)+2) ≤ 4 * Real.log H := by
    simpa using Real.log_le_log (by positivity) hhi
  have hsmall := hs (Y:ℝ) (14*H) (by positivity) (by linarith) hroot
  rw [Nat.floor_natCast, show (Y:ℝ)+14*H = ((Y+14*H:ℕ):ℝ) by push_cast; rfl,
    Nat.floor_natCast] at hsmall
  push_cast at hsmall
  have hz := Real.log_natCast_nonneg H
  refine (shifts_in_interval hr H a).trans ?_
  calc
    _ ≤ 2 * (C * (14*H) * Real.log (2*((Y:ℝ)+14*H)+2)^j) :=
      mul_le_mul_of_nonneg_left hsmall (by norm_num)
    _ ≤ 2 * (C * (14*H) * (4 * Real.log H)^j) := by
      gcongr
      exact Real.log_nonneg (by linarith [(show (0:ℝ) ≤ Y by positivity)])
    _ = ((H:ℝ) * Real.log H ^ j) * (28 * C * 4^j) := by rw [mul_pow]; ring
    _ ≤ ((H:ℝ) * Real.log H ^ j) * Real.log H :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by rw [pow_succ, mul_assoc]

theorem shift_moment (r : ℕ) (hr : 1 ≤ r) : ∃ D : ℕ, ShiftBound r D :=
  short_to_shift hr (FouvryRadziwillComp.sum_tau_pow_Ioc_short r hr)

theorem shift_bound (r : ℕ) (hr : 1 ≤ r) : ShiftBound r (shiftLoss r) :=
  Nat.sInf_mem (s := {D | ShiftBound r D}) (shift_moment r hr)

theorem mixed_shift_moment (j k : ℕ) (hjk : 1 ≤ j+k) :
    ∀ᶠ H : ℕ in atTop, ∀ a : ℤ, a.natAbs ≤ H^2 →
      (∑ n ∈ Icc 1 (6*H), (n.divisors.card:ℝ)^j * (((n:ℤ)-a).natAbs.divisors.card:ℝ)^k) ≤
        (H:ℝ) * Real.log H ^ (shiftLoss (j+k)+1) := by
  have hs := shift_bound (j+k) hjk
  unfold ShiftBound at hs
  filter_upwards [hs, (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (2 : ℝ))] with H hm hl
  change 2 ≤ Real.log H at hl
  intro a ha
  have hnn := Real.log_natCast_nonneg H
  have hz : (∑ n ∈ Icc 1 (6*H), (n.divisors.card:ℝ)^(j+k)) ≤
      (H:ℝ) * Real.log H ^ shiftLoss (j+k) := by
    simpa using hm 0 (by simp)
  calc
    _ ≤ ∑ n ∈ Icc 1 (6*H), ((n.divisors.card:ℝ)^(j+k) +
        (((n:ℤ)-a).natAbs.divisors.card:ℝ)^(j+k)) := by
      apply sum_le_sum
      intro n _
      rcases le_total (n.divisors.card:ℝ) (((n:ℤ)-a).natAbs.divisors.card:ℝ) with h|h
      · refine le_add_of_nonneg_of_le (by positivity) ?_
        rw [pow_add]
        gcongr
      · refine le_add_of_le_of_nonneg ?_ (by positivity)
        rw [pow_add]
        gcongr
    _ ≤ (H:ℝ)*Real.log H ^ shiftLoss (j+k) * 2 := by
      rw [sum_add_distrib, mul_two]
      exact add_le_add hz (hm a ha)
    _ ≤ _ := by
      rw [pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hl (by positivity)

theorem shift_five : ∃ D : ℕ, ∀ᶠ H : ℕ in atTop, ∀ {ε : ℝ} {x : Shell}, Site ε H x →
    (∑ n ∈ Icc 1 (6*H), (n.divisors.card:ℝ) * (((n:ℤ)-x.a).natAbs.divisors.card:ℝ)^5) ≤
      (H:ℝ) * Real.log H ^ D := by
  refine ⟨shiftLoss (1+5)+1, ?_⟩
  filter_upwards [mixed_shift_moment 1 5 (by decide)] with H h
  intro ε x hx
  have hg := hx.gate
  unfold Shell.W Shell.L at hg
  simpa only [pow_one] using h x.a (by omega)

end MR
end
