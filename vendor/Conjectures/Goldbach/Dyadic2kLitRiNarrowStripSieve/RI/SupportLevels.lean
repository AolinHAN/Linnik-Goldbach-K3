import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.NarrowStripReduction

namespace Dyadic2k.RI

open Filter

theorem half_le_nat_floor {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have h1 : (1 : ℕ) ≤ ⌊x⌋₊ := (Nat.le_floor_iff (zero_le_one.trans hx)).mpr (by exact_mod_cast hx)
  have h1' : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h1
  have hf := Nat.lt_floor_add_one x
  linarith

theorem floored_power_product_lower {H : ℝ} (hH : 1 ≤ H) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    H ^ (x + y) / 4 ≤ ((⌊H ^ x⌋₊ * ⌊H ^ y⌋₊ : ℕ) : ℝ) := by
  have hp : 0 < H := zero_lt_one.trans_le hH
  rw [Real.rpow_add hp, Nat.cast_mul]
  calc
    _ = (H ^ x / 2) * (H ^ y / 2) := by ring
    _ ≤ _ := mul_le_mul (half_le_nat_floor (Real.one_le_rpow hH hx))
      (half_le_nat_floor (Real.one_le_rpow hH hy)) (by positivity) (by positivity)

theorem dyadicCast_tendsto_atTop : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)

noncomputable def dyadicFloorPower (e : ℝ) (k : ℕ) : ℕ := ⌊((2 ^ k : ℕ) : ℝ) ^ e⌋₊

theorem dyadicFloorPower_tendsto {s : ℝ} (hs : 0 < s) :
    Tendsto (dyadicFloorPower s) atTop atTop := by
  have hpow := (tendsto_rpow_atTop hs).comp dyadicCast_tendsto_atTop
  refine tendsto_atTop.2 (fun n => ?_)
  filter_upwards [hpow.eventually_ge_atTop (n : ℝ)] with k hk
  change (n : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ s at hk
  exact (Nat.le_floor_iff (by positivity)).mpr hk

/-- A fixed slack in the exponent absorbs the dyadic-box constant and both
    floor operations uniformly over every allowed split. -/
theorem eventually_split_support_budget (C d : ℝ) (hd : d < 14 / 25) :
    ∀ᶠ k : ℕ in atTop, ∀ x : ℝ, 0 ≤ x → x ≤ 14 / 25 → ∀ m : ℕ,
      (m : ℝ) ≤ C * (((2 ^ k : ℕ) : ℝ) ^ d) →
      m ≤ ⌊((2 ^ k : ℕ) : ℝ) ^ x⌋₊ * ⌊((2 ^ k : ℕ) : ℝ) ^ (14 / 25 - x)⌋₊ := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hd)).comp dyadicCast_tendsto_atTop
  filter_upwards [ht.eventually_ge_atTop (4 * C)] with k hk
  intro x hx hx' m hm
  let H : ℝ := (2 ^ k : ℕ)
  have hp : 1 ≤ H := by
    dsimp [H]
    exact_mod_cast (show 1 ≤ (2 : ℕ) ^ k from one_le_pow₀ (by norm_num))
  have hH0 : 0 < H := zero_lt_one.trans_le hp
  have hmain : C * H ^ d ≤ H ^ (14 / 25 : ℝ) / 4 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    calc
      _ = (4 * C) * H ^ d := by ring
      _ ≤ H ^ (14 / 25 - d) * H ^ d := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = _ := by rw [← Real.rpow_add hH0]; congr 1; ring
  have hfloor := floored_power_product_lower hp hx (sub_nonneg.mpr hx')
  rw [show x + (14 / 25 - x : ℝ) = 14 / 25 by ring] at hfloor
  exact_mod_cast hm.trans (hmain.trans hfloor)

/-- An upper-switch bin and the auxiliary small primes fit into the left
    factor at the smallest allowed split when their total exponent is below .332. -/
theorem eventually_left_support_budget (C d : ℝ) (hd : d < 332 / 1000) :
    ∀ᶠ k : ℕ in atTop, ∀ x : ℝ, 332 / 1000 ≤ x → ∀ m : ℕ,
      (m : ℝ) ≤ C * (((2 ^ k : ℕ) : ℝ) ^ d) → m ≤ ⌊((2 ^ k : ℕ) : ℝ) ^ x⌋₊ := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hd)).comp dyadicCast_tendsto_atTop
  filter_upwards [ht.eventually_ge_atTop (2 * C)] with k hk
  intro x hx m hm
  let H : ℝ := (2 ^ k : ℕ)
  have hp : 1 ≤ H := by
    dsimp [H]
    exact_mod_cast (show 1 ≤ (2 : ℕ) ^ k from one_le_pow₀ (by norm_num))
  have hH0 : 0 < H := zero_lt_one.trans_le hp
  have hmain : C * H ^ d ≤ H ^ (332 / 1000 : ℝ) / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      _ = (2 * C) * H ^ d := by ring
      _ ≤ H ^ (332 / 1000 - d) * H ^ d := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = _ := by rw [← Real.rpow_add hH0]; congr 1; ring
  have hpow : H ^ (332 / 1000 : ℝ) ≤ H ^ x := Real.rpow_le_rpow_of_exponent_le hp hx
  exact_mod_cast hm.trans (hmain.trans ((div_le_div_of_nonneg_right hpow (by norm_num)).trans
    (half_le_nat_floor (Real.one_le_rpow hp ((by norm_num : (0 : ℝ) ≤ 332 / 1000).trans hx)))))

theorem eventually_power_floor_dominates {c d : ℝ} (hc : 0 ≤ c) (hcd : c < d) :
    ∀ᶠ k : ℕ in atTop, ((2 ^ k : ℕ) : ℝ) ^ c ≤ (⌊((2 ^ k : ℕ) : ℝ) ^ d⌋₊ : ℝ) := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hcd)).comp dyadicCast_tendsto_atTop
  filter_upwards [ht.eventually_ge_atTop (2 : ℝ),
    dyadicCast_tendsto_atTop.eventually_ge_atTop (1 : ℝ)] with k hk hH
  let H : ℝ := (2 ^ k : ℕ)
  have h0 : 0 < H := zero_lt_one.trans_le hH
  have hhalf := half_le_nat_floor (Real.one_le_rpow hH (hc.trans hcd.le))
  have hle : H ^ c ≤ H ^ d / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      _ ≤ H ^ c * H ^ (d - c) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = _ := by rw [← Real.rpow_add h0, show c + (d - c) = d by ring]
  exact hle.trans hhalf

theorem eventually_ceil_cutoff_of_level {c s d : ℝ} (hc : 0 ≤ c) (hs : 0 < s) (hcd : c * s < d) :
    ∀ᶠ k : ℕ in atTop, ⌈((2 ^ k : ℕ) : ℝ) ^ c⌉₊ ≤
      ⌈(⌊((2 ^ k : ℕ) : ℝ) ^ d⌋₊ : ℝ) ^ (1 / s)⌉₊ := by
  filter_upwards [eventually_power_floor_dominates (mul_nonneg hc hs.le) hcd,
    dyadicCast_tendsto_atTop.eventually_ge_atTop (1 : ℝ)] with k hk hH
  let H : ℝ := (2 ^ k : ℕ)
  apply Nat.ceil_mono
  have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ H ^ (c * s)) hk (by positivity : 0 ≤ 1 / s)
  rw [← Real.rpow_mul (zero_le_one.trans hH), show c * s * (1 / s) = c by field_simp] at hpow
  exact hpow

end Dyadic2k.RI
