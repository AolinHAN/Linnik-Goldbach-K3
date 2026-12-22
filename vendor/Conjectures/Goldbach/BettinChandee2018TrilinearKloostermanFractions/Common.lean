import Mathlib

open Finset BigOperators

namespace BettinChandee

noncomputable def eC (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

lemma norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

lemma eC_zero : eC 0 = 1 := by
  unfold eC; simp

lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

lemma eC_neg (x : ℝ) : eC (-x) = (eC x)⁻¹ := by
  unfold eC
  rw [← Complex.exp_neg]
  congr 1
  push_cast; ring

lemma eC_sub (x y : ℝ) : eC (x - y) = eC x * eC (-y) := by
  rw [sub_eq_add_neg, eC_add]

lemma star_eC (x : ℝ) : starRingEnd ℂ (eC x) = eC (-x) := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

lemma eC_int (n : ℤ) : eC (n : ℝ) = 1 := by
  unfold eC
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) : ℂ) =
      (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma eC_nat (n : ℕ) : eC (n : ℝ) = 1 := by
  simpa using eC_int (n : ℤ)

lemma eC_eq_of_int_sub {x y : ℝ} {k : ℤ} (h : x - y = k) : eC x = eC y := by
  have hx : x = y + k := by linarith
  rw [hx, eC_add, eC_int, mul_one]

lemma norm_eC_sub_le (x y : ℝ) : ‖eC x - eC y‖ ≤ 2 * Real.pi * |x - y| := by
  have h : eC x - eC y = eC y * (eC (x - y) - 1) := by
    rw [mul_sub, mul_one, ← eC_add]
    congr 1; ring
  rw [h, norm_mul, norm_eC, one_mul]
  unfold eC
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((x - y : ℝ) : ℂ) =
      Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ) := by
    push_cast; ring
  rw [harg]
  have hle := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (x - y))
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  calc
    ‖Complex.exp (Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ)) - 1‖
      ≤ |2 * Real.pi * (x - y)| := hle
    _ = 2 * Real.pi * |x - y| := by rw [abs_mul, abs_of_nonneg hpi]

noncomputable def invVal (m n : ℕ) : ℕ :=
  ZMod.val ((m : ZMod n)⁻¹)

lemma invVal_lt {m n : ℕ} (hn : 1 ≤ n) : invVal m n < n := by
  have : NeZero n := ⟨by omega⟩
  exact ZMod.val_lt _

lemma invVal_mul_modEq {m n : ℕ} (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    m * invVal m n ≡ 1 [MOD n] := by
  have : NeZero n := ⟨by omega⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  have hunit : IsUnit (m : ZMod n) := (ZMod.isUnit_iff_coprime m n).mpr hcop
  simpa [invVal, ZMod.natCast_zmod_val] using ZMod.mul_inv_of_unit (m : ZMod n) hunit

lemma invVal_eq_of_modEq {m₁ m₂ n : ℕ} (h : m₁ ≡ m₂ [MOD n]) :
    invVal m₁ n = invVal m₂ n := by
  unfold invVal
  have hz : (m₁ : ZMod n) = (m₂ : ZMod n) := (ZMod.natCast_eq_natCast_iff m₁ m₂ n).mpr h
  rw [hz]

lemma invVal_mul_mod {a b n : ℕ} (hn : 1 ≤ n) (ha : Nat.Coprime a n) (hb : Nat.Coprime b n) :
    invVal (a * b) n ≡ invVal a n * invVal b n [MOD n] := by
  have : NeZero n := ⟨by omega⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  have hua : IsUnit (a : ZMod n) := (ZMod.isUnit_iff_coprime a n).mpr ha
  have hub : IsUnit (b : ZMod n) := (ZMod.isUnit_iff_coprime b n).mpr hb
  obtain ⟨ua, hua_eq⟩ := hua
  obtain ⟨ub, hub_eq⟩ := hub
  simp only [invVal, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [← hua_eq, ← hub_eq]
  change ((↑(ua * ub) : ZMod n)⁻¹) = (↑ua : ZMod n)⁻¹ * (↑ub : ZMod n)⁻¹
  rw [ZMod.inv_coe_unit, ZMod.inv_coe_unit, ZMod.inv_coe_unit, mul_inv, Units.val_mul]

lemma eC_invVal_congr_num {a₁ a₂ : ℤ} {m n : ℕ} (hn : 1 ≤ n)
    (h : a₁ ≡ a₂ [ZMOD (n : ℤ)]) :
    eC (((a₁ * (invVal m n : ℤ) : ℤ) : ℝ) / (n : ℝ)) =
      eC (((a₂ * (invVal m n : ℤ) : ℤ) : ℝ) / (n : ℝ)) := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h.symm
  apply eC_eq_of_int_sub (k := k * (invVal m n : ℤ))
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have h1 : (a₁ : ℝ) - (a₂ : ℝ) = (n : ℝ) * (k : ℝ) := by exact_mod_cast hk
  push_cast
  field_simp [hn0]
  have h2 : (invVal m n : ℝ) * ((a₁ : ℝ) - (a₂ : ℝ)) = (invVal m n : ℝ) * ((n : ℝ) * (k : ℝ)) :=
    congrArg (fun x => (invVal m n : ℝ) * x) h1
  linarith only [h2]

lemma reciprocity_two {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    ∃ k : ℤ, (invVal m n : ℝ) / (n : ℝ) + (invVal n m : ℝ) / (m : ℝ) -
      1 / ((m : ℝ) * (n : ℝ)) = k := by
  have H : 1 ≡ m * invVal m n + n * invVal n m [MOD m * n] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
    constructor
    · rw [add_comm, Nat.modEq_add_modulus_mul_iff]
      exact (invVal_mul_modEq hm hcop.symm).symm
    · rw [Nat.modEq_add_modulus_mul_iff]
      exact (invVal_mul_modEq hn hcop).symm
  obtain ⟨z, hz⟩ := Nat.modEq_iff_dvd.mp H
  refine ⟨z, ?_⟩
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hzR : ((m : ℝ) * (invVal m n : ℝ) + (n : ℝ) * (invVal n m : ℝ)) - 1 =
      (m : ℝ) * (n : ℝ) * (z : ℝ) := by exact_mod_cast hz
  field_simp [hm0, hn0]
  linarith only [hzR]

lemma eC_reciprocity_two {m n : ℕ} (a : ℤ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    eC (((a * (invVal m n : ℤ) : ℤ) : ℝ) / (n : ℝ)) =
      eC ((((-a) * (invVal n m : ℤ) : ℤ) : ℝ) / (m : ℝ)) *
        eC ((a : ℝ) / ((m : ℝ) * (n : ℝ))) := by
  obtain ⟨k, hk⟩ := reciprocity_two hm hn hcop
  rw [← eC_add]
  apply eC_eq_of_int_sub (k := a * k)
  have h1 : (a : ℝ) * ((invVal m n : ℝ) / (n : ℝ) + (invVal n m : ℝ) / (m : ℝ) -
      1 / ((m : ℝ) * (n : ℝ))) = (a : ℝ) * (k : ℝ) := by rw [hk]
  push_cast
  have h2 : (a : ℝ) * (invVal m n : ℝ) / (n : ℝ) -
      (-(a : ℝ) * (invVal n m : ℝ) / (m : ℝ) + (a : ℝ) / ((m : ℝ) * (n : ℝ))) =
      (a : ℝ) * ((invVal m n : ℝ) / (n : ℝ) + (invVal n m : ℝ) / (m : ℝ) -
        1 / ((m : ℝ) * (n : ℝ))) := by ring
  linarith only [h1, h2]

lemma crt_inv_split {α β γ : ℕ} (_hα : 1 ≤ α) (hβ : 1 ≤ β) (hγ : 1 ≤ γ)
    (hβγ : Nat.Coprime β γ) (hαβγ : Nat.Coprime α (β * γ)) :
    ∃ k : ℤ, (invVal α (β * γ) : ℝ) / ((β * γ : ℕ) : ℝ) -
      (invVal (α * β) γ : ℝ) / (γ : ℝ) - (invVal (α * γ) β : ℝ) / (β : ℝ) = k := by
  have hαβ : Nat.Coprime α β := hαβγ.coprime_mul_right_right
  have hαγ : Nat.Coprime α γ := hαβγ.coprime_mul_left_right
  have h1 : α * invVal α (β * γ) ≡ α * (β * invVal (α * β) γ + γ * invVal (α * γ) β) [MOD β * γ] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul hβγ).mp
    constructor
    · have ha1 : α * invVal α (β * γ) ≡ 1 [MOD β] :=
        (invVal_mul_modEq (Nat.mul_pos hβ hγ) hαβγ).of_dvd (dvd_mul_right β γ)
      have ha2 : α * (β * invVal (α * β) γ + γ * invVal (α * γ) β) ≡
          (α * γ) * invVal (α * γ) β [MOD β] := by
        have : α * (β * invVal (α * β) γ + γ * invVal (α * γ) β) =
            (α * γ) * invVal (α * γ) β + β * (α * invVal (α * β) γ) := by ring
        rw [this]
        exact (Nat.modEq_add_modulus_mul_iff.mpr Nat.ModEq.rfl).symm
      have ha3 : (α * γ) * invVal (α * γ) β ≡ 1 [MOD β] :=
        invVal_mul_modEq hβ (hαβ.mul_left hβγ.symm)
      exact ha1.trans (ha3.symm.trans ha2.symm)
    · have hb1 : α * invVal α (β * γ) ≡ 1 [MOD γ] :=
        (invVal_mul_modEq (Nat.mul_pos hβ hγ) hαβγ).of_dvd (dvd_mul_left γ β)
      have hb2 : α * (β * invVal (α * β) γ + γ * invVal (α * γ) β) ≡
          (α * β) * invVal (α * β) γ [MOD γ] := by
        have : α * (β * invVal (α * β) γ + γ * invVal (α * γ) β) =
            (α * β) * invVal (α * β) γ + γ * (α * invVal (α * γ) β) := by ring
        rw [this]
        exact (Nat.modEq_add_modulus_mul_iff.mpr Nat.ModEq.rfl).symm
      have hb3 : (α * β) * invVal (α * β) γ ≡ 1 [MOD γ] :=
        invVal_mul_modEq hγ (hαγ.mul_left hβγ)
      exact hb1.trans (hb3.symm.trans hb2.symm)
  have hcancel : invVal α (β * γ) ≡ β * invVal (α * β) γ + γ * invVal (α * γ) β [MOD β * γ] :=
    Nat.ModEq.cancel_left_of_coprime hαβγ.symm h1
  obtain ⟨z, hz⟩ := Nat.modEq_iff_dvd.mp hcancel.symm
  refine ⟨z, ?_⟩
  have hβ0 : (β : ℝ) ≠ 0 := by positivity
  have hγ0 : (γ : ℝ) ≠ 0 := by positivity
  have hzR : (invVal α (β * γ) : ℝ) -
      ((β : ℝ) * (invVal (α * β) γ : ℝ) + (γ : ℝ) * (invVal (α * γ) β : ℝ)) =
      (β : ℝ) * (γ : ℝ) * (z : ℝ) := by exact_mod_cast hz
  push_cast
  field_simp [hβ0, hγ0]
  linarith only [hzR]

lemma reciprocity_three {α β γ : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hγ : 1 ≤ γ)
    (hαβ : Nat.Coprime α β) (hαγ : Nat.Coprime α γ) (hβγ : Nat.Coprime β γ) :
    ∃ k : ℤ, (invVal (α * γ) β : ℝ) / (β : ℝ) + (invVal (β * γ) α : ℝ) / (α : ℝ) +
      (invVal (α * β) γ : ℝ) / (γ : ℝ) - 1 / ((α : ℝ) * (β : ℝ) * (γ : ℝ)) = k := by
  obtain ⟨k₁, hk₁⟩ := reciprocity_two hα (Nat.mul_pos hβ hγ) (hαβ.mul_right hαγ)
  obtain ⟨k₂, hk₂⟩ := crt_inv_split hα hβ hγ hβγ (hαβ.mul_right hαγ)
  refine ⟨k₁ - k₂, ?_⟩
  have heq : invVal (β * γ) α = invVal (β * γ) α := rfl
  have hcast : ((β * γ : ℕ) : ℝ) = (β : ℝ) * (γ : ℝ) := by push_cast; ring
  have hk₁' : (invVal α (β * γ) : ℝ) / ((β * γ : ℕ) : ℝ) + (invVal (β * γ) α : ℝ) / (α : ℝ) -
      1 / ((α : ℝ) * (β : ℝ) * (γ : ℝ)) = (k₁ : ℝ) := by
    rw [hcast] at hk₁ ⊢
    convert hk₁ using 1; ring
  push_cast
  linarith only [hk₁', hk₂]

noncomputable def dyadic (X : ℝ) : Finset ℕ :=
  Finset.Ioc ⌊X / 2⌋₊ ⌊X⌋₊

lemma dyadic_pos {X : ℝ} {n : ℕ} (hn : n ∈ dyadic X) : 1 ≤ n := by
  have h := (Finset.mem_Ioc.mp hn).1
  omega

lemma dyadic_le {X : ℝ} (hX : 0 ≤ X) {n : ℕ} (hn : n ∈ dyadic X) : (n : ℝ) ≤ X :=
  (Nat.le_floor_iff hX).mp (Finset.mem_Ioc.mp hn).2

lemma dyadic_gt_half {X : ℝ} {n : ℕ} (hn : n ∈ dyadic X) : X / 2 < (n : ℝ) := by
  have h1 : ⌊X / 2⌋₊ < n := (Finset.mem_Ioc.mp hn).1
  have h2 : ⌊X / 2⌋₊ + 1 ≤ n := h1
  have h3 : X / 2 < (⌊X / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (X / 2)
  have h4 : ((⌊X / 2⌋₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
  push_cast at h4
  linarith

lemma dyadic_card_le {X : ℝ} (hX : 0 ≤ X) : ((dyadic X).card : ℝ) ≤ X := by
  have hc : (dyadic X).card = ⌊X⌋₊ - ⌊X / 2⌋₊ := Nat.card_Ioc _ _
  have hle : (dyadic X).card ≤ ⌊X⌋₊ := by omega
  calc
    ((dyadic X).card : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast hle
    _ ≤ X := Nat.floor_le hX

lemma dyadic_one : dyadic 1 = {1} := by
  ext n
  simp only [dyadic, Finset.mem_Ioc, Finset.mem_singleton]
  have h1 : ⌊(1 : ℝ) / 2⌋₊ = 0 := by
    rw [Nat.floor_eq_zero]; norm_num
  have h2 : ⌊(1 : ℝ)⌋₊ = 1 := by norm_num
  rw [h1, h2]
  omega

noncomputable def l2Norm (S : Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (∑ n ∈ S, ‖f n‖ ^ 2)

lemma l2Norm_nonneg (S : Finset ℕ) (f : ℕ → ℂ) : 0 ≤ l2Norm S f :=
  Real.sqrt_nonneg _

lemma l2Norm_sq (S : Finset ℕ) (f : ℕ → ℂ) :
    (l2Norm S f) ^ 2 = ∑ n ∈ S, ‖f n‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma l2Norm_mono {S T : Finset ℕ} (hST : S ⊆ T) (f : ℕ → ℂ) :
    l2Norm S f ≤ l2Norm T f :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg hST fun _ _ _ => sq_nonneg _)

lemma sum_norm_le_sqrt_card_mul_l2Norm (S : Finset ℕ) (f : ℕ → ℂ) :
    ∑ n ∈ S, ‖f n‖ ≤ Real.sqrt (S.card : ℝ) * l2Norm S f := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun n => ‖f n‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have h1 : 0 ≤ ∑ n ∈ S, ‖f n‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h2 : 0 ≤ Real.sqrt (S.card : ℝ) * l2Norm S f :=
    mul_nonneg (Real.sqrt_nonneg _) (l2Norm_nonneg _ _)
  nlinarith [sq_nonneg (∑ n ∈ S, ‖f n‖), Real.sq_sqrt (Nat.cast_nonneg S.card),
    l2Norm_sq S f, mul_pow (Real.sqrt (S.card : ℝ)) (l2Norm S f) 2]

lemma sum_norm_le_sqrt_X_mul_l2Norm {X : ℝ} (hX : 0 ≤ X) (f : ℕ → ℂ) :
    ∑ n ∈ dyadic X, ‖f n‖ ≤ Real.sqrt X * l2Norm (dyadic X) f := by
  calc
    ∑ n ∈ dyadic X, ‖f n‖ ≤ Real.sqrt ((dyadic X).card : ℝ) * l2Norm (dyadic X) f :=
      sum_norm_le_sqrt_card_mul_l2Norm _ _
    _ ≤ Real.sqrt X * l2Norm (dyadic X) f :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (dyadic_card_le hX)) (l2Norm_nonneg _ _)

private lemma divisor_prime_pow_le {ε : ℝ} (hε : 0 < ε) (p k : ℕ) (hp : p.Prime) :
    ((k + 1 : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ) ^ ε ≤
      if (p : ℝ) ^ ε < 2 then 2 / (ε * Real.log 2) else 1 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hpow : ((p ^ k : ℕ) : ℝ) ^ ε = ((p : ℝ) ^ ε) ^ k := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul hp_pos.le,
      mul_comm, Real.rpow_mul hp_pos.le, Real.rpow_natCast]
  rw [hpow]
  split_ifs with hlt
  · have hlogp : Real.log 2 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp2
    have hpe : Real.exp (ε * Real.log 2) ≤ (p : ℝ) ^ ε := by
      rw [Real.rpow_def_of_pos hp_pos]
      exact Real.exp_le_exp.mpr (by nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
    have hbase : 0 < ε * Real.log 2 := mul_pos hε (Real.log_pos (by norm_num))
    have hpow_ge : Real.exp ((k : ℝ) * (ε * Real.log 2)) ≤ ((p : ℝ) ^ ε) ^ k := by
      calc
        Real.exp ((k : ℝ) * (ε * Real.log 2)) = (Real.exp (ε * Real.log 2)) ^ k := by
          rw [← Real.exp_nat_mul]
        _ ≤ ((p : ℝ) ^ ε) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le hpe k
    have hexp_ge : 1 + (k : ℝ) * (ε * Real.log 2) ≤ Real.exp ((k : ℝ) * (ε * Real.log 2)) := by
      linarith [Real.add_one_le_exp ((k : ℝ) * (ε * Real.log 2))]
    have hden_pos : 0 < ((p : ℝ) ^ ε) ^ k := pow_pos (Real.rpow_pos_of_pos hp_pos ε) k
    rw [div_le_iff₀ hden_pos]
    have h1 : (2 : ℝ) / (ε * Real.log 2) * (1 + (k : ℝ) * (ε * Real.log 2)) =
        2 / (ε * Real.log 2) + 2 * (k : ℝ) := by
      field_simp [hbase.ne']
    have h2 : 1 ≤ 2 / (ε * Real.log 2) := by
      have hlog2_lt : ε * Real.log 2 < 1 := by
        have h1' : (p : ℝ) ^ ε < 2 := hlt
        have h2' : (2 : ℝ) ^ ε ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hp2 hε.le
        have h3' : (2 : ℝ) ^ ε < 2 := lt_of_le_of_lt h2' h1'
        have h4' : ε * Real.log 2 < Real.log 2 := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at h3'
          have := Real.log_lt_log (Real.exp_pos _) h3'
          rw [Real.log_exp] at this; linarith
        have hlog2_le : Real.log 2 < 1 := by
          have := Real.log_two_lt_d9; linarith
        linarith
      rw [le_div_iff₀ hbase]; linarith
    have hk_le : ((k + 1 : ℕ) : ℝ) ≤ 2 / (ε * Real.log 2) + 2 * (k : ℝ) := by
      push_cast; linarith
    have h3 : 2 / (ε * Real.log 2) * (1 + (k : ℝ) * (ε * Real.log 2)) ≤
        2 / (ε * Real.log 2) * ((p : ℝ) ^ ε) ^ k :=
      mul_le_mul_of_nonneg_left (hexp_ge.trans hpow_ge) (by positivity)
    linarith
  · push Not at hlt
    have hden_pos : 0 < ((p : ℝ) ^ ε) ^ k := pow_pos (Real.rpow_pos_of_pos hp_pos ε) k
    rw [div_le_one hden_pos]
    have h2k : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
      have : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
      exact_mod_cast this
    calc
      ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := h2k
      _ ≤ ((p : ℝ) ^ ε) ^ k := pow_le_pow_left₀ (by norm_num) hlt k

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (y : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

theorem divisor_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ((Nat.divisors n).card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let B : ℕ := ⌈Real.exp (Real.log 2 / ε)⌉₊ + 1
  let K : ℝ := max 1 (2 / (ε * Real.log 2))
  refine ⟨K ^ B, by positivity, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hcard : (Nat.divisors n).card =
      ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
    rw [Nat.card_divisors hn0]
  have hn_prod : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ) := by
    have h := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod] at h
    exact_mod_cast h.symm
  have hn_rpow : (n : ℝ) ^ ε =
      ∏ p ∈ n.primeFactors, (((p ^ n.factorization p : ℕ) : ℝ) ^ ε) := by
    rw [hn_prod, finset_prod_rpow _ _ _ (fun p _ => by positivity)]
  have hn_rpow_pos : 0 < (n : ℝ) ^ ε := Real.rpow_pos_of_pos (by exact_mod_cast hn) ε
  rw [← div_le_iff₀ hn_rpow_pos, hcard, Nat.cast_prod, hn_rpow, ← Finset.prod_div_distrib]
  have h1 : ∏ p ∈ n.primeFactors,
        (((n.factorization p + 1 : ℕ) : ℝ) / (((p ^ n.factorization p : ℕ) : ℝ) ^ ε)) ≤
      ∏ p ∈ n.primeFactors, (if (p : ℝ) ^ ε < 2 then K else 1) := by
    refine finset_prod_le_prod_nonneg _ _ _ (fun p _ => by positivity) ?_
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hle := divisor_prime_pow_le hε p (n.factorization p) hpp
    split_ifs at hle ⊢
    · exact hle.trans (le_max_right _ _)
    · exact hle
  have hsub : n.primeFactors.filter (fun p : ℕ => (p : ℝ) ^ ε < 2) ⊆ Finset.range B := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hp1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
    rw [Real.rpow_def_of_pos hp_pos] at hp2
    have hlog := Real.log_lt_log (Real.exp_pos _) hp2
    rw [Real.log_exp] at hlog
    have hlogp : Real.log (p : ℝ) < Real.log 2 / ε := (lt_div_iff₀ hε).mpr (by linarith)
    have hplt : (p : ℝ) < Real.exp (Real.log 2 / ε) := by
      rw [← Real.exp_log hp_pos]
      exact Real.exp_lt_exp.mpr hlogp
    have hpleR : (p : ℝ) ≤ (⌈Real.exp (Real.log 2 / ε)⌉₊ : ℝ) :=
      hplt.le.trans (Nat.le_ceil _)
    have hple : p ≤ ⌈Real.exp (Real.log 2 / ε)⌉₊ := by exact_mod_cast hpleR
    exact Finset.mem_range.mpr (by omega)
  have h2 : ∏ p ∈ n.primeFactors, (if (p : ℝ) ^ ε < 2 then K else 1) =
      K ^ (n.primeFactors.filter (fun p : ℕ => (p : ℝ) ^ ε < 2)).card := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have h3 : K ^ (n.primeFactors.filter (fun p : ℕ => (p : ℝ) ^ ε < 2)).card ≤ K ^ B :=
    pow_le_pow_right₀ (le_max_left _ _) ((Finset.card_le_card hsub).trans (by simp))
  exact h1.trans (by rw [h2]; exact h3)

lemma sum_gcd_Icc_le (k : ℕ) (hk : 1 ≤ k) (X : ℕ) :
    ∑ n ∈ Finset.Icc 1 X, (Nat.gcd n k : ℝ) ≤ ((Nat.divisors k).card : ℝ) * (X : ℝ) := by
  have hk0 : k ≠ 0 := by omega
  have h1 : ∀ n ∈ Finset.Icc 1 X, (Nat.gcd n k : ℝ) ≤
      ∑ d ∈ k.divisors, if d ∣ n then (d : ℝ) else 0 := by
    intro n _
    have hmem : Nat.gcd n k ∈ k.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n k, hk0⟩
    calc
      (Nat.gcd n k : ℝ) = if Nat.gcd n k ∣ n then (Nat.gcd n k : ℝ) else 0 := by
        rw [ite_eq_left_iff.mpr (fun h => absurd (Nat.gcd_dvd_left n k) h)]
      _ ≤ ∑ d ∈ k.divisors, if d ∣ n then (d : ℝ) else 0 :=
        Finset.single_le_sum (f := fun d => if d ∣ n then (d : ℝ) else 0)
          (fun d _ => by split_ifs <;> positivity) hmem
  calc
    ∑ n ∈ Finset.Icc 1 X, (Nat.gcd n k : ℝ)
      ≤ ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ k.divisors, if d ∣ n then (d : ℝ) else 0 :=
        Finset.sum_le_sum h1
    _ = ∑ d ∈ k.divisors, (d : ℝ) * (((Finset.Icc 1 X).filter (fun n => d ∣ n)).card : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ d ∈ k.divisors, (X : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        have hsub : (Finset.Icc 1 X).filter (fun n => d ∣ n) ⊆
            (Finset.Icc 1 (X / d)).image (fun q => d * q) := by
          intro n hn
          obtain ⟨hnI, hdn⟩ := Finset.mem_filter.mp hn
          obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hnI
          obtain ⟨q, rfl⟩ := hdn
          refine Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
          · by_contra hq0; push Not at hq0; interval_cases q; simp at hn1
          · exact (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hnX)
        have hcard : ((Finset.Icc 1 X).filter (fun n => d ∣ n)).card ≤ X / d := by
          calc
            ((Finset.Icc 1 X).filter (fun n => d ∣ n)).card
              ≤ ((Finset.Icc 1 (X / d)).image (fun q => d * q)).card := Finset.card_le_card hsub
            _ ≤ (Finset.Icc 1 (X / d)).card := Finset.card_image_le
            _ = X / d := by simp
        have hmul : d * ((Finset.Icc 1 X).filter (fun n => d ∣ n)).card ≤ X :=
          (Nat.mul_le_mul_left d hcard).trans (Nat.mul_div_le X d)
        exact_mod_cast hmul
    _ = ((Nat.divisors k).card : ℝ) * (X : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]

lemma sum_gcd_dyadic_le (k : ℕ) (hk : 1 ≤ k) (A : ℝ) (hA : 0 ≤ A) :
    ∑ a ∈ dyadic A, (Nat.gcd a k : ℝ) ≤ ((Nat.divisors k).card : ℝ) * A := by
  have hsub : dyadic A ⊆ Finset.Icc 1 ⌊A⌋₊ := by
    intro a ha
    exact Finset.mem_Icc.mpr ⟨dyadic_pos ha, (Finset.mem_Ioc.mp ha).2⟩
  calc
    ∑ a ∈ dyadic A, (Nat.gcd a k : ℝ)
      ≤ ∑ a ∈ Finset.Icc 1 ⌊A⌋₊, (Nat.gcd a k : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
    _ ≤ ((Nat.divisors k).card : ℝ) * (⌊A⌋₊ : ℝ) := sum_gcd_Icc_le k hk ⌊A⌋₊
    _ ≤ ((Nat.divisors k).card : ℝ) * A :=
        mul_le_mul_of_nonneg_left (Nat.floor_le hA) (Nat.cast_nonneg _)

lemma sum_gcd_signed_le (k : ℕ) (hk : 1 ≤ k) (X : ℕ) :
    ∑ c ∈ (Finset.Icc (-(X : ℤ)) (X : ℤ)).filter (· ≠ 0), (Nat.gcd c.natAbs k : ℝ) ≤
      2 * ((Nat.divisors k).card : ℝ) * (X : ℝ) := by
  have hpart : (Finset.Icc (-(X : ℤ)) (X : ℤ)).filter (· ≠ 0) =
      (Finset.Icc 1 X).image (fun n : ℕ => (n : ℤ)) ∪
      (Finset.Icc 1 X).image (fun n : ℕ => -(n : ℤ)) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hne⟩
      by_cases hpos : 0 < c
      · left; exact ⟨c.natAbs, ⟨by omega, by omega⟩, by omega⟩
      · right; exact ⟨c.natAbs, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨n, ⟨h1, h2⟩, rfl⟩ | ⟨n, ⟨h1, h2⟩, rfl⟩) <;> refine ⟨⟨by omega, by omega⟩, by omega⟩
  rw [hpart]
  have hdisj : Disjoint ((Finset.Icc 1 X).image (fun n : ℕ => (n : ℤ)))
      ((Finset.Icc 1 X).image (fun n : ℕ => -(n : ℤ))) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    obtain ⟨n1, hn1, rfl⟩ := Finset.mem_image.mp hc1
    obtain ⟨n2, hn2, h⟩ := Finset.mem_image.mp hc2
    have := (Finset.mem_Icc.mp hn1).1
    have := (Finset.mem_Icc.mp hn2).1
    omega
  rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => by omega),
    Finset.sum_image (fun a _ b _ h => by omega)]
  simp only [Int.natAbs_natCast, Int.natAbs_neg]
  have hle := sum_gcd_Icc_le k hk X
  linarith

lemma abel_summation_Icc {L R : ℕ} (hLR : L ≤ R) (f g : ℕ → ℂ) {B : ℝ} (_hB : 0 ≤ B)
    (hpart : ∀ k ∈ Finset.Icc L R, ‖∑ n ∈ Finset.Icc L k, f n‖ ≤ B) :
    ‖∑ n ∈ Finset.Icc L R, f n * g n‖ ≤
      (‖g R‖ + ∑ n ∈ Finset.Ico L R, ‖g n - g (n + 1)‖) * B := by
  let S : ℕ → ℂ := fun k => ∑ n ∈ Finset.Icc L k, f n
  have hident : ∀ k : ℕ, L ≤ k →
      ∑ n ∈ Finset.Icc L k, f n * g n =
        S k * g k + ∑ n ∈ Finset.Ico L k, S n * (g n - g (n + 1)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp [S]
    | succ m hm ih =>
      have hIcc : Finset.Icc L (m + 1) = insert (m + 1) (Finset.Icc L m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIco : Finset.Ico L (m + 1) = insert m (Finset.Ico L m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hm1_not : m + 1 ∉ Finset.Icc L m := by simp
      have hm_not : m ∉ Finset.Ico L m := by simp
      have hSm : S (m + 1) = S m + f (m + 1) := by
        dsimp [S]
        rw [hIcc, Finset.sum_insert hm1_not, add_comm]
      rw [hIcc, Finset.sum_insert hm1_not, ih, hIco, Finset.sum_insert hm_not, hSm]
      ring
  rw [hident R hLR]
  calc
    ‖S R * g R + ∑ n ∈ Finset.Ico L R, S n * (g n - g (n + 1))‖
      ≤ ‖S R * g R‖ + ‖∑ n ∈ Finset.Ico L R, S n * (g n - g (n + 1))‖ := norm_add_le _ _
    _ ≤ ‖S R‖ * ‖g R‖ + ∑ n ∈ Finset.Ico L R, ‖S n‖ * ‖g n - g (n + 1)‖ := by
        rw [norm_mul]
        gcongr
        calc
          ‖∑ n ∈ Finset.Ico L R, S n * (g n - g (n + 1))‖
            ≤ ∑ n ∈ Finset.Ico L R, ‖S n * (g n - g (n + 1))‖ := norm_sum_le _ _
          _ = ∑ n ∈ Finset.Ico L R, ‖S n‖ * ‖g n - g (n + 1)‖ := by
              refine Finset.sum_congr rfl fun n _ => norm_mul _ _
    _ ≤ B * ‖g R‖ + ∑ n ∈ Finset.Ico L R, B * ‖g n - g (n + 1)‖ := by
        refine add_le_add
          (mul_le_mul_of_nonneg_right (hpart R (Finset.mem_Icc.mpr ⟨hLR, le_rfl⟩)) (norm_nonneg _))
          (Finset.sum_le_sum fun n hn => ?_)
        have hIco := Finset.mem_Ico.mp hn
        exact mul_le_mul_of_nonneg_right (hpart n (Finset.mem_Icc.mpr ⟨hIco.1, by omega⟩)) (norm_nonneg _)
    _ = (‖g R‖ + ∑ n ∈ Finset.Ico L R, ‖g n - g (n + 1)‖) * B := by
        rw [← Finset.mul_sum]; ring

lemma abel_summation_eC {L R : ℕ} (hLR : L ≤ R) (f : ℕ → ℂ) (φ : ℕ → ℝ) {B V : ℝ}
    (hB : 0 ≤ B) (hpart : ∀ k ∈ Finset.Icc L R, ‖∑ n ∈ Finset.Icc L k, f n‖ ≤ B)
    (hvar : ∑ n ∈ Finset.Ico L R, |φ n - φ (n + 1)| ≤ V) :
    ‖∑ n ∈ Finset.Icc L R, f n * eC (φ n)‖ ≤ (1 + 2 * Real.pi * V) * B := by
  have h1 := abel_summation_Icc hLR f (fun n => eC (φ n)) hB hpart
  rw [norm_eC] at h1
  have h2 : ∑ n ∈ Finset.Ico L R, ‖eC (φ n) - eC (φ (n + 1))‖ ≤ 2 * Real.pi * V := by
    calc
      ∑ n ∈ Finset.Ico L R, ‖eC (φ n) - eC (φ (n + 1))‖
        ≤ ∑ n ∈ Finset.Ico L R, 2 * Real.pi * |φ n - φ (n + 1)| :=
          Finset.sum_le_sum fun n _ => norm_eC_sub_le _ _
      _ = 2 * Real.pi * ∑ n ∈ Finset.Ico L R, |φ n - φ (n + 1)| := by rw [← Finset.mul_sum]
      _ ≤ 2 * Real.pi * V := mul_le_mul_of_nonneg_left hvar (by positivity)
  exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hB)

lemma total_variation_monotone_le {L R : ℕ} (hLR : L ≤ R) (φ : ℕ → ℝ)
    (hmono : ∀ n ∈ Finset.Ico L R, φ n ≤ φ (n + 1)) :
    ∑ n ∈ Finset.Ico L R, |φ n - φ (n + 1)| = φ R - φ L := by
  induction R, hLR using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIco : Finset.Ico L (m + 1) = insert m (Finset.Ico L m) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp)]
    have hm_mem : m ∈ Finset.Ico L (m + 1) := Finset.mem_Ico.mpr ⟨hm, by omega⟩
    have hle : φ m ≤ φ (m + 1) := hmono m hm_mem
    have habs : |φ m - φ (m + 1)| = φ (m + 1) - φ m := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    have hih := ih (fun n hn => hmono n (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hn).1, by
      have := (Finset.mem_Ico.mp hn).2; omega⟩))
    linarith

lemma total_variation_antitone_le {L R : ℕ} (hLR : L ≤ R) (φ : ℕ → ℝ)
    (hanti : ∀ n ∈ Finset.Ico L R, φ (n + 1) ≤ φ n) :
    ∑ n ∈ Finset.Ico L R, |φ n - φ (n + 1)| = φ L - φ R := by
  have h := total_variation_monotone_le hLR (fun n => -φ n) (fun n hn => neg_le_neg (hanti n hn))
  have heq : ∑ n ∈ Finset.Ico L R, |-φ n - -φ (n + 1)| =
      ∑ n ∈ Finset.Ico L R, |φ n - φ (n + 1)| := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [show -φ n - -φ (n + 1) = -(φ n - φ (n + 1)) by ring, abs_neg]
  linarith

abbrev IsSquarefull (b : ℕ) : Prop :=
  1 ≤ b ∧ ∀ p ∈ b.primeFactors, p ^ 2 ∣ b

lemma IsSquarefull.prime_sq_dvd {b : ℕ} (hb : IsSquarefull b) {p : ℕ}
    (hp : p.Prime) (hpb : p ∣ b) : p ^ 2 ∣ b :=
  hb.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpb, by have := hb.1; omega⟩)

def squarefullPart (n : ℕ) : ℕ :=
  if n = 0 then 0
  else ∏ p ∈ n.primeFactors.filter (fun p => 2 ≤ n.factorization p), p ^ (n.factorization p)

def squarefreePart (n : ℕ) : ℕ :=
  if n = 0 then 0
  else ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1), p

lemma squarefullPart_mul_squarefreePart {n : ℕ} (hn : 1 ≤ n) :
    squarefullPart n * squarefreePart n = n := by
  have hn0 : n ≠ 0 := by omega
  unfold squarefullPart squarefreePart
  rw [ite_eq_right_iff.mpr (fun h => absurd h hn0), ite_eq_right_iff.mpr (fun h => absurd h hn0)]
  have hdisj : Disjoint (n.primeFactors.filter (fun p => 2 ≤ n.factorization p))
      (n.primeFactors.filter (fun p => n.factorization p = 1)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have := (Finset.mem_filter.mp hp1).2
    have := (Finset.mem_filter.mp hp2).2
    omega
  have hunion : n.primeFactors.filter (fun p => 2 ≤ n.factorization p) ∪
      n.primeFactors.filter (fun p => n.factorization p = 1) = n.primeFactors := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
    · intro hp
      have hpos : 1 ≤ n.factorization p := Nat.Prime.factorization_pos_of_dvd
        (Nat.prime_of_mem_primeFactors hp) hn0 (Nat.dvd_of_mem_primeFactors hp)
      by_cases h2 : 2 ≤ n.factorization p
      · exact Or.inl ⟨hp, h2⟩
      · exact Or.inr ⟨hp, by omega⟩
  have heq2 : ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1), p =
      ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1), p ^ (n.factorization p) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2, pow_one]
  rw [heq2, ← Finset.prod_union hdisj, hunion]
  simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn0

lemma squarefullPart_isSquarefull {n : ℕ} (hn : 1 ≤ n) : IsSquarefull (squarefullPart n) := by
  have hn0 : n ≠ 0 := by omega
  unfold squarefullPart
  rw [ite_eq_right_iff.mpr (fun h => absurd h hn0)]
  refine ⟨Finset.one_le_prod fun p hp =>
    Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos, ?_⟩
  intro q hqmem
  have hq := Nat.prime_of_mem_primeFactors hqmem
  have hqdvd := Nat.dvd_of_mem_primeFactors hqmem
  obtain ⟨p, hp, hqp⟩ := hq.prime.exists_mem_finset_dvd hqdvd
  have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hqeq : q = p := by
    have hd : q ∣ p := hq.dvd_of_dvd_pow hqp
    exact (Nat.prime_dvd_prime_iff_eq hq hpp).mp hd
  subst hqeq
  have h2 : 2 ≤ n.factorization q := (Finset.mem_filter.mp hp).2
  exact (pow_dvd_pow q h2).trans (Finset.dvd_prod_of_mem _ hp)

private lemma finsupp_sum_apply {ι α : Type*} (s : Finset ι) (f : ι → α →₀ ℕ) (p : α) :
    (∑ q ∈ s, f q) p = ∑ q ∈ s, (f q) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

lemma squarefreePart_squarefree {n : ℕ} (hn : 1 ≤ n) : Squarefree (squarefreePart n) := by
  have hn0 : n ≠ 0 := by omega
  unfold squarefreePart
  rw [ite_eq_right_iff.mpr (fun h => absurd h hn0)]
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hsq
  have h1 : (∏ q ∈ n.primeFactors.filter (fun q => n.factorization q = 1), q).factorization p =
      if p ∈ n.primeFactors.filter (fun q => n.factorization q = 1) then 1 else 0 := by
    rw [Nat.factorization_prod (fun q hq =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero),
      finsupp_sum_apply]
    by_cases hmem : p ∈ n.primeFactors.filter (fun q => n.factorization q = 1)
    · rw [ite_eq_left_iff.mpr (fun h => absurd hmem h)]
      rw [Finset.sum_eq_single p]
      · exact hp.factorization_self
      · intro q hq hqp
        have hqp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
        exact Nat.factorization_eq_zero_of_not_dvd fun h => hqp ((Nat.prime_dvd_prime_iff_eq hp hqp').mp h).symm
      · intro hpnot; exact absurd hmem hpnot
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hmem)]
      refine Finset.sum_eq_zero fun q hq => ?_
      have hqp : q ≠ p := fun heq => hmem (heq ▸ hq)
      have hqp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      exact Nat.factorization_eq_zero_of_not_dvd fun h => hqp ((Nat.prime_dvd_prime_iff_eq hp hqp').mp h).symm
  have hprod0 : ∏ q ∈ n.primeFactors.filter (fun q => n.factorization q = 1), q ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
  have h2 : 2 ≤ (∏ q ∈ n.primeFactors.filter (fun q => n.factorization q = 1), q).factorization p := by
    have hpp0 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
    have := (Nat.factorization_le_iff_dvd hpp0 hprod0).mpr (by simpa [sq] using hsq)
    have hle := this p
    rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hp.factorization_self,
      mul_one] at hle
    exact hle
  rw [h1] at h2
  split_ifs at h2 <;> omega

lemma squarefullPart_coprime_squarefreePart {n : ℕ} (hn : 1 ≤ n) :
    Nat.Coprime (squarefullPart n) (squarefreePart n) := by
  have hn0 : n ≠ 0 := by omega
  unfold squarefullPart squarefreePart
  rw [ite_eq_right_iff.mpr (fun h => absurd h hn0), ite_eq_right_iff.mpr (fun h => absurd h hn0)]
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  apply Nat.Coprime.pow_left
  have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hp2 := (Finset.mem_filter.mp hp).2
  have hq1 := (Finset.mem_filter.mp hq).2
  have hne : p ≠ q := by intro heq; subst heq; omega
  exact (Nat.coprime_primes hpp hqp).mpr hne

lemma sum_inv_sqrt_squarefull_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ b ∈ (Finset.Icc 1 N).filter (fun b => IsSquarefull b), (b : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      6 * (Real.log (N : ℝ) + 1) := by
  classical
  let S := (Finset.Icc 1 N).filter (fun b => IsSquarefull b)
  let U := Finset.Icc 1 N
  have hmap : ∀ b ∈ S, ∃ u ∈ U, ∃ v ∈ U, b = u ^ 2 * v ^ 3 := by
    intro b hb
    obtain ⟨hbI, hbsq⟩ := Finset.mem_filter.mp hb
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hbI).1
    have hbN : b ≤ N := (Finset.mem_Icc.mp hbI).2
    have hb0 : b ≠ 0 := by omega
    let v : ℕ := ∏ p ∈ b.primeFactors.filter (fun p => b.factorization p % 2 = 1), p
    let u : ℕ := ∏ p ∈ b.primeFactors,
        p ^ (if b.factorization p % 2 = 1 then (b.factorization p - 3) / 2 else b.factorization p / 2)
    have hv_pos : 1 ≤ v := Finset.one_le_prod fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
    have hu_pos : 1 ≤ u := Finset.one_le_prod fun p hp =>
      Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
    have hbe : u ^ 2 * v ^ 3 = b := by
      have hv3 : v ^ 3 = ∏ p ∈ b.primeFactors,
          p ^ (if b.factorization p % 2 = 1 then 3 else 0) := by
        dsimp [v]
        rw [← Finset.prod_pow, ← Finset.prod_filter_mul_prod_filter_not b.primeFactors
          (fun p => b.factorization p % 2 = 1)]
        have h1 : ∏ p ∈ b.primeFactors.filter (fun p => b.factorization p % 2 = 1),
            p ^ (if b.factorization p % 2 = 1 then 3 else 0) =
            ∏ p ∈ b.primeFactors.filter (fun p => b.factorization p % 2 = 1), p ^ 3 := by
          refine Finset.prod_congr rfl fun p hp => by rw [ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_filter.mp hp).2 h)]
        have h2 : ∏ p ∈ b.primeFactors.filter (fun p => ¬ b.factorization p % 2 = 1),
            p ^ (if b.factorization p % 2 = 1 then 3 else 0) = 1 := by
          refine Finset.prod_eq_one fun p hp => by
            rw [ite_eq_right_iff.mpr (fun h => absurd h (Finset.mem_filter.mp hp).2), pow_zero]
        rw [h1, h2, mul_one]
      have hu2 : u ^ 2 = ∏ p ∈ b.primeFactors,
          p ^ (2 * (if b.factorization p % 2 = 1 then (b.factorization p - 3) / 2 else b.factorization p / 2)) := by
        dsimp [u]
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun p _ => by rw [← pow_mul, mul_comm]
      rw [hu2, hv3, ← Finset.prod_mul_distrib]
      have hprod : ∏ p ∈ b.primeFactors,
            (p ^ (2 * (if b.factorization p % 2 = 1 then (b.factorization p - 3) / 2 else b.factorization p / 2)) *
             p ^ (if b.factorization p % 2 = 1 then 3 else 0)) =
          ∏ p ∈ b.primeFactors, p ^ (b.factorization p) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [← pow_add]
        congr 1
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hp2 : p ^ 2 ∣ b := hbsq.2 p hp
        have hge2 : 2 ≤ b.factorization p := by
          have := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hpp.ne_zero) hb0).mpr hp2
          have hle := this p
          rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
            hpp.factorization_self, mul_one] at hle
          exact hle
        split_ifs with hodd <;> omega
      rw [hprod]
      simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hb0
    have huN : u ≤ N := by
      have h1 : u ≤ u ^ 2 := Nat.le_self_pow (by norm_num) u
      have h2 : u ^ 2 ≤ u ^ 2 * v ^ 3 := Nat.le_mul_of_pos_right _ (by positivity)
      omega
    have hvN : v ≤ N := by
      have h1 : v ≤ v ^ 3 := Nat.le_self_pow (by norm_num) v
      have h2 : v ^ 3 ≤ u ^ 2 * v ^ 3 := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    exact ⟨u, Finset.mem_Icc.mpr ⟨hu_pos, huN⟩, v, Finset.mem_Icc.mpr ⟨hv_pos, hvN⟩, hbe.symm⟩
  have hsub : S ⊆ (U ×ˢ U).image (fun p : ℕ × ℕ => p.1 ^ 2 * p.2 ^ 3) := by
    intro b hb
    obtain ⟨u, hu, v, hv, rfl⟩ := hmap b hb
    exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩
  have hle1 : ∑ b ∈ S, (b : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      ∑ uv ∈ U ×ˢ U, ((uv.1 ^ 2 * uv.2 ^ 3 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    calc
      ∑ b ∈ S, (b : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ ∑ b ∈ (U ×ˢ U).image (fun p : ℕ × ℕ => p.1 ^ 2 * p.2 ^ 3), (b : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
      _ ≤ ∑ uv ∈ U ×ˢ U, ((uv.1 ^ 2 * uv.2 ^ 3 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Finset.sum_image_le_of_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hfact : ∑ uv ∈ U ×ˢ U, ((uv.1 ^ 2 * uv.2 ^ 3 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) =
      (∑ u ∈ U, (u : ℝ)⁻¹) * (∑ v ∈ U, ((v : ℝ) ^ (-(3 / 2 : ℝ)))) := by
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hu).1
    have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hv).1
    push_cast
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (u : ℝ) 2, ← Real.rpow_mul hu_pos.le,
      ← Real.rpow_natCast (v : ℝ) 3, ← Real.rpow_mul hv_pos.le]
    have h2 : ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 := by norm_num
    have h3 : ((3 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -(3 / 2 : ℝ) := by norm_num
    rw [h2, h3, Real.rpow_neg_one]
  have hharm : ∑ u ∈ U, (u : ℝ)⁻¹ ≤ Real.log (N : ℝ) + 1 := by
    have hharm_all : ∀ m : ℕ, 1 ≤ m → ∑ u ∈ Finset.Icc 1 m, (u : ℝ)⁻¹ ≤ Real.log (m : ℝ) + 1 := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hstep : (((k + 1 : ℕ) : ℝ))⁻¹ ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
          have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
          have hk1R : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          rw [← Real.log_div hk1R.ne' hkR.ne']
          have h1 : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = (((k + 1 : ℕ) : ℝ))⁻¹ := by
            push_cast; field_simp [hk1R.ne']; ring
          rw [← h1]
          have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hk1R hkR)
          rwa [inv_div] at hlog
        linarith only [ih, hstep]
    exact hharm_all N hN
  have h32 : ∑ v ∈ U, ((v : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 6 := by
    have hstep : ∀ v ∈ U, (v : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        if v = 1 then (1 : ℝ) else 2 * (1 / Real.sqrt ((v - 1 : ℕ) : ℝ) - 1 / Real.sqrt (v : ℝ)) := by
      intro v hv
      have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
      split_ifs with heq
      · subst heq; norm_num
      · have hv2 : 2 ≤ v := by omega
        have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
        have hv1_pos : (0 : ℝ) < ((v - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < v - 1)
        have hsqv : (v : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / ((v : ℝ) * Real.sqrt (v : ℝ)) := by
          rw [Real.rpow_neg hv_pos.le, one_div]
          congr 1
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hv_pos,
            Real.rpow_one, ← Real.sqrt_eq_rpow]
        rw [hsqv]
        have hdiff : 1 / Real.sqrt ((v - 1 : ℕ) : ℝ) - 1 / Real.sqrt (v : ℝ) =
            1 / (Real.sqrt ((v - 1 : ℕ) : ℝ) * Real.sqrt (v : ℝ) *
              (Real.sqrt (v : ℝ) + Real.sqrt ((v - 1 : ℕ) : ℝ))) := by
          have hs1 : Real.sqrt ((v - 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hv1_pos).ne'
          have hs2 : Real.sqrt (v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
          have hsum : Real.sqrt (v : ℝ) + Real.sqrt ((v - 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hsqdiff : (Real.sqrt (v : ℝ) - Real.sqrt ((v - 1 : ℕ) : ℝ)) *
              (Real.sqrt (v : ℝ) + Real.sqrt ((v - 1 : ℕ) : ℝ)) = 1 := by
            have h1 : (Real.sqrt (v : ℝ)) ^ 2 - (Real.sqrt ((v - 1 : ℕ) : ℝ)) ^ 2 = 1 := by
              rw [Real.sq_sqrt hv_pos.le, Real.sq_sqrt hv1_pos.le]
              have : ((v - 1 : ℕ) : ℝ) = (v : ℝ) - 1 := by
                rw [Nat.cast_sub hv1]; simp
              linarith
            linarith [sq_sub_sq (Real.sqrt (v : ℝ)) (Real.sqrt ((v - 1 : ℕ) : ℝ))]
          field_simp [hs1, hs2, hsum]
          linarith only [hsqdiff]
        rw [hdiff]
        have hden : Real.sqrt ((v - 1 : ℕ) : ℝ) * Real.sqrt (v : ℝ) *
            (Real.sqrt (v : ℝ) + Real.sqrt ((v - 1 : ℕ) : ℝ)) ≤ 2 * ((v : ℝ) * Real.sqrt (v : ℝ)) := by
          have hle : Real.sqrt ((v - 1 : ℕ) : ℝ) ≤ Real.sqrt (v : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast (by omega : v - 1 ≤ v))
          have hsq : Real.sqrt (v : ℝ) * Real.sqrt (v : ℝ) = (v : ℝ) := Real.mul_self_sqrt hv_pos.le
          have h1 : Real.sqrt ((v - 1 : ℕ) : ℝ) * Real.sqrt (v : ℝ) ≤ (v : ℝ) := by
            calc Real.sqrt ((v - 1 : ℕ) : ℝ) * Real.sqrt (v : ℝ)
                ≤ Real.sqrt (v : ℝ) * Real.sqrt (v : ℝ) :=
                  mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)
              _ = (v : ℝ) := hsq
          have h2 : Real.sqrt (v : ℝ) + Real.sqrt ((v - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (v : ℝ) := by linarith
          calc Real.sqrt ((v - 1 : ℕ) : ℝ) * Real.sqrt (v : ℝ) *
                (Real.sqrt (v : ℝ) + Real.sqrt ((v - 1 : ℕ) : ℝ))
              ≤ (v : ℝ) * (2 * Real.sqrt (v : ℝ)) :=
                mul_le_mul h1 h2 (by positivity) hv_pos.le
            _ = 2 * ((v : ℝ) * Real.sqrt (v : ℝ)) := by ring
        have hpos1 : 0 < Real.sqrt ((v - 1 : ℕ) : ℝ) * Real.sqrt (v : ℝ) *
            (Real.sqrt (v : ℝ) + Real.sqrt ((v - 1 : ℕ) : ℝ)) := by positivity
        have hpos2 : 0 < (v : ℝ) * Real.sqrt (v : ℝ) := by positivity
        rw [mul_one_div, div_le_div_iff₀ hpos2 hpos1]
        linarith only [hden]
    have htele : ∀ m : ℕ, 1 ≤ m →
        ∑ v ∈ Finset.Icc 1 m,
          (if v = 1 then (1 : ℝ) else 2 * (1 / Real.sqrt ((v - 1 : ℕ) : ℝ) - 1 / Real.sqrt (v : ℝ))) =
          3 - 2 / Real.sqrt (m : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih, ite_eq_right_iff.mpr (fun h => by omega)]
        simp only [Nat.add_sub_cancel]
        ring
    calc
      ∑ v ∈ U, (v : ℝ) ^ (-(3 / 2 : ℝ))
        ≤ ∑ v ∈ U, (if v = 1 then (1 : ℝ) else 2 * (1 / Real.sqrt ((v - 1 : ℕ) : ℝ) - 1 / Real.sqrt (v : ℝ))) :=
          Finset.sum_le_sum hstep
      _ = 3 - 2 / Real.sqrt (N : ℝ) := htele N hN
      _ ≤ 6 := by
          have : 0 ≤ 2 / Real.sqrt (N : ℝ) := by positivity
          linarith
  calc
    ∑ b ∈ S, (b : ℝ) ^ (-(1 / 2 : ℝ))
      ≤ (∑ u ∈ U, (u : ℝ)⁻¹) * (∑ v ∈ U, (v : ℝ) ^ (-(3 / 2 : ℝ))) := by rw [← hfact]; exact hle1
    _ ≤ (Real.log (N : ℝ) + 1) * 6 :=
        mul_le_mul hharm h32 (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (by have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN); linarith)
    _ = 6 * (Real.log (N : ℝ) + 1) := by ring

lemma primeFactors_card_le_log2 {n : ℕ} (hn : 1 ≤ n) :
    (n.primeFactors.card : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
  have hn0 : n ≠ 0 := by omega
  have h2pow : 2 ^ n.primeFactors.card ≤ n := by
    calc
      2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
        refine Finset.prod_le_prod fun p hp => ?_
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpos : 1 ≤ n.factorization p := Nat.Prime.factorization_pos_of_dvd hpp hn0
          (Nat.dvd_of_mem_primeFactors hp)
        calc 2 ≤ p := hpp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (n.factorization p) := Nat.pow_le_pow_right hpp.pos hpos
      _ = n := by simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn0
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ n.primeFactors.card)
    (by exact_mod_cast h2pow : ((2 : ℝ) ^ n.primeFactors.card) ≤ (n : ℝ))
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog

private lemma finset_sum_union_le_nonneg {ι : Type*} [DecidableEq ι] (s₁ s₂ : Finset ι)
    (f : ι → ℝ) (hf : ∀ x ∈ s₁ ∩ s₂, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + ∑ x ∈ s₂, f x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg hf
  linarith

theorem dyadic_prime_count_lower :
    ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      (L : ℝ) / (6 * Real.log (2 * (L : ℝ))) ≤
        (((Finset.Ioo L (2 * L)).filter Nat.Prime).card : ℝ) := by
  refine ⟨1048576, by norm_num, ?_⟩
  intro L hL
  have hL2 : 2 < L := by omega
  have hcb_pos : 0 < Nat.centralBinom L := Nat.centralBinom_pos L
  have hcb_lo : (4 : ℝ) ^ L ≤ ((2 * L + 1 : ℕ) : ℝ) * (Nat.centralBinom L : ℝ) := by
    have h1 : 4 ^ L ≤ (2 * L + 1) * Nat.centralBinom L :=
      Nat.four_pow_le_two_mul_add_one_mul_centralBinom L
    exact_mod_cast h1
  have hpf_split : (Nat.centralBinom L).primeFactors ⊆
      (Finset.Icc 1 (Nat.sqrt (2 * L))).filter Nat.Prime ∪
      (Finset.Ioc (Nat.sqrt (2 * L)) (2 * L / 3)).filter Nat.Prime ∪
      (Finset.Ioo L (2 * L)).filter Nat.Prime := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpdvd := Nat.dvd_of_mem_primeFactors hp
    have hple : p ≤ 2 * L := by
      have hcd : Nat.centralBinom L ∣ Nat.factorial (2 * L) := by
        rw [Nat.centralBinom_eq_two_mul_choose]
        refine ⟨Nat.factorial L * Nat.factorial L, ?_⟩
        have hc := Nat.choose_mul_factorial_mul_factorial (by omega : L ≤ 2 * L)
        have hsub : 2 * L - L = L := by omega
        rw [hsub] at hc
        linarith only [hc]
      exact hpp.dvd_factorial.mp (hpdvd.trans hcd)
    by_cases h1 : p ≤ Nat.sqrt (2 * L)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hpp.pos, h1⟩, hpp⟩))
    · by_cases h2 : p ≤ 2 * L / 3
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨by omega, h2⟩, hpp⟩))
      · by_cases h3 : p ≤ L
        · exfalso
          have hfac0 := Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hL2 h3 (by omega)
          have hpos := Nat.Prime.factorization_pos_of_dvd hpp hcb_pos.ne' hpdvd
          omega
        · have hne2L : p ≠ 2 * L := by
            intro heq
            have h2dvd : 2 ∣ p := by rw [heq]; exact dvd_mul_right 2 L
            have hp2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp h2dvd
            omega
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, hpp⟩)
  have hlog_cb : Real.log (Nat.centralBinom L : ℝ) =
      ∑ p ∈ (Nat.centralBinom L).primeFactors,
        ((Nat.centralBinom L).factorization p : ℝ) * Real.log (p : ℝ) := by
    have hprod := Nat.prod_factorization_pow_eq_self hcb_pos.ne'
    rw [Finsupp.prod] at hprod
    have hcast : (Nat.centralBinom L : ℝ) =
        ∏ p ∈ (Nat.centralBinom L).primeFactors, ((p : ℝ) ^ (Nat.centralBinom L).factorization p) := by
      exact_mod_cast hprod.symm
    rw [hcast, Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero))]
    refine Finset.sum_congr rfl fun p _ => Real.log_pow _ _
  have hterm_le : ∀ p ∈ (Nat.centralBinom L).primeFactors,
      ((Nat.centralBinom L).factorization p : ℝ) * Real.log (p : ℝ) ≤
        if p ≤ Nat.sqrt (2 * L) then Real.log (2 * (L : ℝ))
        else if p ≤ 2 * L / 3 then Real.log (p : ℝ)
        else Real.log (2 * (L : ℝ)) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpow_le : p ^ (Nat.centralBinom L).factorization p ≤ 2 * L :=
      Nat.pow_factorization_choose_le (by omega : 0 < 2 * L)
    have hlog_le : ((Nat.centralBinom L).factorization p : ℝ) * Real.log (p : ℝ) ≤
        Real.log (2 * (L : ℝ)) := by
      have h1 : (p : ℝ) ^ (Nat.centralBinom L).factorization p ≤ 2 * (L : ℝ) := by
        exact_mod_cast hpow_le
      have h2 := Real.log_le_log (pow_pos (by exact_mod_cast hpp.pos) _) h1
      rwa [Real.log_pow] at h2
    split_ifs with h1 h2
    · exact hlog_le
    · have hfac_le1 : (Nat.centralBinom L).factorization p ≤ 1 := by
        by_contra hgt; push Not at hgt
        have hsq : p ^ 2 ≤ p ^ (Nat.centralBinom L).factorization p :=
          Nat.pow_le_pow_right hpp.pos hgt
        have hsq2 : p ^ 2 ≤ 2 * L := hsq.trans hpow_le
        have hle_sqrt : p ≤ Nat.sqrt (2 * L) := Nat.le_sqrt.mpr (by simpa [sq] using hsq2)
        exact h1 hle_sqrt
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_le)
      calc
        ((Nat.centralBinom L).factorization p : ℝ) * Real.log (p : ℝ)
          ≤ (1 : ℝ) * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hfac_le1) hlogp_nn
        _ = Real.log (p : ℝ) := one_mul _
    · exact hlog_le
  have hsum_le : Real.log (Nat.centralBinom L : ℝ) ≤
      (Nat.sqrt (2 * L) : ℝ) * Real.log (2 * (L : ℝ)) +
      Chebyshev.theta ((2 * L / 3 : ℕ) : ℝ) +
      (((Finset.Ioo L (2 * L)).filter Nat.Prime).card : ℝ) * Real.log (2 * (L : ℝ)) := by
    rw [hlog_cb]
    have hL_ge2 : (2 : ℝ) ≤ 2 * (L : ℝ) := by
      have : (1048576 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith
    have hlog2L_nn : 0 ≤ Real.log (2 * (L : ℝ)) := Real.log_nonneg (by linarith)
    let g : ℕ → ℝ := fun p => if p ≤ Nat.sqrt (2 * L) then Real.log (2 * (L : ℝ))
      else if p ≤ 2 * L / 3 then Real.log (p : ℝ) else Real.log (2 * (L : ℝ))
    have hg_nn : ∀ p : ℕ, 1 ≤ p → 0 ≤ g p := by
      intro p hp; dsimp [g]; split_ifs
      · exact hlog2L_nn
      · exact Real.log_nonneg (by exact_mod_cast hp)
      · exact hlog2L_nn
    calc
      ∑ p ∈ (Nat.centralBinom L).primeFactors,
          ((Nat.centralBinom L).factorization p : ℝ) * Real.log (p : ℝ)
        ≤ ∑ p ∈ (Nat.centralBinom L).primeFactors, g p := Finset.sum_le_sum hterm_le
      _ ≤ ∑ p ∈ ((Finset.Icc 1 (Nat.sqrt (2 * L))).filter Nat.Prime ∪
              (Finset.Ioc (Nat.sqrt (2 * L)) (2 * L / 3)).filter Nat.Prime ∪
              (Finset.Ioo L (2 * L)).filter Nat.Prime), g p := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hpf_split
          intro p hp _
          rcases Finset.mem_union.mp hp with (h12 | h3)
          · rcases Finset.mem_union.mp h12 with (h1 | h2)
            · exact hg_nn p (Finset.mem_filter.mp h1).2.one_le
            · exact hg_nn p (Finset.mem_filter.mp h2).2.one_le
          · exact hg_nn p (Finset.mem_filter.mp h3).2.one_le
      _ ≤ (∑ p ∈ (Finset.Icc 1 (Nat.sqrt (2 * L))).filter Nat.Prime, Real.log (2 * (L : ℝ))) +
          (∑ p ∈ (Finset.Ioc (Nat.sqrt (2 * L)) (2 * L / 3)).filter Nat.Prime, Real.log (p : ℝ)) +
          (∑ p ∈ (Finset.Ioo L (2 * L)).filter Nat.Prime, Real.log (2 * (L : ℝ))) := by
          have hu1 := finset_sum_union_le_nonneg
            ((Finset.Icc 1 (Nat.sqrt (2 * L))).filter Nat.Prime ∪
              (Finset.Ioc (Nat.sqrt (2 * L)) (2 * L / 3)).filter Nat.Prime)
            ((Finset.Ioo L (2 * L)).filter Nat.Prime) g
            (fun p hp => hg_nn p (Finset.mem_filter.mp (Finset.mem_inter.mp hp).2).2.one_le)
          have hu2 := finset_sum_union_le_nonneg
            ((Finset.Icc 1 (Nat.sqrt (2 * L))).filter Nat.Prime)
            ((Finset.Ioc (Nat.sqrt (2 * L)) (2 * L / 3)).filter Nat.Prime) g
            (fun p hp => hg_nn p (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).2.one_le)
          have hs1 : ∑ p ∈ (Finset.Icc 1 (Nat.sqrt (2 * L))).filter Nat.Prime, g p =
              ∑ p ∈ (Finset.Icc 1 (Nat.sqrt (2 * L))).filter Nat.Prime, Real.log (2 * (L : ℝ)) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            dsimp [g]
            exact ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2 h)
          have hs2 : ∑ p ∈ (Finset.Ioc (Nat.sqrt (2 * L)) (2 * L / 3)).filter Nat.Prime, g p =
              ∑ p ∈ (Finset.Ioc (Nat.sqrt (2 * L)) (2 * L / 3)).filter Nat.Prime, Real.log (p : ℝ) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
            dsimp [g]
            rw [ite_eq_right_iff.mpr (fun h => by omega), ite_eq_left_iff.mpr (fun h => absurd hI.2 h)]
          have hs3 : ∑ p ∈ (Finset.Ioo L (2 * L)).filter Nat.Prime, g p =
              ∑ p ∈ (Finset.Ioo L (2 * L)).filter Nat.Prime, Real.log (2 * (L : ℝ)) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hlo := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hp).1).1
            have hsqrt_le : Nat.sqrt (2 * L) ≤ L := by
              have hsq : Nat.sqrt (2 * L) * Nat.sqrt (2 * L) ≤ 2 * L := Nat.sqrt_le (2 * L)
              nlinarith only [hsq, hL]
            dsimp [g]
            rw [ite_eq_right_iff.mpr (fun h => by omega), ite_eq_right_iff.mpr (fun h => by omega)]
          linarith only [hu1, hu2, hs1, hs2, hs3]
      _ ≤ (Nat.sqrt (2 * L) : ℝ) * Real.log (2 * (L : ℝ)) +
          Chebyshev.theta ((2 * L / 3 : ℕ) : ℝ) +
          (((Finset.Ioo L (2 * L)).filter Nat.Prime).card : ℝ) * Real.log (2 * (L : ℝ)) := by
          gcongr
          · rw [Finset.sum_const, nsmul_eq_mul]
            have hc : ((Finset.Icc 1 (Nat.sqrt (2 * L))).filter Nat.Prime).card ≤ Nat.sqrt (2 * L) := by
              calc _ ≤ (Finset.Icc 1 (Nat.sqrt (2 * L))).card := Finset.card_filter_le _ _
                _ = Nat.sqrt (2 * L) := by simp
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hlog2L_nn
          · rw [Chebyshev.theta_eq_sum_primesLE]
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro p hp
              have hF := Finset.mem_filter.mp hp
              rw [Nat.mem_primesLE, Nat.floor_natCast]
              exact ⟨(Finset.mem_Ioc.mp hF.1).2, hF.2⟩
            · intro p hp _
              exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)
          · rw [Finset.sum_const, nsmul_eq_mul]
  have htheta : Chebyshev.theta ((2 * L / 3 : ℕ) : ℝ) ≤ (4 / 3 : ℝ) * Real.log 2 * (L : ℝ) := by
    have h1 := Chebyshev.theta_le_log4_mul_x (x := ((2 * L / 3 : ℕ) : ℝ)) (by positivity)
    have h2 : ((2 * L / 3 : ℕ) : ℝ) ≤ (2 / 3 : ℝ) * (L : ℝ) := by
      have : 3 * (2 * L / 3) ≤ 2 * L := Nat.mul_div_le (2 * L) 3
      have : 3 * ((2 * L / 3 : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast this
      linarith
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [hlog4] at h1
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hlog_lo : 2 * Real.log 2 * (L : ℝ) - Real.log ((2 * L + 1 : ℕ) : ℝ) ≤
      Real.log (Nat.centralBinom L : ℝ) := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (4 : ℝ) ^ L) hcb_lo
    rw [Real.log_pow, Real.log_mul (by positivity) (by exact_mod_cast hcb_pos.ne')] at h1
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [hlog4] at h1
    linarith
  have hL_R : (1048576 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hlog2L_pos : 0 < Real.log (2 * (L : ℝ)) := Real.log_pos (by linarith)
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hsqrt_bound : ((Nat.sqrt (2 * L) : ℝ) + 1) * Real.log (2 * (L : ℝ)) ≤ (1 / 4 : ℝ) * (L : ℝ) := by
    have hs : (Nat.sqrt (2 * L) : ℝ) ≤ Real.sqrt (2 * (L : ℝ)) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity), sq]
      exact_mod_cast Nat.sqrt_le (2 * L)
    have hlog_ub : Real.log (2 * (L : ℝ)) ≤ 4 * (2 * (L : ℝ)) ^ (1 / 4 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < 2 * (L : ℝ)) (1 / 4 : ℝ))
      rw [Real.log_rpow (by linarith)] at h1
      linarith
    have hpow4 : ((2 * (L : ℝ)) ^ (1 / 4 : ℝ)) ^ 4 = 2 * (L : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have hq_ge : (36 : ℝ) ≤ (2 * (L : ℝ)) ^ (1 / 4 : ℝ) := by
      have h1 : (36 : ℝ) ^ 4 ≤ ((2 * (L : ℝ)) ^ (1 / 4 : ℝ)) ^ 4 := by rw [hpow4]; linarith
      have ht_nn : 0 ≤ (2 * (L : ℝ)) ^ (1 / 4 : ℝ) := by positivity
      by_contra hlt; push Not at hlt
      have := pow_lt_pow_left₀ hlt ht_nn (by norm_num : 4 ≠ 0)
      linarith
    have hsq_eq : Real.sqrt (2 * (L : ℝ)) = ((2 * (L : ℝ)) ^ (1 / 4 : ℝ)) ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have hprod_le : (Real.sqrt (2 * (L : ℝ)) + 1) * (4 * (2 * (L : ℝ)) ^ (1 / 4 : ℝ)) ≤
        (1 / 4 : ℝ) * (L : ℝ) := by
      set t := (2 * (L : ℝ)) ^ (1 / 4 : ℝ)
      have hL_eq : (L : ℝ) = t ^ 4 / 2 := by linarith [hpow4]
      rw [hsq_eq, hL_eq]
      have ht_pos : 0 ≤ t := by linarith
      have ht3 : 36 * t ^ 3 ≤ t ^ 4 := by
        have h := mul_le_mul_of_nonneg_right hq_ge (pow_nonneg ht_pos 3)
        linarith only [h]
      have ht1 : 4 * t ≤ (1 / 2 : ℝ) * t ^ 3 := by
        have h1 : 36 * t ≤ t ^ 2 := by nlinarith only [hq_ge, ht_pos]
        nlinarith only [h1, hq_ge, ht_pos]
      have hexp : (t ^ 2 + 1) * (4 * t) = 4 * t ^ 3 + 4 * t := by ring
      linarith only [ht3, ht1, hexp]
    calc
      ((Nat.sqrt (2 * L) : ℝ) + 1) * Real.log (2 * (L : ℝ))
        ≤ (Real.sqrt (2 * (L : ℝ)) + 1) * (4 * (2 * (L : ℝ)) ^ (1 / 4 : ℝ)) :=
          mul_le_mul (by linarith) hlog_ub hlog2L_pos.le (by positivity)
      _ ≤ (1 / 4 : ℝ) * (L : ℝ) := hprod_le
  have hlog2L1 : Real.log ((2 * L + 1 : ℕ) : ℝ) ≤ Real.log (2 * (L : ℝ)) + 1 := by
    have hle : ((2 * L + 1 : ℕ) : ℝ) ≤ 2 * (L : ℝ) * Real.exp 1 := by
      push_cast
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith
    have h1 := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by linarith) (Real.exp_pos 1).ne', Real.log_exp] at h1
    exact h1
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 6 * Real.log (2 * (L : ℝ)))]
  nlinarith only [hsum_le, htheta, hlog_lo, hlog2_gt, hsqrt_bound, hlog2L1, hL_R]

noncomputable def sumBC (A M N : ℝ) (ϑ : ℤ) (lam : ℝ) (ν α β : ℕ → ℂ) : ℂ :=
  ∑ a ∈ dyadic A, ∑ m ∈ dyadic M,
    ∑ n ∈ (dyadic N).filter (fun n : ℕ => Nat.Coprime m n),
      ν a * α m * β n *
        eC ((((ϑ * (a : ℤ) * (invVal m n : ℤ) : ℤ) : ℝ) / (n : ℝ)) +
          lam * ((ϑ : ℝ) * (a : ℝ)) / ((m : ℝ) * (n : ℝ)))

noncomputable def sumDFI (M N : ℝ) (a : ℤ) (α β : ℕ → ℂ) : ℂ :=
  ∑ m ∈ dyadic M,
    ∑ n ∈ (dyadic N).filter (fun n : ℕ => Nat.Coprime m n),
      α m * β n * eC (((a * (invVal m n : ℤ) : ℤ) : ℝ) / (n : ℝ))

noncomputable def sumCb (b : ℕ) (M N A : ℝ) (ϑ : ℤ) (lam : ℝ) (β ν : ℕ → ℂ) : ℝ :=
  ∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m b),
    ‖∑ a ∈ dyadic A, ∑ n ∈ (dyadic N).filter (fun n => Nat.Coprime m n),
      β n * ν a *
        eC ((((ϑ * (a : ℤ) * (invVal m (b * n) : ℤ) : ℤ) : ℝ) / ((b * n : ℕ) : ℝ)) +
          lam * ((ϑ : ℝ) * (a : ℝ)) / ((m : ℝ) * ((b * n : ℕ) : ℝ)))‖ ^ 2

lemma sumCb_nonneg (b : ℕ) (M N A : ℝ) (ϑ : ℤ) (lam : ℝ) (β ν : ℕ → ℂ) :
    0 ≤ sumCb b M N A ϑ lam β ν :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma trivial_sumBC_bound {A M N : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (ϑ : ℤ) (lam : ℝ) (ν α β : ℕ → ℂ) :
    ‖sumBC A M N ϑ lam ν α β‖ ≤
      l2Norm (dyadic A) ν * l2Norm (dyadic M) α * l2Norm (dyadic N) β *
        Real.sqrt (A * M * N) := by
  unfold sumBC
  have h1 : ‖∑ a ∈ dyadic A, ∑ m ∈ dyadic M,
        ∑ n ∈ (dyadic N).filter (fun n : ℕ => Nat.Coprime m n),
          ν a * α m * β n *
            eC ((((ϑ * (a : ℤ) * (invVal m n : ℤ) : ℤ) : ℝ) / (n : ℝ)) +
              lam * ((ϑ : ℝ) * (a : ℝ)) / ((m : ℝ) * (n : ℝ)))‖ ≤
      (∑ a ∈ dyadic A, ‖ν a‖) * (∑ m ∈ dyadic M, ‖α m‖) * (∑ n ∈ dyadic N, ‖β n‖) := by
    calc
      _ ≤ ∑ a ∈ dyadic A, ‖∑ m ∈ dyadic M,
            ∑ n ∈ (dyadic N).filter (fun n : ℕ => Nat.Coprime m n),
              ν a * α m * β n *
                eC ((((ϑ * (a : ℤ) * (invVal m n : ℤ) : ℤ) : ℝ) / (n : ℝ)) +
                  lam * ((ϑ : ℝ) * (a : ℝ)) / ((m : ℝ) * (n : ℝ)))‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ dyadic A, ∑ m ∈ dyadic M,
            ∑ n ∈ (dyadic N).filter (fun n : ℕ => Nat.Coprime m n),
              ‖ν a‖ * ‖α m‖ * ‖β n‖ := by
          refine Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans ?_
          refine Finset.sum_le_sum fun m _ => (norm_sum_le _ _).trans ?_
          refine Finset.sum_le_sum fun n _ => ?_
          rw [norm_mul, norm_mul, norm_mul, norm_eC, mul_one]
      _ ≤ ∑ a ∈ dyadic A, ∑ m ∈ dyadic M, ∑ n ∈ dyadic N, ‖ν a‖ * ‖α m‖ * ‖β n‖ := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun m _ => ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = (∑ a ∈ dyadic A, ‖ν a‖) * (∑ m ∈ dyadic M, ‖α m‖) * (∑ n ∈ dyadic N, ‖β n‖) := by
          calc
            ∑ a ∈ dyadic A, ∑ m ∈ dyadic M, ∑ n ∈ dyadic N, ‖ν a‖ * ‖α m‖ * ‖β n‖
              = ∑ a ∈ dyadic A, ∑ m ∈ dyadic M, (‖ν a‖ * ‖α m‖) * ∑ n ∈ dyadic N, ‖β n‖ := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ =>
                  (Finset.mul_sum _ _ _).symm
            _ = ∑ a ∈ dyadic A, (‖ν a‖ * ∑ m ∈ dyadic M, ‖α m‖) * ∑ n ∈ dyadic N, ‖β n‖ := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [← Finset.sum_mul, ← Finset.mul_sum]
            _ = (∑ a ∈ dyadic A, ‖ν a‖) * (∑ m ∈ dyadic M, ‖α m‖) * (∑ n ∈ dyadic N, ‖β n‖) := by
                rw [← Finset.sum_mul, ← Finset.sum_mul]
  have hA' := sum_norm_le_sqrt_X_mul_l2Norm hA ν
  have hM' := sum_norm_le_sqrt_X_mul_l2Norm hM α
  have hN' := sum_norm_le_sqrt_X_mul_l2Norm hN β
  have hsqrt : Real.sqrt A * Real.sqrt M * Real.sqrt N = Real.sqrt (A * M * N) := by
    rw [← Real.sqrt_mul hA, ← Real.sqrt_mul (mul_nonneg hA hM)]
  have hnnA : 0 ≤ Real.sqrt A * l2Norm (dyadic A) ν := mul_nonneg (Real.sqrt_nonneg _) (l2Norm_nonneg _ _)
  have hnnM : 0 ≤ Real.sqrt M * l2Norm (dyadic M) α := mul_nonneg (Real.sqrt_nonneg _) (l2Norm_nonneg _ _)
  calc
    ‖sumBC A M N ϑ lam ν α β‖
      ≤ (Real.sqrt A * l2Norm (dyadic A) ν) * (Real.sqrt M * l2Norm (dyadic M) α) *
          (Real.sqrt N * l2Norm (dyadic N) β) :=
        h1.trans (mul_le_mul (mul_le_mul hA' hM' (Finset.sum_nonneg fun _ _ => norm_nonneg _) hnnA)
          hN' (Finset.sum_nonneg fun _ _ => norm_nonneg _) (mul_nonneg hnnA hnnM))
    _ = l2Norm (dyadic A) ν * l2Norm (dyadic M) α * l2Norm (dyadic N) β * Real.sqrt (A * M * N) := by
        rw [← hsqrt]; ring

lemma trivial_sumDFI_bound {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (a : ℤ) (α β : ℕ → ℂ) :
    ‖sumDFI M N a α β‖ ≤ l2Norm (dyadic M) α * l2Norm (dyadic N) β * Real.sqrt (M * N) := by
  have heq : sumDFI M N a α β = sumBC 1 M N a 0 (fun _ => 1) α β := by
    unfold sumDFI sumBC
    rw [dyadic_one, Finset.sum_singleton]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    simp
  rw [heq]
  have h := trivial_sumBC_bound (by norm_num : (0 : ℝ) ≤ 1) hM hN a 0 (fun _ => 1) α β
  have hl2 : l2Norm (dyadic 1) (fun _ => (1 : ℂ)) = 1 := by
    unfold l2Norm; rw [dyadic_one]; simp
  rw [hl2, one_mul, one_mul] at h
  exact h

lemma sumBC_le_l2_mul_sqrt_sumCb (A M N : ℝ) (ϑ : ℤ) (lam : ℝ) (ν α β : ℕ → ℂ) :
    ‖sumBC A M N ϑ lam ν α β‖ ≤
      l2Norm (dyadic M) α * Real.sqrt (sumCb 1 M N A ϑ lam β ν) := by
  unfold sumBC sumCb
  have hswap : ∑ a ∈ dyadic A, ∑ m ∈ dyadic M,
        ∑ n ∈ (dyadic N).filter (fun n : ℕ => Nat.Coprime m n),
          ν a * α m * β n *
            eC ((((ϑ * (a : ℤ) * (invVal m n : ℤ) : ℤ) : ℝ) / (n : ℝ)) +
              lam * ((ϑ : ℝ) * (a : ℝ)) / ((m : ℝ) * (n : ℝ))) =
      ∑ m ∈ dyadic M, α m *
        (∑ a ∈ dyadic A, ∑ n ∈ (dyadic N).filter (fun n : ℕ => Nat.Coprime m n),
          β n * ν a *
            eC ((((ϑ * (a : ℤ) * (invVal m (1 * n) : ℤ) : ℤ) : ℝ) / ((1 * n : ℕ) : ℝ)) +
              lam * ((ϑ : ℝ) * (a : ℝ)) / ((m : ℝ) * ((1 * n : ℕ) : ℝ)))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [one_mul]; ring
  rw [hswap]
  have hfilt : (dyadic M).filter (fun m => Nat.Coprime m 1) = dyadic M := by
    ext m; simp
  rw [hfilt]
  set G : ℕ → ℂ := fun m =>
    ∑ a ∈ dyadic A, ∑ n ∈ (dyadic N).filter (fun n : ℕ => Nat.Coprime m n),
      β n * ν a *
        eC ((((ϑ * (a : ℤ) * (invVal m (1 * n) : ℤ) : ℤ) : ℝ) / ((1 * n : ℕ) : ℝ)) +
          lam * ((ϑ : ℝ) * (a : ℝ)) / ((m : ℝ) * ((1 * n : ℕ) : ℝ)))
  have h1 : ‖∑ m ∈ dyadic M, α m * G m‖ ≤ ∑ m ∈ dyadic M, ‖α m‖ * ‖G m‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => le_of_eq (norm_mul _ _))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (dyadic M) (fun m => ‖α m‖) (fun m => ‖G m‖)
  have hnn1 : 0 ≤ ∑ m ∈ dyadic M, ‖α m‖ * ‖G m‖ := Finset.sum_nonneg fun _ _ => by positivity
  have hnn2 : 0 ≤ l2Norm (dyadic M) α * Real.sqrt (∑ m ∈ dyadic M, ‖G m‖ ^ 2) :=
    mul_nonneg (l2Norm_nonneg _ _) (Real.sqrt_nonneg _)
  have hGsq : Real.sqrt (∑ m ∈ dyadic M, ‖G m‖ ^ 2) ^ 2 = ∑ m ∈ dyadic M, ‖G m‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun m _ => sq_nonneg ‖G m‖)
  have h2 : ∑ m ∈ dyadic M, ‖α m‖ * ‖G m‖ ≤
      l2Norm (dyadic M) α * Real.sqrt (∑ m ∈ dyadic M, ‖G m‖ ^ 2) := by
    nlinarith [sq_nonneg (∑ m ∈ dyadic M, ‖α m‖ * ‖G m‖), l2Norm_sq (dyadic M) α, hGsq,
      mul_pow (l2Norm (dyadic M) α) (Real.sqrt (∑ m ∈ dyadic M, ‖G m‖ ^ 2)) 2]
  exact h1.trans h2

lemma sumBC_neg_theta (A M N : ℝ) (ϑ : ℤ) (lam : ℝ) (ν α β : ℕ → ℂ) :
    ‖sumBC A M N (-ϑ) lam ν α β‖ =
      ‖sumBC A M N ϑ lam (fun a => starRingEnd ℂ (ν a)) (fun m => starRingEnd ℂ (α m))
        (fun n => starRingEnd ℂ (β n))‖ := by
  have hconj : starRingEnd ℂ (sumBC A M N (-ϑ) lam ν α β) =
      sumBC A M N ϑ lam (fun a => starRingEnd ℂ (ν a)) (fun m => starRingEnd ℂ (α m))
        (fun n => starRingEnd ℂ (β n)) := by
    unfold sumBC
    simp only [map_sum, map_mul, star_eC]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ =>
      Finset.sum_congr rfl fun n _ => ?_
    congr 1; congr 1
    push_cast; ring
  rw [← hconj, Complex.norm_conj]

lemma sumBC_swap_MN (A M N : ℝ) (ϑ : ℤ) (ν α β : ℕ → ℂ) :
    sumBC A M N ϑ 0 ν α β = sumBC A N M (-ϑ) (-1) ν β α := by
  unfold sumBC
  refine Finset.sum_congr rfl fun a _ => ?_
  trans (∑ m ∈ dyadic M, ∑ n ∈ dyadic N,
      if Nat.Coprime m n then
        ν a * α m * β n * eC (((ϑ * (a : ℤ) * (invVal m n : ℤ) : ℤ) : ℝ) / (n : ℝ))
      else 0)
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    by_cases hcop : Nat.Coprime m n
    · rw [ite_eq_left_iff.mpr (fun h => absurd hcop h),
        ite_eq_left_iff.mpr (fun h => absurd hcop.symm h)]
      have hrec := eC_reciprocity_two (ϑ * (a : ℤ)) (dyadic_pos hm) (dyadic_pos hn) hcop
      have harg : ((((ϑ * (a : ℤ) * (invVal m n : ℤ) : ℤ) : ℝ) / (n : ℝ))) =
          ((ϑ * (a : ℤ) * (invVal m n : ℤ) : ℤ) : ℝ) / (n : ℝ) := rfl
      rw [harg, hrec, ← eC_add]
      have heq : (((-(ϑ * (a : ℤ)) * (invVal n m : ℤ) : ℤ) : ℝ) / (m : ℝ) +
          ((ϑ * (a : ℤ) : ℤ) : ℝ) / ((m : ℝ) * (n : ℝ))) =
          (((-ϑ * (a : ℤ) * (invVal n m : ℤ) : ℤ) : ℝ) / (m : ℝ) +
            (-1 : ℝ) * (((-ϑ : ℤ) : ℝ) * (a : ℝ)) / ((n : ℝ) * (m : ℝ))) := by
        push_cast; ring
      rw [heq]; ring
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hcop),
        ite_eq_right_iff.mpr (fun h => absurd h.symm hcop)]

lemma dfi_of_bc_bound
    (hbc : ∀ (ε : ℝ), 0 < ε →
      ∃ C_bc : ℝ, 0 < C_bc ∧
        ∀ (A M N : ℝ) (ϑ : ℤ) (ν α β : ℕ → ℂ),
          1 ≤ A → 1 ≤ M → 1 ≤ N → ϑ ≠ 0 →
          ‖sumBC A M N ϑ 0 ν α β‖ ≤
            C_bc * ((((Int.natAbs ϑ : ℝ) + A * M * N) * (M + N)) ^ ε) *
              l2Norm (dyadic A) ν * l2Norm (dyadic M) α * l2Norm (dyadic N) β *
              Real.sqrt (1 + ((Int.natAbs ϑ : ℝ) * A) / (M * N)) *
              (((A * M * N) ^ ((7 : ℝ) / 20)) * ((M + N) ^ ((1 : ℝ) / 4)) +
               ((A * M * N) ^ ((3 : ℝ) / 8)) * ((A * N + A * M) ^ ((1 : ℝ) / 8)))) :
    ∀ (ε : ℝ), 0 < ε →
      ∃ C_dfi : ℝ, 0 < C_dfi ∧
        ∀ (M N : ℝ) (a : ℤ) (α β : ℕ → ℂ),
          1 ≤ M → 1 ≤ N → a ≠ 0 →
          ‖sumDFI M N a α β‖ ≤
            C_dfi * ((((Int.natAbs a : ℝ) + M * N) * (M + N)) ^ ε) *
              l2Norm (dyadic M) α * l2Norm (dyadic N) β *
              (((Int.natAbs a : ℝ) + M * N) ^ ((3 : ℝ) / 8)) *
              ((M + N) ^ ((11 : ℝ) / 48)) := by
  intro ε hε
  obtain ⟨C_bc, hC_bc, hB⟩ := hbc ε hε
  refine ⟨max 1 (4 * C_bc), by positivity, ?_⟩
  intro M N a α β hM hN ha
  have hMN : 1 ≤ M * N := one_le_mul_of_one_le_of_one_le hM hN
  have hMNpos : 0 < M * N := by linarith
  have hMaddN : 2 ≤ M + N := by linarith
  have ha1 : (1 : ℝ) ≤ (Int.natAbs a : ℝ) := by
    have : 1 ≤ Int.natAbs a := Int.natAbs_pos.mpr ha
    exact_mod_cast this
  have hBase_ge1 : (1 : ℝ) ≤ (((Int.natAbs a : ℝ) + M * N) * (M + N)) ^ ε :=
    Real.one_le_rpow (by nlinarith) hε.le
  set X : ℝ := (Int.natAbs a : ℝ) + M * N
  have hX_pos : 0 < X := by positivity
  have hX_ge_MN : M * N ≤ X := by dsimp [X]; linarith
  have htriv := trivial_sumDFI_bound (M := M) (N := N) (by linarith) (by linarith) a α β
  have hl2_nn : 0 ≤ l2Norm (dyadic M) α * l2Norm (dyadic N) β :=
    mul_nonneg (l2Norm_nonneg _ _) (l2Norm_nonneg _ _)
  by_cases hbig : (M * N) ^ (1 / 2 : ℝ) ≤ X ^ (3 / 8 : ℝ) * (M + N) ^ (11 / 48 : ℝ)
  · calc
      ‖sumDFI M N a α β‖ ≤ l2Norm (dyadic M) α * l2Norm (dyadic N) β * Real.sqrt (M * N) := htriv
      _ = l2Norm (dyadic M) α * l2Norm (dyadic N) β * (M * N) ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow]
      _ ≤ l2Norm (dyadic M) α * l2Norm (dyadic N) β * (X ^ (3 / 8 : ℝ) * (M + N) ^ (11 / 48 : ℝ)) :=
          mul_le_mul_of_nonneg_left hbig hl2_nn
      _ ≤ max 1 (4 * C_bc) * ((X * (M + N)) ^ ε) *
            l2Norm (dyadic M) α * l2Norm (dyadic N) β *
            X ^ (3 / 8 : ℝ) * (M + N) ^ (11 / 48 : ℝ) := by
          have hfac : 1 ≤ max 1 (4 * C_bc) * ((X * (M + N)) ^ ε) :=
            one_le_mul_of_one_le_of_one_le (le_max_left _ _) hBase_ge1
          have h1 : 1 * (l2Norm (dyadic M) α * l2Norm (dyadic N) β *
              (X ^ (3 / 8 : ℝ) * (M + N) ^ (11 / 48 : ℝ))) ≤
            (max 1 (4 * C_bc) * ((X * (M + N)) ^ ε)) *
              (l2Norm (dyadic M) α * l2Norm (dyadic N) β *
                (X ^ (3 / 8 : ℝ) * (M + N) ^ (11 / 48 : ℝ))) :=
            mul_le_mul_of_nonneg_right hfac (by positivity)
          linarith only [h1]
  · push Not at hbig
    have hX_lt : X ^ (3 / 8 : ℝ) < (M * N) ^ (1 / 2 : ℝ) * (M + N) ^ (-(11 / 48 : ℝ)) := by
      have hpos : 0 < (M + N) ^ (11 / 48 : ℝ) := by positivity
      rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, lt_div_iff₀ hpos]
      exact hbig
    have hX_div : (X / (M * N)) ^ (1 / 8 : ℝ) ≤ (M + N) ^ (5 / 48 : ℝ) := by
      have h1 : X ^ (3 / 8 : ℝ) / (M * N) ^ (3 / 8 : ℝ) ≤
          ((M * N) ^ (1 / 2 : ℝ) * (M + N) ^ (-(11 / 48 : ℝ))) / (M * N) ^ (3 / 8 : ℝ) :=
        div_le_div_of_nonneg_right hX_lt.le (by positivity)
      have h2 : (X / (M * N)) ^ (3 / 8 : ℝ) ≤ (M * N) ^ (1 / 8 : ℝ) * (M + N) ^ (-(11 / 48 : ℝ)) := by
        rw [Real.div_rpow hX_pos.le hMNpos.le]
        calc
          _ ≤ _ := h1
          _ = (M * N) ^ (1 / 2 - 3 / 8 : ℝ) * (M + N) ^ (-(11 / 48 : ℝ)) := by
              rw [Real.rpow_sub hMNpos]; ring
          _ = (M * N) ^ (1 / 8 : ℝ) * (M + N) ^ (-(11 / 48 : ℝ)) := by norm_num
      have hMN_le : M * N ≤ (M + N) ^ 2 := by nlinarith
      have h3 : (M * N) ^ (1 / 8 : ℝ) ≤ (M + N) ^ (1 / 4 : ℝ) := by
        calc
          (M * N) ^ (1 / 8 : ℝ) ≤ ((M + N) ^ 2) ^ (1 / 8 : ℝ) :=
            Real.rpow_le_rpow hMNpos.le hMN_le (by norm_num)
          _ = (M + N) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast (M + N) 2, ← Real.rpow_mul (by linarith)]; norm_num
      have h4 : (X / (M * N)) ^ (3 / 8 : ℝ) ≤ (M + N) ^ (1 / 48 : ℝ) := by
        calc
          (X / (M * N)) ^ (3 / 8 : ℝ) ≤ (M + N) ^ (1 / 4 : ℝ) * (M + N) ^ (-(11 / 48 : ℝ)) :=
            h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
          _ = (M + N) ^ (1 / 4 + -(11 / 48) : ℝ) := (Real.rpow_add (by linarith) _ _).symm
          _ = (M + N) ^ (1 / 48 : ℝ) := by norm_num
      have h5 : (X / (M * N)) ^ (1 / 8 : ℝ) ≤ (X / (M * N)) ^ (3 / 8 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ((one_le_div hMNpos).mpr hX_ge_MN) (by norm_num)
      have h6 : (M + N) ^ (1 / 48 : ℝ) ≤ (M + N) ^ (5 / 48 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      exact h5.trans (h4.trans h6)
    have hbc1 := hB 1 M N a (fun _ => 1) α β le_rfl hM hN ha
    have heq : sumDFI M N a α β = sumBC 1 M N a 0 (fun _ => 1) α β := by
      unfold sumDFI sumBC
      rw [dyadic_one, Finset.sum_singleton]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      simp
    have hl2 : l2Norm (dyadic 1) (fun _ => (1 : ℂ)) = 1 := by
      unfold l2Norm; rw [dyadic_one]; simp
    rw [← heq, hl2] at hbc1
    simp only [mul_one, one_mul] at hbc1
    have hsqrt_le : Real.sqrt (1 + (Int.natAbs a : ℝ) / (M * N)) = (X / (M * N)) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      congr 1; dsimp [X]; field_simp [hMNpos.ne']; ring
    rw [hsqrt_le] at hbc1
    have hterm1 : (X / (M * N)) ^ (1 / 2 : ℝ) * ((M * N) ^ (7 / 20 : ℝ) * (M + N) ^ (1 / 4 : ℝ)) ≤
        X ^ (3 / 8 : ℝ) * (M + N) ^ (11 / 48 : ℝ) := by
      have hMN_lt : (M + N) ^ (11 / 48 : ℝ) < (M * N) ^ (1 / 8 : ℝ) := by
        have h1 : (M * N) ^ (3 / 8 : ℝ) * (M + N) ^ (11 / 48 : ℝ) < (M * N) ^ (1 / 2 : ℝ) := by
          calc
            (M * N) ^ (3 / 8 : ℝ) * (M + N) ^ (11 / 48 : ℝ)
              ≤ X ^ (3 / 8 : ℝ) * (M + N) ^ (11 / 48 : ℝ) :=
                mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hMNpos.le hX_ge_MN (by norm_num)) (by positivity)
            _ < (M * N) ^ (1 / 2 : ℝ) := hbig
        have h2 : (M * N) ^ (1 / 2 : ℝ) = (M * N) ^ (3 / 8 : ℝ) * (M * N) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_add hMNpos]; norm_num
        rw [h2] at h1
        exact lt_of_mul_lt_mul_left h1 (by positivity)
      have hX_div2 : (X / (M * N)) ^ (1 / 8 : ℝ) ≤ (M * N) ^ (1 / 40 : ℝ) * (M + N) ^ (-(1 / 48 : ℝ)) := by
        have h1 : (X / (M * N)) ^ (3 / 8 : ℝ) ≤ (M * N) ^ (1 / 8 : ℝ) * (M + N) ^ (-(11 / 48 : ℝ)) := by
          rw [Real.div_rpow hX_pos.le hMNpos.le]
          calc
            X ^ (3 / 8 : ℝ) / (M * N) ^ (3 / 8 : ℝ)
              ≤ ((M * N) ^ (1 / 2 : ℝ) * (M + N) ^ (-(11 / 48 : ℝ))) / (M * N) ^ (3 / 8 : ℝ) :=
                div_le_div_of_nonneg_right hX_lt.le (by positivity)
            _ = (M * N) ^ (1 / 2 - 3 / 8 : ℝ) * (M + N) ^ (-(11 / 48 : ℝ)) := by
                rw [Real.rpow_sub hMNpos]; ring
            _ = (M * N) ^ (1 / 8 : ℝ) * (M + N) ^ (-(11 / 48 : ℝ)) := by norm_num
        have hcube : ((X / (M * N)) ^ (1 / 8 : ℝ)) ^ 3 ≤
            ((M * N) ^ (1 / 40 : ℝ) * (M + N) ^ (-(1 / 48 : ℝ))) ^ 3 := by
          have hl : ((X / (M * N)) ^ (1 / 8 : ℝ)) ^ 3 = (X / (M * N)) ^ (3 / 8 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          have hr : ((M * N) ^ (1 / 40 : ℝ) * (M + N) ^ (-(1 / 48 : ℝ))) ^ 3 =
              (M * N) ^ (3 / 40 : ℝ) * (M + N) ^ (-(3 / 48 : ℝ)) := by
            rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hMNpos.le,
              ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
          rw [hl, hr]
          have hcomp : (M * N) ^ (1 / 8 : ℝ) * (M + N) ^ (-(11 / 48 : ℝ)) ≤
              (M * N) ^ (3 / 40 : ℝ) * (M + N) ^ (-(3 / 48 : ℝ)) := by
            have hMN_le2 : M * N ≤ (M + N) ^ 2 := by nlinarith
            have h4 : (M * N) ^ (1 / 20 : ℝ) ≤ (M + N) ^ (1 / 10 : ℝ) := by
              calc (M * N) ^ (1 / 20 : ℝ) ≤ ((M + N) ^ 2) ^ (1 / 20 : ℝ) :=
                    Real.rpow_le_rpow hMNpos.le hMN_le2 (by norm_num)
                _ = (M + N) ^ (1 / 10 : ℝ) := by
                    rw [← Real.rpow_natCast (M + N) 2, ← Real.rpow_mul (by linarith)]; norm_num
            have h5 : (M + N) ^ (1 / 10 : ℝ) ≤ (M + N) ^ (8 / 48 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            have h6 : (M * N) ^ (1 / 20 : ℝ) ≤ (M + N) ^ (8 / 48 : ℝ) := h4.trans h5
            have hsplit1 : (M * N) ^ (1 / 8 : ℝ) = (M * N) ^ (3 / 40 : ℝ) * (M * N) ^ (1 / 20 : ℝ) := by
              rw [← Real.rpow_add hMNpos]; norm_num
            have hsplit2 : (M + N) ^ (8 / 48 : ℝ) * (M + N) ^ (-(11 / 48 : ℝ)) =
                (M + N) ^ (-(3 / 48 : ℝ)) := by
              rw [← Real.rpow_add (by linarith)]; norm_num
            rw [hsplit1, mul_assoc]
            calc
              (M * N) ^ (3 / 40 : ℝ) * ((M * N) ^ (1 / 20 : ℝ) * (M + N) ^ (-(11 / 48 : ℝ)))
                ≤ (M * N) ^ (3 / 40 : ℝ) * ((M + N) ^ (8 / 48 : ℝ) * (M + N) ^ (-(11 / 48 : ℝ))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h6 (by positivity)) (by positivity)
              _ = (M * N) ^ (3 / 40 : ℝ) * (M + N) ^ (-(3 / 48 : ℝ)) := by rw [hsplit2]
          exact h1.trans hcomp
        have hpos_l : 0 ≤ (X / (M * N)) ^ (1 / 8 : ℝ) := by positivity
        have hpos_r : 0 ≤ (M * N) ^ (1 / 40 : ℝ) * (M + N) ^ (-(1 / 48 : ℝ)) := by positivity
        by_contra hgt; push Not at hgt
        have := pow_lt_pow_left₀ hgt hpos_r (by norm_num : 3 ≠ 0)
        linarith
      have hrewrite : (X / (M * N)) ^ (1 / 2 : ℝ) * ((M * N) ^ (7 / 20 : ℝ) * (M + N) ^ (1 / 4 : ℝ)) =
          X ^ (3 / 8 : ℝ) * (X / (M * N)) ^ (1 / 8 : ℝ) * (M * N) ^ (-(1 / 40 : ℝ)) * (M + N) ^ (1 / 4 : ℝ) := by
        rw [Real.div_rpow hX_pos.le hMNpos.le, Real.div_rpow hX_pos.le hMNpos.le]
        have hx : X ^ (1 / 2 : ℝ) = X ^ (3 / 8 : ℝ) * X ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_add hX_pos]; norm_num
        have hmn1 : (M * N) ^ (7 / 20 : ℝ) = (M * N) ^ (3 / 8 : ℝ) * (M * N) ^ (-(1 / 40 : ℝ)) := by
          rw [← Real.rpow_add hMNpos]; norm_num
        have hmn2 : (M * N) ^ (1 / 2 : ℝ) = (M * N) ^ (3 / 8 : ℝ) * (M * N) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_add hMNpos]; norm_num
        rw [hx, hmn1, hmn2]
        field_simp [(Real.rpow_pos_of_pos hMNpos (3 / 8 : ℝ)).ne',
          (Real.rpow_pos_of_pos hMNpos (1 / 8 : ℝ)).ne']
      rw [hrewrite]
      calc
        X ^ (3 / 8 : ℝ) * (X / (M * N)) ^ (1 / 8 : ℝ) * (M * N) ^ (-(1 / 40 : ℝ)) * (M + N) ^ (1 / 4 : ℝ)
          ≤ X ^ (3 / 8 : ℝ) * ((M * N) ^ (1 / 40 : ℝ) * (M + N) ^ (-(1 / 48 : ℝ))) *
              (M * N) ^ (-(1 / 40 : ℝ)) * (M + N) ^ (1 / 4 : ℝ) := by
            gcongr
        _ = X ^ (3 / 8 : ℝ) * ((M * N) ^ (1 / 40 : ℝ) * (M * N) ^ (-(1 / 40 : ℝ))) *
              ((M + N) ^ (-(1 / 48 : ℝ)) * (M + N) ^ (1 / 4 : ℝ)) := by ring
        _ = X ^ (3 / 8 : ℝ) * (M + N) ^ (11 / 48 : ℝ) := by
            rw [← Real.rpow_add hMNpos, ← Real.rpow_add (by linarith)]
            norm_num
    have hterm2 : (X / (M * N)) ^ (1 / 2 : ℝ) * ((M * N) ^ (3 / 8 : ℝ) * (N + M) ^ (1 / 8 : ℝ)) ≤
        X ^ (3 / 8 : ℝ) * (M + N) ^ (11 / 48 : ℝ) := by
      rw [add_comm N M]
      have hrewrite : (X / (M * N)) ^ (1 / 2 : ℝ) * ((M * N) ^ (3 / 8 : ℝ) * (M + N) ^ (1 / 8 : ℝ)) =
          X ^ (3 / 8 : ℝ) * (X / (M * N)) ^ (1 / 8 : ℝ) * (M + N) ^ (1 / 8 : ℝ) := by
        rw [Real.div_rpow hX_pos.le hMNpos.le, Real.div_rpow hX_pos.le hMNpos.le]
        have hx : X ^ (1 / 2 : ℝ) = X ^ (3 / 8 : ℝ) * X ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_add hX_pos]; norm_num
        have hmn2 : (M * N) ^ (1 / 2 : ℝ) = (M * N) ^ (3 / 8 : ℝ) * (M * N) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_add hMNpos]; norm_num
        rw [hx, hmn2]
        field_simp [(Real.rpow_pos_of_pos hMNpos (3 / 8 : ℝ)).ne',
          (Real.rpow_pos_of_pos hMNpos (1 / 8 : ℝ)).ne']
      rw [hrewrite]
      calc
        X ^ (3 / 8 : ℝ) * (X / (M * N)) ^ (1 / 8 : ℝ) * (M + N) ^ (1 / 8 : ℝ)
          ≤ X ^ (3 / 8 : ℝ) * (M + N) ^ (5 / 48 : ℝ) * (M + N) ^ (1 / 8 : ℝ) := by gcongr
        _ = X ^ (3 / 8 : ℝ) * ((M + N) ^ (5 / 48 : ℝ) * (M + N) ^ (1 / 8 : ℝ)) := by ring
        _ = X ^ (3 / 8 : ℝ) * (M + N) ^ (11 / 48 : ℝ) := by
            rw [← Real.rpow_add (by linarith)]; norm_num
    have hsum : (X / (M * N)) ^ (1 / 2 : ℝ) *
        ((M * N) ^ (7 / 20 : ℝ) * (M + N) ^ (1 / 4 : ℝ) +
         (M * N) ^ (3 / 8 : ℝ) * (N + M) ^ (1 / 8 : ℝ)) ≤
        2 * (X ^ (3 / 8 : ℝ) * (M + N) ^ (11 / 48 : ℝ)) := by
      rw [mul_add]; linarith only [hterm1, hterm2]
    have hC : 2 * C_bc ≤ max 1 (4 * C_bc) := by
      have : 2 * C_bc ≤ 4 * C_bc := by linarith
      exact this.trans (le_max_right _ _)
    have hpref_nn : 0 ≤ C_bc * ((X * (M + N)) ^ ε) * l2Norm (dyadic M) α * l2Norm (dyadic N) β := by
      have h1 : 0 ≤ C_bc * ((X * (M + N)) ^ ε) := by positivity
      have h2 : 0 ≤ l2Norm (dyadic M) α := l2Norm_nonneg _ _
      have h3 : 0 ≤ l2Norm (dyadic N) β := l2Norm_nonneg _ _
      exact mul_nonneg (mul_nonneg h1 h2) h3
    have htail_nn : 0 ≤ ((X * (M + N)) ^ ε) * l2Norm (dyadic M) α * l2Norm (dyadic N) β *
        X ^ (3 / 8 : ℝ) * (M + N) ^ (11 / 48 : ℝ) := by
      have h1 : 0 ≤ ((X * (M + N)) ^ ε) := by positivity
      have h2 : 0 ≤ l2Norm (dyadic M) α := l2Norm_nonneg _ _
      have h3 : 0 ≤ l2Norm (dyadic N) β := l2Norm_nonneg _ _
      have h4 : 0 ≤ X ^ (3 / 8 : ℝ) := by positivity
      have h5 : 0 ≤ (M + N) ^ (11 / 48 : ℝ) := by positivity
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4) h5
    calc
      ‖sumDFI M N a α β‖
        ≤ C_bc * ((X * (M + N)) ^ ε) * l2Norm (dyadic M) α * l2Norm (dyadic N) β *
            ((X / (M * N)) ^ (1 / 2 : ℝ) *
              ((M * N) ^ (7 / 20 : ℝ) * (M + N) ^ (1 / 4 : ℝ) +
               (M * N) ^ (3 / 8 : ℝ) * (N + M) ^ (1 / 8 : ℝ))) := by
          convert hbc1 using 1; ring
      _ ≤ C_bc * ((X * (M + N)) ^ ε) * l2Norm (dyadic M) α * l2Norm (dyadic N) β *
            (2 * (X ^ (3 / 8 : ℝ) * (M + N) ^ (11 / 48 : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum hpref_nn
      _ = (2 * C_bc) * (((X * (M + N)) ^ ε) * l2Norm (dyadic M) α * l2Norm (dyadic N) β *
            X ^ (3 / 8 : ℝ) * (M + N) ^ (11 / 48 : ℝ)) := by ring
      _ ≤ max 1 (4 * C_bc) * (((X * (M + N)) ^ ε) * l2Norm (dyadic M) α * l2Norm (dyadic N) β *
            X ^ (3 / 8 : ℝ) * (M + N) ^ (11 / 48 : ℝ)) :=
          mul_le_mul_of_nonneg_right hC htail_nn
      _ = max 1 (4 * C_bc) * ((X * (M + N)) ^ ε) * l2Norm (dyadic M) α * l2Norm (dyadic N) β *
            X ^ (3 / 8 : ℝ) * (M + N) ^ (11 / 48 : ℝ) := by ring

end BettinChandee
