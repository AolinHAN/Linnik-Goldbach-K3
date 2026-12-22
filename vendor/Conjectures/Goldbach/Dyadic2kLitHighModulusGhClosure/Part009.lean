import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part008


/- Source module R3TypeCofactor

-/
section
open Finset ArithmeticFunction MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def R3Cofactor (H : ℕ) (B : ArithmeticFunction ℝ) (e : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ H → |B n| ≤ (1 + Real.log H) * (n.divisors.card : ℝ)^e

theorem r3_truncated_bound (n Z : ℕ) : |truncatedMoebius Z n| ≤ 1 := by
  change |if n ≤ Z then ((μ n : ℤ) : ℝ) else 0| ≤ 1
  split
  · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
  · norm_num

theorem r3_moebius_cofactor (H Z e : ℕ) : R3Cofactor H (truncatedMoebius Z) e := by
  intro n hn _
  refine (r3_truncated_bound n Z).trans (one_le_mul_of_one_le_of_one_le ?_ ?_)
  · exact le_add_of_nonneg_right (Real.log_natCast_nonneg H)
  · apply one_le_pow₀
    have h : 1 ≤ n.divisors.card := card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩⟩
    exact_mod_cast h

theorem r3_cofactor_mul {H e : ℕ} {B : ArithmeticFunction ℝ} (h : R3Cofactor H B e)
    (Z : ℕ) : R3Cofactor H (B * truncatedMoebius Z) (e+1) := by
  intro n hn hnH
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun d q => B d * truncatedMoebius Z q)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have ht (d : ℕ) (hd : d ∈ n.divisors) :
      |B d * truncatedMoebius Z (n/d)| ≤ (1+Real.log H)*(n.divisors.card : ℝ)^e := by
    have hdn := (Nat.mem_divisors.mp hd).1
    have hf := h d (Nat.pos_of_mem_divisors hd) ((Nat.le_of_dvd hn hdn).trans hnH)
    have hm := card_le_card (Nat.divisors_subset_of_dvd hn.ne' hdn)
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (r3_truncated_bound _ _)).trans ?_
    exact hf.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm) e)
      (add_nonneg zero_le_one (Real.log_natCast_nonneg H)))
  refine (sum_le_sum ht).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, pow_succ]
  ring

theorem r3_triple_cofactor {A : ArithmeticFunction ℝ} (ha : R3Increasing A)
    (H Z : ℕ) : R3Cofactor H ((A * truncatedMoebius Z) * truncatedMoebius Z) 2 := by
  apply r3_cofactor_mul
  apply r3_cofactor_mul
  intro n _ hn
  have h0 := ha.1 (Nat.zero_le n)
  rw [ArithmeticFunction.map_zero] at h0
  rw [abs_of_nonneg h0, pow_zero, mul_one]
  exact (ha.1 hn).trans (ha.2 H)

theorem r3_short_triple_cofactor {A : ArithmeticFunction ℝ} (ha : R3Increasing A)
    (H Z : ℕ) :
    R3Cofactor H ((r3Short H A * truncatedMoebius Z) * truncatedMoebius Z) 2 := by
  apply r3_cofactor_mul
  apply r3_cofactor_mul
  intro n _ hn
  have h0 := ha.1 (Nat.zero_le n)
  rw [ArithmeticFunction.map_zero] at h0
  rw [pow_zero, mul_one]
  change |if n ≤ r3Cut H then A n else 0| ≤ _
  split
  · rw [abs_of_nonneg h0]
    exact (ha.1 hn).trans (ha.2 H)
  · rw [abs_zero]
    exact add_nonneg zero_le_one (Real.log_natCast_nonneg H)

theorem r3_divisor_moment {H : ℕ} (hH : 0 < H) (J : ℕ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) :
    (∑ n ∈ Ioc 0 ⌊(H:ℝ)^ρ⌋₊, (n.divisors.card : ℝ)^J) ≤
      (H:ℝ)^ρ * (1 + Real.log H)^(2^J-1) := by
  have hH' : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hx := Real.one_le_rpow hH' hρ
  have ht := sum_fouvryTau_pow_le_real (k := 2) (by decide) J hx
  simp only [fouvryTau_two] at ht
  have hle := Real.log_le_log (zero_lt_one.trans_le hx)
    (Real.rpow_le_self_of_one_le hH' hρ')
  exact ht.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hx))
      (add_le_add_right hle 1) _) (by positivity))

def r3Complement (H : ℕ) := ⌊(H:ℝ)^(439/1000 : ℝ)⌋₊

theorem r3_long_vanish {H u : ℕ} (hH : 0 < H) (hu : r3Complement H < u)
    (r x : ℕ) (A : ArithmeticFunction ℝ) : r3Long H A x * hbMask H r (u*x) = 0 := by
  change (if x ≤ r3Cut H then 0 else A x) * _ = 0
  split
  · exact zero_mul _
  next h =>
    have h₁ : (H:ℝ)^(439/1000 : ℝ) < u := Nat.lt_of_floor_lt hu
    have h₂ : (H:ℝ)^(561/1000 : ℝ) < x := Nat.lt_of_floor_lt (lt_of_not_ge h)
    have ht := (mul_le_mul_of_nonneg_right h₁.le (Real.rpow_nonneg (Nat.cast_nonneg H) _)).trans_lt
      (mul_lt_mul_of_pos_left h₂ (lt_trans (by positivity) h₁))
    rw [← Real.rpow_add (by positivity), show (439/1000 + 561/1000:ℝ) = 1 by norm_num,
      Real.rpow_one] at ht
    have hx : H < u*x := by exact_mod_cast ht
    simp [hbMask, not_lt.mpr hx.le]

theorem r3_typeI_pointwise {H r : ℕ} (hH : Even H) (hr : Odd r)
    (hc : H.Coprime r) (hpos : 0 < H)
    {A B : ArithmeticFunction ℝ} (ha : R3Increasing A) (hb : R3Cofactor H B 2) :
    |hbCentered H r (B * r3Long H A)| ≤
      4 * (H:ℝ)^(439/1000 : ℝ) * (1+Real.log H)^5 := by
  have hH' : (1:ℝ) ≤ H := by exact_mod_cast hpos
  have hE : r3Complement H ≤ H := by
    have h := Nat.floor_mono (Real.rpow_le_self_of_one_le hH' (show (439/1000:ℝ) ≤ 1 by norm_num))
    simpa [r3Complement] using h
  have hs : Ioc 0 (r3Complement H) ⊆ Ioc 0 H := Ioc_subset_Ioc_right hE
  rw [hb_masked_pair, ← sum_subset hs]
  · have hL := Real.log_natCast_nonneg H
    have ht (u : ℕ) (hu : u ∈ Ioc 0 (r3Complement H)) :
        |∑ x ∈ Ioc 0 H, B u * r3Long H A x * hbMask H r (u*x)| ≤
          (u.divisors.card : ℝ)^2 * (4 * (1 + Real.log H)^2) := by
      obtain ⟨hu,hu'⟩ := mem_Ioc.mp hu
      simp only [mul_assoc, ← mul_sum]
      rw [abs_mul]
      refine (mul_le_mul (hb _ hu (hu'.trans hE))
        (r3_long_interval hH hr hc hpos hu ha) (abs_nonneg _) (by positivity)).trans_eq ?_
      ring
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ht).trans ?_)
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right
      (r3_divisor_moment hpos 2 (ρ := 439/1000) (by norm_num) (by norm_num))
      (by positivity)).trans_eq ?_
    norm_num
    ring
  · intro u hu hu'
    have h : r3Complement H < u :=
      lt_of_not_ge fun h => hu' (mem_Ioc.mpr ⟨(mem_Ioc.mp hu).1, h⟩)
    refine sum_eq_zero fun x _ => ?_
    rw [mul_assoc, r3_long_vanish hpos h, mul_zero]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3TypeSaving

-/
section
open Finset Filter ArithmeticFunction

namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def R3Pointwise (k : ℕ) (F : ℕ → ℝ) : Prop :=
  let H : ℕ := 2^k
  ∀ r : ℕ, Odd r → |F r| ≤ 4 * (H:ℝ)^(439/1000 : ℝ) * (1 + Real.log H)^5

theorem r3_typeI_dyadic {k : ℕ} (hk : 0 < k) {A B : ArithmeticFunction ℝ}
    (ha : R3Increasing A) (hb : R3Cofactor (2^k) B 2) :
    R3Pointwise k (fun r => hbCentered (2^k) r (B * r3Long (2^k) A)) := by
  intro r hr
  have he : Even (2^k : ℕ) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    refine ⟨2 ^ j, ?_⟩
    simp only [pow_succ, mul_two]
  exact r3_typeI_pointwise he hr (hr.coprime_two_left.pow_left _) (by positivity) ha hb

def r3TypeBound (J : ℕ) (H : ℝ) :=
  4 * (J+1:ℝ) * H^(999/1000 : ℝ) * (1 + Real.log H)^((2^J-1)+5)

theorem r3_typeI_mass (J k : ℕ) {F : ℕ → ℝ} (hf : R3Pointwise k F)
    (S : Finset ℕ) (hs : S ⊆ oddInterval 0 (hbD k)) (c : ℕ → ℝ)
    (hc : ∀ r ∈ S, |c r| ≤ (J+1:ℝ) * (r.divisors.card : ℝ)^J) :
    (∑ r ∈ S, |c r| * |F r|) ≤ r3TypeBound J ((2^k : ℕ) : ℝ) := by
  let H : ℕ := 2^k
  let C := 4 * (H:ℝ)^(439/1000 : ℝ) * (1 + Real.log H)^5
  have hH : 0 < H := by unfold H; positivity
  have hL := Real.log_natCast_nonneg H
  have hC : 0 ≤ C := by unfold C; positivity
  have ht (r : ℕ) (hr : r ∈ S) :
      |c r| * |F r| ≤ (r.divisors.card : ℝ)^J * ((J+1:ℝ)*C) := by
    refine (mul_le_mul (hc r hr) (hf r (mem_filter.mp (hs hr)).2)
      (abs_nonneg _) (by positivity)).trans_eq ?_
    change (J+1:ℝ)*_ * C = _
    ring
  refine (sum_le_sum ht).trans ?_
  rw [← sum_mul]
  have hs' : S ⊆ Ioc 0 (hbD k) := hs.trans (filter_subset _ _)
  have hm := (sum_le_sum_of_subset_of_nonneg hs'
    (f := fun n => (n.divisors.card : ℝ)^J) (fun _ _ _ => by positivity)).trans
      (r3_divisor_moment hH J (ρ := 14/25) (by norm_num) (by norm_num))
  refine (mul_le_mul_of_nonneg_right hm (by positivity)).trans_eq ?_
  change _ = r3TypeBound J (H:ℝ)
  unfold r3TypeBound C
  rw [show (999/1000 : ℝ) = 14/25 + 439/1000 by norm_num,
    Real.rpow_add (by positivity), pow_add]
  ring

theorem r3_typeI_power (J k : ℕ) {F : ℕ → ℝ} (hf : R3Pointwise k F)
    (S : Finset ℕ) (hs : S ⊆ oddInterval 0 (hbD k)) (c : ℕ → ℝ)
    (hc : ∀ r ∈ S, |c r| ≤ (J+1:ℝ) * (r.divisors.card : ℝ)^J) :
    |weightedError S c F| ≤ r3TypeBound J ((2^k : ℕ) : ℝ) := by
  unfold weightedError
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul]
  exact r3_typeI_mass J k hf S hs c hc

theorem r3_power_to_log (N A : ℕ) {C ε : ℝ} (hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ H : ℝ in atTop, C * H^(999/1000 : ℝ) * (1+Real.log H)^N ≤
      ε * (H / (Real.log H)^A) := by
  have hs := abl_eventually_logPower_mul_le_rpow (N+A) (C := C * 2^N / ε)
    (by positivity) (η := 1/1000) (by norm_num)
  filter_upwards [hs, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (1:ℝ)] with H h hL hH
  have hL' := Real.log_pos hH
  have hH' := zero_lt_one.trans hH
  have h2 : 1+Real.log H ≤ 2*Real.log H := by linarith
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ ≤ C * H^(999/1000 : ℝ) * (2*Real.log H)^N * (Real.log H)^A := by gcongr
    _ = ε * H^(999/1000 : ℝ) * (C * 2^N / ε * (Real.log H)^(N+A)) := by
      rw [pow_add, mul_pow]
      field_simp
    _ ≤ ε * H^(999/1000 : ℝ) * H^(1/1000 : ℝ) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add hH', show (999/1000 + 1/1000 : ℝ) = 1 by norm_num,
        Real.rpow_one]

theorem r3_typeI_log_saving (J A : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ F : ℕ → ℝ, R3Pointwise k F →
      ∀ S : Finset ℕ, S ⊆ oddInterval 0 (hbD k) → ∀ c : ℕ → ℝ,
      (∀ r ∈ S, |c r| ≤ (J+1:ℝ) * (r.divisors.card : ℝ)^J) →
      |weightedError S c F| ≤ ε * (((2^k : ℕ):ℝ) / (Real.log ((2^k : ℕ):ℝ))^A) := by
  have ht : Tendsto (fun k : ℕ => ((2^k : ℕ):ℝ)) atTop atTop := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  filter_upwards [ht.eventually (r3_power_to_log ((2^J-1)+5) A (C := 4*(J+1:ℝ))
    (by positivity) he)] with k hk F hf S hs c hc
  exact (r3_typeI_power J k hf S hs c hc).trans hk

theorem r3_tuples_of_pointwise {F : ℕ → ℕ → ℝ}
    (hf : ∀ k : ℕ, 0 < k → R3Pointwise k (F (2^k))) : HBTupleSaving F := by
  intro _ J ε he
  filter_upwards [r3_typeI_log_saving J 1 he, eventually_gt_atTop 0] with k hk hk' c hc
  have hs : highModuliAbove (49999/100000) k ⊆ oddInterval 0 (hbD k) := by
    intro r hr
    obtain ⟨hr,ho⟩ := mem_filter.mp hr
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hr
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.zero_le _ |>.trans_lt hl,hu⟩,ho⟩
  simpa only [pow_one,scale] using hk _ (hf _ hk') _ hs c
    (fun r hr => hc.1 r ((hb_modulus_ranges k).2.2 hr))

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3TypeClosure

-/
section
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction.zeta

namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r3PairLong (H r : ℕ) : ℝ :=
  hbCentered H r (truncatedMoebius (Nat.sqrt H) * r3Long H log)

def r3QuadLongLog (H r : ℕ) : ℝ :=
  let M := truncatedMoebius (Nat.sqrt H)
  hbCentered H r ((((ζ : ArithmeticFunction ℝ) * M) * M) * r3Long H log)

def r3QuadLongZeta (H r : ℕ) : ℝ :=
  let M := truncatedMoebius (Nat.sqrt H)
  hbCentered H r (((r3Short H log * M) * M) * r3Long H (ζ : ArithmeticFunction ℝ))

theorem r3_centered_add (H r : ℕ) (A B : ArithmeticFunction ℝ) :
    hbCentered H r (A+B) = hbCentered H r A + hbCentered H r B := by
  simp only [hbCentered, dyadicClosureGlobalAddApply, add_mul, sum_add_distrib]

theorem r3_pair_decomp (H r : ℕ) :
    hbPairError H r = r3PairShort H r + r3PairLong H r := by
  unfold hbPairError r3PairShort r3PairLong
  rw [← hb_masked_pair H r log (truncatedMoebius (Nat.sqrt H)),
    ← r3_centered_add, mul_comm _ (r3Long H log), ← add_mul, r3Short_add_long]

theorem r3_quad_decomp (H r : ℕ) :
    hbQuadError H r = r3QuadShort H r + (r3QuadLongLog H r + r3QuadLongZeta H r) := by
  let M := truncatedMoebius (Nat.sqrt H)
  have he : (log * M) * ((ζ : ArithmeticFunction ℝ) * M) =
      (r3Short H log * M) * (r3Short H (ζ : ArithmeticFunction ℝ) * M) +
      ((((ζ : ArithmeticFunction ℝ) * M) * M) * r3Long H log +
      ((r3Short H log * M) * M) * r3Long H (ζ : ArithmeticFunction ℝ)) := by
    calc
      _ = ((r3Short H log + r3Long H log) * M) * ((ζ : ArithmeticFunction ℝ) * M) := by
        rw [r3Short_add_long]
      _ = (r3Short H log * M) * ((r3Short H (ζ : ArithmeticFunction ℝ) +
          r3Long H (ζ : ArithmeticFunction ℝ)) * M) +
          (r3Long H log * M) * ((ζ : ArithmeticFunction ℝ) * M) := by
        rw [r3Short_add_long H (ζ : ArithmeticFunction ℝ), add_mul, add_mul]
      _ = _ := by ring
  change hbQuadError H r = hbCentered H r ((r3Short H log * M) *
      (r3Short H (ζ : ArithmeticFunction ℝ) * M)) + _
  have ht : hbQuadError H r = hbCentered H r ((log * M) * ((ζ : ArithmeticFunction ℝ)*M)) :=
    (hb_masked_quad H r log M (ζ : ArithmeticFunction ℝ) M).symm
  rw [ht, he, r3_centered_add, r3_centered_add]
  rfl

theorem r3_pair_long_pointwise (k : ℕ) (hk : 0 < k) :
    R3Pointwise k (r3PairLong (2^k)) :=
  r3_typeI_dyadic hk r3_log_increasing (r3_moebius_cofactor _ _ _)

theorem r3_quad_long_log_pointwise (k : ℕ) (hk : 0 < k) :
    R3Pointwise k (r3QuadLongLog (2^k)) :=
  r3_typeI_dyadic hk r3_log_increasing (r3_triple_cofactor r3_zeta_increasing _ _)

theorem r3_quad_long_zeta_pointwise (k : ℕ) (hk : 0 < k) :
    R3Pointwise k (r3QuadLongZeta (2^k)) :=
  r3_typeI_dyadic hk r3_zeta_increasing (r3_short_triple_cofactor r3_log_increasing _ _)

theorem r3_tuples_add {F G K : ℕ → ℕ → ℝ}
    (he : ∀ H r, K H r = F H r + G H r)
    (hf : HBTupleSaving F) (hg : HBTupleSaving G) : HBTupleSaving K := by
  intro h J ε hε
  filter_upwards [hf h J _ (half_pos hε), hg h J _ (half_pos hε)] with k hk hk' c hc
  let S := highModuliAbove (49999/100000) k
  have he' : weightedError S c (K (2^k)) =
      weightedError S c (F (2^k)) + weightedError S c (G (2^k)) := by
    simp only [weightedError, he, mul_add, sum_add_distrib]
  rw [he']
  exact (abs_add_le _ _).trans ((add_le_add (hk c hc) (hk' c hc)).trans_eq (by ring))

theorem r3_pair_saving_of_short (hp : HBTupleSaving r3PairShort) :
    HBTupleSaving hbPairError :=
  r3_tuples_add r3_pair_decomp hp (r3_tuples_of_pointwise r3_pair_long_pointwise)

theorem r3_quad_saving_of_short (hq : HBTupleSaving r3QuadShort) :
    HBTupleSaving hbQuadError :=
  r3_tuples_add r3_quad_decomp hq (r3_tuples_add (fun _ _ => rfl)
    (r3_tuples_of_pointwise r3_quad_long_log_pointwise)
    (r3_tuples_of_pointwise r3_quad_long_zeta_pointwise))

theorem frozen_of_short_tuples (hp : HBTupleSaving r3PairShort)
    (hq : HBTupleSaving r3QuadShort) : Frozen :=
  frozen_of_two_tuple_bounds (r3_pair_saving_of_short hp) (r3_quad_saving_of_short hq)

theorem frozen_of_short_boxes (hp : hbBoxEstimates r3PairShort)
    (hq : hbBoxEstimates r3QuadShort) : Frozen :=
  frozen_of_short_tuples (hb_tuples_of_boxes hp) (hb_tuples_of_boxes hq)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3Transfer

-/
section
open ArithmeticFunction Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r3Sum (H : ℕ) (f : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ n ∈ (Ico 1 H).filter Odd, f n * hbKernel H r n

def r3Valid (H P b : ℕ) (B : ArithmeticFunction ℝ) (f : ℕ → ℝ) : Prop :=
  (∀ n ∈ Ico 1 H, |f n| ≤ Real.log H * (n.divisors.card:ℝ)^b) ∧
  ∃ E : Finset ℕ, (E.card:ℝ) ≤ (H:ℝ) / (Real.log H)^P ∧
    ∀ n ∈ Ico 1 H, Odd n → r3Core H P n → n ∉ E → f n = B n

theorem r3_eventually_transfer (J b : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ (S : Finset ℕ) (c : ℕ → ℝ)
      (A B : ArithmeticFunction ℝ) (f : ℕ → ℝ),
      S ⊆ Ioc 0 H → (∀ r ∈ S, |c r| ≤ (J+1:ℝ)*(r.divisors.card : ℝ)^J) →
      r3Near H (Real.log H) b A B → r3Valid H (r3Power J b) b B f →
      |weightedError S c (fun r => hbCentered H r A) - weightedError S c (r3Sum H f)| ≤
        ε * ((H:ℝ)/Real.log H) := by
  classical
  let P := r3Power J b
  filter_upwards [r3_sparse_saving J b he, r3_drop_card P] with H h hdrop S c A B f hs hc hn hf
  obtain ⟨hfb,E,hE,hgood⟩ := hf
  let I := (Ico 1 H).filter Odd
  let V := I.filter (fun n => A n ≠ f n)
  have hvi : V ⊆ Ico 1 H := (filter_subset _ _).trans (filter_subset _ _)
  have hv : V ⊆ r3Drop H P ∪ E := by
    intro n ha
    obtain ⟨hi,hne⟩ := mem_filter.mp ha
    by_cases he' : n ∈ E
    · exact mem_union_right _ he'
    refine mem_union_left _ (mem_filter.mpr ⟨hi,fun hcore => hne ?_⟩)
    obtain ⟨hi,ho⟩ := mem_filter.mp hi
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    exact ((hn.2 n (mem_Ioc.mpr ⟨h₁,h₂.le⟩)).2.2 hcore.2.2).trans
      (hgood n hi ho hcore he').symm
  have hcard : (V.card:ℝ) ≤ 4*(H:ℝ) / (Real.log H)^P := by
    have hh : (V.card:ℝ) ≤ ((r3Drop H P).card:ℝ) + E.card := by
      exact_mod_cast (card_le_card hv).trans (card_union_le _ _)
    exact hh.trans ((add_le_add hdrop hE).trans_eq (by unfold P; ring))
  let g (n : ℕ) := A n - f n
  have hg (n : ℕ) (ha : n ∈ V) : |g n| ≤ (2*Real.log H)*(n.divisors.card:ℝ)^b := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (hvi ha)
    exact (abs_sub _ _).trans ((add_le_add (hn.2 n (mem_Ioc.mpr ⟨h₁,h₂.le⟩)).1
      (hfb n (hvi ha))).trans_eq (by ring))
  have hw : weightedError S c (fun r => hbCentered H r A) - weightedError S c (r3Sum H f) =
      weightedError S c (fun r => ∑ n ∈ V, g n * hbKernel H r n) := by
    unfold weightedError
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    dsimp only [hbCentered,r3Sum]
    rw [← mul_sub, ← sum_sub_distrib]
    congr 1
    simp only [← sub_mul]
    exact (sum_subset (show V ⊆ I from filter_subset _ _) (fun n hi hv' => by
      have he' : A n = f n := by by_contra hne; exact hv' (mem_filter.mpr ⟨hi,hne⟩)
      simp [g,he'])).symm
  rw [hw]
  exact h S V c g hs hvi hc hg hcard

def r3Reduced (b : ℕ) (B : ℕ → ArithmeticFunction ℝ) : Prop :=
  DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∃ f : ℕ → ℝ, r3Valid (2^k) (r3Power J b) b (B (2^k)) f ∧
      ∀ c : ℕ → ℝ, HasRequiredSplittings J k c →
        |weightedError (highModuliAbove (49999/100000) k) c (r3Sum (2^k) f)| ≤ ε * scale k

theorem r3_moduli_le (k : ℕ) :
    highModuliAbove (49999/100000) k ⊆ Ioc 0 (2^k) := by
  have h₀ : (1:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast (one_le_pow₀ (by decide : (1:ℕ) ≤ 2))
  have hd : hbD k ≤ 2^k := by
    simpa only [hbD,Real.rpow_one,Nat.floor_natCast] using Nat.floor_mono
      (Real.rpow_le_rpow_of_exponent_le h₀ (show (14/25:ℝ) ≤ 1 by norm_num))
  intro r hr
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hr).1
  exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt h₁,h₂.trans hd⟩

theorem r3_of_reduced {b : ℕ} {A B : ℕ → ArithmeticFunction ℝ}
    (hn : ∀ {H : ℕ}, 0 < H → r3Near H (Real.log H) b (A H) (B H))
    (h : r3Reduced b B) : HBTupleSaving (fun H r => hbCentered H r (A H)) := by
  intro hg J ε he
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [h hg J _ (half_pos he),ht.eventually (r3_eventually_transfer J b (half_pos he))]
    with k hk htr c hc
  obtain ⟨f,hf,hw⟩ := hk
  have h₁ := htr _ c _ _ f (r3_moduli_le k) (fun r hr => hc.1 r ((hb_modulus_ranges k).2.2 hr))
    (hn (by positivity)) hf
  have h₂ := hw c hc.2
  have hsum := (abs_sub_le (weightedError (highModuliAbove (49999/100000) k) c
    (fun r => hbCentered (2^k) r (A (2^k))))
    (weightedError (highModuliAbove (49999/100000) k) c (r3Sum (2^k) f)) 0)
  rw [sub_zero,sub_zero] at hsum
  exact hsum.trans ((add_le_add h₁ h₂).trans_eq (by unfold scale; ring))

theorem frozen_of_clean_products (hp : r3Reduced 1 r3PairClean)
    (hq : r3Reduced 3 r3QuadClean) : Frozen :=
  frozen_of_short_tuples (r3_of_reduced (A := r3Pair) r3_pair_near hp)
    (r3_of_reduced (A := r3Quad) r3_quad_near hq)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3Tiles

-/
section
open ArithmeticFunction Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

structure R3Tiles (α : Type) where
  cells : Finset α
  base : α → ℝ
  wt : α → ArithmeticFunction ℝ

variable {α β : Type}

def R3Tiles.join (x : R3Tiles α) (y : R3Tiles β) : R3Tiles (α × β) where
  cells := x.cells ×ˢ y.cells
  base := fun p => x.base p.1 * y.base p.2
  wt := fun p => x.wt p.1 * y.wt p.2

structure R3Cover (H W b d : ℕ) (M : ℝ) (A : ArithmeticFunction ℝ) (x : R3Tiles α) : Prop where
  pos : 0 ≤ M
  mass : ∀ n ∈ Ico 1 H, ∑ i ∈ x.cells, |x.wt i n| ≤ M*(n.divisors.card:ℝ)^b
  agree : ∀ n ∈ Ico 1 H, n ∉ r3Walls H W → ∑ i ∈ x.cells, x.wt i n = A n
  band : ∀ i ∈ x.cells, ∀ n : ℕ, x.wt i n ≠ 0 → 1 ≤ x.base i ∧ x.base i ≤ n ∧
    (n:ℝ) ≤ (1+r3Rho H W)^d * x.base i

theorem r3_not_walls_dvd {H W n a : ℕ} (hn : n ∈ Ico 1 H)
    (hd : a ∣ n) (h : n ∉ r3Walls H W) : a ∉ r3Walls H W := by
  have hh (C : ℕ) (ha : a ∈ r3Wall H W C) : n ∈ r3Wall H W C := by
    obtain ⟨_,d,h₁,h₂⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hn,d,Nat.mem_divisors.mpr
      ⟨(Nat.dvd_of_mem_divisors h₁).trans hd, by have := mem_Ico.mp hn; omega⟩,h₂⟩
  intro ha
  exact h (mem_union.mpr ((mem_union.mp ha).imp (hh _) (hh _)))

theorem r3_tile_factors {n H : ℕ} (hn : n ∈ Ico 1 H) {p : ℕ × ℕ}
    (hp : p ∈ n.divisorsAntidiagonal) :
    p.1 ∣ n ∧ p.2 ∣ n ∧ p.1 ∈ Ico 1 H ∧ p.2 ∈ Ico 1 H := by
  obtain ⟨he,h₀⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  have h₁ : p.1 ∣ n := ⟨p.2,he.symm⟩
  have h₂ : p.2 ∣ n := ⟨p.1,by rw [mul_comm]; exact he.symm⟩
  have hm (a : ℕ) (ha : a ∣ n) : a ∈ Ico 1 H := mem_Ico.mpr
    ⟨Nat.pos_of_dvd_of_pos ha (mem_Ico.mp hn).1,
      (Nat.le_of_dvd (mem_Ico.mp hn).1 ha).trans_lt (mem_Ico.mp hn).2⟩
  exact ⟨h₁,h₂,hm _ h₁,hm _ h₂⟩

private theorem r3_cells_mul (x : R3Tiles α) (y : R3Tiles β) (n : ℕ)
    (f : ℝ → ℝ) (hf : ∀ a b, f (a*b) = f a*f b) :
    (∑ p ∈ x.cells ×ˢ y.cells, ∑ t ∈ n.divisorsAntidiagonal,
      f (x.wt p.1 t.1 * y.wt p.2 t.2)) =
    ∑ t ∈ n.divisorsAntidiagonal,
      (∑ i ∈ x.cells, f (x.wt i t.1)) * (∑ j ∈ y.cells, f (y.wt j t.2)) := by
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_product,sum_mul_sum]
  simp only [hf]

theorem R3Cover.join {H W i j a b : ℕ} {M N : ℝ} {A B : ArithmeticFunction ℝ}
    {x : R3Tiles α} {y : R3Tiles β}
    (hx : R3Cover H W i a M A x) (hy : R3Cover H W j b N B y) :
    R3Cover H W (i+j+1) (a+b) (M*N) (A*B) (x.join y) := by
  have hm := hx.pos
  have hk := hy.pos
  have hρ : 0 ≤ r3Rho H W := by
    have := Real.log_natCast_nonneg H
    unfold r3Rho; positivity
  refine ⟨mul_nonneg hm hk, ?_, ?_, ?_⟩
  · intro n hn
    simp only [R3Tiles.join,ArithmeticFunction.mul_apply]
    apply (sum_le_sum fun p _ => abs_sum_le_sum_abs _ _).trans
    rw [r3_cells_mul x y n (fun a => |a|) abs_mul]
    calc
      _ ≤ ∑ _ ∈ n.divisorsAntidiagonal, M*(n.divisors.card:ℝ)^i * (N*(n.divisors.card:ℝ)^j) := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨h₁,h₂,h₃,h₄⟩ := r3_tile_factors hn hp
        have ht (u k : ℕ) (hu : u ∣ n) : (u.divisors.card:ℝ)^k ≤ (n.divisors.card:ℝ)^k := by
          apply pow_le_pow_left₀ (by positivity)
          exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd (by have := mem_Ico.mp hn; omega : n ≠ 0) hu)
        exact mul_le_mul ((hx.mass _ h₃).trans (mul_le_mul_of_nonneg_left (ht _ i h₁) hm))
          ((hy.mass _ h₄).trans (mul_le_mul_of_nonneg_left (ht _ j h₂) hk))
          (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      _ = _ := by
        rw [Nat.sum_divisorsAntidiagonal (fun _ _ => M*(n.divisors.card:ℝ)^i * (N*(n.divisors.card:ℝ)^j)),
          sum_const,nsmul_eq_mul,pow_succ,pow_add]
        ring
  · intro n hn hn'
    simp only [R3Tiles.join,ArithmeticFunction.mul_apply]
    refine (r3_cells_mul x y n id (fun _ _ => rfl)).trans ?_
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨h₁,h₂,h₃,h₄⟩ := r3_tile_factors hn hp
    exact congrArg₂ (· * ·) (hx.agree _ h₃ (r3_not_walls_dvd hn h₁ hn'))
      (hy.agree _ h₄ (r3_not_walls_dvd hn h₂ hn'))
  · intro p hp n hn
    obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
    simp only [R3Tiles.join, ArithmeticFunction.mul_apply] at hn
    obtain ⟨t,ht,hw⟩ := exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨ha,hb,hc⟩ := hx.band _ hp₁ _ (left_ne_zero_of_mul hw)
    obtain ⟨hd,he,hf⟩ := hy.band _ hp₂ _ (right_ne_zero_of_mul hw)
    have ha₀ := zero_lt_one.trans_le ha
    have hd₀ := zero_lt_one.trans_le hd
    simp only [R3Tiles.join, ← (Nat.mem_divisorsAntidiagonal.mp ht).1,Nat.cast_mul]
    refine ⟨one_le_mul_of_one_le_of_one_le ha hd,
      mul_le_mul hb he (by positivity) (by positivity),?_⟩
    exact (mul_le_mul hc hf (by positivity) (by positivity)).trans_eq (by rw [pow_add]; ring)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3Keep

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
variable {α : Type}

def r3Keep (H P d : ℕ) (x : R3Tiles α) : Finset α :=
  x.cells.filter (fun i => (H:ℝ) / (Real.log H)^P ≤ 2*x.base i ∧
    (1+r3Rho H (P+2))^d*x.base i < H)

def r3Retained (H P d : ℕ) (x : R3Tiles α) (n : ℕ) : ℝ :=
  ∑ i ∈ r3Keep H P d x, x.wt i n

theorem r3_retained_mass {H P b d : ℕ} {x : R3Tiles α} {B : ArithmeticFunction ℝ}
    (hc : R3Cover H (P+2) b d (Real.log H) B x) {n : ℕ} (hn : n ∈ Ico 1 H) :
    |r3Retained H P d x n| ≤ Real.log H * (n.divisors.card:ℝ)^b := by
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)).trans
      (hc.mass n hn))

theorem r3_individual_mass {H W b d : ℕ} {x : R3Tiles α} {B : ArithmeticFunction ℝ}
    (hc : R3Cover H W b d (Real.log H) B x) {i : α} (hi : i ∈ x.cells)
    {n : ℕ} (hn : n ∈ Ico 1 H) :
    |x.wt i n| ≤ Real.log H * (n.divisors.card:ℝ)^b :=
  (single_le_sum (f := fun j => |x.wt j n|) (fun _ _ => abs_nonneg _) hi).trans (hc.mass n hn)

theorem r3_kept_support {H P b d : ℕ} {x : R3Tiles α} {B : ArithmeticFunction ℝ}
    (hc : R3Cover H (P+2) b d (Real.log H) B x)
    {i : α} (hi : i ∈ r3Keep H P d x) {n : ℕ} (hn : x.wt i n ≠ 0) :
    (H:ℝ)/(Real.log H)^P ≤ 2*n ∧ n < H := by
  obtain ⟨hi,hl,hu⟩ := mem_filter.mp hi
  obtain ⟨_,ha,hb⟩ := hc.band i hi n hn
  exact ⟨hl.trans (by gcongr),by exact_mod_cast hb.trans_lt hu⟩

theorem r3_kept_valid {H P b d : ℕ} {x : R3Tiles α} {B : ArithmeticFunction ℝ}
    (hc : R3Cover H (P+2) b d (Real.log H) B x) (hd : d ≤ 8)
    (hw : ((r3Walls H (P+2)).card:ℝ) ≤ (H:ℝ)/(Real.log H)^P)
    (hmesh : (1+r3Rho H (P+2))^8 ≤ 2 ∧
      (1+r3Rho H (P+2))^8 ≤ 1+(Real.log H ^ P)⁻¹) :
    r3Valid H P b B (r3Retained H P d x) := by
  refine ⟨fun _ hn => r3_retained_mass hc hn,r3Walls H (P+2),hw,?_⟩
  intro n hn _ hcore hs
  unfold r3Retained
  rw [← hc.agree n hn hs]
  refine sum_subset (filter_subset _ _) fun i hi hbad => ?_
  by_contra hne
  obtain ⟨ha,hb,hd'⟩ := hc.band i hi n hne
  have ha₀ := zero_lt_one.trans_le ha
  have hl := Real.log_natCast_nonneg H
  have hr : 0 ≤ r3Rho H (P+2) := by unfold r3Rho; positivity
  have hz := pow_le_pow_right₀ (show 1 ≤ 1+r3Rho H (P+2) by linarith) hd
  obtain ⟨hm,hu,_⟩ := hcore
  have hnH := (mem_Ico.mp hn).2
  rw [Nat.cast_sub hnH.le,div_eq_mul_inv] at hu
  refine hbad (mem_filter.mpr ⟨hi,hm.le.trans (hd'.trans
    (mul_le_mul_of_nonneg_right (hz.trans hmesh.1) ha₀.le)),?_⟩)
  calc
    _ ≤ (1+(Real.log H ^ P)⁻¹)*(n:ℝ) := mul_le_mul (hz.trans hmesh.2) hb ha₀.le (by positivity)
    _ = (n:ℝ) + n*(Real.log H ^ P)⁻¹ := by ring
    _ ≤ (n:ℝ) + H*(Real.log H ^ P)⁻¹ := by gcongr
    _ < H := by linarith

theorem r3Sum_retained (H P d : ℕ) (x : R3Tiles α) (r : ℕ) :
    r3Sum H (r3Retained H P d x) r = ∑ i ∈ r3Keep H P d x, hbCentered H r (x.wt i) := by
  simp only [r3Sum,r3Retained,sum_mul,hbCentered]
  rw [sum_comm]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3Slots

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r3Factors (H n : ℕ) :=
  n.divisors.filter (fun d => smoothMask (r3Primes H : Set ℕ) d = 1 ∧
    roughMask (r3Primes H : Set ℕ) (n/d) = 1)

theorem r3_factor_card (H : ℕ) {n : ℕ} (hn : 0 < n) : (r3Factors H n).card = 1 := by
  let P := (r3Primes H : Set ℕ)
  have he : (∑ d ∈ n.divisors, smoothMask P d * roughMask P (n/d)) = 1 := by
    simpa only [mul_one] using sum_smooth_rough_factorization_weight P hn (fun _ => 1)
  have hc : ((r3Factors H n).card:ℝ) = 1 := by
    calc
      _ = ∑ _ ∈ r3Factors H n, (1:ℝ) := by simp
      _ = ∑ d ∈ n.divisors, smoothMask P d * roughMask P (n/d) := by
        rw [r3Factors,sum_filter]
        refine sum_congr rfl fun d _ => ?_
        dsimp only [P]
        rw [smoothMask_apply,roughMask_apply]
        split_ifs <;> simp_all only [zero_mul,mul_zero,one_mul,one_ne_zero,zero_ne_one,
          false_and,and_false,and_self,not_true_eq_false,not_false_eq_true] <;> tauto
      _ = _ := he
  exact_mod_cast hc

def r3S (H n : ℕ) := ∑ d ∈ r3Factors H n, d
def r3T (H n : ℕ) := n / r3S H n

theorem r3_factor_singleton (H : ℕ) {n : ℕ} (hn : 0 < n) :
    r3Factors H n = {r3S H n} := by
  obtain ⟨d,hd⟩ := card_eq_one.mp (r3_factor_card H hn)
  simp [r3S,hd]

theorem r3_factors (H : ℕ) {n : ℕ} (hn : 0 < n) :
    r3S H n ∣ n ∧ 0 < r3S H n ∧ 0 < r3T H n ∧ r3S H n * r3T H n = n ∧
    smoothMask (r3Primes H : Set ℕ) (r3S H n) = 1 ∧
    roughMask (r3Primes H : Set ℕ) (r3T H n) = 1 := by
  have hm : r3S H n ∈ r3Factors H n := (r3_factor_singleton H hn).symm ▸ mem_singleton_self _
  obtain ⟨h,h₁,h₂⟩ := mem_filter.mp hm
  have hd := Nat.dvd_of_mem_divisors h
  have hp := Nat.pos_of_mem_divisors h
  exact ⟨hd,hp,Nat.div_pos (Nat.le_of_dvd hn hd) hp,Nat.mul_div_cancel' hd,h₁,h₂⟩

theorem r3_factor_unique {H s t : ℕ} (hs : smoothMask (r3Primes H : Set ℕ) s = 1)
    (ht : roughMask (r3Primes H : Set ℕ) t = 1) :
    r3S H (s*t) = s ∧ r3T H (s*t) = t := by
  have hs₀ : s ≠ 0 := by intro h; simp [h] at hs
  have ht₀ : t ≠ 0 := by intro h; simp [h] at ht
  have hd : s*t/s = t := Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hs₀)
  have hm : s ∈ r3Factors H (s*t) :=
    mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,mul_ne_zero hs₀ ht₀⟩,hs,by rwa [hd]⟩
  rw [r3_factor_singleton H (Nat.pos_of_ne_zero (mul_ne_zero hs₀ ht₀)),mem_singleton] at hm
  exact ⟨hm.symm,by unfold r3T; rw [← hm,hd]⟩

def r3Key (H W n : ℕ) := (r3Bin H W (r3S H n),r3Bin H W (r3T H n))
def r3Size (H W : ℕ) (p : ℕ × ℕ) := r3Base H W p.1 * r3Base H W p.2

def r3Slot (H W C : ℕ) (A : ArithmeticFunction ℝ) : R3Tiles (ℕ × ℕ) where
  cells := ((range (r3Count H W)) ×ˢ (range (r3Count H W))).filter
    (fun p => (1+r3Rho H W)^2 * r3Size H W p ≤ C)
  base := r3Size H W
  wt := fun p => ⟨fun n =>
    if n ≤ H ∧ r3Key H W n = p then r3Clean H A n else 0, by simp⟩

theorem r3_key_bound {H : ℕ} (hH : 1 < H) (W : ℕ) {n : ℕ} (hn : n ∈ Ioc 0 H) :
    r3Key H W n ∈ range (r3Count H W) ×ˢ range (r3Count H W) ∧
    1 ≤ r3Size H W (r3Key H W n) ∧ r3Size H W (r3Key H W n) ≤ n ∧
    (n:ℝ) ≤ (1+r3Rho H W)^2 * r3Size H W (r3Key H W n) := by
  obtain ⟨hp,hu⟩ := mem_Ioc.mp hn
  obtain ⟨hd,hs,ht,he,_⟩ := r3_factors H hp
  obtain ⟨h₁,h₂,h₃,h₄⟩ := r3_grid_point hH W _ (mem_Ioc.mpr ⟨hs,(Nat.le_of_dvd hp hd).trans hu⟩)
  obtain ⟨h₅,h₆,h₇,h₈⟩ := r3_grid_point hH W _ (mem_Ioc.mpr
    ⟨ht,(Nat.le_of_dvd hp (Nat.div_dvd_of_dvd hd)).trans hu⟩)
  have hprod : (r3S H n:ℝ) * r3T H n = n := by exact_mod_cast he
  have hρ := r3_rho_nonneg H W
  have hx := zero_lt_one.trans_le h₂
  have hy := zero_lt_one.trans_le h₆
  refine ⟨mem_product.mpr ⟨mem_range.mpr h₁,mem_range.mpr h₅⟩,
    one_le_mul_of_one_le_of_one_le h₂ h₆,
    (mul_le_mul h₃ h₇ (by positivity) (by positivity)).trans_eq hprod,?_⟩
  exact hprod.symm.le.trans ((mul_le_mul h₄ h₈ (by positivity) (by positivity)).trans_eq
    (by unfold r3Size r3Key; dsimp only; ring))

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3Covered

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r3_slot_cover {H W C : ℕ} (hH : 1 < H)
    (hc : C = r3Cut H ∨ C = Nat.sqrt H) {A : ArithmeticFunction ℝ} {M : ℝ}
    (hm : r3Near H M 0 A (r3Clean H A)) (ha : ∀ n : ℕ, C < n → A n = 0) :
    R3Cover H W 0 2 M (r3Clean H A) (r3Slot H W C A) := by
  let x := r3Slot H W C A
  have hw (n : ℕ) (hn : n ≤ H) (p : ℕ × ℕ) :
      x.wt p n = if p = r3Key H W n then r3Clean H A n else 0 := by
    simp [x,r3Slot,hn,eq_comm]
  refine ⟨hm.1,?_,?_,?_⟩
  · intro n hn
    obtain ⟨h₀,h₁⟩ := mem_Ico.mp hn
    have ht := (hm.2 n (mem_Ioc.mpr ⟨h₀,h₁.le⟩)).2.1
    change (∑ p ∈ x.cells, |x.wt p n|) ≤ _
    simp only [hw n h₁.le,apply_ite abs,abs_zero,sum_ite_eq']
    split
    · exact ht
    · exact (abs_nonneg _).trans ht
  · intro n hn hv
    obtain ⟨h₀,h₁⟩ := mem_Ico.mp hn
    obtain ⟨hk,_,hl,_⟩ := r3_key_bound hH W (mem_Ioc.mpr ⟨h₀,h₁.le⟩)
    change (∑ p ∈ x.cells, x.wt p n) = _
    simp only [hw n h₁.le,sum_ite_eq']
    split
    · rfl
    next h =>
      by_cases hu : C < n
      · simp [r3Clean,ha n hu]
      have hh : (C:ℝ) < (1+r3Rho H W)^2 * r3Size H W (r3Key H W n) :=
        lt_of_not_ge (fun h' => h (mem_filter.mpr ⟨hk,h'⟩))
      have hρ := r3_rho_nonneg H W
      have hv' : n ∈ r3Wall H W C := by
        refine mem_filter.mpr ⟨hn,n,Nat.mem_divisors_self n (by omega),?_,by omega⟩
        rw [div_lt_iff₀ (by positivity),mul_comm]
        exact hh.trans_le (mul_le_mul_of_nonneg_left hl (by positivity))
      apply False.elim
      apply hv
      rcases hc with rfl|rfl
      · exact mem_union_left _ hv'
      · exact mem_union_right _ hv'
  · intro p _ n hne
    have hn : 0 < n := Nat.pos_of_ne_zero (by intro he; simp [he] at hne)
    have hkey : n ≤ H ∧ r3Key H W n = p := by
      by_contra h
      simp [r3Slot,h] at hne
    rw [← hkey.2]
    exact (r3_key_bound hH W (mem_Ioc.mpr ⟨hn,hkey.1⟩)).2

def r3LogTiles (H W : ℕ) := r3Slot H W (r3Cut H) (r3L H)
def r3MobTiles (H W : ℕ) := r3Slot H W (Nat.sqrt H) (r3M H)
def r3OneTiles (H W : ℕ) := r3Slot H W (r3Cut H) (r3Z H)
def r3TwoTiles (H W : ℕ) := (r3LogTiles H W).join (r3MobTiles H W)
def r3FourTiles (H W : ℕ) := (r3TwoTiles H W).join ((r3OneTiles H W).join (r3MobTiles H W))

theorem r3_mob_cover {H : ℕ} (hh : 1 < H) (W : ℕ) :
    R3Cover H W 0 2 1 (r3Clean H (r3M H)) (r3MobTiles H W) :=
  r3_slot_cover hh (.inr rfl) (r3_m_near H) (fun n hn => by simp [r3M,truncatedMoebius,hn.not_ge])

theorem r3_two_cover {H : ℕ} (hh : 1 < H) (W : ℕ) :
    R3Cover H W 1 4 (Real.log H) (r3PairClean H) (r3TwoTiles H W) := by
  have h₀ := Real.log_natCast_nonneg H
  have h : r3Near H (Real.log H) 0 (r3L H) (r3Clean H (r3L H)) := by
    apply r3_clean_near h₀
    intro n hn
    obtain ⟨hp,hu⟩ := mem_Ioc.mp hn
    change |if n ≤ r3Cut H then Real.log n else 0| ≤ Real.log H
    split
    · rw [abs_of_nonneg (Real.log_natCast_nonneg n)]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hu)
    · rwa [abs_zero]
  have hl := r3_slot_cover (W := W) hh (.inl rfl) h
    (fun n hn => by simp [r3L,r3Short,hn.not_ge])
  have ht := hl.join (r3_mob_cover hh W)
  rw [mul_one] at ht
  exact ht

theorem r3_four_cover {H : ℕ} (hh : 1 < H) (W : ℕ) :
    R3Cover H W 3 8 (Real.log H) (r3QuadClean H) (r3FourTiles H W) := by
  have h : r3Near H 1 0 (r3Z H) (r3Clean H (r3Z H)) := by
    apply r3_clean_near zero_le_one
    intro n hn
    have hn' := (mem_Ioc.mp hn).1.ne'
    by_cases hn₀ : n ≤ r3Cut H <;> simp [r3Z,r3Short,hn₀,hn']
  have hz := r3_slot_cover (W := W) hh (.inl rfl) h
    (fun n hn => by simp [r3Z,r3Short,hn.not_ge])
  have ht := (r3_two_cover hh W).join (hz.join (r3_mob_cover hh W))
  rw [mul_one,mul_one] at ht
  exact ht

theorem r3_slot_card (H W C : ℕ) (A : ArithmeticFunction ℝ) :
    (r3Slot H W C A).cells.card ≤ (r3Count H W)^2 := by
  exact (card_filter_le _ _).trans_eq (by rw [card_product,card_range,pow_two])

theorem r3_two_card (H W : ℕ) : (r3TwoTiles H W).cells.card ≤ (r3Count H W)^4 := by
  simp only [r3TwoTiles,R3Tiles.join,card_product]
  exact (Nat.mul_le_mul (r3_slot_card _ _ _ _) (r3_slot_card _ _ _ _)).trans_eq (by ring)

theorem r3_four_card (H W : ℕ) : (r3FourTiles H W).cells.card ≤ (r3Count H W)^8 := by
  simp only [r3FourTiles,R3Tiles.join,card_product]
  exact (Nat.mul_le_mul (r3_two_card H W)
    (Nat.mul_le_mul (r3_slot_card _ _ _ _) (r3_slot_card _ _ _ _))).trans_eq (by ring)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module ABLSmoothPartDiscardWeighted

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Finset MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

noncomputable section

private theorem abl_divisorPower_harmonic_bound {X : ℕ} (hX : 0 < X) (J : ℕ) :
    (∑ r ∈ Ioc 0 X, (r.divisors.card : ℝ) ^ J / (r : ℝ)) ≤ (1 + Real.log X) ^ (2 ^ J) := by
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  calc
    _ ≤ ∑ r ∈ Ioc 0 X, (fouvryTau (2 ^ J) r : ℝ) / (r : ℝ) := by
      refine sum_le_sum fun r hr => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rw [← fouvryTau_two]
      exact_mod_cast fouvryTau_pow_le 2 J (mem_Ioc.mp hr).1.ne'
    _ ≤ _ := by simpa only [Nat.floor_natCast] using sum_fouvryTau_div_le_real (2 ^ J) hX'

private theorem abl_divisorPower_total_bound {X : ℕ} (hX : 0 < X) (J : ℕ) :
    (∑ r ∈ Ioc 0 X, (r.divisors.card : ℝ) ^ J) ≤ (X : ℝ) * (1 + Real.log X) ^ (2 ^ J - 1) := by
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  simpa only [fouvryTau_two, Nat.floor_natCast] using sum_fouvryTau_pow_le_real (k := 2) (by decide) J hX'

 
 
theorem abl_sq_highSmoothModuli_totientPow_le {P : Finset ℕ} {X : ℕ} (hX : 0 < X) (Y : ℝ) (J : ℕ) :
    (∑ r ∈ ablHighSmoothModuli P X Y, (r.divisors.card : ℝ) ^ J / (r.totient : ℝ)) ^ 2 ≤
      ablHighSmoothReciprocalMass P X Y * (1 + Real.log X) ^ (2 ^ (2 * (J + 1)) + 1) := by
  let S := ablHighSmoothModuli P X Y
  let A (r : ℕ) := Real.sqrt ((r : ℝ)⁻¹)
  let B (r : ℕ) := A r * (r.divisors.card : ℝ) ^ (J + 1)
  let L := 1 + Real.log (X : ℝ)
  have hS : S ⊆ Ioc 0 X := filter_subset _ _
  have hA (r : ℕ) : A r ^ 2 = (r : ℝ)⁻¹ := Real.sq_sqrt (by positivity)
  have hAB (r : ℕ) : A r * B r = (r.divisors.card : ℝ) ^ (J + 1) / (r : ℝ) := by
    calc
      _ = A r ^ 2 * (r.divisors.card : ℝ) ^ (J + 1) := by dsimp only [B]; ring
      _ = _ := by rw [hA, div_eq_mul_inv, mul_comm]
  have hB (r : ℕ) : B r ^ 2 = (r.divisors.card : ℝ) ^ (2 * (J + 1)) / (r : ℝ) := by
    dsimp only [B]
    rw [mul_pow, hA, ← pow_mul, Nat.mul_comm (J + 1) 2, div_eq_mul_inv, mul_comm]
  have hw (r : ℕ) (hr : r ∈ S) : (r.divisors.card : ℝ) ^ J / (r.totient : ℝ) ≤ A r * B r := by
    have hr₀ := (mem_Ioc.mp (hS hr)).1
    have hφ : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr hr₀
    have hD : (r : ℝ) ≤ (r.totient : ℝ) * (r.divisors.card : ℝ) := by
      exact_mod_cast (fouvryTau_two r ▸ le_totient_mul_fouvryTau_two r)
    rw [hAB, div_le_div_iff₀ hφ (by exact_mod_cast hr₀), pow_succ]
    exact (mul_le_mul_of_nonneg_left hD (by positivity)).trans_eq (by ring)
  have hAr : (∑ r ∈ S, A r ^ 2) ≤ ablHighSmoothReciprocalMass P X Y * L := by
    simp only [hA]
    refine (abl_highSmoothModuli_harmonic_le P X Y).trans (mul_le_mul_of_nonneg_left ?_ ?_)
    · simpa only [pow_zero, pow_one, one_div, L] using abl_divisorPower_harmonic_bound hX 0
    · unfold ablHighSmoothReciprocalMass
      positivity
  have hBr : (∑ r ∈ S, B r ^ 2) ≤ L ^ (2 ^ (2 * (J + 1))) := by
    simp only [hB]
    exact (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)).trans
      (abl_divisorPower_harmonic_bound hX _)
  refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (sum_le_sum hw) 2).trans
    ((sum_mul_sq_le_sq_mul_sq S A B).trans ?_)
  refine (mul_le_mul hAr hBr (sum_nonneg fun _ _ => sq_nonneg _) (by unfold ablHighSmoothReciprocalMass L; positivity)).trans_eq ?_
  rw [pow_succ]
  ring

private theorem abl_shiftArgument_of_congruence {n H q : ℕ} (h : n ≡ H [MOD q]) :
    q ∣ ablShiftedDivisorArgument H n := by
  obtain ⟨k, hk⟩ := dvd_neg.mpr (Nat.modEq_iff_dvd.mp h)
  refine ⟨k.natAbs, ?_⟩
  simpa only [ablShiftedDivisorArgument, neg_sub, Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hk

 

 
theorem abl_fourth_norm_highSmoothCongruence_le {P : Finset ℕ} {H D : ℕ} (hH : 0 < H) (hD : D ≤ H)
    (Y : ℝ) (I R : Finset ℕ) (hI : I ⊆ Ioo 0 H) (hR : R ⊆ ablHighSmoothModuli P D Y)
    (c b : ℕ → ℂ) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (J K : ℕ)
    (hc : ∀ r ∈ R, ‖c r‖ ≤ C * (r.divisors.card : ℝ) ^ J)
    (hb : ∀ n ∈ I, ‖b n‖ ≤ M * (n.divisors.card : ℝ) ^ K) :
    ‖∑ r ∈ R, c r * ∑ n ∈ I.filter (fun n => n ≡ H [MOD r]), b n‖ ^ 4 ≤
      (C * M) ^ 4 * 2 * (H : ℝ) ^ 4 * ablHighSmoothReciprocalMass P H Y ^ 2 *
        (1 + Real.log (H : ℝ)) ^ ((2 ^ (4 * K) - 1) + (2 ^ (4 * (J + 1)) - 1)) := by
  classical
  let Δ := ablShiftedDivisorArgument H
  let T := I.filter (fun n => Δ n ∈ ablHighSmoothModuli P H Y)
  let f (n : ℕ) : ℝ := (n.divisors.card : ℝ) ^ K * ((Δ n).divisors.card : ℝ) ^ (J + 1)
  have hΔ (n : ℕ) (hn : n ∈ I) : Δ n ∈ Ioc 0 H := by
    obtain ⟨_, hnH⟩ := mem_Ioo.mp (hI hn)
    dsimp only [Δ, ablShiftedDivisorArgument]
    exact mem_Ioc.mpr (by omega)
  have hrare (n r : ℕ) (hn : n ∈ I) (hr : r ∈ R) (he : n ≡ H [MOD r]) : n ∈ T := by
    obtain ⟨_, d, hd, hdr⟩ := mem_filter.mp (hR hr)
    obtain ⟨hdI, hdf, hdY⟩ := mem_filter.mp hd
    have hdH : d ∈ Ioc 0 H := Ioc_subset_Ioc_right hD hdI
    exact mem_filter.mpr ⟨hn, mem_filter.mpr ⟨hΔ n hn, d,
      mem_filter.mpr ⟨hdH, hdf, hdY⟩, hdr.trans (abl_shiftArgument_of_congruence he)⟩⟩
  have hNorm : ‖∑ r ∈ R, c r * ∑ n ∈ I.filter (fun n => n ≡ H [MOD r]), b n‖ ≤
      (C * M) * ∑ n ∈ T, f n := by
    simp only [sum_filter, mul_sum]
    refine (norm_sum_le _ _).trans ?_
    have hSum : (∑ r ∈ R, ‖∑ n ∈ I, c r * if n ≡ H [MOD r] then b n else 0‖) ≤
        ∑ r ∈ R, ∑ n ∈ I, if n ≡ H [MOD r] then ‖c r‖ * ‖b n‖ else 0 := by
      refine sum_le_sum fun r _ => (norm_sum_le _ _).trans_eq (sum_congr rfl fun n _ => ?_)
      split_ifs <;> simp
    refine hSum.trans ?_
    rw [sum_comm, sum_filter]
    refine sum_le_sum fun n hn => ?_
    let U := R.filter (fun r => n ≡ H [MOD r])
    have hU : U ⊆ (Δ n).divisors := fun r hr => Nat.mem_divisors.mpr
      ⟨abl_shiftArgument_of_congruence (mem_filter.mp hr).2, (mem_Ioc.mp (hΔ n hn)).1.ne'⟩
    rw [← sum_filter]
    change (∑ r ∈ U, ‖c r‖ * ‖b n‖) ≤ if Δ n ∈ ablHighSmoothModuli P H Y then (C * M) * f n else 0
    by_cases ht : Δ n ∈ ablHighSmoothModuli P H Y
    · rw [ite_eq_left ht]
      calc
        _ ≤ ∑ _ ∈ U, (C * ((Δ n).divisors.card : ℝ) ^ J) * (M * (n.divisors.card : ℝ) ^ K) := by
          refine sum_le_sum fun r hr => mul_le_mul ?_ (hb n hn) (norm_nonneg _) (by positivity)
          refine (hc r (mem_filter.mp hr).1).trans (mul_le_mul_of_nonneg_left ?_ hC)
          apply pow_le_pow_left₀ (Nat.cast_nonneg _) _
          exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd (mem_Ioc.mp (hΔ n hn)).1.ne'
            (Nat.dvd_of_mem_divisors (hU hr)))
        _ ≤ ((Δ n).divisors.card : ℝ) * ((C * ((Δ n).divisors.card : ℝ) ^ J) * (M * (n.divisors.card : ℝ) ^ K)) := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hU) (by positivity)
        _ = _ := by dsimp only [f]; rw [pow_succ]; ring
    · have he : U = ∅ := eq_empty_iff_forall_notMem.mpr fun r hr =>
        ht (mem_filter.mp (hrare n r hn (mem_filter.mp hr).1 (mem_filter.mp hr).2)).2
      rw [he, sum_empty, ite_eq_right ht]
  have hcard : (T.card : ℝ) ≤ (H : ℝ) * ablHighSmoothReciprocalMass P H Y := by
    have he : T.card ≤ (ablHighSmoothModuli P H Y).card := by
      refine card_le_card_of_injOn Δ (fun n hn => (mem_filter.mp hn).2) ?_
      intro n hn m hm he
      have hnH := (mem_Ioo.mp (hI (mem_filter.mp hn).1)).2
      have hmH := (mem_Ioo.mp (hI (mem_filter.mp hm).1)).2
      dsimp only [Δ, ablShiftedDivisorArgument] at he
      omega
    exact (show (T.card : ℝ) ≤ ((ablHighSmoothModuli P H Y).card : ℝ) by exact_mod_cast he).trans
      (abl_card_highSmoothModuli_le P H Y)
  have hf : 0 ≤ ∑ n ∈ T, f n := sum_nonneg fun _ _ => by dsimp only [f]; positivity
  refine (pow_le_pow_left₀ (norm_nonneg _) hNorm 4).trans ?_
  rw [mul_pow]
  simp only [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hFirst := sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hFirst
  have hFourth : (∑ n ∈ T, f n) ^ 4 ≤ ((T.card : ℝ) * ∑ n ∈ T, f n ^ 2) ^ 2 := by
    have ht := pow_le_pow_left₀ (sq_nonneg _) hFirst 2
    simpa only [← pow_mul] using ht
  refine hFourth.trans ?_
  rw [mul_pow]
  let U := (Ioc 0 H).erase H
  have hTU : T ⊆ U := by
    intro n hn
    obtain ⟨hn₀, hnH⟩ := mem_Ioo.mp (hI (mem_filter.mp hn).1)
    exact mem_erase.mpr ⟨hnH.ne, mem_Ioc.mpr ⟨hn₀, hnH.le⟩⟩
  let L := 1 + Real.log (H : ℝ)
  have hSecond : (∑ n ∈ T, f n ^ 2) ^ 2 ≤
      ((H : ℝ) * L ^ (2 ^ (4 * K) - 1)) * (2 * ((H : ℝ) * L ^ (2 ^ (4 * (J + 1)) - 1))) := by
    have he := sum_mul_sq_le_sq_mul_sq T (fun n => (n.divisors.card : ℝ) ^ (2 * K))
      (fun n => ((Δ n).divisors.card : ℝ) ^ (2 * (J + 1)))
    have ht : (∑ n ∈ T, f n ^ 2) ^ 2 ≤
        (∑ n ∈ T, (n.divisors.card : ℝ) ^ (4 * K)) * ∑ n ∈ T, ((Δ n).divisors.card : ℝ) ^ (4 * (J + 1)) := by
      simpa only [f, mul_pow, ← pow_mul, Nat.mul_comm K 2, Nat.mul_comm (J + 1) 2,
        Nat.mul_right_comm 2 K 2, Nat.mul_right_comm 2 (J + 1) 2] using he
    apply ht.trans
    refine mul_le_mul ?_ ?_ (sum_nonneg fun _ _ => by positivity) (by dsimp only [L]; positivity)
    · exact (sum_le_sum_of_subset_of_nonneg (hTU.trans (erase_subset _ _)) (fun _ _ _ => by positivity)).trans
        (abl_divisorPower_total_bound hH _)
    · exact (sum_le_sum_of_subset_of_nonneg hTU (fun _ _ _ => by positivity)).trans
        ((abl_sum_shifted_divisorPower_le (a := H) le_rfl _).trans
          (mul_le_mul_of_nonneg_left (abl_divisorPower_total_bound hH _) (by norm_num)))
  refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard _) hSecond (sq_nonneg _) (sq_nonneg _)).trans_eq ?_
  change _ = 2 * ((H : ℝ) ^ 4 * (ablHighSmoothReciprocalMass P H Y ^ 2 * L ^ _))
  rw [pow_add, mul_pow]
  ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module ABLSmoothPartRemoval

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Finset Filter

noncomputable section

private theorem abl_pow_div_le_inv_of_add_le {x : ℝ} (hx : 1 ≤ x) {a b c : ℕ} (h : a + b ≤ c) :
    x ^ a / x ^ c ≤ (x ^ b)⁻¹ := by
  have hx₀ := zero_lt_one.trans_le hx
  rw [← one_div, div_le_div_iff₀ (pow_pos hx₀ _) (pow_pos hx₀ _), one_mul, ← pow_add]
  exact pow_le_pow_right₀ hx h

private theorem abl_norm_highSmoothPrincipal_sq_le {P : Finset ℕ} {D : ℕ} (hD : 0 < D)
    (Y : ℝ) (R : Finset ℕ) (hR : R ⊆ ablHighSmoothModuli P D Y) (c : ℕ → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (J : ℕ) (hc : ∀ r ∈ R, ‖c r‖ ≤ C * (r.divisors.card : ℝ) ^ J) :
    ‖∑ r ∈ R, c r / (r.totient : ℂ)‖ ^ 2 ≤
      C ^ 2 * (ablHighSmoothReciprocalMass P D Y * (1 + Real.log (D : ℝ)) ^ (2 ^ (2 * (J + 1)) + 1)) := by
  have hNorm : ‖∑ r ∈ R, c r / (r.totient : ℂ)‖ ≤
      C * ∑ r ∈ ablHighSmoothModuli P D Y, (r.divisors.card : ℝ) ^ J / (r.totient : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ r ∈ R, C * ((r.divisors.card : ℝ) ^ J / (r.totient : ℝ)) := by
        refine sum_le_sum fun r hr => ?_
        rw [norm_div, Complex.norm_natCast, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (hc r hr) (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hR (fun _ _ _ => by positivity)) hC
  refine (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (abl_sq_highSmoothModuli_totientPow_le hD Y J) (sq_nonneg _)

 

 
theorem abl_eventually_removeHighSmooth_discrepancy {η : ℝ} (hη : 0 < η) (A J K V : ℕ) :
    ∃ F : ℝ, 0 < F ∧ ∀ᶠ H : ℕ in atTop, ∀ D : ℕ, 0 < D → D ≤ H →
      let P := Nat.primesLE (ablRoughPrimeBound (H : ℝ))
      let Y := (H : ℝ) ^ η
      ∀ (I R : Finset ℕ) (c b : ℕ → ℂ) {C M : ℝ}, 0 ≤ C → 0 ≤ M →
      I ⊆ Ioo 0 H → R ⊆ ablHighSmoothModuli P D Y →
      (∀ r ∈ R, ‖c r‖ ≤ C * (r.divisors.card : ℝ) ^ J) →
      (∀ n ∈ I, ‖b n‖ ≤ (M * Real.log (H : ℝ) ^ V) * (n.divisors.card : ℝ) ^ K) →
      ‖∑ r ∈ R, c r * ((∑ n ∈ I.filter (fun n => n ≡ H [MOD r]), b n) - ((H : ℕ) : ℂ) / (r.totient : ℂ))‖ ≤
        F * C * (M + 1) * (H : ℝ) / Real.log (H : ℝ) ^ A := by
  let E₁ : ℕ := (2 ^ (4 * K) - 1) + (2 ^ (4 * (J + 1)) - 1)
  let E₂ : ℕ := 2 ^ (2 * (J + 1)) + 1
  let U : ℕ := E₁ + E₂ + 4 * (A + V) + 1
  let F₁ : ℝ := 2 ^ (E₁ + 1)
  let F₂ : ℝ := 2 ^ E₂
  have hF₁ : 1 ≤ F₁ := one_le_pow₀ (by norm_num)
  have hF₂ : 1 ≤ F₂ := one_le_pow₀ (by norm_num)
  refine ⟨F₁ + F₂, by linarith, ?_⟩
  have hcast : Tendsto (fun H : ℕ => (H : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hcast.eventually (abl_eventually_highSmoothReciprocalMass_le hη U),
    (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 1] with H hTail hL D hD hDH
  dsimp only
  intro I R c b C M hC hM hI hR hc hb
  let P := Nat.primesLE (ablRoughPrimeBound (H : ℝ))
  let Y := (H : ℝ) ^ η
  let L := Real.log (H : ℝ)
  let T (X : ℕ) : ℝ := ablHighSmoothReciprocalMass P X Y
  let W : ℂ := ∑ r ∈ R, c r * ∑ n ∈ I.filter (fun n => n ≡ H [MOD r]), b n
  let Z : ℂ := ∑ r ∈ R, c r / (r.totient : ℂ)
  have hH := hD.trans_le hDH
  change 1 ≤ L at hL
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hT (X : ℕ) : 0 ≤ T X := sum_nonneg fun _ _ => by positivity
  have hLD : 1 + Real.log (D : ℝ) ≤ 2 * L := by
    have hLog := Real.log_le_log (show (0 : ℝ) < D by exact_mod_cast hD) (show (D : ℝ) ≤ H by exact_mod_cast hDH)
    change 1 + Real.log (D : ℝ) ≤ 2 * Real.log (H : ℝ)
    linarith
  have hAP : ‖W‖ ≤ F₁ * C * M * (H : ℝ) / L ^ A := by
    have hFour := abl_fourth_norm_highSmoothCongruence_le hH hDH Y I R hI hR c b hC
      (show 0 ≤ M * L ^ V by positivity) J K hc hb
    change ‖W‖ ^ 4 ≤ (C * (M * L ^ V)) ^ 4 * 2 * (H : ℝ) ^ 4 * (T H) ^ 2 * (1 + L) ^ E₁ at hFour
    have he : (L ^ V) ^ 4 * (T H) ^ 2 * (1 + L) ^ E₁ ≤ (2 : ℝ) ^ E₁ / L ^ (4 * A) := by
      calc
        _ ≤ (L ^ V) ^ 4 * ((L ^ U)⁻¹) ^ 2 * (2 * L) ^ E₁ := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hT H) (hTail H) _) (by positivity)) ?_
            (by positivity) (by positivity)
          exact pow_le_pow_left₀ (by linarith) (by linarith) _
        _ = (2 : ℝ) ^ E₁ * (L ^ (4 * V + E₁) / L ^ (2 * U)) := by
          rw [mul_pow (2 : ℝ), ← pow_mul, inv_pow, ← pow_mul, pow_add,
            Nat.mul_comm V 4, Nat.mul_comm U 2, div_eq_mul_inv]
          ring
        _ ≤ _ := by
          rw [show (2 : ℝ) ^ E₁ / L ^ (4 * A) = (2 : ℝ) ^ E₁ * (L ^ (4 * A))⁻¹ from div_eq_mul_inv _ _]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply abl_pow_div_le_inv_of_add_le hL
          calc
            _ = E₁ + 4 * (A + V) := by omega
            _ ≤ (E₁ + 4 * (A + V)) + (E₂ + 1) := Nat.le_add_right _ _
            _ = U := by dsimp only [U]; omega
            _ ≤ 2 * U := Nat.le_mul_of_pos_left U (by decide)
    have hFour' : ‖W‖ ^ 4 ≤ (F₁ * C * M * (H : ℝ) / L ^ A) ^ 4 := by
      calc
        _ ≤ (C * (M * L ^ V)) ^ 4 * 2 * (H : ℝ) ^ 4 * (T H) ^ 2 * (1 + L) ^ E₁ := hFour
        _ = (C * M * (H : ℝ)) ^ 4 * 2 * ((L ^ V) ^ 4 * (T H) ^ 2 * (1 + L) ^ E₁) := by ring
        _ ≤ (C * M * (H : ℝ)) ^ 4 * 2 * ((2 : ℝ) ^ E₁ / L ^ (4 * A)) :=
          mul_le_mul_of_nonneg_left he (by positivity)
        _ = F₁ * ((C * M * (H : ℝ) / L ^ A) ^ 4) := by
          dsimp only [F₁]
          rw [pow_succ, div_pow, ← pow_mul, Nat.mul_comm A 4]
          ring
        _ ≤ _ := by
          have hf : F₁ ≤ F₁ ^ 4 := by
            rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ]
            exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hF₁)
          have hEq : (F₁ * C * M * (H : ℝ) / L ^ A) ^ 4 = F₁ ^ 4 * (C * M * (H : ℝ) / L ^ A) ^ 4 := by ring
          rw [hEq]
          exact mul_le_mul_of_nonneg_right hf (by positivity)
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    apply (sq_le_sq₀ (sq_nonneg _) (sq_nonneg _)).mp
    simpa only [← pow_mul] using hFour'
  have hPr : ‖Z‖ ≤ F₂ * C / L ^ A := by
    have hSq := abl_norm_highSmoothPrincipal_sq_le hD Y R hR c hC J hc
    change ‖Z‖ ^ 2 ≤ C ^ 2 * (T D * (1 + Real.log (D : ℝ)) ^ E₂) at hSq
    have he : T D * (1 + Real.log (D : ℝ)) ^ E₂ ≤ (2 : ℝ) ^ E₂ / L ^ (2 * A) := by
      calc
        _ ≤ ((L ^ U)⁻¹) * (2 * L) ^ E₂ := mul_le_mul (hTail D)
          (pow_le_pow_left₀ (by linarith [Real.log_natCast_nonneg D]) hLD _) (by positivity) (by positivity)
        _ = (2 : ℝ) ^ E₂ * (L ^ E₂ / L ^ U) := by rw [mul_pow, div_eq_mul_inv]; ring
        _ ≤ _ := by
          rw [show (2 : ℝ) ^ E₂ / L ^ (2 * A) = (2 : ℝ) ^ E₂ * (L ^ (2 * A))⁻¹ from div_eq_mul_inv _ _]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply abl_pow_div_le_inv_of_add_le hL
          dsimp only [U]
          omega
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    calc
      _ ≤ C ^ 2 * ((2 : ℝ) ^ E₂ / L ^ (2 * A)) := hSq.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _))
      _ = F₂ * (C / L ^ A) ^ 2 := by dsimp only [F₂]; rw [div_pow, ← pow_mul, Nat.mul_comm A 2]; ring
      _ ≤ _ := by
        rw [show (F₂ * C / L ^ A) ^ 2 = F₂ ^ 2 * (C / L ^ A) ^ 2 by ring, pow_two F₂]
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans hF₂) hF₂) (sq_nonneg _)
  have he : (∑ r ∈ R, c r * ((∑ n ∈ I.filter (fun n => n ≡ H [MOD r]), b n) - ((H : ℕ) : ℂ) / (r.totient : ℂ))) =
      W - ((H : ℕ) : ℂ) * Z := by
    simp only [W, Z, mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    exact sum_congr rfl fun r _ => by ring
  rw [he]
  calc
    _ ≤ ‖W‖ + (H : ℝ) * ‖Z‖ := by simpa only [norm_mul, Complex.norm_natCast] using norm_sub_le W (((H : ℕ) : ℂ) * Z)
    _ ≤ F₁ * C * M * (H : ℝ) / L ^ A + (H : ℝ) * (F₂ * C / L ^ A) := add_le_add hAP (mul_le_mul_of_nonneg_left hPr (Nat.cast_nonneg _))
    _ ≤ _ := by
      rw [← mul_div_assoc, ← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h1 : F₁ * C * M * (H : ℝ) ≤ F₁ * C * (M + 1) * (H : ℝ) := by gcongr; linarith
      have h2 : (H : ℝ) * (F₂ * C) ≤ F₂ * C * (M + 1) * (H : ℝ) := by
        rw [mul_comm (H : ℝ)]
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (by linarith)) (Nat.cast_nonneg _)
      exact (add_le_add h1 h2).trans_eq (by ring)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module AdditiveBoxLargeSieve

-/
section
open Filter Finset MeasureTheory Set
open scoped Topology RealInnerProductSpace

namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

private theorem sample_le_local_average {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : Continuous g') {t δ : ℝ} (hδ : 0 < δ) :
    g t ≤ δ⁻¹ * (∫ y in Ioc t (t + δ), g y) + ∫ y in Ioc t (t + δ), ‖g' y‖ := by
  let I := Ioc t (t + δ)
  let B := ∫ y in I, ‖g' y‖
  have hle : t ≤ t + δ := by linarith
  have hgc : Continuous g := continuous_iff_continuousAt.mpr (fun y => (hg y).continuousAt)
  have hi (y : ℝ) (hy : y ∈ I) : g t ≤ g y + B := by
    have hy' : t ≤ y := hy.1.le
    have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ => hg z) (hg'.intervalIntegrable t y)
    have habs : ‖g y - g t‖ ≤ B := by
      rw [← hd]
      refine (intervalIntegral.norm_integral_le_integral_norm hy').trans ?_
      rw [intervalIntegral.integral_of_le hy']
      have hInt : IntegrableOn (fun z => ‖g' z‖) I :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 (hg'.norm.intervalIntegrable _ _)
      exact setIntegral_mono_set hInt (Eventually.of_forall (fun _ => norm_nonneg _))
        (Eventually.of_forall (fun z hz => ⟨hz.1, hz.2.trans hy.2⟩))
    have ha := neg_abs_le (g y - g t)
    rw [← Real.norm_eq_abs] at ha
    linarith
  have hInt : IntegrableOn g I :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 (hgc.intervalIntegrable _ _)
  have hconst (c : ℝ) : IntegrableOn (fun _ : ℝ => c) I :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 (continuous_const.intervalIntegrable _ _)
  have hm := setIntegral_mono_on (hconst (g t)) (hInt.add (hconst B)) measurableSet_Ioc hi
  change (∫ y in I, g t) ≤ ∫ y in I, g y + B at hm
  rw [integral_add hInt (hconst B), setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul] at hm
  have hvol : volume.real I = δ := by
    rw [show I = Ioc t (t + δ) from rfl, Real.volume_real_Ioc_of_le hle]
    ring
  rw [hvol] at hm
  change g t ≤ δ⁻¹ * (∫ y in I, g y) + B
  calc
    _ ≤ ((∫ y in I, g y) + δ * B) / δ := (le_div_iff₀ hδ).2 (by linarith)
    _ = _ := by field_simp

private theorem sum_integral_samples_le {ι : Type*} (S : Finset ι) (p : ι → ℝ) {δ : ℝ}
    (hδ : δ ≤ 1) (hp : ∀ j ∈ S, p j ∈ Set.Icc 0 1)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |p i - p j|)
    {g : ℝ → ℝ} (hg : Continuous g) (hn : ∀ t, 0 ≤ g t) :
    (∑ j ∈ S, ∫ t in Ioc (p j) (p j + δ), g t) ≤ ∫ t in Ioc (0 : ℝ) 2, g t := by
  let I (j : ι) := Ioc (p j) (p j + δ)
  have hsub (j : ι) (hj : j ∈ S) : I j ⊆ Ioc (0 : ℝ) 2 := by
    intro t ht
    have ht' : t ∈ Ioc (p j) (p j + δ) := ht
    exact ⟨(hp j hj).1.trans_lt ht'.1, ht'.2.trans (by linarith [(hp j hj).2])⟩
  have hd : (↑S : Set ι).PairwiseDisjoint I := by
    intro i hi j hj hij
    have hs := hsep i hi j hj hij
    refine Set.disjoint_left.mpr (fun t hi' hj' => ?_)
    change p i < t ∧ t ≤ p i + δ at hi'
    change p j < t ∧ t ≤ p j + δ at hj'
    by_cases H : p i ≤ p j
    · rw [abs_of_nonpos (sub_nonpos.mpr H)] at hs
      linarith [hi'.2, hj'.1]
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge H))] at hs
      linarith [hi'.1, hj'.2]
  have hgi : IntegrableOn g (Ioc (0 : ℝ) 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1 (hg.intervalIntegrable _ _)
  rw [← integral_biUnion_finset S (fun _ _ => measurableSet_Ioc) hd
    (fun j hj => hgi.mono_set (hsub j hj))]
  refine setIntegral_mono_set hgi (Eventually.of_forall hn) (Eventually.of_forall (fun t ht => ?_))
  simp only [mem_iUnion] at ht
  obtain ⟨j, hj, ht⟩ := ht
  exact hsub j hj ht

 
 
theorem sum_sample_le_of_separation {ι : Type*} (S : Finset ι) (p : ι → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hp : ∀ j ∈ S, p j ∈ Set.Icc 0 1)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |p i - p j|)
    {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g')
    (hn : ∀ t, 0 ≤ g t) :
    (∑ j ∈ S, g (p j)) ≤ δ⁻¹ * (∫ t in (0 : ℝ)..2, g t) + ∫ t in (0 : ℝ)..2, ‖g' t‖ := by
  have hgc : Continuous g := continuous_iff_continuousAt.mpr (fun t => (hg t).continuousAt)
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ ∑ j ∈ S, (δ⁻¹ * (∫ t in Ioc (p j) (p j + δ), g t) + ∫ t in Ioc (p j) (p j + δ), ‖g' t‖) :=
      sum_le_sum (fun _ _ => sample_le_local_average hg hg' hδ)
    _ = δ⁻¹ * (∑ j ∈ S, ∫ t in Ioc (p j) (p j + δ), g t) +
        (∑ j ∈ S, ∫ t in Ioc (p j) (p j + δ), ‖g' t‖) := by rw [sum_add_distrib, mul_sum]
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (sum_integral_samples_le S p hδ₁ hp hsep hgc hn) (inv_nonneg.mpr hδ.le))
      (sum_integral_samples_le S p hδ₁ hp hsep hg'.norm (fun _ => norm_nonneg _))

private def additiveWave (n : ℤ) (t : ℝ) : ℂ :=
  Complex.exp ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ))

def additiveBoxPolynomial (I : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ I, a n * additiveWave n t

private theorem additiveWave_hasDerivAt (n : ℤ) (t : ℝ) :
    HasDerivAt (additiveWave n) ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * additiveWave n t) t := by
  have hcast : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  let c := (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
  have he := (hcast.const_mul c).cexp
  change HasDerivAt (fun u : ℝ => Complex.exp (c * (u : ℂ))) (c * Complex.exp (c * (t : ℂ))) t
  simpa only [mul_one, mul_comm (Complex.exp (c * (t : ℂ))) c] using he

private theorem integral_additiveWave (n : ℤ) :
    (∫ t in (0 : ℝ)..2, additiveWave n t) = if n = 0 then 2 else 0 := by
  by_cases hn : n = 0
  · simp [hn, additiveWave]
  · let A := (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
    have hA : A ≠ 0 := mul_ne_zero (by exact_mod_cast hn)
      (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
    have hExp : Complex.exp (A * (2 : ℂ)) = 1 := by
      have h := Complex.exp_int_mul_two_pi_mul_I (2 * n)
      rw [show A * (2 : ℂ) = ((2 * n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
        push_cast [A]
        ring]
      simpa only [mul_assoc] using h
    change (∫ t in (0 : ℝ)..2, Complex.exp (A * (t : ℂ))) = _
    rw [integral_exp_mul_complex hA]
    simp [hn, hExp]

private theorem additiveWave_mul_conj (n m : ℕ) (t : ℝ) :
    additiveWave n t * star (additiveWave m t) = additiveWave ((n : ℤ) - m) t := by
  change additiveWave n t * (starRingEnd ℂ) (additiveWave m t) = _
  rw [additiveWave, additiveWave, ← Complex.exp_conj, ← Complex.exp_add, additiveWave]
  congr 1
  push_cast
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.conj_natCast]
  ring

 
 
theorem integral_norm_sq_additiveBoxPolynomial (I : Finset ℕ) (a : ℕ → ℂ) :
    (∫ t in (0 : ℝ)..2, ‖additiveBoxPolynomial I a t‖ ^ 2) = 2 * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have hP (t : ℝ) : (‖additiveBoxPolynomial I a t‖ ^ 2 : ℝ) =
      (∑ n ∈ I, ∑ m ∈ I, a n * star (a m) * additiveWave ((n : ℤ) - m) t).re := by
    have hc : ((‖additiveBoxPolynomial I a t‖ ^ 2 : ℝ) : ℂ) =
        additiveBoxPolynomial I a t * star (additiveBoxPolynomial I a t) := by
      rw [← Complex.normSq_eq_norm_sq]
      exact (Complex.mul_conj _).symm
    have he : additiveBoxPolynomial I a t * star (additiveBoxPolynomial I a t) =
        ∑ n ∈ I, ∑ m ∈ I, a n * star (a m) * additiveWave ((n : ℤ) - m) t := by
      unfold additiveBoxPolynomial
      rw [star_sum, sum_mul]
      refine sum_congr rfl (fun n _ => ?_)
      rw [mul_sum]
      refine sum_congr rfl (fun m _ => ?_)
      rw [star_mul, ← additiveWave_mul_conj]
      ring
    rw [← he, ← hc, Complex.ofReal_re]
  have hInt (n m : ℕ) :
      IntervalIntegrable (fun t => a n * star (a m) * additiveWave ((n : ℤ) - m) t) volume 0 2 :=
    Continuous.intervalIntegrable (by unfold additiveWave; fun_prop) _ _
  have hInt2 (n : ℕ) : IntervalIntegrable (fun t => ∑ m ∈ I,
      a n * star (a m) * additiveWave ((n : ℤ) - m) t) volume 0 2 :=
    Continuous.intervalIntegrable (by unfold additiveWave; fun_prop) _ _
  have hC :
      (∫ t in (0 : ℝ)..2, (‖additiveBoxPolynomial I a t‖ ^ 2 : ℝ)) =
        (∫ t in (0 : ℝ)..2, ∑ n ∈ I, ∑ m ∈ I,
          a n * star (a m) * additiveWave ((n : ℤ) - m) t).re := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    have hi : IntegrableOn (fun t => ∑ n ∈ I, ∑ m ∈ I,
        a n * star (a m) * additiveWave ((n : ℤ) - m) t) (Ioc (0 : ℝ) 2) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1
        (Continuous.intervalIntegrable (by unfold additiveWave; fun_prop) _ _)
    have he : (∫ t in Ioc (0 : ℝ) 2, (∑ n ∈ I, ∑ m ∈ I,
        a n * star (a m) * additiveWave ((n : ℤ) - m) t).re) =
        (∫ t in Ioc (0 : ℝ) 2, ∑ n ∈ I, ∑ m ∈ I,
          a n * star (a m) * additiveWave ((n : ℤ) - m) t).re := integral_re hi
    rw [← he]
    exact integral_congr_ae (Eventually.of_forall hP)
  rw [hC, intervalIntegral.integral_finsetSum (fun n _ => hInt2 n)]
  simp_rw [intervalIntegral.integral_finsetSum (fun m _ => hInt _ m), intervalIntegral.integral_const_mul,
    integral_additiveWave, sub_eq_zero]
  have he (n : ℕ) : (∑ m ∈ I, a n * star (a m) * (if (n : ℤ) = (m : ℤ) then 2 else 0)) =
      if n ∈ I then a n * star (a n) * 2 else 0 := by
    classical
    simp_rw [Int.natCast_inj, mul_ite, mul_zero]
    rw [sum_ite_eq I n (fun m => a n * star (a m) * 2)]
  simp_rw [he]
  rw [Complex.re_sum, mul_sum]
  refine sum_congr rfl (fun n hn => ?_)
  simp only [hn, ite_true]
  change (a n * (starRingEnd ℂ) (a n) * 2).re = _
  rw [Complex.mul_conj, ← Complex.normSq_eq_norm_sq]
  simp [Complex.mul_re, mul_comm]

private def additiveBoxDerivativeCoefficient (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * a n

private theorem additiveBoxPolynomial_hasDerivAt (I : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) :
    HasDerivAt (additiveBoxPolynomial I a)
      (additiveBoxPolynomial I (additiveBoxDerivativeCoefficient a) t) t := by
  unfold additiveBoxPolynomial
  refine HasDerivAt.fun_sum (fun n _ => ?_)
  have h := (additiveWave_hasDerivAt n t).const_mul (a n)
  convert h using 1
  simp only [additiveBoxDerivativeCoefficient, Int.cast_natCast]
  ring

private theorem continuous_additiveBoxPolynomial (I : Finset ℕ) (a : ℕ → ℂ) :
    Continuous (additiveBoxPolynomial I a) :=
  continuous_iff_continuousAt.mpr (fun t => (additiveBoxPolynomial_hasDerivAt I a t).continuousAt)

private theorem norm_additiveBoxDerivativeCoefficient (a : ℕ → ℂ) (n : ℕ) :
    ‖additiveBoxDerivativeCoefficient a n‖ = (2 * Real.pi * (n : ℝ)) * ‖a n‖ := by
  have hπ : ‖(Real.pi : ℂ)‖ = Real.pi := by
    rw [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  simp only [additiveBoxDerivativeCoefficient, norm_mul, Complex.norm_natCast, hπ, Complex.norm_I,
    mul_one, show ‖(2 : ℂ)‖ = 2 by norm_num]
  ring

 
 
theorem sum_norm_sq_additiveBoxPolynomial_le {ι : Type*}
    (S : Finset ι) (p : ι → ℝ) {δ L : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hL : 0 < L)
    (hp : ∀ j ∈ S, p j ∈ Set.Icc 0 1) (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |p i - p j|)
    (I : Finset ℕ) (a : ℕ → ℂ) (hI : ∀ n ∈ I, (n : ℝ) ≤ L) :
    (∑ j ∈ S, ‖additiveBoxPolynomial I a (p j)‖ ^ 2) ≤
      2 * (δ⁻¹ + (1 + (2 * Real.pi) ^ 2) * L) * (∑ n ∈ I, ‖a n‖ ^ 2) := by
  let f := additiveBoxPolynomial I a
  let b := additiveBoxDerivativeCoefficient a
  let f' := additiveBoxPolynomial I b
  let g (t : ℝ) := ‖f t‖ ^ 2
  let g' (t : ℝ) := 2 * ⟪f t, f' t⟫
  let E := ∑ n ∈ I, ‖a n‖ ^ 2
  have hf (t : ℝ) : HasDerivAt g (g' t) t :=
    (additiveBoxPolynomial_hasDerivAt I a t).norm_sq
  have hfc : Continuous f := continuous_additiveBoxPolynomial I a
  have hf'c : Continuous f' := continuous_additiveBoxPolynomial I b
  have hg'c : Continuous g' := continuous_const.mul (hfc.inner hf'c)
  have hpoint (t : ℝ) : ‖g' t‖ ≤ L * ‖f t‖ ^ 2 + L⁻¹ * ‖f' t‖ ^ 2 := by
    dsimp only [g']
    rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm (f t) (f' t)) (by norm_num)).trans ?_
    calc
      _ ≤ ((L * ‖f t‖) ^ 2 + ‖f' t‖ ^ 2) / L := (le_div_iff₀ hL).2 (by
        nlinarith only [sq_nonneg (L * ‖f t‖ - ‖f' t‖)]
      )
      _ = _ := by field_simp
  have hDerivMom : (∑ n ∈ I, ‖b n‖ ^ 2) ≤ (2 * Real.pi) ^ 2 * L ^ 2 * E := by
    dsimp only [b, E]
    rw [mul_sum]
    refine sum_le_sum (fun n hn => ?_)
    rw [norm_additiveBoxDerivativeCoefficient]
    calc
      _ ≤ ((2 * Real.pi * L) * ‖a n‖) ^ 2 := by gcongr; exact hI n hn
      _ = _ := by ring
  have hfcI : IntervalIntegrable (fun t => ‖f t‖ ^ 2) volume 0 2 := (hfc.norm.pow 2).intervalIntegrable _ _
  have hf'cI : IntervalIntegrable (fun t => ‖f' t‖ ^ 2) volume 0 2 := (hf'c.norm.pow 2).intervalIntegrable _ _
  have hderiv : (∫ t in (0 : ℝ)..2, ‖g' t‖) ≤ 2 * ((1 + (2 * Real.pi) ^ 2) * L) * E := by
    calc
      _ ≤ ∫ t in (0 : ℝ)..2, L * ‖f t‖ ^ 2 + L⁻¹ * ‖f' t‖ ^ 2 :=
        intervalIntegral.integral_mono_on (by norm_num) (hg'c.norm.intervalIntegrable _ _)
          ((hfcI.const_mul L).add (hf'cI.const_mul L⁻¹)) (fun t _ => hpoint t)
      _ = L * (2 * E) + L⁻¹ * (2 * ∑ n ∈ I, ‖b n‖ ^ 2) := by
        rw [intervalIntegral.integral_add (hfcI.const_mul L) (hf'cI.const_mul L⁻¹),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        exact congrArg₂ (fun x y : ℝ => L * x + L⁻¹ * y)
          (integral_norm_sq_additiveBoxPolynomial I a) (integral_norm_sq_additiveBoxPolynomial I b)
      _ ≤ L * (2 * E) + L⁻¹ * (2 * ((2 * Real.pi) ^ 2 * L ^ 2 * E)) := by gcongr
      _ = _ := by field_simp
  calc
    _ ≤ δ⁻¹ * (∫ t in (0 : ℝ)..2, g t) + ∫ t in (0 : ℝ)..2, ‖g' t‖ :=
      sum_sample_le_of_separation S p hδ hδ₁ hp hsep hf hg'c (fun _ => sq_nonneg _)
    _ ≤ δ⁻¹ * (2 * E) + 2 * ((1 + (2 * Real.pi) ^ 2) * L) * E := add_le_add (le_of_eq (congrArg (δ⁻¹ * ·) (integral_norm_sq_additiveBoxPolynomial I a))) hderiv
    _ = _ := by dsimp only [E]; ring

  
def additiveReducedResidues (c : ℕ) : Finset ℕ :=
  (range c).filter (fun u => u.Coprime c)

def additiveReducedFractions (S : Finset ℕ) (B : ℕ) : Finset (ℕ × ℕ) :=
  (S.product (range B)).filter (fun p => p.2 < p.1 ∧ p.2.Coprime p.1)

private theorem mem_additiveReducedFractions {S : Finset ℕ} {B c u : ℕ} (hS : ∀ d ∈ S, d ≤ B) :
    (c, u) ∈ additiveReducedFractions S B ↔ c ∈ S ∧ u ∈ additiveReducedResidues c := by
  constructor
  · intro hp
    obtain ⟨hp, hu, huv⟩ := Finset.mem_filter.mp hp
    exact ⟨(Finset.mem_product.mp hp).1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, huv⟩⟩
  · rintro ⟨hc, hmem⟩
    obtain ⟨hu, huv⟩ := Finset.mem_filter.mp hmem
    have hu' := Finset.mem_range.mp hu
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hc, Finset.mem_range.mpr (hu'.trans_le (hS c hc))⟩, hu', huv⟩

def additiveFraction (p : ℕ × ℕ) : ℝ := (p.2 : ℝ) / (p.1 : ℝ)

private theorem additiveFraction_mem_Icc {c u : ℕ} (hc : 0 < c) (hu : u < c) :
    additiveFraction (c, u) ∈ Set.Icc 0 1 := by
  have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
  exact ⟨div_nonneg (Nat.cast_nonneg _) hc'.le, (div_le_one hc').2 (by exact_mod_cast hu.le)⟩

private theorem reduced_numerator_cross_ne {c d u v : ℕ}
    (hc : 0 < c) (hu : u.Coprime c) (hv : v.Coprime d) (hne : (c, u) ≠ (d, v)) :
    (u : ℤ) * (d : ℤ) - (v : ℤ) * (c : ℤ) ≠ 0 := by
  intro h
  have he : u * d = v * c := by exact_mod_cast sub_eq_zero.mp h
  have h1 : c ∣ d := hu.symm.dvd_of_dvd_mul_left (by rw [he]; exact dvd_mul_left c v)
  have h2 : d ∣ c := hv.symm.dvd_of_dvd_mul_left (by rw [← he]; exact dvd_mul_left d u)
  have hcd := Nat.dvd_antisymm h1 h2
  subst d
  exact hne (Prod.ext rfl (Nat.eq_of_mul_eq_mul_right hc he))

 

 
theorem additiveFraction_separated {q B c d u v : ℕ}
    (hc : 0 < c) (hd : 0 < d) (hcB : c ≤ B) (hdB : d ≤ B)
    (hqc : q ∣ c) (hqd : q ∣ d) (hu : u.Coprime c) (hv : v.Coprime d)
    (hne : (c, u) ≠ (d, v)) :
    (q : ℝ) / (B : ℝ) ^ 2 ≤ |additiveFraction (c, u) - additiveFraction (d, v)| := by
  have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hcd : 0 < (c : ℝ) * (d : ℝ) := mul_pos hc' hd'
  have hbound : (c : ℝ) * (d : ℝ) ≤ (B : ℝ) ^ 2 := by
    rw [pow_two]
    exact_mod_cast Nat.mul_le_mul hcB hdB
  have hInt : (q : ℤ) ∣ (u : ℤ) * (d : ℤ) - (v : ℤ) * (c : ℤ) := by
    exact dvd_sub (dvd_mul_of_dvd_right (by exact_mod_cast hqd) _) (dvd_mul_of_dvd_right (by exact_mod_cast hqc) _)
  obtain ⟨k, hk⟩ := hInt
  have hkn : k ≠ 0 := by
    intro h
    exact reduced_numerator_cross_ne hc hu hv hne (by simpa [h] using hk)
  have hkm : (1 : ℝ) ≤ |(k : ℝ)| := by
    have hp : (0 : ℤ) < |k| := abs_pos.mpr hkn
    have hk' : (1 : ℤ) ≤ |k| := by omega
    exact_mod_cast hk'
  have hnum : (q : ℝ) ≤ |(u : ℝ) * (d : ℝ) - (v : ℝ) * (c : ℝ)| := by
    have he : (u : ℝ) * (d : ℝ) - (v : ℝ) * (c : ℝ) = (q : ℝ) * (k : ℝ) := by exact_mod_cast hk
    rw [he, abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
    exact le_mul_of_one_le_right (Nat.cast_nonneg q) hkm
  have he : additiveFraction (c, u) - additiveFraction (d, v) =
      ((u : ℝ) * (d : ℝ) - (v : ℝ) * (c : ℝ)) / ((c : ℝ) * (d : ℝ)) := by
    dsimp only [additiveFraction]
    field_simp
  rw [he, abs_div, abs_of_pos hcd]
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg q) hcd hbound).trans
    (div_le_div_of_nonneg_right hnum hcd.le)

 

 
theorem sum_norm_sq_additiveReducedFractions_le {q B : ℕ} (hq : 0 < q) (hqB : q ≤ B)
    (S : Finset ℕ) (hS : ∀ c ∈ S, 0 < c ∧ c ≤ B ∧ q ∣ c)
    {L : ℝ} (hL : 0 < L) (I : Finset ℕ) (a : ℕ → ℂ) (hI : ∀ n ∈ I, (n : ℝ) ≤ L) :
    (∑ j ∈ additiveReducedFractions S B, ‖additiveBoxPolynomial I a (additiveFraction j)‖ ^ 2) ≤
      2 * ((B : ℝ) ^ 2 / (q : ℝ) + (1 + (2 * Real.pi) ^ 2) * L) * (∑ n ∈ I, ‖a n‖ ^ 2) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hB : 0 < (B : ℝ) := by exact_mod_cast hq.trans_le hqB
  let δ := (q : ℝ) / (B : ℝ) ^ 2
  have hδ : 0 < δ := div_pos hq' (sq_pos_of_pos hB)
  have hδ₁ : δ ≤ 1 := by
    apply (div_le_one (sq_pos_of_pos hB)).2
    have hB₁ : (1 : ℝ) ≤ B := by exact_mod_cast (hq.trans_le hqB)
    exact (by exact_mod_cast hqB : (q : ℝ) ≤ B).trans (le_self_pow₀ hB₁ (by norm_num))
  have hmem (c u : ℕ) (h : (c, u) ∈ additiveReducedFractions S B) :
      c ∈ S ∧ u < c ∧ u.Coprime c := by
    have h' := (mem_additiveReducedFractions (fun c hc => (hS c hc).2.1)).1 h
    exact ⟨h'.1, Finset.mem_range.mp (mem_filter.mp h'.2).1, (mem_filter.mp h'.2).2⟩
  have h := sum_norm_sq_additiveBoxPolynomial_le (additiveReducedFractions S B)
    additiveFraction hδ hδ₁ hL
    (fun ⟨c, u⟩ hp => additiveFraction_mem_Icc (hS c (hmem c u hp).1).1 (hmem c u hp).2.1)
    (fun ⟨c, u⟩ hp ⟨d, v⟩ hp' hne => by
      have hc := hS c (hmem c u hp).1
      have hd := hS d (hmem d v hp').1
      exact additiveFraction_separated hc.1 hd.1 hc.2.1 hd.2.1 hc.2.2 hd.2.2 (hmem c u hp).2.2
        (hmem d v hp').2.2 hne)
    I a hI
  simpa only [δ, inv_div] using h

private theorem sum_units_eq_sum_additiveReducedResidues {E : Type*} [AddCommMonoid E]
    (c : ℕ) [NeZero c] (f : ℕ → E) :
    (∑ u : (ZMod c)ˣ, f (u : ZMod c).val) = ∑ u ∈ additiveReducedResidues c, f u := by
  classical
  refine Finset.sum_bij' (fun (u : (ZMod c)ˣ) _ => (u : ZMod c).val)
    (fun u hu => ZMod.unitOfCoprime u (mem_filter.mp hu).2) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩
  · intro u hu
    exact mem_univ _
  · intro u hu
    exact Units.ext (by rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val])
  · intro u hu
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp (mem_filter.mp hu).1)]
  · intro u hu
    rfl

private theorem additiveWave_fraction_eq_stdAddChar (c : ℕ) [NeZero c] (n : ℕ) (u : ZMod c) :
    additiveWave n ((u.val : ℝ) / c) = ZMod.stdAddChar ((n : ZMod c) * u) := by
  have hu : (u.val : ZMod c) = u := ZMod.natCast_zmod_val u
  have hprod : (n : ZMod c) * u = (((n : ℤ) * (u.val : ℤ) : ℤ) : ZMod c) := by
    push_cast
    rw [hu]
  rw [hprod, ZMod.stdAddChar_coe]
  change Complex.exp _ = Complex.exp _
  congr 1
  push_cast
  ring

private theorem sum_norm_mul_le_sqrt_squares {ι : Type*} (S : Finset ι) (f g : ι → ℝ)
    (hf : ∀ j ∈ S, 0 ≤ f j) (hg : ∀ j ∈ S, 0 ≤ g j) :
    (∑ j ∈ S, f j * g j) ≤ Real.sqrt (∑ j ∈ S, f j ^ 2) * Real.sqrt (∑ j ∈ S, g j ^ 2) := by
  have h := Real.sqrt_le_sqrt (sum_mul_sq_le_sq_mul_sq S f g)
  rwa [Real.sqrt_sq (sum_nonneg (fun j hj => mul_nonneg (hf j hj) (hg j hj))),
    Real.sqrt_mul (sum_nonneg (fun _ _ => sq_nonneg _))] at h

def additiveReducedEnergy (c : ℕ) (I : Finset ℕ) (a : ℕ → ℂ) : ℝ :=
  ∑ u ∈ additiveReducedResidues c, ‖additiveBoxPolynomial I a ((u : ℝ) / c)‖ ^ 2

  
theorem additiveReducedEnergy_eq_units (c : ℕ) [NeZero c] (I : Finset ℕ) (a : ℕ → ℂ) :
    additiveReducedEnergy c I a =
      ∑ u : (ZMod c)ˣ, ‖∑ n ∈ I, a n * ZMod.stdAddChar ((n : ZMod c) * (u : ZMod c))‖ ^ 2 := by
  rw [additiveReducedEnergy, ← sum_units_eq_sum_additiveReducedResidues]
  simp only [additiveBoxPolynomial, additiveWave_fraction_eq_stdAddChar]

private theorem additiveReducedEnergy_nonneg (c : ℕ) (I : Finset ℕ) (a : ℕ → ℂ) :
    0 ≤ additiveReducedEnergy c I a :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem sum_additiveReducedEnergy (S : Finset ℕ) {B : ℕ} (hS : ∀ c ∈ S, c ≤ B)
    (I : Finset ℕ) (a : ℕ → ℂ) :
    (∑ c ∈ S, additiveReducedEnergy c I a) =
      ∑ p ∈ additiveReducedFractions S B, ‖additiveBoxPolynomial I a (additiveFraction p)‖ ^ 2 := by
  classical
  let k (p : ℕ × ℕ) := ‖additiveBoxPolynomial I a (additiveFraction p)‖ ^ 2
  have he : additiveReducedFractions S B =
      S.biUnion (fun c => (additiveReducedResidues c).image (fun u => (c, u))) := by
    ext ⟨c, u⟩
    rw [mem_additiveReducedFractions hS, Finset.mem_biUnion]
    constructor
    · intro h
      exact ⟨c, h.1, mem_image.mpr ⟨u, h.2, rfl⟩⟩
    · rintro ⟨d, hd, hmem⟩
      obtain ⟨v, hv, hv'⟩ := mem_image.mp hmem
      cases hv'
      exact ⟨hd, hv⟩
  have hd : (↑S : Set ℕ).PairwiseDisjoint
      (fun c => (additiveReducedResidues c).image (fun u => (c, u))) := by
    intro c _ d _ hcd
    refine Finset.disjoint_left.mpr (fun p hp hq => ?_)
    obtain ⟨u, _, hu⟩ := mem_image.mp hp
    obtain ⟨v, _, hv⟩ := mem_image.mp hq
    exact hcd (congrArg Prod.fst (hu.trans hv.symm))
  change _ = ∑ p ∈ additiveReducedFractions S B, k p
  rw [he, sum_biUnion hd]
  refine sum_congr rfl (fun c _ => ?_)
  rw [sum_image (fun u _ v _ h => (Prod.mk.inj h).2)]
  rfl

 
 
def additiveKloostermanBox (c A B : ℕ) (I J : Finset ℕ) (f g : ℕ → ℂ) : ℂ :=
  if hc : 0 < c then
    letI : NeZero c := ⟨hc.ne'⟩
    ∑ m ∈ I, ∑ n ∈ J, f m * g n * kloostermanSum c
      ((A : ZMod c) * (m : ZMod c)) ((B : ZMod c) * (n : ZMod c))
  else 0

theorem norm_additiveKloostermanBox_le {c A B : ℕ} (hc : 0 < c)
    (hA : A.Coprime c) (hB : B.Coprime c) (I J : Finset ℕ) (f g : ℕ → ℂ) :
    ‖additiveKloostermanBox c A B I J f g‖ ≤
      Real.sqrt (additiveReducedEnergy c I f) * Real.sqrt (additiveReducedEnergy c J g) := by
  have : NeZero c := ⟨hc.ne'⟩
  let a := ZMod.unitOfCoprime A hA
  let b := ZMod.unitOfCoprime B hB
  let F (u : (ZMod c)ˣ) := additiveBoxPolynomial I f ((((a * u : (ZMod c)ˣ) : ZMod c).val : ℝ) / c)
  let G (u : (ZMod c)ˣ) := additiveBoxPolynomial J g ((((b * u⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℝ) / c)
  let k (m n : ℕ) (u : (ZMod c)ˣ) :=
    (f m * ZMod.stdAddChar ((m : ZMod c) * (↑(a * u) : ZMod c))) *
      (g n * ZMod.stdAddChar ((n : ZMod c) * (↑(b * u⁻¹) : ZMod c)))
  have hk (m n : ℕ) : f m * g n * kloostermanSum c
      ((A : ZMod c) * (m : ZMod c)) ((B : ZMod c) * (n : ZMod c)) =
      ∑ u : (ZMod c)ˣ, k m n u := by
    unfold kloostermanSum
    rw [mul_sum]
    refine sum_congr rfl (fun u _ => ?_)
    have ha : (a : ZMod c) = (A : ZMod c) := ZMod.coe_unitOfCoprime _ hA
    have hb : (b : ZMod c) = (B : ZMod c) := ZMod.coe_unitOfCoprime _ hB
    simp only [k, Units.val_mul, ha, hb, mul_left_comm, AddChar.map_add_eq_mul]
    ring_nf
  have hFG (u : (ZMod c)ˣ) : (∑ m ∈ I, ∑ n ∈ J, k m n u) = F u * G u := by
    simp only [F, G, additiveBoxPolynomial, additiveWave_fraction_eq_stdAddChar]
    rw [sum_mul]
    refine sum_congr rfl (fun m _ => ?_)
    rw [mul_sum]
  have hB' : additiveKloostermanBox c A B I J f g = ∑ u : (ZMod c)ˣ, F u * G u := by
    simp only [additiveKloostermanBox, hc, dite_true]
    simp_rw [hk]
    calc
      _ = ∑ m ∈ I, ∑ u : (ZMod c)ˣ, ∑ n ∈ J, k m n u :=
        sum_congr rfl (fun _ _ => sum_comm)
      _ = ∑ u : (ZMod c)ˣ, ∑ m ∈ I, ∑ n ∈ J, k m n u := sum_comm
      _ = _ := sum_congr rfl (fun u _ => hFG u)
  have hEF : (∑ u : (ZMod c)ˣ, ‖F u‖ ^ 2) = additiveReducedEnergy c I f := by
    rw [show (∑ u : (ZMod c)ˣ, ‖F u‖ ^ 2) =
      ∑ u : (ZMod c)ˣ, ‖additiveBoxPolynomial I f (((u : ZMod c).val : ℝ) / c)‖ ^ 2 from
      Equiv.sum_comp (Equiv.mulLeft a) (fun (u : (ZMod c)ˣ) =>
        ‖additiveBoxPolynomial I f (((u : ZMod c).val : ℝ) / c)‖ ^ 2)]
    exact sum_units_eq_sum_additiveReducedResidues c
      (fun u : ℕ => ‖additiveBoxPolynomial I f ((u : ℝ) / c)‖ ^ 2)
  have hEG : (∑ u : (ZMod c)ˣ, ‖G u‖ ^ 2) = additiveReducedEnergy c J g := by
    rw [show (∑ u : (ZMod c)ˣ, ‖G u‖ ^ 2) =
      ∑ u : (ZMod c)ˣ, ‖additiveBoxPolynomial J g (((u : ZMod c).val : ℝ) / c)‖ ^ 2 from
      Equiv.sum_comp ((Equiv.inv (ZMod c)ˣ).trans (Equiv.mulLeft b)) (fun (u : (ZMod c)ˣ) =>
        ‖additiveBoxPolynomial J g (((u : ZMod c).val : ℝ) / c)‖ ^ 2)]
    exact sum_units_eq_sum_additiveReducedResidues c
      (fun u : ℕ => ‖additiveBoxPolynomial J g ((u : ℝ) / c)‖ ^ 2)
  rw [hB']
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  rw [← hEF, ← hEG]
  exact sum_norm_mul_le_sqrt_squares univ (fun u => ‖F u‖) (fun u => ‖G u‖)
    (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)

 
 
theorem norm_sum_additiveKloostermanBoxes_le {q C A B : ℕ} (hq : 0 < q) (hC : 0 < C)
    (hqC : q ≤ 2 * C) (S : Finset ℕ) (hS : ∀ c ∈ S, C ≤ c ∧ c ≤ 2 * C ∧ q ∣ c)
    (hA : ∀ c ∈ S, A.Coprime c) (hB : ∀ c ∈ S, B.Coprime c)
    {M N : ℝ} (hM : 0 < M) (hN : 0 < N) (I J : Finset ℕ)
    (hI : ∀ m ∈ I, (m : ℝ) ≤ M) (hJ : ∀ n ∈ J, (n : ℝ) ≤ N)
    (f g : ℕ → ℂ) (w : ℕ → ℂ) (hw : ∀ c ∈ S, ‖w c‖ ≤ 1) :
    ‖∑ c ∈ S, w c / (c : ℂ) * additiveKloostermanBox c A B I J f g‖ ≤
      (C : ℝ)⁻¹ *
        Real.sqrt (2 * (((2 * C : ℕ) : ℝ) ^ 2 / (q : ℝ) + (1 + (2 * Real.pi) ^ 2) * M) *
          (∑ m ∈ I, ‖f m‖ ^ 2)) *
        Real.sqrt (2 * (((2 * C : ℕ) : ℝ) ^ 2 / (q : ℝ) + (1 + (2 * Real.pi) ^ 2) * N) *
          (∑ n ∈ J, ‖g n‖ ^ 2)) := by
  let F (c : ℕ) := Real.sqrt (additiveReducedEnergy c I f)
  let G (c : ℕ) := Real.sqrt (additiveReducedEnergy c J g)
  let R (L : ℝ) := 2 * (((2 * C : ℕ) : ℝ) ^ 2 / (q : ℝ) + (1 + (2 * Real.pi) ^ 2) * L)
  have hSc (c : ℕ) (hc : c ∈ S) : 0 < c := hC.trans_le (hS c hc).1
  have hC' : 0 < (C : ℝ) := by exact_mod_cast hC
  have hSc' (c : ℕ) (hc : c ∈ S) : (C : ℝ) ≤ c := by exact_mod_cast (hS c hc).1
  have hs' (c : ℕ) (hc : c ∈ S) : 0 < c ∧ c ≤ 2 * C ∧ q ∣ c :=
    ⟨hSc c hc, (hS c hc).2⟩
  have hF : (∑ c ∈ S, F c ^ 2) ≤ R M * ∑ m ∈ I, ‖f m‖ ^ 2 := by
    simp only [F, Real.sq_sqrt (additiveReducedEnergy_nonneg _ _ _)]
    rw [sum_additiveReducedEnergy S (fun c hc => (hS c hc).2.1)]
    exact sum_norm_sq_additiveReducedFractions_le hq hqC S hs' hM I f hI
  have hG : (∑ c ∈ S, G c ^ 2) ≤ R N * ∑ n ∈ J, ‖g n‖ ^ 2 := by
    simp only [G, Real.sq_sqrt (additiveReducedEnergy_nonneg _ _ _)]
    rw [sum_additiveReducedEnergy S (fun c hc => (hS c hc).2.1)]
    exact sum_norm_sq_additiveReducedFractions_le hq hqC S hs' hN J g hJ
  have hp (c : ℕ) (hc : c ∈ S) :
      ‖w c / (c : ℂ) * additiveKloostermanBox c A B I J f g‖ ≤ (C : ℝ)⁻¹ * (F c * G c) := by
    have hc' : 0 < (c : ℝ) := hC'.trans_le (hSc' c hc)
    have hw' : ‖w c‖ / (c : ℝ) ≤ (C : ℝ)⁻¹ :=
      (div_le_div_of_nonneg_right (hw c hc) hc'.le).trans
        (by rw [one_div]; exact inv_anti₀ hC' (hSc' c hc))
    rw [norm_mul, norm_div, Complex.norm_natCast]
    exact mul_le_mul hw' (norm_additiveKloostermanBox_le (hSc c hc) (hA c hc) (hB c hc) I J f g)
      (norm_nonneg _) (inv_nonneg.mpr hC'.le)
  calc
    _ ≤ ∑ c ∈ S, ‖w c / (c : ℂ) * additiveKloostermanBox c A B I J f g‖ := norm_sum_le _ _
    _ ≤ ∑ c ∈ S, (C : ℝ)⁻¹ * (F c * G c) := sum_le_sum hp
    _ = (C : ℝ)⁻¹ * ∑ c ∈ S, F c * G c := (mul_sum _ _ _).symm
    _ ≤ (C : ℝ)⁻¹ * (Real.sqrt (∑ c ∈ S, F c ^ 2) * Real.sqrt (∑ c ∈ S, G c ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (sum_norm_mul_le_sqrt_squares S F G (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _))
        (inv_nonneg.mpr hC'.le)
    _ ≤ (C : ℝ)⁻¹ * (Real.sqrt (R M * ∑ m ∈ I, ‖f m‖ ^ 2) *
        Real.sqrt (R N * ∑ n ∈ J, ‖g n‖ ^ 2)) := by gcongr
    _ = _ := by dsimp only [R]; ring

 
 
theorem pow_two_coprime_dyadic_modulus (k c : ℕ) (hc : Odd c) : (2 ^ k).Coprime c :=
  (Nat.coprime_two_left.mpr hc).pow_left k

 

 
theorem norm_sum_ablFixedFactorsKloostermanBoxes_le {s C r k : ℕ}
    (hs : 0 < s) (hC : 0 < C) (U : Finset ℕ)
    (hU : ∀ c ∈ U, C ≤ c ∧ c ≤ 2 * C ∧ Odd (s * c) ∧ r.Coprime (s * c))
    {M N : ℝ} (hM : 0 < M) (hN : 0 < N) (I J : Finset ℕ)
    (hI : ∀ m ∈ I, (m : ℝ) ≤ M) (hJ : ∀ n ∈ J, (n : ℝ) ≤ N)
    (f g : ℕ → ℂ) (w : ℕ → ℂ) (hw : ∀ c ∈ U, ‖w c‖ ≤ 1) :
    ‖∑ c ∈ U, w c / ((s * c : ℕ) : ℂ) * additiveKloostermanBox (s * c) (2 ^ k * r) 1 I J f g‖ ≤
      (((s * C : ℕ) : ℝ))⁻¹ *
        Real.sqrt (2 * (((2 * (s * C) : ℕ) : ℝ) ^ 2 / (s : ℝ) + (1 + (2 * Real.pi) ^ 2) * M) *
          (∑ m ∈ I, ‖f m‖ ^ 2)) *
        Real.sqrt (2 * (((2 * (s * C) : ℕ) : ℝ) ^ 2 / (s : ℝ) + (1 + (2 * Real.pi) ^ 2) * N) *
          (∑ n ∈ J, ‖g n‖ ^ 2)) := by
  let S := U.image (fun c => s * c)
  have hsC : 0 < s * C := Nat.mul_pos hs hC
  have hs₂ : s ≤ 2 * (s * C) := calc
    s = s * 1 := (mul_one _).symm
    _ ≤ s * C := Nat.mul_le_mul_left _ hC
    _ ≤ _ := by omega
  have hS (d : ℕ) (hd : d ∈ S) : s * C ≤ d ∧ d ≤ 2 * (s * C) ∧ s ∣ d := by
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hd
    exact ⟨Nat.mul_le_mul_left _ (hU c hc).1,
      by simpa only [Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left s (hU c hc).2.1,
      dvd_mul_right s c⟩
  have ha (d : ℕ) (hd : d ∈ S) : (2 ^ k * r).Coprime d := by
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hd
    exact Nat.coprime_mul_iff_left.mpr ⟨pow_two_coprime_dyadic_modulus k _ (hU c hc).2.2.1,
      (hU c hc).2.2.2⟩
  have hw' (d : ℕ) (hd : d ∈ S) : ‖w (d / s)‖ ≤ 1 := by
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hd
    simpa only [Nat.mul_div_cancel_left c hs] using hw c hc
  have he :
      (∑ c ∈ U, w c / ((s * c : ℕ) : ℂ) * additiveKloostermanBox (s * c) (2 ^ k * r) 1 I J f g) =
        ∑ d ∈ S, w (d / s) / (d : ℂ) * additiveKloostermanBox d (2 ^ k * r) 1 I J f g := by
    dsimp only [S]
    rw [sum_image (fun c _ d _ h => Nat.eq_of_mul_eq_mul_left hs h)]
    simp only [Nat.mul_div_cancel_left _ hs]
  rw [he]
  exact norm_sum_additiveKloostermanBoxes_le hs hsC hs₂ S hS ha (fun _ _ => Nat.coprime_one_left _)
    hM hN I J hI hJ f g (fun d => w (d / s)) hw'

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module ABLPrimitiveCharacterLargeSieve

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Finset AddChar

noncomputable section

open scoped Classical

private theorem abl_complex_cast_sq_norm (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [← Complex.normSq_eq_norm_sq]
  exact (Complex.mul_conj _).symm

  
theorem abl_finite_transform_energy {ι κ : Type*} [DecidableEq ι]
    (I : Finset ι) (J : Finset κ) (a : ι → ℂ) (k : κ → ι → ℂ) (C : ℝ)
    (h : ∀ i ∈ I, ∀ j ∈ I, (∑ u ∈ J, k u i * star (k u j)) = if i = j then (C : ℂ) else 0) :
    (∑ u ∈ J, ‖∑ i ∈ I, a i * k u i‖ ^ 2) = C * ∑ i ∈ I, ‖a i‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, abl_complex_cast_sq_norm]
  let A (u : κ) := ∑ i ∈ I, a i * k u i
  change (∑ u ∈ J, A u * star (A u)) = _
  calc
    _ = ∑ u ∈ J, ∑ i ∈ I, ∑ j ∈ I, (a i * star (a j)) * (k u i * star (k u j)) := by
      refine sum_congr rfl fun u _ => ?_
      simp only [A, star_sum, star_mul, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    _ = ∑ i ∈ I, ∑ j ∈ I, (a i * star (a j)) * (∑ u ∈ J, k u i * star (k u j)) := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      simp only [mul_sum]
    _ = ∑ i ∈ I, (C : ℂ) * (a i * star (a i)) := by
      refine sum_congr rfl fun i hi => ?_
      calc
        _ = ∑ j ∈ I, if i = j then (C : ℂ) * (a i * star (a i)) else 0 := by
          refine sum_congr rfl fun j hj => ?_
          rw [h i hi j hj]
          by_cases he : i = j
          · subst j; simp [mul_comm]
          · simp only [ite_eq_right he, mul_zero]
        _ = _ := by simp [eq_comm (a := i), hi]
    _ = _ := (mul_sum ..).symm

private theorem abl_additive_energy {d : ℕ} [NeZero d] (f : ZMod d → ℂ) :
    (∑ u : ZMod d, ‖∑ v : ZMod d, f v * ZMod.stdAddChar (v * u)‖ ^ 2) =
      (d : ℝ) * ∑ v : ZMod d, ‖f v‖ ^ 2 := by
  apply abl_finite_transform_energy univ univ f (fun u v => ZMod.stdAddChar (v * u))
  intro i _ j _
  have he (u : ZMod d) : ZMod.stdAddChar (i * u) * star (ZMod.stdAddChar (j * u)) =
      ZMod.stdAddChar ((i - j) * u) := by
    rw [← starRingEnd_apply, ← map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp only [he]
  simp_rw [mul_comm (i - j)]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar d), ZMod.card]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, sub_ne_zero_of_ne hij]

theorem abl_primitive_gauss_norm_sq {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hχ : χ.IsPrimitive) : ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = d := by
  let W : ℝ := ∑ u : ZMod d, ‖χ u‖ ^ 2
  have hW : 0 < W := by
    have hp : ‖χ (1 : ZMod d)‖ ^ 2 ≤ W :=
      single_le_sum (f := fun u : ZMod d => ‖χ u‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
    simp only [map_one, norm_one, one_pow] at hp
    exact zero_lt_one.trans_le hp
  have he := abl_additive_energy (fun u => χ u)
  have hSum (u : ZMod d) : (∑ v : ZMod d, χ v * ZMod.stdAddChar (v * u)) =
      χ⁻¹ u * gaussSum χ ZMod.stdAddChar := by
    convert gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ u using 1
    simp only [gaussSum, AddChar.mulShift_apply, mul_comm u]
  simp_rw [hSum, norm_mul, mul_pow, ← MulChar.star_apply', norm_star, ← sum_mul] at he
  exact mul_left_cancel₀ hW.ne' (by simpa only [mul_comm (d : ℝ)] using he)

set_option maxHeartbeats 600000 in
  
theorem abl_unit_character_energy {d : ℕ} [NeZero d] (f : (ZMod d)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ d, ‖∑ u : (ZMod d)ˣ, f u * χ (u : ZMod d)‖ ^ 2) =
      (d.totient : ℝ) * ∑ u : (ZMod d)ˣ, ‖f u‖ ^ 2 := by
  refine abl_finite_transform_energy (ι := (ZMod d)ˣ) (κ := DirichletCharacter ℂ d)
    univ univ f (fun χ u => χ (u : ZMod d)) (d.totient : ℝ) ?_
  intro u _ v _
  have he (χ : DirichletCharacter ℂ d) : χ (u : ZMod d) * star (χ (v : ZMod d)) =
      χ (v : ZMod d)⁻¹ * χ (u : ZMod d) := by
    rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit v,
      ZMod.inv_coe_unit, mul_comm]
  simp only [he]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) v.isUnit]
  simp only [Units.val_inj, eq_comm, Complex.ofReal_natCast]

private theorem abl_sum_residues_eq_units_of_zero {d : ℕ} [NeZero d] (f : ZMod d → ℂ)
    (h : ∀ v, ¬IsUnit v → f v = 0) : (∑ v : ZMod d, f v) = ∑ u : (ZMod d)ˣ, f (u : ZMod d) := by
  classical
  have he : (∑ v ∈ (univ : Finset (ZMod d)).filter IsUnit, f v) = ∑ v, f v := by
    refine sum_subset (filter_subset _ _) fun v _ hv => h v (fun hv' => hv (mem_filter.mpr ⟨mem_univ _, hv'⟩))
  rw [← he]
  symm
  refine sum_bij (fun (u : (ZMod d)ˣ) _ => (u : ZMod d)) ?_ ?_ ?_ ?_
  · intro u _; exact mem_filter.mpr ⟨mem_univ _, u.isUnit⟩
  · intro u _ v _ he'; exact Units.ext he'
  · intro v hv
    obtain ⟨u, hu⟩ := (mem_filter.mp hv).2
    exact ⟨u, mem_univ _, hu⟩
  · intro u _; rfl

theorem abl_primitive_character_energy_le {d : ℕ} [NeZero d]
    (I : Finset ℕ) (a : ℕ → ℂ) :
    ((d : ℝ) / d.totient) * (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter
      DirichletCharacter.IsPrimitive, ‖∑ n ∈ I, a n * χ (n : ZMod d)‖ ^ 2) ≤
      additiveReducedEnergy d I (fun n => star (a n)) := by
  let P := (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive
  let F (u : (ZMod d)ˣ) := ∑ n ∈ I, star (a n) * ZMod.stdAddChar ((n : ZMod d) * (u : ZMod d))
  let T (χ : DirichletCharacter ℂ d) := ∑ u : (ZMod d)ˣ, F u * χ (u : ZMod d)
  have hT (χ : DirichletCharacter ℂ d) (hχ : χ.IsPrimitive) : T χ =
      gaussSum χ ZMod.stdAddChar * star (∑ n ∈ I, a n * χ (n : ZMod d)) := by
    unfold T F
    simp_rw [sum_mul]
    rw [sum_comm]
    simp only [star_sum, star_mul, MulChar.star_apply', mul_sum]
    refine sum_congr rfl fun n _ => ?_
    have hGauss : (∑ u : (ZMod d)ˣ, ZMod.stdAddChar ((n : ZMod d) * (u : ZMod d)) * χ (u : ZMod d)) =
        χ⁻¹ (n : ZMod d) * gaussSum χ ZMod.stdAddChar := by
      rw [← abl_sum_residues_eq_units_of_zero
        (fun v => ZMod.stdAddChar ((n : ZMod d) * v) * χ v)
        (fun v hv => by rw [MulChar.map_nonunit χ hv, mul_zero])]
      convert gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ (n : ZMod d) using 1
      simp only [gaussSum, AddChar.mulShift_apply, mul_comm]
    simp_rw [mul_assoc, ← mul_sum, hGauss]
    ring
  have hNorm (χ : DirichletCharacter ℂ d) (hχ : χ ∈ P) : ‖T χ‖ ^ 2 =
      (d : ℝ) * ‖∑ n ∈ I, a n * χ (n : ZMod d)‖ ^ 2 := by
    have hp := (mem_filter.mp hχ).2
    rw [hT χ hp, norm_mul, norm_star, mul_pow, abl_primitive_gauss_norm_sq χ hp]
  have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d)
  change (d : ℝ) / d.totient * (∑ χ ∈ P, ‖∑ n ∈ I, a n * χ (n : ZMod d)‖ ^ 2) ≤ _
  rw [← mul_div_right_comm, mul_sum]
  apply (div_le_iff₀ hφ).mpr
  calc
    _ = ∑ χ ∈ P, ‖T χ‖ ^ 2 := sum_congr rfl fun χ hχ => (hNorm χ hχ).symm
    _ ≤ ∑ χ : DirichletCharacter ℂ d, ‖T χ‖ ^ 2 := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ = (d.totient : ℝ) * ∑ u : (ZMod d)ˣ, ‖F u‖ ^ 2 := abl_unit_character_energy F
    _ = _ := by rw [additiveReducedEnergy_eq_units, mul_comm]

 
 
theorem abl_primitive_character_large_sieve {B : ℕ} (hB : 0 < B)
    (S : Finset ℕ) (hS : ∀ d ∈ S, 0 < d ∧ d ≤ B) {L : ℝ} (hL : 0 < L)
    (I : Finset ℕ) (a : ℕ → ℂ) (hI : ∀ n ∈ I, (n : ℝ) ≤ L) :
    (∑ d ∈ S, if hd : 0 < d then
      letI : NeZero d := ⟨hd.ne'⟩
      ((d : ℝ) / d.totient) * ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter
        DirichletCharacter.IsPrimitive, ‖∑ n ∈ I, a n * χ (n : ZMod d)‖ ^ 2 else 0) ≤
      2 * ((B : ℝ) ^ 2 + (1 + (2 * Real.pi) ^ 2) * L) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  calc
    _ ≤ ∑ d ∈ S, additiveReducedEnergy d I (fun n => star (a n)) := by
      refine sum_le_sum fun d hd => ?_
      have hd₀ := (hS d hd).1
      rw [dite_eq_left hd₀]
      let _ : NeZero d := ⟨hd₀.ne'⟩
      exact abl_primitive_character_energy_le I a
    _ ≤ _ := by
      rw [sum_additiveReducedEnergy S (fun d hd => (hS d hd).2)]
      have h := sum_norm_sq_additiveReducedFractions_le (q := 1) (by decide) hB S
        (fun d hd => ⟨(hS d hd).1, (hS d hd).2, one_dvd _⟩) hL I (fun n => star (a n)) hI
      simpa only [Nat.cast_one, div_one, norm_star] using h

  
def ablPrimitiveVarianceTerm (d : ℕ) (I : Finset ℕ) (a : ℕ → ℂ) : ℝ :=
  if hd : 0 < d then
    letI : NeZero d := ⟨hd.ne'⟩
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
      ‖∑ n ∈ I, a n * χ (n : ZMod d)‖ ^ 2) / (d.totient : ℝ)
  else 0

theorem ablPrimitiveVarianceTerm_nonneg (d : ℕ) (I : Finset ℕ) (a : ℕ → ℂ) :
    0 ≤ ablPrimitiveVarianceTerm d I a := by
  unfold ablPrimitiveVarianceTerm
  split <;> positivity

  
theorem abl_sum_primitiveVarianceTerm_le {A B : ℕ} (hA : 0 < A) (hB : 0 < B)
    (S : Finset ℕ) (hS : ∀ d ∈ S, A ≤ d ∧ d ≤ B) {L : ℝ} (hL : 0 < L)
    (I : Finset ℕ) (a : ℕ → ℂ) (hI : ∀ n ∈ I, (n : ℝ) ≤ L) :
    (∑ d ∈ S, ablPrimitiveVarianceTerm d I a) ≤
      (2 * ((B : ℝ) ^ 2 + (1 + (2 * Real.pi) ^ 2) * L) / (A : ℝ)) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have ha : (0 : ℝ) < A := by exact_mod_cast hA
  have hs (d : ℕ) (hd : d ∈ S) : 0 < d := hA.trans_le (hS d hd).1
  have he (d : ℕ) : (d : ℝ) * ablPrimitiveVarianceTerm d I a =
      if hd : 0 < d then
        letI : NeZero d := ⟨hd.ne'⟩
        ((d : ℝ) / d.totient) * ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter
          DirichletCharacter.IsPrimitive, ‖∑ n ∈ I, a n * χ (n : ZMod d)‖ ^ 2 else 0 := by
    unfold ablPrimitiveVarianceTerm
    split_ifs <;> ring
  rw [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm _ (A : ℝ), mul_sum]
  calc
    _ ≤ ∑ d ∈ S, (d : ℝ) * ablPrimitiveVarianceTerm d I a := by
      refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_right ?_ (ablPrimitiveVarianceTerm_nonneg d I a)
      exact_mod_cast (hS d hd).1
    _ ≤ _ := by
      simp only [he]
      exact abl_primitive_character_large_sieve hB S (fun d hd => ⟨hs d hd, (hS d hd).2⟩) hL I a hI

end
end Goldbach.Dyadic2k.HighModulus
end

