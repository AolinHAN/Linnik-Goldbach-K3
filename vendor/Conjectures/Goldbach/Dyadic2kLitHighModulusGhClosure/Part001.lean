import Mathlib

noncomputable abbrev dyadicClosureGlobalAddApply := @add_apply
noncomputable abbrev dyadicClosureGlobalMapZero := @map_zero
noncomputable abbrev dyadicClosureGlobalMulInvRev := @mul_inv_rev
noncomputable abbrev dyadicClosureGlobalPolarCoord := @polarCoord
noncomputable abbrev dyadicClosureGlobalPolarCoordSource := @polarCoord_source
noncomputable abbrev dyadicClosureGlobalPolarCoordTarget := @polarCoord_target
noncomputable abbrev dyadicClosureGlobalTsumSubtype := @tsum_subtype
noncomputable abbrev dyadicClosureGlobalZpowAdd := @zpow_add
noncomputable abbrev dyadicClosureGlobalZpowNeg := @zpow_neg

/- Source module HighModulus.HeckePrimePowers

-/
section
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def heckePrimePower (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => t
  | n + 2 => t * heckePrimePower t (n + 1) - heckePrimePower t n

  
theorem heckePrimePower_add_two (t : ℝ) (a b : ℕ) :
    heckePrimePower t (a + b + 2) =
      heckePrimePower t (a + 1) * heckePrimePower t (b + 1) -
        heckePrimePower t a * heckePrimePower t b := by
  let p := heckePrimePower t
  have h (n : ℕ) : p (n + 2) = t * p (n + 1) - p n := rfl
  have h0 : p 0 = 1 := rfl
  have h1 : p 1 = t := rfl
  change p (a + b + 2) = p (a + 1) * p (b + 1) - p a * p b
  induction b using Nat.twoStepInduction with
  | zero =>
    rw [Nat.add_zero, h a, h0, h1]
    ring
  | one =>
    rw [h (a + 1), h a, h 0, h0, h1]
    ring
  | more b h₀ h₁ =>
    have hA : a + (b + 2) + 2 = (a + b + 2) + 2 := by omega
    have hB : ((a + b + 2) + 1) = a + (b + 1) + 2 := by omega
    have hC : b + 2 + 1 = (b + 1) + 2 := by omega
    rw [hA, h (a + b + 2), hB, h₁, h₀, hC, h (b + 1), h b]
    ring

  
theorem heckePrimePower_add_four (t : ℝ) (a b c : ℕ) :
    heckePrimePower t (a + b + c + 4) =
      heckePrimePower t (a + 1) * heckePrimePower t (b + 1) * heckePrimePower t (c + 2) -
        heckePrimePower t (a + 1) * heckePrimePower t b * heckePrimePower t (c + 1) -
        heckePrimePower t a * heckePrimePower t (b + 1) * heckePrimePower t (c + 1) +
        heckePrimePower t a * heckePrimePower t b * heckePrimePower t c := by
  rw [show a + b + c + 4 = a + (b + c + 2) + 2 by omega, heckePrimePower_add_two t a,
    show b + c + 2 + 1 = b + (c + 1) + 2 by omega, heckePrimePower_add_two t b (c + 1),
    heckePrimePower_add_two t b c]
  ring

private theorem heckePrimePower_step_lower {z : ℝ} (hz : 0 < z) (n : ℕ) :
    z * heckePrimePower (z + z⁻¹) n ≤ heckePrimePower (z + z⁻¹) (n + 1) := by
  induction n with
  | zero =>
    simp only [heckePrimePower, mul_one]
    linarith [inv_pos.mpr hz]
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr hz.le)
    rw [← mul_assoc, inv_mul_cancel₀ hz.ne', one_mul] at h
    change z * heckePrimePower (z + z⁻¹) (n + 1) ≤
      (z + z⁻¹) * heckePrimePower (z + z⁻¹) (n + 1) - heckePrimePower (z + z⁻¹) n
    linarith only [h]

 
 
theorem heckePrimePower_satake_lower {z : ℝ} (hz : 0 < z) (n : ℕ) :
    z ^ n ≤ heckePrimePower (z + z⁻¹) n := by
  induction n with
  | zero => simp [heckePrimePower]
  | succ n ih =>
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left ih hz.le).trans (heckePrimePower_step_lower hz n)

private theorem heckePrimePower_one_add_three (n : ℕ) :
    heckePrimePower 1 (n + 3) = -heckePrimePower 1 n := by
  change 1 * heckePrimePower 1 (n + 2) - heckePrimePower 1 (n + 1) = -heckePrimePower 1 n
  rw [heckePrimePower]
  ring

theorem heckePrimePower_one_zero (n : ℕ) : heckePrimePower 1 (3 * n + 2) = 0 := by
  induction n with
  | zero => norm_num [heckePrimePower]
  | succ n ih =>
    rw [show 3 * (n + 1) + 2 = (3 * n + 2) + 3 by omega, heckePrimePower_one_add_three, ih, neg_zero]

 
 
theorem heckePrimePower_tempered_no_uniform_lower (K : ℕ) (σ : ℝ) :
    ∃ k : ℕ, K ≤ k ∧ Even k ∧
      |heckePrimePower 1 k| < (3 / 8 : ℝ) * (((2 : ℝ) ^ k) ^ σ) := by
  let k := 3 * (2 * K) + 2
  have hk : heckePrimePower 1 k = 0 := heckePrimePower_one_zero (2 * K)
  refine ⟨k, by dsimp [k]; omega, ⟨3 * K + 1, by dsimp [k]; omega⟩, ?_⟩
  rw [hk, abs_zero]
  positivity

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module BilateralLocal

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

namespace BilateralLocal

theorem heckePrimePower_mul_eq_sum (ell : ℝ) (a b : ℕ) :
    heckePrimePower ell a * heckePrimePower ell b =
      ∑ j ∈ range (min a b + 1), heckePrimePower ell (a + b - 2 * j) := by
  induction a generalizing b with
  | zero => simp [heckePrimePower]
  | succ a ih =>
    cases b with
    | zero => simp [heckePrimePower]
    | succ b =>
      rw [show min (a + 1) (b + 1) = min a b + 1 by omega,
        sum_range_succ' (n := min a b + 1)]
      simp only [mul_zero, Nat.sub_zero]
      have he : heckePrimePower ell (a + 1) * heckePrimePower ell (b + 1) =
          heckePrimePower ell (a + 1 + (b + 1)) + heckePrimePower ell a * heckePrimePower ell b := by
        rw [show a + 1 + (b + 1) = a + b + 2 by omega, heckePrimePower_add_two]
        ring
      rw [he, ih]
      rw [add_comm]
      congr 1
      apply sum_congr rfl
      intro j _
      congr 1
      omega

def price (F P C ρ : ℝ) : ℝ := max (max 1 (4 * F / P^2)) (C^2 / ρ)
def bessel (F P C ρ : ℝ) : ℝ := P^2 * C^2 / (ρ * F)
def capacity (P X : ℝ) (a : ℕ) : ℝ := max 1 (P / ((2:ℝ)^a * X))

theorem price_ge_one (F P C ρ : ℝ) : 1 ≤ price F P C ρ :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem shift_choice {X Y P F : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hP : 0 < P) (h : ℕ) (hF : 2^h * X * Y ≤ F) :
    ∃ a b l : ℕ, a + b + l = h ∧
      (2:ℝ)^a * X ≤ max P X ∧ (2:ℝ)^b * Y ≤ max P Y ∧
      (2:ℝ)^l ≤ max 1 (4 * F / P^2) := by
  induction h generalizing X Y with
  | zero => exact ⟨0, 0, 0, rfl, by simp, by simp, by simp⟩
  | succ h ih =>
    by_cases hx : 2 * X ≤ P
    · obtain ⟨a,b,l,hab,hx',hy',hl⟩ := ih (show 0 < 2 * X by positivity) hY (by
        rw [show 2^h * (2 * X) * Y = 2^(h+1) * X * Y by ring]; exact hF)
      refine ⟨a+1, b, l, by omega, ?_, hy', hl⟩
      rw [max_eq_left hx] at hx'
      rw [pow_succ, mul_assoc]
      exact hx'.trans (le_max_left _ _)
    by_cases hy : 2 * Y ≤ P
    · obtain ⟨a,b,l,hab,hx',hy',hl⟩ := ih hX (show 0 < 2 * Y by positivity) (by
        rw [show 2^h * X * (2 * Y) = 2^(h+1) * X * Y by ring]; exact hF)
      refine ⟨a, b+1, l, by omega, hx', ?_, hl⟩
      rw [max_eq_left hy] at hy'
      rw [pow_succ, mul_assoc]
      exact hy'.trans (le_max_left _ _)
    refine ⟨0,0,h+1,by simp,by simp,by simp,le_trans ?_ (le_max_right _ _)⟩
    apply (le_div_iff₀ (sq_pos_of_pos hP)).mpr
    calc
      _ ≤ 2^(h+1) * ((2*X)*(2*Y)) := by
        rw [sq P]; gcongr <;> exact le_of_not_ge (by assumption)
      _ = 4 * (2^(h+1)*X*Y) := by ring
      _ ≤ _ := by gcongr

theorem ratio_cost {X Y P F ρ C : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hP : 0 < P) (hr : 0 < ρ) (hF : 0 < F)
    {a b l : ℕ} (hf : 2^(a+b+l) * X * Y ≤ F) :
    (2:ℝ)^l * bessel F P C ρ / (capacity P X a * capacity P Y b) ≤ C^2 / ρ := by
  have hca : 0 < capacity P X a := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hcb : 0 < capacity P Y b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  apply (div_le_iff₀ (mul_pos hca hcb)).2
  calc
    _ = (C^2 / ρ * (P / (2^a * X) * (P / (2^b * Y)))) *
        (2^(a+b+l) * X * Y / F) := by
      unfold bessel
      rw [pow_add,pow_add]
      field_simp
    _ ≤ (C^2 / ρ * (P / (2^a * X) * (P / (2^b * Y)))) * 1 := by
      exact mul_le_mul_of_nonneg_left ((div_le_one hF).2 hf) (by positivity)
    _ ≤ _ := by
      rw [mul_one]
      unfold capacity
      gcongr <;> exact le_max_right _ _

  
theorem combined_cost {X Y P F ρ C θ s : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hP : 0 < P) (hr : 0 < ρ) (hF : 0 < F)
    (hs : 0 ≤ s) (hst : s ≤ θ)
    {a b l : ℕ} (hf : 2^(a+b+l) * X * Y ≤ F) (hl : (2:ℝ)^l ≤ max 1 (4 * F / P^2)) :
    ((2:ℝ)^l)^θ * max 1 (bessel F P C ρ / (capacity P X a * capacity P Y b)) ^ s
      ≤ price F P C ρ ^ θ := by
  let B := bessel F P C ρ / (capacity P X a * capacity P Y b)
  have hB : 1 ≤ max 1 B := le_max_left _ _
  have hc : (2:ℝ)^l * max 1 B ≤ price F P C ρ := by
    rw [mul_max_of_nonneg _ _ (by positivity : (0:ℝ) ≤ 2^l), mul_one]
    apply max_le (hl.trans (le_max_left _ _))
    dsimp only [B]
    rw [← mul_div_assoc]
    exact (ratio_cost hX hY hP hr hF hf).trans (le_max_right _ _)
  calc
    _ ≤ ((2:ℝ)^l)^θ * (max 1 B)^θ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hB hst) (by positivity)
    _ = ((2:ℝ)^l * max 1 B)^θ := (Real.mul_rpow (by positivity)
        (zero_le_one.trans hB)).symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hc (hs.trans hst)

  
theorem reduced_product {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (k u v j : ℕ) :
    (2:ℝ)^(u+(k+v)-2*j) * (U / 2^u) * (V / 2^v) ≤ (2:ℝ)^k * U * V := by
  calc
    _ ≤ (2:ℝ)^(u+(k+v)) * (U / 2^u) * (V / 2^v) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    _ = _ := by rw [pow_add, pow_add]; field_simp

end BilateralLocal
end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module BilateralPacket

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section

variable {ι : Type*}

  
private theorem split_once (S : Finset ι) (t W : ι → ℝ) (hW : ∀ i ∈ S, 0 ≤ W i)
    (a b : ℕ) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ x ≤ a, ∀ y ≤ b,
      (∑ i ∈ S, W i * |heckePrimePower (t i) x| * |heckePrimePower (t i) y|) ≤ D) :
    (∑ i ∈ S, W i * |heckePrimePower (t i) (a + b)|) ≤ 2 * D := by
  rcases a with _ | a
  · have h₀ := h 0 le_rfl b le_rfl
    simp [heckePrimePower] at h₀
    rw [Nat.zero_add]
    linarith
  rcases b with _ | b
  · have h₀ := h (a+1) le_rfl 0 le_rfl
    simp only [heckePrimePower,abs_one,mul_one] at h₀
    rw [Nat.add_zero]
    linarith
  rw [two_mul]
  refine le_trans ?_ (add_le_add (h (a+1) le_rfl (b+1) le_rfl)
    (h a (by omega) b (by omega)))
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [show a.succ + b.succ = a+b+2 by omega, heckePrimePower_add_two,
     mul_assoc, mul_assoc, ← mul_add, ← abs_mul, ← abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) (hW i hi)

private theorem split_twice (S : Finset ι) (t W : ι → ℝ) (hW : ∀ i ∈ S, 0 ≤ W i)
    (a b l : ℕ) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ x ≤ a, ∀ y ≤ b, ∀ z ≤ l,
      (∑ i ∈ S, W i * |heckePrimePower (t i) x| * |heckePrimePower (t i) y| *
        |heckePrimePower (t i) z|) ≤ D) :
    (∑ i ∈ S, W i * |heckePrimePower (t i) (a+b+l)|) ≤ 4 * D := by
  rw [Nat.add_assoc,show 4 * D = 2 * (2 * D) by ring]
  apply split_once S t W hW a (b+l) (by positivity)
  intro x hx n hn
  let W' (i : ι) := W i * |heckePrimePower (t i) x|
  let y := min n b
  have hy : y ≤ b := min_le_right _ _
  have hy' : y ≤ n := min_le_left _ _
  have hz : n-y ≤ l := by unfold y; omega
  have H := split_once S t W' (fun i hi => mul_nonneg (hW i hi) (abs_nonneg _))
    y (n-y) hD (fun j hj k hk => h x hx j (hj.trans hy) k (hk.trans hz))
  rw [Nat.add_sub_of_le hy'] at H
  exact H

theorem weighted_cost {X Y P F ρ C θ s : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hP : 0 < P) (hr : 0 < ρ) (hF : 0 < F)
    (hs : 0 ≤ s) (hst : s ≤ θ)
    {a b l : ℕ} (hf : 2^(a+b+l) * X * Y ≤ F) (hl : (2:ℝ)^l ≤ max 1 (4 * F / P^2)) :
    ((2:ℝ)^l)^θ * (max 1 (bessel F P C ρ))^s
      ≤ price F P C ρ ^ θ * (capacity P X a)^s * (capacity P Y b)^s := by
  let U := capacity P X a
  let V := capacity P Y b
  let B := bessel F P C ρ
  have hu : 1 ≤ U := le_max_left _ _
  have hv : 1 ≤ V := le_max_left _ _
  have hu₀ : 0 < U := zero_lt_one.trans_le hu
  have hv₀ : 0 < V := zero_lt_one.trans_le hv
  have h₁ : max 1 B ≤ max 1 (B/(U*V)) * (U*V) := by
    rw [max_mul_of_nonneg _ _ (by positivity : 0 ≤ U * V), one_mul, div_mul_cancel₀ _ (by positivity)]
    exact max_le_max (one_le_mul_of_one_le_of_one_le hu hv) le_rfl
  calc
    _ ≤ ((2:ℝ)^l)^θ * (max 1 (B/(U*V)) * (U*V))^s :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ((zero_le_one.trans (le_max_left _ _))) h₁ hs)
        (by positivity)
    _ = ((2:ℝ)^l)^θ * (max 1 (B/(U*V)))^s * (U^s * V^s) := by
      rw [Real.mul_rpow (by positivity : 0 ≤ max 1 (B/(U*V))) (by positivity),
        Real.mul_rpow hu₀.le hv₀.le, mul_assoc]
    _ ≤ _ := by
      rw [mul_assoc (price F P C ρ ^ θ)]
      exact mul_le_mul_of_nonneg_right (combined_cost hX hY hP hr hF hs hst hf hl) (by positivity)

private theorem single_packet {X Y P F ρ C θ : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hP : 0 < P) (hr : 0 < ρ) (hF : 0 < F)
    (S : Finset ι) (t s L R : ι → ℝ) (hs : ∀ i ∈ S, 0 ≤ s i ∧ s i ≤ θ)
    (hSat : ∀ i ∈ S, ∀ n : ℕ, |heckePrimePower (t i) n| ≤ (n+1:ℝ) * ((2:ℝ)^n)^θ)
    {D E : ℝ}
    (hL : ∀ x : ℕ, (2:ℝ)^x * X ≤ max P X →
      (∑ i ∈ S, (|L i| * |heckePrimePower (t i) x| * (capacity P X x)^(s i))^2) ≤ D)
    (hR : ∀ y : ℕ, (2:ℝ)^y * Y ≤ max P Y →
      (∑ i ∈ S, (|R i| * |heckePrimePower (t i) y| * (capacity P Y y)^(s i))^2) ≤ E)
    (h : ℕ) (hf : 2^h * X * Y ≤ F) :
    (∑ i ∈ S, (|L i| * |R i| * (max 1 (bessel F P C ρ))^(s i)) *
      |heckePrimePower (t i) h|) ≤
      4 * ((h+1:ℝ) * price F P C ρ ^ θ * (Real.sqrt D * Real.sqrt E)) := by
  obtain ⟨a,b,l,heq,ha,hb,hl⟩ := shift_choice hX hY hP h hf
  have hp : 0 < price F P C ρ := zero_lt_one.trans_le (price_ge_one _ _ _ _)
  rw [← heq] at hf ⊢
  apply split_twice S t _ (by intros; positivity) a b l (by positivity)
  intro x hx y hy z hz
  have hx' := (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) hx) hX.le).trans ha
  have hy' := (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) hy) hY.le).trans hb
  have hz' := (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) hz).trans hl
  have hf' : 2^(x+y+z) * X * Y ≤ F := by
    refine le_trans ?_ hf
    gcongr; norm_num
  let K := ((↑(a+b+l:ℕ):ℝ) + 1) * price F P C ρ ^ θ
  let A (i : ι) := |L i| * |heckePrimePower (t i) x| * (capacity P X x)^(s i)
  let B (i : ι) := |R i| * |heckePrimePower (t i) y| * (capacity P Y y)^(s i)
  have hK : 0 ≤ K := by unfold K; positivity
  calc
    _ ≤ K * ∑ i ∈ S, A i * B i := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      have hZ : |heckePrimePower (t i) z| ≤ ((↑(a+b+l:ℕ):ℝ)+1) * ((2:ℝ)^z)^θ := by
        refine le_trans (hSat i hi z) ?_
        exact mul_le_mul_of_nonneg_right (add_le_add_left (by exact_mod_cast
          (show z ≤ a+b+l by omega)) _) (by positivity)
      have hC := weighted_cost (C := C) hX hY hP hr hF (hs i hi).1 (hs i hi).2 hf' hz'
      calc
        _ ≤ (|L i| * |R i| * (max 1 (bessel F P C ρ))^(s i)) *
            |heckePrimePower (t i) x| * |heckePrimePower (t i) y| *
            (((↑(a+b+l:ℕ):ℝ)+1) * ((2:ℝ)^z)^θ) :=
              mul_le_mul_of_nonneg_left hZ (by positivity)
        _ = (|L i| * |R i| * |heckePrimePower (t i) x| * |heckePrimePower (t i) y| *
            ((↑(a+b+l:ℕ):ℝ)+1)) * (((2:ℝ)^z)^θ * (max 1 (bessel F P C ρ))^(s i)) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hC (by positivity :
            0 ≤ |L i| * |R i| * |heckePrimePower (t i) x| * |heckePrimePower (t i) y| *
            ((↑(a+b+l:ℕ):ℝ)+1))).trans_eq (by unfold A B K; ring)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hK
      refine le_trans (Real.sum_mul_le_sqrt_mul_sqrt S A B) ?_
      exact mul_le_mul (Real.sqrt_le_sqrt (hL x hx')) (Real.sqrt_le_sqrt (hR y hy'))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

 

 
theorem finite_bilateral_bound {X Y P F ρ C θ : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hP : 0 < P) (hr : 0 < ρ) (hF : 0 < F)
    (S : Finset ι) (t s L R : ι → ℝ) (hs : ∀ i ∈ S, 0 ≤ s i ∧ s i ≤ θ)
    (hSat : ∀ i ∈ S, ∀ n : ℕ, |heckePrimePower (t i) n| ≤ (n+1:ℝ) * ((2:ℝ)^n)^θ)
    {D E : ℝ}
    (hL : ∀ x : ℕ, (2:ℝ)^x * X ≤ max P X →
      (∑ i ∈ S, (|L i| * |heckePrimePower (t i) x| * (capacity P X x)^(s i))^2) ≤ D)
    (hR : ∀ y : ℕ, (2:ℝ)^y * Y ≤ max P Y →
      (∑ i ∈ S, (|R i| * |heckePrimePower (t i) y| * (capacity P Y y)^(s i))^2) ≤ E)
    (k u v : ℕ) (hf : 2^(u+(k+v)) * X * Y ≤ F) :
    (∑ i ∈ S, (|L i| * |R i| * (max 1 (bessel F P C ρ))^(s i)) *
      |heckePrimePower (t i) u * heckePrimePower (t i) (k+v)|) ≤
      ((min u (k+v) : ℕ) + 1 : ℝ) *
        (4 * (((↑(u+(k+v):ℕ) : ℝ)+1) * price F P C ρ ^ θ *
        (Real.sqrt D * Real.sqrt E))) := by
  let I := range (min u (k+v) + 1)
  let W (i : ι) := |L i| * |R i| * (max 1 (bessel F P C ρ))^(s i)
  let H (j : ℕ) := u + (k+v) - 2*j
  have hp : 0 < price F P C ρ := zero_lt_one.trans_le (price_ge_one _ _ _ _)
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ I, W i * |heckePrimePower (t i) (H j)| := by
      refine sum_le_sum fun i _ => ?_
      rw [heckePrimePower_mul_eq_sum, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ = ∑ j ∈ I, ∑ i ∈ S, W i * |heckePrimePower (t i) (H j)| := sum_comm
    _ ≤ ∑ _j ∈ I, 4 * (((↑(u+(k+v):ℕ) : ℝ)+1) * price F P C ρ ^ θ *
          (Real.sqrt D * Real.sqrt E)) := by
      refine sum_le_sum fun j _ => ?_
      have hj : H j ≤ u + (k+v) := Nat.sub_le _ _
      have hf' : 2^(H j) * X * Y ≤ F := by
        refine le_trans ?_ hf
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) hj) hX.le) hY.le
      have hh := single_packet (C := C) hX hY hP hr hF S t s L R hs hSat hL hR (H j) hf'
      refine le_trans hh ?_
      gcongr
    _ = _ := by simp [I,nsmul_eq_mul]

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal
end

/- Source module BilateralShort

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section

theorem short_threshold {r ν : ℝ} (hν : 33201/100000 ≤ ν)
    (hr : r ≤ 14/25 - ν + 1/100000) : 4*r ≤ (912/1000:ℝ) := by linarith

theorem long_threshold {r ν : ℝ} (hν : 4399/10000 ≤ ν)
    (hr : r ≤ 14/25 - ν + 1/8000) :
    2*(4/1000000)+8*r ≤ (961808/1000000:ℝ) := by linarith

theorem scale_threshold {H U V P : ℝ} (hH : 0 < H)
    (hU : 1/2 ≤ U) (hV : 1/2 ≤ V) (hP : P^2 ≤ H/4) :
    P^2 ≤ H * U * V := by
  refine hP.trans ?_
  rw [show H / 4 = H * (1/2) * (1/2) by ring]
  gcongr

theorem unweighted_cost {F P C ρ θ s : ℝ}
    (hP : 0 < P) (hr : 0 < ρ) (hF : P^2 ≤ F)
    (hst : s ≤ θ) :
    (max 1 (4*F/P^2))^θ * (max 1 (bessel F P C ρ))^s
      ≤ (4 * max (F/P^2) (C^2/ρ))^θ := by
  have hF₀ := (sq_pos_of_pos hP).trans_le hF
  have hge : 1 ≤ 4*F/P^2 := (le_div_iff₀ (by positivity : 0 < P^2)).2 (by linarith)
  rw [max_eq_right hge]
  let B := max 1 (bessel F P C ρ)
  have hb : 1 ≤ B := le_max_left _ _
  calc
    _ ≤ (4*F/P^2)^θ * B^θ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hb hst) (by positivity)
    _ = (4*F/P^2*B)^θ := (Real.mul_rpow (by positivity) (zero_le_one.trans hb)).symm
    _ = _ := by
      unfold B bessel
      rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ 4*F/P^2), mul_one,
        mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
      congr 2
      · ring
      · field_simp

  
theorem finite_bilateral_unweighted {ι : Type*} {X Y P F ρ C θ : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hP : 0 < P) (hr : 0 < ρ) (hF : P^2 ≤ F) (hθ : 0 ≤ θ)
    (S : Finset ι) (t s L R : ι → ℝ) (hs : ∀ i ∈ S, 0 ≤ s i ∧ s i ≤ θ)
    (hSat : ∀ i ∈ S, ∀ n : ℕ, |heckePrimePower (t i) n| ≤ (n+1:ℝ) * ((2:ℝ)^n)^θ)
    {D E : ℝ}
    (hL : ∀ x : ℕ, (2:ℝ)^x * X ≤ max P X →
      (∑ i ∈ S, (|L i| * |heckePrimePower (t i) x|)^2) ≤ D)
    (hR : ∀ y : ℕ, (2:ℝ)^y * Y ≤ max P Y →
      (∑ i ∈ S, (|R i| * |heckePrimePower (t i) y|)^2) ≤ E)
    (k u v : ℕ) (hf : 2^(u+(k+v)) * X * Y ≤ F) :
    (∑ i ∈ S, (|L i| * |R i| * (max 1 (bessel F P C ρ))^(s i)) *
      |heckePrimePower (t i) u * heckePrimePower (t i) (k+v)|) ≤
      ((min u (k+v) : ℕ) + 1 : ℝ) *
        (4 * (((↑(u+(k+v):ℕ) : ℝ)+1) * (4 * max (F/P^2) (C^2/ρ))^θ *
        (Real.sqrt D * Real.sqrt E))) := by
  have hF₀ := (sq_pos_of_pos hP).trans_le hF
  have H := finite_bilateral_bound (C := 0) (ρ := 1) hX hY hP zero_lt_one hF₀ S t
    (fun _ => 0) L R (fun _ _ => ⟨le_rfl,hθ⟩) hSat
    (by simpa only [Real.rpow_zero, mul_one] using hL)
    (by simpa only [Real.rpow_zero, mul_one] using hR) k u v hf
  have hpr : price F P 0 1 = max 1 (4*F/P^2) := by
    simp only [price,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div]
    exact max_eq_left (zero_le_one.trans (le_max_left _ _))
  simp only [Real.rpow_zero, mul_one, hpr] at H
  let B := max 1 (bessel F P C ρ)
  have hb : 1 ≤ B := le_max_left _ _
  have hb₀ : 0 < B := zero_lt_one.trans_le hb
  let K := ((min u (k+v) : ℕ) + 1 : ℝ) *
      (4 * (((↑(u+(k+v):ℕ) : ℝ)+1) * (Real.sqrt D * Real.sqrt E)))
  have hk : 0 ≤ K := by unfold K; positivity
  calc
    _ ≤ (∑ i ∈ S, (|L i| * |R i|) *
      |heckePrimePower (t i) u * heckePrimePower (t i) (k+v)|) * B^θ := by
      rw [sum_mul]
      refine sum_le_sum fun i hi => ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hb (hs i hi).2) (by positivity)
    _ ≤ K * ((max 1 (4*F/P^2))^θ * B^θ) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (H.trans_eq (by unfold K; ring)) (by positivity)
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      (unweighted_cost (C := C) hP hr hF le_rfl) hk).trans_eq (by unfold K; ring)

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal
end

/- Source module R3SpecIntegral

-/
section
open Finset MeasureTheory
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem sqrt_mass {D : Ω → ℝ} (hi : Integrable D μ) (hd : ∀ i, 0 ≤ D i) :
    MemLp (fun i => Real.sqrt (D i)) 2 μ := by
  have hm := Real.continuous_sqrt.comp_aestronglyMeasurable hi.1
  apply (memLp_two_iff_integrable_sq hm).mpr
  simpa only [Function.comp_apply, Real.sq_sqrt (hd _)] using hi

theorem integrated_majorant {D E : Ω → ℝ} {G : Ω → ℂ}
    (hi : Integrable D μ) (hj : Integrable E μ)
    (hd : ∀ i, 0 ≤ D i) (he : ∀ i, 0 ≤ E i)
    {A B K : ℝ} (hA : (∫ i, D i ∂μ) ≤ A) (hB : (∫ i, E i ∂μ) ≤ B)
    (hK : 0 ≤ K) (hm : AEStronglyMeasurable G μ)
    (hb : ∀ᵐ i ∂μ, ‖G i‖ ≤ K * (Real.sqrt (D i) * Real.sqrt (E i))) :
    Integrable G μ ∧ (∫ i, ‖G i‖ ∂μ) ≤ K * (Real.sqrt A * Real.sqrt B) := by
  have hl := sqrt_mass hi hd
  have hr := sqrt_mass hj he
  have hmj : Integrable (fun i => K * (Real.sqrt (D i) * Real.sqrt (E i))) μ :=
    (hl.integrable_mul hr).const_mul _
  have hg := hmj.mono' hm hb
  refine ⟨hg, (integral_mono_ae hg.norm hmj hb).trans ?_⟩
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hK
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (μ := μ) (f := fun i => Real.sqrt (D i)) (g := fun i => Real.sqrt (E i))
    (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _)
    (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _)
    (by simpa using hl) (by simpa using hr)
  simp only [← Real.sqrt_eq_rpow, Real.rpow_two, Real.sq_sqrt (hd _), Real.sq_sqrt (he _)] at h
  exact h.trans (mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

def shiftedMass (t L : Ω → ℝ) (P X : ℝ) (m : ℕ) (i : Ω) : ℝ :=
  ∑ x ∈ (range m).filter (fun x => (2:ℝ)^x * X ≤ max P X),
    (|L i| * |heckePrimePower (t i) x|)^2

omit [MeasurableSpace Ω] in
theorem shiftedMass_nonneg (t L : Ω → ℝ) (P X : ℝ) (m : ℕ) (i : Ω) :
    0 ≤ shiftedMass t L P X m i :=
  sum_nonneg (fun _ _ => sq_nonneg _)

omit [MeasurableSpace Ω] in
theorem shiftedMass_single {X P : ℝ} (hX : 0 < X) {m : ℕ}
    (hm : max P X < 2^m * X) (t L : Ω → ℝ) (i : Ω)
    (x : ℕ) (hx : (2:ℝ)^x * X ≤ max P X) :
    (|L i| * |heckePrimePower (t i) x|)^2 ≤ shiftedMass t L P X m i := by
  have hxm : x < m := by
    by_contra! h
    have : (2:ℝ)^m * X ≤ 2^x * X := by gcongr; norm_num
    exact (not_lt_of_ge (this.trans hx)) hm
  exact single_le_sum (f := fun x => (|L i| * |heckePrimePower (t i) x|)^2)
    (fun _ _ => sq_nonneg _) (mem_filter.mpr ⟨mem_range.mpr hxm,hx⟩)

theorem shiftedMass_integral {X P A : ℝ} (m : ℕ)
    (hA : 0 ≤ A) (t L : Ω → ℝ)
    (hs : ∀ x : ℕ, (2:ℝ)^x * X ≤ max P X →
      Integrable (fun i => (|L i| * |heckePrimePower (t i) x|)^2) μ ∧
      (∫ i, (|L i| * |heckePrimePower (t i) x|)^2 ∂μ) ≤ A) :
    Integrable (shiftedMass t L P X m) μ ∧ (∫ i, shiftedMass t L P X m i ∂μ) ≤ m * A := by
  let S := (range m).filter (fun x => (2:ℝ)^x * X ≤ max P X)
  let a := fun (x : ℕ) (i : Ω) => (|L i| * |heckePrimePower (t i) x|)^2
  have hi : ∀ x ∈ S, Integrable (a x) μ := fun x hx => (hs x (mem_filter.mp hx).2).1
  refine ⟨integrable_finsetSum S hi, ?_⟩
  unfold shiftedMass
  rw [integral_finsetSum S hi]
  calc
    _ ≤ ∑ _ ∈ S, A := sum_le_sum (fun x hx => (hs x (mem_filter.mp hx).2).2)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have hc : S.card ≤ m := (card_filter_le _ _).trans_eq (card_range _)
      gcongr

def bilateralCost (P F ρ C θ : ℝ) (k u v : ℕ) : ℝ :=
  ((min u (k+v) : ℕ) + 1 : ℝ) * (4 *
    (((↑(u+(k+v):ℕ) : ℝ)+1) * (4 * max (F/P^2) (C^2/ρ))^θ))

theorem bilateralCost_nonneg {P F ρ C θ : ℝ} (hr : 0 < ρ) (k u v : ℕ) :
    0 ≤ bilateralCost P F ρ C θ k u v := by
  unfold bilateralCost
  positivity

 
 
theorem measured_bilateral {X Y P F ρ C θ : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hP : 0 < P) (hr : 0 < ρ) (hF : P^2 ≤ F) (hθ : 0 ≤ θ)
    {m : ℕ} (hmX : max P X < 2^m * X) (hmY : max P Y < 2^m * Y)
    (t s L R : Ω → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ θ)
    (hSat : ∀ i, ∀ n : ℕ, |heckePrimePower (t i) n| ≤ (n+1:ℝ) * ((2:ℝ)^n)^θ)
    {D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hL : ∀ x : ℕ, (2:ℝ)^x * X ≤ max P X →
      Integrable (fun i => (|L i| * |heckePrimePower (t i) x|)^2) μ ∧
      (∫ i, (|L i| * |heckePrimePower (t i) x|)^2 ∂μ) ≤ D)
    (hR : ∀ y : ℕ, (2:ℝ)^y * Y ≤ max P Y →
      Integrable (fun i => (|R i| * |heckePrimePower (t i) y|)^2) μ ∧
      (∫ i, (|R i| * |heckePrimePower (t i) y|)^2 ∂μ) ≤ E)
    (k u v : ℕ) (hf : 2^(u+(k+v)) * X * Y ≤ F)
    (G : Ω → ℂ) (hG : AEStronglyMeasurable G μ) {W : ℝ} (hW : 0 ≤ W)
    (hb : ∀ᵐ i ∂μ, ‖G i‖ ≤ W * ((|L i| * |R i| * (max 1 (bessel F P C ρ))^(s i)) *
      |heckePrimePower (t i) u * heckePrimePower (t i) (k+v)|)) :
    Integrable G μ ∧ (∫ i, ‖G i‖ ∂μ) ≤ W * bilateralCost P F ρ C θ k u v *
      (Real.sqrt (m * D) * Real.sqrt (m * E)) := by
  obtain ⟨hi,hA⟩ := shiftedMass_integral m hD t L hL
  obtain ⟨hj,hB⟩ := shiftedMass_integral m hE t R hR
  refine integrated_majorant hi hj (shiftedMass_nonneg _ _ _ _ _) (shiftedMass_nonneg _ _ _ _ _)
    hA hB (mul_nonneg hW (bilateralCost_nonneg hr _ _ _)) hG ?_
  filter_upwards [hb] with i hiB
  rw [mul_assoc]
  apply hiB.trans
  apply mul_le_mul_of_nonneg_left _ hW
  have H := finite_bilateral_unweighted (C := C) hX hY hP hr hF hθ ({i} : Finset Ω)
    t s L R (fun j _ => hs j) (fun j _ => hSat j)
    (D := shiftedMass t L P X m i) (E := shiftedMass t R P Y m i)
    (by intro x hx; rw [sum_singleton]; exact shiftedMass_single hX hmX t L i x hx)
    (by intro y hy; rw [sum_singleton]; exact shiftedMass_single hY hmY t R i y hy)
    k u v hf
  simpa only [sum_singleton, bilateralCost,mul_assoc] using H

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal
end

/- Source module R3SpecLocal

-/
section
open Finset MeasureTheory
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section

def satakeSum (α β : ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ range (n + 1), α ^ j * β ^ (n - j)

@[simp] theorem satakeSum_zero (α β : ℂ) : satakeSum α β 0 = 1 := by
  simp [satakeSum]

theorem satakeSum_succ (α β : ℂ) (n : ℕ) :
    satakeSum α β (n + 1) = α ^ (n + 1) + β * satakeSum α β n := by
  simp only [satakeSum, sum_range_succ (n := n + 1), Nat.sub_self, pow_zero, mul_one, mul_sum]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [show n + 1 - j = n - j + 1 by omega, pow_succ]
  ring

theorem satakeSum_recurrence (α β : ℂ) (n : ℕ) :
    satakeSum α β (n + 2) = (α + β) * satakeSum α β (n + 1) - (α * β) * satakeSum α β n := by
  calc
    _ = β * satakeSum α β (n + 1) + α * (satakeSum α β (n + 1) - β * satakeSum α β n) := by
      nth_rw 1 [satakeSum_succ]
      rw [satakeSum_succ α β n, add_sub_cancel_right, pow_succ]
      ring
    _ = _ := by ring

theorem norm_satakeSum_le {α β : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hα : ‖α‖ ≤ R) (hβ : ‖β‖ ≤ R) (n : ℕ) : ‖satakeSum α β n‖ ≤ (n + 1 : ℝ) * R ^ n := by
  unfold satakeSum
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range (n + 1), R ^ n := by
      apply sum_le_sum
      intro j hj
      simp only [norm_mul, norm_pow]
      calc
        _ ≤ R ^ j * R ^ (n - j) := mul_le_mul
          (pow_le_pow_left₀ (norm_nonneg _) hα _) (pow_le_pow_left₀ (norm_nonneg _) hβ _)
          (pow_nonneg (norm_nonneg _) _) (pow_nonneg hR _)
        _ = _ := by rw [← pow_add, show j + (n - j) = n by have := mem_range.mp hj; omega]
    _ = _ := by simp [nsmul_eq_mul]

private theorem exists_satake_pair_of_nonneg {l R : ℝ} (hl : 0 ≤ l)
    (hR : 1 ≤ R) (h : l ≤ R + R⁻¹) :
    ∃ α β : ℂ, α * β = 1 ∧ α + β = (l : ℂ) ∧ ‖α‖ ≤ R ∧ ‖β‖ ≤ R := by
  by_cases hSmall : l ≤ 2
  · let a := l / 2
    have ha₀ : 0 ≤ a := by unfold a; linarith
    have ha₁ : a ≤ 1 := by unfold a; linarith
    let b := Real.sqrt (1 - a ^ 2)
    have hb : b ^ 2 = 1 - a ^ 2 :=
      Real.sq_sqrt (sub_nonneg.mpr (by nlinarith [mul_nonneg ha₀ (sub_nonneg.mpr ha₁)]))
    let α : ℂ := ⟨a, b⟩
    let β : ℂ := star α
    have hprod : α * β = 1 := by
      apply Complex.ext
      · change a * a - b * (-b) = 1
        nlinarith
      · change a * (-b) + b * a = 0
        ring
    have hsum : α + β = (l : ℂ) := by
      apply Complex.ext
      · change a + a = l
        unfold a
        ring
      · change b + -b = 0
        ring
    have hNormβ : ‖β‖ = ‖α‖ := norm_star _
    have hnorm : ‖α‖ * ‖α‖ = 1 := calc
      _ = ‖α‖ * ‖β‖ := by rw [hNormβ]
      _ = 1 := by rw [← norm_mul, hprod, norm_one]
    have hOne : ‖α‖ = 1 := by nlinarith [norm_nonneg α]
    exact ⟨α, β, hprod, hsum, hOne.le.trans hR, by rwa [hNormβ, hOne]⟩
  · have hl' : 2 < l := lt_of_not_ge hSmall
    have hDisc : 0 ≤ l ^ 2 - 4 := by nlinarith
    let δ := Real.sqrt (l ^ 2 - 4)
    let a := (l + δ) / 2
    have hδ : δ ^ 2 = l ^ 2 - 4 := Real.sq_sqrt hDisc
    have ha₁ : 1 ≤ a := by
      unfold a
      linarith [show 0 ≤ δ from Real.sqrt_nonneg _]
    have ha : 0 < a := zero_lt_one.trans_le ha₁
    have hquad : a ^ 2 - l * a + 1 = 0 := by
      unfold a
      nlinarith only [hδ]
    have hainv : a + a⁻¹ = l := by
      field_simp [ha.ne']
      linarith
    have haR : a ≤ R := by
      by_contra! hRa
      have hR₀ : 0 < R := zero_lt_one.trans_le hR
      have hmul : 1 < a * R := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hR)]
      have hpos : 0 < (a - R) * (a * R - 1) := mul_pos (sub_pos.mpr hRa) (sub_pos.mpr hmul)
      have heq : (a + a⁻¹ - (R + R⁻¹)) * (a * R) = (a - R) * (a * R - 1) := by
        field_simp [ha.ne', hR₀.ne']
        ring
      have hnon := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hainv ▸ h)) (by positivity : 0 ≤ a * R)
      rw [heq] at hnon
      exact (not_lt_of_ge hnon) hpos
    have hbR : a⁻¹ ≤ R := ((inv_le_one₀ ha).mpr ha₁).trans hR
    refine ⟨(a : ℂ), (a⁻¹ : ℝ), ?_, ?_, ?_, ?_⟩
    · rw [← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one]
    · rw [← Complex.ofReal_add, hainv]
    · rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    · rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ha.le)]

 

 
theorem exists_satake_pair_of_eigenvalue_abs_le {l R : ℝ} (hR : 1 ≤ R)
    (h : |l| ≤ R + R⁻¹) :
    ∃ α β : ℂ, α * β = 1 ∧ α + β = (l : ℂ) ∧ ‖α‖ ≤ R ∧ ‖β‖ ≤ R := by
  by_cases hl : 0 ≤ l
  · exact exists_satake_pair_of_nonneg hl hR (by rwa [abs_of_nonneg hl] at h)
  · have h' : 0 ≤ -l := by linarith
    obtain ⟨α, β, hab, hSum, hα, hβ⟩ := exists_satake_pair_of_nonneg h' hR
      (by rwa [abs_of_neg (lt_of_not_ge hl)] at h)
    refine ⟨-α, -β, by simpa only [neg_mul_neg] using hab, ?_, ?_, ?_⟩
    · rw [← neg_add, hSum, Complex.ofReal_neg, neg_neg]
    · simpa only [norm_neg] using hα
    · simpa only [norm_neg] using hβ
theorem satakeSum_eq_heckePrimePower {α β : ℂ} {ell : ℝ}
    (hProd : α * β = 1) (hSum : α + β = (ell : ℂ)) (j : ℕ) :
    satakeSum α β j = (heckePrimePower ell j : ℂ) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [heckePrimePower]
  | one => simpa [satakeSum_succ, heckePrimePower, add_comm] using hSum
  | more j ih₀ ih₁ =>
    rw [satakeSum_recurrence, hProd, hSum, ih₀, ih₁, heckePrimePower,
      Complex.ofReal_sub, Complex.ofReal_mul, one_mul]

private def fourierWave (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp ((-(n : ℂ) * (2 * ↑Real.pi * Complex.I)) * (x : ℂ))

def orbitFourier (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1, f x * fourierWave n x

def normalizedU2 (F : ℝ → ℝ → ℂ) (y x : ℝ) : ℂ :=
  (↑(Real.sqrt 2) : ℂ)⁻¹ * (F (y / 2) (x / 2) + F (y / 2) ((x + 1) / 2))

def twiceDilated (F : ℝ → ℝ → ℂ) (y x : ℝ) : ℂ := F (2 * y) (2 * x)

 
 
def weightZeroHeckeTwo (F : ℝ → ℝ → ℂ) (y x : ℝ) : ℂ :=
  normalizedU2 F y x + (↑(Real.sqrt 2) : ℂ)⁻¹ * twiceDilated F y x

theorem normalizedU2_twiceDilated (F : ℝ → ℝ → ℂ)
    (hperiod : ∀ y x, F y (x + 1) = F y x) (y x : ℝ) :
    normalizedU2 (twiceDilated F) y x = (↑(Real.sqrt 2) : ℂ) * F y x := by
  have hs : (↑(Real.sqrt 2) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs₀ : (↑(Real.sqrt 2) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  rw [normalizedU2, twiceDilated, twiceDilated, show 2 * (y / 2) = y by ring,
    show 2 * (x / 2) = x by ring, show 2 * ((x + 1) / 2) = x + 1 by ring, hperiod,
    ← two_mul, ← mul_assoc, ← hs, pow_two, ← mul_assoc, inv_mul_cancel₀ hs₀, one_mul]

private theorem fourierWave_half (n : ℤ) (x : ℝ) : fourierWave (2 * n) (x / 2) = fourierWave n x := by
  unfold fourierWave
  push_cast
  congr 1
  ring

private theorem fourierWave_shift_half (n : ℤ) (x : ℝ) :
    fourierWave (2 * n) ((x + 1) / 2) = fourierWave n x := by
  unfold fourierWave
  rw [show (-(↑(2 * n) : ℂ) * (2 * ↑Real.pi * Complex.I)) * ↑((x + 1) / 2) =
      (-(n : ℂ) * (2 * ↑Real.pi * Complex.I)) * ↑x + (↑(-n) : ℂ) * (2 * ↑Real.pi * Complex.I) by
    push_cast
    ring]
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem orbitFourier_normalizedU2 (F : ℝ → ℝ → ℂ) (y : ℝ) (hF : Continuous (F (y / 2))) (n : ℤ) :
    orbitFourier (normalizedU2 F y) n = (↑(Real.sqrt 2) : ℂ) * orbitFourier (F (y / 2)) (2 * n) := by
  let g (x : ℝ) := F (y / 2) x * fourierWave (2 * n) x
  have hg : Continuous g := by
    have hcont : Continuous (fourierWave (2 * n)) := by unfold fourierWave; fun_prop
    exact hF.mul hcont
  have hterm (x : ℝ) : normalizedU2 F y x * fourierWave n x =
      (↑(Real.sqrt 2) : ℂ)⁻¹ * (g (x / 2) + g ((x + 1) / 2)) := by
    unfold normalizedU2
    dsimp only [g]
    rw [fourierWave_shift_half, fourierWave_half]
    ring
  have hleft : (∫ x in (0 : ℝ)..1, g (x / 2)) = (2 : ℂ) * ∫ x in (0 : ℝ)..(1 / 2), g x := by
    rw [intervalIntegral.integral_comp_div (c := 2) _ (by norm_num)]
    simp [Complex.real_smul]
  have hright : (∫ x in (0 : ℝ)..1, g ((x + 1) / 2)) = (2 : ℂ) * ∫ x in (1 / 2 : ℝ)..1, g x := by
    rw [intervalIntegral.integral_comp_add_right (f := fun x => g (x / 2))]
    rw [intervalIntegral.integral_comp_div (c := 2) _ (by norm_num)]
    norm_num [Complex.real_smul]
  have hs : (↑(Real.sqrt 2) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs₀ : (↑(Real.sqrt 2) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  unfold orbitFourier
  simp_rw [hterm]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add,
    hleft, hright, ← mul_add,
    intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  · change (↑(Real.sqrt 2) : ℂ)⁻¹ * (2 * ∫ x in (0 : ℝ)..1, g x) = _
    rw [← mul_assoc, ← hs, pow_two, ← mul_assoc, inv_mul_cancel₀ hs₀, one_mul]
  · exact (hg.comp (by fun_prop)).intervalIntegrable _ _
  · exact (hg.comp (by fun_prop)).intervalIntegrable _ _

 
 
def maassVerticalCoefficient (F : ℝ → ℝ → ℂ) (y : ℝ) (n : ℤ) : ℂ :=
  (↑(Real.sqrt y) : ℂ)⁻¹ * orbitFourier (F y) n

theorem maassVerticalCoefficient_normalizedU2 (F : ℝ → ℝ → ℂ) {y : ℝ} (hy : 0 < y)
    (hF : Continuous (F (y / 2))) (n : ℤ) :
    maassVerticalCoefficient (normalizedU2 F) y n = maassVerticalCoefficient F (y / 2) (2 * n) := by
  have hprod : (↑(Real.sqrt 2) : ℂ) * (↑(Real.sqrt (y / 2)) : ℂ) = (↑(Real.sqrt y) : ℂ) := by
    exact_mod_cast (show Real.sqrt 2 * Real.sqrt (y / 2) = Real.sqrt y by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), show 2 * (y / 2) = y by ring])
  have hne : (↑(Real.sqrt (y / 2)) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by linarith)).ne'
  have hne' : (↑(Real.sqrt y) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hy).ne'
  unfold maassVerticalCoefficient
  rw [orbitFourier_normalizedU2 F y hF n, ← mul_assoc]
  congr 1
  field_simp [hne, hne']
  exact hprod
private def dyadicFourierWave (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp ((-(n : ℂ) * (2 * ↑Real.pi * Complex.I)) * (x : ℂ))

private theorem orbitFourier_const_mul (c : ℂ) (f : ℝ → ℂ) (n : ℤ) :
    orbitFourier (fun x => c * f x) n = c * orbitFourier f n := by
  unfold orbitFourier
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul]

private theorem orbitFourier_add_of_continuous {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (n : ℤ) :
    orbitFourier (fun x => f x + g x) n = orbitFourier f n + orbitFourier g n := by
  unfold orbitFourier
  simp_rw [add_mul]
  have hw : Continuous (dyadicFourierWave n) := by unfold dyadicFourierWave; fun_prop
  exact intervalIntegral.integral_add ((hf.mul hw).intervalIntegrable _ _)
    ((hg.mul hw).intervalIntegrable _ _)

private theorem dyadicFourierWave_add (n : ℤ) (x t : ℝ) :
    dyadicFourierWave n (x + t) = dyadicFourierWave n x * dyadicFourierWave n t := by
  unfold dyadicFourierWave
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem dyadicFourierWave_half_of_odd {n : ℤ} (hn : Odd n) :
    dyadicFourierWave n (1 / 2) = -1 := by
  obtain ⟨j, hj⟩ := hn
  unfold dyadicFourierWave
  rw [show -(n : ℂ) * (2 * ↑Real.pi * Complex.I) * ↑((1 : ℝ) / 2) =
      ((-j : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) - ↑Real.pi * Complex.I by
    rw [hj]
    push_cast
    ring]
  rw [Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
  norm_num

 
 
theorem orbitFourier_twiceDilated_odd (F : ℝ → ℝ → ℂ)
    (hp : ∀ y, Function.Periodic (F y) 1) (y : ℝ) {n : ℤ} (hn : Odd n) :
    orbitFourier (twiceDilated F y) n = 0 := by
  let A (x : ℝ) := twiceDilated F y x * dyadicFourierWave n x
  have hhalf (x : ℝ) : A (x + 1 / 2) = -A x := by
    simp only [A, twiceDilated, dyadicFourierWave_add, dyadicFourierWave_half_of_odd hn,
      show 2 * (x + 1 / 2) = 2 * x + 1 by ring, hp (2 * y) (2 * x)]
    ring
  have hper : Function.Periodic A 1 := by
    intro x
    rw [show x + 1 = (x + 1 / 2) + 1 / 2 by ring, hhalf, hhalf, neg_neg]
  have hInt : (∫ x in (0 : ℝ)..1, A x) = -(∫ x in (0 : ℝ)..1, A x) := calc
    _ = ∫ x in (0 : ℝ)..1, A (x + 1 / 2) := by
      rw [intervalIntegral.integral_comp_add_right]
      simpa only [zero_add, add_comm (1 : ℝ)] using (hper.intervalIntegral_add_eq (1 / 2) 0).symm
    _ = _ := by simp_rw [hhalf, intervalIntegral.integral_neg]
  change (∫ x in (0 : ℝ)..1, A x) = 0
  linear_combination (1 / 2 : ℂ) * hInt

  
theorem orbitFourier_twiceDilated_even (F : ℝ → ℝ → ℂ)
    (hf : ∀ y, Continuous (F y)) (hp : ∀ y, Function.Periodic (F y) 1)
    (y : ℝ) (n : ℤ) :
    orbitFourier (twiceDilated F y) (2 * n) = orbitFourier (F (2 * y)) n := by
  have hcont : Continuous (twiceDilated F (2 * y / 2)) :=
    (hf _).comp (continuous_const.mul continuous_id)
  have hU := orbitFourier_normalizedU2 (twiceDilated F) (2 * y) hcont n
  have hfun : normalizedU2 (twiceDilated F) (2 * y) = fun x =>
      (Real.sqrt 2 : ℂ) * F (2 * y) x :=
    funext (normalizedU2_twiceDilated F (fun v => hp v) (2 * y))
  rw [hfun, orbitFourier_const_mul, show 2 * y / 2 = y by ring] at hU
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  exact (mul_left_cancel₀ hne hU).symm

private theorem maassVerticalCoefficient_heckeTwo_add (F : ℝ → ℝ → ℂ)
    (hf : ∀ y, Continuous (F y)) (y : ℝ) (n : ℤ) :
    maassVerticalCoefficient (weightZeroHeckeTwo F) y n =
      maassVerticalCoefficient (normalizedU2 F) y n +
        (Real.sqrt 2 : ℂ)⁻¹ * maassVerticalCoefficient (twiceDilated F) y n := by
  have h₀ : Continuous (normalizedU2 F y) := by
    unfold normalizedU2
    exact continuous_const.mul
      (((hf _).comp (continuous_id.div_const 2)).add
        ((hf _).comp ((continuous_id.add continuous_const).div_const 2)))
  have h₁ : Continuous (fun x => (Real.sqrt 2 : ℂ)⁻¹ * twiceDilated F y x) :=
    continuous_const.mul ((hf _).comp (continuous_const.mul continuous_id))
  unfold maassVerticalCoefficient
  rw [show weightZeroHeckeTwo F y = fun x =>
    normalizedU2 F y x + (Real.sqrt 2 : ℂ)⁻¹ * twiceDilated F y x by rfl,
    orbitFourier_add_of_continuous h₀ h₁, orbitFourier_const_mul]
  ring

 
 
theorem maassVerticalCoefficient_heckeTwo_odd (F : ℝ → ℝ → ℂ)
    (hf : ∀ y, Continuous (F y)) (hp : ∀ y, Function.Periodic (F y) 1)
    {y : ℝ} (hy : 0 < y) {n : ℤ} (hn : Odd n) :
    maassVerticalCoefficient (weightZeroHeckeTwo F) y n =
      maassVerticalCoefficient F (y / 2) (2 * n) := by
  rw [maassVerticalCoefficient_heckeTwo_add F hf,
    maassVerticalCoefficient_normalizedU2 F hy (hf _)]
  simp [maassVerticalCoefficient, orbitFourier_twiceDilated_odd F hp y hn]

  
theorem maassVerticalCoefficient_heckeTwo_even (F : ℝ → ℝ → ℂ)
    (hf : ∀ y, Continuous (F y)) (hp : ∀ y, Function.Periodic (F y) 1)
    {y : ℝ} (hy : 0 < y) (n : ℤ) :
    maassVerticalCoefficient (weightZeroHeckeTwo F) y (2 * n) =
      maassVerticalCoefficient F (y / 2) (2 * (2 * n)) + maassVerticalCoefficient F (2 * y) n := by
  rw [maassVerticalCoefficient_heckeTwo_add F hf,
    maassVerticalCoefficient_normalizedU2 F hy (hf _)]
  congr 1
  unfold maassVerticalCoefficient
  rw [orbitFourier_twiceDilated_even F hf hp, ← mul_assoc, ← dyadicClosureGlobalMulInvRev]
  have hroot : (Real.sqrt y : ℂ) * (Real.sqrt 2 : ℂ) = (Real.sqrt (2 * y) : ℂ) := by
    exact_mod_cast (show Real.sqrt y * Real.sqrt 2 = Real.sqrt (2 * y) by
      rw [mul_comm, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)])
  rw [hroot]

theorem signedDyadicCoefficient_hecke_pow (F : ℝ → ℝ → ℂ) (ell : ℝ)
    (hF : ∀ y, Continuous (F y)) (hP : ∀ y, Function.Periodic (F y) 1)
    (hE : ∀ y > 0, ∀ x, weightZeroHeckeTwo F y x = (ell : ℂ) * F y x)
    {y : ℝ} (hy : 0 < y) {m : ℤ} (hm : Odd m) (k : ℕ) :
    maassVerticalCoefficient F (y / (2 : ℝ) ^ k) ((2 : ℤ) ^ k * m) =
      (heckePrimePower ell k : ℂ) * maassVerticalCoefficient F y m := by
  let G (j : ℕ) := maassVerticalCoefficient F (y / (2 : ℝ) ^ j) ((2 : ℤ) ^ j * m)
  have hEval {v : ℝ} (hv : 0 < v) (l : ℤ) :
      maassVerticalCoefficient (weightZeroHeckeTwo F) v l = (ell : ℂ) * maassVerticalCoefficient F v l := by
    unfold maassVerticalCoefficient
    rw [show weightZeroHeckeTwo F v = (fun x => (ell : ℂ) * F v x) from funext (hE v hv)]
    unfold orbitFourier
    simp_rw [mul_assoc (ell : ℂ)]
    rw [intervalIntegral.integral_const_mul]
    ring
  have hFirst : G 1 = (ell : ℂ) * G 0 := by
    have h := (maassVerticalCoefficient_heckeTwo_odd F hF hP hy hm).symm.trans (hEval hy m)
    simpa only [G, pow_zero, div_one, one_mul, pow_one] using h
  have hStep (j : ℕ) : G (j + 2) = (ell : ℂ) * G (j + 1) - G j := by
    let v := y / (2 : ℝ) ^ (j + 1)
    have hv : 0 < v := by dsimp only [v]; positivity
    have h₂ : v / 2 = y / (2 : ℝ) ^ (j + 2) := by
      dsimp only [v]
      rw [div_div, pow_succ (2 : ℝ) (j + 1)]
    have h₀ : 2 * v = y / (2 : ℝ) ^ j := by
      dsimp only [v]
      rw [pow_succ]
      field_simp
    have h := (hEval hv (2 * ((2 : ℤ) ^ j * m))).symm.trans
      (maassVerticalCoefficient_heckeTwo_even F hF hP hv ((2 : ℤ) ^ j * m))
    rw [h₂, h₀] at h
    have h' : (ell : ℂ) * G (j + 1) = G (j + 2) + G j := by
      simpa only [G, v, pow_succ' (2 : ℤ), mul_assoc] using h
    exact eq_sub_of_add_eq h'.symm
  change G k = _
  induction k using Nat.twoStepInduction with
  | zero => simp [G, heckePrimePower]
  | one => simpa only [G, heckePrimePower, pow_zero, div_one, one_mul] using hFirst
  | more k ih₀ ih₁ =>
    rw [hStep k, ih₁, ih₀, heckePrimePower, Complex.ofReal_sub, Complex.ofReal_mul]
    ring

 
 
theorem of_real_eigenvalue {t θ : ℝ} (hθ : 0 ≤ θ)
    (ht : |t| ≤ (2:ℝ)^θ + ((2:ℝ)^θ)⁻¹) (j : ℕ) :
    |heckePrimePower t j| ≤ (j+1:ℝ) * ((2:ℝ)^j)^θ := by
  have hR : 1 ≤ (2:ℝ)^θ := Real.one_le_rpow (by norm_num) hθ
  obtain ⟨a,b,hp,hs,ha,hb⟩ := exists_satake_pair_of_eigenvalue_abs_le hR ht
  have h := norm_satakeSum_le (zero_le_one.trans hR) ha hb j
  rw [satakeSum_eq_heckePrimePower hp hs, Complex.norm_real, Real.norm_eq_abs,
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_comm θ,
    Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)] at h
  exact h

 
 
def ray (F : ℝ → ℝ → ℂ) (z : ℝ) (d : ℂ) (ε : ℤ) (n : ℕ) : ℂ :=
  d * maassVerticalCoefficient F (z / n) (ε * n)

theorem ray_shift (F : ℝ → ℝ → ℂ) (ell : ℝ)
    (hF : ∀ y, Continuous (F y)) (hP : ∀ y, Function.Periodic (F y) 1)
    (hE : ∀ y > 0, ∀ x, weightZeroHeckeTwo F y x = (ell : ℂ) * F y x)
    {z : ℝ} (hz : 0 < z) (d : ℂ) {ε : ℤ} (hε : Odd ε) {n : ℕ} (hn : Odd n) (x : ℕ) :
    ray F z d ε (2^x*n) = (heckePrimePower ell x : ℂ) * ray F z d ε n := by
  have hn₀ : 0 < n := by obtain ⟨_, h⟩ := hn; omega
  have h := signedDyadicCoefficient_hecke_pow F ell hF hP hE
    (by positivity : 0 < z / (n:ℝ)) (hε.mul ((Int.odd_natCast _).mpr hn)) x
  unfold ray
  push_cast
  rw [show z / (2^x * n) = z / (n:ℝ) / 2^x by rw [div_div, mul_comm (n:ℝ)],
      show ε * (2^x * (n:ℤ)) = 2^x * (ε * (n:ℤ)) by ring, h]
  ring

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal
end

/- Source module R3SpecSieve

-/
section
open Finset MeasureTheory
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section

variable {Ω : Type*}

def freqBox (S : Finset ℕ) (X : ℝ) : Prop :=
  1/2 ≤ X ∧ ∀ n ∈ S, X < (n:ℝ) ∧ (n:ℝ) ≤ 2*X

def coeffSq (S : Finset ℕ) (a : ℕ → ℂ) : ℝ := ∑ n ∈ S, ‖a n‖^2

theorem coeffSq_nonneg (S : Finset ℕ) (a : ℕ → ℂ) : 0 ≤ coeffSq S a :=
  sum_nonneg (fun _ _ => sq_nonneg _)

def packet (B : Ω → ℕ → ℂ) (S : Finset ℕ) (a : ℕ → ℂ) (x : ℕ) (i : Ω) : ℂ :=
  ∑ n ∈ S, a n * B i (2^x*n)

def onRay (B : Ω → ℕ → ℂ) (t : Ω → ℝ) : Prop :=
  ∀ i n, Odd n → ∀ x : ℕ, B i (2^x*n) = (heckePrimePower (t i) x : ℂ) * B i n

theorem packet_shift {B : Ω → ℕ → ℂ} {t : Ω → ℝ}
    (hB : onRay B t) {S : Finset ℕ} (ho : ∀ n ∈ S, Odd n)
    (a : ℕ → ℂ) (x : ℕ) (i : Ω) :
    ‖packet B S a x i‖ = |‖packet B S a 0 i‖| * |heckePrimePower (t i) x| := by
  have he : packet B S a x i = packet B S a 0 i * (heckePrimePower (t i) x : ℂ) := by
    unfold packet
    rw [sum_mul]
    refine sum_congr rfl fun n hn => ?_
    rw [hB i n (ho n hn), pow_zero, one_mul]
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]

def paired (B B' : Ω → ℕ → ℂ) (S S' : Finset ℕ) (a b : ℕ → ℂ)
    (k u v : ℕ) (K : Ω → ℂ) (i : Ω) : ℂ :=
  K i * (packet B S a u i * star (packet B' S' b (k+v) i))

variable [MeasurableSpace Ω] {μ : Measure Ω}

def spectralSieve (μ : Measure Ω) (B : Ω → ℕ → ℂ) (D T P X : ℝ) : Prop :=
  ∀ (J : ℝ) (S : Finset ℕ), freqBox S J → ∀ a : ℕ → ℂ,
    MemLp (packet B S a 0) 2 μ ∧
    (J ≤ max P X → (∫ i, ‖packet B S a 0 i‖^2 ∂μ) ≤ D * (T^2 + J/P) * coeffSq S a)

theorem spectralSieve.mono {B : Ω → ℕ → ℂ} {D T P X U : ℝ}
    (h : spectralSieve μ B D T P U) (hx : X ≤ U) :
    spectralSieve μ B D T P X := by
  intro J S hS a
  obtain ⟨hi,hj⟩ := h J S hS a
  exact ⟨hi,fun hJ => hj (hJ.trans (max_le_max le_rfl hx))⟩

theorem packet_image_sieve {B : Ω → ℕ → ℂ} {D T P X : ℝ} (hs : spectralSieve μ B D T P X)
    {S : Finset ℕ} (hS : freqBox S X) (a : ℕ → ℂ) (x : ℕ) :
    MemLp (packet B S a x) 2 μ ∧
    (2^x * X ≤ max P X → (∫ i, ‖packet B S a x i‖^2 ∂μ) ≤ D * (T^2 + 2^x * X/P) * coeffSq S a) := by
  let f := fun n : ℕ => 2^x*n
  let a' := fun n : ℕ => a (n/2^x)
  have hp : (0:ℕ) < 2^x := by positivity
  have hinj : Set.InjOn f S := fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h
  have hbox : freqBox (S.image f) (2^x*X) := by
    constructor
    · have : 1 ≤ (2:ℝ)^x := one_le_pow₀ (by norm_num)
      exact hS.1.trans (le_mul_of_one_le_left (by linarith [hS.1]) this)
    intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    obtain ⟨hl,hr⟩ := hS.2 n hn
    unfold f
    push_cast
    rw [mul_left_comm (2:ℝ) ((2:ℝ)^x)]
    constructor <;> gcongr
  have hs' := hs _ _ hbox a'
  have hEq : packet B (S.image f) a' 0 = packet B S a x := by
    funext i
    unfold packet
    rw [sum_image hinj]
    simp only [a',f,Nat.mul_div_cancel_left _ hp,pow_zero,one_mul]
  have hN : coeffSq (S.image f) a' = coeffSq S a := by
    unfold coeffSq
    rw [sum_image hinj]
    simp only [a',f,Nat.mul_div_cancel_left _ hp]
  rwa [hEq,hN] at hs'

def massBound (D T P X : ℝ) (S : Finset ℕ) (a : ℕ → ℂ) : ℝ :=
  D * (T^2 + max P X / P) * coeffSq S a

theorem massBound_nonneg {D T P X : ℝ} (hD : 0 ≤ D) (hP : 0 < P)
    (S : Finset ℕ) (a : ℕ → ℂ) : 0 ≤ massBound D T P X S a := by
  unfold massBound
  have := coeffSq_nonneg S a
  positivity

theorem ray_sieve {B : Ω → ℕ → ℂ} {t : Ω → ℝ} {D T P X : ℝ}
    (hB : onRay B t) (hs : spectralSieve μ B D T P X) (hD : 0 ≤ D) (hP : 0 < P)
    {S : Finset ℕ} (hS : freqBox S X) (ho : ∀ n ∈ S, Odd n) (a : ℕ → ℂ)
    (x : ℕ) (hx : (2:ℝ)^x * X ≤ max P X) :
    Integrable (fun i => (|‖packet B S a 0 i‖| * |heckePrimePower (t i) x|)^2) μ ∧
    (∫ i, (|‖packet B S a 0 i‖| * |heckePrimePower (t i) x|)^2 ∂μ) ≤ massBound D T P X S a := by
  obtain ⟨hi,hj⟩ := packet_image_sieve hs hS a x
  simp_rw [← packet_shift hB ho]
  refine ⟨(memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi, (hj hx).trans ?_⟩
  unfold massBound
  have := coeffSq_nonneg S a
  gcongr

 

 
theorem block_bound {B B' : Ω → ℕ → ℂ} {t s : Ω → ℝ} {D T X Y P F ρ C θ : ℝ}
    (hB : onRay B t) (hB' : onRay B' t)
    (hL : spectralSieve μ B D T P X) (hR : spectralSieve μ B' D T P Y)
    (hD : 0 ≤ D) (hP : 0 < P) (hr : 0 < ρ) (hF : P^2 ≤ F) (hθ : 0 ≤ θ)
    {m : ℕ} (hmX : max P X < 2^m * X) (hmY : max P Y < 2^m * Y)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ θ) (ht : ∀ i, |t i| ≤ (2:ℝ)^θ + ((2:ℝ)^θ)⁻¹)
    {S S' : Finset ℕ} (hS : freqBox S X) (ho : ∀ n ∈ S, Odd n)
    (hS' : freqBox S' Y) (ho' : ∀ n ∈ S', Odd n)
    (a b : ℕ → ℂ) (k u v : ℕ) (hf : 2^(u+(k+v)) * X * Y ≤ F)
    (K : Ω → ℂ) (hK : AEStronglyMeasurable K μ) {W : ℝ} (hW : 0 ≤ W)
    (hb : ∀ᵐ i ∂μ, ‖K i‖ ≤ W * (max 1 (bessel F P C ρ))^(s i)) :
    Integrable (paired B B' S S' a b k u v K) μ ∧
    (∫ i, ‖paired B B' S S' a b k u v K i‖ ∂μ) ≤ W * bilateralCost P F ρ C θ k u v *
      (Real.sqrt (m * massBound D T P X S a) * Real.sqrt (m * massBound D T P Y S' b)) := by
  have h1 := (packet_image_sieve hL hS a u).1.aestronglyMeasurable
  have h2 := (packet_image_sieve hR hS' b (k+v)).1.aestronglyMeasurable
  refine measured_bilateral (C := C) (by linarith [hS.1]) (by linarith [hS'.1])
    hP hr hF hθ hmX hmY t s (fun i => ‖packet B S a 0 i‖) (fun i => ‖packet B' S' b 0 i‖)
    hs (fun i => of_real_eigenvalue hθ (ht i))
    (massBound_nonneg hD hP S a) (massBound_nonneg hD hP S' b)
    (ray_sieve hB hL hD hP hS ho a) (ray_sieve hB' hR hD hP hS' ho' b)
    k u v hf _ (hK.mul (h1.mul (continuous_star.comp_aestronglyMeasurable h2))) hW ?_
  filter_upwards [hb] with i hiB
  simp only [Pi.mul_apply,norm_mul,norm_star]
  refine (mul_le_mul_of_nonneg_right hiB (by positivity)).trans_eq ?_
  rw [packet_shift hB ho,packet_shift hB' ho', abs_mul]
  ring

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal
end

/- Source module R5SpecModular

-/
section
open MeasureTheory Set Filter Matrix
open scoped ENNReal Pointwise MatrixGroups Function UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

 
 
abbrev ModularPermGroup := (MulAction.toPermHom (SL(2, ℤ)) ℍ).range

def modularPerm (g : SL(2, ℤ)) : ModularPermGroup :=
  ⟨MulAction.toPermHom _ _ g, ⟨g, rfl⟩⟩

def modularPermHom : SL(2, ℤ) →* ModularPermGroup where
  toFun := modularPerm
  map_one' := Subtype.ext (map_one (MulAction.toPermHom (SL(2, ℤ)) ℍ))
  map_mul' a b := Subtype.ext (map_mul (MulAction.toPermHom (SL(2, ℤ)) ℍ) a b)

theorem modularPerm_surjective : Function.Surjective modularPerm := by
  intro g
  obtain ⟨a, ha⟩ := g.property
  exact ⟨a, Subtype.ext ha⟩

instance : Countable ModularPermGroup := by
  let hMatrix : Countable (Matrix (Fin 2) (Fin 2) ℤ) := by
    change Countable (Fin 2 → Fin 2 → ℤ)
    infer_instance
  let hSL : Countable (SL(2, ℤ)) := Subtype.val_injective.countable
  exact modularPerm_surjective.countable

theorem modularPerm_smul (g : SL(2, ℤ)) (z : ℍ) : modularPerm g • z = g • z := rfl

instance : ContinuousConstSMul ModularPermGroup ℍ where
  continuous_const_smul g := by
    obtain ⟨a, rfl⟩ := modularPerm_surjective g
    simp only [modularPerm_smul, ModularGroup.sl_moeb]
    exact continuous_const_smul (a : GL (Fin 2) ℝ)

@[simp] theorem modularPerm_zpow (g : SL(2, ℤ)) (j : ℤ) : modularPerm g ^ j = modularPerm (g ^ j) :=
  (map_zpow modularPermHom g j).symm

instance : MeasurableConstSMul ModularPermGroup ℍ where
  measurable_const_smul g := by
    obtain ⟨a, rfl⟩ := modularPerm_surjective g
    exact (measurable_const_smul (a : GL (Fin 2) ℝ))

instance : SMulInvariantMeasure ModularPermGroup ℍ volume where
  measure_preimage_smul g := by
    obtain ⟨a, rfl⟩ := modularPerm_surjective g
    intro s hs
    exact SMulInvariantMeasure.measure_preimage_smul (a : GL (Fin 2) ℝ) hs

theorem modular_lintegral_smul_set (g : ModularPermGroup) (S : Set ℍ) (F : ℍ → ℝ≥0∞) :
    (∫⁻ z in g • S, F z) = ∫⁻ z in S, F (g • z) := by
  have hE : MeasurableEmbedding (fun z : ℍ => g • z) := (MeasurableEquiv.smul g).measurableEmbedding
  have hMP : MeasurePreserving (fun z : ℍ => g • z) (volume.restrict S)
      ((volume : Measure ℍ).restrict (g • S)) :=
    (measurePreserving_smul g volume).restrict_image_emb hE S
  rw [← hMP.map_eq, hE.lintegral_map]

private theorem volume_vertical_line (a : ℝ) : volume {z : ℂ | z.re = a} = 0 := by
  let e := Complex.measurableEquivRealProd
  have h := Complex.volume_preserving_equiv_real_prod
  have hS : MeasurableSet (({a} : Set ℝ) ×ˢ (univ : Set ℝ)) := (measurableSet_singleton _).prod MeasurableSet.univ
  rw [show {z : ℂ | z.re = a} = e ⁻¹' (({a} : Set ℝ) ×ˢ (univ : Set ℝ)) by ext; simp [e],
    h.measure_preimage hS.nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  simp

theorem volume_upperHalfPlane_vertical_line (a : ℝ) :
    (volume : Measure ℍ) {z | z.re = a} = 0 := by
  rw [UpperHalfPlane.volume_eq_lintegral]
  apply setLIntegral_measure_zero
  refine measure_mono_null ?_ (volume_vertical_line a)
  rintro _ ⟨z, hz, rfl⟩
  exact hz

private theorem volume_unit_circle : volume (Metric.sphere (0 : ℂ) 1) = 0 := by
  have hball : volume (Metric.ball (0 : ℂ) 1) ≠ ∞ :=
    ne_top_of_le_ne_top ((isCompact_closedBall (0 : ℂ) 1).measure_ne_top) (measure_mono Metric.ball_subset_closedBall)
  rw [← Metric.closedBall_sdiff_ball,
    measure_sdiff Metric.ball_subset_closedBall Metric.isOpen_ball.measurableSet.nullMeasurableSet hball,
    Complex.volume_closedBall, Complex.volume_ball, tsub_self]

private theorem volume_modular_boundary : (volume : Measure ℍ) (ModularGroup.fd \ ModularGroup.fdo) = 0 := by
  rw [UpperHalfPlane.volume_eq_lintegral]
  apply setLIntegral_measure_zero
  let B := Metric.sphere (0 : ℂ) 1 ∪ ({z : ℂ | z.re = 1 / 2} ∪ {z : ℂ | z.re = -(1 / 2)})
  have hB : volume B = 0 := measure_union_null volume_unit_circle
    (measure_union_null (volume_vertical_line _) (volume_vertical_line _))
  apply measure_mono_null _ hB
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨⟨h₁, h₂⟩, hnot⟩ := hz
  by_cases h : 1 < Complex.normSq (z : ℂ)
  · have hs : ¬ |z.re| < 1 / 2 := fun h' => hnot ⟨h, h'⟩
    have heq : |z.re| = 1 / 2 := le_antisymm h₂ (le_of_not_gt hs)
    exact Or.inr ((eq_or_eq_neg_of_abs_eq heq))
  · have heq : Complex.normSq (z : ℂ) = 1 := le_antisymm (le_of_not_gt h) h₁
    have hn : ‖(z : ℂ)‖ = 1 := by
      rw [Complex.normSq_eq_norm_sq] at heq
      nlinarith [norm_nonneg (z : ℂ)]
    exact Or.inl (by simpa only [Metric.mem_sphere, dist_zero_right] using hn)

 
 
theorem modular_isFundamentalDomain : IsFundamentalDomain ModularPermGroup ModularGroup.fdo volume := by
  refine ⟨ModularGroup.isOpen_fdo.measurableSet.nullMeasurableSet, ?_, ?_⟩
  · have hnull (a : ModularPermGroup) : ∀ᵐ z ∂(volume : Measure ℍ),
        a • z ∉ ModularGroup.fd \ ModularGroup.fdo := by
      have hm := measurePreserving_smul a (volume : Measure ℍ)
      have hS := ModularGroup.isClosed_fd.measurableSet.diff ModularGroup.isOpen_fdo.measurableSet
      apply ae_iff.mpr
      simpa only [not_not, preimage] using (hm.measure_preimage hS.nullMeasurableSet).trans volume_modular_boundary
    filter_upwards [ae_all_iff.mpr hnull] with z hz
    obtain ⟨a, ha⟩ := ModularGroup.exists_smul_mem_fd z
    refine ⟨modularPerm a, ?_⟩
    exact not_not.mp (fun h => hz (modularPerm a) ⟨ha, h⟩)
  · intro a b hab
    change (volume : Measure ℍ) (a • ModularGroup.fdo ∩ b • ModularGroup.fdo) = 0
    suffices h : a • ModularGroup.fdo ∩ b • ModularGroup.fdo = ∅ by rw [h, measure_empty]
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨⟨z, hz, hzx⟩, ⟨w, hw, hwx⟩⟩
    change a • z = x at hzx
    change b • w = x at hwx
    have heq : (b⁻¹ * a) • z = w := by rw [mul_smul, hzx, ← hwx, inv_smul_smul]
    obtain ⟨g, hg⟩ := modularPerm_surjective (b⁻¹ * a)
    have hgz : g • z ∈ ModularGroup.fdo := by rw [← modularPerm_smul, hg, heq]; exact hw
    have hinv : modularPerm g = 1 := by
      apply Subtype.ext
      apply Equiv.ext
      intro t
      change g • t = t
      rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo hz hgz with h | h
      · rw [h, one_smul]
      · rw [h, ModularGroup.SL_neg_smul, one_smul]
    apply hab
    calc
      a = b * (b⁻¹ * a) := by group
      _ = b := by rw [← hg, hinv, mul_one]

theorem modularPerm_eq_iff (a b : SL(2, ℤ)) : modularPerm a = modularPerm b ↔ a = b ∨ a = -b := by
  constructor
  · intro h
    let z : ℍ := ⟨⟨0, 2⟩, by norm_num⟩
    have hz : z ∈ ModularGroup.fdo := by norm_num [ModularGroup.fdo, Complex.normSq_apply, z]
    have hfix : (b⁻¹ * a) • z = z := by
      have heq : modularPerm (b⁻¹ * a) = 1 := by
        change modularPermHom (b⁻¹ * a) = 1
        rw [map_mul, map_inv, show modularPermHom a = modularPermHom b from h, inv_mul_cancel]
      simpa only [modularPerm_smul, one_smul] using congrArg (fun g : ModularPermGroup => g • z) heq
    have hcases := ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo hz (hfix ▸ hz)
    rcases hcases with hh | hh
    · left
      simpa [mul_assoc] using congrArg (fun t => b * t) hh
    · right
      simpa [mul_assoc] using congrArg (fun t => b * t) hh
  · rintro (h | h)
    · rw [h]
    · rw [h]
      apply Subtype.ext
      apply Equiv.ext
      intro z
      exact ModularGroup.SL_neg_smul b z
variable {G X I : Type*} [Group G] [Countable G] [MeasurableSpace X]
  [MulAction G X] [MeasurableConstSMul G X] [Countable I]
  {μ : Measure X} [SMulInvariantMeasure G X μ]

def rightCosetRep (L : Subgroup G) (q : Quotient (QuotientGroup.rightRel L)) : G := q.out

omit [Countable G] in
theorem rightCosetRep_bijective (L : Subgroup G) :
    Function.Bijective (fun hi : L × Quotient (QuotientGroup.rightRel L) => (↑hi.1 : G) * rightCosetRep L hi.2) := by
  let Q := QuotientGroup.rightRel L
  have hclass (h : L) (i : Quotient Q) : Quotient.mk Q ((h : G) * rightCosetRep L i) = i := by
    have hq : Quotient.mk Q (rightCosetRep L i) = Quotient.mk Q ((h : G) * rightCosetRep L i) := by
      apply Quotient.sound
      change (QuotientGroup.rightRel L) (rightCosetRep L i) ((h : G) * rightCosetRep L i)
      rw [QuotientGroup.rightRel_apply, mul_assoc, mul_inv_cancel, mul_one]
      exact h.property
    exact hq.symm.trans (Quotient.out_eq i)
  constructor
  · rintro ⟨h, i⟩ ⟨k, j⟩ hEq
    change (h : G) * rightCosetRep L i = (k : G) * rightCosetRep L j at hEq
    have hij : i = j := (hclass h i).symm.trans ((congrArg (Quotient.mk Q) hEq).trans (hclass k j))
    subst j
    exact Prod.ext (Subtype.ext (mul_right_cancel hEq)) rfl
  · intro g
    let i : Quotient Q := Quotient.mk Q g
    have hi : g * (rightCosetRep L i)⁻¹ ∈ L :=
      QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq i))
    refine ⟨(⟨g * (rightCosetRep L i)⁻¹, hi⟩, i), ?_⟩
    change g * (rightCosetRep L i)⁻¹ * rightCosetRep L i = g
    simp [mul_assoc]

omit [Countable G] [MeasurableConstSMul G X] [Countable I] [SMulInvariantMeasure G X μ] in
private theorem aedisjoint_coset_tiles {D : Set X} (hD : IsFundamentalDomain G D μ)
    (L : Subgroup G) (r : I → G) (hr : Function.Injective (fun hi : L × I => (↑hi.1 : G) * r hi.2)) :
    Pairwise (AEDisjoint μ on fun i => r i • D) := by
  intro i j hij
  apply hD.aedisjoint
  intro h
  apply hij
  have hpair : ((1 : L), i) = (1, j) := hr (by simpa using h)
  exact congrArg Prod.snd hpair

omit [Countable G] in
 
 
theorem coset_tiles_isFundamentalDomain {D : Set X} (hD : IsFundamentalDomain G D μ)
    (L : Subgroup G) (r : I → G) (hr : Function.Bijective (fun hi : L × I => (↑hi.1 : G) * r hi.2)) :
    IsFundamentalDomain L (⋃ i, r i • D) μ := by
  classical
  refine ⟨NullMeasurableSet.iUnion (fun i => hD.nullMeasurableSet_smul (r i)), ?_, ?_⟩
  · filter_upwards [hD.ae_covers] with x hx
    obtain ⟨g, hg⟩ := hx
    obtain ⟨⟨h, i⟩, hri⟩ := hr.surjective g⁻¹
    change (h : G) * r i = g⁻¹ at hri
    refine ⟨h⁻¹, mem_iUnion.mpr ⟨i, ?_⟩⟩
    refine ⟨g • x, hg, ?_⟩
    change r i • (g • x) = (↑h : G)⁻¹ • x
    rw [← mul_smul]
    have heq : r i * g = (↑h : G)⁻¹ := by
      calc
        _ = (↑h : G)⁻¹ * (((h : G) * r i) * g) := by simp [mul_assoc]
        _ = _ := by rw [hri, inv_mul_cancel, mul_one]
    rw [heq]
  · intro h k hhk
    have hTile (a : L) : a • (⋃ i, r i • D) = ⋃ i, ((a : G) * r i) • D := by
      change (a : G) • (⋃ i, r i • D) = _
      simp only [Set.smul_set_iUnion, mul_smul]
    simp only [Function.onFun, hTile]
    rw [AEDisjoint, Set.iUnion_inter, measure_iUnion_null_iff]
    intro i
    rw [Set.inter_iUnion, measure_iUnion_null_iff]
    intro j
    apply AEDisjoint.eq (hD.aedisjoint _)
    intro hEq
    have hPair : (h, i) = (k, j) := hr.injective hEq
    exact hhk (congrArg Prod.fst hPair)

abbrev Gamma0Perm (N : ℕ) : Subgroup ModularPermGroup := (CongruenceSubgroup.Gamma0 N).map modularPermHom

def gamma0FundamentalDomain (N : ℕ) : Set ℍ := ⋃ i, rightCosetRep (Gamma0Perm N) i • ModularGroup.fdo

theorem gamma0_isFundamentalDomain (N : ℕ) : IsFundamentalDomain (Gamma0Perm N) (gamma0FundamentalDomain N) volume :=
  coset_tiles_isFundamentalDomain modular_isFundamentalDomain _ _ (rightCosetRep_bijective _)

def gamma0Translation (N : ℕ) : Gamma0Perm N :=
  ⟨modularPerm ModularGroup.T, ⟨ModularGroup.T,
    CongruenceSubgroup.Gamma0_mem.mpr (by simp [ModularGroup.T]), rfl⟩⟩

abbrev gamma0Infinity (N : ℕ) : Subgroup (Gamma0Perm N) := Subgroup.zpowers (gamma0Translation N)

def gamma0PermHom (N : ℕ) : CongruenceSubgroup.Gamma0 N →* Gamma0Perm N where
  toFun g := ⟨modularPermHom g.val, g.val, g.property, rfl⟩
  map_one' := Subtype.ext (map_one modularPermHom)
  map_mul' a b := Subtype.ext (map_mul modularPermHom a.val b.val)

theorem gamma0PermHom_surjective (N : ℕ) : Function.Surjective (gamma0PermHom N) := by
  intro g
  obtain ⟨a, ha, h⟩ := g.property
  exact ⟨⟨a, ha⟩, Subtype.ext h⟩

theorem gamma0Infinity_mem_iff_lower_left_zero (N : ℕ) (g : CongruenceSubgroup.Gamma0 N) :
    gamma0PermHom N g ∈ gamma0Infinity N ↔ g.val 1 0 = 0 := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp h
    have hh := congrArg (fun k : Gamma0Perm N => k.val) hj.symm
    change modularPerm g.val = (modularPerm ModularGroup.T) ^ j at hh
    rw [modularPerm_zpow, modularPerm_eq_iff] at hh
    rcases hh with hg | hg
    · rw [hg, ModularGroup.coe_T_zpow]
      rfl
    · rw [hg]
      change -((ModularGroup.T ^ j : SL(2, ℤ)) 1 0) = 0
      rw [ModularGroup.coe_T_zpow]
      simp
  · intro hc
    obtain ⟨j, hj⟩ := ModularGroup.exists_eq_T_zpow_of_c_eq_zero hc
    apply Subgroup.mem_zpowers_iff.mpr
    refine ⟨j, Subtype.ext ?_⟩
    change (modularPerm ModularGroup.T) ^ j = modularPerm g.val
    rw [modularPerm_zpow]
    apply Subtype.ext
    apply Equiv.ext
    intro z
    exact (hj z).symm

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R5SpecParam

-/
section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Pointwise UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

def horocyclePoint (x y : ℝ) (hy : 0 < y) : ℍ := ⟨⟨x, y⟩, hy⟩

def upperCoordinates (z : ℍ) : ℝ × ℝ := (z.re, z.im)

def upperFromCoordinates (p : ℝ × ℝ) : ℍ := UpperHalfPlane.ofComplex ⟨p.1, p.2⟩

@[simp] theorem upperFromCoordinates_upperCoordinates (z : ℍ) :
    upperFromCoordinates (upperCoordinates z) = z := UpperHalfPlane.ofComplex_apply z

private theorem measurableEmbedding_upperCoordinates : MeasurableEmbedding upperCoordinates :=
  Complex.measurableEquivRealProd.measurableEmbedding.comp UpperHalfPlane.measurableEmbedding_coe

theorem measurable_upperFromCoordinates : Measurable upperFromCoordinates := by
  classical
  apply measurableEmbedding_upperCoordinates.measurable_comp_iff.mp
  let S : Set (ℝ × ℝ) := Prod.snd ⁻¹' Ioi (0 : ℝ)
  have hS : MeasurableSet S := measurable_snd measurableSet_Ioi
  have h : upperCoordinates ∘ upperFromCoordinates =
      S.piecewise id (fun _ => upperCoordinates (upperFromCoordinates (0, 0))) := by
    funext p
    by_cases hp : 0 < p.2
    · have hpS : p ∈ S := hp
      rw [Function.comp_apply, Set.piecewise_eq_of_mem S _ _ hpS, id_eq, upperFromCoordinates,
        UpperHalfPlane.ofComplex_apply_of_im_pos hp]
      rfl
    · have hpS : p ∉ S := hp
      rw [Function.comp_apply, Set.piecewise_eq_of_notMem S _ _ hpS]
      exact congrArg upperCoordinates
        (UpperHalfPlane.ofComplex_apply_eq_of_im_nonpos (not_lt.mp hp) (by norm_num : (⟨0, 0⟩ : ℂ).im ≤ 0))
  rw [h]
  exact measurable_id.piecewise hS measurable_const

private theorem areaCoordinateMap (S : Set ℍ) :
    MeasurePreserving upperCoordinates (((volume : Measure ℂ).comap UpperHalfPlane.coe).restrict S)
      ((volume : Measure (ℝ × ℝ)).restrict (upperCoordinates '' S)) := by
  have hco : MeasurePreserving UpperHalfPlane.coe ((volume : Measure ℂ).comap UpperHalfPlane.coe)
      ((volume : Measure ℂ).restrict (range UpperHalfPlane.coe)) :=
    ⟨UpperHalfPlane.measurable_coe, UpperHalfPlane.measurableEmbedding_coe.map_comap _⟩
  have h₁ := hco.restrict_image_emb UpperHalfPlane.measurableEmbedding_coe S
  rw [Measure.restrict_restrict' (UpperHalfPlane.measurableEmbedding_coe.measurableSet_range),
    inter_eq_self_of_subset_left (image_subset_range _ _)] at h₁
  have h₂ := Complex.volume_preserving_equiv_real_prod.restrict_image_emb
    Complex.measurableEquivRealProd.measurableEmbedding (UpperHalfPlane.coe '' S)
  have h := h₂.comp h₁
  rwa [image_image] at h

private def areaDensity (z : ℍ) : ℝ≥0 := (1 / NNReal.mk z.im z.im_pos.le) ^ 2

private theorem measurable_areaDensity : Measurable areaDensity := by
  unfold areaDensity
  have hm : Measurable (fun z : ℍ => (⟨z.im, z.im_pos.le⟩ : ℝ≥0)) :=
    UpperHalfPlane.continuous_im.measurable.subtype_mk
  fun_prop

theorem hyperbolic_setLIntegral_coordinates {S : Set ℍ} (hS : MeasurableSet S)
    (F : ℍ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z in S, F z) = ∫⁻ p in upperCoordinates '' S,
      ENNReal.ofReal ((p.2 ^ 2)⁻¹) * F (upperFromCoordinates p) := by
  rw [UpperHalfPlane.volume_def, restrict_withDensity hS]
  change (∫⁻ z, F z ∂(((volume : Measure ℂ).comap UpperHalfPlane.coe).restrict S).withDensity
      (fun z => (areaDensity z : ℝ≥0∞))) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ measurable_areaDensity.coe_nnreal_ennreal hF,
    ← (areaCoordinateMap S).map_eq, measurableEmbedding_upperCoordinates.lintegral_map]
  apply lintegral_congr
  intro z
  rw [upperFromCoordinates_upperCoordinates]
  change (areaDensity z : ℝ≥0∞) * F z = ENNReal.ofReal (z.im ^ 2)⁻¹ * F z
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 2
  simp [areaDensity, one_div, inv_pow]

theorem continuous_horocycle {y : ℝ} (hy : 0 < y) :
    Continuous (fun x : ℝ => upperFromCoordinates (x, y)) := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  have h (x : ℝ) : (upperFromCoordinates (x, y) : ℂ) = ⟨x, y⟩ := by
    simp [upperFromCoordinates, UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨x, y⟩) hy]
  simp_rw [Function.comp_def, h]
  exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R5SpecFourier

-/
section
open Complex Filter Function MeasureTheory Set UpperHalfPlane
open scoped ComplexConjugate ENNReal InnerProductSpace MatrixGroups ModularForm
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

abbrev PeterssonCuspSpace (N k : ℕ) :=
  CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) (k : ℤ)

def peterssonCoefficientWeight (k m : ℕ) : ℝ :=
  (1 / (4 * Real.pi * m)) ^ ((k : ℝ) - 1) * Real.Gamma ((k : ℝ) - 1)

  
def peterssonInfinityCoefficient {N k : ℕ} (f : PeterssonCuspSpace N k) (m : ℕ) : ℂ :=
  (UpperHalfPlane.qExpansion 1 (f : ℍ → ℂ)).coeff m

def cuspPhase (m : ℤ) (x : ℝ) : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) * (x : ℂ))

theorem integral_cuspPhase (m : ℤ) :
    (∫ x in Ico (0 : ℝ) 1, cuspPhase m x) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · simp [hm, cuspPhase, measureReal_def]
  · let A : ℂ := 2 * ↑Real.pi * Complex.I * (m : ℂ)
    have hA : A ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero)
        (by exact_mod_cast hm)
    rw [ite_eq_right hm, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    change (∫ x in (0 : ℝ)..1, Complex.exp (A * (x : ℂ))) = 0
    have hexp : Complex.exp A = 1 := by
      have h := Complex.exp_int_mul_two_pi_mul_I m
      convert h using 2
      dsimp only [A]
      ring
    rw [integral_exp_mul_complex hA]
    simp [hexp]

theorem one_mem_strictPeriods_Gamma0_map (N : ℕ) :
    (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
  simp [CongruenceSubgroup.strictPeriods_Gamma0]

private abbrev peterssonIntervalMeasure : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)

private theorem memLp_peterssonInterval_of_continuous {F : ℝ → ℂ} (hF : Continuous F) :
    MemLp F 2 peterssonIntervalMeasure := by
  apply (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mpr
  exact ((hF.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self

private theorem continuous_peterssonPhase (n : ℤ) : Continuous (cuspPhase n) := by
  unfold cuspPhase
  fun_prop

private def peterssonPhaseLp (n : ℤ) : Lp ℂ 2 peterssonIntervalMeasure :=
  (memLp_peterssonInterval_of_continuous (continuous_peterssonPhase n)).toLp (cuspPhase n)

private theorem peterssonPhase_conj (n : ℤ) (x : ℝ) : conj (cuspPhase n x) = cuspPhase (-n) x := by
  rw [cuspPhase, cuspPhase, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast, Int.cast_neg]
  ring

private theorem peterssonPhase_mul_neg (m n : ℤ) (x : ℝ) :
    cuspPhase m x * cuspPhase (-n) x = cuspPhase (m - n) x := by
  simp only [cuspPhase, ← Complex.exp_add, Int.cast_sub, Int.cast_neg]
  congr 1
  ring

private theorem peterssonPhase_inner (m : ℤ) {F : ℝ → ℂ} (hF : MemLp F 2 peterssonIntervalMeasure) :
    ⟪peterssonPhaseLp m, hF.toLp F⟫_ℂ =
      ∫ x in Ico (0 : ℝ) 1, F x * cuspPhase (-m) x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(memLp_peterssonInterval_of_continuous (continuous_peterssonPhase m)).coeFn_toLp,
    hF.coeFn_toLp] with x h₁ h₂
  rw [RCLike.inner_apply]
  change (hF.toLp F) x * conj
    ((memLp_peterssonInterval_of_continuous (continuous_peterssonPhase m)).toLp (cuspPhase m) x) = _
  rw [h₁, h₂, peterssonPhase_conj]

private theorem peterssonPhase_orthonormal : Orthonormal ℂ peterssonPhaseLp := by
  classical
  rw [orthonormal_iff_ite]
  intro m n
  change ⟪peterssonPhaseLp m,
    (memLp_peterssonInterval_of_continuous (continuous_peterssonPhase n)).toLp (cuspPhase n)⟫_ℂ = _
  rw [peterssonPhase_inner m (memLp_peterssonInterval_of_continuous (continuous_peterssonPhase n))]
  rw [show (fun x => cuspPhase n x * cuspPhase (-m) x) = cuspPhase (n - m) from
    funext (peterssonPhase_mul_neg n m), integral_cuspPhase]
  simp only [sub_eq_zero, eq_comm (a := n) (b := m)]

  
theorem petersson_interval_fourier_bessel {F : ℝ → ℂ} (hF : Continuous F) (S : Finset ℤ) :
    (∑ m ∈ S, ‖∫ x in Ico (0 : ℝ) 1, F x * cuspPhase (-m) x‖ ^ 2) ≤
      ∫ x in Ico (0 : ℝ) 1, ‖F x‖ ^ 2 := by
  let hF' := memLp_peterssonInterval_of_continuous hF
  let v := hF'.toLp F
  have hNorm : ‖v‖ ^ 2 = ∫ x in Ico (0 : ℝ) 1, ‖F x‖ ^ 2 := by
    have hInn : ⟪v, v⟫_ℂ = ((∫ x in Ico (0 : ℝ) 1, ‖F x‖ ^ 2 : ℝ) : ℂ) := by
      rw [L2.inner_def]
      change (∫ x, ⟪v x, v x⟫_ℂ ∂peterssonIntervalMeasure) =
        ((∫ x, ‖F x‖ ^ 2 ∂peterssonIntervalMeasure : ℝ) : ℂ)
      rw [← integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards [hF'.coeFn_toLp] with x hx
      dsimp only [v]
      rw [hx, inner_self_eq_norm_sq_to_K]
      rw [Complex.ofReal_pow]
      rfl
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) v).trans (congrArg Complex.re hInn)
  have h := peterssonPhase_orthonormal.sum_inner_products_le v (s := S)
  simp_rw [v, peterssonPhase_inner _ hF'] at h
  exact h.trans_eq hNorm

private theorem peterssonQParam_inverse_pow (m : ℕ) (x y : ℝ) :
    (1 / Periodic.qParam 1 ((x : ℂ) + (y : ℂ) * Complex.I) ^ m) =
      (Real.exp (2 * Real.pi * (m : ℝ) * y) : ℂ) * cuspPhase (-(m : ℤ)) x := by
  rw [Periodic.qParam, Complex.ofReal_one, div_one, cuspPhase, Complex.ofReal_exp, ← Complex.exp_add, one_div,
    ← Complex.exp_nat_mul, ← Complex.exp_neg]
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

set_option maxHeartbeats 1000000 in
 
 
theorem peterssonInfinityCoefficient_eq_integral {N k : ℕ} [NeZero N] (f : PeterssonCuspSpace N k)
    (m : ℕ) {y : ℝ} (hy : 0 < y) :
    peterssonInfinityCoefficient f m = (Real.exp (2 * Real.pi * (m : ℝ) * y) : ℂ) *
      ∫ x in Ico (0 : ℝ) 1, f (horocyclePoint x y hy) * cuspPhase (-(m : ℤ)) x := by
  have hPer := SlashInvariantFormClass.periodic_comp_ofComplex f (one_mem_strictPeriods_Gamma0_map N)
  have h := UpperHalfPlane.qExpansion_coeff_eq_intervalIntegral zero_lt_one hPer
    (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) m hy
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc,
    Complex.ofReal_one, one_div_one, one_mul] at h
  rw [peterssonInfinityCoefficient, h, ← integral_const_mul]
  apply integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hX : (⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa [Complex.mul_im] using hy⟩ : ℍ) = horocyclePoint x y hy := by
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp [horocyclePoint, Complex.mul_im, Complex.mul_re]
  change 1 / Periodic.qParam 1 ((x : ℂ) + (y : ℂ) * Complex.I) ^ m *
    f ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa [Complex.mul_im] using hy⟩ = _
  rw [peterssonQParam_inverse_pow, hX]
  ring

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R5SpecPacking

-/
section
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson

open Complex

noncomputable section

private theorem abs_slope_difference_mul (a b c d : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) :
    |b / a - d / c| * |a * c| = |b * c - a * d| := by
  rw [← abs_mul]
  congr 1
  field_simp [ha, hc]

private theorem abs_slope_difference_lower {a b c d R D : ℝ} (ha : a ≠ 0) (hc : c ≠ 0)
    (haR : |a| ≤ R) (hcR : |c| ≤ R) (hR : 0 < R)
    (hDet : D ≤ |b * c - a * d|) :
    D / R ^ 2 ≤ |b / a - d / c| := by
  apply (div_le_iff₀ (sq_pos_of_pos hR)).mpr
  refine hDet.trans ?_
  rw [← abs_slope_difference_mul a b c d ha hc, abs_mul, pow_two]
  exact mul_le_mul_of_nonneg_left (mul_le_mul haR hcR (abs_nonneg _) hR.le) (abs_nonneg _)

private theorem neg_one_le_slope (a b : ℝ) (ha : a ≠ 0) (hab : |b| ≤ |a|) :
    -1 ≤ b / a ∧ b / a ≤ 1 := by
  apply abs_le.mp
  rw [abs_div]
  exact (div_le_one (abs_pos.mpr ha)).mpr hab

 
 
theorem finite_of_abs_complex_det_separated {ι : Type*} (w : ι → ℂ) {R D : ℝ}
    (hR : 0 < R) (hD : 0 < D) (hNZ : ∀ i, w i ≠ 0) (hW : ∀ i, ‖w i‖ ≤ R)
    (hDet : ∀ i j, i ≠ j → D ≤ |(w i).re * (w j).im - (w j).re * (w i).im|) :
    Finite ι ∧ (Nat.card ι : ℝ) ≤ 2 + 4 * (R ^ 2 / D) := by
  classical
  let δ := D / R ^ 2
  let K := ⌊2 / δ⌋₊ + 1
  have hδ : 0 < δ := div_pos hD (sq_pos_of_pos hR)
  let hside (i : ι) : Prop := |(w i).im| ≤ |(w i).re|
  let u (i : ι) : ℝ := if hside i then (w i).im / (w i).re else (w i).re / (w i).im
  have hRe (i : ι) (hi : hside i) : (w i).re ≠ 0 := by
    intro h
    have hz : |(w i).im| ≤ 0 := by simpa only [hside, h, abs_zero] using hi
    exact hNZ i (Complex.ext h (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _))))
  have hIm (i : ι) (hi : ¬ hside i) : (w i).im ≠ 0 := by
    intro h
    exact hi (by simp only [hside, h, abs_zero, abs_nonneg])
  have hu (i : ι) : -1 ≤ u i ∧ u i ≤ 1 := by
    by_cases hi : hside i
    · simpa only [u, ite_eq_left hi] using neg_one_le_slope _ _ (hRe i hi) hi
    · simpa only [u, ite_eq_right hi] using neg_one_le_slope _ _ (hIm i hi) (le_of_lt (lt_of_not_ge hi))
  have hGap (i j : ι) (hij : i ≠ j) (hS : hside i ↔ hside j) : δ ≤ |u i - u j| := by
    by_cases hi : hside i
    · have hj := hS.mp hi
      have h := abs_slope_difference_lower (hRe i hi) (hRe j hj)
        ((Complex.abs_re_le_norm _).trans (hW i)) ((Complex.abs_re_le_norm _).trans (hW j)) hR
        (show D ≤ |(w i).im * (w j).re - (w i).re * (w j).im| by
          have h := hDet i j hij
          rwa [show (w i).im * (w j).re - (w i).re * (w j).im =
            -((w i).re * (w j).im - (w j).re * (w i).im) by ring, abs_neg])
      simpa only [u, δ, ite_eq_left hi, ite_eq_left hj] using h
    · have hj := fun h => hi (hS.mpr h)
      have h := abs_slope_difference_lower (hIm i hi) (hIm j hj)
        ((Complex.abs_im_le_norm _).trans (hW i)) ((Complex.abs_im_le_norm _).trans (hW j)) hR
        (show D ≤ |(w i).re * (w j).im - (w i).im * (w j).re| by
          simpa only [mul_comm (w i).im (w j).re] using hDet i j hij)
      simpa only [u, δ, ite_eq_right hi, ite_eq_right hj] using h
  let V (i : ι) : ℝ := (u i + 1) / δ
  have hV (i : ι) : 0 ≤ V i := div_nonneg (by linarith [(hu i).1]) hδ.le
  have hVU (i : ι) : V i ≤ 2 / δ := div_le_div_of_nonneg_right (by linarith [(hu i).2]) hδ.le
  let bin (i : ι) : Fin K :=
    ⟨⌊V i⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (hVU i))⟩
  let label (i : ι) : Bool × Fin K := (decide (hside i), bin i)
  have hInj : Function.Injective label := by
    intro i j hij
    have hside_eq : decide (hside i) = decide (hside j) := congrArg Prod.fst hij
    have hS : hside i ↔ hside j := by
      constructor
      · intro hi
        rw [decide_eq_true hi] at hside_eq
        exact of_decide_eq_true hside_eq.symm
      · intro hj
        rw [decide_eq_true hj] at hside_eq
        exact of_decide_eq_true hside_eq
    have hFloor : ⌊V i⌋₊ = ⌊V j⌋₊ := congrArg (fun t : Bool × Fin K => t.2.val) hij
    have hi₀ := Nat.floor_le (hV i)
    have hj₀ := Nat.floor_le (hV j)
    have hi₁ := Nat.lt_floor_add_one (V i)
    have hj₁ := Nat.lt_floor_add_one (V j)
    rw [hFloor] at hi₀ hi₁
    have h1 : (V i - V j) < 1 := by linarith
    have h2 : (V j - V i) < 1 := by linarith
    have hUpper : u i - u j < δ := by
      dsimp only [V] at h1
      rw [← sub_div, div_lt_iff₀ hδ] at h1
      linarith
    have hLower : u j - u i < δ := by
      dsimp only [V] at h2
      rw [← sub_div, div_lt_iff₀ hδ] at h2
      linarith
    by_contra hn
    exact (not_le_of_gt (abs_sub_lt_iff.mpr ⟨hUpper, hLower⟩)) (hGap i j hn hS)
  let : Finite ι := Finite.of_injective label hInj
  refine ⟨inferInstance, ?_⟩
  have hCard : Nat.card ι ≤ 2 * K := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] using
      Nat.card_le_card_of_injective label hInj
  have hK : (K : ℝ) ≤ 2 / δ + 1 := by
    dsimp only [K]
    rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ 2 / δ by positivity)]
  have hRecip : 2 / δ = 2 * (R ^ 2 / D) := by unfold δ; rw [div_div_eq_mul_div]; ring
  calc
    _ ≤ 2 * (K : ℝ) := by exact_mod_cast hCard
    _ ≤ 2 * (2 / δ + 1) := mul_le_mul_of_nonneg_left hK zero_le_two
    _ = _ := by rw [hRecip]; ring

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R5SpecOverlap

-/
section
open Complex Matrix Set UpperHalfPlane MeasureTheory
open scoped MatrixGroups ENNReal
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

theorem modular_denominator (g : SL(2, ℤ)) (z : ℍ) :
    UpperHalfPlane.denom (g : GL (Fin 2) ℝ) z = (g 1 0 : ℂ) * z + (g 1 1 : ℂ) := by
  simp [UpperHalfPlane.denom, SpecialLinearGroup.toGL]

def latticeDenominator (z : ℍ) (p : ℤ × ℤ) : ℂ := (p.1 : ℂ) * z + p.2

  
def peterssonHighStrip (h : ℝ) : Set ℍ :=
  {z | z.re ∈ Ico 0 1 ∧ h ≤ z.im}

private theorem petersson_strip_eq_of_translation {N : ℕ} {z : ℍ} {g g' : Gamma0Perm N}
    (hg : (g • z).re ∈ Ico (0 : ℝ) 1) (hg' : (g' • z).re ∈ Ico (0 : ℝ) 1)
    (hRel : g' * g⁻¹ ∈ gamma0Infinity N) : g = g' := by
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hRel
  have hj' : modularPerm ModularGroup.T ^ j = ((g' * g⁻¹ : Gamma0Perm N) : ModularPermGroup) :=
    congrArg Subtype.val hj
  have hAct : ((ModularGroup.T ^ j : SL(2, ℤ)) • (g • z)) = g' • z := by
    rw [← modularPerm_smul, ← modularPerm_zpow, hj']
    change ((g' * g⁻¹ : Gamma0Perm N) • (g • z)) = _
    rw [← mul_smul, inv_mul_cancel_right]
  have hRe := congrArg UpperHalfPlane.re hAct
  rw [ModularGroup.re_T_zpow_smul] at hRe
  have hj₁ : (-1 : ℤ) < j := by exact_mod_cast (show (-1 : ℝ) < (j : ℝ) by linarith [hg.2, hg'.1])
  have hj₂ : j < (1 : ℤ) := by exact_mod_cast (show (j : ℝ) < (1 : ℝ) by linarith [hg.1, hg'.2])
  have hz : j = 0 := by omega
  rw [hz, zpow_zero] at hj
  exact (eq_of_mul_inv_eq_one hj.symm).symm

set_option maxHeartbeats 1000000 in
 

 
theorem peterssonHighStrip_overlap (N : ℕ) [NeZero N] {h : ℝ} (hh : 0 < h) (z : ℍ) :
    Finite {g : Gamma0Perm N // g • z ∈ peterssonHighStrip h} ∧
      (Nat.card {g : Gamma0Perm N // g • z ∈ peterssonHighStrip h} : ℝ) ≤ 2 + 4 / ((N : ℝ) * h) := by
  classical
  let J := {g : Gamma0Perm N // g • z ∈ peterssonHighStrip h}
  choose g hg using fun j : J => gamma0PermHom_surjective N j.val
  let row (i : J) : ℤ × ℤ := ((g i).val 1 0, (g i).val 1 1)
  let w (i : J) : ℂ := latticeDenominator z (row i)
  let R := Real.sqrt (z.im / h)
  let D := (N : ℝ) * z.im
  have hR : 0 < R := Real.sqrt_pos.2 (div_pos z.im_pos hh)
  have hN : 0 < (N : ℝ) := by exact_mod_cast (NeZero.pos N)
  have hD : 0 < D := mul_pos hN z.im_pos
  have hW (i : J) : w i = UpperHalfPlane.denom ((g i).val : GL (Fin 2) ℝ) z := by
    rw [modular_denominator]
    rfl
  have hNZ (i : J) : w i ≠ 0 := by
    rw [hW]
    exact UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ (g i).val) z
  have hAct (i : J) : (g i).val • z = i.val • z := by
    rw [← hg i]
    exact (modularPerm_smul (g i).val z).symm
  have hLen (i : J) : ‖w i‖ ≤ R := by
    have hv : h ≤ ((g i).val • z).im := by rw [hAct]; exact i.property.2
    rw [ModularGroup.im_smul_eq_div_normSq, ← hW, Complex.normSq_eq_norm_sq] at hv
    have hSq : ‖w i‖ ^ 2 ≤ z.im / h := by
      apply (le_div_iff₀ hh).mpr
      simpa only [mul_comm] using (le_div_iff₀ (pow_pos (norm_pos_iff.mpr (hNZ i)) 2)).mp hv
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hSq)
  have hSep (i j : J) (hij : i ≠ j) :
      D ≤ |(w i).re * (w j).im - (w j).re * (w i).im| := by
    let e := g j * (g i)⁻¹
    let k : ℤ := e.val 1 0
    have hk₀ : k ≠ 0 := by
      intro hk
      have hMem := (gamma0Infinity_mem_iff_lower_left_zero N e).mpr hk
      change gamma0PermHom N (g j * (g i)⁻¹) ∈ gamma0Infinity N at hMem
      rw [map_mul, map_inv, hg j, hg i] at hMem
      exact hij (Subtype.ext (petersson_strip_eq_of_translation i.property.1 j.property.1 hMem))
    have hDiv : (N : ℤ) ∣ k :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd k N).mp (CongruenceSubgroup.Gamma0_mem.mp e.property)
    obtain ⟨l, hl⟩ := hDiv
    have hl₀ : l ≠ 0 := fun h => hk₀ (by rw [hl, h, mul_zero])
    have hlAbs : (1 : ℝ) ≤ |(l : ℝ)| := by
      by_cases hl₁ : 0 ≤ l
      · rw [abs_of_nonneg (by exact_mod_cast hl₁)]
        exact_mod_cast (show (1 : ℤ) ≤ l by omega)
      · rw [abs_of_nonpos (by exact_mod_cast (show l ≤ 0 by omega))]
        exact_mod_cast (show (1 : ℤ) ≤ -l by omega)
    have hDet : (w i).re * (w j).im - (w j).re * (w i).im = (k : ℝ) * z.im := by
      have hk : k = (g j).val 1 0 * (g i).val 1 1 - (g j).val 1 1 * (g i).val 1 0 := by
        change ((g j).val.val * (((g i).val)⁻¹ : SL(2, ℤ)).val) 1 0 = _
        rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
        simp [sub_eq_add_neg]
      rw [hk]
      have hIm : (z : ℂ).im = z.im := rfl
      simp only [w, row, latticeDenominator, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, add_zero, Int.cast_sub, Int.cast_mul, hIm]
      ring
    rw [hDet, abs_mul, abs_of_pos z.im_pos, hl, Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos hN]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hlAbs hN.le) z.im_pos.le
  obtain ⟨hFinite, hBound⟩ := finite_of_abs_complex_det_separated w hR hD hNZ hLen hSep
  refine ⟨hFinite, hBound.trans_eq ?_⟩
  dsimp only [R, D]
  rw [Real.sq_sqrt (div_nonneg z.im_pos.le hh.le)]
  field_simp [hN.ne', z.im_pos.ne', hh.ne']
theorem measurableSet_peterssonHighStrip (h : ℝ) : MeasurableSet (peterssonHighStrip h) :=
  (measurableSet_Ico.preimage UpperHalfPlane.continuous_re.measurable).inter
    (measurableSet_Ici.preimage UpperHalfPlane.continuous_im.measurable)

set_option maxHeartbeats 1000000 in
 
 
theorem peterssonHighStrip_lintegral_le (N : ℕ) [NeZero N] {h : ℝ} (hh : 0 < h)
    {D : Set ℍ} (hD : IsFundamentalDomain (Gamma0Perm N) D volume)
    {F : ℍ → ℝ≥0∞} (hF : Measurable F) (hInv : ∀ (g : Gamma0Perm N) z, F (g • z) = F z) :
    (∫⁻ z in peterssonHighStrip h, F z) ≤
      ENNReal.ofReal (2 + 4 / ((N : ℝ) * h)) * ∫⁻ z in D, F z := by
  let S := peterssonHighStrip h
  let M := ENNReal.ofReal (2 + 4 / ((N : ℝ) * h))
  have hS : MeasurableSet S := measurableSet_peterssonHighStrip h
  have hA (g : Gamma0Perm N) : Measurable (fun z : ℍ => S.indicator F (g • z)) :=
    (hF.indicator hS).comp (continuous_const_smul g.val).measurable
  have hBound (z : ℍ) : (∑' g : Gamma0Perm N, S.indicator F (g • z)) ≤ M * F z := by
    classical
    let J : Set (Gamma0Perm N) := {g | g • z ∈ S}
    obtain ⟨hFinite, hCard⟩ := peterssonHighStrip_overlap N hh z
    let : Finite J := hFinite
    let : Fintype J := Fintype.ofFinite J
    have hNat : ((Nat.card J : ℕ) : ℝ≥0∞) ≤ M := by
      have hCard' : (Nat.card J : ℝ) ≤ 2 + 4 / ((N : ℝ) * h) := hCard
      simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hCard'
    calc
      _ = ∑' g : J, F z := by
        rw [tsum_subtype J (fun _ : Gamma0Perm N => F z)]
        apply tsum_congr
        intro g
        by_cases hg : g • z ∈ S
        · rw [indicator_of_mem hg, indicator_of_mem (show g ∈ J from hg), hInv]
        · rw [indicator_of_notMem hg, indicator_of_notMem (show g ∉ J from hg)]
      _ = (Nat.card J : ℝ≥0∞) * F z := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
      _ ≤ M * F z := mul_le_mul' hNat le_rfl
  calc
    _ = ∫⁻ z, S.indicator F z := (lintegral_indicator hS F).symm
    _ = ∑' g : Gamma0Perm N, ∫⁻ z in D, S.indicator F (g • z) := hD.lintegral_eq_tsum'' (S.indicator F)
    _ = ∫⁻ z in D, ∑' g : Gamma0Perm N, S.indicator F (g • z) :=
      (lintegral_tsum (fun g => (hA g).aemeasurable)).symm
    _ ≤ ∫⁻ z in D, M * F z := lintegral_mono hBound
    _ = _ := lintegral_const_mul _ hF

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R5SpecHorizontal

-/
section
open Complex Filter MeasureTheory Set UpperHalfPlane
open scoped ENNReal MatrixGroups
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

private theorem peterssonHighStrip_coordinates {h : ℝ} (hh : 0 < h) :
    upperCoordinates '' peterssonHighStrip h = Ico 0 1 ×ˢ Ici h := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · rintro ⟨hx, hy⟩
    exact ⟨horocyclePoint p.1 p.2 (hh.trans_le hy), ⟨hx, hy⟩, Prod.ext rfl rfl⟩

private theorem horocycle_eq_upperFromCoordinates (x y : ℝ) (hy : 0 < y) :
    horocyclePoint x y hy = upperFromCoordinates (x, y) := by
  exact (UpperHalfPlane.ofComplex_apply_of_im_pos (z := ⟨x, y⟩) hy).symm

private theorem integrableOn_peterssonHorizontal {F : ℝ → ℂ} (hF : Continuous F) :
    IntegrableOn (fun x => ‖F x‖ ^ 2) (Ico 0 1) :=
  ((hF.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self

set_option maxHeartbeats 1000000 in
theorem maass_strip_coordinates
    {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ} (hf : Continuous f) :
    (∫⁻ z in peterssonHighStrip h, ENNReal.ofReal (‖f z‖^2)) =
      ∫⁻ y in Ioi h, ENNReal.ofReal ((y ^ 2)⁻¹ * ∫ x in Ico 0 1,
        ‖f (upperFromCoordinates (x, y))‖ ^ 2) := by
  have hMass : Measurable (fun z => ENNReal.ofReal (‖f z‖^2)) :=
    ENNReal.measurable_ofReal.comp (hf.norm.pow 2).measurable
  have hA : (Ici h : Set ℝ) =ᵐ[(volume : Measure ℝ)] Ioi h := by
    have hn : ∀ᵐ y : ℝ ∂volume, y ≠ h := by
      rw [ae_iff]
      push Not
      change (volume : Measure ℝ) {h} = 0
      exact measure_singleton h
    filter_upwards [hn] with y hy
    change (h ≤ y) ↔ (h < y)
    exact ⟨fun hle => lt_of_le_of_ne hle hy.symm, le_of_lt⟩
  rw [hyperbolic_setLIntegral_coordinates (measurableSet_peterssonHighStrip h) _ hMass,
    peterssonHighStrip_coordinates hh, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_congr_set hA]
  have hProd : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ 2)⁻¹ *
      ENNReal.ofReal (‖f (upperFromCoordinates p)‖^2)) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul (hMass.comp measurable_upperFromCoordinates)
  rw [lintegral_prod_symm' _ hProd]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hy
  have hy₀ : 0 < y := hh.trans hy
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hInt : IntegrableOn (fun x => ‖f (upperFromCoordinates (x, y))‖ ^ 2) (Ico 0 1) :=
    integrableOn_peterssonHorizontal (hf.comp (continuous_horocycle hy₀))
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ => sq_nonneg _),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (y^2)⁻¹)]

def horizontal (f : ℍ → ℂ) (m : ℤ) (y : ℝ) : ℂ :=
  ∫ x in Ico (0:ℝ) 1, f (upperFromCoordinates (x,y)) * cuspPhase (-m) x

theorem horizontal_measurable {f : ℍ → ℂ} (hf : Continuous f) (m : ℤ) :
    Measurable (horizontal f m) := by
  have h : StronglyMeasurable (fun p : ℝ × ℝ =>
      f (upperFromCoordinates (p.2,p.1)) * cuspPhase (-m) p.2) := by
    apply Measurable.stronglyMeasurable
    apply Measurable.mul (hf.measurable.comp (measurable_upperFromCoordinates.comp
      (measurable_snd.prodMk measurable_fst)))
    unfold cuspPhase
    fun_prop
  exact (h.integral_prod_right' (ν := volume.restrict (Ico (0:ℝ) 1))).measurable

theorem horizontal_orbit (f : ℍ → ℂ) (m : ℤ) (y : ℝ) :
    horizontal f m y = orbitFourier (fun x => f (upperFromCoordinates (x,y))) m := by
  rw [horizontal,orbitFourier,intervalIntegral.integral_of_le zero_le_one,integral_Ico_eq_integral_Ioc]
  apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change _ * Complex.exp (2 * ↑Real.pi * Complex.I * (↑(-m) : ℂ) * (x:ℂ)) =
    _ * Complex.exp ((-(m : ℂ) * (2 * ↑Real.pi * Complex.I)) * (x:ℂ))
  rw [Int.cast_neg]
  ring_nf

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R5SpecCone

-/
section
open MeasureTheory Finset
open scoped ENNReal UpperHalfPlane ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

variable {ι : Type*} [Fintype ι]

def maassPacket (f : ι → ℍ → ℂ) (c : ι → ℂ) (z : ℍ) : ℂ :=
  ∑ i, c i * f i z

def maassFamily (N : ℕ) (f : ι → ℍ → ℂ) : Prop :=
  (∀ i, Continuous (f i)) ∧ (∀ i, ∀ g : Gamma0Perm N, ∀ z, f i (g • z) = f i z) ∧
  ∀ c : ι → ℂ, (∫⁻ z in gamma0FundamentalDomain N,
    ENNReal.ofReal (‖maassPacket f c z‖^2)) = ENNReal.ofReal (∑ i, ‖c i‖^2)

theorem horizontal_packet {f : ι → ℍ → ℂ} (hf : ∀ i, Continuous (f i))
    (b : ι → ℂ) (m : ℤ) {y : ℝ} (hy : 0 < y) :
    horizontal (maassPacket f b) m y = ∑ i, b i * horizontal (f i) m y := by
  unfold horizontal maassPacket
  simp_rw [sum_mul,mul_assoc]
  rw [integral_finsetSum]
  · exact sum_congr rfl fun _ _ => integral_const_mul _ _
  intro i _
  have h : Continuous (fun x => b i *
      (f i (upperFromCoordinates (x,y)) * cuspPhase (-m) x)) := by
    apply continuous_const.mul
    apply ((hf i).comp (continuous_horocycle hy)).mul
    unfold cuspPhase
    fun_prop
  exact (h.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ico_subset_Icc_self

def amplitude (B : ι → ℕ → ℂ) (S : Finset ℕ) (a : ℕ → ℂ) (i : ι) : ℂ :=
  ∑ n ∈ S, a n * B i n

def amplitudeSq (B : ι → ℕ → ℂ) (S : Finset ℕ) (a : ℕ → ℂ) : ℝ :=
  ∑ i, ‖amplitude B S a i‖^2

def dualValue (B : ι → ℕ → ℂ) (S : Finset ℕ) (a : ℕ → ℂ)
    (K : ι → ℝ) (n : ℕ) : ℂ :=
  ∑ i, conj (amplitude B S a i) * B i n * K i

theorem cone_dual (B : ι → ℕ → ℂ) (S : Finset ℕ) (a : ℕ → ℂ)
    {K : ι → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hK : ∀ i, δ ≤ K i) :
    (δ * amplitudeSq B S a)^2 ≤ coeffSq S a * ∑ n ∈ S, ‖dualValue B S a K n‖^2 := by
  have hr : 0 ≤ amplitudeSq B S a := sum_nonneg (fun _ _ => sq_nonneg _)
  have he : ∑ n ∈ S, a n * dualValue B S a K n =
      ((∑ i, K i * ‖amplitude B S a i‖^2 : ℝ) : ℂ) := by
    unfold dualValue
    simp only [mul_sum]
    rw [sum_comm,Complex.ofReal_sum]
    apply sum_congr rfl
    intro i _
    rw [Complex.ofReal_mul, Complex.sq_norm, ← Complex.mul_conj]
    nth_rw 2 [amplitude]
    rw [sum_mul,mul_sum]
    apply sum_congr rfl
    intro n _
    ring
  have hnorm : δ * amplitudeSq B S a ≤ ‖∑ n ∈ S, a n * dualValue B S a K n‖ := by
    rw [he,Complex.norm_real, Real.norm_eq_abs]
    apply le_trans _ (le_abs_self _)
    unfold amplitudeSq
    rw [mul_sum]
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hK i) (sq_nonneg _))
  have hcs := hnorm.trans (norm_sum_le _ _)
  simp only [norm_mul] at hcs
  exact (pow_le_pow_left₀ (mul_nonneg hδ hr) hcs 2).trans
    (sum_mul_sq_le_sq_mul_sq S (fun n => ‖a n‖) (fun n => ‖dualValue B S a K n‖))

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R5SpecHeight

-/
section
open MeasureTheory Set Finset
open scoped ENNReal UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

def lineEnergy (f : ℍ → ℂ) (m : ℤ) (y : ℝ) : ℝ :=
  (y^2)⁻¹ * ‖horizontal f m y‖^2

def shiftedEnergy (f : ℍ → ℂ) (m : ℤ) (c x : ℝ) : ℝ :=
  c⁻¹ * lineEnergy f m (x / c)

theorem lineEnergy_measurable {f : ℍ → ℂ} (hf : Continuous f) (m : ℤ) :
    Measurable (lineEnergy f m) :=
  by
    unfold lineEnergy
    have hm := horizontal_measurable hf m
    fun_prop

theorem lineEnergy_nonneg (f : ℍ → ℂ) (m : ℤ) (y : ℝ) : 0 ≤ lineEnergy f m y := by
  unfold lineEnergy
  positivity

theorem lineEnergy_total {f : ℍ → ℂ} (hf : Continuous f) (S : Finset ℕ)
    (m : ℕ → ℤ) (hm : Function.Injective m) {h : ℝ} (hh : 0 < h) :
    (∑ n ∈ S, ∫⁻ y in Ioi h, ENNReal.ofReal (lineEnergy f (m n) y)) ≤
      ∫⁻ z in peterssonHighStrip h, ENNReal.ofReal (‖f z‖^2) := by
  rw [← lintegral_finsetSum S (f := fun n y => ENNReal.ofReal (lineEnergy f (m n) y))
    (fun n _ => ENNReal.measurable_ofReal.comp (lineEnergy_measurable hf (m n))),
    maass_strip_coordinates hh hf]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hy
  rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => lineEnergy_nonneg f (m n) y)]
  apply ENNReal.ofReal_le_ofReal
  unfold lineEnergy
  rw [← mul_sum]
  have hz := petersson_interval_fourier_bessel (hf.comp (continuous_horocycle (hh.trans hy)))
    (S.map ⟨m,hm⟩)
  rw [sum_map] at hz
  exact mul_le_mul_of_nonneg_left hz (by positivity)

theorem shiftedEnergy_change {u v c h : ℝ} (hc : 0 < c) (hu : h ≤ u/c)
    (f : ℍ → ℂ) (m : ℤ) :
    (∫⁻ x in Ioc u v, ENNReal.ofReal (shiftedEnergy f m c x)) ≤
      ∫⁻ y in Ioi h, ENNReal.ofReal (lineEnergy f m y) := by
  let d := fun x : ℝ => x/c
  have hi : InjOn d (Ioc u v) := fun _ _ _ _ he => (div_left_inj₀ hc.ne').mp he
  have hd : ∀ x ∈ Ioc u v, HasDerivWithinAt d c⁻¹ (Ioc u v) x :=
    fun x _ => by simpa only [one_div] using ((hasDerivAt_id' x).div_const c).hasDerivWithinAt
  have hs : d '' Ioc u v ⊆ Ioi h := by
    rintro _ ⟨x,hx,rfl⟩
    exact hu.trans_lt (div_lt_div_of_pos_right hx.1 hc)
  refine le_trans (le_of_eq ?_) (lintegral_mono_set (f := fun y => ENNReal.ofReal (lineEnergy f m y)) hs)
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioc hd hi]
  simp only [shiftedEnergy,ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),abs_of_pos (inv_pos.mpr hc),d]

set_option maxHeartbeats 800000 in
theorem shiftedEnergy_total {N : ℕ} [NeZero N] {f : ℍ → ℂ} (hf : Continuous f)
    (hΓ : ∀ g : Gamma0Perm N, ∀ z, f (g • z) = f z)
    {A : ℝ}
    (hMass : (∫⁻ z in gamma0FundamentalDomain N, ENNReal.ofReal (‖f z‖^2)) = ENNReal.ofReal A)
    (S : Finset ℕ) (m : ℕ → ℤ) (hm : Function.Injective m)
    (c : ℕ → ℝ) (hc : ∀ n ∈ S, 0 < c n) {u v h : ℝ} (hh : 0 < h)
    (hu : ∀ n ∈ S, h ≤ u / c n) :
    (∫⁻ x in Ioc u v, ENNReal.ofReal (∑ n ∈ S, shiftedEnergy f (m n) (c n) x)) ≤
      ENNReal.ofReal ((2 + 4 / (N * h)) * A) := by
  have hM := peterssonHighStrip_lintegral_le (F := fun z => ENNReal.ofReal (‖f z‖^2)) N hh (gamma0_isFundamentalDomain N)
    (ENNReal.measurable_ofReal.comp (hf.norm.pow 2).measurable)
    (fun g z => by rw [hΓ g z])
  change (∫⁻ z in peterssonHighStrip h, ENNReal.ofReal (‖f z‖^2)) ≤
    _ * (∫⁻ z in gamma0FundamentalDomain N, ENNReal.ofReal (‖f z‖^2)) at hM
  rw [hMass,← ENNReal.ofReal_mul (by positivity)] at hM
  refine le_trans ?_ ((lineEnergy_total hf S m hm hh).trans hM)
  have hp (x : ℝ) (n : ℕ) (hn : n ∈ S) : 0 ≤ shiftedEnergy f (m n) (c n) x :=
    mul_nonneg (inv_nonneg.mpr (hc n hn).le) (lineEnergy_nonneg _ _ _)
  simp_rw [ENNReal.ofReal_sum_of_nonneg (hp _)]
  rw [lintegral_finsetSum]
  · exact sum_le_sum fun n hn => shiftedEnergy_change (hc n hn) (hu n hn) f (m n)
  intro n _
  unfold shiftedEnergy
  have hn := lineEnergy_measurable hf (m n)
  fun_prop

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R5SpecProbe

-/
section
open Finset MeasureTheory
open scoped ENNReal UpperHalfPlane ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

variable {ι : Type*} [Fintype ι]

theorem horizontal_scaled_norm_sq {f : ι → ℍ → ℂ} (hf : ∀ i, Continuous (f i))
    (m : ℤ) {c x : ℝ} (hc : 0 < c) (hx : 0 < x)
    (B : ι → ℕ → ℂ) (S : Finset ℕ) (a : ℕ → ℂ) (K : ι → ℝ) (n : ℕ)
    (he : ∀ i, horizontal (f i) m (x/c) = (Real.sqrt (x/c) : ℂ) * B i n * K i) :
    ‖dualValue B S a K n‖^2 = x * shiftedEnergy
      (maassPacket f (fun i => conj (amplitude B S a i))) m c x := by
  have hxp : 0 < x/c := div_pos hx hc
  have hf' : horizontal (maassPacket f (fun i => conj (amplitude B S a i))) m (x/c) =
      (Real.sqrt (x/c) : ℂ) * dualValue B S a K n := by
    rw [horizontal_packet hf _ _ hxp,dualValue,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [he]
    ring
  rw [shiftedEnergy,lineEnergy,hf',norm_mul,mul_pow,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hxp.le]
  field_simp

private theorem common_interval {u C D M : ℝ} (hu : 0 < u) (hC : 0 ≤ C)
    (hM : 0 ≤ M) (E : ℝ → ℝ)
    (hE : (∫⁻ x in Set.Ioc u (2*u), ENNReal.ofReal (E x)) ≤ ENNReal.ofReal M)
    (h : ∀ x ∈ Set.Ioc u (2*u), D ≤ C * E x) :
    D*u ≤ C*M := by
  have h₁ : ENNReal.ofReal (D*u) ≤
      ∫⁻ x in Set.Ioc u (2*u), ENNReal.ofReal C * ENNReal.ofReal (E x) := by
    rw [mul_comm, ENNReal.ofReal_mul hu.le,mul_comm]
    have hl : ENNReal.ofReal u = volume (Set.Ioc u (2*u)) := by
      rw [Real.volume_Ioc,show 2*u-u = u by ring]
    rw [hl,← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with x hx
    rw [← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal (h x hx)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h₁
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC hM)).mp
  rw [ENNReal.ofReal_mul hC]
  exact h₁.trans (mul_le_mul' le_rfl hE)

set_option maxHeartbeats 600000 in
theorem maass_common_interval {N : ℕ} [NeZero N]
    {f : ι → ℍ → ℂ} (hf : maassFamily N f)
    {B : ι → ℕ → ℂ} {S : Finset ℕ} (a : ℕ → ℂ)
    (m : ℕ → ℤ) (hm : Function.Injective m)
    (c : ℕ → ℝ) (hc : ∀ n ∈ S, 0 < c n)
    {u h δ : ℝ} (hu : 0 < u) (hh : 0 < h) (hδ : 0 < δ)
    (hhc : ∀ n ∈ S, h ≤ u / c n)
    (K : ι → ℝ → ℝ) (hK : ∀ i, ∀ x ∈ Set.Ioc u (2*u), δ ≤ K i x)
    (he : ∀ n ∈ S, ∀ i, ∀ y > 0,
      horizontal (f i) (m n) y = (Real.sqrt y : ℂ) * B i n * K i (c n * y)) :
    amplitudeSq B S a ≤ (2/δ^2) * (2 + 4 / (N * h)) * coeffSq S a := by
  let A := amplitudeSq B S a
  have hA : 0 ≤ A := sum_nonneg (fun _ _ => sq_nonneg _)
  let b (i : ι) := conj (amplitude B S a i)
  let F := maassPacket f b
  have hF : Continuous F :=
    continuous_finsetSum _ (fun i _ => continuous_const.mul (hf.1 i))
  have hΓ (g : Gamma0Perm N) (z : ℍ) : F (g • z) = F z := by
    unfold F maassPacket
    simp only [hf.2.1 _ g z]
  have hmass : (∫⁻ z in gamma0FundamentalDomain N, ENNReal.ofReal (‖F z‖^2)) =
      ENNReal.ofReal A := by
    simpa only [F,b,A,amplitudeSq,Complex.norm_conj] using hf.2.2 b
  let E := fun x : ℝ => ∑ n ∈ S, shiftedEnergy F (m n) (c n) x
  have hE := shiftedEnergy_total (v := 2*u) hF hΓ hmass S m hm c hc hh hhc
  have hq := coeffSq_nonneg S a
  have hpt (x : ℝ) (hx : x ∈ Set.Ioc u (2*u)) :
      (δ*A)^2 ≤ (coeffSq S a * (2*u)) * E x := by
    have hx₀ : 0 < x := hu.trans hx.1
    have hx₁ : 0 ≤ E x := sum_nonneg fun n hn =>
      mul_nonneg (inv_nonneg.mpr (hc n hn).le) (lineEnergy_nonneg _ _ _)
    refine (cone_dual B S a (K := fun i => K i x) hδ.le (fun i => hK i x hx)).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hq
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hx.2 hx₁)
    unfold E
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    apply horizontal_scaled_norm_sq hf.1 _ (hc n hn) hx₀ B S a (fun i => K i x)
    intro i
    rw [he n hn i _ (div_pos hx₀ (hc n hn)),mul_div_cancel₀ _ (hc n hn).ne']
  have ht := common_interval hu (by positivity) (by positivity) E hE hpt
  by_cases hzero : A = 0
  · change A ≤ _
    rw [hzero]
    positivity
  have hpos : 0 < A := lt_of_le_of_ne hA (Ne.symm hzero)
  change A ≤ _
  apply le_of_mul_le_mul_right _ (by positivity : 0 < δ^2 * A * u)
  convert ht using 1 <;> field_simp

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

/- Source module R5SpecLog

-/
section
open Finset MeasureTheory
open scoped ENNReal UpperHalfPlane
namespace Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
noncomputable section

def logBox : Set ℝ := Set.Ioc (-8:ℝ) 8

theorem logBox_integrable {E : Type*} [NormedAddCommGroup E]
    {F : ℝ → E} (hF : Continuous F) : IntegrableOn F logBox :=
  (hF.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self

theorem logBox_test {g w : ℝ → ℂ} (hg : Continuous g)
    (hw : ∀ s, ‖w s‖ ≤ 1) :
    ‖∫ s in logBox, w s * g s‖^2 ≤ 16 * ∫ s in logBox, ‖g s‖^2 := by
  let b := (∫ s in logBox, ‖g s‖) / 16
  have hi := logBox_integrable hg.norm
  have hj : IntegrableOn (fun s => ‖g s‖^2) logBox := logBox_integrable (hg.norm.pow 2)
  have hconst := logBox_integrable (continuous_const (y := b^2))
  have hb : ∀ s : ℝ, 2*b * ‖g s‖ ≤ b^2 + ‖g s‖^2 := fun s => by nlinarith [sq_nonneg (b - ‖g s‖)]
  have hc := integral_mono (hi.const_mul (2*b)) (hconst.add hj) hb
  simp only [Pi.add_apply] at hc
  rw [integral_const_mul,integral_add hconst hj,setIntegral_const,
    logBox,Real.volume_real_Ioc_of_le (by norm_num),smul_eq_mul] at hc
  have hd : ‖∫ s in logBox, w s * g s‖ ≤ ∫ s in logBox, ‖g s‖ :=
    norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall fun s => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hw s))
  refine (pow_le_pow_left₀ (norm_nonneg _) hd 2).trans ?_
  unfold b logBox at *
  nlinarith

theorem logBox_change {F : ℍ → ℂ} {n : ℤ} {c d h : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hh : h ≤ d * Real.exp (-8) / c)
    {g : ℝ → ℂ} (hg : ∀ s : ℝ,
      horizontal F n (d * Real.exp s / c) = (Real.sqrt (d * Real.exp s / c) : ℂ) * g s) :
    (∫⁻ s in logBox, ENNReal.ofReal (‖g s‖^2)) ≤
      ∫⁻ y in Set.Ioi h, ENNReal.ofReal (lineEnergy F n y) := by
  let Y (s : ℝ) := d * Real.exp s / c
  have hy : StrictMono Y :=
    fun _ _ he => div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr he) hd) hc
  have hD (s : ℝ) : HasDerivAt Y (Y s) s :=
    ((Real.hasDerivAt_exp s).const_mul d).div_const c
  have hs : Y '' logBox ⊆ Set.Ioi h := by
    rintro _ ⟨s,hs,rfl⟩
    exact hh.trans_lt (hy hs.1)
  refine le_trans (le_of_eq ?_) (lintegral_mono_set (f := fun y => ENNReal.ofReal (lineEnergy F n y)) hs)
  rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn (f' := Y) (s := logBox) measurableSet_Ioc
    (fun s _ => (hD s).hasDerivWithinAt) (hy.monotone.monotoneOn _)]
  apply lintegral_congr
  intro s
  have hp : 0 < d * Real.exp s / c := by positivity
  unfold Y lineEnergy
  rw [hg,norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt hp.le,← ENNReal.ofReal_mul hp.le]
  congr 1
  field_simp

end
end Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
end

