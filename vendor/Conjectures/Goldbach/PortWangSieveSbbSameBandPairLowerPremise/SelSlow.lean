import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part005
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Boxes.Selberg

/- SelSlow -/
section

/-! Uniform costs of the two divisor sums.

This generalizes the slow factors calculation of Goldbach-Proofs,
WeakChenLi2026S1SieveLower.Boxes.Estimate
(af9cab63c3166acd61386b8627e2019becb05e4d, Apache-2.0)
to arbitrary positive exponents and to frequencies up to a tenth power. -/

open Finset Filter WeakChenS1.Geo Goldbach.Dyadic2k.HighModulus

noncomputable section
namespace BB.Spectrum.Sel

structure Budget (X : ℕ) (Q : ℝ) : Prop where
  big : 1 ≤ X
  const : 8 ≤ Q
  log : 1 + Real.log ((2*X:ℕ):ℝ) ≤ Q
  tau : ∀ t : ℕ, t ≤ 4*X^2 → (t.divisors.card:ℝ) ≤ Q

theorem Budget.cost {X L s : ℕ} {Q : ℝ} (h : Budget X Q) (hl : 0 < L) (hs : 0 < s)
    (hL : L ≤ X) (hS : s ≤ X) :
    (L.divisors.card:ℝ) * (∑ d ∈ Icc 1 (2*X), loss L s d) ≤ Q^3 := by
  have hl' : L ≤ 4*X^2 := by nlinarith [h.big]
  have hs' : L*s ≤ 4*X^2 := (Nat.mul_le_mul hL hS).trans (by nlinarith)
  have hd := loss_sum (Nat.mul_pos hl hs) (2*X)
  have h0 : 0 ≤ Q := by linarith [h.const]
  calc
    _ ≤ (L.divisors.card:ℝ) * (Q * Q) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hd.trans <| (mul_le_mul_of_nonneg_left h.log (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (h.tau _ hs') h0)
    _ ≤ Q * (Q * Q) := mul_le_mul_of_nonneg_right (h.tau _ hl') (by positivity)
    _ = _ := by ring

theorem budget_eventually (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, Budget (H^10) ((H:ℝ)^(δ/10:ℝ)) := by
  let v : ℝ := δ / 420
  have hv : 0 < v := by unfold v; positivity
  obtain ⟨a,ha⟩ := exists_nat_gt (1/v)
  have hp' : (0:ℝ) < a := lt_trans (by positivity) ha
  have hap : 0 < a := by exact_mod_cast hp'
  have ht : Tendsto (fun H : ℕ => (H:ℝ)^(δ/20:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0:ℝ) < δ/20)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4,ht.eventually (eventually_ge_atTop 8),
    ht.eventually (eventually_ge_atTop (1+1/v)),
    ht.eventually (eventually_ge_atTop ((a:ℝ)^(2^a:ℕ)))] with H hH h8 h1 h2
  have h : (4:ℝ) ≤ H := by exact_mod_cast hH
  have hH1 : (1:ℝ) ≤ H := by linarith
  have hp : (0:ℝ) < H := by linarith
  have hh : (H:ℝ)^(δ/10:ℝ) = (H:ℝ)^(δ/20:ℝ) * (H:ℝ)^(δ/20:ℝ) := by
    rw [← Real.rpow_add hp]
    congr 1
    ring
  have hm : 4*((H:ℝ)^10)^2 ≤ (H:ℝ)^21 := by
    rw [←pow_mul, pow_succ]
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left h (by positivity))
  have hz {y : ℝ} (hy : 0≤y) (hY : y≤4*((H:ℝ)^10)^2) {β : ℝ} (hβ : 0≤β)
      (hu : β≤v) : y^β ≤ (H:ℝ)^(δ/20:ℝ) := by
    apply (Real.rpow_le_rpow hy (hY.trans hm) hβ).trans
    rw [← Real.rpow_natCast_mul hp.le]
    apply Real.rpow_le_rpow_of_exponent_le hH1
    unfold v at hu
    push_cast
    linarith
  refine ⟨Nat.one_le_iff_ne_zero.mpr (by positivity),?_,?_,?_⟩
  · rw [hh]
    nlinarith
  · have h3 : ((2*H^10:ℕ):ℝ) ≤ 4*((H:ℝ)^10)^2 := by
      push_cast
      nlinarith [one_le_pow₀ hH1 (n:=10)]
    have hc := (Real.log_le_rpow_div (Nat.cast_nonneg (2*H^10)) hv).trans
      (div_le_div_of_nonneg_right (hz (Nat.cast_nonneg _) h3 hv.le le_rfl) hv.le)
    rw [hh]
    have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (H:ℝ)^(δ/20:ℝ) by positivity)
    rw [mul_add,mul_one,←mul_div_assoc,mul_one] at hmul
    linarith
  · intro t hT
    rw [hh]
    by_cases hzero : t = 0
    · rw [hzero,Nat.divisors_zero,card_empty,Nat.cast_zero]
      positivity
    apply (card_divisors_le_rpow a t hap hzero).trans
    apply mul_le_mul h2 _ (by positivity) (by positivity)
    have hT' : (t:ℝ) ≤ 4*((H:ℝ)^10)^2 := by exact_mod_cast hT
    exact hz (Nat.cast_nonneg _) hT' (by positivity)
      ((one_div_le_one_div_of_le (by positivity : 0 < 1/v) ha.le).trans_eq (one_div_one_div v))

theorem absorb {H : ℕ} {δ : ℝ} (h : Budget (H^10) ((H:ℝ)^(δ/10:ℝ))) :
    let Q := (H:ℝ)^(δ/10:ℝ)
    8 * Real.sqrt Q * Q^3 ≤ (H:ℝ)^(δ/2:ℝ) := by
  intro Q
  have h8 : 8 ≤ Q := h.const
  have hq : 1 ≤ Q := by linarith
  have hsq : Real.sqrt Q ≤ Q := (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
  calc
    _ ≤ Q * Q * Q^3 := by gcongr
    _ = Q^5 := by ring
    _ = _ := by
      unfold Q
      rw [←Real.rpow_mul_natCast (Nat.cast_nonneg _)]
      push_cast
      congr 1
      ring

end BB.Spectrum.Sel
end

end
