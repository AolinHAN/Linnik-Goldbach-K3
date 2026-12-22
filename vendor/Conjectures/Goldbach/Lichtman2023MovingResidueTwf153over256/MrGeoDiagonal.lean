import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Spectrum.Bands

/- Adapted from Goldbach-Proofs, WeakChenLi2026S1SieveLower.Spectrum.Diagonal
   and Spectrum.Bands, based on logtrusoul's Dyadic2kLitHighModulusGhClosure,
   revision ff8607e35d06ec684a7780f05b7d294d93a72f90 (Apache-2.0).
   The lower and upper edges of the window are both rescaled by n/X. -/

noncomputable section
open Finset
open Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window R15Spec
open WeakChenS1.Spectral R13Mass

namespace MR.Spectrum

private theorem scaled_rate {N n X B : ℕ} (hn : 0 < n) (hnx : n ≤ X)
    (hc : n.Coprime N) :
    rate B N n * (X:ℝ)^(1/2+1/(B:ℝ)) ≤
      growth B * ((X:ℝ)^(1/2+1/(B:ℝ)+1/(B:ℝ))/(N:ℝ)) := by
  have hX : 0 < (X:ℝ) := by exact_mod_cast hn.trans_le hnx
  rw [rate, hc.symm.gcd_eq_one, Nat.cast_one, Real.sqrt_one, mul_one,
    Real.rpow_add hX (1/2+1/(B:ℝ))]
  refine le_trans (b := growth B * (X:ℝ)^(1/(B:ℝ)) / N * (X:ℝ)^(1/2+1/(B:ℝ))) ?_
    (le_of_eq (by ring))
  have := growth_nn B
  gcongr

private theorem scaled_diagonal {N n X B : ℕ} {m : ℤ} {a : ℝ}
    (hN : 0 < N) (hn : 0 < n) (hnx : n ≤ X) (hc : n.Coprime N)
    (hB : 0 < B) (hm : m.natAbs = n) (ha : 0 < a) :
    (∑ q ∈ (Icc 1 ⌊(n:ℝ) / (a / ((X:ℝ)/n))⌋₊).filter (N ∣ ·),
      diagonalKloostermanNormDiv m q) ≤
      growth B * (a⁻¹)^(1/2+1/(B:ℝ)) *
        ((X:ℝ)^(1/2+1/(B:ℝ)+1/(B:ℝ))/(N:ℝ)) := by
  have he : (n:ℝ) / (a / ((X:ℝ)/n)) = (X:ℝ)*a⁻¹ := by field_simp
  rw [he]
  refine (sum_at_level hN hn hB hm _).trans ?_
  let γ := 1/2+1/(B:ℝ)
  have hγ : 0 ≤ γ := by unfold γ; positivity
  calc
    _ ≤ rate B N n * ((X:ℝ) * a⁻¹)^γ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (Nat.floor_le (by positivity)) hγ) (rate_nn _ _ _)
    _ = rate B N n * (X:ℝ)^γ * (a⁻¹)^γ := by
      rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right (scaled_rate (B:=B) hn hnx hc)
        (show 0 ≤ (a⁻¹)^γ by positivity)).trans_eq ?_
      unfold γ
      ring

private theorem scaled_edge (W t : ℝ) : edge (small / W) t = edge small t / W := by
  unfold edge
  ring

private theorem scaled_factor {a b W : ℝ} (ha : 0 < a) (hab : a ≤ b) (hW : 0 < W) :
    (b/W-a/W) * Real.sqrt (b/W)^2 / (a/W)^2 = (b-a)*b/a^2 ∧
      b/W / (a/W) = b/a := by
  rw [Real.sq_sqrt (div_nonneg (ha.le.trans hab) hW.le)]
  constructor <;> field_simp

theorem scaled_tile_price {B : ℕ} (hB : 0 < B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {N n X : ℕ}, 0 < N → 0 < n → n ≤ X → n.Coprime N →
      ∀ ε : ℤ, |ε| = 1 → ∀ U : ℝ,
        cost N ε (profile U (small / ((X:ℝ)/n))) {n} (fun _ => 1) ≤
          K * (1 + (X:ℝ)^(1/2+1/(B:ℝ)+1/(B:ℝ))/(N:ℝ)) := by
  let a := edge small (-8)
  let b := edge small 8
  have hsm := small_pos
  have ha : 0 < a := by unfold a edge; positivity
  have hab : a ≤ b := by unfold a b edge; gcongr; norm_num
  let E := (b-a)*b/a^2
  let R := 2 * Real.sqrt (b/a)
  let T := growth B * (a⁻¹)^(1/2+1/(B:ℝ))
  have hE : 0 ≤ E := div_nonneg
    (mul_nonneg (sub_nonneg.mpr hab) (ha.le.trans hab)) (sq_nonneg _)
  have hR : 0 ≤ R := by unfold R; positivity
  have hT : 0 ≤ T := mul_nonneg (growth_nn B) (by positivity)
  refine ⟨E * (1 + R*T), by positivity, ?_⟩
  intro N n X hN hn hnx hc ε he U
  have hX := hn.trans_le hnx
  have hW : 0 < (X:ℝ)/n := by positivity
  have hd := div_pos hsm hW
  have ha' : 0 < edge (small / ((X:ℝ)/n)) (-8) := by
    rw [scaled_edge]
    exact div_pos ha hW
  have hab' : edge (small / ((X:ℝ)/n)) (-8) ≤ edge (small / ((X:ℝ)/n)) 8 := by
    rw [scaled_edge, scaled_edge]
    exact div_le_div_of_nonneg_right hab hW.le
  have he' : ε.natAbs = 1 := by exact_mod_cast (show (ε.natAbs:ℤ) = 1 by simpa using he)
  have hm : (ε*n).natAbs = n := by simp [Int.natAbs_mul,he']
  have hs := scaled_diagonal hN hn hnx hc hB hm ha
  obtain ⟨h₁,h₂⟩ := scaled_factor ha hab hW
  rw [cost_single hn ε U hd]
  refine (norm_sq_fixedModePoincareLp_level N (ε*n) hn (tile_cont U hd) ha' hab'
    (tile_support U hd) (tile_norm U hd)).trans ?_
  rw [scaled_edge, scaled_edge, h₁, h₂, mul_assoc E]
  refine mul_le_mul_of_nonneg_left ?_ hE
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs hR)).trans ?_
  have hq : 0 ≤ (X:ℝ)^(1/2+1/(B:ℝ)+1/(B:ℝ))/(N:ℝ) := by positivity
  nlinarith only [hq, mul_nonneg hR hT]

end MR.Spectrum
end
