import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Spectrum.Diagonal
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part049

section

/-!
Adapted from Dyadic2kLitHighModulusGhClosure, logtrusoul,
commit ff8607e35d06ec684a7780f05b7d294d93a72f90. Specific changes
retain the divisibility by the level in the single-frequency estimate.
-/
section
namespace Goldbach.Dyadic2k.HighModulus.R13Mass
open Complex Finset
noncomputable section

open WeakChenS1.Spectral

private def uniformBesselConstant : ℝ :=
  max 1 (Real.exp (2 * Real.pi) * Real.exp ((2 * Real.pi) ^ 2))

private theorem bessel_scaled_uniform {j : ℕ} (hj : 0 < j) {x : ℝ} (hx : 0 < x) :
    ‖besselJ (j : ℂ) ((4 * Real.pi * x : ℝ) : ℂ)‖ ≤ uniformBesselConstant * min 1 x := by
  rcases le_total 1 x with h | h
  · rw [min_eq_left h, mul_one]
    exact (norm_besselJ_nat_real_le_one j _).trans (le_max_left _ _)
  · rw [min_eq_right h]
    have hπ : 0 < Real.pi := Real.pi_pos
    have hB := norm_besselJ_nat_le_factorial j (x := 4 * Real.pi * x) (by positivity)
    rw [show 4 * Real.pi * x / 2 = (2 * Real.pi) * x by ring, mul_pow] at hB
    have hxpow : x ^ j ≤ x := by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hx.le h) hx.le).trans_eq (one_mul _)
    have hexp : Real.exp ((2 * Real.pi * x) ^ 2) ≤ Real.exp ((2 * Real.pi) ^ 2) := by
      apply Real.exp_le_exp.mpr
      exact pow_le_pow_left₀ (by positivity)
        (by simpa using mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 * Real.pi)) 2
    calc
      _ ≤ ((2 * Real.pi) ^ j * x ^ j) * Real.exp ((2 * Real.pi * x) ^ 2) / (j.factorial : ℝ) := hB
      _ ≤ ((2 * Real.pi) ^ j * x) * Real.exp ((2 * Real.pi) ^ 2) / (j.factorial : ℝ) := by
        gcongr
      _ = ((2 * Real.pi) ^ j * Real.exp ((2 * Real.pi) ^ 2) / (j.factorial : ℝ)) * x := by ring
      _ ≤ uniformBesselConstant * x := by
        apply mul_le_mul_of_nonneg_right _ hx.le
        apply le_trans _ (le_max_right _ _)
        rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp (2*Real.pi) (by positivity) j)
          (Real.exp_pos _).le

set_option maxHeartbeats 1400000 in
theorem uniform_petersson_diagonal {B : ℕ} (hB : 3 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N m k : ℕ} (hN : 0 < N), 0 < m → 2 ≤ k →
      ‖peterssonInfinityDiagonal hN k m‖ ≤ C * (1 + charge B N m) := by
  let δ : ℝ := 1 / B
  let γ : ℝ := 1 / 2 + δ
  let A := growth B
  let J := uniformBesselConstant
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hγ : γ < 1 := by
    have hB' : (3 : ℝ) ≤ B := by exact_mod_cast hB
    have hb : 0 < (B : ℝ) := by linarith
    have hD : δ ≤ 1 / 3 := by
      dsimp only [δ]
      rw [div_le_iff₀ hb]
      linarith
    dsimp only [γ]
    linarith
  have hJ : 0 ≤ J := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hA : 0 ≤ A := growth_nn B
  obtain ⟨D, hD, hDecay⟩ := exists_tsum_min_cutoff_le_rpow hγ
  refine ⟨1 + 2 * Real.pi * (J * D * A), by positivity, ?_⟩
  intro N m k hN hm hk
  let G (q : ℕ) := if N ∣ q then diagonalKloostermanNormDiv (m : ℤ) q else 0
  have hG (q : ℕ) : 0 ≤ G q := by
    unfold G
    split
    · exact diagonalKloostermanNormDiv_nonneg _ _
    · exact le_rfl
  let W (q : ℕ) := G q * min 1 ((m : ℝ) / q)
  have hGrow (X : ℕ) : (∑ q ∈ Icc 1 X, G q) ≤ rate B N m * (X : ℝ) ^ γ := by
    simpa only [G,Finset.sum_filter] using
      (sum_at_level hN hm (show 0 < B by omega) (show (m : ℤ).natAbs = m by simp) X)
  have hW₀ (q : ℕ) : 0 ≤ W q := mul_nonneg (hG q)
    (le_min (by norm_num) (div_nonneg (by positivity) (by positivity)))
  obtain ⟨hW, hWS⟩ := hDecay G hG (by simp [G,diagonalKloostermanNormDiv])
    (rate B N m) (rate_nn _ _ _) hGrow m hm
  change Summable W at hW
  let q : CrossCuspModulus 1 → ℕ := fun c ↦ N * c.val
  have hq : Function.Injective q := fun c d h ↦ Subtype.ext (Nat.eq_of_mul_eq_mul_left hN h)
  have hAtom (c : CrossCuspModulus 1) : ‖peterssonInfinityDiagonalAtom hN k m c‖ ≤ J * W (q c) := by
    let t := q c
    have ht : 0 < t := Nat.mul_pos hN c.property.1
    let : NeZero t := ⟨ht.ne'⟩
    have htℝ : 0 < (t : ℝ) := by exact_mod_cast ht
    have hmℝ : 0 < (m : ℝ) := by exact_mod_cast hm
    have h := bessel_scaled_uniform (j := k - 1) (by omega)
      (div_pos hmℝ htℝ)
    dsimp only [peterssonInfinityDiagonalAtom, W, G]
    rw [ite_eq_left (show N ∣ q c from dvd_mul_right N _)]
    change ‖kloostermanSum t (m : ℤ) (m : ℤ) * (t : ℂ)⁻¹ *
      besselJ (((k - 1 : ℕ) : ℂ)) ((4 * Real.pi * (m : ℝ) / t : ℝ) : ℂ)‖ ≤
        J * (diagonalKloostermanNormDiv (m : ℤ) t * min 1 ((m : ℝ) / t))
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast,
      diagonalKloostermanNormDiv, dite_eq_left ht, mul_div_assoc (4 * Real.pi) (m : ℝ) (t : ℝ)]
    simp only [div_eq_mul_inv]
    simp only [div_eq_mul_inv] at h
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by dsimp only [J]; ring)
  have hJC : Summable (fun c ↦ J * W (q c)) := (hW.comp_injective hq).mul_left J
  have hAbs : Summable (fun c ↦ ‖peterssonInfinityDiagonalAtom hN k m c‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hAtom hJC
  have hSub : (∑' c, W (q c)) ≤ ∑' x, W x :=
    (hW.comp_injective hq).tsum_le_tsum_of_inj q hq (fun a _ ↦ hW₀ a) (fun _ ↦ le_rfl) hW
  have hTail : ‖∑' c, peterssonInfinityDiagonalAtom hN k m c‖ ≤ J * (D * (rate B N m * (m : ℝ) ^ γ)) := by
    refine (norm_tsum_le_tsum_norm hAbs).trans ((hAbs.tsum_le_tsum hAtom hJC).trans ?_)
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hSub.trans hWS) hJ
  have hQ := charge_nn B N m
  rw [show rate B N m * (m : ℝ)^γ = A * charge B N m from rate_mul hm _ _] at hTail
  unfold peterssonInfinityDiagonal
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_mul, norm_mul, norm_inv, norm_pow, norm_I, one_pow, inv_one, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hTail (by positivity))).trans ?_
  nlinarith [show 0 ≤ 2*Real.pi*(J*D*A) by positivity]

end
end Goldbach.Dyadic2k.HighModulus.R13Mass
end

end
