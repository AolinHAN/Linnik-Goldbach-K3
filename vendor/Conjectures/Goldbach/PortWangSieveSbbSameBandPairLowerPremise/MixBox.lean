import Mathlib
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MixDefs
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.GeoBound
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MixRange
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.ProfileFinish

/- MixScale -/
section

/-!
Analytic scale bounds and dyadic box weight comparison for the mixed term
of the first completion, adapting the scalar comparison pattern of
`Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SelDyad`
and `SelDyadScale`.
-/

noncomputable section
namespace BB.First
open Real

private theorem mix_scale_low {H E L C K d M N : ℝ}
    (hE : 10^20 ≤ E) (he : E ≤ H)
    (hL : 1 ≤ L) (hC : 1 ≤ C) (hc : C ≤ H^2)
    (hK : 1 ≤ K) (hk : K ≤ H^2)
    (hd : K ≤ d) (hd' : d ≤ 2*K)
    (hM : 1/2 ≤ M) (hN : 1/2 ≤ N) :
    H^(-(9:ℝ)) ≤ 4*Real.pi*Real.sqrt (M*L*N)/(C*Real.sqrt d) := by
  have hH2 : 2 ≤ H := by linarith
  have hH1 : 1 ≤ H := by linarith
  have hd1 : 1 ≤ d := hK.trans hd
  have hL0 : 0 < L := by linarith
  have hC0 : 0 < C := by linarith
  have hK0 : 0 < K := by linarith
  have hd0 : 0 < d := by linarith
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have hmn : (1/2:ℝ) ≤ Real.sqrt (M*L*N) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    calc
      (1/2:ℝ)^2 = 1/2 * 1 * (1/2) := by norm_num
      _ ≤ M * L * N := by gcongr
  have hnum : 1 ≤ 4*Real.pi*Real.sqrt (M*L*N) := by
    nlinarith [hmn, Real.pi_gt_three]
  have hsqd : Real.sqrt d ≤ d :=
    Real.sqrt_le_iff.mpr ⟨hd0.le, by nlinarith [hd1]⟩
  have hdH : d ≤ H^3 := by
    calc
      d ≤ 2 * K := hd'
      _ ≤ H * H^2 := mul_le_mul hH2 hk (by positivity) (by positivity)
      _ = H^3 := by ring
  have hden : C * Real.sqrt d ≤ H^9 := by
    calc
      C * Real.sqrt d ≤ H^2 * H^3 :=
        mul_le_mul hc (hsqd.trans hdH) (by positivity) (by positivity)
      _ = H^5 := by ring
      _ ≤ H^9 := pow_le_pow_right₀ hH1 (by norm_num)
  rw [Real.rpow_neg (by positivity : 0 ≤ H), Real.rpow_ofNat, ← one_div]
  exact div_le_div₀ (by positivity) hnum (by positivity) hden

private theorem mix_scale_high {E L F C K B d M N : ℝ}
    (hE : 10^20 ≤ E) (hL : 1 ≤ L) (hF : 1 ≤ F) (hC : 1 ≤ C)
    (hK : 1 ≤ K) (hB : 0 < B) (hd : K ≤ d)
    (hhi : L*F*B ≤ 10^9*C^2)
    (hM : 1/2 ≤ M) (hN : 1/2 ≤ N) (hm : M ≤ 2*E*K) (hn : N ≤ 2*E^100*F*B) :
    4*Real.pi*Real.sqrt (M*L*N)/(C*Real.sqrt d) ≤ E^125 := by
  have hE1 : 1 ≤ E := by linarith
  have hE0 : 0 < E := by linarith
  have hL0 : 0 < L := by linarith
  have hF0 : 0 < F := by linarith
  have hC0 : 0 < C := by linarith
  have hK0 : 0 < K := by linarith
  have hd0 : 0 < d := by linarith
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have hπ : 4*Real.pi ≤ 16 := by linarith [Real.pi_lt_four]
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow, mul_pow (4*Real.pi), Real.sq_sqrt (by positivity),
    mul_pow C, Real.sq_sqrt hd0.le]
  calc
    (4 * Real.pi) ^ 2 * (M * L * N) / (C ^ 2 * d)
      ≤ 16 ^ 2 * ((2 * E * K) * L * (2 * E ^ 100 * F * B)) / (C ^ 2 * K) :=
        div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr)
    _ = 4 * 16 ^ 2 * E ^ 101 * (L * F * B) / C ^ 2 := by
        field_simp; ring
    _ ≤ 4 * 16 ^ 2 * E ^ 101 * (10 ^ 9 * C ^ 2) / C ^ 2 := by gcongr
    _ = (4 * 16 ^ 2 * 10 ^ 9) * E ^ 101 := by
        field_simp
    _ ≤ E * E ^ 101 := by
        have hc : (4 * 16 ^ 2 * 10 ^ 9 : ℝ) ≤ E := by linarith
        gcongr
    _ = E ^ 102 := by ring
    _ ≤ E ^ 250 := pow_le_pow_right₀ hE1 (by norm_num)
    _ = (E ^ 125) ^ 2 := by ring

private theorem mix_scale_factor1 {E L F C K B d s M N : ℝ}
    (hE : 10^20 ≤ E) (hL : 1 ≤ L) (hF : 1 ≤ F) (hC : 1 ≤ C)
    (hK : 1 ≤ K) (hB : 0 < B)
    (hd : K ≤ d) (hd' : d ≤ 2*K) (hs : 1 ≤ s)
    (hlo : C^2 ≤ 10^9*L*F*B)
    (hM : 1/2 ≤ M) (hN : 1/2 ≤ N) (hm : M ≤ 2*E*K) (hn : N ≤ 2*E^100*F*B) :
    let D := 4*Real.pi*Real.sqrt (M*L*N)/(C*Real.sqrt d)
    Real.sqrt d * (max 1 D⁻¹ * Real.sqrt (M*N/(d*s))) ≤
      E^52 * Real.sqrt (K*F*B) := by
  intro D
  have hE1 : 1 ≤ E := by linarith
  have hE0 : 0 < E := by linarith
  have hL0 : 0 < L := by linarith
  have hF0 : 0 < F := by linarith
  have hC0 : 0 < C := by linarith
  have hK0 : 0 < K := by linarith
  have hd0 : 0 < d := by linarith
  have hs0 : 0 < s := by linarith
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have hrew : Real.sqrt d * (max 1 D⁻¹ * Real.sqrt (M*N/(d*s))) =
      max 1 D⁻¹ * (Real.sqrt d * Real.sqrt (M*N/(d*s))) := by ring
  rw [hrew, max_mul_of_nonneg _ _ (by positivity), one_mul]
  refine max_le ?_ ?_
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hd0.le, Real.sq_sqrt (by positivity),
      mul_pow, Real.sq_sqrt (by positivity)]
    have h4 : 4 * E ^ 101 ≤ (E ^ 52) ^ 2 := by
      have hc : (4 : ℝ) ≤ E := by linarith
      calc
        4 * E ^ 101 ≤ E * E ^ 101 := by gcongr
        _ = E ^ 102 := by ring
        _ ≤ E ^ 104 := pow_le_pow_right₀ hE1 (by norm_num)
        _ = (E ^ 52) ^ 2 := by ring
    calc
      d * (M * N / (d * s)) = M * N / s := by field_simp
      _ ≤ M * N := div_le_self (by positivity) hs
      _ ≤ (2 * E * K) * (2 * E ^ 100 * F * B) := by gcongr
      _ = (4 * E ^ 101) * (K * F * B) := by ring
      _ ≤ (E ^ 52) ^ 2 * (K * F * B) := by gcongr
  · apply le_of_sq_le_sq _ (by positivity)
    dsimp only [D]
    rw [inv_div, mul_pow, div_pow, mul_pow C, Real.sq_sqrt hd0.le,
      mul_pow (4 * Real.pi), Real.sq_sqrt (by positivity),
      mul_pow (Real.sqrt d), Real.sq_sqrt hd0.le, Real.sq_sqrt (by positivity),
      mul_pow (E ^ 52), Real.sq_sqrt (by positivity)]
    have hden : L ≤ (4 * Real.pi) ^ 2 * L * s := by
      have hπ1 : 1 ≤ (4 * Real.pi) ^ 2 :=
        one_le_pow₀ (by linarith [Real.pi_gt_three])
      calc
        L = 1 * L * 1 := by ring
        _ ≤ (4 * Real.pi) ^ 2 * L * s := by gcongr
    have h2 : (2 * 10 ^ 9 : ℝ) ≤ (E ^ 52) ^ 2 := by
      calc
        (2 * 10 ^ 9 : ℝ) ≤ E := by linarith
        _ = E ^ 1 := by ring
        _ ≤ E ^ 104 := pow_le_pow_right₀ hE1 (by norm_num)
        _ = (E ^ 52) ^ 2 := by ring
    calc
      C ^ 2 * d / ((4 * Real.pi) ^ 2 * (M * L * N)) * (d * (M * N / (d * s)))
        = C ^ 2 * d / ((4 * Real.pi) ^ 2 * L * s) := by field_simp
      _ ≤ (10 ^ 9 * L * F * B) * (2 * K) / L :=
          div_le_div₀ (by positivity) (by gcongr) hL0 hden
      _ = (2 * 10 ^ 9) * (K * F * B) := by field_simp
      _ ≤ (E ^ 52) ^ 2 * (K * F * B) := by gcongr

private theorem mix_scale_factor2 {E F K B d s M N : ℝ}
    (hE : 10^20 ≤ E) (hF : 1 ≤ F) (hK : 1 ≤ K)
    (hB : 0 < B) (hb : 1 ≤ E^100*B)
    (hd : K ≤ d) (hs : 1 ≤ s)
    (hM : 1/2 ≤ M) (hN : 1/2 ≤ N) (hm : M ≤ 2*E*K) (hn : N ≤ 2*E^100*F*B) :
    1 + Real.sqrt (N/(d*s)) * Real.sqrt (2*M) ≤ E^53 * Real.sqrt (F*B) := by
  have hE1 : 1 ≤ E := by linarith
  have hE0 : 0 < E := by linarith
  have hF0 : 0 < F := by linarith
  have hK0 : 0 < K := by linarith
  have hd0 : 0 < d := by linarith
  have hs0 : 0 < s := by linarith
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have h1 : 1 ≤ (E ^ 53 / 2) * Real.sqrt (F * B) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [one_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hE6 : 1 ≤ E ^ 6 / 4 := by
      have h4 : (4 : ℝ) ≤ E ^ 6 := by
        calc
          (4 : ℝ) ≤ E := by linarith
          _ = E ^ 1 := by ring
          _ ≤ E ^ 6 := pow_le_pow_right₀ hE1 (by norm_num)
      linarith
    calc
      (1 : ℝ) ≤ (E ^ 6 / 4) * (E ^ 100 * B) * F :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hE6 hb) hF
      _ = (E ^ 53 / 2) ^ 2 * (F * B) := by ring
  have h2 : Real.sqrt (N / (d * s)) * Real.sqrt (2 * M) ≤
      (E ^ 53 / 2) * Real.sqrt (F * B) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      mul_pow, Real.sq_sqrt (by positivity)]
    have hds : K ≤ d * s := by
      calc
        K = K * 1 := by ring
        _ ≤ d * s := mul_le_mul hd hs zero_le_one hd0.le
    have hE5 : 8 * E ^ 101 ≤ (E ^ 53 / 2) ^ 2 := by
      have h32 : (32 : ℝ) ≤ E ^ 5 := by
        calc
          (32 : ℝ) ≤ E := by linarith
          _ = E ^ 1 := by ring
          _ ≤ E ^ 5 := pow_le_pow_right₀ hE1 (by norm_num)
      calc
        8 * E ^ 101 = (32 / 4) * E ^ 101 := by ring
        _ ≤ (E ^ 5 / 4) * E ^ 101 := by gcongr
        _ = (E ^ 53 / 2) ^ 2 := by ring
    calc
      N / (d * s) * (2 * M)
        ≤ (2 * E ^ 100 * F * B) / K * (2 * (2 * E * K)) :=
          mul_le_mul (div_le_div₀ (by positivity) hn hK0 hds)
            (by linarith [hm]) (by positivity) (by positivity)
      _ = (8 * E ^ 101) * (F * B) := by field_simp; ring
      _ ≤ (E ^ 53 / 2) ^ 2 * (F * B) := by gcongr
  exact (add_le_add h1 h2).trans_eq (by ring)

theorem mix_scale {H E L F C K B d s M N : ℝ}
    (hE : 10^20 ≤ E) (he : E ≤ H)
    (hL : 1 ≤ L) (hF : 1 ≤ F) (hC : 1 ≤ C) (hc : C ≤ H^2)
    (hK : 1 ≤ K) (hk : K ≤ H^2) (hB : 0 < B) (hb : 1 ≤ E^100*B)
    (hd : K ≤ d) (hd' : d ≤ 2*K) (hs : 1 ≤ s)
    (hlo : C^2 ≤ 10^9*L*F*B) (hhi : L*F*B ≤ 10^9*C^2)
    (hM : 1/2 ≤ M) (hN : 1/2 ≤ N) (hm : M ≤ 2*E*K) (hn : N ≤ 2*E^100*F*B) :
    let D := 4*Real.pi*Real.sqrt (M*L*N)/(C*Real.sqrt d)
    H^(-(9:ℝ)) ≤ D ∧ D ≤ E^125 ∧
    Real.sqrt d * (max 1 D⁻¹ * Real.sqrt (M*N/(d*s)) *
      (1 + Real.sqrt (N/(d*s)) * Real.sqrt (2*M))) ≤
      E^200 * Real.sqrt K * F * B := by
  intro D
  have hE1 : 1 ≤ E := by linarith
  have hE0 : 0 < E := by linarith
  have hF0 : 0 < F := by linarith
  have hK0 : 0 < K := by linarith
  refine ⟨mix_scale_low hE he hL hC hc hK hk hd hd' hM hN,
    mix_scale_high hE hL hF hC hK hB hd hhi hM hN hm hn, ?_⟩
  have hf1 : Real.sqrt d * (max 1 D⁻¹ * Real.sqrt (M*N/(d*s))) ≤
      E^52 * Real.sqrt (K*F*B) :=
    mix_scale_factor1 hE hL hF hC hK hB hd hd' hs hlo hM hN hm hn
  have hf2 : 1 + Real.sqrt (N/(d*s)) * Real.sqrt (2*M) ≤
      E^53 * Real.sqrt (F*B) :=
    mix_scale_factor2 hE hF hK hB hb hd hs hM hN hm hn
  have hsqrt : Real.sqrt (K * F * B) * Real.sqrt (F * B) = Real.sqrt K * F * B := by
    rw [show K * F * B = K * (F * B) by ring, Real.sqrt_mul hK0.le,
      mul_assoc, Real.mul_self_sqrt (by positivity : 0 ≤ F * B), ← mul_assoc]
  rw [← mul_assoc (Real.sqrt d)]
  calc
    (Real.sqrt d * (max 1 D⁻¹ * Real.sqrt (M * N / (d * s)))) *
        (1 + Real.sqrt (N / (d * s)) * Real.sqrt (2 * M))
      ≤ (E ^ 52 * Real.sqrt (K * F * B)) * (E ^ 53 * Real.sqrt (F * B)) :=
        mul_le_mul hf1 hf2 (by positivity) (by positivity)
    _ = E ^ 105 * (Real.sqrt (K * F * B) * Real.sqrt (F * B)) := by ring
    _ = E ^ 105 * (Real.sqrt K * F * B) := by rw [hsqrt]
    _ ≤ E ^ 200 * (Real.sqrt K * F * B) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hE1 (by norm_num)) (by positivity)
    _ = E ^ 200 * Real.sqrt K * F * B := by ring

end BB.First
end

end

/- MixKlo -/
section

/-! Identification of the mixed-term Kloosterman sum `mixKlo` with the
normalized geometric term `geomTerm` from `Dyadic2kLitHighModulusGhClosure.Part003`. -/

open Finset Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section
namespace BB.First

private lemma zmod_inv_unit {q : ℕ} (w : (ZMod q)ˣ) :
    ((w : ZMod q)⁻¹) = (↑w⁻¹ : ZMod q) := by
  have h := ZMod.mul_inv_of_unit (w : ZMod q) w.isUnit
  calc
    (w : ZMod q)⁻¹ = 1 * (w : ZMod q)⁻¹ := (one_mul _).symm
    _ = ((↑w⁻¹ : ZMod q) * (w : ZMod q)) * (w : ZMod q)⁻¹ := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    _ = (↑w⁻¹ : ZMod q) * ((w : ZMod q) * (w : ZMod q)⁻¹) := mul_assoc _ _ _
    _ = (↑w⁻¹ : ZMod q) := by rw [h, mul_one]

theorem mix_klo {d s y : ℕ} (hd : 0 < d) (hs : 0 < s) (hy : 0 < y)
    {τ : ℤ} (hτ : |τ| = 1) (ε : ℤ) (m n : ℕ) :
    (if (s*y).Coprime d then
       mixKlo d (s*y) (τ*m) (ε*n) / ((s*y:ℕ):ℂ) else 0) =
      (Real.sqrt d : ℂ) * geomTerm d s y (τ*ε) (fun _ => 1) m n := by
  by_cases hcop : (s * y).Coprime d
  · have hsy : s * y ≠ 0 := Nat.mul_ne_zero hs.ne' hy.ne'
    have : NeZero (s * y) := ⟨hsy⟩
    have hd_cop : d.Coprime (s * y) := hcop.symm
    have hsqrt : (Real.sqrt d : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne'
    rw [ite_eq_left hcop, geomTerm, dite_eq_left ⟨hd_cop, hsy⟩]
    dsimp only
    rw [one_mul, Complex.ofReal_mul, Complex.ofReal_natCast,
      ← mul_div_assoc, mul_comm (Real.sqrt d : ℂ), mul_div_mul_right _ _ hsqrt]
    congr 1
    let u_d : (ZMod (s * y))ˣ := ZMod.unitOfCoprime d hd_cop
    have hmix : mixKlo d (s * y) (τ * m) (ε * n) =
        kloostermanSum (s * y) ((τ * m : ℤ) : ZMod (s * y))
          ((↑u_d⁻¹ : ZMod (s * y)) * ((ε * n : ℤ) : ZMod (s * y))) := by
      unfold mixKlo kloostermanSum
      rw [dite_eq_left hsy]
      refine sum_congr rfl fun x _ => ?_
      rw [BB.Second.phase_eq]
      have harg : (((x.val.val : ℤ) * d : ℤ) : ZMod (s * y)) =
          ((x * u_d : (ZMod (s * y))ˣ) : ZMod (s * y)) := by
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.coe_unitOfCoprime]
      rw [harg, zmod_inv_unit (x * u_d), mul_inv_rev, Units.val_mul, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [hmix]
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hτ with rfl | rfl
    · congr 1 <;> push_cast <;> ring
    · let negOne : (ZMod (s * y))ˣ := ⟨-1, -1, by ring, by ring⟩
      have htr := kloostermanSum_transfer_unit (s * y) (m : ZMod (s * y))
        ((↑u_d⁻¹ : ZMod (s * y)) * ((ε * n : ℤ) : ZMod (s * y))) negOne
      have hm_eq : (((-1 : ℤ) * (m : ℤ) : ℤ) : ZMod (s * y)) =
          (negOne : ZMod (s * y)) * (m : ZMod (s * y)) := by
        change (((-1 : ℤ) * (m : ℤ) : ℤ) : ZMod (s * y)) = (-1 : ZMod (s * y)) * (m : ZMod (s * y))
        push_cast
        ring
      have hn_eq : (negOne : ZMod (s * y)) *
            ((↑u_d⁻¹ : ZMod (s * y)) * ((ε * n : ℤ) : ZMod (s * y))) =
          (↑u_d⁻¹ : ZMod (s * y)) * ((((-1 : ℤ) * ε : ℤ) : ZMod (s * y)) * (n : ZMod (s * y))) := by
        change (-1 : ZMod (s * y)) * ((↑u_d⁻¹ : ZMod (s * y)) * ((ε * n : ℤ) : ZMod (s * y))) = _
        push_cast
        ring
      rw [hm_eq, ← htr, hn_eq]
  · have hcop' : ¬ (d.Coprime (s * y) ∧ s * y ≠ 0) := fun h => hcop h.1.symm
    rw [ite_eq_right hcop, geomTerm, dite_eq_right hcop', mul_zero]

end BB.First
end

end

/- MixBox -/
section

/-! Apply the spectral inequality before summing the dyadic boxes. -/
open Finset Filter BB.Spectrum BB.Profile
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section
namespace BB.First

variable {H L F C K d s M₀ Y₀ : ℕ} {B v : ℝ} {t τ σ : ℤ}

lemma mix_level (h : MixRange H L F C K d M₀ Y₀ B) (hs : s ≤ 2*K) :
    ((d*s:ℕ):ℝ) ≤ (H:ℝ)^(1/2:ℝ) := by
  refine le_trans ?_ h.lev
  have h' : d*s ≤ 4*K^2 := (Nat.mul_le_mul h.ku hs).trans_eq (by ring)
  exact_mod_cast h'

lemma mix_box (he : MixAmbient H) (hsp : ArrayAt H (1/100000:ℝ))
    (h : MixRange H L F C K d M₀ Y₀ B) (hs : s ≤ 2*K) (ho : Odd s)
    (hc : L.Coprime s) (hd : d.Coprime s) (ht : |t| = 1) (hτ : |τ| = 1) (hσ : |σ| = 1)
    {S T : Finset ℕ} (hh : T ⊆ Icc 1 (F*Y₀)) {M N : ℝ}
    (hm : M ≤ (M₀:ℝ)) (hn : N ≤ ((F*Y₀:ℕ):ℝ))
    (hS : freqBox S M) (hT : freqBox T N) :
    ‖∑ m ∈ S, ∑ n ∈ T,
      mixCoeff F K Y₀ d v B σ n * mixLine C K d s (τ*m) ((L:ℤ)*t*σ*n)‖ ≤
      mixE H ^ 2 * mixE H * (H:ℝ)^(1/4+1/100000:ℝ) *
        (mixE H^200 * Real.sqrt K * F * B) := by
  have hH : 0 < H := by have := he.big; omega
  have hL : 0 < L := by have := h.HL; omega
  have hz := mix_scale (d:=(d:ℝ)) (s:=(s:ℝ)) he.large he.small
    (by exact_mod_cast hL) (by exact_mod_cast h.Fp) (by exact_mod_cast h.Cp)
    (by exact_mod_cast h.Ch) (by exact_mod_cast h.Kp) (by exact_mod_cast h.Kh)
    h.Bp h.Bo (by exact_mod_cast h.kl) (by exact_mod_cast h.ku) (by exact_mod_cast ho.pos)
    h.lo h.hi hS.1 hT.1 (hm.trans h.m') (hn.trans h.n')
  have hm' : M ≤ (H:ℝ)^10 := hm.trans (by exact_mod_cast h.m)
  have hn' : N ≤ (H:ℝ)^10 := hn.trans (by exact_mod_cast h.n)
  have hcoeff (n : ℕ) (hn : n ∈ T) : ‖mixCoeff F K Y₀ d v B σ n‖ ≤ mixE H ^ 2 := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp (hh hn)
    exact he.coeff _ _ _ _ _ _ _ _ h.Kp h.kl h.ku hl (hu.trans h.n)
  refine (mix_array (Z:=mixE H ^ 2) (@mix_klo) he.reg he.pos.le hsp h.Cp h.Kp
    h.odd ho hd hL h.LH (mix_level h hs) (h.cop.mul_right hc) ht hτ hσ hz.1
    (hz.2.1.trans (mixD_le hH)) hm' hn' hS hT _ hcoeff (by positivity)).trans ?_
  exact mul_le_mul_of_nonneg_left hz.2.2 (by have := he.pos; positivity)

lemma mix_piece :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K d s M₀ Y₀ : ℕ} {B v : ℝ} {t τ σ : ℤ},
    MixRange H L F C K d M₀ Y₀ B → s ≤ 2*K → Odd s → L.Coprime s → d.Coprime s →
    |t| = 1 → |τ| = 1 → |σ| = 1 →
    ‖mixPiece L F C K t v B d s M₀ Y₀ τ σ‖ ≤
      mixE H ^ 204 * (H:ℝ)^(1/4+1/100000:ℝ) * Real.sqrt K * F * B := by
  filter_upwards [mix_ambient,array_input (1/100000) (by norm_num),
    dyad_Icc (1/10^9) (by positivity)] with H he hsp hdy
  intro L F C K d s M₀ Y₀ B v t τ σ h hs ho hc hd ht hτ hσ
  rw [mixPiece]
  have he' := he.pos
  have hb := h.Bp
  refine le_trans (hdy (E:=mixE H ^ 2 * mixE H * (H:ℝ)^(1/4+1/100000:ℝ) *
    (mixE H^200 * Real.sqrt K * F * B)) h.m h.n (by positivity) ?_) ?_
  · exact fun S _ T hh _ _ hm hn hS hT =>
      mix_box he hsp h hs ho hc hd ht hτ hσ hh hm hn hS hT
  · exact le_of_eq (by rw [← mixE]; ring)

end BB.First

end

end
