import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MZeroZeroPair
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSpecDefs

/-!
Adapted from MCutInner.lean and MixCut.lean in
PortWangSieveSbbSameBandPairLowerPremise (Goldbach-Proofs, Apache-2.0).
The punctured sum gains any prescribed power of B when the width is small.
The constant mode offsets the modulation cost with the same power.
-/

open Filter Finset BB BB.First BB.Second
open scoped FourierTransform SchwartzMap
noncomputable section
namespace MR.First

theorem hConst_decay (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {K d : ℕ}, 0 < K → K ≤ d → ∀ v : ℝ,
      ‖hConst K v d‖ * (1+|v|)^k ≤ D := by
  obtain ⟨D,hD,hψ⟩ := schwartz_decay Separate.ψ k
  refine ⟨D,hD,?_⟩
  intro K d hK hd v
  have hw : 1 ≤ (d:ℝ)/K := (one_le_div (by positivity : 0 < (K:ℝ))).mpr (by exact_mod_cast hd)
  have hv : |v| ≤ |0-v*((d:ℝ)/K)| := by
    rw [zero_sub, abs_neg, abs_mul, abs_of_pos (zero_lt_one.trans_le hw)]
    exact le_mul_of_one_le_right (abs_nonneg _) hw
  rw [hConst, Separate.test_fourier]
  exact le_trans (by gcongr) (hψ (0-v*((d:ℝ)/K)))

private theorem small_modes (k : ℕ) (hk : 2 ≤ k) :
    ∃ A : ℝ, 0 < A ∧ ∀ {c : ℕ} [NeZero c] {B : ℝ}, 0 < B →
      ∀ (x : (ZMod c)ˣ) (n : ℤ) (d : ℕ) (v w : ℝ), 1 ≤ w → w ≤ 2 →
        ‖hSum (Separate.test (v*w)) B n c x d‖ ≤ A*(1+|v|)^k*B^k := by
  let W := fun m : ℤ => (|(m:ℝ)|^2)⁻¹
  have hw (m : ℤ) : 0 ≤ W m := by unfold W; positivity
  have hw' : Summable W := summable_inv_sq
  have hwp : 0 ≤ ∑' m, W m := tsum_nonneg hw
  obtain ⟨A,hA,hdec⟩ := test_decay k
  refine ⟨(1+∑' m, W m)*A, by positivity, ?_⟩
  intro c _ B hB x n d v w hw₁ hw₂
  let f := fun m : ℤ => if m = 0 then (0 : ℂ) else
    𝓕 (Separate.test (v*w) : ℝ → ℂ) ((m:ℝ)/B) * Second.phase c (n*m) ((x.val.val:ℤ)*d)
  let D := A*(1+|v|)^k*B^k
  have hD : 0 ≤ D := by unfold D; positivity
  have hf (m : ℤ) : ‖f m‖ ≤ W m * D := by
    by_cases hm : m = 0
    · rw [show f m = 0 by simp [f,hm], norm_zero]
      exact mul_nonneg (hw m) hD
    have h1 : 1 ≤ |(m:ℝ)| := by
      exact_mod_cast (show (1:ℤ) ≤ |m| by have := abs_pos.mpr hm; omega)
    have h2 : |(m:ℝ)|^2 ≤ (1+|(m:ℝ)/B|)^k*B^k := by
      refine (pow_le_pow_right₀ h1 hk).trans ?_
      rw [← mul_pow, abs_div, abs_of_pos hB, add_mul, div_mul_cancel₀ _ hB.ne']
      exact pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left (by positivity)) _
    have he : ‖f m‖ = ‖𝓕 (Separate.test (v*w) : ℝ → ℂ) ((m:ℝ)/B)‖ := by
      simp [f, hm, Second.phase_eq, ZMod.stdAddChar_apply]
    rw [he, show W m = (|(m:ℝ)|^2)⁻¹ from rfl,
      le_inv_mul_iff₀ (by have := zero_lt_one.trans_le h1; positivity), mul_comm]
    refine (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hdec v w hw₁ hw₂ ((m:ℝ)/B)) (by positivity)
  have hs := (hw'.mul_right D).of_nonneg_of_le (fun _ => norm_nonneg _) hf
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hf (hw'.mul_right D)).trans ?_)
  rw [tsum_mul_right]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hD).trans_eq
    (by unfold D; ring)

private theorem inner_small (k : ℕ) (hk : 2 ≤ k) :
    ∃ A : ℝ, 0 < A ∧ ∀ {K c d : ℕ} {v B : ℝ}, 0 < K → 0 < B → K ≤ d → d ≤ 2*K →
      ∀ (L : ℕ) (t : ℤ) (f : ℕ) (m : ℤ), ‖mixInner L K t v B f c d m‖ ≤
        (c : ℝ) * (A*(1+|v|)^k*B^k) := by
  obtain ⟨A,hA,h⟩ := small_modes k hk
  refine ⟨A,hA,?_⟩
  intro K c d v B hK hB hd hd' L t f m
  by_cases hc : c = 0
  · simp [mixInner,hc]
  let : NeZero c := ⟨hc⟩
  have hw₁ : 1 ≤ (d:ℝ)/K := (one_le_div (by positivity : 0 < (K:ℝ))).mpr (by exact_mod_cast hd)
  have hw₂ : (d:ℝ)/K ≤ 2 := (div_le_iff₀ (by positivity : 0 < (K:ℝ))).mpr (by exact_mod_cast hd')
  simp only [mixInner, dite_eq_left hc]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => A*(1+|v|)^k*B^k) ?_).trans ?_)
  · intro x _
    rw [norm_mul, AddChar.norm_apply, one_mul]
    exact h hB x _ d v _ hw₁ hw₂
  rw [sum_const, nsmul_eq_mul, card_univ, ZMod.card_units_eq_totient]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le c) (by positivity)

private theorem nz_card (M : ℕ) : (nz M).card = 2*M := by
  rw [nz, card_erase_of_mem (mem_Icc.mpr ⟨by omega, by omega⟩), Int.card_Icc]
  omega

private theorem open_small (k : ℕ) (hk : 2 ≤ k) :
    ∃ A : ℝ, 0 < A ∧ ∀ {L F C K : ℕ} {t : ℤ} {v B : ℝ} {d d' M₀ : ℕ},
      0 < K → 0 < B → K ≤ d → d ≤ 2*K →
      ‖mixOpen L F C K t v B d d' M₀‖ ≤
        A*(1+|v|)^k*((F:ℝ)*C*M₀*B^k) := by
  obtain ⟨Ai,hAi,hi⟩ := inner_small k hk
  obtain ⟨Cg,hCg,hg⟩ := Wc_norm_bound
  refine ⟨16*Cg*Ai, by positivity, ?_⟩
  intro L F C K t v B d d' M₀ hK hB hd hd'
  let E := Ai*(1+|v|)^k*B^k
  have hE : 0 ≤ E := by unfold E; positivity
  unfold mixOpen
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ =>
      (8*(C:ℝ))*((2*(M₀:ℝ))*(Cg*E))) ?_).trans ?_)
  · intro f _
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ =>
        (2*(M₀:ℝ))*(Cg*E)) ?_).trans ?_)
    · intro c hc
      have hc0 : c ≠ 0 := by
        have := (mem_Icc.mp hc).1
        omega
      split_ifs
      · refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => Cg*E) ?_).trans ?_)
        · intro m _
          rw [norm_mul]
          refine (mul_le_mul (hg C K c m) (hi hK hB hd hd' L t f m)
            (norm_nonneg _) (by positivity)).trans_eq ?_
          rw [← mul_assoc, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hc0)]
        · rw [sum_const, nsmul_eq_mul, nz_card, Nat.cast_mul, Nat.cast_ofNat]
      · rw [norm_zero]
        positivity
    · rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat]
  · rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    exact le_of_eq (by unfold E; ring)

private theorem tiny_of_exp (k : ℕ) (hk : 2 ≤ k) (he : (1/10000000:ℝ)*k = (6:ℝ)) :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K : ℕ} {B U₀ : ℝ} {t : ℤ} {d d' : ℕ},
      Scales H L F C K B U₀ → B ≤ (H:ℝ)^(-(1/10000000:ℝ)) →
      K ≤ d → d ≤ 2*K → K ≤ d' → ∀ v : ℝ,
      ‖hConst K v d'‖ * ‖mixOpen L F C K t v B d d' ⌈(H:ℝ)^(1/10^9:ℝ)*K⌉₊‖ ≤ B := by
  obtain ⟨A,hA,hopen⟩ := open_small k hk
  obtain ⟨D,hD,hconst⟩ := hConst_decay k
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (D*A)] with H hH
  intro L F C K B U₀ t d d' s hB hd hd₁ hd' v
  have hH₁ : (1:ℝ) ≤ H := by exact_mod_cast s.pos
  have hH₀ : (0:ℝ) < H := zero_lt_one.trans_le hH₁
  have hb := s.bp
  have hF : (F:ℝ) ≤ H := by exact_mod_cast s.fh
  have hC : (C:ℝ) ≤ H := by exact_mod_cast s.ch
  have hK : (K:ℝ) ≤ H := by exact_mod_cast s.kh
  let M := ⌈(H:ℝ)^(1/10^9:ℝ)*(K:ℝ)⌉₊
  have hM : (M:ℝ) ≤ (H:ℝ)^2 := by
    have hr : (H:ℝ)^(1/10^9:ℝ) ≤ H := Real.rpow_le_self_of_one_le hH₁ (by norm_num)
    have hm : M ≤ H^2 := Nat.ceil_le.mpr (by push_cast; rw [sq]; gcongr)
    exact_mod_cast hm
  have hpow : B^k ≤ ((H:ℝ)^6)⁻¹ := by
    refine (pow_le_pow_left₀ hb.le hB k).trans_eq ?_
    rw [← Real.rpow_mul_natCast hH₀.le, neg_mul, he, Real.rpow_neg hH₀.le,
      ← Real.rpow_natCast]
    norm_num
  have hmix := hopen (L:=L) (F:=F) (C:=C) (d':=d') (v:=v) (t:=t) (M₀:=M)
    s.kp s.bp hd hd₁
  refine (mul_le_mul_of_nonneg_left hmix (norm_nonneg _)).trans ?_
  calc
    _ = (‖hConst K v d'‖ * (1+|v|)^k) * A * ((F:ℝ)*C*M*B^k) := by ring
    _ ≤ D*A*((F:ℝ)*C*M*B^k) := by gcongr; exact hconst s.kp hd' v
    _ ≤ (H:ℝ) * ((H:ℝ)*H*(H:ℝ)^2*((H:ℝ)^6)⁻¹) := by gcongr
    _ = 1/(H:ℝ) := by field_simp
    _ ≤ B := (div_le_iff₀ hH₀).mpr (by rw [mul_comm]; exact s.xb)

theorem mixed_tiny :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K : ℕ} {B U₀ : ℝ} {t : ℤ} {d d' : ℕ},
      Scales H L F C K B U₀ → B ≤ (H:ℝ)^(-(1/10000000:ℝ)) →
      K ≤ d → d ≤ 2*K → K ≤ d' → ∀ v : ℝ,
      ‖hConst K v d'‖ * ‖mixOpen L F C K t v B d d' ⌈(H:ℝ)^(1/10^9:ℝ)*K⌉₊‖ ≤ B :=
  tiny_of_exp 60000000 (by decide) (by norm_num)

end MR.First
end
