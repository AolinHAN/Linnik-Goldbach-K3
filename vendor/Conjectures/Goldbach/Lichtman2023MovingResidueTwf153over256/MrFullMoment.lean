import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrFullMomentDefs
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MomentFinal

/-!
Adapted from MomentSmall in PortWangSieveSbbSameBandPairLowerPremise.
Small-scale moment bound via Schwartz Fourier decay of the modulated test window.
Adapted from Goldbach-Proofs (Apache-2.0), source modules
Dyadic2kLitHighModulusGhClosure.Part014 (original dispersion estimates by logtrusoul)
and PortWangSieveSbbSameBandPairLowerPremise.Separate.
-/

open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped FourierTransform SchwartzMap
noncomputable section
open private BB.Rates.pulse_bound from
  Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MomentFinal
open BB.Rates (pulse moment)
namespace MR.Rates

private theorem sum_le_of_card_le {α : Type*} (T : Finset α) (g : α → ℝ) {U W : ℝ}
    (hU : 0 ≤ U) (hW : (T.card : ℝ) ≤ W) (hg : ∀ i ∈ T, g i ≤ U) :
    (∑ i ∈ T, g i) ≤ W * U :=
  (Finset.sum_le_sum hg).trans <| by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hW hU

private theorem moment_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ} {H M N Q R A K : ℕ},
      Fit ε H M N Q R A K →
      ∀ (L : ℕ) (t : ℤ) (v B : ℝ) (_hBpos : 0 < B) (S : Finset ℕ) (b : ℕ → ℂ),
      (∀ d ∈ S, K ≤ d ∧ d ≤ 2 * K) →
      (∀ d ∈ S, ‖b d‖ ≤ 1) →
      moment L (N / Q) (N * A) (N * R) K t v B S b ≤
        C * (1 + |v|) ^ (2 * (k + 2)) * (H : ℝ) * (B ^ (2 * (k + 2))) *
          (N * A : ℕ) * (N * R : ℕ) * (K : ℝ) ^ 2 := by
  obtain ⟨c₀, hc₀, hpulse⟩ := BB.Rates.pulse_bound k
  refine ⟨48 * c₀ ^ 2, by positivity, ?_⟩
  intro ε H M N Q R A K hFit L t v B hBpos S b hS hb
  have hMpos : 0 < M := hFit.mp
  have hNpos : 0 < N := hFit.np
  have hRpos : 0 < R := hFit.rp
  have hKpos : 0 < K := hFit.kp
  let P : ℝ := c₀ * (1 + |v|) ^ (k + 2) * B ^ (k + 2)
  have hP0 : 0 ≤ P := by positivity
  have hScard : (S.card : ℝ) ≤ 2 * (K : ℝ) := by
    have hsub : S ⊆ Icc K (2 * K) := fun d hd => mem_Icc.mpr (hS d hd)
    have hc : S.card ≤ 2 * K := by
      have := Finset.card_le_card hsub
      rw [Nat.card_Icc] at this
      omega
    exact (Nat.cast_le.mpr hc).trans_eq (by push_cast; ring)
  have hCcard : ((Icc (N * R) (4 * (N * R))).card : ℝ) ≤ 4 * (N * R : ℕ) := by
    have hNR : 0 < N * R := Nat.mul_pos hNpos hRpos
    have hc : (Icc (N * R) (4 * (N * R))).card ≤ 4 * (N * R) := by
      rw [Nat.card_Icc]
      omega
    exact (Nat.cast_le.mpr hc).trans_eq (by rw [Nat.cast_mul, Nat.cast_ofNat])
  have hVcard : ((Ioc (N * A) (4 * (N * A))).card : ℝ) ≤ 3 * (N * A : ℕ) := by
    have hc : (Ioc (N * A) (4 * (N * A))).card ≤ 3 * (N * A) := by
      rw [Nat.card_Ioc]
      omega
    exact (Nat.cast_le.mpr hc).trans_eq (by rw [Nat.cast_mul, Nat.cast_ofNat])
  have hFcard : ((Icc 1 (N / Q)).card : ℝ) ≤ (H : ℝ) := by
    have hNH : N ≤ H := (Nat.le_mul_of_pos_left N hMpos).trans hFit.mu
    have hc : (Icc 1 (N / Q)).card ≤ H := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      exact (Nat.div_le_self N Q).trans hNH
    exact Nat.cast_le.mpr hc
  let Z : ℝ := 4 * P ^ 2 * (K : ℝ) ^ 2
  have hZ0 : 0 ≤ Z := by positivity
  have hinner (f x c : ℕ) : ‖∑ d ∈ S, b d * pulse L K t v B f x c d‖ ^ 2 ≤ Z := by
    have hsum : ‖∑ d ∈ S, b d * pulse L K t v B f x c d‖ ≤ (2 * (K : ℝ)) * P := by
      refine (norm_sum_le _ _).trans ?_
      refine sum_le_of_card_le S _ hP0 hScard fun d hd => ?_
      rw [norm_mul]
      have hd' := hS d hd
      have hp := hpulse L K t v B f x c d hKpos hd'.1 hd'.2 hBpos
      calc
        ‖b d‖ * ‖pulse L K t v B f x c d‖ ≤ 1 * P :=
          mul_le_mul (hb d hd) hp (norm_nonneg _) zero_le_one
        _ = P := one_mul P
    calc
      ‖∑ d ∈ S, b d * pulse L K t v B f x c d‖ ^ 2
          ≤ ((2 * (K : ℝ)) * P) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsum 2
      _ = Z := by dsimp only [Z]; ring
  unfold moment
  change (∑ f ∈ Icc 1 (N / Q), ∑ x ∈ Ioc (N * A) (4 * (N * A)),
    ∑ c ∈ Icc (N * R) (4 * (N * R)),
      ‖∑ d ∈ S, b d * pulse L K t v B f x c d‖ ^ 2) ≤ _
  have h1 : ∀ f x, (∑ c ∈ Icc (N * R) (4 * (N * R)),
      ‖∑ d ∈ S, b d * pulse L K t v B f x c d‖ ^ 2) ≤ (4 * (N * R : ℕ)) * Z :=
    fun f x => sum_le_of_card_le _ _ hZ0 hCcard fun c _ => hinner f x c
  have h2 : ∀ f, (∑ x ∈ Ioc (N * A) (4 * (N * A)), ∑ c ∈ Icc (N * R) (4 * (N * R)),
      ‖∑ d ∈ S, b d * pulse L K t v B f x c d‖ ^ 2) ≤
        (3 * (N * A : ℕ)) * ((4 * (N * R : ℕ)) * Z) :=
    fun f => sum_le_of_card_le _ _ (by positivity) hVcard fun x _ => h1 f x
  have h3 : (∑ f ∈ Icc 1 (N / Q), ∑ x ∈ Ioc (N * A) (4 * (N * A)),
      ∑ c ∈ Icc (N * R) (4 * (N * R)),
        ‖∑ d ∈ S, b d * pulse L K t v B f x c d‖ ^ 2) ≤
          (H : ℝ) * ((3 * (N * A : ℕ)) * ((4 * (N * R : ℕ)) * Z)) :=
    sum_le_of_card_le _ _ (by positivity) hFcard fun f _ => h2 f
  refine h3.trans_eq ?_
  dsimp only [Z, P]
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (k + 2) 2]
  ring

private theorem frequency_scale {ε H L T v v' : ℝ} (hH : 16 ≤ H)
    (hL : L ≤ H ^ (1 + 0.30*ε : ℝ))
    (hreg : (H^(-(1/10^18:ℝ)) ≤ T ∧ T ≤ 16 ∧ v' = v) ∨
      (16*H < L ∧ T = L/H ∧ v' = T*v)) :
    0 < T ∧ T ≤ H^(|ε|+2:ℝ) ∧
      (1+|v'|) / T ≤ (1+|v|) * H^(1/10^18:ℝ) := by
  have hH' : 1 ≤ H := by linarith
  have hHp := zero_lt_one.trans_le hH'
  have hζ : 1 ≤ H^(1/10^18:ℝ) := Real.one_le_rpow hH' (by norm_num)
  rcases hreg with ⟨hT,hu,rfl⟩ | ⟨hl,ht,rfl⟩
  · have ht := (Real.rpow_pos_of_pos hHp _).trans_le hT
    refine ⟨ht,hu.trans (hH.trans (Real.self_le_rpow_of_one_le hH' ?_)), ?_⟩
    · linarith [abs_nonneg ε]
    · rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.rpow_neg hHp.le] at hT
      exact (inv_le_comm₀ ht (Real.rpow_pos_of_pos hHp _)).mpr hT
  · have ht1 : 1 ≤ T := by rw [ht, le_div_iff₀ hHp]; linarith
    have htp := zero_lt_one.trans_le ht1
    refine ⟨htp, ?_, ?_⟩
    · rw [ht]
      exact (div_le_self (by linarith) hH').trans
        (hL.trans (Real.rpow_le_rpow_of_exponent_le hH' (by
          linarith [le_abs_self ε, abs_nonneg ε])))
    · rw [abs_mul, abs_of_pos htp, div_le_iff₀ htp]
      exact (show 1 + T * |v| ≤ (1+|v|)*T by nlinarith).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hζ) htp.le)

private theorem small_loss {ε H B T v v' C : ℝ} {j m : ℕ} (hH : 16 ≤ H)
    (hc : C ≤ H) (hc0 : 0 < C) (hb : B ≤ H^(-(1/10000000:ℝ))) (hb0 : 0 < B)
    (ht : 0 < T) (htu : T ≤ H^(|ε|+2:ℝ))
    (hv : (1+|v'|) / T ≤ (1+|v|) * H^(1/10^18:ℝ))
    (hj : (2*(|ε|+2)+4)*10^8 ≤ (j:ℝ)) (hm : j ≤ m) :
    T^2 * (C * (1+|v'|)^j * H * (B/T)^j) ≤ (1+|v|)^m * H^(-(1/100000:ℝ)) := by
  have hH' : 1 ≤ H := by linarith
  have hHp := zero_lt_one.trans_le hH'
  let γ : ℝ := 1/10^18 - 1/10000000
  have hx : (1+|v'|) * (B/T) ≤ (1+|v|)*H^γ := by
    dsimp only [γ]
    rw [sub_eq_add_neg, Real.rpow_add hHp, ← mul_assoc]
    convert mul_le_mul hv hb hb0.le (by positivity) using 1
    ring
  have hh : T^2 * (C*H) * (H^γ)^j ≤ H^(-(1/100000:ℝ)) := by
    calc
      _ ≤ (H^(|ε|+2:ℝ))^2 * (H*H) * (H^γ)^j := by gcongr
      _ = H^((|ε|+2)*2+2+γ*(j:ℝ)) := by
        rw [← Real.rpow_mul_natCast hHp.le, ← Real.rpow_mul_natCast hHp.le,
          ← sq H, ← Real.rpow_two H, ← Real.rpow_add hHp, ← Real.rpow_add hHp]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hH' (by
        dsimp only [γ]
        linarith [abs_nonneg ε])
  calc
    _ = T^2 * (C*H) * ((1+|v'|) * (B/T))^j := by rw [mul_pow]; ring
    _ ≤ T^2 * (C*H) * ((1+|v|)*H^γ)^j := by gcongr
    _ = (1+|v|)^j * (T^2 * (C*H) * (H^γ)^j) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg v)) hm)
      hh (by positivity) (by positivity)

theorem moment_all_of_scaled {ε : ℝ} (hm : ScaledMoment ε) : FullMoment ε := by
  obtain ⟨m,hM⟩ := hm
  obtain ⟨k,hk⟩ := exists_nat_gt ((2*(|ε|+2)+4)*10^8 : ℝ)
  let j := 2 * (k+2)
  have hj : (2*(|ε|+2)+4)*10^8 ≤ (j:ℝ) := hk.le.trans (by
    exact_mod_cast (show k ≤ j by unfold j; omega))
  obtain ⟨C,hc0,hc⟩ := moment_bound k
  obtain ⟨N₀,hN₀⟩ := exists_nat_ge C
  refine ⟨max m j, ?_⟩
  filter_upwards [hM, eventually_ge_atTop 16, eventually_ge_atTop N₀] with H hH h16 hu
  have hC := hN₀.trans (Nat.cast_le.mpr hu)
  have hH16 : (16:ℝ) ≤ H := by exact_mod_cast h16
  intro M N Q R A K L hf hL hl t ht T v v' hreg S b hS hb
  by_cases hB : (H:ℝ)^(-(1/10000000:ℝ)) ≤ (Q:ℝ)*R^2/M
  · refine (hH hf hL hl hB t ht T v v' hreg S b hS hb).trans ?_
    have hw : (1+|v|)^m ≤ (1+|v|)^(max m j) :=
      pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) (le_max_left m j)
    gcongr
  · have hreg' : ((H:ℝ)^(-(1/10^18:ℝ)) ≤ T ∧ T ≤ 16 ∧ v'=v) ∨
        (16*(H:ℝ) < L ∧ T = (L:ℝ)/H ∧ v'=T*v) := by
      rcases hreg with h | ⟨h,hh⟩
      · exact Or.inl h.2
      · exact Or.inr ⟨by exact_mod_cast h,hh⟩
    obtain ⟨htp,htu,hv⟩ := frequency_scale hH16 hl hreg'
    have hbp : 0 < (Q:ℝ)*R^2/M :=
      div_pos (mul_pos (by exact_mod_cast hf.qp) (pow_pos (by exact_mod_cast hf.rp) _))
        (by exact_mod_cast hf.mp)
    have hraw := hc hf L t v' _ (div_pos hbp htp) S b
      (fun d hd => ⟨(hS d hd).1,(hS d hd).2.1⟩) hb
    have hsmall := small_loss hH16 hC hc0 (le_of_not_ge hB) hbp htp htu hv hj
      (le_max_right m j)
    refine (mul_le_mul_of_nonneg_left hraw (sq_nonneg T)).trans ?_
    rw [← mul_assoc (T^2), ← mul_assoc (T^2), ← mul_assoc (T^2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (sq_nonneg _)

end MR.Rates
end
