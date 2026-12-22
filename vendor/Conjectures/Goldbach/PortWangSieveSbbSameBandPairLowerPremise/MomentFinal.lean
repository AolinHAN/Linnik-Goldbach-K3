import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MomentIndex
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MomentGood

/- MomentSmall -/
section

/-!
Small-scale moment bound via Schwartz Fourier decay of the modulated test window.
Adapted from Goldbach-Proofs (Apache-2.0), source modules
Dyadic2kLitHighModulusGhClosure.Part014 (original dispersion estimates by logtrusoul)
and PortWangSieveSbbSameBandPairLowerPremise.Separate.
-/

open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped FourierTransform SchwartzMap
noncomputable section
namespace BB.Rates

private theorem test_fourier_shift (w x : ℝ) :
    𝓕 (BB.Separate.test w : ℝ → ℂ) x = 𝓕 (BB.Separate.ψ : ℝ → ℂ) (x - w) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [smul_eq_mul, BB.Separate.test_apply, crossCuspExp]
  rw [mul_comm (BB.Separate.ψ t), ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem psi_rapid (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, (1 + |y|) ^ n * ‖𝓕 (BB.Separate.ψ : ℝ → ℂ) y‖ ≤ C := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n, 0))
    (k := n) (n := 0) le_rfl le_rfl (𝓕 BB.Separate.ψ)
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, SchwartzMap.fourier_coe] at h
  exact ⟨_, lt_of_lt_of_le zero_lt_one (le_max_left 1 _),
    fun y => (h y).trans (le_max_right 1 _)⟩

private theorem test_weighted_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : ℝ}, 0 ≤ w → w ≤ 2 → ∀ (v B : ℝ) (j : ℤ),
      0 < B → j ≠ 0 →
      ‖𝓕 (BB.Separate.test (v * w) : ℝ → ℂ) ((j : ℝ) / B)‖ ≤
        C * (1 + |v|) ^ (k + 2) * B ^ (k + 2) * (|(j : ℝ)| ^ (2 : ℕ))⁻¹ := by
  obtain ⟨c, hc, hψ⟩ := psi_rapid (k + 2)
  refine ⟨2 ^ (k + 2) * c, by positivity, ?_⟩
  intro w hw0 hw2 v B j hB hj
  let x : ℝ := (j : ℝ) / B
  let y : ℝ := x - v * w
  have hj1 : (1 : ℝ) ≤ |(j : ℝ)| := by
    have : (1 : ℤ) ≤ |j| := Int.one_le_abs hj
    exact_mod_cast this
  have hjpos : 0 < |(j : ℝ)| := zero_lt_one.trans_le hj1
  have htri : 1 + |x| ≤ 2 * (1 + |v|) * (1 + |y|) := by
    have ha := abs_add_le y (v * w)
    have hsub : y + v * w = x := sub_add_cancel x (v * w)
    rw [hsub, abs_mul, abs_of_nonneg hw0] at ha
    nlinarith [abs_nonneg v, abs_nonneg y]
  have hx_lower : |(j : ℝ)| ^ (2 : ℕ) / B ^ (k + 2) ≤ (1 + |x|) ^ (k + 2) := by
    have h1 : |(j : ℝ)| ^ (2 : ℕ) ≤ |(j : ℝ)| ^ (k + 2) := by
      calc
        |(j : ℝ)| ^ (2 : ℕ) = 1 * |(j : ℝ)| ^ (2 : ℕ) := (one_mul _).symm
        _ ≤ |(j : ℝ)| ^ k * |(j : ℝ)| ^ (2 : ℕ) := by
          gcongr
          exact one_le_pow₀ hj1
        _ = |(j : ℝ)| ^ (k + 2) := (pow_add _ k 2).symm
    have h2 : |(j : ℝ)| ^ (2 : ℕ) / B ^ (k + 2) ≤ |x| ^ (k + 2) := by
      dsimp only [x]
      rw [abs_div, abs_of_pos hB, div_pow]
      exact div_le_div_of_nonneg_right h1 (by positivity)
    exact h2.trans (pow_le_pow_left₀ (abs_nonneg x) (by linarith) (k + 2))
  have hmain : (|(j : ℝ)| ^ (2 : ℕ) / B ^ (k + 2)) *
      ‖𝓕 (BB.Separate.ψ : ℝ → ℂ) y‖ ≤ 2 ^ (k + 2) * c * (1 + |v|) ^ (k + 2) := by
    calc
      (|(j : ℝ)| ^ (2 : ℕ) / B ^ (k + 2)) * ‖𝓕 (BB.Separate.ψ : ℝ → ℂ) y‖
          ≤ (1 + |x|) ^ (k + 2) * ‖𝓕 (BB.Separate.ψ : ℝ → ℂ) y‖ := by
            gcongr
      _ ≤ (2 * (1 + |v|) * (1 + |y|)) ^ (k + 2) * ‖𝓕 (BB.Separate.ψ : ℝ → ℂ) y‖ := by
            gcongr
      _ = 2 ^ (k + 2) * (1 + |v|) ^ (k + 2) *
            ((1 + |y|) ^ (k + 2) * ‖𝓕 (BB.Separate.ψ : ℝ → ℂ) y‖) := by
            rw [mul_pow, mul_pow]
            ring
      _ ≤ 2 ^ (k + 2) * (1 + |v|) ^ (k + 2) * c := by
            gcongr
            exact hψ y
      _ = 2 ^ (k + 2) * c * (1 + |v|) ^ (k + 2) := by ring
  rw [show ((j : ℝ) / B) = x from rfl, test_fourier_shift, show x - v * w = y from rfl]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hmain' := mul_le_mul_of_nonneg_right hmain (by positivity : 0 ≤ B ^ (k + 2))
  calc
    ‖𝓕 (BB.Separate.ψ : ℝ → ℂ) y‖ * |(j : ℝ)| ^ (2 : ℕ)
        = ((|(j : ℝ)| ^ (2 : ℕ) / B ^ (k + 2)) * ‖𝓕 (BB.Separate.ψ : ℝ → ℂ) y‖) *
            B ^ (k + 2) := by
          field_simp
    _ ≤ (2 ^ (k + 2) * c * (1 + |v|) ^ (k + 2)) * B ^ (k + 2) := hmain'

private theorem summable_inv_abs_sq :
    Summable (fun m : ℤ => (|(m : ℝ)| ^ (2 : ℕ))⁻¹) := by
  convert Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2) using 1
  ext m
  rw [show (-2 : ℝ) = -(2 : ℝ) by rfl, Real.rpow_neg (abs_nonneg _)]
  norm_cast

private theorem pulse_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L K : ℕ) (t : ℤ) (v B : ℝ) (f x c d : ℕ),
      0 < K → K ≤ d → d ≤ 2 * K → 0 < B →
      ‖pulse L K t v B f x c d‖ ≤ C * (1 + |v|) ^ (k + 2) * B ^ (k + 2) := by
  obtain ⟨c₀, hc₀, htest⟩ := test_weighted_bound k
  let S₀ : ℝ := ∑' j : ℤ, (|(j : ℝ)| ^ (2 : ℕ))⁻¹
  have hS₀ : 0 ≤ S₀ := tsum_nonneg fun _ => by positivity
  refine ⟨1 + c₀ * S₀, by positivity, ?_⟩
  intro L K t v B f x c d hK _ hd2 hB
  unfold pulse
  split_ifs with hcop
  · let M : ℝ := c₀ * (1 + |v|) ^ (k + 2) * B ^ (k + 2)
    have hM : 0 ≤ M := by positivity
    let F (j : ℤ) : ℂ :=
      if j = 0 then 0 else
        𝓕 (BB.Separate.test (v * ((d : ℝ) / K)) : ℝ → ℂ) ((j : ℝ) / B) *
          dispersionInversePhase c ((L : ℤ) * t * f * j) (x * d)
    let G (j : ℤ) : ℝ := M * (|(j : ℝ)| ^ (2 : ℕ))⁻¹
    have hG : Summable G := summable_inv_abs_sq.mul_left M
    have hw0 : 0 ≤ (d : ℝ) / K := by positivity
    have hw2 : (d : ℝ) / K ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast hd2
    have hFG (j : ℤ) : ‖F j‖ ≤ G j := by
      dsimp only [F, G]
      by_cases hj : j = 0
      · rw [ite_eq_left hj, norm_zero]
        positivity
      · rw [ite_eq_right hj, norm_mul, r3_norm_phase, mul_one]
        exact htest hw0 hw2 v B j hB hj
    have hF : Summable (fun j : ℤ => ‖F j‖) :=
      hG.of_nonneg_of_le (fun _ => norm_nonneg _) hFG
    change ‖∑' j : ℤ, F j‖ ≤ _
    calc
      ‖∑' j : ℤ, F j‖ ≤ ∑' j : ℤ, ‖F j‖ := norm_tsum_le_tsum_norm hF
      _ ≤ ∑' j : ℤ, G j := hF.tsum_le_tsum hFG hG
      _ = M * S₀ := tsum_mul_left
      _ = (c₀ * S₀) * (1 + |v|) ^ (k + 2) * B ^ (k + 2) := by
        dsimp only [M]
        ring
      _ ≤ (1 + c₀ * S₀) * (1 + |v|) ^ (k + 2) * B ^ (k + 2) := by
        gcongr
        linarith
  · rw [norm_zero]
    positivity

private theorem sum_le_of_card_le {α : Type*} (T : Finset α) (g : α → ℝ) {U W : ℝ}
    (hU : 0 ≤ U) (hW : (T.card : ℝ) ≤ W) (hg : ∀ i ∈ T, g i ≤ U) :
    (∑ i ∈ T, g i) ≤ W * U :=
  (Finset.sum_le_sum hg).trans <| by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hW hU

private theorem moment_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {H M N Q R A K : ℕ},
      Fit H M N Q R A K →
      ∀ (L : ℕ) (t : ℤ) (v : ℝ) (S : Finset ℕ) (b : ℕ → ℂ),
      (∀ d ∈ S, K ≤ d ∧ d ≤ 2 * K) →
      (∀ d ∈ S, ‖b d‖ ≤ 1) →
      moment L (N / Q) (N * A) (N * R) K t v ((Q : ℝ) * R ^ 2 / M) S b ≤
        C * (1 + |v|) ^ (2 * (k + 2)) * (H : ℝ) * (((Q : ℝ) * R ^ 2 / M) ^ (2 * (k + 2))) *
          (N * A : ℕ) * (N * R : ℕ) * (K : ℝ) ^ 2 := by
  obtain ⟨c₀, hc₀, hpulse⟩ := pulse_bound k
  refine ⟨48 * c₀ ^ 2, by positivity, ?_⟩
  intro H M N Q R A K hFit L t v S b hS hb
  let B : ℝ := (Q : ℝ) * R ^ 2 / M
  have hMpos : 0 < M := hFit.mp
  have hNpos : 0 < N := hFit.np
  have hQpos : 0 < Q := hFit.qp
  have hRpos : 0 < R := hFit.rp
  have hKpos : 0 < K := hFit.kp
  have hBpos : 0 < B := by dsimp only [B]; positivity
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
  dsimp only [Z, P, B]
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (k + 2) 2]
  ring

def SmallAt (H m : ℕ) : Prop :=
  ∀ {M N Q R A K L : ℕ}, Fit H M N Q R A K → H ≤ 2*L → L ≤ H →
    (Q:ℝ)*R^2/M < (H:ℝ)^(-(1/10000000:ℝ)) →
    ∀ (t : ℤ), (t = 1 ∨ t = -1) → ∀ (v : ℝ) (S : Finset ℕ) (b : ℕ → ℂ),
    (∀ d ∈ S, K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d) →
    (∀ d ∈ S, ‖b d‖ ≤ 1) →
    moment L (N/Q) (N*A) (N*R) K t v ((Q:ℝ)*R^2/M) S b ≤
      (1+|v|)^m * (H:ℝ)^(-(1/100000:ℝ)) * (N*A:ℕ) * (N*R:ℕ) * (K:ℝ)^2

theorem small_moment : ∃ m : ℕ, ∀ᶠ H : ℕ in atTop, SmallAt H m := by
  obtain ⟨k, hk⟩ := exists_nat_gt (30000000 : ℝ)
  let m : ℕ := 2 * (k + 2)
  obtain ⟨C, _, hmom⟩ := moment_bound k
  obtain ⟨H₀, hH₀⟩ := exists_nat_ge C
  refine ⟨m, ?_⟩
  filter_upwards [eventually_ge_atTop (max 2 H₀)] with H hH
  have hH2 : 2 ≤ H := le_trans (le_max_left 2 H₀) hH
  have hHH₀ : H₀ ≤ H := le_trans (le_max_right 2 H₀) hH
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by
    have : 1 ≤ H := by omega
    exact_mod_cast this
  have hHpos : (0 : ℝ) < (H : ℝ) := zero_lt_one.trans_le hH1
  have hCH : C ≤ (H : ℝ) := hH₀.trans (Nat.cast_le.mpr hHH₀)
  intro M N Q R A K L hFit _ _ hB t _ v S b hS hb
  let B : ℝ := (Q : ℝ) * R ^ 2 / M
  have hQpos : 0 < Q := hFit.qp
  have hRpos : 0 < R := hFit.rp
  have hMpos : 0 < M := hFit.mp
  have hBpos : 0 < B := by dsimp only [B]; positivity
  have hS' : ∀ d ∈ S, K ≤ d ∧ d ≤ 2 * K := fun d hd => ⟨(hS d hd).1, (hS d hd).2.1⟩
  have hbase := hmom hFit L t v S b hS' hb
  have hexp : 2 + -(1 / 10000000 : ℝ) * (m : ℝ) ≤ -(1 / 100000 : ℝ) := by
    have hm_cast : (m : ℝ) = 2 * ((k : ℝ) + 2) := by
      dsimp only [m]
      push_cast
      ring
    rw [hm_cast]
    linarith
  have hHB : C * (H : ℝ) * B ^ m ≤ (H : ℝ) ^ (-(1 / 100000 : ℝ)) := by
    have hBm : B ^ m ≤ (H : ℝ) ^ (-(1 / 10000000 : ℝ) * (m : ℝ)) := by
      rw [Real.rpow_mul_natCast hHpos.le]
      exact pow_le_pow_left₀ hBpos.le hB.le m
    have hCH2 : C * (H : ℝ) ≤ (H : ℝ) ^ (2 : ℝ) := by
      calc
        C * (H : ℝ) ≤ (H : ℝ) * (H : ℝ) := mul_le_mul_of_nonneg_right hCH hHpos.le
        _ = (H : ℝ) ^ (2 : ℕ) := (sq (H : ℝ)).symm
        _ = (H : ℝ) ^ (2 : ℝ) := by norm_cast
    calc
      C * (H : ℝ) * B ^ m
          ≤ (H : ℝ) ^ (2 : ℝ) * (H : ℝ) ^ (-(1 / 10000000 : ℝ) * (m : ℝ)) :=
            mul_le_mul hCH2 hBm (by positivity) (by positivity)
      _ = (H : ℝ) ^ (2 + -(1 / 10000000 : ℝ) * (m : ℝ)) :=
            (Real.rpow_add hHpos _ _).symm
      _ ≤ (H : ℝ) ^ (-(1 / 100000 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hH1 hexp
  refine hbase.trans ?_
  change C * (1 + |v|) ^ m * (H : ℝ) * B ^ m * (N * A : ℕ) * (N * R : ℕ) * (K : ℝ) ^ 2 ≤
    (1 + |v|) ^ m * (H : ℝ) ^ (-(1 / 100000 : ℝ)) * (N * A : ℕ) * (N * R : ℕ) * (K : ℝ) ^ 2
  have hW : 0 ≤ (1 + |v|) ^ m * ((N * A : ℕ) * (N * R : ℕ) * (K : ℝ) ^ 2) := by positivity
  calc
    C * (1 + |v|) ^ m * (H : ℝ) * B ^ m * (N * A : ℕ) * (N * R : ℕ) * (K : ℝ) ^ 2
        = (C * (H : ℝ) * B ^ m) *
            ((1 + |v|) ^ m * ((N * A : ℕ) * (N * R : ℕ) * (K : ℝ) ^ 2)) := by ring
    _ ≤ (H : ℝ) ^ (-(1 / 100000 : ℝ)) *
          ((1 + |v|) ^ m * ((N * A : ℕ) * (N * R : ℕ) * (K : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hHB hW
    _ = (1 + |v|) ^ m * (H : ℝ) ^ (-(1 / 100000 : ℝ)) *
          (N * A : ℕ) * (N * R : ℕ) * (K : ℝ) ^ 2 := by ring

end BB.Rates
end

end

/- MomentPay -/
section

/-!
Scale and divisor-power comparison showing that `price` fits inside `r4V0`.
The `R6Slow`/`R6Up` exponent bounds for `r5DispU` and `r5DispV` are adapted from
`Conjectures.Goldbach.RoughSemiprimeJointTenth.SpectralMoment` (`Fit.uv`, `Fit.pay`, Apache-2.0).
-/

open Goldbach.Dyadic2k.HighModulus Filter Real Finset
noncomputable section
namespace BB.Rates

private lemma card_product_le {H M N Q R A K : ℕ} (h : Fit H M N Q R A K) :
    (Icc 1 (N/Q)).card * (r4Band Q).card * (Ioc N (2*N)).card *
      (Icc R (2*R)).card * (Icc A (2*A)).card ≤ N * N * (2*R) * (2*A) := by
  have h1 : (Icc 1 (N/Q)).card * (r4Band Q).card ≤ N := by
    have hq : (r4Band Q).card ≤ Q := by
      calc (r4Band Q).card ≤ (Ico Q (2*Q)).card := card_filter_le _ _
        _ = Q := by rw [Nat.card_Ico]; omega
    calc (Icc 1 (N/Q)).card * (r4Band Q).card
        = (N/Q) * (r4Band Q).card := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      _ ≤ (N/Q) * Q := Nat.mul_le_mul_left _ hq
      _ ≤ N := Nat.div_mul_le_self N Q
  have h2 : (Ioc N (2*N)).card ≤ N := by rw [Nat.card_Ioc]; omega
  have h3 : (Icc R (2*R)).card ≤ 2*R := by rw [Nat.card_Icc]; have := h.rp; omega
  have h4 : (Icc A (2*A)).card ≤ 2*A := by rw [Nat.card_Icc]; have := h.ap; omega
  gcongr

private lemma sqrt_mass_le {H M N Q R A K : ℕ} (h : Fit H M N Q R A K) :
    √(JointTenth.Exchange.mass (4*H^2) (Icc 1 (N/Q)) (r4Band Q) (Ioc N (2*N))
      (Icc R (2*R)) (Icc A (2*A)) (quota H N R A K)) ≤
      4 * (r3Tau (4*H^2) : ℝ) * (H:ℝ)^(-(1/200000:ℝ)) * (N:ℝ)^2 * (R:ℝ)^2 := by
  have hH : (0:ℝ) < H := by
    exact_mod_cast (Nat.mul_pos h.mp h.np).trans_le h.mu
  have hcard : ((Icc 1 (N/Q)).card : ℝ) * (r4Band Q).card * (Ioc N (2*N)).card *
      (Icc R (2*R)).card * (Icc A (2*A)).card ≤ (N:ℝ) * N * (2*R) * (2*A) := by
    exact_mod_cast card_product_le h
  have hak : (A:ℝ) * K ≤ 2 * R := by exact_mod_cast h.ad.2
  have hpow : ((H:ℝ)^(-(1/200000:ℝ)))^2 = (H:ℝ)^(-(1/100000:ℝ)) := by
    rw [sq, ← Real.rpow_add hH]
    norm_num
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  unfold JointTenth.Exchange.mass quota
  have hstep1 :
      ((Icc 1 (N/Q)).card : ℝ) * (r4Band Q).card * (Ioc N (2*N)).card *
        (Icc R (2*R)).card * (Icc A (2*A)).card *
        ((r3Tau (4*H^2) : ℝ)^2 *
          ((H:ℝ)^(-(1/100000:ℝ)) * (N*A:ℕ) * (N*R:ℕ) * (K:ℝ)^2)) ≤
      ((N:ℝ) * N * (2*R) * (2*A)) *
        ((r3Tau (4*H^2) : ℝ)^2 *
          ((H:ℝ)^(-(1/100000:ℝ)) * (N*A:ℕ) * (N*R:ℕ) * (K:ℝ)^2)) := by
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  refine hstep1.trans ?_
  push_cast
  have hstep2 :
      (N:ℝ) * N * (2*R) * (2*A) *
        ((r3Tau (4*H^2) : ℝ)^2 *
          ((H:ℝ)^(-(1/100000:ℝ)) * ((N:ℝ)*A) * ((N:ℝ)*R) * (K:ℝ)^2)) =
      4 * (r3Tau (4*H^2) : ℝ)^2 * (H:ℝ)^(-(1/100000:ℝ)) * (N:ℝ)^4 * (R:ℝ)^2 * ((A:ℝ)*K)^2 := by
    ring
  rw [hstep2]
  have hstep3 :
      4 * (r3Tau (4*H^2) : ℝ)^2 * (H:ℝ)^(-(1/100000:ℝ)) * (N:ℝ)^4 * (R:ℝ)^2 * ((A:ℝ)*K)^2 ≤
      4 * (r3Tau (4*H^2) : ℝ)^2 * (H:ℝ)^(-(1/100000:ℝ)) * (N:ℝ)^4 * (R:ℝ)^2 * (2*(R:ℝ))^2 := by
    gcongr
  refine hstep3.trans_eq ?_
  rw [← hpow]
  ring

private lemma disp_uv_up {H k J M N Q R A K : ℕ} [R6Large H]
    (h : Fit H M N Q R A K) (slow : R6Slow H k J) :
    R6Up H (r5DispU H N) (9*r6ι) ∧ R6Up H (r5DispV J 1 R) (3*r6ι) := by
  have hH : R6Up H H 1 := ⟨by positivity, by simp⟩
  have h₂ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have hN : R6Up H N 1 :=
    hH.of_le (Nat.cast_nonneg N) (by exact_mod_cast (Nat.le_mul_of_pos_left N h.mp).trans h.mu)
  have hR : R6Up H R 1 := (r6_up h.rp).raise (by linarith [h.total, h.nlo])
  have hn := slow.tau (2*N) (by
    push_cast; exact (h₂.times hN).raise (by norm_num [r6ι]))
  have hd := slow.tauJ (2*1) (by
    push_cast; exact h₂.raise (by norm_num [r6ι]))
  have hr := slow.tauJ (2*R) (by
    push_cast; exact (h₂.times hR).raise (by norm_num [r6ι]))
  exact ⟨((r6_unit H).plus ((slow.log.times hn).power 4)
    (by norm_num; linarith only [r6_ιpos]) le_rfl).raise (by norm_num; linarith),
    ((r6_unit H).plus (hd.times hr) (by linarith only [r6_ιpos]) le_rfl).raise (by linarith)⟩

private lemma price_pay_at {H k J a M N Q R A K : ℕ} {D : ℝ} [hh : R6Large H]
    (hD : 0 ≤ D) (h : Fit H M N Q R A K) (slow : R6Slow H k J)
    (hD_up : 115200 * D ≤ (H:ℝ)^r6ι)
    (hlog_up : (Real.log H)^(a + 2) ≤ (H:ℝ)^r6ι) :
    120 * Real.log H * (2 * (120 * Real.log H * price H M N Q R A K J D)) ≤
      r4V0 H M N Q 1 a := by
  have hHpos : (0:ℝ) < H := r6_pos
  have hLpos : 0 < Real.log H := Real.log_pos hh.large
  have hMpos : (0:ℝ) < M := by exact_mod_cast h.mp
  have hQpos : (0:ℝ) < Q := by exact_mod_cast h.qp
  have hRpos : (0:ℝ) < R := by exact_mod_cast h.rp
  have hU_nn : 0 ≤ r5DispU H N := by unfold r5DispU; positivity
  have hV_nn : 0 ≤ r5DispV J 1 R := by unfold r5DispV; positivity
  have h1 :
      120 * Real.log H * (2 * (120 * Real.log H * price H M N Q R A K J D)) ≤
      120 * Real.log H * (2 * (120 * Real.log H *
        ((((Q:ℝ)*R^2/M)⁻¹) *
          ((r5DispU H N)^2 * (r5DispV J 1 R)^2 * (r5DispV J 1 R)^2 *
            (4 * (r3Tau (4*H^2) : ℝ) * (H:ℝ)^(-(1/200000:ℝ)) * (N:ℝ)^2 * (R:ℝ)^2) * D)))) := by
    unfold price
    have hsm := sqrt_mass_le h
    gcongr
  have h2 :
      120 * Real.log H * (2 * (120 * Real.log H *
        ((((Q:ℝ)*R^2/M)⁻¹) *
          ((r5DispU H N)^2 * (r5DispV J 1 R)^2 * (r5DispV J 1 R)^2 *
            (4 * (r3Tau (4*H^2) : ℝ) * (H:ℝ)^(-(1/200000:ℝ)) * (N:ℝ)^2 * (R:ℝ)^2) * D)))) =
      ((M:ℝ) * (N:ℝ)^2 / (Q:ℝ)) *
        ((115200 * D) * (Real.log H)^2 * (r5DispU H N)^2 * (r5DispV J 1 R)^4 *
          (r3Tau (4*H^2) : ℝ) * (H:ℝ)^(-(1/200000:ℝ))) := by
    field_simp [hMpos.ne', hQpos.ne', hRpos.ne']
    ring
  have hH : R6Up H H 1 := ⟨by positivity, by simp⟩
  have h₄ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  have hτH := slow.tau (4*H^2) (by
    push_cast; exact (h₄.times (hH.power 2)).raise (by norm_num [r6ι]))
  obtain ⟨hu, hv⟩ := disp_uv_up h slow
  have hDr : R6Up H (115200 * D) r6ι := ⟨by positivity, hD_up⟩
  have hLr : R6Up H ((Real.log H)^(a + 2)) r6ι := ⟨pow_nonneg hLpos.le _, hlog_up⟩
  have hbig :
      (115200 * D) * (Real.log H)^(a + 2) * (r5DispU H N)^2 * (r5DispV J 1 R)^4 *
        (r3Tau (4*H^2) : ℝ) ≤ (H:ℝ)^(1/200000:ℝ) := by
    have hp := ((((hDr.times hLr).times (hu.power 2)).times (hv.power 4)).times hτH).raise
      (b := 1/200000) (by unfold r6ι; norm_num)
    exact hp.le
  have hfac :
      (115200 * D) * (Real.log H)^2 * (r5DispU H N)^2 * (r5DispV J 1 R)^4 *
        (r3Tau (4*H^2) : ℝ) * (H:ℝ)^(-(1/200000:ℝ)) ≤ 1 / (Real.log H)^a := by
    rw [le_div_iff₀ (pow_pos hLpos a), Real.rpow_neg hHpos.le]
    have hmul :
        (115200 * D) * (Real.log H)^2 * (r5DispU H N)^2 * (r5DispV J 1 R)^4 *
          (r3Tau (4*H^2) : ℝ) * ((H:ℝ)^(1/200000:ℝ))⁻¹ * (Real.log H)^a =
        ((115200 * D) * (Real.log H)^(a + 2) * (r5DispU H N)^2 * (r5DispV J 1 R)^4 *
          (r3Tau (4*H^2) : ℝ)) / (H:ℝ)^(1/200000:ℝ) := by
      rw [pow_add, div_eq_mul_inv]
      ring
    rw [hmul, div_le_one (Real.rpow_pos_of_pos hHpos _)]
    exact hbig
  refine (h1.trans_eq h2).trans ?_
  have hrhs : r4V0 H M N Q 1 a = ((M:ℝ) * (N:ℝ)^2 / (Q:ℝ)) * (1 / (Real.log H)^a) := by
    unfold r4V0
    rw [Nat.cast_one, mul_one, mul_one_div, div_div]
  rw [hrhs]
  exact mul_le_mul_of_nonneg_left hfac (by positivity)

theorem price_pay (J a : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
      ∀ {M N Q R A K : ℕ}, Fit H M N Q R A K →
        120 * Real.log H * (2 * (120 * Real.log H * price H M N Q R A K J D)) ≤
          r4V0 H M N Q 1 a := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [ht.eventually r6_large, r6_slow J,
    hu.eventually ((tendsto_rpow_atTop r6_ιpos).eventually_ge_atTop (115200 * D)),
    hu.eventually (abl_eventually_logPower_mul_le_rpow (a + 2) (C := 1) one_pos r6_ιpos)] with
    k h₀ h₁ h₂ h₃
  intro H M N Q R A K h
  have : R6Large H := h₀
  exact price_pay_at hD h h₁ h₂ (by simpa only [Function.comp_apply, one_mul] using h₃)

end BB.Rates

end

end

/- MomentFinal -/
section

/-!
Apply the two averaged bounds on complementary scales to a moving block.
Block constructors and divisor coefficient inequalities are adapted from
PortWangSieveS2SecondCutoffBaseLower.SpectralMoment and
RoughSemiprimeJointTenth.SpectralMoment (Apache-2.0).
-/

open Goldbach.Dyadic2k.HighModulus JointTenth Finset WangS1 WangS1.Phase FIGold Filter
open scoped Classical
noncomputable section
namespace BB.Rates

variable {H M N Q R W T A D L J : ℕ}
variable {ell : ℕ → ℕ → ℂ} {α : ℕ → ℝ}

def block (L M N Q : ℕ) (α : ℕ → ℝ) (u : RightUnits L ell) (s : Shape H J R W T ell) :
    Block :=
  ⟨H,L,M,N,Q,1,R,W,T,1,1,α,ell,s.a,s.b,one_pos,rfl,s.w,s.v,s.s,s.t,u,s.conv⟩

def first (M N Q : ℕ) (α : ℕ → ℝ) (u : RightUnits L ell) (s : Shape H J R W T ell)
    (y : Shape H J R A D ell) : Exchange.Factor (block L M N Q α u s) where
  U := slice L R A y.a
  V := slice L R D y.b
  a i := y.a i
  b i := y.b i
  tags i hi := by
    obtain ⟨_,_,ho,hc,hn⟩ := mem_filter.mp hi
    exact ⟨y.s i hn,ho,hc,Nat.coprime_one_right i⟩
  cols i hi := by
    obtain ⟨_,_,ho,hc,hn⟩ := mem_filter.mp hi
    exact ⟨y.t i hn,ho,hc,Nat.coprime_one_right i⟩
  law _ hr _ := Block.split (x:=block L M N Q α u y) hr

lemma first_split (u : RightUnits L ell) (s : Shape H J R W T ell)
    (y : Shape H J R A D ell) (hr : 2*R ≤ H) (ha : 0 < A) (hd : 0 < D) :
    (first M N Q α u s y).Split A D J := by
  refine ⟨ha,hd,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨hm,hlt,_⟩ := mem_filter.mp hi
    exact ⟨(mem_Icc.mp hm).1,(mem_Icc.mp hm).2,hlt.le.trans hr⟩
  · intro i hi
    obtain ⟨hm,hlt,_⟩ := mem_filter.mp hi
    exact ⟨(mem_Icc.mp hm).1,(mem_Icc.mp hm).2,hlt.le.trans hr⟩
  · intro i hi
    change ‖(y.a i:ℂ)‖ ≤ r5DispV J 1 R
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact slice_bound one_pos y.c i hi
  · intro i hi
    change ‖(y.b i:ℂ)‖ ≤ r5DispV J 1 R
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact slice_bound one_pos y.d i hi

lemma short_bound (hw : ∀ n : ℕ, |α n| ≤ (Real.log H*(n.divisors.card:ℝ))^4)
    (n : ℕ) (hn : n ∈ Ioc N (2*N)) : |α n| ≤ r5DispU H N := by
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
  have ht := r3Tau_bound (Nat.zero_lt_of_lt h₁) h₂
  unfold r5DispU
  have hl := Real.log_natCast_nonneg H
  refine (hw n).trans (le_add_of_nonneg_of_le zero_le_one ?_)
  gcongr

variable {K : ℕ}

lemma Fit.rmax [R6Large H] (h : Fit H M N Q R A K) : 2*R ≤ H := by
  have hc := (r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times (r6_up h.rp)
  have hu : r6ι + r6Log H R ≤ 1 := by
    unfold r6ι
    linarith only [h.nlo,h.total]
  exact_mod_cast (hc.raise hu).le.trans_eq (Real.rpow_one _)

private lemma collapse (h : Fit H M N Q R A K) {X : ℝ} (hx : 0 ≤ X)
    (h₀ : ‖∑ q ∈ qBand L Q, r5Pairs H N R q 1 1 α ell (Move.goodJJ L M (q*1))‖ ≤ X) :
    Move.goodCost H L M N Q 1 R α ell ≤ X := by
  have hu : Real.log N / Real.log H < 4399/10000 := by
    change r6Log H N < _
    linarith only [h.nhi]
  have haux : r4Aux H N = {1} := ite_eq_left hu
  have hd : dBand H L 1 ⊆ {1} := by
    intro d hd
    have hd' := mem_Ico.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
    rw [mem_singleton]
    omega
  have hq (q : ℕ) : ({1} : Finset ℕ).filter (fun e => (q*1).Coprime e) = {1} :=
    filter_true_of_mem fun e he => by rw [mem_singleton.mp he]; exact Nat.coprime_one_right _
  rw [Move.goodCost,moveSum,haux,sum_comm]
  refine le_trans (b:=∑ _ ∈ dBand H L 1, X) ?_
    ((sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ => hx)).trans_eq (by simp))
  apply sum_le_sum
  intro d hd'
  rw [mem_singleton.mp (hd hd')]
  simp_rw [hq,sum_singleton]
  rw [← Complex.re_sum]
  exact (Complex.re_le_norm _).trans h₀

theorem good_of_moment (hm : ∃ m : ℕ, ∀ᶠ H : ℕ in atTop, MomentAt H m) :
    Move.GoodPay Contract := by
  obtain ⟨m,hm⟩ := hm
  obtain ⟨D,hD,hE⟩ := energy_at m
  intro J a
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [ht.eventually hm, ht.eventually r6_large, price_pay J a hD,
    (Real.tendsto_log_atTop.comp hu).eventually_ge_atTop 1]
    with k hM h₀ hpay hlog H L M N Q R α ell hL hl u _ hc _ hx hct
  have : R6Large H := h₀
  obtain ⟨A,K,h,⟨s⟩,y,hsq⟩ := hct
  have hs := first_split (M:=M) (N:=N) (Q:=Q) (α:=α) u s y h.rmax h.ap h.kp
  have hh (d) (hd : d ∈ (first M N Q α u s y).V) : Squarefree d :=
    hsq d (mem_filter.mp hd).2.2.2.2
  have hnn : 0 ≤ r4V0 H M N Q 1 a := by
    have := Real.log_natCast_nonneg H
    unfold r4V0
    positivity
  exact collapse h hnn ((block_bound h hs rfl rfl rfl rfl h.rmax hL hl hlog
    (short_bound hc) (slice_bound one_pos s.c) (slice_bound one_pos s.d)
    hx hh hD hE hM).trans (hpay h))

lemma moment_union {i j : ℕ} (hs : SmallAt H i) (hl : LargeAt H j) :
    MomentAt H (max i j) := by
  intro M N Q R A K L h hL hu t ht v S b hp hb
  have h1 : 1 ≤ 1 + |v| := le_add_of_nonneg_right (abs_nonneg _)
  rcases lt_or_ge ((Q:ℝ)*R^2/M) ((H:ℝ)^(-(1/10000000:ℝ))) with hx | hx
  · refine (hs h hL hu hx t ht v S b hp hb).trans ?_
    gcongr
    exact le_max_left _ _
  · refine (hl h hL hu hx t ht v S b hp hb).trans ?_
    gcongr
    exact le_max_right _ _

theorem good_of_large (hlarge : ∃ m : ℕ, ∀ᶠ H : ℕ in atTop, LargeAt H m) :
    Move.GoodPay Contract := by
  obtain ⟨i,hs⟩ := small_moment
  obtain ⟨j,hl⟩ := hlarge
  refine good_of_moment ⟨max i j,?_⟩
  filter_upwards [hs,hl] with H h₁ h₂ using moment_union h₁ h₂

end BB.Rates

end

end
