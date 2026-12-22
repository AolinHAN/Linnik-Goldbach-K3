import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MZero
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSpecDefs

/-!
Adapted from MZero.lean and MCutWeight.lean in
PortWangSieveSbbSameBandPairLowerPremise (Goldbach-Proofs, Apache-2.0).
In the Fourier test we use the actual width B. The arithmetic estimate
uses the larger width U₀ * B to keep the dependence on v uniform.
-/

open Finset Filter BB BB.First
open scoped Topology FourierTransform SchwartzMap
noncomputable section
namespace MR.First

private lemma scaled_decay :
    ∃ D : ℝ, 0 < D ∧ ∀ {U₀ : ℝ}, 1 ≤ U₀ → ∀ v w x : ℝ, 1 ≤ w → w ≤ 2 →
      ‖𝓕 (Separate.test (U₀*v*w) : ℝ → ℂ) (U₀*x)‖ * (1+|x|)^3 ≤ D*(1+|v|)^3 := by
  obtain ⟨C,hC,h⟩ := schwartz_decay Separate.ψ 3
  refine ⟨C*2^3, by positivity, ?_⟩
  intro U₀ hU v w x hw hw'
  have h₁ : 1+|x| ≤ 2*(1+|v|)*(1+|x-v*w|) := by
    have ha := abs_add_le (x-v*w) (v*w)
    rw [sub_add_cancel, abs_mul, abs_of_pos (by linarith : 0 < w)] at ha
    nlinarith [abs_nonneg v, abs_nonneg (x-v*w)]
  have h₂ : |x-v*w| ≤ |U₀*x-U₀*v*w| := by
    rw [mul_assoc U₀, ← mul_sub, abs_mul, abs_of_pos (zero_lt_one.trans_le hU)]
    exact le_mul_of_one_le_left (abs_nonneg _) hU
  rw [Separate.test_fourier]
  calc
    _ ≤ ‖𝓕 (Separate.ψ : ℝ → ℂ) (U₀*x-U₀*v*w)‖ *
        (2*(1+|v|)*(1+|U₀*x-U₀*v*w|))^3 := by
      gcongr
      exact h₁.trans (by gcongr)
    _ = ‖𝓕 (Separate.ψ : ℝ → ℂ) (U₀*x-U₀*v*w)‖ *
        (1+|U₀*x-U₀*v*w|)^3 * 2^3 * (1+|v|)^3 := by ring
    _ ≤ _ := by gcongr; exact h _

private lemma test_budget :
    ∃ D : ℝ, 0 < D ∧ ∀ {U₀ : ℝ}, 1 ≤ U₀ → ∀ (v B : ℝ) (K d : ℕ),
      0 < K → K ≤ d → d ≤ 2*K →
      ∀ h : ℤ, ‖mCoeff (Separate.test (U₀*v*((d:ℝ)/K))) B h‖ * roll (U₀*B) h ≤
        D*(1+|v|)^3 * cap (U₀*B) h := by
  obtain ⟨D,hD,h⟩ := scaled_decay
  refine ⟨D,hD,?_⟩
  intro U₀ hU v B K d hK hd hd' j
  by_cases hj : j = 0
  · simp [mCoeff,cap,hj]
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  have he := h hU v ((d:ℝ)/K) ((j:ℝ)/(U₀*B))
    ((one_le_div hk).mpr (by exact_mod_cast hd)) ((div_le_iff₀ hk).mpr (by exact_mod_cast hd'))
  rw [← mul_div_assoc U₀ (j:ℝ) (U₀*B), mul_div_mul_left _ _ (zero_lt_one.trans_le hU).ne'] at he
  rw [mCoeff,ite_eq_right hj,cap,ite_eq_right hj,inv_pow,← div_eq_mul_inv,
    le_div_iff₀ (by have := roll_lower (U₀*B) j; positivity),mul_assoc,← pow_succ']
  exact he

private lemma coeff_sum {B D : ℝ} (hB : 0 < B) {U : ℤ → ℂ}
    (hu : ∀ h, ‖U h‖ * roll B h ≤ D * cap B h) :
    Summable fun h => ‖U h‖ :=
  ((caps hB).1.mul_left D).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun h => (le_mul_of_one_le_right (norm_nonneg _) (roll_lower B h)).trans (hu h))

private theorem zero_one (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ {L f C K : ℕ} {t : ℤ} {v B U₀ : ℝ} {d d' : ℕ},
      0 < L → L ≤ H → 0 < f → f ≤ H^2 → C ≤ H^2 → 0 < K → K ≤ H^2 →
      t = 1 ∨ t = -1 → 1 ≤ U₀ → 0 < B → U₀*B ≤ (H:ℝ)^2 →
      K ≤ d → d ≤ 2*K → K ≤ d' → d' ≤ 2*K →
      (∑ c ∈ Icc 1 (8*C) with c.Coprime (d*d'),
        ‖inner L K t (U₀*v) B f c d d' 0‖ / c) ≤
          (1+|v|)^6 * (H:ℝ)^δ * ((C:ℝ)*(U₀*B)*(d.gcd d':ℝ)/K+(U₀*B)^2) := by
  obtain ⟨D,hD,h⟩ := test_budget
  have hh := half_pos hδ
  have ht := (tendsto_rpow_atTop hh).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [m_finite (δ/2) hh,ht.eventually_ge_atTop (16 * D^2),
    eventually_ge_atTop 1] with H h₁ h₂ hH
  intro L f C K t v B U₀ d d' hl hL hf hF hC hk hK hsign hU hB hb hd hd₁ hd' hd₂
  have hub := mul_pos (zero_lt_one.trans_le hU) hB
  have hu := h hU v B K d hk hd hd₁
  have hv := h hU v B K d' hk hd' hd₂
  have hfin := h₁ hl hL hf hF hC hk hK hsign hub hb hd hd₁ hd₂
    (by positivity : 0 ≤ D*(1+|v|)^3) _ _ hu hv
  let U := mCoeff (Separate.test (U₀*v*((d:ℝ)/K))) B
  let V := mCoeff (Separate.test (U₀*v*((d':ℝ)/K))) B
  have hlim : Tendsto (fun S => ∑ c ∈ Icc 1 (8*C) with c.Coprime (d*d'),
      ‖mPart U V d d' ((L:ℤ)*t*f) c S‖ / c) atTop
      (𝓝 (∑ c ∈ Icc 1 (8*C) with c.Coprime (d*d'),
        ‖inner L K t (U₀*v) B f c d d' 0‖ / c)) :=
    tendsto_finsetSum _ fun c hc => (mPart_lim L K t (U₀*v) B f c d d'
      (mem_Icc.mp (mem_filter.mp hc).1).1 (coeff_sum hub hu) (coeff_sum hub hv)).norm.div_const _
  refine le_trans (le_of_tendsto hlim (Eventually.of_forall hfin))
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  change 16 * D^2 ≤ (H:ℝ)^(δ/2) at h₂
  calc
    _ = (16 * D^2) * (1+|v|)^6 * (H:ℝ)^(δ/2) := by ring
    _ ≤ (H:ℝ)^(δ/2) * (1+|v|)^6 * (H:ℝ)^(δ/2) := by gcongr
    _ = _ := by
      rw [mul_comm _ ((1+|v|)^6),mul_assoc,← Real.rpow_add (by positivity : 0 < (H:ℝ)), add_halves]

private theorem zero_inner (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K : ℕ} {t : ℤ} {v B U₀ : ℝ} {d d' : ℕ},
      0 < L → L ≤ H → F ≤ H^2 → C ≤ H^2 → 0 < K → K ≤ H^2 →
      t = 1 ∨ t = -1 → 1 ≤ U₀ → 0 < B → U₀*B ≤ (H:ℝ)^2 →
      K ≤ d → d ≤ 2*K → K ≤ d' → d' ≤ 2*K →
      (∑ f ∈ Icc 1 F, ∑ c ∈ Icc 1 (8*C) with c.Coprime (d*d'),
        ‖inner L K t (U₀*v) B f c d d' 0‖ / c) ≤
          (1+|v|)^6 * (H:ℝ)^δ * F * ((C:ℝ)*(U₀*B)*(d.gcd d':ℝ)/K+(U₀*B)^2) := by
  filter_upwards [zero_one δ hδ] with H hh
  intro L F C K t v B U₀ d d' hl hL hF hC hk hK hsign hU hB hb hd hd₁ hd' hd₂
  refine le_trans (sum_le_sum (s:=Icc 1 F) (fun f hf =>
    hh (v:=v) hl hL (mem_Icc.mp hf).1 ((mem_Icc.mp hf).2.trans hF)
      hC hk hK hsign hU hB hb hd hd₁ hd' hd₂)) ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  exact le_of_eq (by ring)

theorem m_zero :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K : ℕ} {B U₀ : ℝ} {t : ℤ} {d d' : ℕ},
      Scales H L F C K B U₀ → (t = 1 ∨ t = -1) →
      K ≤ d → d ≤ 2*K → K ≤ d' → d' ≤ 2*K →
      ∀ v : ℝ, ‖∑ f ∈ Icc 1 F, ∑ c ∈ Icc 1 (8*C) with c.Coprime (d*d'),
        w ((c:ℝ)/C) * ((((C:ℝ)/K/c:ℝ):ℂ) *
          𝓕 (g₀:ℝ→ℂ) ((0:ℝ)*((C:ℝ)/K)/c) * inner L K t (U₀*v) B f c d d' 0)‖ ≤
          (1+|v|)^6 * (H:ℝ)^(1/100000:ℝ) * ((C:ℝ)/K) * F *
            ((C:ℝ)*(U₀*B)*(d.gcd d':ℝ)/K+(U₀*B)^2) := by
  let δ := (1/100000 : ℝ)
  have hδ : 0 < δ := by unfold δ; norm_num
  let D := ‖𝓕 (g₀:ℝ→ℂ) 0‖
  have hD : 0 ≤ D := norm_nonneg _
  have hh := half_pos hδ
  have ht := (tendsto_rpow_atTop hh).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [zero_inner (δ/2) hh,ht.eventually_ge_atTop D,
    eventually_ge_atTop 1] with H h₁ h₂ hH
  intro L F C K B U₀ t d d' s hsign hd hd₁ hd' hd₂ v
  have hb : U₀*B ≤ (H:ℝ)^2 := s.ubk.trans (by exact_mod_cast s.kh₂)
  have hlim := h₁ (v:=v) s.lp s.lh s.fh₂ s.ch₂ s.kp s.kh₂ hsign s.u₀ s.bp hb hd hd₁ hd' hd₂
  have hB := s.bp
  have hU := zero_lt_one.trans_le s.u₀
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left hlim
    (by positivity : 0 ≤ (C:ℝ)/K * D)) ?_)
  · rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun f _ => ?_)
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_)
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (w_norm_le_one _)).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      zero_mul, zero_div]
    unfold D
    exact le_of_eq (by ring)
  change D ≤ (H:ℝ)^(δ/2) at h₂
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (C:ℝ)/K)) (by positivity)) ?_
  rw [show (H:ℝ)^(1/100000:ℝ) = (H:ℝ)^(δ/2) * (H:ℝ)^(δ/2) by
    rw [← Real.rpow_add (by positivity : 0 < (H:ℝ)),add_halves]]
  exact le_of_eq (by ring)

end MR.First
end
