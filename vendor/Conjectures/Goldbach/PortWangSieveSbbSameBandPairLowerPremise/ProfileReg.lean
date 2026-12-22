import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.ProfileArrayDefs
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.Separate

/- ProfileRegDefs -/
section

/-! Normalized parameters for the smooth completion profile.
Only the exponential carries the large frequency. -/
open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap
noncomputable section
namespace BB.Profile.Reg

abbrev Par := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
abbrev Pt := ℝ × ℝ × Par

def scale (U V κ μ : ℝ) := 1 + |U| + |V| + |κ| + |μ|

def params (p z τ U V κ μ ν ζ : ℝ) : Par :=
  let R := scale U V κ μ
  let a := p*τ/ζ
  let b := τ/ζ
  (a, b, (U*a - V*b)/R, (z*μ*ν/(ζ*τ)-κ*ζ/|τ|)/R, -U/R, R⁻¹)

def phase (x : Pt) : ℝ :=
  x.2.2.2.2.1 * Real.exp (-x.1) + x.2.2.2.2.2.1 * Real.exp x.1 +
    x.2.2.2.2.2.2.1 * x.2.1

def amp (x : Pt) : ℂ :=
  Separate.ψ (x.2.2.1 * Real.exp (-x.1) - x.2.1) *
    star (Separate.ψ (x.2.2.2.1 * Real.exp (-x.1)))

def wave (A : Pt → ℂ) (R : ℝ) (x : Pt) : ℂ := A x * crossCuspExp (R * phase x)

def band : Set ℝ := Set.Icc (1/2) 8

end BB.Profile.Reg
end

end

/- ProfileRegWave -/
section

/-! Each derivative of a normalized wave extracts one factor of the
frequency scale. The remaining amplitude is smooth in the two variables
and all six bounded parameters. -/
open Goldbach.Dyadic2k.HighModulus
open scoped ContDiff SchwartzMap
noncomputable section
namespace BB.Profile.Reg

def rho (a : Par) : ℝ := a.2.2.2.2.2

def hDir : Pt := (1,0,0)
def xDir : Pt := (0,1,0)

def raise (u : Pt) (A : Pt → ℂ) (x : Pt) : ℂ :=
  (rho x.2.2 : ℂ) * fderiv ℝ A x u +
    A x * (2 * (Real.pi:ℂ) * Complex.I) * (fderiv ℝ phase x u : ℂ)

def jet : ℕ → Pt → ℂ
  | 0 => amp
  | n+1 => raise hDir (jet n)

theorem smooth_phase : ContDiff ℝ ∞ phase := by
  unfold phase
  fun_prop

theorem smooth_amp : ContDiff ℝ ∞ amp := by
  have hψ : ContDiff ℝ ∞ (Separate.ψ : ℝ → ℂ) := Separate.ψ.smooth ⊤
  unfold amp
  exact (hψ.comp (by fun_prop)).mul (Complex.conjCLE.contDiff.comp (hψ.comp (by fun_prop)))

theorem smooth_raise {A : Pt → ℂ} (u : Pt) (h : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (raise u A) := by
  have h₁ : ContDiff ℝ ∞ (fderiv ℝ A) := h.fderiv_right (by simp)
  have h₂ : ContDiff ℝ ∞ (fderiv ℝ phase) := smooth_phase.fderiv_right (by simp)
  exact ((Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ ∞
    (fun x : Pt => rho x.2.2) by unfold rho; fun_prop)).mul
      (h₁.clm_apply contDiff_const)).add
        ((h.mul contDiff_const).mul (Complex.ofRealCLM.contDiff.comp
          (h₂.clm_apply contDiff_const)))

theorem smooth_jet (n : ℕ) : ContDiff ℝ ∞ (jet n) := by
  induction n with
  | zero => exact smooth_amp
  | succ n ih => exact smooth_raise _ ih

theorem smooth_wave {A : Pt → ℂ} (h : ContDiff ℝ ∞ A) (R : ℝ) :
    ContDiff ℝ ∞ (wave A R) := by
  exact h.mul (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul smooth_phase))).cexp

theorem wave_norm (A : Pt → ℂ) (R : ℝ) (x : Pt) : ‖wave A R x‖ = ‖A x‖ := by
  simp [wave, crossCuspExp, Complex.norm_exp]

theorem wave_deriv {A : Pt → ℂ} (ha : ContDiff ℝ ∞ A)
    {u : Pt} {f : ℝ → Pt} {t R : ℝ} (hf : HasDerivAt f u t)
    (hR : R * rho (f t).2.2 = 1) :
    HasDerivAt (fun z => wave A R (f z)) ((R:ℂ) * wave (raise u A) R (f t)) t := by
  have h₁ := ((ha.differentiable (by simp)) (f t)).hasFDerivAt.comp_hasDerivAt t hf
  have h₂ := ((smooth_phase.differentiable (by simp)) (f t)).hasFDerivAt.comp_hasDerivAt t hf
  have h₃ := h₁.mul (((h₂.const_mul R).ofReal_comp.const_mul
    (2 * (Real.pi:ℂ) * Complex.I)).cexp)
  have hr : (R:ℂ) * (rho (f t).2.2:ℂ) = 1 := by exact_mod_cast hR
  convert h₃ using 1
  · rfl
  dsimp only [wave,raise,crossCuspExp,Function.comp_apply]
  rw [Complex.ofReal_mul R (fderiv ℝ phase (f t) u)]
  linear_combination fderiv ℝ A (f t) u * Complex.exp (2 * (Real.pi:ℂ) * Complex.I * ↑(R * phase (f t))) * hr

end BB.Profile.Reg
end

end

/- ProfileRegIntegral -/
section

/-! Differentiation under the integral over the fixed compact window. -/
open Filter MeasureTheory
open scoped ContDiff Topology
noncomputable section
namespace BB.Profile.Reg

theorem band_compact : IsCompact band := isCompact_Icc

private theorem integral_deriv {f g : ℝ → ℝ → ℂ}
    (hf : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ band))
    (hg : ContinuousOn (Function.uncurry g) (Set.univ ×ˢ band))
    (hd : ∀ t : ℝ, ∀ ζ ∈ band, HasDerivAt (fun x => f x ζ) (g t ζ) t) (t : ℝ) :
    HasDerivAt (fun x => ∫ ζ in band, f x ζ) (∫ ζ in band, g t ζ) t := by
  let K := Set.Icc (t-1) (t+1)
  have ht : K ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod band_compact).exists_bound_of_continuousOn
    (hg.mono (Set.prod_mono (Set.subset_univ K) (Set.Subset.refl _)))
  have hi : ∀ x : ℝ, IntegrableOn (f x) band :=
    fun x => (hf.uncurry_left x (Set.mem_univ _)).integrableOn_compact band_compact
  have hi' : IntegrableOn (g t) band :=
    (hg.uncurry_left t (Set.mem_univ _)).integrableOn_compact band_compact
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict band) (F := f) (F' := g) (bound := fun _ => B) ht
    (Eventually.of_forall fun x => (hi x).aestronglyMeasurable) (hi t)
    hi'.aestronglyMeasurable
    (ae_restrict_of_forall_mem band_compact.measurableSet fun ζ hζ x hx => hB (x,ζ) ⟨hx,hζ⟩)
    (integrableOn_const band_compact.measure_lt_top.ne)
    (ae_restrict_of_forall_mem band_compact.measurableSet fun ζ hζ x _ => hd x ζ hζ)).2

def packet (A : Pt → ℂ) (R : ℝ) (v : ℝ → ℂ) (q : ℝ → Par) (ξ h : ℝ) :=
  ∫ ζ in band, v ζ * wave A R (h,ξ,q ζ)

structure Window (R : ℝ) (v : ℝ → ℂ) (q : ℝ → Par) : Prop where
  vc : ContinuousOn v band
  qc : ContinuousOn q band
  unit : ∀ ζ ∈ band, R * rho (q ζ) = 1

variable {A : Pt → ℂ} {R : ℝ} {v : ℝ → ℂ} {q : ℝ → Par}

private theorem Window.param (hw : Window R v q) (ha : ContDiff ℝ ∞ A)
    {h ξ : ℝ → ℝ} {a b : ℝ} (hh : ∀ t, HasDerivAt h a t) (hx : ∀ t, HasDerivAt ξ b t)
    (t : ℝ) :
    HasDerivAt (fun x => packet A R v q (ξ x) (h x))
      ((R:ℂ) * packet (raise (a,b,0) A) R v q (ξ t) (h t)) t := by
  have ch : Continuous h := continuous_iff_continuousAt.mpr fun x => (hh x).continuousAt
  have cx : Continuous ξ := continuous_iff_continuousAt.mpr fun x => (hx x).continuousAt
  let u : Pt := (a,b,0)
  let J := fun (B : Pt → ℂ) (x ζ : ℝ) => v ζ * wave B R (h x,ξ x,q ζ)
  have cont : ∀ B : Pt → ℂ, ContDiff ℝ ∞ B →
      ContinuousOn (Function.uncurry (J B)) (Set.univ ×ˢ band) := by
    intro B hB
    have hq : ContinuousOn (fun p : ℝ × ℝ => q p.2) (Set.univ ×ˢ band) :=
      hw.qc.comp continuous_snd.continuousOn (fun _ hp => hp.2)
    have hv : ContinuousOn (fun p : ℝ × ℝ => v p.2) (Set.univ ×ˢ band) :=
      hw.vc.comp continuous_snd.continuousOn (fun _ hp => hp.2)
    exact hv.mul ((smooth_wave hB R).continuous.comp_continuousOn
      ((ch.comp continuous_fst).continuousOn.prodMk
        ((cx.comp continuous_fst).continuousOn.prodMk hq)))
  unfold packet
  rw [← integral_const_mul]
  refine integral_deriv (f := J A) (g := fun x ζ => (R:ℂ) * J (raise u A) x ζ)
    (cont _ ha) (continuousOn_const.mul (cont _ (smooth_raise u ha))) ?_ t
  intro x ζ hζ
  have hz := wave_deriv ha ((hh x).prodMk ((hx x).prodMk (hasDerivAt_const x (q ζ))))
    (hw.unit ζ hζ)
  dsimp only [J]
  rw [mul_left_comm (R:ℂ)]
  exact hz.const_mul (v ζ)

theorem Window.iter (hw : Window R v q) (n : ℕ) (ξ : ℝ) :
    iteratedDeriv n (packet amp R v q ξ) =
      fun h => (R:ℂ)^n * packet (jet n) R v q ξ h := by
  induction n with
  | zero => simp [jet]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext h
    rw [pow_succ, mul_assoc]
    exact ((hw.param (smooth_jet n) hasDerivAt_id' (fun t => hasDerivAt_const t ξ) h).const_mul
      ((R:ℂ)^n)).deriv

theorem Window.packet_smooth (hw : Window R v q) (ξ : ℝ) :
    ContDiff ℝ ∞ (packet amp R v q ξ) := by
  refine contDiff_of_differentiable_iteratedDeriv fun n _ h => ?_
  rw [hw.iter]
  exact ((hw.param (smooth_jet n) hasDerivAt_id' (fun t => hasDerivAt_const t ξ) h).const_mul
    ((R:ℂ)^n)).differentiableAt

theorem Window.iter_x (hw : Window R v q) (n : ℕ) (ξ h : ℝ) :
    HasDerivAt (fun x => iteratedDeriv n (packet amp R v q x) h)
      ((R:ℂ)^(n+1) * packet (raise xDir (jet n)) R v q ξ h) ξ := by
  simp only [hw.iter, pow_succ, mul_assoc]
  exact (hw.param (smooth_jet n) (fun t => hasDerivAt_const t h) hasDerivAt_id' ξ).const_mul
    ((R:ℂ)^n)

end BB.Profile.Reg
end

end

/- ProfileRegEnvelope -/
section

/-! Uniform envelope over a compact box of normalized data.
Outside the log support the derivatives vanish for all frequency shifts. -/
open Filter MeasureTheory Finset
open scoped ContDiff Topology
noncomputable section
namespace BB.Profile.Reg

private theorem jet_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, n ≤ 6 → ∀ x : Pt, ‖x‖ ≤ 10^12 →
      ‖jet n x‖ ≤ B ∧ ‖raise xDir (jet n) x‖ ≤ B := by
  have bound (n : ℕ) := (isCompact_closedBall (0:Pt) (10^12)).exists_bound_of_continuousOn
    ((smooth_jet n).continuous.prodMk (smooth_raise xDir (smooth_jet n)).continuous).continuousOn
  choose b hb using bound
  refine ⟨1 + ∑ n ∈ range 7, |b n|, by positivity, ?_⟩
  intro n hn x hx
  have hu := hb n x (by rwa [Metric.mem_closedBall, dist_zero_right])
  have hl := single_le_sum (f := fun j => |b j|) (s := range 7)
    (fun j _ => abs_nonneg (b j)) (mem_range.mpr (show n < 7 by omega))
  exact max_le_iff.mp (show max ‖jet n x‖ ‖raise xDir (jet n) x‖ ≤ _ from
    hu.trans ((le_abs_self _).trans (by linarith)))

private theorem vanishing {f : ℝ → ℂ}
    (h : Function.support f ⊆ Set.Icc (-60:ℝ) 60) {x : ℝ} (hx : x ∉ Set.Icc (-60:ℝ) 60)
    (n : ℕ) : iteratedDeriv n f x = 0 := by
  have he : f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with t ht
    exact Function.notMem_support.mp (mt (@h t) ht)
  rw [he.iteratedDeriv_eq n]
  simp

private theorem packet_bound {A : Pt → ℂ} {v : ℝ → ℂ} {q : ℝ → Par}
    {D B R h ξ : ℝ} {n : ℕ} (hD : 0 < D) (hB : 0 < B)
    (ha : ∀ x : Pt, ‖x‖ ≤ 10^12 → ‖A x‖ ≤ B)
    (hv : ∀ ζ ∈ band, ‖v ζ‖ ≤ D) (hq : ∀ ζ ∈ band, ‖q ζ‖ ≤ 10^12)
    (hR : 1 ≤ R) (hn : n ≤ 7) (hξ : |ξ| ≤ 10^12) (hh : h ∈ Set.Icc (-60:ℝ) 60) :
    ‖(R:ℂ)^n * packet A R v q ξ h‖ ≤ (1 + D * B * volume.real band) * R^7 := by
  have hp : 0 < R := by linarith
  have hi : ‖packet A R v q ξ h‖ ≤ D * B * volume.real band := by
    refine norm_setIntegral_le_of_norm_le_const band_compact.measure_lt_top fun ζ hζ => ?_
    rw [norm_mul,wave_norm]
    refine mul_le_mul (hv ζ hζ) (ha _ ?_) (norm_nonneg _) hD.le
    change ‖(h,ξ,q ζ)‖ ≤ _
    change max ‖h‖ (max ‖ξ‖ ‖q ζ‖) ≤ _
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (abs_le.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩) (max_le hξ (hq ζ hζ))
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,mul_comm]
  exact mul_le_mul (by linarith) (pow_le_pow_right₀ hR hn)
    (by positivity) (by positivity)

theorem packet_reg {D : ℝ} (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (v : ℝ → ℂ) (q : ℝ → Par),
      Window R v q → (∀ ζ ∈ band, ‖v ζ‖ ≤ D) → (∀ ζ ∈ band, ‖q ζ‖ ≤ 10^12) →
      1 ≤ R → (∀ ξ : ℝ, Function.support (packet amp R v q ξ) ⊆ Set.Icc (-60:ℝ) 60) →
      ∀ ξ : ℝ, |ξ| ≤ 10^12 → Regular (packet amp R v q ξ) (C * R^7) ∧
        ∀ n : ℕ, n ≤ 6 → ∀ h : ℝ,
          DifferentiableAt ℝ (fun x => iteratedDeriv n (packet amp R v q x) h) ξ ∧
          ‖deriv (fun x => iteratedDeriv n (packet amp R v q x) h) ξ‖ ≤ C * R^7 := by
  obtain ⟨B,hB,hb⟩ := jet_bound
  refine ⟨1 + D * B * volume.real band, by positivity, ?_⟩
  intro R v q hw hv hq hR hs ξ hξ
  have hp : 0 < R := by linarith
  constructor
  · refine ⟨hw.packet_smooth ξ, hs ξ, by positivity, ?_⟩
    intro h n hn
    by_cases hh : h ∈ Set.Icc (-60:ℝ) 60
    · rw [hw.iter n]
      exact packet_bound hD hB (fun x hx => (hb n hn x hx).1) hv hq hR (by omega) hξ hh
    · rw [vanishing (hs ξ) hh n,norm_zero]
      positivity
  · intro n hn h
    have hx := hw.iter_x n ξ h
    refine ⟨hx.differentiableAt, ?_⟩
    by_cases hh : h ∈ Set.Icc (-60:ℝ) 60
    · rw [hx.deriv]
      exact packet_bound hD hB (fun x h' => (hb n hn x h').2) hv hq hR (by omega) hξ hh
    · rw [show (fun x => iteratedDeriv n (packet amp R v q x) h) = (fun _ : ℝ => (0:ℂ)) from
        funext fun x => vanishing (hs x) hh n, deriv_const,norm_zero]
      positivity

end BB.Profile.Reg
end

end

/- ProfileSupport -/
section

/-! Uniform bounds for the normalized parameters and the support of
the second completion profile. Both frequency cutoffs are kept here. -/

open MeasureTheory
open scoped SchwartzMap
noncomputable section
namespace BB.Profile.Reg

theorem params_bound {p z τ U V κ μ ν ζ : ℝ}
    (hp : |p| ≤ 100) (hz : |z| ≤ 10^7)
    (ht : 1/100 ≤ |τ|) (ht' : |τ| ≤ 100) (hn : |ν| ≤ 100)
    (hζ : ζ ∈ band) : ‖params p z τ U V κ μ ν ζ‖ ≤ 10^12 := by
  obtain ⟨hl,hu⟩ := hζ
  have hζ' : 0 < ζ := by linarith
  have ht₀ : 0 < |τ| := by linarith
  let R := scale U V κ μ
  have hR : 1 ≤ R := by
    unfold R scale
    linarith only [abs_nonneg U,abs_nonneg V,abs_nonneg κ,abs_nonneg μ]
  have hR' : 0 < R := by linarith
  have h₁ : |p*τ/ζ| ≤ 20000 := by
    rw [abs_div,abs_mul,abs_of_pos hζ',div_le_iff₀ hζ']
    linarith only [hl,mul_le_mul hp ht' (abs_nonneg _) (by norm_num)]
  have h₂ : |τ/ζ| ≤ 200 := by
    rw [abs_div,abs_of_pos hζ',div_le_iff₀ hζ']
    linarith only [hl,ht']
  have h₃ : |z*μ*ν/(ζ*τ)| ≤ 200000000000 * |μ| := by
    rw [abs_div,abs_mul,abs_mul,abs_mul,abs_of_pos hζ',div_le_iff₀ (mul_pos hζ' ht₀)]
    have hl' := mul_le_mul hl ht (by norm_num : (0:ℝ) ≤ 1/100) hζ'.le
    calc
      _ ≤ (10:ℝ)^7 * |μ| * 100 := by gcongr
      _ = 200000000000 * |μ| * (1/2 * (1/100)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl' (by positivity)
  have h₄ : |κ*ζ / (|τ|)| ≤ 800 * |κ| := by
    rw [abs_div,abs_abs,abs_mul,abs_of_pos hζ',div_le_iff₀ ht₀]
    linarith only [mul_le_mul_of_nonneg_left hu (abs_nonneg κ),
      mul_le_mul_of_nonneg_left ht (abs_nonneg κ)]
  have hR₁ : |U| + |V| ≤ R := by
    unfold R scale
    linarith only [abs_nonneg κ,abs_nonneg μ]
  have hR₂ : |κ| + |μ| ≤ R := by
    unfold R scale
    linarith only [abs_nonneg U,abs_nonneg V]
  simp only [params,norm_prod_le_iff,Real.norm_eq_abs]
  refine ⟨by linarith only [h₁],by linarith only [h₂],?_,?_,?_,?_⟩
  · rw [abs_div,abs_of_pos hR',div_le_iff₀ hR']
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul V]
    linarith only [hR,hR₁,abs_nonneg V,
      mul_le_mul_of_nonneg_left h₁ (abs_nonneg U),mul_le_mul_of_nonneg_left h₂ (abs_nonneg V)]
  · rw [abs_div,abs_of_pos hR',div_le_iff₀ hR']
    refine (abs_sub _ _).trans ?_
    linarith only [hR,hR₂,h₃,h₄,abs_nonneg κ]
  · rw [abs_div,abs_neg,abs_of_pos hR',div_le_iff₀ hR']
    linarith only [hR,hR₁,abs_nonneg V]
  · rw [abs_inv,abs_of_pos hR']
    exact (inv_le_one_of_one_le₀ hR).trans (by norm_num)

private theorem profile_range (w g : 𝓢(ℝ,ℂ)) (hw : Function.support (w : ℝ → ℂ) ⊆ band)
    (p z η ξ U V κ μ ν : ℝ)
    (h : profile w g (Separate.test U) (Separate.test V) p z η ξ κ μ ν ≠ 0) :
    1/10^7 ≤ |η| ∧ |η| ≤ 10^10 ∧ |ξ| ≤ |p| * 10^9 + 10^9 := by
  by_contra hab
  apply h
  unfold profile
  refine (integral_congr_ae (g := fun _ => (0 : ℂ)) ?_).trans (integral_zero ℝ ℂ)
  filter_upwards with ζ
  by_cases h₀ : w ζ = 0
  · simp [h₀]
  by_cases h₁ : Separate.test U (p*η/ζ-ξ) = 0
  · simp [h₁]
  by_cases h₂ : Separate.test V (η/ζ) = 0
  · simp [h₂]
  obtain ⟨hl,hu⟩ := hw h₀
  have hζ : 0 < ζ := by linarith
  obtain ⟨hl₁,hu₁⟩ := Separate.test_support U h₁
  obtain ⟨hl₂,hu₂⟩ := Separate.test_support V h₂
  have hn : η ≤ -1/10^7 := by
    linarith only [hl,(div_le_iff₀ hζ).mp hu₂]
  refine (hab ⟨?_,?_,?_⟩).elim
  · linarith only [hn,neg_le_abs η]
  · exact abs_le.mpr ⟨by linarith only [hu,(le_div_iff₀ hζ).mp hl₂],by linarith only [hn]⟩
  · have hb : |η/ζ| ≤ 10^9 := abs_le.mpr ⟨hl₂,by linarith only [hu₂]⟩
    have ha : |p*η/ζ-ξ| ≤ 10^9 := abs_le.mpr ⟨hl₁,by linarith only [hu₁]⟩
    have hc : |p*η/ζ| ≤ |p| * 10^9 := by
      rw [mul_div_assoc,abs_mul]
      exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    calc
      _ = |p*η/ζ - (p*η/ζ - ξ)| := by rw [sub_sub_cancel]
      _ ≤ |p*η/ζ| + |p*η/ζ-ξ| := abs_sub _ _
      _ ≤ _ := add_le_add hc ha

theorem profile_vanish (w g : 𝓢(ℝ,ℂ)) (hw : Function.support (w : ℝ → ℂ) ⊆ band)
    (p z η ξ U V κ μ ν : ℝ) (hp : |p| ≤ 2)
    (h : 10^12 < |ξ| ∨ 10^10 < |η| ∨ |η| < 1/10^7) :
    profile w g (Separate.test U) (Separate.test V) p z η ξ κ μ ν = 0 := by
  by_contra hne
  obtain ⟨hl,hu,hξ⟩ := profile_range w g hw p z η ξ U V κ μ ν hne
  rcases h with h|h|h
  · linarith only [hξ,hp,h]
  · exact (not_lt.mpr hu) h
  · exact (not_lt.mpr hl) h

private theorem exp_sixty : (10:ℝ)^12 ≤ Real.exp 60 := by
  calc
    _ ≤ (2:ℝ)^60 := by norm_num
    _ ≤ Real.exp 1 ^ 60 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) _
    _ = Real.exp 60 := by rw [← Real.exp_nat_mul]; norm_num

theorem profile_supp (w g : 𝓢(ℝ,ℂ)) (hw : Function.support (w : ℝ → ℂ) ⊆ band)
    (p z τ U V κ μ ν ξ : ℝ) (ht : 1/100 ≤ |τ|) (ht' : |τ| ≤ 100) :
    Function.support (fun h : ℝ => profile w g (Separate.test U) (Separate.test V)
      p z (τ*Real.exp (-h)) ξ κ μ ν) ⊆ Set.Icc (-60:ℝ) 60 := by
  intro h hh
  obtain ⟨hl,hu,_⟩ := profile_range w g hw p z (τ*Real.exp (-h)) ξ U V κ μ ν hh
  rw [abs_mul,abs_of_pos (Real.exp_pos _)] at hl hu
  constructor
  · have he : Real.exp (-h) ≤ 10^12 := by
      linarith only [hu,mul_le_mul_of_nonneg_right ht (Real.exp_pos (-h)).le]
    exact neg_le.mp (Real.exp_le_exp.mp (he.trans exp_sixty))
  · rw [Real.exp_neg,← div_eq_mul_inv] at hl
    have he : Real.exp h ≤ 10^12 := by
      linarith only [ht',(le_div_iff₀ (Real.exp_pos h)).mp hl]
    exact Real.exp_le_exp.mp (he.trans exp_sixty)

end BB.Profile.Reg
end

end

/- ProfileReg -/
section

/-! Uniform regularity of the concrete profile in the logarithmic
coordinate, with one additional derivative in the shift variable. -/
open MeasureTheory Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap
noncomputable section
namespace BB.Profile
open Reg

private theorem scale_one (U V κ μ : ℝ) : 1 ≤ scale U V κ μ := by
  unfold Reg.scale
  linarith [abs_nonneg U,abs_nonneg V,abs_nonneg κ,abs_nonneg μ]

private theorem exp_add (x y : ℝ) :
    crossCuspExp (x+y) = crossCuspExp x * crossCuspExp y := by
  unfold crossCuspExp
  rw [Complex.ofReal_add,mul_add,Complex.exp_add]

private theorem exp_star (x : ℝ) : star (crossCuspExp x) = crossCuspExp (-x) := by
  simp [crossCuspExp, map_ofNat, ← Complex.exp_conj]

private theorem phase_eq (p z τ U V κ μ ν ξ h ζ : ℝ) :
    scale U V κ μ * phase (h,ξ,params p z τ U V κ μ ν ζ) =
      U * (p*(τ*Real.exp (-h))/ζ-ξ) + -(V * (τ*Real.exp (-h)/ζ)) +
      (z*μ*ν/(ζ*(τ*Real.exp (-h)))-κ*ζ/|τ*Real.exp (-h)|) := by
  have hR : scale U V κ μ ≠ 0 := (lt_of_lt_of_le zero_lt_one (scale_one U V κ μ)).ne'
  dsimp only [phase,params]
  rw [abs_mul,abs_of_pos (Real.exp_pos _), Real.exp_neg]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  field_simp
  ring

private def weight (w g : 𝓢(ℝ,ℂ)) (μ ζ : ℝ) : ℂ := w ζ * g (μ/ζ) / (ζ:ℂ)

private theorem profile_eq (w g : 𝓢(ℝ,ℂ)) (hw : Function.support (w : ℝ → ℂ) ⊆ band)
    (p z τ U V κ μ ν : ℝ) :
    (fun ξ h => profile w g (Separate.test U) (Separate.test V)
      p z (τ*Real.exp (-h)) ξ κ μ ν) =
      packet amp (scale U V κ μ) (weight w g μ) (params p z τ U V κ μ ν) := by
  funext ξ h
  rw [profile, packet, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := band)
    (fun ζ hζ => by simp [Function.notMem_support.mp (mt (@hw ζ) hζ)])]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
  dsimp only [weight,wave]
  rw [phase_eq, exp_add, exp_add, ← exp_star, Separate.test_apply, Separate.test_apply,star_mul]
  dsimp only [amp,params]
  rw [show p * τ / ζ * Real.exp (-h) = p*(τ*Real.exp (-h))/ζ by ring,
    show τ / ζ * Real.exp (-h) = τ * Real.exp (-h) / ζ by ring]
  ring

private theorem window (w g : 𝓢(ℝ,ℂ)) (p z τ U V κ μ ν : ℝ) :
    Window (scale U V κ μ) (weight w g μ) (params p z τ U V κ μ ν) := by
  have hn : ∀ ζ ∈ band, ζ ≠ 0 := fun ζ hζ => ne_of_gt (by linarith [hζ.1])
  constructor
  · exact (w.continuous.continuousOn.mul (g.continuous.comp_continuousOn
      (continuousOn_const.div continuousOn_id hn))).div
        Complex.continuous_ofReal.continuousOn (fun ζ hζ => by exact_mod_cast hn ζ hζ)
  · change ContinuousOn (fun ζ => params p z τ U V κ μ ν ζ) band
    simp only [params,div_eq_mul_inv,mul_inv]
    have inv : ContinuousOn (fun ζ : ℝ => ζ⁻¹) band := continuousOn_id.inv₀ hn
    fun_prop
  · intro ζ _
    exact mul_inv_cancel₀ (lt_of_lt_of_le zero_lt_one (scale_one U V κ μ)).ne'

private theorem weight_bound (w g : 𝓢(ℝ,ℂ)) :
    ∃ D : ℝ, 0 < D ∧ ∀ μ ζ : ℝ, ζ ∈ band → ‖weight w g μ ζ‖ ≤ D := by
  let a := SchwartzMap.seminorm ℝ 0 0 w
  let b := SchwartzMap.seminorm ℝ 0 0 g
  have ha : 0 ≤ a := (norm_nonneg _).trans (w.norm_le_seminorm ℝ 0)
  have hb : 0 ≤ b := (norm_nonneg _).trans (g.norm_le_seminorm ℝ 0)
  refine ⟨1 + a*b/(1/2), by positivity, ?_⟩
  intro μ ζ hζ
  have hz : 0 < ζ := by linarith [hζ.1]
  rw [weight,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz]
  calc
    _ ≤ a*b/(1/2) := by
      refine div_le_div₀ (mul_nonneg ha hb) ?_ (by norm_num) hζ.1
      exact mul_le_mul (w.norm_le_seminorm ℝ ζ) (g.norm_le_seminorm ℝ (μ/ζ))
        (norm_nonneg _) ha
    _ ≤ _ := le_add_of_nonneg_left zero_le_one

theorem profile_reg (w g : 𝓢(ℝ,ℂ)) (hw : Function.support (w : ℝ → ℂ) ⊆ Set.Icc (1/2:ℝ) 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ p z τ U V κ μ ν : ℝ, |p| ≤ 100 → |z| ≤ 10^7 →
      1/100 ≤ |τ| → |τ| ≤ 100 → |ν| ≤ 100 →
      let f := fun ξ h : ℝ => profile w g (Separate.test U) (Separate.test V)
        p z (τ*Real.exp (-h)) ξ κ μ ν
      let R := C * (1 + |U| + |V| + |κ| + |μ|)^7
      ∀ ξ : ℝ, |ξ| ≤ 10^12 → Regular (f ξ) R ∧
        ∀ n : ℕ, n ≤ 6 → ∀ h : ℝ, DifferentiableAt ℝ (fun x => iteratedDeriv n (f x) h) ξ ∧
          ‖deriv (fun x => iteratedDeriv n (f x) h) ξ‖ ≤ R := by
  obtain ⟨D,hD,hwg⟩ := weight_bound w g
  obtain ⟨C,hC,hpacket⟩ := packet_reg hD
  refine ⟨C,hC,?_⟩
  intro p z τ U V κ μ ν hp hz ht ht' hn
  rw [profile_eq w g hw]
  refine hpacket _ _ _ (window w g p z τ U V κ μ ν) (hwg μ)
    (fun _ hζ => params_bound hp hz ht ht' hn hζ) (scale_one U V κ μ) ?_
  rw [← profile_eq w g hw]
  exact fun ξ => profile_supp w g hw p z τ U V κ μ ν ξ ht ht'

end BB.Profile
end

end
