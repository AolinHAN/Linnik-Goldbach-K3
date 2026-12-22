import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.ProfileReg

/-!
Regularity and exact removal of the common modulation from a profile.
Adapted from ProfileReg.lean and ProfileArray.lean of
PortWangSieveSbbSameBandPairLowerPremise (Goldbach-Proofs, Apache-2.0).
The parameter z multiplies μ only in the phase. The weight w(ζ) g(μ/ζ) / ζ
still uses the original μ, so its uniform bound is unchanged.
-/
open MeasureTheory Goldbach.Dyadic2k.HighModulus BB BB.Profile BB.Profile.Reg
open scoped SchwartzMap
noncomputable section
namespace MR.Profile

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


theorem profile_remove (w g : ℝ → ℂ) (U V p z η ξ κ μ ν : ℝ) (h : U*p = V) :
    profile w g (Separate.test U) (Separate.test V) p z η ξ κ μ ν =
      crossCuspExp (-U*ξ) * profile w g (Separate.test 0) (Separate.test 0) p z η ξ κ μ ν := by
  unfold profile
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
  have he : crossCuspExp (-U*ξ) =
      crossCuspExp (U * (p*η/ζ-ξ)) * star (crossCuspExp (V * (η/ζ))) := by
    rw [exp_star, ← exp_add, ← h]
    congr 1
    ring
  have hzero : crossCuspExp 0 = 1 := by simp [crossCuspExp]
  simp only [he, Separate.test_apply, zero_mul, hzero, mul_one, star_mul]
  ring

theorem norm_profile_remove (w g : ℝ → ℂ) (U V p z η ξ κ μ ν : ℝ) (h : U*p = V) :
    ‖profile w g (Separate.test U) (Separate.test V) p z η ξ κ μ ν‖ =
      ‖profile w g (Separate.test 0) (Separate.test 0) p z η ξ κ μ ν‖ := by
  have hu (x : ℝ) : ‖crossCuspExp x‖ = 1 := by
    rw [crossCuspExp]
    have harg : (2 : ℂ) * ↑Real.pi * Complex.I * (x : ℂ) =
        ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [profile_remove w g U V p z η ξ κ μ ν h, norm_mul, hu, one_mul]

theorem profile_shift (w g : ℝ → ℂ) (p z η ξ κ μ ν : ℝ) (hη : η ≠ 0) :
    profile w g (Separate.test 0) (Separate.test 0) p z η ξ κ μ ν =
      profile w g (Separate.test 0) (Separate.test (-z*μ*ν/η^2)) p 0 η ξ κ μ ν := by
  unfold profile
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
  have he : crossCuspExp (z*μ*ν/(ζ*η)-κ*ζ/|η|) =
      star (crossCuspExp ((-z*μ*ν/η^2)*(η/ζ))) * crossCuspExp (0-κ*ζ/|η|) := by
    rw [exp_star, ← exp_add]
    congr 1
    by_cases hζ : ζ = 0
    · simp [hζ]
    field_simp
    ring
  have hzero : crossCuspExp 0 = 1 := by simp [crossCuspExp]
  simp only [he, Separate.test_apply, zero_mul, zero_div, hzero, mul_one, star_mul]
  ring

private theorem profile_eq (w g : 𝓢(ℝ,ℂ)) (hw : Function.support (w : ℝ → ℂ) ⊆ band)
    (p z τ U V κ μ ν : ℝ) :
    (fun ξ h => profile w g (Separate.test U) (Separate.test V)
      p z (τ*Real.exp (-h)) ξ κ μ ν) =
      packet amp (scale U V κ (z*μ)) (weight w g μ) (params p 1 τ U V κ (z*μ) ν) := by
  funext ξ h
  rw [profile, packet, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := band)
    (fun ζ hζ => by simp [Function.notMem_support.mp (mt (@hw ζ) hζ)])]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
  dsimp only [weight,wave]
  rw [phase_eq, one_mul, exp_add, exp_add, ← exp_star, Separate.test_apply, Separate.test_apply,star_mul]
  dsimp only [amp,params]
  rw [show p * τ / ζ * Real.exp (-h) = p*(τ*Real.exp (-h))/ζ by ring,
    show τ / ζ * Real.exp (-h) = τ * Real.exp (-h) / ζ by ring]
  ring

private theorem window (w g : 𝓢(ℝ,ℂ)) (p z τ U V κ μ ν : ℝ) :
    Window (scale U V κ (z*μ)) (weight w g μ) (params p 1 τ U V κ (z*μ) ν) := by
  have hn : ∀ ζ ∈ band, ζ ≠ 0 := fun ζ hζ => ne_of_gt (by linarith [hζ.1])
  constructor
  · exact (w.continuous.continuousOn.mul (g.continuous.comp_continuousOn
      (continuousOn_const.div continuousOn_id hn))).div
        Complex.continuous_ofReal.continuousOn (fun ζ hζ => by exact_mod_cast hn ζ hζ)
  · change ContinuousOn (fun ζ => params p 1 τ U V κ (z*μ) ν ζ) band
    simp only [params,div_eq_mul_inv,mul_inv]
    have inv : ContinuousOn (fun ζ : ℝ => ζ⁻¹) band := continuousOn_id.inv₀ hn
    fun_prop
  · intro ζ _
    exact mul_inv_cancel₀ (lt_of_lt_of_le zero_lt_one (scale_one U V κ (z*μ))).ne'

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
    ∃ C : ℝ, 0 < C ∧ ∀ p z τ U V κ μ ν : ℝ, |p| ≤ 100 →
      1/100 ≤ |τ| → |τ| ≤ 100 → |ν| ≤ 100 →
      let f := fun ξ h : ℝ => profile w g (Separate.test U) (Separate.test V)
        p z (τ*Real.exp (-h)) ξ κ μ ν
      let R := C * (1 + |U| + |V| + |κ| + |z*μ|)^7
      ∀ ξ : ℝ, |ξ| ≤ 10^12 → Regular (f ξ) R ∧
        ∀ n : ℕ, n ≤ 6 → ∀ h : ℝ, DifferentiableAt ℝ (fun x => iteratedDeriv n (f x) h) ξ ∧
          ‖deriv (fun x => iteratedDeriv n (f x) h) ξ‖ ≤ R := by
  obtain ⟨D,hD,hwg⟩ := weight_bound w g
  obtain ⟨C,hC,hpacket⟩ := packet_reg hD
  refine ⟨C,hC,?_⟩
  intro p z τ U V κ μ ν hp ht ht' hn
  rw [profile_eq w g hw]
  refine hpacket _ _ _ (window w g p z τ U V κ μ ν) (hwg μ)
    (fun _ hζ => params_bound hp (by norm_num : |(1:ℝ)| ≤ 10^7) ht ht' hn hζ) (scale_one U V κ (z*μ)) ?_
  rw [← profile_eq w g hw]
  exact fun ξ => profile_supp w g hw p z τ U V κ μ ν ξ ht ht'

end MR.Profile
end
