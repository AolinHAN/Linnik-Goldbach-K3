import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SecondFinal
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrDualPacketCut
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrProfileReg
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrProfileScaleDefs

/- Adapted from Goldbach-Proofs, SecondSampleBound.lean (Apache-2.0).
The original uniform bound and summable majorant are applied after moving
the phase containing z into the second test function. -/
open private BB.Second.whole_bound BB.Second.sum_tail BB.Second.pay BB.Second.tail_global from
  Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SecondFinal
open BB.Second (packetSample nz vPart)
open Filter Finset
open scoped SchwartzMap
noncomputable section
namespace MR.Second

private theorem shifted_scale {E z μ ν η : ℝ}
    (hE : 1 ≤ E) (hz : |z| ≤ E) (hm : |μ| ≤ 2*E) (hn : |ν| ≤ 2)
    (he : 1/10^8 ≤ |η|) :
    1 + |(0:ℝ)| + |-z*μ*ν/η^2| ≤ (1+4*10^16) * E^2 := by
  rw [abs_zero,add_zero,abs_div,abs_mul,abs_mul,abs_neg,abs_pow]
  calc
    _ ≤ E^2 + E * (2*E) * 2 / (1/10^8)^2 := by
      have := one_le_pow₀ hE (n := 2)
      gcongr
    _ = _ := by ring

private theorem shifted_tail (w g : 𝓢(ℝ,ℂ))
    (hw : Function.support (w : ℝ → ℂ) ⊆ Set.Icc (1/2:ℝ) 8) (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ U V p z η ξ κ μ ν E : ℝ, U*p = V →
      p ∈ Set.Icc (1/2:ℝ) 2 → 1 ≤ E → |z| ≤ E → |μ| ≤ 2*E → |ν| ≤ 2 → κ ≠ 0 →
      ‖BB.Profile.profile w g (BB.Separate.test U) (BB.Separate.test V) p z η ξ κ μ ν‖ * |κ|^n ≤
      D*(E^2)^n := by
  obtain ⟨D,hD,h⟩ := BB.Second.tail_global w g hw n
  refine ⟨D*(1+4*10^16)^n,by positivity,?_⟩
  intro U V p z η ξ κ μ ν E hUV hp hE hz hm hn hk
  by_cases he : 1/10^8 ≤ |η|
  · have he' : η ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by norm_num) he)
    rw [MR.Profile.norm_profile_remove _ _ _ _ _ _ _ _ _ _ _ hUV,
      MR.Profile.profile_shift _ _ _ _ _ _ _ _ _ he',mul_assoc D,← mul_pow]
    exact (h 0 _ p 0 η ξ κ μ ν hp (by norm_num) hn hk).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (shifted_scale hE hz hm hn he) _) hD.le)
  have hab : |p| ≤ 2 := abs_le.mpr ⟨by linarith [hp.1],hp.2⟩
  have hout : |η| < 1/10^7 := by linarith
  rw [BB.Profile.Reg.profile_vanish w g hw p z η ξ U V κ μ ν hab (.inr (.inr hout)),
    norm_zero, zero_mul]
  positivity

private theorem shifted_pay {T D E x S : ℝ} {n : ℕ} (hx : 1 ≤ x) (h4 : 4 ≤ n)
    (hc : (1/10^9:ℝ)*(n:ℝ) = ((110:ℕ):ℝ))
    (ht : 0 ≤ T) (hd : 0 ≤ D) (he : 0 ≤ E) (hs : 0 ≤ S) (hu : S ≤ x^5) :
    T * (D * ((x^(1/10^9:ℝ))^2)^(n+2)) * S^2 / ((x^(1/10^9:ℝ))^4)^n ≤
      (E+T*D) / x^100 := by
  let Z := x^(1/10^9:ℝ)
  have hZ : 1 ≤ Z := Real.one_le_rpow hx (by norm_num)
  have hden : Z^n * (Z^2)^(n+2) ≤ (Z^4)^n := by
    rw [← pow_mul,← pow_add,← pow_mul]
    exact pow_le_pow_right₀ hZ (by omega)
  calc
    _ ≤ T * (D * (Z^2)^(n+2)) * S^2 / (Z^n * (Z^2)^(n+2)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = T * D * S^2 / Z^n := by field_simp
    _ ≤ _ := by
      simpa only [mul_one] using BB.Second.pay hx hc ht hd he (R:=1) zero_le_one hs hu

private theorem scaled_m {M u : ℕ} {K E : ℝ} {m : ℤ}
    (hK : 1 ≤ K) (hM : (M:ℝ) ≤ 2 * E * K) (hm : m ∈ nz (M/u)) :
    |(m:ℝ)*u/K| ≤ 2*E := by
  have hmp : |m| ≤ ((M/u:ℕ):ℤ) := abs_le.mpr <| mem_Icc.mp (mem_erase.mp hm).2
  have hmr : |(m:ℝ)| ≤ ((M/u:ℕ):ℝ) := by
    have hi : ((|m|:ℤ):ℝ) ≤ (((M/u:ℕ):ℤ):ℝ) := Int.cast_le.mpr hmp
    simpa only [Int.cast_abs,Int.cast_natCast] using hi
  have hdiv : ((M/u:ℕ):ℝ)*u ≤ M := by exact_mod_cast Nat.div_mul_le_self M u
  rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (u:ℝ)), abs_of_pos (by linarith : 0 < K),
    div_le_iff₀ (by linarith)]
  exact (mul_le_mul_of_nonneg_right hmr (Nat.cast_nonneg u)).trans (hdiv.trans hM)

variable {H A F M γ a b e u J r s Ymax : ℕ} {B C K U₀ : ℝ}

private theorem inverse_step (h : Profile.PacketData H A F M γ a b e u J r s Ymax B C K U₀) :
    ((r*s:ℕ):ℝ)*e/((J:ℝ)*B) ≤ (H:ℝ)^5 := by
  have hb := h.bp
  have hj := h.jp
  have h₁ : 1 ≤ (H:ℝ)*(J*B) := h.xb.trans
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hb.le (by exact_mod_cast hj)) (by positivity))
  have hr : (↑(r*s:ℕ):ℝ) ≤ H := by exact_mod_cast h.level_nat
  have ht : (e:ℝ) ≤ (H:ℝ)^3 := by exact_mod_cast h.eh
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ (H:ℝ) * (H:ℝ)^3 * 1 := by rw [mul_one]; gcongr
    _ ≤ (H:ℝ) * (H:ℝ)^3 * ((H:ℝ)*(J*B)) := by gcongr
    _ = _ := by ring

private theorem ratio_pos (h : Profile.PacketData H A F M γ a b e u J r s Ymax B C K U₀) :
    (b:ℝ)/a ∈ Set.Icc (1/2:ℝ) 2 := by
  refine ⟨?_,(le_abs_self _).trans h.ratio_le⟩
  have ha : 0 < a := h.ra ▸ Nat.mul_pos h.ro.pos h.jp
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < γ by exact_mod_cast h.gp)
  linarith [h.ga',h.gb]

theorem sample_bound (w g : 𝓢(ℝ,ℂ)) (hw : Function.support (w : ℝ → ℂ) ⊆ Set.Icc (1/2:ℝ) 8) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
    ∀ {A F M γ a b e u J r s Ymax : ℕ} {B C K U₀ : ℝ} {σ : ℤ},
    MR.Profile.PacketData H A F M γ a b e u J r s Ymax B C K U₀ → |σ| = 1 →
    ∀ U V : ℝ, U * ((b:ℝ)/a) = V →
    ∀ f ∈ Icc 1 (F/vPart e u A), ∀ m ∈ nz (M/u), ∀ j y : ℤ,
    let W := packetSample w g (BB.Separate.test U) (BB.Separate.test V) B C K F A γ a b e u J r s σ f m j y
    let k₀ := packetCut H r s e J B
    ‖W 0‖ ≤ D ∧ Summable (fun k : ℤ => if k.natAbs ≤ k₀ then (0:ℝ) else ‖W k‖) ∧
    (∑' k : ℤ, if k.natAbs ≤ k₀ then (0:ℝ) else ‖W k‖) ≤ D/(H:ℝ)^100 := by
  obtain ⟨n,h4,hn⟩ : ∃ n : ℕ, 4 ≤ n ∧ (1/10^9:ℝ)*(n:ℝ) = ((110:ℕ):ℝ) :=
    ⟨110000000000,by decide,by norm_num⟩
  obtain ⟨E,hE,h₀⟩ := BB.Second.whole_bound w g hw
  obtain ⟨D,hD,h₁⟩ := shifted_tail w g hw (n+2)
  obtain ⟨T,hT,h₂⟩ := BB.Second.sum_tail
  refine ⟨E+T*D,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1] with H hH
  intro A F M γ a b e u J r s Ymax B C K U₀ σ h hσ U V hUV f hf m hm j y W k₀
  have hr := h.ro.pos
  have hs := h.so.pos
  have hj := h.jp
  have he := h.ep
  have hb := h.bp
  have hF := h.fp
  have hH' : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hn' : |(f:ℝ)*vPart e u A/F| ≤ 2 := by
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    have hu : (f:ℝ)*vPart e u A ≤ F := by
      exact_mod_cast (Nat.mul_le_mul_right _ (mem_Icc.mp hf).2).trans (Nat.div_mul_le_self F _)
    linarith
  constructor
  · exact (h₀ U V _ _ _ _ _ _ _).trans (le_add_of_nonneg_right (mul_pos hT hD).le)
  let t := (J:ℝ)*B/(((r*s:ℕ):ℝ)*e)
  let X := (H:ℝ)^(1/10^9:ℝ)
  have ht : 0 < t := by unfold t; positivity
  have hX : 1 ≤ X := Real.one_le_rpow hH' (by norm_num)
  have inv : 1/t = ((r*s:ℕ):ℝ)*e/((J:ℝ)*B) := by rw [one_div]; exact inv_div _ _
  have hk : X^4 ≤ k₀*t := by
    rw [← div_le_iff₀ ht, div_eq_mul_one_div, inv]
    exact Nat.le_ceil _
  have hh : ∀ k : ℤ, k ≠ 0 → ‖W k‖ * |(k:ℝ)*t|^(n+2) ≤ D*(X^2)^(n+2) := by
    intro k hk'
    unfold W packetSample
    rw [show (k:ℝ)*J*B/(((r*s:ℕ):ℝ)*e) = (k:ℝ)*t by unfold t; ring]
    exact h₁ U V _ _ _ _ _ _ _ X hUV (ratio_pos h) hX (h.phase_le hσ)
      (scaled_m h.kp h.mh hm) hn' (mul_ne_zero (by exact_mod_cast hk') ht.ne')
  obtain ⟨hS,hT'⟩ := h₂ n k₀ t (X^4) _ W ht (by positivity) hk (by positivity) hh
  exact ⟨hS,hT'.trans (shifted_pay hH' h4 hn hT.le hD.le hE (by positivity)
    (inv.trans_le (inverse_step h)))⟩

end MR.Second
end
