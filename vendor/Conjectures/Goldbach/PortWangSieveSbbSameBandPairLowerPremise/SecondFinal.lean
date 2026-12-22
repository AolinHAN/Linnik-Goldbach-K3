import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.ProfileTail
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.ProfileScales
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MCutWeight
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SecondLine
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SecondBranch
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SecondSample
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.LineProfile
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SecondPacketCost
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.ProfileFinish

/- SecondSampleBound -/
section

/-! Uniform bounds for the individual sampled packets. The cutoff
argument uses the inverse square summable majorant from MCutTail. -/
open Filter Finset MeasureTheory Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap
noncomputable section
namespace BB.Second

private theorem whole_bound (w g : 𝓢(ℝ,ℂ))
    (hw : Function.support (w : ℝ → ℂ) ⊆ Set.Icc (1/2:ℝ) 8) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ U V p z η ξ κ μ ν : ℝ,
      ‖Profile.profile w g (Separate.test U) (Separate.test V) p z η ξ κ μ ν‖ ≤ D := by
  let b := SchwartzMap.seminorm ℝ 0 0 (E := ℝ) (F := ℂ)
  have hb (f : 𝓢(ℝ,ℂ)) : 0 ≤ b f := (norm_nonneg _).trans (f.norm_le_seminorm ℝ 0)
  let T := b w * b g * b Separate.ψ * b Separate.ψ
  have hT : 0 ≤ T := by
    have := hb w
    have := hb g
    have := hb Separate.ψ
    unfold T
    positivity
  refine ⟨T/(1/2) * volume.real (Set.Icc (1/2:ℝ) 8),by positivity,?_⟩
  intro U V p z η ξ κ μ ν
  rw [Profile.profile, ←setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Set.Icc (1/2:ℝ) 8) (fun ζ hζ => by simp [Function.notMem_support.mp (mt (@hw ζ) hζ)])]
  refine norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top fun ζ hζ => ?_
  have hwave (t : ℝ) : ‖crossCuspExp t‖ = 1 := by simp [crossCuspExp, Complex.norm_exp]
  simp only [Separate.test_apply,norm_div,norm_mul,norm_star,hwave,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (by linarith [hζ.1] : 0 < ζ)]
  refine div_le_div₀ hT ?_ (by norm_num) hζ.1
  unfold T b
  gcongr <;> exact SchwartzMap.norm_le_seminorm ℝ _ _

private theorem sum_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ (a M : ℕ) (t R B : ℝ) (f : ℤ → ℂ),
      0 < t → 0 < R → R ≤ M*t → 0 ≤ B →
      (∀ m : ℤ, m ≠ 0 → ‖f m‖ * |(m:ℝ)*t|^(a+2) ≤ B) →
      Summable (fun m : ℤ => if m.natAbs ≤ M then (0:ℝ) else ‖f m‖) ∧
      (∑' m : ℤ, if m.natAbs ≤ M then (0:ℝ) else ‖f m‖) ≤ C*B*(1/t)^2/R^a := by
  let W := fun m : ℤ => (|(m : ℝ)| ^ 2)⁻¹
  have hw (m : ℤ) : 0 ≤ W m := by unfold W; positivity
  have hw' : Summable W := First.summable_inv_sq
  refine ⟨1 + ∑' m, W m, by have : 0 ≤ ∑' m, W m := tsum_nonneg hw; positivity, ?_⟩
  intro a M t R B f ht hR hM hB hf
  let L := B * (1/t)^2 / R^a
  have hL : 0 ≤ L := by unfold L; positivity
  have hb (m : ℤ) : (if m.natAbs ≤ M then (0:ℝ) else ‖f m‖) ≤ W m * L := by
    split
    · exact mul_nonneg (hw m) hL
    next hm =>
      have hi : (M : ℤ) < |m| := by rw [← Int.natCast_natAbs]; omega
      have hm0 : m ≠ 0 := by omega
      have habs : 0 < |(m : ℝ)| := abs_pos.mpr (by exact_mod_cast hm0)
      have hr : R ≤ |(m : ℝ)| * t := hM.trans <| mul_le_mul_of_nonneg_right
        (by exact_mod_cast hi.le) ht.le
      have hh := hf m hm0
      rw [abs_mul, abs_of_pos ht, pow_add] at hh
      have hh' : ‖f m‖ * (R^a * (|(m:ℝ)| * t)^2) ≤ B := by
        refine le_trans ?_ hh
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hr _) (sq_nonneg _)) (norm_nonneg _)
      refine ((le_div_iff₀ (by positivity)).mpr hh').trans_eq ?_
      dsimp [W, L]
      field_simp
  have hs := (hw'.mul_right L).of_nonneg_of_le (fun m => by split <;> positivity) hb
  refine ⟨hs,(hs.tsum_le_tsum hb (hw'.mul_right L)).trans ?_⟩
  rw [tsum_mul_right]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hL).trans_eq
    (by unfold L; ring)

variable {H A F M γ a b e u J r s Ymax : ℕ} {B C K : ℝ}

private theorem inverse_step (h : Profile.PacketData H A F M γ a b e u J r s Ymax B C K) :
    ((r*s:ℕ):ℝ)*e/((J:ℝ)*B) ≤ (H:ℝ)^5 := by
  have hH : (1:ℝ) ≤ H := by exact_mod_cast (h.ap.trans_le h.ah : 0 < H)
  have he : ((H:ℝ)^(1/10^9:ℝ))^100 ≤ H := by
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (H:ℝ))]
    exact (Real.rpow_le_rpow_of_exponent_le hH (by norm_num : (1/10^9:ℝ)*↑(100:ℕ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  have hb := h.bp
  have hj := h.jp
  have h₁ : 1 ≤ (H:ℝ)*(J*B) := h.eb.trans
    (mul_le_mul he (le_mul_of_one_le_left hb.le (by exact_mod_cast hj)) hb.le (by positivity))
  have hr : (↑(r*s:ℕ):ℝ) ≤ H := by exact_mod_cast h.level_nat
  have ht : (e:ℝ) ≤ (H:ℝ)^3 := by exact_mod_cast h.eh
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ (H:ℝ) * (H:ℝ)^3 * 1 := by rw [mul_one]; gcongr
    _ ≤ (H:ℝ) * (H:ℝ)^3 * ((H:ℝ)*(J*B)) := by gcongr
    _ = _ := by ring

private theorem ratio_pos (h : Profile.PacketData H A F M γ a b e u J r s Ymax B C K) :
    (b:ℝ)/a ∈ Set.Icc (1/2:ℝ) 2 := by
  refine ⟨?_,(le_abs_self _).trans h.ratio_le⟩
  have ha : 0 < a := h.ra ▸ Nat.mul_pos h.ro.pos h.jp
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < γ by exact_mod_cast h.gp)
  linarith [h.ga',h.gb]

private theorem pay {T D E R x S : ℝ} {n : ℕ} (hx : 1 ≤ x)
    (hc : (1/10^9:ℝ)*(n:ℝ) = ((110:ℕ):ℝ))
    (ht : 0 ≤ T) (hd : 0 ≤ D) (he : 0 ≤ E) (hr : 0 ≤ R)
    (hs : 0 ≤ S) (hu : S ≤ x^5) :
    T * (D * R) * S^2 / (x^(1/10^9:ℝ))^n ≤ (E+T*D)*R / x^100 := by
  have hx' : 0 < x := by linarith
  rw [← Real.rpow_mul_natCast hx'.le, hc,Real.rpow_natCast]
  calc
    _ ≤ T*(D*R)*(x^5)^2/x^110 := by gcongr
    _ = T*D*R/x^100 := by field_simp
    _ ≤ _ := by gcongr; linarith

private theorem tail_global (w g : 𝓢(ℝ,ℂ)) (hw : Function.support (w : ℝ → ℂ) ⊆ Set.Icc (1/2:ℝ) 8)
    (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ U V p z η ξ κ μ ν : ℝ, p ∈ Set.Icc (1/2:ℝ) 2 → |z| ≤ 10^7 →
      |ν| ≤ 2 → κ ≠ 0 →
      ‖Profile.profile w g (Separate.test U) (Separate.test V) p z η ξ κ μ ν‖ * |κ|^n ≤
      D*(1+|U|+|V|)^n := by
  obtain ⟨D,hD,h⟩ := Profile.profile_tail w g hw n
  refine ⟨D,hD,fun U V p z η ξ κ μ ν hp hz hn hk => ?_⟩
  by_cases he : 1/10^8 ≤ |η| ∧ |η| ≤ 10^11
  · exact (le_div_iff₀ (by positivity)).mp (h U V p z η ξ κ μ ν hp hz he.1 he.2 hn hk)
  have hab : |p| ≤ 2 := abs_le.mpr ⟨by linarith [hp.1],hp.2⟩
  have hout : 10^10 < |η| ∨ |η| < 1/10^7 := by
    by_contra! hneg
    exact he ⟨by linarith [hneg.2],by linarith [hneg.1]⟩
  rw [Profile.Reg.profile_vanish w g hw p z η ξ U V κ μ ν hab (.inr hout), norm_zero, zero_mul]
  positivity

theorem sample_bound (w g : 𝓢(ℝ,ℂ)) (hw : Function.support (w : ℝ → ℂ) ⊆ Set.Icc (1/2:ℝ) 8) :
    ∃ (m₀ : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
    ∀ {A F M γ a b e u J r s Ymax : ℕ} {B C K : ℝ} {σ : ℤ},
    Profile.PacketData H A F M γ a b e u J r s Ymax B C K → |σ| = 1 →
    ∀ U V : ℝ, ∀ f ∈ Icc 1 (F/vPart e u A), ∀ m ∈ nz (M/u), ∀ j y : ℤ,
    let W := packetSample w g (Separate.test U) (Separate.test V) B C K F A γ a b e u J r s σ f m j y
    let k₀ := packetCut H r s e J B
    let R := D*(1+|U|+|V|)^m₀
    ‖W 0‖ ≤ R ∧ Summable (fun k : ℤ => if k.natAbs ≤ k₀ then (0:ℝ) else ‖W k‖) ∧
    (∑' k : ℤ, if k.natAbs ≤ k₀ then (0:ℝ) else ‖W k‖) ≤ R/(H:ℝ)^100 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (1/10^9:ℝ)*(n:ℝ) = ((110:ℕ):ℝ) :=
    ⟨110000000000, by norm_num⟩
  obtain ⟨E,hE,h₀⟩ := whole_bound w g hw
  obtain ⟨D,hD,h₁⟩ := tail_global w g hw (n+2)
  obtain ⟨T,hT,h₂⟩ := sum_tail
  refine ⟨n+2,E+T*D,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1] with H hH
  intro A F M γ a b e u J r s Ymax B C K σ h hσ U V f hf m _ j y W k₀ R₀
  have hr := h.ro.pos
  have hs := h.so.pos
  have hj := h.jp
  have he := h.ep
  have hb := h.bp
  have hF := h.fp
  have hH' : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hx : 1 ≤ 1+|U|+|V| := by linarith [abs_nonneg U,abs_nonneg V]
  have hn' : |(f:ℝ)*vPart e u A/F| ≤ 2 := by
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    have hu : (f:ℝ)*vPart e u A ≤ F := by
      exact_mod_cast (Nat.mul_le_mul_right _ (mem_Icc.mp hf).2).trans (Nat.div_mul_le_self F _)
    linarith
  constructor
  · refine (h₀ U V _ _ _ _ _ _ _).trans ?_
    exact (le_add_of_nonneg_right (mul_pos hT hD).le).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hx))
  let t := (J:ℝ)*B/(((r*s:ℕ):ℝ)*e)
  let X := (H:ℝ)^(1/10^9:ℝ)
  have ht : 0 < t := by unfold t; positivity
  have hX : 0 < X := by unfold X; positivity
  have inv : 1/t = ((r*s:ℕ):ℝ)*e/((J:ℝ)*B) := by rw [one_div]; exact inv_div _ _
  have hk : X ≤ k₀*t := by
    rw [← div_le_iff₀ ht, div_eq_mul_one_div, inv]
    exact Nat.le_ceil _
  have hh : ∀ k : ℤ, k ≠ 0 → ‖W k‖ * |(k:ℝ)*t|^(n+2) ≤ D*(1+|U|+|V|)^(n+2) := by
    intro k hk'
    unfold W packetSample
    rw [show (k:ℝ)*J*B/(((r*s:ℕ):ℝ)*e) = (k:ℝ)*t by unfold t; ring]
    exact h₁ U V _ _ _ _ _ _ _ (ratio_pos h) (h.phase_le hσ) hn'
      (mul_ne_zero (by exact_mod_cast hk') ht.ne')
  obtain ⟨hS,hT'⟩ := h₂ n k₀ t X _ W ht hX hk (by positivity) hh
  exact ⟨hS,hT'.trans (pay hH' hn hT.le hD.le hE (by positivity) (by positivity)
    (inv.trans_le (inverse_step h)))⟩

end BB.Second
end

end

/- SecondSupport -/
section

open Finset
noncomputable section
namespace BB.Second

theorem dualWeight_support {w g G₁ G₂ : ℝ → ℂ} {B C K : ℝ} {Cmax L : ℕ}
    (hB : 0 < B) (hC : 0 < C)
    (hw : Function.support w ⊆ Set.Icc (1/2:ℝ) 8)
    (hG₁ : Function.support G₁ ⊆ Set.Icc (-10^9:ℝ) (-1/10^6))
    (hG₂ : Function.support G₂ ⊆ Set.Icc (-10^9:ℝ) (-1/10^6))
    (hCmax : 8*C ≤ Cmax) (hL : 10^9 * (8*C) ≤ B*L)
    {f c : ℕ} {m Y Z : ℤ} (h : dualWeight w g G₁ G₂ B C K f m c Y Z ≠ 0) :
    c ≤ Cmax ∧ Y ≠ 0 ∧ Y.natAbs ≤ L ∧ Z.natAbs ≤ L := by
  have hwc : w (c/C) ≠ 0 := by
    intro hz
    exact h (by simp [dualWeight,hz])
  obtain ⟨hlo,hhi⟩ := hw hwc
  have hc : (0:ℝ) < c := by linarith [(le_div_iff₀ hC).mp hlo]
  have hcmax := (div_le_iff₀ hC).mp hhi
  have hY : G₂ (B*Y/c) ≠ 0 := by
    intro hz
    exact h (by simp [dualWeight,hz])
  have hZ : G₁ (B*Z/c) ≠ 0 := by
    intro hz
    exact h (by simp [dualWeight,hz])
  have bound (z : ℤ) (hz : B*z/c ∈ Set.Icc (-10^9:ℝ) (-1/10^6)) :
      z ≠ 0 ∧ z.natAbs ≤ L := by
    have hz' : (z:ℝ) < 0 := neg_of_mul_neg_right
      (by linarith [(div_le_iff₀ hc).mp hz.2]) hB.le
    have hlim : -(z:ℝ) ≤ L := by
      apply le_of_mul_le_mul_left _ hB
      linarith only [hL,(le_div_iff₀ hc).mp hz.1,hcmax]
    have hz'' : z < 0 := by exact_mod_cast hz'
    have hh : -z ≤ (L:ℤ) := by exact_mod_cast hlim
    omega
  exact ⟨by exact_mod_cast hcmax.trans hCmax, (bound _ (hG₂ hY)).1,
    (bound _ (hG₂ hY)).2, (bound _ (hG₁ hZ)).2⟩

end BB.Second
end

end

/- SecondCharge -/
section

/-! Exact identification of each arithmetic contribution with a complete packet. -/

open Finset Filter
open scoped SchwartzMap
noncomputable section
namespace BB.Second

theorem charge_eq_packet {γ a b Cmax Ymax A F M e u J r s : ℕ} {σ : ℤ} {B C K : ℝ}
    (hB : 0 < B) (hC : 0 < C) (hK : 0 < K) (hF : 0 < F)
    (he : 0 < e) (hu : 0 < u) (hg : 0 < γ) (hb : 0 < b)
    (hr : 0 < r) (hJ : 0 < J) (ha : r*J = a) (hs : s = γ*b*J) (her : r.Coprime e)
    (w g G₁ G₂ : 𝓢(ℝ,ℂ)) (hw : Function.support (w : ℝ → ℂ) ⊆ Set.Icc (1/2:ℝ) 8)
    (hmax : 8*C ≤ Cmax) :
    charge γ a b Cmax Ymax A F M e u J σ (dualWeight w g G₁ G₂ B C K) =
      (e:ℂ)⁻¹ * packet r s (γ*J) e (A / wPart e u A) (F / vPart e u A)
        (M / u) Ymax σ (packetJ r ((a+b)*Ymax))
        (packetSample w g G₁ G₂ B C K F A γ a b e u J r s σ) := by
  have har : a / J = r := ha ▸ Nat.mul_div_cancel _ hJ
  simp only [charge,branch,har,← hs,packet,packetJ,mul_sum]
  refine sum_congr rfl fun f _ => sum_congr rfl fun m _ => sum_congr rfl fun j hj =>
    sum_congr rfl fun y hy => ?_
  have hje := (mem_filter.mp hj).2.mul_right her
  obtain ⟨hy',hc⟩ := mem_filter.mp hy
  have hline := line_profile (A:=A) hB hC hK (by exact_mod_cast hF : 0 < (F:ℝ))
    he hu hg hb hr hJ ha hs w g G₁ G₂ hw hmax σ m j y f (mem_nz.mp hy').1 hc hje
  dsimp only at hline
  have hu' : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  rw [hline,← mul_assoc, mul_inv_rev,← mul_assoc, mul_inv_cancel₀ hu', one_mul]
  rfl

end BB.Second
end

end

/- SecondProfile -/
section

/-! Joining the finite signed packet estimate to the zero mode and the tail. -/

open Finset Filter
open scoped SchwartzMap
noncomputable section
namespace BB.Second

private lemma join_bounds {h d u z : ℝ} (hh : 0 ≤ h) (hd : 0 ≤ d)
    (hu : 1 ≤ u) (hz : 0 ≤ z) (m : ℕ) :
    h * u^7 * z + 10^14 * h * (d*u^m) * z ≤ (1+10^14*d) * h * u^max 7 m * z := by
  have h₁ := pow_le_pow_right₀ hu (le_max_left 7 m)
  have h₂ := pow_le_pow_right₀ hu (le_max_right 7 m)
  calc
    _ ≤ h * u^max 7 m * z + 10^14 * h * (d*u^max 7 m) * z := add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hh) hz)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h₂ hd) (by positivity)) hz)
    _ = _ := by ring

theorem profile_total (w g : 𝓢(ℝ,ℂ)) (hw : Function.support (w : ℝ → ℂ) ⊆ Set.Icc (1/2:ℝ) 8) :
    ∃ (m₀ : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
    ∀ {A F M γ a b e u J r s Ymax : ℕ} {B C K : ℝ} {σ : ℤ},
      Profile.PacketData H A F M γ a b e u J r s Ymax B C K →
      M ≤ H^10 → Ymax ≤ H^10 → |σ| = 1 → ∀ U V : ℝ,
    B^2/(e:ℝ) *
      ‖packet r s (γ*J) e (A / wPart e u A) (F / vPart e u A) (M / u)
        Ymax σ (packetJ r ((a+b)*Ymax))
        (packetSample w g (Separate.test U) (Separate.test V) B C K F A γ a b e u J r s σ)‖ ≤
      D * (H:ℝ)^(1/4+1/20000:ℝ) * (1+|U|+|V|)^m₀ *
        F*K*Real.sqrt B*Real.sqrt γ/(vPart e u A:ℝ) := by
  obtain ⟨m₀,D,hD,hS⟩ := sample_bound w g hw
  refine ⟨max 7 m₀,1+10^14*D,by positivity,?_⟩
  filter_upwards [hS, Profile.packet_input w g hw, packet_bound (1/100000) (by norm_num)]
    with H hs hp hc A F M γ a b e u J r s Ymax B C K σ h hM hY hσ U V
  let W := packetSample w g (Separate.test U) (Separate.test V) B C K F A γ a b e u J r s σ
  let T := (a+b)*Ymax
  let jk := packetJ r (Profile.clip T (B/r))
  let R := D*(1+|U|+|V|)^m₀
  have hR : 0 ≤ R := by unfold R; positivity
  have ht := hs h hσ U V
  have hkill (f : ℕ) (m j y k : ℤ) (hξ : 10^12 < |(j:ℝ)*B/r|) : W f m j y k = 0 :=
    Profile.Reg.profile_vanish w g hw _ _ _ _ _ _ _ _ _ h.ratio_le (.inl hξ)
  have h₁ := h.scale T
  have h₂ : s ≤ H^10 := (Nat.le_mul_of_pos_left s h.ro.pos).trans
    (h.level_nat.trans (Nat.le_self_pow (by decide) H))
  have h₃ : F / vPart e u A ≤ H^10 := (Nat.div_le_self _ _).trans
    (h.fh.trans (Nat.le_self_pow (by decide) H))
  have h₄ : M / u ≤ H^10 := (Nat.div_le_self _ _).trans hM
  have heq := packet_clip (s:=s) (d:=γ*J) (e:=e) (L:=A / wPart e u A)
    (F:=F/vPart e u A) (M:=M/u) (Y:=Ymax) (K:=packetCut H r s e J B) (T:=T) (σ:=σ)
    h.ro.pos h.bp W hkill
  have hcost := hc (d:=γ*J) (e:=e) (K:=packetCut H r s e J B)
    h.ro.pos h₁.lp h.so.pos (h₁.lcop.of_dvd_right (dvd_mul_left s r)) h₁.lH h₂ h₃ h₄ hY hσ
    hR (R:=R) (E:=R/(H:ℝ)^100) (by positivity) jk W
    (fun f hf m hm j _ y _ _ => (ht f hf m hm j y).1)
    (fun f hf m hm j _ y _ _ => (ht f hf m hm j y).2)
  rw [← heq.1,← heq.2,add_assoc] at hcost
  have hinner := hp h hσ U V
  refine (mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ B^2/(e:ℝ))).trans ?_
  rw [mul_add]
  refine (add_le_add hinner (packet_expense h hY hR T)).trans ?_
  have hp₁ : 1 ≤ 1+|U|+|V| := by linarith [abs_nonneg U,abs_nonneg V]
  have hk : 0 ≤ K := le_trans zero_le_one h.kp
  have le := join_bounds (h:=(H:ℝ)^(1/4+1/20000:ℝ)) (by positivity) hD hp₁
    (z:=(F:ℝ)*K*Real.sqrt B*Real.sqrt γ/(vPart e u A:ℝ)) (by positivity) m₀
  unfold R
  simp only [← mul_div_assoc,← mul_assoc] at le ⊢
  exact le

end BB.Second
end

end

/- SecondFinal -/
section

/-! The full second completion, including the three exterior sums. -/
open Finset Filter
open scoped SchwartzMap
noncomputable section
namespace BB.Second

private lemma price_outer {H D : ℝ} (hH : 0 < H) (hD : D ≤ H^(1/100000:ℝ)) :
    H^(1/100000:ℝ) * (D * H^(1/4+1/20000:ℝ)) ≤ H^(1/4+0.00007:ℝ) := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD
    (by positivity : 0 ≤ H^(1/4+1/20000:ℝ))) (by positivity : 0 ≤ H^(1/100000:ℝ))).trans_eq ?_
  rw [← Real.rpow_add hH,← Real.rpow_add hH]
  norm_num

theorem before_profile (w g : 𝓢(ℝ,ℂ)) (hw : Function.support (w : ℝ → ℂ) ⊆ Set.Icc (1/2:ℝ) 8) :
    ∃ m₀ : ℕ, ∀ᶠ H : ℕ in atTop,
      ∀ {γ a b Cmax Ymax A F M : ℕ} {σ : ℤ} {B C K : ℝ},
      0 < γ → 0 < a → 0 < b → 0 < A → 0 < F → 0 < B → 0 < C → 0 < K →
      |σ| = 1 → Nat.Coprime a b → Nat.Coprime a γ → Squarefree a →
      A ≤ H → a ≤ H → Cmax ≤ H^10 → Ymax ≤ H^10 → M ≤ H^10 →
      8*C ≤ Cmax → 10^10*C/B ≤ Ymax →
      (∀ e ∈ Icc 1 Cmax, ∀ u ∈ Icc 1 Cmax, Nat.Coprime (e*u) (γ*a*b) →
        vPart e u A ≤ F → u ≤ M → ∀ J ∈ a.divisors,
          Profile.PacketData H A F M γ a b e u J (a/J) (γ*b*J) Ymax B C K) →
      ∀ U V : ℝ,
      ‖(B:ℂ)^2 * ∑ f ∈ Icc 1 F, ∑ m ∈ nz M,
        before γ a b Cmax Ymax (σ*A*f) m
          (dualWeight w g (Separate.test U) (Separate.test V) B C K f m)‖ ≤
      (H:ℝ)^(1/4+0.00007:ℝ) * (1+|U|+|V|)^m₀ * F * K * Real.sqrt B * Real.sqrt γ := by
  obtain ⟨m₀,D,hD,hp⟩ := profile_total w g hw
  have ht := (tendsto_rpow_atTop (show (0:ℝ) < 1/100000 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨m₀,?_⟩
  filter_upwards [eventually_ge_atTop 1,ht.eventually_ge_atTop D,hp,
    before_bound (1/100000) (by norm_num)] with H hH hDH hpH ho
  intro γ a b Cmax Ymax A F M σ B C K hg ha hb hA hF hB hC hK hσ hab hag hsq
    hAH haH hCmax hY hM hc hy hpacket U V
  let Z := D*(H:ℝ)^(1/4+1/20000:ℝ)*(1+|U|+|V|)^m₀*F*K*Real.sqrt B*Real.sqrt γ
  let W := dualWeight w g (Separate.test U) (Separate.test V) B C K
  have hW : ∀ f ∈ Icc 1 F, ∀ m ∈ nz M, ∀ c Y X, W f m c Y X ≠ 0 →
      c ≤ Cmax ∧ Y ≠ 0 ∧ Y.natAbs ≤ Ymax ∧ X.natAbs ≤ Ymax := by
    intro f _ m _ c Y X h
    refine dualWeight_support hB hC hw (Separate.test_support U) (Separate.test_support V)
      hc ?_ h
    linarith only [hC,(div_le_iff₀ hB).mp hy]
  have hX : ∀ e ∈ Icc 1 Cmax, ∀ u ∈ Icc 1 Cmax, Nat.Coprime (e*u) (γ*a*b) →
      vPart e u A ≤ F → u ≤ M → ∀ J ∈ a.divisors,
      ‖charge γ a b Cmax Ymax A F M e u J σ W‖ ≤ Z / B^2 / (vPart e u A:ℝ) := by
    intro e he u hu hcop hv huM J hJ
    have h := hpacket e he u hu hcop hv huM J hJ
    have hc' := charge_eq_packet (Ymax:=Ymax) (A:=A) (M:=M) (σ:=σ) hB hC hK hF h.ep
      h.up hg hb h.ro.pos h.jp h.ra h.sb h.recp w g (Separate.test U) (Separate.test V) hw hc
    unfold W
    rw [hc',norm_mul,norm_inv,Complex.norm_natCast,div_right_comm,
      le_div_iff₀ (by positivity : 0 < B^2),mul_comm _ (B^2),← mul_assoc,← div_eq_mul_inv]
    exact hpH h hM hY hσ U V
  have hx := ho hg ha hb hA hσ hab hag hsq hAH haH hCmax
    (R:=Z/B^2) (by unfold Z; positivity) W hW hX
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hB]
  refine (mul_le_mul_of_nonneg_left hx (sq_nonneg B)).trans ?_
  calc
    _ = (H:ℝ)^(1/100000:ℝ) * Z := by field_simp
    _ ≤ _ := by
      have hZ := price_outer (H:=(H:ℝ)) (D:=D) (by positivity) hDH
      unfold Z
      simp only [← mul_assoc] at hZ ⊢
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hZ (by positivity)) (by positivity))
          hK.le) (by positivity)) (by positivity)

end BB.Second
end

end
