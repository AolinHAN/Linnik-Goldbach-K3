import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSecondExpense
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSecondSampleBound
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrProfilePair
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SecondFinal
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.HFullOpen

/-!
Adapted from Goldbach-Proofs, SecondProfile.lean, SecondFinal.lean and
FirstFull.lean (Apache-2.0). The two modulation parameters have the same
ratio as the two reduced moduli. Only the spectral term needs the factor
corresponding to the square root of the scale ratio.
-/

open Finset Filter
open scoped FourierTransform SchwartzMap
noncomputable section
namespace MR.Second
open BB.Second

private lemma join_bounds {h d u z : ℝ} (hh : 0 ≤ h) (hd : 0 ≤ d)
    (hu : 1 ≤ u) (hz : 0 ≤ z) :
    h * u * z + 10^14 * h * d * z ≤ (1+10^14*d) * h * u * z := by
  calc
    _ ≤ h * u * z + 10^14 * h * d * z * u :=
      by exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hu)
    _ = _ := by ring

theorem profile_total (w g : 𝓢(ℝ,ℂ))
    (hP : ∀ᶠ H : ℕ in atTop, MR.Profile.PacketAt w g H)
    (hw : Function.support (w : ℝ → ℂ) ⊆ Set.Icc (1/2:ℝ) 8) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
    ∀ {A F M γ a b e u J r s Ymax : ℕ} {B C K U₀ : ℝ} {σ : ℤ},
      MR.Profile.PacketData H A F M γ a b e u J r s Ymax B C K U₀ →
      M ≤ H^10 → Ymax ≤ H^10 → |σ| = 1 → ∀ U V : ℝ, U * ((b:ℝ)/a) = V →
    B^2/(e:ℝ) *
      ‖packet r s (γ*J) e (A / wPart e u A) (F / vPart e u A) (M / u)
        Ymax σ (packetJ r ((a+b)*Ymax))
        (packetSample w g (BB.Separate.test U) (BB.Separate.test V) B C K F A γ a b e u J r s σ)‖ ≤
      D * (H:ℝ)^(1/4+1/20000:ℝ) * Real.sqrt U₀ *
        F*K*Real.sqrt B*Real.sqrt γ/(vPart e u A:ℝ) := by
  obtain ⟨D,hD,hS⟩ := MR.Second.sample_bound w g hw
  refine ⟨1+10^14*D,by positivity,?_⟩
  filter_upwards [hS, hP, packet_bound (1/100000) (by norm_num)]
    with H hs hp hc A F M γ a b e u J r s Ymax B C K U₀ σ h hM hY hσ U V hUV
  let W := packetSample w g (BB.Separate.test U) (BB.Separate.test V) B C K F A γ a b e u J r s σ
  let T := (a+b)*Ymax
  let jk := packetJ r (BB.Profile.clip T (B/r))
  have ht := hs h hσ U V hUV
  have hkill (f : ℕ) (m j y k : ℤ) (hξ : 10^12 < |(j:ℝ)*B/r|) : W f m j y k = 0 :=
    BB.Profile.Reg.profile_vanish w g hw _ _ _ _ _ _ _ _ _ h.ratio_le (.inl hξ)
  have h₁ := h.scale T
  have h₂ : s ≤ H^10 := (Nat.le_mul_of_pos_left s h.ro.pos).trans
    (h.level_nat.trans (Nat.le_self_pow (by decide) H))
  have h₃ : F / vPart e u A ≤ H^10 := (Nat.div_le_self _ _).trans
    (h.fh.trans (Nat.le_self_pow (by decide) H))
  have h₄ : M / u ≤ H^10 := (Nat.div_le_self _ _).trans hM
  have heq := packet_clip (s:=s) (d:=γ*J) (e:=e) (L:=A / wPart e u A)
    (F:=F/vPart e u A) (M:=M/u) (Y:=Ymax) (K:=MR.Second.packetCut H r s e J B) (T:=T) (σ:=σ)
    h.ro.pos h.bp W hkill
  have hcost := hc (d:=γ*J) (e:=e) (K:=MR.Second.packetCut H r s e J B)
    h.ro.pos h₁.lp h.so.pos (h₁.lcop.of_dvd_right (dvd_mul_left s r)) h₁.lH h₂ h₃ h₄ hY hσ
    hD (R:=D) (E:=D/(H:ℝ)^100) (by positivity) jk W
    (fun f hf m hm j _ y _ _ => (ht f hf m hm j y).1)
    (fun f hf m hm j _ y _ _ => (ht f hf m hm j y).2)
  rw [← heq.1,← heq.2,add_assoc] at hcost
  have hinner := hp h hσ U V hUV
  refine (mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ B^2/(e:ℝ))).trans ?_
  rw [mul_add]
  have hk : 0 ≤ K := le_trans zero_le_one h.kp
  have hbs : B ≤ s :=
    h.bk.trans ((le_mul_of_one_le_right hk (by exact_mod_cast h.jp : (1:ℝ) ≤ J)).trans h.sk_le.1)
  have hH : 1 ≤ (H:ℝ) := by exact_mod_cast (h.ap.trans_le h.ah : 0 < H)
  have hzero := MR.Second.packet_expense (A:=A) (F:=F) hH h.gp h.ep h.up h.ro.pos
    h.so.pos h.bp hbs hk h.level h.level_nat h.mh hY hD T
  refine (add_le_add hinner hzero).trans ?_
  have le := join_bounds (h:=(H:ℝ)^(1/4+1/20000:ℝ)) (by positivity) hD
    (Real.one_le_sqrt.mpr h.u₀)
    (z:=(F:ℝ)*K*Real.sqrt B*Real.sqrt γ/(vPart e u A:ℝ)) (by positivity)
  simp only [← mul_div_assoc,← mul_assoc] at le ⊢
  exact le

private lemma price_outer {H D : ℝ} (hH : 0 < H) (hD : D ≤ H^(1/100000:ℝ)) :
    H^(1/100000:ℝ) * (D * H^(1/4+1/20000:ℝ)) ≤ H^(1/4+0.00007:ℝ) := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD
    (by positivity : 0 ≤ H^(1/4+1/20000:ℝ))) (by positivity : 0 ≤ H^(1/100000:ℝ))).trans_eq ?_
  rw [← Real.rpow_add hH,← Real.rpow_add hH]
  norm_num

theorem before_profile (w g : 𝓢(ℝ,ℂ))
    (hP : ∀ᶠ H : ℕ in atTop, MR.Profile.PacketAt w g H)
    (hw : Function.support (w : ℝ → ℂ) ⊆ Set.Icc (1/2:ℝ) 8) :
    ∀ᶠ H : ℕ in atTop,
      ∀ {γ a b Cmax Ymax A F M : ℕ} {σ : ℤ} {B C K U₀ : ℝ},
      0 < γ → 0 < a → 0 < b → 0 < A → 0 < F → 0 < B → 0 < C → 0 < K →
      |σ| = 1 → Nat.Coprime a b → Nat.Coprime a γ → Squarefree a →
      A ≤ H → a ≤ H → Cmax ≤ H^10 → Ymax ≤ H^10 → M ≤ H^10 →
      8*C ≤ Cmax → 10^10*C/B ≤ Ymax →
      (∀ e ∈ Icc 1 Cmax, ∀ u ∈ Icc 1 Cmax, Nat.Coprime (e*u) (γ*a*b) →
        vPart e u A ≤ F → u ≤ M → ∀ J ∈ a.divisors,
          MR.Profile.PacketData H A F M γ a b e u J (a/J) (γ*b*J) Ymax B C K U₀) →
      ∀ U V : ℝ, U * ((b:ℝ)/a) = V →
      ‖(B:ℂ)^2 * ∑ f ∈ Icc 1 F, ∑ m ∈ nz M,
        before γ a b Cmax Ymax (σ*A*f) m
          (dualWeight w g (BB.Separate.test U) (BB.Separate.test V) B C K f m)‖ ≤
      (H:ℝ)^(1/4+0.00007:ℝ) * Real.sqrt U₀ * F * K * Real.sqrt B * Real.sqrt γ := by
  obtain ⟨D,hD,hp⟩ := MR.Second.profile_total w g hP hw
  have ht := (tendsto_rpow_atTop (show (0:ℝ) < 1/100000 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1,ht.eventually_ge_atTop D,hp,
    before_bound (1/100000) (by norm_num)] with H hH hDH hpH ho
  intro γ a b Cmax Ymax A F M σ B C K U₀ hg ha hb hA hF hB hC hK hσ hab hag hsq
    hAH haH hCmax hY hM hc hy hpacket U V hUV
  let Z := D*(H:ℝ)^(1/4+1/20000:ℝ)*Real.sqrt U₀*F*K*Real.sqrt B*Real.sqrt γ
  let W := dualWeight w g (BB.Separate.test U) (BB.Separate.test V) B C K
  have hW : ∀ f ∈ Icc 1 F, ∀ m ∈ nz M, ∀ c Y X, W f m c Y X ≠ 0 →
      c ≤ Cmax ∧ Y ≠ 0 ∧ Y.natAbs ≤ Ymax ∧ X.natAbs ≤ Ymax := by
    intro f _ m _ c Y X h
    refine dualWeight_support hB hC hw (BB.Separate.test_support U) (BB.Separate.test_support V)
      hc ?_ h
    linarith only [hC,(div_le_iff₀ hB).mp hy]
  have hX : ∀ e ∈ Icc 1 Cmax, ∀ u ∈ Icc 1 Cmax, Nat.Coprime (e*u) (γ*a*b) →
      vPart e u A ≤ F → u ≤ M → ∀ J ∈ a.divisors,
      ‖charge γ a b Cmax Ymax A F M e u J σ W‖ ≤ Z / B^2 / (vPart e u A:ℝ) := by
    intro e he u hu hcop hv huM J hJ
    have h := hpacket e he u hu hcop hv huM J hJ
    have hc' := charge_eq_packet (Ymax:=Ymax) (A:=A) (M:=M) (σ:=σ) hB hC hK hF h.ep
      h.up hg hb h.ro.pos h.jp h.ra h.sb h.recp w g (BB.Separate.test U) (BB.Separate.test V) hw hc
    unfold W
    rw [hc',norm_mul,norm_inv,Complex.norm_natCast,div_right_comm,
      le_div_iff₀ (by positivity : 0 < B^2),mul_comm _ (B^2),← mul_assoc,← div_eq_mul_inv]
    exact hpH h hM hY hσ U V hUV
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

end MR.Second

namespace MR.First
open BB.First

theorem full_bound_of
    (hP : ∀ᶠ H : ℕ in atTop, MR.Profile.PacketAt w (𝓕 g₀) H) :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K : ℕ} {B U₀ : ℝ} {t : ℤ} {d d' : ℕ},
      Scales H L F C K B U₀ → |t| = 1 →
      (K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d) →
      (K ≤ d' ∧ d' ≤ 2*K ∧ Odd d' ∧ L.Coprime d' ∧ Squarefree d') →
      ∀ v : ℝ, ‖fullOpen L F C K t v B d d' ⌈(H:ℝ)^(1/10^9:ℝ)*K⌉₊‖ ≤
      (H:ℝ)^(1/4+7/100000:ℝ) * Real.sqrt U₀ * F * K * Real.sqrt B * Real.sqrt (d.gcd d':ℕ) := by
  filter_upwards [MR.Second.before_profile w (𝓕 g₀) hP w_support, eventually_ge_atTop 100] with H hh hH L F C K B U₀ t d d' s ht hd hd' v
  obtain ⟨γ,a,b,Ymax,hg,ha,hb,_,hγ,haP,hbP,hA,hF,hB,hC,hK,
    hab,hag,hsq,hAH,haH,hCH,hYH,hMH,h8,h10,hpacket⟩ := MR.Profile.pair_scale hH s hd hd'
  have hY : 10^9 * ((8*C:ℕ):ℝ) / B ≤ Ymax :=
    (div_le_div_of_nonneg_right (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) C]) hB.le).trans h10
  have hUV : v*((d:ℝ)/K) * ((b:ℝ)/a) = v*((d':ℝ)/K) := by
    rw [← ha, ← hb]
    push_cast
    field_simp
  have hz := hh hγ haP hbP hA hF hB hC hK ht hab hag hsq hAH haH hCH hYH hMH h8 h10 hpacket
    (v*((d:ℝ)/K)) (v*((d':ℝ)/K)) hUV
  have hx := fullOpen_before L F C K t v hB γ a b ⌈(H:ℝ)^(1/10^9:ℝ)*K⌉₊ Ymax hY
  rw [ha,hb] at hx
  rw [hx,← hg]
  rw [show (0.00007:ℝ) = 7/100000 by norm_num] at hz
  exact hz

end MR.First
end
