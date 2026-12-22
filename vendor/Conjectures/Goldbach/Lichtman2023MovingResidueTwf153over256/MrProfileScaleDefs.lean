import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSelDyadDefs
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrDualPacketCut
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.ProfileScales
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.DualPositive

/- Adapted from Goldbach-Proofs (ProfileScaleDefs, ProfileScales, ProfileRanges,
PortWangSieveSbbSameBandPairLowerPremise, Apache-2.0). -/

/-! Parameters of a clipped packet in the second completion. -/
open Finset BB.Second
open scoped SchwartzMap
noncomputable section
namespace MR.Profile

structure PacketData (H A F M γ a b e u J r s Ymax : ℕ) (B C K U₀ : ℝ) : Prop where
  ap : 0 < A
  ah : A ≤ H
  fp : 0 < F
  fh : F ≤ H
  kp : 1 ≤ K
  kh : K ≤ H
  ep : 0 < e
  eh : e ≤ H^3
  up : 0 < u
  jp : 0 < J
  gp : 0 < γ
  bp : 0 < B
  bk : B ≤ K
  cp : 0 < C
  ch : C ≤ (H:ℝ)^3
  lo : (A:ℝ)*F*B ≤ (H:ℝ)^(1/10^9:ℝ)*C^2
  hi : C^2 ≤ 2*10^8*H*F*B
  ro : Odd r
  so : Odd s
  rc : r.Coprime s
  ac : A.Coprime (r*s)
  recp : r.Coprime e
  level : ((r*s:ℕ):ℝ) ≤ (H:ℝ)^(1/2:ℝ)
  ra : r*J = a
  sb : s = γ*b*J
  ga : K ≤ (γ:ℝ)*a
  ga' : (γ:ℝ)*a ≤ 2*K
  gb : K ≤ (γ:ℝ)*b
  gb' : (γ:ℝ)*b ≤ 2*K
  eb : 1 ≤ ((H:ℝ)^(1/10^9:ℝ))^100 * U₀ * B
  xb : 1 ≤ (H:ℝ)*B
  u₀ : 1 ≤ U₀
  mh : (M:ℝ) ≤ 2*(H:ℝ)^(1/10^9:ℝ)*K
  y : 10^10*C/B ≤ (Ymax:ℝ)

def PacketAt (w g : 𝓢(ℝ,ℂ)) (H : ℕ) : Prop :=
  ∀ {A F M γ a b e u J r s Ymax : ℕ} {B C K U₀ : ℝ} {σ : ℤ},
    PacketData H A F M γ a b e u J r s Ymax B C K U₀ → |σ| = 1 → ∀ U V : ℝ,
    U * ((b:ℝ)/a) = V →
    B^2/(e:ℝ) *
      ‖packetFin r s (γ*J) e (A / wPart e u A) (F / vPart e u A) (M / u)
        Ymax (MR.Second.packetCut H r s e J B) σ (packetJ r ((a+b)*Ymax))
        (packetSample w g (BB.Separate.test U) (BB.Separate.test V) B C K F A γ a b e u J r s σ)‖ ≤
      (H:ℝ)^(1/4+1/20000:ℝ) * Real.sqrt U₀ *
        F*K*Real.sqrt B*Real.sqrt γ/(vPart e u A:ℝ)

end MR.Profile
end

/-! From arithmetic packet parameters to the spectral scale, for either sign. -/
open Finset BB.Second
open BB.Profile (clip clip_bound)
noncomputable section
namespace MR.Profile.PacketData

variable {H A F M γ a b e u J r s Ymax : ℕ} {B C K U₀ : ℝ}
  (h : PacketData H A F M γ a b e u J r s Ymax B C K U₀)
include h

theorem level_nat : r*s ≤ H := by
  have h₁ : 1 ≤ (H:ℝ) := by exact_mod_cast (h.ap.trans_le h.ah : 0 < H)
  have h₂ := Real.rpow_le_rpow_of_exponent_le h₁ (show (1/2:ℝ) ≤ 1 by norm_num)
  rw [Real.rpow_one] at h₂
  exact_mod_cast h.level.trans h₂

theorem progression_coprime :
    r.Coprime ((↑(γ*J:ℕ):ℤ)*e).natAbs := by
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,Nat.coprime_mul_iff_right]
  refine ⟨h.rc.of_dvd_right ?_,h.recp⟩
  rw [h.sb]
  exact ⟨b,by ring⟩

theorem ratio_le : |(b:ℝ)/a| ≤ 2 := by
  have ha : 0 < a := h.ra ▸ Nat.mul_pos h.ro.pos h.jp
  rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < γ by exact_mod_cast h.gp)
  linarith [h.gb',h.ga]

theorem phase_le {σ : ℤ} (hσ : |σ| = 1) :
    |(σ:ℝ)*A*F*B*K/(C^2*γ*b)| ≤ (H:ℝ)^(1/10^9:ℝ) := by
  have hc := h.cp
  have hb := h.bp
  have hk : 0 < K := by linarith [h.kp]
  have h₁ : 0 < (γ:ℝ)*b := hk.trans_le h.gb
  rw [mul_assoc (C^2),abs_div,abs_of_pos (show 0 < C^2*((γ:ℝ)*b) by positivity),
    abs_mul,abs_mul,abs_mul,abs_mul,show |(σ:ℝ)| = 1 by exact_mod_cast hσ,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_pos hb,abs_of_pos hk,one_mul,div_le_iff₀ (by positivity),← mul_assoc]
  exact mul_le_mul h.lo h.gb hk.le (by positivity)

theorem sk_le : K*J ≤ (s:ℝ) ∧ (s:ℝ) ≤ 2*K*J := by
  rw [h.sb]
  push_cast
  exact ⟨mul_le_mul_of_nonneg_right h.gb (by positivity),
    mul_le_mul_of_nonneg_right h.gb' (by positivity)⟩

theorem cut_large : B*J ≤ (r:ℝ)*s := by
  calc
    _ ≤ K*J := mul_le_mul_of_nonneg_right h.bk (by positivity)
    _ ≤ (s:ℝ) := h.sk_le.1
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by exact_mod_cast h.ro.pos)

theorem scale (j : ℕ) :
    DyadData H r s (A/wPart e u A) (clip j (B/r)) Ymax ((H:ℝ)^(1/10^9:ℝ))
      K F B γ J e u (vPart e u A) (wPart e u A) C U₀ := by
  have hw := wPart_pos h.ep h.up A
  have hv := vPart_pos h.ep h.up A
  have hwd : wPart e u A ∣ A := Nat.gcd_dvd_right _ _
  have hL : (↑(A/wPart e u A:ℕ):ℝ) * wPart e u A = A := by
    exact_mod_cast Nat.div_mul_cancel hwd
  have ha : (γ:ℝ)*r*J = (γ:ℝ)*a := by rw [mul_assoc,←Nat.cast_mul,h.ra]
  refine ⟨h.ro,h.so,h.rc,Nat.div_pos (Nat.le_of_dvd h.ap hwd) hw,
    (Nat.div_le_self _ _).trans h.ah,h.level,h.ac.of_dvd_left (Nat.div_dvd_of_dvd hwd),
    h.kp,?_,h.bp,?_,?_,?_,?_,?_,?_,h.cp,h.ga.trans_eq ha.symm,ha.trans_le h.ga',
    h.sk_le.1,h.sk_le.2,?_,h.bk,h.eb,h.xb,h.u₀,?_,h.hi,h.ch,?_,clip_bound j (div_pos h.bp
      (by exact_mod_cast h.ro.pos))⟩
  · exact_mod_cast h.fp
  · exact_mod_cast h.gp
  · exact_mod_cast h.jp
  · exact_mod_cast h.ep
  · exact_mod_cast h.up
  · exact_mod_cast hv
  · exact_mod_cast hw
  · exact_mod_cast (wPart_mul e u A).symm
  · rw [hL]
    exact h.lo
  · refine le_trans ?_ h.y
    have hu : 1 ≤ (u:ℝ) := by exact_mod_cast h.up
    have hj : 1 ≤ (J:ℝ) := by exact_mod_cast h.jp
    have hb := h.bp
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by have := h.cp; positivity) hb
      ((le_mul_of_one_le_right hb.le hu).trans (le_mul_of_one_le_right (by positivity) hj))

end MR.Profile.PacketData
end

/-! Length and coefficient bounds for the positive frequency intervals. -/
open Finset BB.Second
noncomputable section
namespace MR.Profile.PacketData

variable {H A F M γ a b e u J r s Ymax : ℕ} {B C K U₀ : ℝ}
  (h : PacketData H A F M γ a b e u J r s Ymax B C K U₀)
include h

theorem scale_power (hH : 2 ≤ H) :
    (F / vPart e u A) * (M/u) ≤ H^10 := by
  have h₁ : 2 ≤ (H:ℝ) := by exact_mod_cast hH
  have h₂ := Real.rpow_le_rpow_of_exponent_le (x:=(H:ℝ)) (by linarith)
    (show (1/10^9:ℝ) ≤ 1 by norm_num)
  rw [Real.rpow_one] at h₂
  have hm : M ≤ H^3 := by
    have hm' : (M:ℝ) ≤ (H:ℝ)^3 := by
      refine h.mh.trans ?_
      rw [show (H:ℝ)^3 = (H:ℝ)*H*H by ring]
      have hk : 0 ≤ K := by linarith [h.kp]
      exact mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity))
        h.kh hk (by positivity)
    exact_mod_cast hm'
  calc
    _ ≤ H * H^3 := Nat.mul_le_mul ((Nat.div_le_self _ _).trans h.fh)
      ((Nat.div_le_self _ _).trans hm)
    _ = H^4 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

theorem scale_length :
    (↑((F / vPart e u A) * (M/u):ℕ):ℝ) ≤
      2*(H:ℝ)^(1/10^9:ℝ)*(K*F/((u:ℝ)*vPart e u A)) := by
  have hv := vPart_pos h.ep h.up A
  have hu := h.up
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),Nat.cast_mul]
  have hF : (↑(F / vPart e u A:ℕ):ℝ)*vPart e u A ≤ F := by
    exact_mod_cast Nat.div_mul_le_self _ _
  have hM : (↑(M/u:ℕ):ℝ)*u ≤ M := by exact_mod_cast Nat.div_mul_le_self _ _
  calc
    _ = (↑(M/u:ℕ):ℝ)*u * ((↑(F/vPart e u A:ℕ):ℝ)*vPart e u A) := by ring
    _ ≤ _ := by
      rw [←mul_assoc (2*(H:ℝ)^(1/10^9:ℝ)) K]
      exact mul_le_mul (hM.trans h.mh) hF (by positivity) (by have hk := h.kp; positivity)

theorem kappa {sk : ℤ} (hsk : |sk| = 1) {k : ℕ}
    (hk : (k:ℝ) ≤ 2*((H:ℝ)^(1/10^9:ℝ))^4*((r:ℝ)*s*e/(J*B))) :
    |(sk:ℝ)*k*J*B/(((r*s:ℕ):ℝ)*e)| ≤ 2*((H:ℝ)^(1/10^9:ℝ))^4 := by
  have hp := h.bp
  have hr := h.ro.pos
  have hs := h.so.pos
  have he := h.ep
  have hj := h.jp
  rw [abs_div,abs_mul,abs_mul,abs_mul,show |(sk:ℝ)| = 1 by exact_mod_cast hsk,
    one_mul,abs_of_pos hp, abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_pos (by positivity : (0:ℝ) < (↑(r*s:ℕ):ℝ)*e),Nat.cast_mul,div_le_iff₀ (by positivity)]
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at hk
  rw [mul_assoc (k:ℝ)]
  exact hk

theorem pair {sm : ℤ} (hsm : |sm| = 1) {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ factorPairs (F/vPart e u A) (M/u) n) :
    x.1*x.2 = n ∧ |(sm:ℝ)*x.2*u/K| ≤ 2*(H:ℝ)^(1/10^9:ℝ) ∧
      |(x.1:ℝ)*vPart e u A/F| ≤ 100 := by
  have hk : 0 < K := by linarith [h.kp]
  have hf := h.fp
  obtain ⟨h₁,h₂,h₃⟩ := mem_factorPairs.mp hx
  refine ⟨h₃,?_,?_⟩
  · rw [abs_div,abs_mul,abs_mul,show |(sm:ℝ)| = 1 by exact_mod_cast hsm,one_mul,
      abs_of_pos hk,abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _),
      div_le_iff₀ hk]
    refine le_trans ?_ h.mh
    exact_mod_cast (Nat.mul_le_mul_right u (mem_Icc.mp h₂).2).trans (Nat.div_mul_le_self M u)
  · rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    have hu : (x.1:ℝ)*vPart e u A ≤ F := by
      exact_mod_cast (Nat.mul_le_mul_right (vPart e u A) (mem_Icc.mp h₁).2).trans
        (Nat.div_mul_le_self F _)
    linarith [Nat.cast_nonneg (α:=ℝ) F]

end MR.Profile.PacketData
end
