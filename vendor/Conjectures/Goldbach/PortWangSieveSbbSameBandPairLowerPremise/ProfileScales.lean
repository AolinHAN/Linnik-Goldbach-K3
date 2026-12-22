import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.ProfileBlock
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SecondSample
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SelDyadBound
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SecondCore

/- ProfileClip -/
section

/-! The progression sum vanishes beyond the support of the second test. -/
open Finset
open scoped SchwartzMap
noncomputable section
namespace BB.Profile

def clip (J : ℕ) (T : ℝ) := min J ⌊10^12/T⌋₊

theorem clip_bound (J : ℕ) {T : ℝ} (hT : 0 < T) :
    (clip J T:ℝ)*T ≤ 10^12 := by
  rw [← le_div_iff₀ hT]
  exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))

theorem block_clip {w g : 𝓢(ℝ,ℂ)} (hw : Function.support (w : ℝ → ℂ) ⊆ Reg.band)
    (r s L J Ymax : ℕ) (ε τ d σ : ℤ)
    (U V p z Y T₀ : ℝ) (κ : ℕ → ℝ) (μ ν : ℕ × ℕ → ℝ)
    (S T : Finset ℕ) (I : ℕ → Finset (ℕ × ℕ)) (hp : |p| ≤ 2) (hT₀ : 0 < T₀) :
    block w g r s L J Ymax ε τ d σ U V p z Y T₀ κ μ ν S T I =
      block w g r s L (clip J T₀) Ymax ε τ d σ U V p z Y T₀ κ μ ν S T I := by
  have hle : (clip J T₀:ℤ) ≤ J := Int.ofNat_le.mpr (min_le_left J _)
  symm
  refine sum_congr rfl fun k _ => sum_congr rfl fun n _ => sum_congr rfl fun a _ =>
    sum_subset ?_ ?_
  · intro j hj
    simp only [mem_filter,mem_Icc] at hj ⊢
    exact ⟨by omega,hj.2⟩
  intro j hj hj'
  simp only [mem_filter,mem_Icc,clip] at hj hj'
  have hx : 10^12 < |(j:ℝ)*T₀| := by
    rw [abs_mul,abs_of_pos hT₀,← div_lt_iff₀ hT₀]
    apply lt_of_lt_of_le (Nat.lt_floor_add_one _)
    have h₁ : ⌊10^12/T₀⌋₊ + 1 ≤ j.natAbs := by omega
    have h₂ : ((⌊10^12/T₀⌋₊:ℕ):ℝ) + 1 ≤ (j.natAbs:ℝ) := by exact_mod_cast h₁
    have hc : (j.natAbs:ℝ) = |(j:ℝ)| := by rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact h₂.trans_eq hc
  refine mul_eq_zero_of_right _ (sum_eq_zero fun y _ => ?_)
  rw [Reg.profile_vanish w g hw _ _ _ _ _ _ _ _ _ hp (Or.inl hx),zero_mul]

end BB.Profile
end

end

/- ProfileScaleDefs -/
section

/-! Parameters of a clipped packet in the second completion. -/
open Finset BB.Second
open scoped SchwartzMap
noncomputable section
namespace BB.Profile

structure PacketData (H A F M γ a b e u J r s Ymax : ℕ) (B C K : ℝ) : Prop where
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
  lo : (A:ℝ)*F*B ≤ 10^7*C^2
  hi : C^2 ≤ 2*10^8*A*F*B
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
  eb : 1 ≤ ((H:ℝ)^(1/10^9:ℝ))^100 * B
  mh : (M:ℝ) ≤ 2*(H:ℝ)^(1/10^9:ℝ)*K
  y : 10^10*C/B ≤ (Ymax:ℝ)

def PacketAt (w g : 𝓢(ℝ,ℂ)) (H : ℕ) : Prop :=
  ∀ {A F M γ a b e u J r s Ymax : ℕ} {B C K : ℝ} {σ : ℤ},
    PacketData H A F M γ a b e u J r s Ymax B C K → |σ| = 1 → ∀ U V : ℝ,
    B^2/(e:ℝ) *
      ‖packetFin r s (γ*J) e (A / wPart e u A) (F / vPart e u A) (M / u)
        Ymax (packetCut H r s e J B) σ (packetJ r ((a+b)*Ymax))
        (packetSample w g (Separate.test U) (Separate.test V) B C K F A γ a b e u J r s σ)‖ ≤
      (H:ℝ)^(1/4+1/20000:ℝ) * (1+|U|+|V|)^7 *
        F*K*Real.sqrt B*Real.sqrt γ/(vPart e u A:ℝ)

end BB.Profile
end

end

/- ProfileScales -/
section

/-! From arithmetic packet parameters to the spectral scale, for either sign. -/
open Finset BB.Second
noncomputable section
namespace BB.Profile.PacketData

variable {H A F M γ a b e u J r s Ymax : ℕ} {B C K : ℝ}
  (h : PacketData H A F M γ a b e u J r s Ymax B C K)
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
    |(σ:ℝ)*A*F*B*K/(C^2*γ*b)| ≤ 10^7 := by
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
      K F B γ J e u (vPart e u A) (wPart e u A) C := by
  have hw := wPart_pos h.ep h.up A
  have hv := vPart_pos h.ep h.up A
  have hwd : wPart e u A ∣ A := Nat.gcd_dvd_right _ _
  have hL : (↑(A/wPart e u A:ℕ):ℝ) * wPart e u A = A := by
    exact_mod_cast Nat.div_mul_cancel hwd
  have ha : (γ:ℝ)*r*J = (γ:ℝ)*a := by rw [mul_assoc,←Nat.cast_mul,h.ra]
  refine ⟨h.ro,h.so,h.rc,Nat.div_pos (Nat.le_of_dvd h.ap hwd) hw,
    (Nat.div_le_self _ _).trans h.ah,h.level,h.ac.of_dvd_left (Nat.div_dvd_of_dvd hwd),
    h.kp,?_,h.bp,?_,?_,?_,?_,?_,?_,h.cp,h.ga.trans_eq ha.symm,ha.trans_le h.ga',
    h.sk_le.1,h.sk_le.2,?_,h.bk,h.eb,?_,?_,h.ch,?_,clip_bound j (div_pos h.bp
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
  · rw [mul_assoc (2*10^8:ℝ) _ _,hL]
    exact h.hi
  · refine le_trans ?_ h.y
    have hu : 1 ≤ (u:ℝ) := by exact_mod_cast h.up
    have hj : 1 ≤ (J:ℝ) := by exact_mod_cast h.jp
    have hb := h.bp
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by have := h.cp; positivity) hb
      ((le_mul_of_one_le_right hb.le hu).trans (le_mul_of_one_le_right (by positivity) hj))

end BB.Profile.PacketData
end

end
