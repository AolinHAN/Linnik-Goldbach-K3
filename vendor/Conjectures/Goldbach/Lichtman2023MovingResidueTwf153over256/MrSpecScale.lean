import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSpecDefs

/-!
The two scales for the first completion with a moving residue.
The comparisons balance, diag_gain, cov_gain and physical adapt FirstScale
from PortWangSieveSbbSameBandPairLowerPremise (Goldbach-Proofs, Apache-2.0).
-/

open Goldbach.Dyadic2k.HighModulus Finset Filter
noncomputable section
namespace MR.First
open MR.Rates

/-- Comparisons at the original size H, before rescaling the support. -/
structure Physical (ε : ℝ) (H F C K : ℕ) (B : ℝ) : Prop where
  fp : 0 < F
  fh : F ≤ H
  kp : 0 < K
  kh : K ≤ H
  cp : 0 < C
  ch : C ≤ H
  bp : 0 < B
  bk : B ≤ K
  lo : (H:ℝ)*F*B ≤ 10^7*(C:ℝ)^2
  hi : (C:ℝ)^2 ≤ 2*H*F*B
  eb : (H:ℝ)^(-(1/10000000:ℝ)) ≤ B
  level : (2*(K:ℝ))^2 ≤ (H:ℝ)^(1/2:ℝ)
  diag : (H:ℝ)^(0.00014+0.60*ε:ℝ)*F*B ≤ K
  dual : (K:ℝ)*Real.sqrt F ≤ (H:ℝ)^(0.24694-0.675*ε:ℝ)
  cov : (H:ℝ)^(0.4999:ℝ)*Real.sqrt ((F:ℝ)*B) ≤ C
  clo : (H:ℝ)^(0.4998:ℝ) ≤ C

variable {ε : ℝ}

private theorem balance {H M N Q R A K : ℕ}
    (h : Fit ε H M N Q R A K) (hf : 0 < N/Q) :
    (H:ℝ)*(N/Q:ℕ)*((Q:ℝ)*R^2/M) ≤ 10^7*((N*R:ℕ):ℝ)^2 ∧
    ((N*R:ℕ):ℝ)^2 ≤ 2*H*(N/Q:ℕ)*((Q:ℝ)*R^2/M) := by
  have hm : (0:ℝ) < M := by exact_mod_cast h.mp
  have hf₁ : ((N/Q:ℕ):ℝ)*Q ≤ N := by exact_mod_cast Nat.div_mul_le_self N Q
  have hf₂ : (N:ℝ) ≤ 2*(N/Q:ℕ)*Q := by
    have h' := Nat.le_mul_of_pos_left Q hf
    have h'' := Nat.lt_div_mul_add (a:=N) h.qp
    exact_mod_cast (show N ≤ 2*(N/Q)*Q by rw [mul_assoc]; omega)
  have hl₁ : (H:ℝ) ≤ 10^7*M*N := by exact_mod_cast h.ml
  have hl₂ : (M:ℝ)*N ≤ H := by exact_mod_cast h.mu
  rw [← mul_div_assoc,div_le_iff₀ hm,← mul_div_assoc,le_div_iff₀ hm]
  push_cast
  constructor
  · calc
      _ = (H:ℝ)*(((N/Q:ℕ):ℝ)*Q)*(R:ℝ)^2 := by ring
      _ ≤ (10^7*(M:ℝ)*N)*N*(R:ℝ)^2 := by gcongr
      _ = _ := by ring
  · calc
      _ = ((M:ℝ)*N)*N*(R:ℝ)^2 := by ring
      _ ≤ (H:ℝ)*(2*(N/Q:ℕ)*Q)*(R:ℝ)^2 := by gcongr
      _ = _ := by ring

private theorem diag_gain {H M N Q R A K : ℕ} [R6Large H]
    (h : Fit ε H M N Q R A K) {F : ℕ} {B : ℝ} (hb : 0 < B)
    (hbal : (H:ℝ)*F*B ≤ 10^7*((N*R:ℕ):ℝ)^2) :
    (H:ℝ)^(0.00014+0.60*ε:ℝ)*F*B ≤ K := by
  have ht := ((r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 64) le_rfl).power 4).of_le
    (by norm_num : (0:ℝ) ≤ 10^7) (by norm_num)
  have hc := (r6_up (H:=H) h.np).times (r6_up h.rp)
  have hu := (ht.times (hc.power 2)).of_le (show (0:ℝ) ≤ H*F*B by positivity)
    (by simpa only [Nat.cast_mul] using hbal)
  have hq : (H:ℝ)^(1:ℝ) ≤ H := by simp
  have ht' := ((r6_exact H (0.00014+0.60*ε)).times (hu.over hq)).raise
    (b:=r6Log H K) (by norm_num [r6ι]; linarith only [h.diag])
  have hpos : (0:ℝ) < H := r6_pos
  calc
    _ = (H:ℝ)^((0.00014+0.60*ε:ℝ))*((H:ℝ)*F*B/H) := by field_simp
    _ ≤ _ := ht'.le.trans_eq (r6_log_eq h.kp)

private theorem cov_gain {H C F : ℕ} [R6Large H] {B : ℝ} (hb : 0 < B)
    (hf : 0 < F) (hmin : (H:ℝ)^(-(1/10000000:ℝ)) ≤ B)
    (hbal : (H:ℝ)*F*B ≤ 10^7*(C:ℝ)^2) :
    (H:ℝ)^(0.4999:ℝ)*Real.sqrt ((F:ℝ)*B) ≤ C ∧ (H:ℝ)^(0.4998:ℝ) ≤ C := by
  have ht := ((r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 64) le_rfl).power 4).of_le
    (by norm_num : (0:ℝ) ≤ 10^7) (by norm_num)
  have hs : (H:ℝ)^(0.4999:ℝ)*Real.sqrt ((F:ℝ)*B) ≤ C := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 10^7)
    have hu := (ht.times ((r6_exact H 0.4999).power 2)).raise
      (b:=1) (by norm_num [r6ι])
    calc
      _ = (10^7*((H:ℝ)^(0.4999:ℝ))^2) * (F*B) := by ring
      _ ≤ (H:ℝ) * (F*B) := mul_le_mul_of_nonneg_right
        (hu.le.trans_eq (Real.rpow_one _)) (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; exact hbal
  have hmin' : (H:ℝ)^(-(1/10000000:ℝ)) ≤ (F:ℝ)*B :=
    hmin.trans (le_mul_of_one_le_left hb.le (by exact_mod_cast hf))
  have hrt : (H:ℝ)^(-(0.0001:ℝ)) ≤ Real.sqrt ((F:ℝ)*B) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq,← Real.rpow_add r6_pos]
    exact (r6_mono (by norm_num : -(0.0001:ℝ)+ -0.0001 ≤ -(1/10000000))).trans hmin'
  refine ⟨hs,le_trans ?_ hs⟩
  rw [show (0.4998:ℝ) = 0.4999 + -0.0001 by norm_num,Real.rpow_add r6_pos]
  exact mul_le_mul_of_nonneg_left hrt (by positivity)

theorem physical {H M N Q R A K : ℕ} [hH : R6Large H]
    (he : 0 < ε) (h : Fit ε H M N Q R A K)
    (hB : (H:ℝ)^(-(1/10000000:ℝ)) ≤ (Q:ℝ)*R^2/M) :
    Physical ε H (N/Q) (N*R) K ((Q:ℝ)*R^2/M) := by
  have hpos : (0:ℝ) < H := r6_pos
  have hq : Q ≤ N := by
    have hq' := r6_mono (H:=H) (show r6Log H Q ≤ r6Log H N by linarith only [h.qhi])
    rw [r6_log_eq h.qp,r6_log_eq h.np] at hq'
    exact_mod_cast hq'
  have hf := Nat.div_pos hq h.qp
  have hb : 0 < (Q:ℝ)*R^2/M := (Real.rpow_pos_of_pos hpos _).trans_le hB
  obtain ⟨hbal,hhi⟩ := balance h hf
  have hdiag := diag_gain h hb hbal
  have hcov := cov_gain hb hf hB hbal
  have hBK : (Q:ℝ)*R^2/M ≤ K := by
    apply le_trans _ hdiag
    exact le_mul_of_one_le_left hb.le (one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow hH.large.le (by positivity)) (by exact_mod_cast hf))
  have hlev : r6Log H K ≤ 0.24694 := by linarith only [h.qhi,h.dual,he]
  have hku := (r6_up h.kp).raise (H:=H) hlev
  have hfu : R6Up H (N/Q:ℕ) (r6Log H N - r6Log H Q) := by
    refine ((r6_up h.np).over (r6_log_eq h.qp).le).of_le (by positivity) ?_
    rw [le_div_iff₀ (by exact_mod_cast h.qp : 0 < (Q:ℝ))]
    exact_mod_cast Nat.div_mul_le_self N Q
  have ht := (r6_up h.np).times (H:=H) (r6_up h.rp)
  refine ⟨hf,(Nat.div_le_self _ _).trans
      ((Nat.le_mul_of_pos_left _ h.mp).trans h.mu),h.kp,?_,Nat.mul_pos h.np h.rp,?_,
      hb,hBK,hbal,hhi,hB,?_,hdiag,?_,hcov.1,hcov.2⟩
  · exact_mod_cast (hku.raise (b:=1) (by norm_num)).le.trans_eq (Real.rpow_one _)
  · exact_mod_cast (ht.raise (b:=1) (by linarith only [h.total])).le.trans_eq (Real.rpow_one _)
  · have htwo := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
    exact (((htwo.times hku).power 2).raise (by norm_num [r6ι])).le
  · exact (((r6_up h.kp).times hfu.root).raise (by linarith only [h.dual])).le

/-- The ambient analytic size X is U times the original size H.
The rescaling in the Fourier variable is by T. -/
structure Window (ε : ℝ) (H X L : ℕ) (T U : ℝ) : Prop where
  epos : 0 < ε
  esmall : ε < 1/10
  lp : 0 < L
  lh : L ≤ X
  xh : H ≤ X
  xu : (X:ℝ) = U*H
  u₀ : 1 ≤ U
  ub : R6Up H U (0.30*ε)
  tl : (H:ℝ)^(-(1/10^18:ℝ)) ≤ T
  tu : T ≤ U
  lo : (L:ℝ)*10^7 ≤ (X:ℝ)^(1/10^9:ℝ)*T*H

theorem windows (he : 0 < ε) (he' : ε < 1/10) :
    ∀ᶠ H : ℕ in atTop, ∀ {L : ℕ}, 0 < L → (L:ℝ) ≤ (H:ℝ)^(1+0.30*ε:ℝ) →
      ∀ (T v v' : ℝ),
      ((L ≤ 16*H ∧ (H:ℝ)^(-(1/10^18:ℝ)) ≤ T ∧ T ≤ 16 ∧ v' = v) ∨
        (16*H < L ∧ T = (L:ℝ)/H ∧ v' = T*v)) →
      ∃ (X : ℕ) (U v₀ : ℝ), Window ε H X L T U ∧ v' = U*v₀ ∧ |v₀| ≤ |v| := by
  have htmp (b : ℝ) (hb : 0 < b) (c : ℝ) :
      ∀ᶠ H : ℕ in atTop, c ≤ (H:ℝ)^b :=
    ((tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c
  filter_upwards [r6_large,htmp _ (by positivity : (0:ℝ) < 0.30*ε) 16,
    htmp _ (by norm_num : (0:ℝ) < 1/10^10) (16*10^7)] with H hH hε hd
  intro L hl hL T v v' hw
  have hh : (0:ℝ) < H := r6_pos
  have hle {X : ℕ} (hx : H ≤ X) : (16:ℝ)*10^7 ≤
      (X:ℝ)^(1/10^9:ℝ)*(H:ℝ)^(-(1/10^18:ℝ)) := by
    refine hd.trans ((r6_mono (H:=H) (show (1:ℝ)/10^10 ≤ 1/10^9 + -(1/10^18) by
      norm_num)).trans ?_)
    rw [Real.rpow_add hh]
    gcongr
  rcases hw with ⟨h₁,h₂,h₃,h₄⟩ | ⟨h₁,h₂,h₃⟩
  · refine ⟨16*H,16,v/16,⟨he,he',hl,h₁,by omega,by push_cast; ring,by norm_num,
      ⟨by norm_num,hε⟩,h₂,h₃,?_⟩,?_,?_⟩
    · calc
        _ ≤ 16*(H:ℝ)*10^7 := by gcongr; exact_mod_cast h₁
        _ = 16*10^7*(H:ℝ) := by ring
        _ ≤ ((16*H:ℕ):ℝ)^(1/10^9:ℝ)*(H:ℝ)^(-(1/10^18:ℝ))*H :=
          mul_le_mul_of_nonneg_right (hle (by omega)) hh.le
        _ ≤ _ := by gcongr
    · rw [h₄]; ring
    · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<16)]
      exact div_le_self (abs_nonneg _) (by norm_num)
  · have hLH : H ≤ L := by omega
    have hu : 1 ≤ T := by
      rw [h₂, one_le_div hh]
      exact_mod_cast hLH
    have hx : (L:ℝ) = T*H := by rw [h₂,div_mul_cancel₀ _ hh.ne']
    have hb : T ≤ (H:ℝ)^(0.30*ε:ℝ) := by
      rw [h₂,div_le_iff₀ hh,mul_comm]
      simpa only [Real.rpow_add hh,Real.rpow_one] using hL
    have h0 : (H:ℝ)^(-(1/10^18:ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hH.large.le (by norm_num)
    refine ⟨L,T,v,⟨he,he',hl,le_rfl,hLH,hx,hu,⟨zero_le_one.trans hu,hb⟩,
      h0.trans hu,le_rfl,?_⟩,h₃,le_rfl⟩
    have hcap : (10:ℝ)^7 ≤ (L:ℝ)^(1/10^9:ℝ) := by
      refine (show (10:ℝ)^7 ≤ 16*10^7 by norm_num).trans ((hle hLH).trans ?_)
      exact mul_le_of_le_one_right (by positivity) h0
    calc
      _ = (10:ℝ)^7*T*H := by rw [hx]; ring
      _ ≤ _ := by gcongr

namespace Window
variable {H X L F C K : ℕ} {T U B : ℝ}
    (a : Window ε H X L T U)
include a

theorem up : 0 < U := zero_lt_one.trans_le a.u₀

theorem tp [R6Large H] : 0 < T := (Real.rpow_pos_of_pos r6_pos _).trans_le a.tl

theorem xu_bound [R6Large H] : R6Up H X (1+0.30*ε) := by
  have h : R6Up H (H:ℝ) 1 := ⟨by positivity, by simp⟩
  rw [a.xu, mul_comm]
  exact h.times a.ub

theorem xt [R6Large H] : U ≤ X := by
  rw [a.xu]
  exact le_mul_of_one_le_right a.up.le (R6Large.large (H:=H)).le

theorem scaled [hH : R6Large H] (p : Physical ε H F C K B) :
    Scales X L F C K (B/T) U := by
  have hh : (0:ℝ) < H := r6_pos
  have hx : (H:ℝ) ≤ X := by exact_mod_cast a.xh
  have hu := a.up
  have ht := a.tp
  have hb := p.bp
  have hbt : 0 < B/T := by positivity
  have hub : U*(B/T) ≤ K := by
    have hᵤ := (a.ub.over a.tl).raise (b:=0.00014+0.60*ε) (by linarith only [a.epos])
    calc
      _ = U/T*B := by ring
      _ ≤ (H:ℝ)^(0.00014+0.60*ε:ℝ)*B :=
        mul_le_mul_of_nonneg_right hᵤ.le hb.le
      _ ≤ _ := (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
        (show (1:ℝ) ≤ F by exact_mod_cast p.fp)) hb.le).trans p.diag
  have hub' : B ≤ U*(B/T) := by
    rw [← mul_div_assoc,le_div_iff₀ ht,mul_comm U]
    exact mul_le_mul_of_nonneg_left a.tu hb.le
  refine ⟨a.lp,a.lh,p.fp,p.fh.trans a.xh,p.kp,p.kh.trans a.xh,p.cp,p.ch.trans a.xh,
    hbt,(le_mul_of_one_le_left hbt.le a.u₀).trans hub,?_,?_,?_,?_,a.u₀,a.xt,hub,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<10^7)
    calc
      _ = ((L:ℝ)*10^7)*F*B/T := by ring
      _ ≤ (((X:ℝ)^(1/10^9:ℝ)*T*H)*F*B)/T := by gcongr ?_ * (F:ℝ) * B / T; exact a.lo
      _ = (X:ℝ)^(1/10^9:ℝ)*((H:ℝ)*F*B) := by field_simp
      _ ≤ (X:ℝ)^(1/10^9:ℝ)*(10^7*(C:ℝ)^2) := mul_le_mul_of_nonneg_left p.lo (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ 2*(H:ℝ)*F*B := p.hi
      _ ≤ 2*(H:ℝ)*F*(U*(B/T)) := by gcongr
      _ = 2*(X:ℝ)*F*(B/T) := by rw [a.xu]; ring
      _ ≤ _ := by gcongr; norm_num
  · have heb := p.eb
    rw [Real.rpow_neg hh.le,inv_le_iff_one_le_mul₀' (by positivity)] at heb
    rw [mul_assoc,← Real.rpow_mul_natCast (by positivity)]
    refine heb.trans ?_
    norm_num
    gcongr
  · have heb := p.eb
    rw [Real.rpow_neg hh.le,inv_le_iff_one_le_mul₀' (by positivity)] at heb
    rw [a.xu,mul_comm U,mul_assoc]
    have hpow := (r6_mono (H:=H) (show (1:ℝ)/10000000 ≤ 1 by norm_num)).trans_eq
      (Real.rpow_one _)
    exact heb.trans (mul_le_mul hpow hub' hb.le hh.le)
  · have h₁ : 1 ≤ (X:ℝ)^(1/10^9:ℝ) * K :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (hH.large.le.trans hx) (by norm_num))
        (by exact_mod_cast p.kp)
    have h₂ := Nat.ceil_lt_add_one (zero_le_one.trans h₁)
    linarith only [h₁,h₂]
  · exact p.level.trans (Real.rpow_le_rpow hh.le hx (by norm_num))

end Window
end MR.First
end
