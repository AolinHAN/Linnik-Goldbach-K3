import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SelSlow
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SelDyadBound
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.ProfileScales
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.DualPositive
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.DualPacketCut

/- ProfileDyad -/
section

/-! Two-dimensional dyadic summation, including the interval (1/2,1].
We keep a scalar in front of the norm so it need not be cancelled at zero. -/

open Finset Filter Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section
namespace BB.Profile

private theorem dyad_cost (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ((Nat.clog 2 (H^10) + 1 : ℕ) : ℝ)^2 ≤ (H:ℝ)^δ := by
  filter_upwards [Spectrum.Sel.budget_eventually (5*δ/2) (by positivity)] with H h
  let K := H^10
  let A := (H:ℝ)^(5*δ/2/10:ℝ)
  have hA : 8 ≤ A := h.const
  have hlog : 1 + Real.log ((2*K:ℕ):ℝ) ≤ A := h.log
  have hpos : 0 < K := h.big
  have h₂ : 1/2 ≤ Real.log 2 := by
    have hl := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at hl
    linarith
  have hll : (Nat.log 2 K : ℝ) * Real.log 2 ≤ Real.log ((2*K:ℕ):ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by
      exact_mod_cast (Nat.pow_log_le_self 2 hpos.ne').trans (by omega : K ≤ 2*K))
  have hcl : ((Nat.clog 2 K + 1 : ℕ):ℝ) ≤ (Nat.log 2 K : ℝ)+2 := by
    have hu := Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (show 1 < (2:ℕ) by decide) K).le
    exact_mod_cast (show Nat.clog 2 K + 1 ≤ Nat.log 2 K + 2 by omega)
  have hcount : ((Nat.clog 2 K + 1 : ℕ):ℝ) ≤ 2*A := by
    linarith only [hlog,hll,hcl,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (Nat.log 2 K))]
  calc
    _ ≤ (A^2)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (hcount.trans (by nlinarith)) _
    _ = _ := by
      unfold A
      rw [← pow_mul,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
      push_cast
      congr 1
      ring

private theorem dyad_box {K : ℕ} {S : Finset ℕ} (hs : S ⊆ Icc 1 K) (j : ℕ) :
    freqBox (S.filter (fun n => Nat.clog 2 n = j)) ((2:ℝ)^j/2) := by
  refine ⟨div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by norm_num),?_⟩
  intro n hn
  obtain ⟨hn',rfl⟩ := mem_filter.mp hn
  have h1 := (mem_Icc.mp (hs hn')).1
  constructor
  · rcases eq_or_lt_of_le h1 with he | hl
    · subst n
      norm_num
    · have hp := Nat.pow_pred_clog_lt_self 2 hl
      have hcl := Nat.clog_pos (by decide : 1 < (2:ℕ)) hl
      have he : Nat.clog 2 n = (Nat.clog 2 n).pred + 1 := (Nat.succ_pred_eq_of_pos hcl).symm
      rw [he,pow_succ,mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      exact_mod_cast hp
  · rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < (2:ℕ)) n

private theorem dyad_line {K H : ℕ} {S : Finset ℕ} {f : ℕ → ℂ} {c E : ℝ}
    (hK : K ≤ H^10) (hs : S ⊆ Icc 1 K) (hc : 0 ≤ c) (hE : 0 ≤ E)
    (h : ∀ S' ⊆ S, S'.Nonempty → ∀ M : ℝ, M ≤ (K:ℝ) → freqBox S' M →
      c * ‖∑ k ∈ S', f k‖ ≤ E) :
    c * ‖∑ k ∈ S, f k‖ ≤ ((Nat.clog 2 (H^10) + 1 : ℕ):ℝ) * E := by
  let d := Nat.clog 2 (H^10) + 1
  have hf : ∀ k ∈ S, Nat.clog 2 k ∈ range d := by
    intro k hk
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.clog_mono_right 2
      ((mem_Icc.mp (hs hk)).2.trans hK)))
  rw [← sum_fiberwise_of_maps_to hf]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hc).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (g := fun _ => E) ?_).trans_eq ?_
  · intro j _
    let T := S.filter fun n => Nat.clog 2 n = j
    rcases T.eq_empty_or_nonempty with ht | ht
    · change c * ‖∑ k ∈ T, f k‖ ≤ E
      simpa [ht] using hE
    · have hb := dyad_box hs j
      obtain ⟨n,hn⟩ := ht
      have hu : (n:ℝ) ≤ K := by exact_mod_cast (mem_Icc.mp (hs (mem_filter.mp hn).1)).2
      exact h T (filter_subset _ _) ⟨n,hn⟩ _ ((hb.2 n hn).1.le.trans hu) hb
  · rw [sum_const,card_range,nsmul_eq_mul]

theorem dyad_sum_mul (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ {K N : ℕ} {S T : Finset ℕ} {f : ℕ → ℕ → ℂ} {c E : ℝ},
      K ≤ H^10 → N ≤ H^10 → S ⊆ Icc 1 K → T ⊆ Icc 1 N → 0 ≤ c → 0 ≤ E →
      (∀ S' ⊆ S, ∀ T' ⊆ T, S'.Nonempty → T'.Nonempty → ∀ M L : ℝ,
        M ≤ (K:ℝ) → L ≤ (N:ℝ) → freqBox S' M → freqBox T' L →
        c * ‖∑ k ∈ S', ∑ n ∈ T', f k n‖ ≤ E) →
      c * ‖∑ k ∈ S, ∑ n ∈ T, f k n‖ ≤ (H:ℝ)^δ * E := by
  filter_upwards [dyad_cost δ hδ] with H hcost K N S T f c E hk hn hs ht hc hE h
  let d := ((Nat.clog 2 (H^10) + 1 : ℕ):ℝ)
  calc
    _ ≤ d * (d * E) := by
      refine dyad_line hk hs hc (by unfold d; positivity) ?_
      intro S' hs' hs₀ M hM hS
      rw [sum_comm]
      refine dyad_line hn ht hc hE ?_
      intro T' ht' ht₀ L hL hT
      rw [sum_comm]
      exact h S' hs' T' ht' hs₀ ht₀ M L hM hL hS hT
    _ ≤ _ := by
      rw [← mul_assoc,← sq]
      exact mul_le_mul_of_nonneg_right hcost hE
theorem dyad_sum (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ {K N : ℕ} {S T : Finset ℕ} {f : ℕ → ℕ → ℂ} {E : ℝ},
      K ≤ H^10 → N ≤ H^10 → S ⊆ Icc 1 K → T ⊆ Icc 1 N → 0 ≤ E →
      (∀ S' ⊆ S, ∀ T' ⊆ T, S'.Nonempty → T'.Nonempty → ∀ M L : ℝ,
        M ≤ (K:ℝ) → L ≤ (N:ℝ) → freqBox S' M → freqBox T' L →
        ‖∑ k ∈ S', ∑ n ∈ T', f k n‖ ≤ E) →
      ‖∑ k ∈ S, ∑ n ∈ T, f k n‖ ≤ (H:ℝ)^δ * E := by
  filter_upwards [dyad_sum_mul δ hδ] with H h K N S T f E hk hn hs ht hE hb
  simpa only [one_mul] using h (f := f) hk hn hs ht (zero_le_one' ℝ) hE
    (fun S' hs' T' ht' hS hT M L hM hL h₁ h₂ => by
      rw [one_mul]
      exact hb S' hs' T' ht' hS hT M L hM hL h₁ h₂)

theorem dyad_Icc (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ {K N : ℕ} {f : ℕ → ℕ → ℂ} {E : ℝ},
      K ≤ H^10 → N ≤ H^10 → 0 ≤ E →
      (∀ S ⊆ Icc 1 K, ∀ T ⊆ Icc 1 N, ∀ M L : ℝ,
        M ≤ (K:ℝ) → L ≤ (N:ℝ) → freqBox S M → freqBox T L →
        ‖∑ k ∈ S, ∑ n ∈ T, f k n‖ ≤ E) →
      ‖∑ k ∈ Icc 1 K, ∑ n ∈ Icc 1 N, f k n‖ ≤ (H:ℝ)^δ * E := by
  filter_upwards [dyad_sum δ hδ] with H h K N f E hk hn hE hb
  exact h hk hn (Subset.refl _) (Subset.refl _) hE fun S hs T ht _ _ => hb S hs T ht

end BB.Profile
end

end

/- ProfileFullDefs -/
section

/-! The spectral block estimate on full positive intervals. -/
open Finset
open scoped SchwartzMap
noncomputable section
namespace BB.Profile

def FullAt (W g : 𝓢(ℝ,ℂ)) (H : ℕ) (δ E : ℝ) : Prop :=
  ∀ {r s L j Ymax Mmax Nmax : ℕ} [NeZero r] {ε τ d σ : ℤ}
    {K F B γ J e u v w C U V p z : ℝ}
    {κ : ℕ → ℝ} {μ ν : ℕ × ℕ → ℝ} {I : ℕ → Finset (ℕ × ℕ)},
    DyadData H r s L j Ymax E K F B γ J e u v w C →
    |ε| = 1 → |τ| = 1 → r.Coprime d.natAbs → |σ| = 1 →
    |p| ≤ 2 → |z| ≤ 10^7 →
    Mmax ≤ H^10 → Nmax ≤ H^10 →
    (Mmax:ℝ) ≤ 2*E*((r:ℝ)*s*e/(J*B)) → (Nmax:ℝ) ≤ 2*E*(K*F/(u*v)) →
    (∀ k ∈ Icc 1 Mmax, |κ k| ≤ 2*E) →
    (∀ n ∈ Icc 1 Nmax, ∀ a ∈ I n, a.1*a.2 = n ∧ |μ a| ≤ 2*E ∧ |ν a| ≤ 100) →
    B^2/(e*Real.sqrt r) *
      ‖block W g r s L j Ymax ε τ d σ U V p z (C/(B*u*J)) (B/r) κ μ ν
        (Icc 1 Mmax) (Icc 1 Nmax) I‖ ≤
      E^409 * (H:ℝ)^(1/4+δ+δ:ℝ) * (1+|U|+|V|)^7 * F*K*Real.sqrt B*Real.sqrt γ/v

end BB.Profile
end

end

/- ProfileFull -/
section

/-! Passage from one spectral block to the full pair of frequency intervals. -/

open Finset Filter
noncomputable section
namespace BB.Profile

theorem full_input (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ W g E, 0 ≤ E → DyadAt W g H δ E → FullAt W g H δ E := by
  filter_upwards [dyad_sum_mul δ hδ, eventually_gt_atTop 0] with H hs hH W g E hE hd
  intro r s L j Ymax Mmax Nmax hr ε τ d σ K F B γ J e u v w C U V p z κ μ ν I
    h hε hτ hd' hσ hp hz hM hN hm hn hκ hI
  have hv : 0 < v := zero_lt_one.trans_le h.vp
  have he : 0 < e := zero_lt_one.trans_le h.ep
  have hF : 0 < F := zero_lt_one.trans_le h.f
  have hK : 0 < K := zero_lt_one.trans_le h.k
  have hx : (H:ℝ)^(1/4+δ+δ:ℝ) = (H:ℝ)^(1/4+δ:ℝ) * (H:ℝ)^δ :=
    Real.rpow_add (by positivity) _ _
  let A := E^409 * (H:ℝ)^(1/4+δ:ℝ) * (1+|U|+|V|)^7 * F*K*Real.sqrt B*Real.sqrt γ/v
  have hA : 0 ≤ A := by unfold A; positivity
  calc
    _ ≤ (H:ℝ)^δ * A := by
      unfold block
      refine hs hM hN (Subset.refl _) (Subset.refl _) (by positivity) hA ?_
      intro S hS T hT _ _ M N hm' hn' hf hg
      exact hd (U := U) (V := V) (κ := κ) (μ := μ) (ν := ν) (I := I)
        h hε hτ hd' hσ hp hz (hm'.trans (by exact_mod_cast hM)) (hn'.trans (by exact_mod_cast hN))
        hf hg (hm'.trans hm) (hn'.trans hn) (fun i hi => hκ i (hS hi))
        (fun i hi => hI i (hT hi))
    _ = _ := by
      rw [hx]
      unfold A
      ring

end BB.Profile
end

end

/- ProfileRanges -/
section

/-! Length and coefficient bounds for the positive frequency intervals. -/
open Finset BB.Second
noncomputable section
namespace BB.Profile.PacketData

variable {H A F M γ a b e u J r s Ymax : ℕ} {B C K : ℝ}
  (h : PacketData H A F M γ a b e u J r s Ymax B C K)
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
    (hk : (k:ℝ) ≤ 2*(H:ℝ)^(1/10^9:ℝ)*((r:ℝ)*s*e/(J*B))) :
    |(sk:ℝ)*k*J*B/(((r*s:ℕ):ℝ)*e)| ≤ 2*(H:ℝ)^(1/10^9:ℝ) := by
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

end BB.Profile.PacketData
end

end

/- ProfileSigned -/
section

/-! The eight sign choices in the truncated nonzero packet. -/
open Finset BB.Second
open scoped SchwartzMap
noncomputable section
namespace BB.Profile

private theorem sign_bound {r s d e L F M Y K : ℕ} {σ : ℤ} {J : Finset ℤ}
    {W : ℕ → ℤ → ℤ → ℤ → ℤ → ℂ} {D B : ℝ} (hB : 0 < B) (he : 0 < e) (hr : 0 < r)
    (h : ∀ sm sy sk : ℤ, |sm| = 1 → |sy| = 1 → |sk| = 1 →
      B^2/(e*Real.sqrt r) *
      ‖posPacket r s L Y ((d:ℤ)*e) (sy*sk) (-sy*sk*σ*sm)
          (Icc 1 K) (Icc 1 (F*M)) (factorPairs F M) J
          (fun k a j y => W a.1 (sm*a.2) j (sy*y) (sk*k))‖ ≤ D) :
    B^2/(e:ℝ) * ‖packetFin r s d e L F M Y K σ J W‖ ≤ 8 * D := by
  have hp : 0 < B^2/(e*Real.sqrt r) := by positivity
  calc
    _ ≤ B^2/(e:ℝ) * (8 * (D / (B^2/(e*Real.sqrt r))) / Real.sqrt r) :=
      mul_le_mul_of_nonneg_left (packetFin_bound (fun sm sy sk hm hy hk =>
        (le_div_iff₀' hp).mpr (h sm sy sk hm hy hk))) (by positivity)
    _ = _ := by field_simp

theorem packet_signed {w g : 𝓢(ℝ,ℂ)} (hw : Function.support (w : ℝ → ℂ) ⊆ Reg.band)
    {H A F M γ a b e u J r s Ymax : ℕ} {B C K δ : ℝ} {σ : ℤ}
    (hH : 2 ≤ H) (hfull : FullAt w g H δ ((H:ℝ)^(1/10^9:ℝ)))
    (h : PacketData H A F M γ a b e u J r s Ymax B C K)
    (hσ : |σ| = 1) (U V : ℝ) :
    B^2/(e:ℝ) *
      ‖packetFin r s (γ*J) e (A / wPart e u A) (F / vPart e u A) (M / u)
        Ymax (packetCut H r s e J B) σ (packetJ r ((a+b)*Ymax))
        (packetSample w g (Separate.test U) (Separate.test V) B C K F A γ a b e u J r s σ)‖ ≤
      8 * (((H:ℝ)^(1/10^9:ℝ))^409 * (H:ℝ)^(1/4+δ+δ:ℝ) * (1+|U|+|V|)^7 *
        F*K*Real.sqrt B*Real.sqrt γ/(vPart e u A:ℝ)) := by
  have ht : 0 < B/(r:ℝ) := div_pos h.bp (by exact_mod_cast h.ro.pos)
  have ⟨hcut,hcut'⟩ := packetCut_bound hH h.bp h.eb (Nat.mul_pos h.ro.pos h.so.pos)
    h.level_nat h.ep h.eh h.jp h.cut_large
  let : NeZero r := ⟨h.ro.pos.ne'⟩
  refine sign_bound h.bp h.ep h.ro.pos ?_
  intro sm sy sk hm hy hk
  let κ := fun k : ℕ => (sk:ℝ)*k*J*B/(((r*s:ℕ):ℝ)*e)
  let μ := fun x : ℕ × ℕ => (sm:ℝ)*x.2*u/K
  let ν := fun x : ℕ × ℕ => (x.1:ℝ)*vPart e u A/F
  let I := factorPairs (F / vPart e u A) (M/u)
  have hc := hfull (U:=U) (V:=V) (κ:=κ) (μ:=μ) (ν:=ν) (I:=I)
    (ε:=-sy*sk*σ*sm) (τ:=sy*sk) (h.scale ((a+b)*Ymax))
    (by simp [abs_mul,hy,hm,hk,hσ]) (by simp [abs_mul,hy,hk]) h.progression_coprime hy
    h.ratio_le (h.phase_le hσ) hcut' (h.scale_power hH) hcut h.scale_length
    (fun k hk' => h.kappa hk ((Nat.cast_le.mpr (mem_Icc.mp hk').2).trans hcut))
    (fun _ _ _ ha => h.pair hm ha)
  rw [← block_clip hw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.ratio_le ht] at hc
  simpa only [posPacket, packetSample, block, packetJ, κ, μ, ν, I,
    Int.cast_mul, Int.cast_natCast, mul_div_assoc] using hc

end BB.Profile
end

end

/- ProfileFinish -/
section

/-! Nonzero frequencies of the second completion, uniformly in the smooth modulations. -/
open Filter
open scoped SchwartzMap
noncomputable section
namespace BB.Profile

private theorem absorb {H : ℝ} (hh : 1 ≤ H) (he : 8 ≤ H^(1/10^9:ℝ)) :
    8 * (H^(1/10^9:ℝ))^409 * H^(1/4+1/10^5+1/10^5:ℝ) ≤
      H^(1/4+1/20000:ℝ) := by
  have hp : 0 < H := by linarith
  calc
    _ ≤ H^(1/10^9:ℝ) * (H^(1/10^9:ℝ))^409 * H^(1/4+1/10^5+1/10^5:ℝ) := by gcongr
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast hp.le,←Real.rpow_add hp,←Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le hh (by norm_num)

theorem packet_input (w g : 𝓢(ℝ,ℂ)) (hw : Function.support (w : ℝ → ℂ) ⊆ Reg.band) :
    ∀ᶠ H : ℕ in atTop, PacketAt w g H := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hE := (tendsto_rpow_atTop (show (0:ℝ) < 1/10^9 by norm_num)).comp ht
  filter_upwards [eventually_ge_atTop 2, ht.eventually_ge_atTop 1,
    hE.eventually_ge_atTop 8,full_input (1/10^5) (by norm_num),
    dyad_input w g hw (1/10^5) (1/10^9) (by norm_num) (by norm_num) (by norm_num)]
    with H hH hh he hf hd
  have hfull : FullAt w g H (1/10^5) ((H:ℝ)^(1/10^9:ℝ)) := hf w g ((H:ℝ)^(1/10^9:ℝ)) (by positivity) hd
  intro A F M γ a b e u J r s Ymax B C K σ h hσ U V
  refine (packet_signed hw hH hfull h hσ U V).trans ?_
  have hpow := absorb hh he
  have hk : 0 ≤ K := zero_le_one.trans h.kp
  rw [← mul_div_assoc]
  simp only [← mul_assoc]
  gcongr

end BB.Profile
end

end
