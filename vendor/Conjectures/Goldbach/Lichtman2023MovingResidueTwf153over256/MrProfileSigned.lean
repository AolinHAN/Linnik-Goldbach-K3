import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrProfileScaleDefs
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.ProfileFinish

/- Adapted from Goldbach-Proofs (ProfileFullDefs, ProfileFull, ProfileSigned, ProfileFinish,
PortWangSieveSbbSameBandPairLowerPremise, Apache-2.0). -/

open BB.Profile (block block_clip dyad_sum_mul)

/-! The spectral block estimate on full positive intervals. -/
open Finset
open scoped SchwartzMap
noncomputable section
namespace MR.Profile

def FullAt (W g : 𝓢(ℝ,ℂ)) (H : ℕ) (δ E : ℝ) : Prop :=
  ∀ {r s L j Ymax Mmax Nmax : ℕ} [NeZero r] {ε τ d σ : ℤ}
    {K F B γ J e u v w C U₀ U V p z : ℝ}
    {κ : ℕ → ℝ} {μ ν : ℕ × ℕ → ℝ} {I : ℕ → Finset (ℕ × ℕ)},
    DyadData H r s L j Ymax E K F B γ J e u v w C U₀ →
    |ε| = 1 → |τ| = 1 → r.Coprime d.natAbs → |σ| = 1 →
    |p| ≤ 2 → U*p = V → |z| ≤ E →
    Mmax ≤ H^10 → Nmax ≤ H^10 →
    (Mmax:ℝ) ≤ 2*E^4*((r:ℝ)*s*e/(J*B)) → (Nmax:ℝ) ≤ 2*E*(K*F/(u*v)) →
    (∀ k ∈ Icc 1 Mmax, |κ k| ≤ 2*E^4) →
    (∀ n ∈ Icc 1 Nmax, ∀ a ∈ I n, a.1*a.2 = n ∧ |μ a| ≤ 2*E ∧ |ν a| ≤ 100) →
    B^2/(e*Real.sqrt r) *
      ‖block W g r s L j Ymax ε τ d σ U V p z (C/(B*u*J)) (B/r) κ μ ν
        (Icc 1 Mmax) (Icc 1 Nmax) I‖ ≤
      E^450 * (H:ℝ)^(1/4+δ+δ:ℝ) * Real.sqrt U₀ * F*K*Real.sqrt B*Real.sqrt γ/v

end MR.Profile
end

/-! Passage from one spectral block to the full pair of frequency intervals. -/

open Finset Filter
noncomputable section
namespace MR.Profile

theorem full_input (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ W g E, 0 ≤ E → DyadAt W g H δ E → FullAt W g H δ E := by
  filter_upwards [dyad_sum_mul δ hδ, eventually_gt_atTop 0] with H hs hH W g E hE hd
  intro r s L j Ymax Mmax Nmax hr ε τ d σ K F B γ J e u v w C U₀ U V p z κ μ ν I
    h hε hτ hd' hσ hp hUV hz hM hN hm hn hκ hI
  have hv : 0 < v := zero_lt_one.trans_le h.vp
  have he : 0 < e := zero_lt_one.trans_le h.ep
  have hF : 0 < F := zero_lt_one.trans_le h.f
  have hK : 0 < K := zero_lt_one.trans_le h.k
  have hx : (H:ℝ)^(1/4+δ+δ:ℝ) = (H:ℝ)^(1/4+δ:ℝ) * (H:ℝ)^δ :=
    Real.rpow_add (by positivity) _ _
  let A := E^450 * (H:ℝ)^(1/4+δ:ℝ) * Real.sqrt U₀ * F*K*Real.sqrt B*Real.sqrt γ/v
  have hA : 0 ≤ A := by unfold A; positivity
  calc
    _ ≤ (H:ℝ)^δ * A := by
      unfold block
      refine hs hM hN (Subset.refl _) (Subset.refl _) (by positivity) hA ?_
      intro S hS T hT _ _ M N hm' hn' hf hg
      exact hd (U := U) (V := V) (κ := κ) (μ := μ) (ν := ν) (I := I)
        h hε hτ hd' hσ hp hUV hz (hm'.trans (by exact_mod_cast hM)) (hn'.trans (by exact_mod_cast hN))
        hf hg (hm'.trans hm) (hn'.trans hn) (fun i hi => hκ i (hS hi))
        (fun i hi => hI i (hT hi))
    _ = _ := by
      rw [hx]
      unfold A
      ring

end MR.Profile
end

/-! The eight sign choices in the truncated nonzero packet. -/
open Finset BB.Second
open scoped SchwartzMap
noncomputable section
namespace MR.Profile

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

theorem packet_signed {w g : 𝓢(ℝ,ℂ)} (hw : Function.support (w : ℝ → ℂ) ⊆ BB.Profile.Reg.band)
    {H A F M γ a b e u J r s Ymax : ℕ} {B C K U₀ δ : ℝ} {σ : ℤ}
    (hH : 2 ≤ H) (hfull : FullAt w g H δ ((H:ℝ)^(1/10^9:ℝ)))
    (h : PacketData H A F M γ a b e u J r s Ymax B C K U₀)
    (hσ : |σ| = 1) (U V : ℝ) (hUV : U * ((b:ℝ)/a) = V) :
    B^2/(e:ℝ) *
      ‖packetFin r s (γ*J) e (A / wPart e u A) (F / vPart e u A) (M / u)
        Ymax (MR.Second.packetCut H r s e J B) σ (packetJ r ((a+b)*Ymax))
        (packetSample w g (BB.Separate.test U) (BB.Separate.test V) B C K F A γ a b e u J r s σ)‖ ≤
      8 * (((H:ℝ)^(1/10^9:ℝ))^450 * (H:ℝ)^(1/4+δ+δ:ℝ) * Real.sqrt U₀ *
        F*K*Real.sqrt B*Real.sqrt γ/(vPart e u A:ℝ)) := by
  have ht : 0 < B/(r:ℝ) := div_pos h.bp (by exact_mod_cast h.ro.pos)
  have ⟨hcut,hcut'⟩ := MR.Second.packetCut_bound hH h.bp h.xb (Nat.mul_pos h.ro.pos h.so.pos)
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
    h.ratio_le hUV (h.phase_le hσ) hcut' (h.scale_power hH) hcut h.scale_length
    (fun k hk' => h.kappa hk ((Nat.cast_le.mpr (mem_Icc.mp hk').2).trans hcut))
    (fun _ _ _ ha => h.pair hm ha)
  rw [← block_clip hw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.ratio_le ht] at hc
  simpa only [posPacket, packetSample, block, packetJ, κ, μ, ν, I,
    Int.cast_mul, Int.cast_natCast, mul_div_assoc] using hc

end MR.Profile
end

/-! Nonzero frequencies of the second completion, uniformly in the smooth modulations. -/
open Filter
open scoped SchwartzMap
noncomputable section
namespace MR.Profile

private theorem absorb {H : ℝ} (hh : 1 ≤ H) (he : 8 ≤ H^(1/10^9:ℝ)) :
    8 * (H^(1/10^9:ℝ))^450 * H^(1/4+1/10^5+1/10^5:ℝ) ≤
      H^(1/4+1/20000:ℝ) := by
  have hp : 0 < H := by linarith
  calc
    _ ≤ H^(1/10^9:ℝ) * (H^(1/10^9:ℝ))^450 * H^(1/4+1/10^5+1/10^5:ℝ) := by gcongr
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast hp.le,←Real.rpow_add hp,←Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le hh (by norm_num)

theorem packet_of_dyad (w g : 𝓢(ℝ,ℂ)) (hw : Function.support (w : ℝ → ℂ) ⊆ BB.Profile.Reg.band)
    (hi : ∀ᶠ H : ℕ in atTop, DyadAt w g H (1/10^5) ((H:ℝ)^(1/10^9:ℝ))) :
    ∀ᶠ H : ℕ in atTop, PacketAt w g H := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hE := (tendsto_rpow_atTop (show (0:ℝ) < 1/10^9 by norm_num)).comp ht
  filter_upwards [eventually_ge_atTop 2, ht.eventually_ge_atTop 1,
    hE.eventually_ge_atTop 8,full_input (1/10^5) (by norm_num),
    hi]
    with H hH hh he hf hd
  have hfull : FullAt w g H (1/10^5) ((H:ℝ)^(1/10^9:ℝ)) := hf w g ((H:ℝ)^(1/10^9:ℝ)) (by positivity) hd
  intro A F M γ a b e u J r s Ymax B C K U₀ σ h hσ U V huv
  refine (packet_signed hw hH hfull h hσ U V huv).trans ?_
  have hpow := absorb hh he
  have hk : 0 ≤ K := zero_le_one.trans h.kp
  rw [← mul_div_assoc]
  simp only [← mul_assoc]
  gcongr

end MR.Profile
end
