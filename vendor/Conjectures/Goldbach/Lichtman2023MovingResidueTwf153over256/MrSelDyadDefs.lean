import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.ProfileBlock

/- Adapted from Goldbach-Proofs, SelDyadDefs.lean (Apache-2.0). -/

/-! Hypotheses at one positive dyadic frequency box. -/

open Finset
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped SchwartzMap
noncomputable section
namespace MR.Profile
open BB.Profile

structure DyadData (H r s L j Ymax : ℕ) (E K F B γ J e u v w C U₀ : ℝ) : Prop where
  ro : Odd r
  so : Odd s
  cop : r.Coprime s
  lp : 0 < L
  lH : L ≤ H
  level : ((r*s : ℕ) : ℝ) ≤ (H:ℝ)^(1/2:ℝ)
  lcop : L.Coprime (r*s)
  k : 1 ≤ K
  f : 1 ≤ F
  bp : 0 < B
  gam : 1 ≤ γ
  div : 1 ≤ J
  ep : 1 ≤ e
  up : 1 ≤ u
  vp : 1 ≤ v
  wp : 1 ≤ w
  cp : 0 < C
  rk : K ≤ γ*r*J
  rk' : γ*r*J ≤ 2*K
  sk : K*J ≤ s
  sk' : (s:ℝ) ≤ 2*K*J
  eu : e*u = w*v
  bk : B ≤ K
  eb : 1 ≤ E^100*U₀*B
  xb : 1 ≤ (H:ℝ)*B
  u₀ : 1 ≤ U₀
  clo : (L:ℝ)*w*F*B ≤ E*C^2
  chi : C^2 ≤ 2*10^8*H*F*B
  ch : C ≤ (H:ℝ)^3
  y : 10^10*(C/(B*u*J)) ≤ (Ymax:ℝ)
  labels : (j:ℝ)*(B/r) ≤ 10^12

def DyadAt (W g : 𝓢(ℝ,ℂ)) (H : ℕ) (δ E : ℝ) : Prop :=
  ∀ {r s L j Ymax : ℕ} [NeZero r] {ε τ d σ : ℤ}
    {K F B γ J e u v w C U₀ M N U V p z : ℝ}
    {κ : ℕ → ℝ} {μ ν : ℕ × ℕ → ℝ}
    {S T : Finset ℕ} {I : ℕ → Finset (ℕ × ℕ)},
    DyadData H r s L j Ymax E K F B γ J e u v w C U₀ →
    |ε| = 1 → |τ| = 1 → r.Coprime d.natAbs → |σ| = 1 →
    |p| ≤ 2 → U*p = V → |z| ≤ E →
    M ≤ (H:ℝ)^10 → N ≤ (H:ℝ)^10 → freqBox S M → freqBox T N →
    M ≤ 2*E^4*((r:ℝ)*s*e/(J*B)) → N ≤ 2*E*(K*F/(u*v)) →
    (∀ k ∈ S, |κ k| ≤ 2*E^4) →
    (∀ n ∈ T, ∀ a ∈ I n, a.1*a.2 = n ∧ |μ a| ≤ 2*E ∧ |ν a| ≤ 100) →
    B^2/(e*Real.sqrt r) *
      ‖block W g r s L j Ymax ε τ d σ U V p z (C/(B*u*J)) (B/r) κ μ ν S T I‖ ≤
      E^450 * (H:ℝ)^(1/4+δ:ℝ) * Real.sqrt U₀ * F*K*Real.sqrt B*Real.sqrt γ/v

end MR.Profile
end
