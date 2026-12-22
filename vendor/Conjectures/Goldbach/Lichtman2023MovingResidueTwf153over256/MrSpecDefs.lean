import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MomentIndex

/-!
Adapted from the MomentDefs, MomentInput and FirstScale sections of
PortWangSieveSbbSameBandPairLowerPremise (Goldbach-Proofs, Apache-2.0).
The scales for the moving residue separate the physical size, the
analytic size and the actual length of the inverse Fourier variable.
-/

open Goldbach.Dyadic2k.HighModulus Finset Filter
noncomputable section

namespace MR.Rates

structure Fit (ε : ℝ) (H M N Q R A K : ℕ) : Prop where
  mp : 0 < M
  np : 0 < N
  qp : 0 < Q
  rp : 0 < R
  ap : 0 < A
  kp : 0 < K
  ml : H ≤ 10000000*M*N
  mu : M*N ≤ H
  ad : R ≤ 4*A*K ∧ A*K ≤ 2*R
  nlo : 0.024 ≤ r6Log H N
  nhi : r6Log H N ≤ 0.334
  qhi : r6Log H Q + 0.000009 ≤ r6Log H N
  total : r6Log H N + r6Log H R ≤ 0.598
  diag : 2*(r6Log H N+r6Log H R)-1+0.00015+0.60*ε ≤ r6Log H K
  dual : r6Log H K+(r6Log H N-r6Log H Q)/2+0.675*ε ≤ 0.24694

def ScaledMomentAt (ε : ℝ) (m H : ℕ) : Prop :=
  ∀ {M N Q R A K L : ℕ}, Fit ε H M N Q R A K → 0 < L →
    (L:ℝ) ≤ (H:ℝ)^(1+0.30*ε:ℝ) →
    (H:ℝ)^(-(1/10000000:ℝ)) ≤ (Q:ℝ)*R^2/M →
    ∀ (t : ℤ), (t = 1 ∨ t = -1) → ∀ (T v v' : ℝ),
    ((L ≤ 16*H ∧ (H:ℝ)^(-(1/10^18:ℝ)) ≤ T ∧ T ≤ 16 ∧ v' = v) ∨
      (16*H < L ∧ T = (L:ℝ)/H ∧ v' = T*v)) →
    ∀ (S : Finset ℕ) (b : ℕ → ℂ),
    (∀ d ∈ S, K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d) →
    (∀ d ∈ S, ‖b d‖ ≤ 1) →
    T^2 * BB.Rates.moment L (N/Q) (N*A) (N*R) K t v' ((Q:ℝ)*R^2/M/T) S b ≤
      (1+|v|)^m * (H:ℝ)^(-(1/100000:ℝ)) * (N*A:ℕ) * (N*R:ℕ) * (K:ℝ)^2

def ScaledMoment (ε : ℝ) : Prop :=
  ∃ m : ℕ, ∀ᶠ H : ℕ in atTop, ScaledMomentAt ε m H

end MR.Rates

namespace MR.First

/-- Here H is the ambient size max (16 H₀) L, U₀ its ratio to H₀,
and B the rescaled length. -/
structure Scales (H L F C K : ℕ) (B U₀ : ℝ) : Prop where
  lp : 0 < L
  lh : L ≤ H
  fp : 0 < F
  fh : F ≤ H
  kp : 0 < K
  kh : K ≤ H
  cp : 0 < C
  ch : C ≤ H
  bp : 0 < B
  bk : B ≤ K
  lo : (L:ℝ)*F*B ≤ (H:ℝ)^(1/10^9:ℝ)*(C:ℝ)^2
  hi : (C:ℝ)^2 ≤ 2*10^8*H*F*B
  eb : 1 ≤ ((H:ℝ)^(1/10^9:ℝ))^100 * U₀ * B
  xb : 1 ≤ (H:ℝ)*B
  u₀ : 1 ≤ U₀
  uh : U₀ ≤ H
  ubk : U₀*B ≤ K
  mh : (⌈(H:ℝ)^(1/10^9:ℝ)*(K:ℝ)⌉₊:ℝ) ≤ 2*(H:ℝ)^(1/10^9:ℝ)*K
  level : (2*(K:ℝ))^2 ≤ (H:ℝ)^(1/2:ℝ)

namespace Scales
variable {H L F C K : ℕ} {B U₀ : ℝ} (s : Scales H L F C K B U₀)
include s

theorem pos : 0 < H := s.lp.trans_le s.lh

theorem fh₂ : F ≤ H^2 := s.fh.trans (Nat.le_self_pow (by decide) _)

theorem kh₂ : K ≤ H^2 := s.kh.trans (Nat.le_self_pow (by decide) _)

theorem ch₂ : C ≤ H^2 := s.ch.trans (Nat.le_self_pow (by decide) _)

theorem bh₂ : B ≤ (H:ℝ)^2 := s.bk.trans (by exact_mod_cast s.kh₂)

theorem ch₃ : (C:ℝ) ≤ (H:ℝ)^3 := by
  exact_mod_cast s.ch.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)

theorem level_of {r t : ℕ} (h : r*t ≤ (2*K)^2) :
    ((r*t:ℕ):ℝ) ≤ (H:ℝ)^(1/2:ℝ) := (by exact_mod_cast h : ((r*t:ℕ):ℝ) ≤
      (2*(K:ℝ))^2).trans s.level

end Scales
end MR.First
end
