import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrPriceDefs
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrFullMomentDefs

/-!
Adapted from Goldbach-Proofs, PortWangSieveSbbSameBandPairLowerPremise,
MomentEntry and MomentEnergy (Apache-2.0). Each term uses the window
chosen for its first short coordinate.
-/

open Goldbach.Dyadic2k.HighModulus JointTenth.Exchange Finset
noncomputable section
namespace MR.Rates

def entry (J M : ℕ) (F : Windows) (p : R3Outer) (u d : ℕ) :=
  if (p.n*p.w).Coprime (u*d) then
    r5Sharp J 1 1 one_pos (r5MS M) (F p.n) M p (u*d,1) -
      r5Zero 1 (F p.n) M p (u*d,1)
  else 0

def EnergyAt (ε : ℝ) (m : ℕ) (D : ℝ) (W : Admits) : Prop :=
  ∀ {H M N Q R A K : ℕ} {x : Shell} {F : Windows} {t : ℤ}
    {S : Finset R3Outer} {U P : Finset ℕ},
    Params ε H M N Q R A K → Site ε H x → W H M N x F → FullMomentAt ε m H →
    (t = 1 ∨ t = -1) →
    (∀ p ∈ S, R3Admissible 1 1 t (Icc 1 (N/Q)) (Ico Q (2*Q))
      (Ioc N (2*N)) (Icc R (2*R)) p) →
    U ⊆ Icc A (2*A) →
    (∀ n ∈ Ioc (N*A) (4*(N*A)), 0 < n ∧ n ≤ 4*H^2) →
    (∀ c ∈ Icc (N*R) (4*(N*R)), 0 < c ∧ c ≤ 4*H^2) →
    (∀ p ∈ S, ∀ u ∈ U,
      p.b*u ∈ Ioc (N*A) (4*(N*A)) ∧ p.n*p.w ∈ Icc (N*R) (4*(N*R))) →
    (∀ d ∈ P, K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ x.L.Coprime d ∧ Squarefree d) →
    ∀ {a : Outer → ℂ} {b : ℕ → ℂ} {α β : ℝ}, 0 ≤ α → 0 < β →
    (∀ z ∈ S ×ˢ U, ‖a z‖ ≤ α) → (∀ d ∈ P, ‖b d‖ ≤ β) →
    ‖∑ z ∈ S ×ˢ U, a z * ∑ d ∈ P, b d * entry x.J M F z.1 z.2 d‖ ≤
      ((Q:ℝ)*R^2/M)⁻¹ * (α * β * budget H N Q R A K * D)

end MR.Rates
end
