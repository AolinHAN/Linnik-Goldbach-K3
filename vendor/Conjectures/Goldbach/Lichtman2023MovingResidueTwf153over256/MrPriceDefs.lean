import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrWindowDefs

/-!
Adapted from Goldbach-Proofs, PortWangSieveSbbSameBandPairLowerPremise,
MomentPrice and MomentIndex (Apache-2.0). The outer set now allows even
moduli, and the right coefficient envelope includes one divisor power.
-/

open Goldbach.Dyadic2k.HighModulus Finset Real
noncomputable section

namespace MR.Rates

def budget (H N Q R A K : ℕ) : ℝ :=
  √(JointTenth.Exchange.mass (4*H^2) (Icc 1 (N/Q)) (Ico Q (2*Q)) (Ioc N (2*N))
    (Icc R (2*R)) (Icc A (2*A)) (BB.Rates.quota H N R A K))

def price (H M N Q R A K : ℕ) (D : ℝ) : ℝ :=
  (((Q:ℝ)*R^2/M)⁻¹) *
    ((r5DispU H N)^2 * (r5DispV 1 1 R)^2 * (r5DispV 1 1 R)^2 *
      budget H N Q R A K * D)

lemma price_nn (H M N Q R A K : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    0 ≤ price H M N Q R A K D := by
  unfold price budget
  positivity

end MR.Rates
end
