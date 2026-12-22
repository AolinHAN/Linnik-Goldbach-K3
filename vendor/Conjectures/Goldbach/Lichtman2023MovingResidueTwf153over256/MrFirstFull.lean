import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSecondBind
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrProfileFinish

/- The full opening for a pair of reduced moduli. Adapted from
Goldbach-Proofs, FirstFull.lean (Apache-2.0). -/

open Filter
open scoped FourierTransform
namespace MR.First
open BB.First

theorem full_bound :
    ∀ᶠ H : ℕ in atTop, ∀ {L F C K : ℕ} {B U₀ : ℝ} {t : ℤ} {d d' : ℕ},
      Scales H L F C K B U₀ → |t| = 1 →
      (K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d) →
      (K ≤ d' ∧ d' ≤ 2*K ∧ Odd d' ∧ L.Coprime d' ∧ Squarefree d') →
      ∀ v : ℝ, ‖fullOpen L F C K t v B d d' ⌈(H:ℝ)^(1/10^9:ℝ)*K⌉₊‖ ≤
      (H:ℝ)^(1/4+7/100000:ℝ) * Real.sqrt U₀ * F * K * Real.sqrt B * Real.sqrt (d.gcd d':ℕ) :=
  full_bound_of (MR.Profile.packet_input w (𝓕 g₀) w_support)

end MR.First
