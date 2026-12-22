import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrProfileSigned
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSelDyadBound

/- Adapted from Goldbach-Proofs (ProfileFinish,
PortWangSieveSbbSameBandPairLowerPremise, Apache-2.0). -/

open Filter
open scoped SchwartzMap
namespace MR.Profile

theorem packet_input (w g : 𝓢(ℝ,ℂ)) (hw : Function.support (w : ℝ → ℂ) ⊆ BB.Profile.Reg.band) :
    ∀ᶠ H : ℕ in atTop, PacketAt w g H :=
  packet_of_dyad w g hw
    (dyad_input w g hw (1/10^5) (1/10^9) (by norm_num) (by norm_num) (by norm_num))

end MR.Profile
