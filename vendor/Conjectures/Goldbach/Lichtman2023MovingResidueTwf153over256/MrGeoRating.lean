import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Spectrum.Bands
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrSrcArtinSpectrum

/- Joint pricing for a singleton in a common spectral resolution.
   Based on Goldbach-Proofs, WeakChenLi2026S1SieveLower.Spectrum.Bands
   and HeathBrown1986ArtinThreePrimesPrimitiveRootV2.ArtinSpectrum,
   adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure,
   revision ff8607e35d06ec684a7780f05b7d294d93a72f90 (Apache-2.0). -/

open Goldbach.Dyadic2k.HighModulus R15Spec

namespace MR.Spectrum

structure Rating (N n : ℕ) [NeZero N] (W Q : ℝ) : Prop where
  pos : 0 < W
  single : SingleRating N n Q
  exc : MRArtin.Spectral.ExceptionalEstimate N {n} (fun _ => 1) W Q

end MR.Spectrum
