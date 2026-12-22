import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.Levels
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.WeightedDistribution

/-!
Lower-sieve certificate adapted from logtrusoul,
RoughSemiprimeJointTenth/SieveWeights.lean, Goldbach-Proofs,
commit 535756d182695a46dcc52db63def774131db933d, Apache-2.0.
-/

open WangSieve Dyadic2k.RI
namespace Wang2
open Pack (Weight Ready)

structure Certificate (P : Layer) (k L J : ℕ) (x y w : Weight) : Prop where
  rx : Ready k L J x
  ry : Ready k L J y
  rw : Ready k L J w
  point : ∀ m ≠ 0, divisorSum (x+(y-w) : Weight) m ≤ sieveSetIndicator (primeSet P.z L) m
  lower : P.rate * base L ≤ (L:ℝ) * oddTotientMass (total k) (x+(y-w))

end Wang2
