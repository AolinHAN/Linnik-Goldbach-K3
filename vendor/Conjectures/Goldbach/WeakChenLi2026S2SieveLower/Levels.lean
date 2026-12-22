import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MainTerm

/-!
Sieve levels adapted from Conjectures.Goldbach.RoughSemiprimeJointTenth.SieveWeights
(Goldbach-Proofs 535756d182695a46dcc52db63def774131db933d, Apache-2.0).
The lower branch has a variable level and a separate normalized loss.
-/

noncomputable section

namespace Wang2

open Finset WangSieve Dyadic2k.RI

structure Layer where
  Θ : ℝ
  z : ℝ
  δ : ℝ
  l : ℝ
  rate : ℝ
  zlo : 155/1000 ≤ z
  zhi : z ≤ 162/1000
  θlo : 5775/10000 ≤ Θ
  θhi : Θ ≤ 582/1000
  δnn : 0 ≤ δ
  llo : 2 < l
  lhi : l ≤ 4
  cut : z*l < Θ
  pos : 0 < rate
  room : rate < 4 * Real.log (l-1) / (l*z) - δ

def total (k : ℕ) := ⌊((2^k:ℕ):ℝ) ^ (58205/100000:ℝ)⌋₊

namespace Layer

variable (P : Layer)

def level (u : Bool) : ℝ := if u then 5676/10000 else P.Θ
def D (u : Bool) (L : ℕ) := ⌊(L:ℝ) ^ P.level u⌋₊
def primes (η : ℝ) (L : ℕ) := band η P.z L
def large (u : Bool) (η : ℝ) (L : ℕ) : ArithmeticFunction ℝ :=
  rosserArithmeticWeight (P.primes η L) (P.D u L) u

lemma zpos : 0 < P.z := by linarith [P.zlo]

lemma range_level (u : Bool) : 0 < P.level u ∧ P.level u ≤ 582/1000 := by
  cases u <;> norm_num [level]
  constructor <;> linarith [P.θlo,P.θhi]

lemma upper_le {L : ℕ} (hL : 1 ≤ L) : P.D true L ≤ P.D false L :=
  Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hL : (1:ℝ) ≤ L) (by norm_num [level]; linarith [P.θlo]))

lemma outer_prime (u : Bool) {η : ℝ} {L : ℕ} :
    HasPrimeSupport (P.primes η L) (P.large u η L) :=
  fun _ hn => (rosserArithmeticWeight_support _ _ _ (fun _ hp => band_info hp) hn).2.2.2

lemma outer_support (u : Bool) (η : ℝ) {L : ℕ} :
    Supported (P.D u L) (P.large u η L) :=
  rosser_support (fun _ hp => band_info hp) le_rfl
lemma total_budget (u : Bool) {L k : ℕ} (hu : L ≤ 2^k) :
    smallLevel L * P.D u L ≤ total k := by
  have h1 : (1:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have h0 := zero_lt_one.trans_le h1
  have hn : (L:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast hu
  apply Nat.le_floor
  rw [Nat.cast_mul]
  calc
    _ ≤ ((2^k:ℕ):ℝ)^(1/100000:ℝ) * ((2^k:ℕ):ℝ)^(P.level u) :=
      mul_le_mul ((Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow (by positivity) hn
        (by norm_num))) ((Nat.floor_le (by positivity)).trans
        (Real.rpow_le_rpow (by positivity) hn (P.range_level u).1.le)) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add h0]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith [(P.range_level u).2])

end Layer
end Wang2

end
