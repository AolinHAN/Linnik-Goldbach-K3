import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Sieve

section

/-!
S₁ with the full lower Rosser weight. Small primes use the Brun seed
of PortWangSieveS1BaseCountLowerPremise.Sieve. No initial segment is removed.
-/

noncomputable section
namespace WeakChenS1.Wang
open Filter
open Dyadic2k.RI hiding progressionError

def zExp : ℝ := 100 / 1149
def lowerExp : ℝ := 56495 / 100000
def totalExp : ℝ := 565 / 1000
def sieveS : ℝ := 649 / 100

def lowerLevel (N : ℕ) := ⌊(N : ℝ) ^ lowerExp⌋₊
def totalLevel (k : ℕ) := ⌊((2^k : ℕ) : ℝ) ^ totalExp⌋₊

def largeQ (η : ℝ) (N : ℕ) := WangSieve.band η zExp N

def largeLower (η : ℝ) (N : ℕ) : ArithmeticFunction ℝ :=
  rosserArithmeticWeight (largeQ η N) (lowerLevel N) false

def largeUpper (η : ℝ) (N : ℕ) : ArithmeticFunction ℝ :=
  rosserArithmeticWeight (largeQ η N) (WangSieve.upperLevel N) true

def finalWeight (η : ℝ) (N : ℕ) (aL aU : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  presievedLower aL aU (largeLower η N) (largeUpper η N)

def Distribution : Prop :=
  ∀ η : ℝ, 0 < η → η < 1/100000 →
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Even N → 2^k ≤ 2*N → N ≤ 2^k →
    ∀ aL aU : ArithmeticFunction ℝ, WangSieve.Seed η N aL → WangSieve.Seed η N aU →
      let w := finalWeight η N aL aU
      (N:ℝ) * oddTotientMass (totalLevel k) w - (2/10000000) * WangSieve.base N ≤
        FIGold.upperSum N w

open Goldbach.Dyadic2k.HighModulus (oddInterval lowCutoff weightedError scale progressionError)

def highModuli (k : ℕ) := oddInterval (lowCutoff k) (totalLevel k)

def largeMods (k N : ℕ) := (highModuli k).filter (fun d => Nat.Coprime N d)

def High : Prop :=
  ∀ η : ℝ, 0 < η → η < 1/100000 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Even N → 2^k ≤ 2*N → N ≤ 2^k →
    ∀ aU : ArithmeticFunction ℝ, WangSieve.Seed η N aU →
      |weightedError (largeMods k N) (↑(aU * largeLower η N) : ℕ → ℝ) (progressionError N)| ≤
        ε * scale k

end WeakChenS1.Wang
end

end

section

/-!
Support and coprimality for the unpruned weight.
Adapted from Goldbach-Proofs, PortWangSieveS1BaseCountLowerPremise,
Density, Sieve and Combination (Apache-2.0). The large-prime lower
weight here is the full Rosser weight, independent of any initial segment.
-/

noncomputable section
namespace WeakChenS1.Wang
open Finset Dyadic2k.RI
open WangSieve (smallLevel upperLevel dyadic_one Seed Supported rosser_support
  primeSet band_info band_mem primeSet_mem prime_support_sub prime_support_mul
  prime_support_le prime_support_coprime)
open Goldbach.Dyadic2k.HighModulus (lowCutoff)

theorem lowerLevel_budget {k N : ℕ} (hu : N ≤ 2^k) :
    smallLevel N * lowerLevel N ≤ totalLevel k := by
  have h1 := dyadic_one k
  have h0 := zero_lt_one.trans_le h1
  have hn : (N:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast hu
  apply Nat.le_floor
  rw [Nat.cast_mul]
  calc
    _ ≤ ((2^k:ℕ):ℝ)^(1/100000:ℝ) * ((2^k:ℕ):ℝ)^(lowerExp:ℝ) :=
      mul_le_mul ((Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow (by positivity) hn
        (by norm_num [lowerExp, totalExp]))) ((Nat.floor_le (by positivity)).trans
        (Real.rpow_le_rpow (by positivity) hn (by norm_num [lowerExp, totalExp]))) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add h0]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num [lowerExp, totalExp])

theorem upperLevel_le {N : ℕ} (hN : 1 ≤ N) : upperLevel N ≤ lowerLevel N :=
  Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hN : (1:ℝ) ≤ N) (by norm_num [lowerExp, totalExp]))


variable {η : ℝ} {k N : ℕ} {aL aU : ArithmeticFunction ℝ}

theorem largeLower_support : Supported (lowerLevel N) (largeLower η N) :=
  rosser_support (fun _ hp => band_info hp) le_rfl

theorem largeUpper_support (hN : 1 ≤ N) : Supported (lowerLevel N) (largeUpper η N) :=
  rosser_support (fun _ hp => band_info hp) (upperLevel_le hN)

theorem largeLower_prime : HasPrimeSupport (largeQ η N) (largeLower η N) :=
  fun _ hn => (rosserArithmeticWeight_support _ _ _ (fun _ hp => band_info hp) hn).2.2.2

theorem largeUpper_prime : HasPrimeSupport (largeQ η N) (largeUpper η N) :=
  fun _ hn => (rosserArithmeticWeight_support _ _ _ (fun _ hp => band_info hp) hn).2.2.2

theorem finalWeight_support (hN : 1 ≤ N) (hu : N ≤ 2^k)
    (hl : Seed η N aL) (hr : Seed η N aU) :
    ∀ d, finalWeight η N aL aU d ≠ 0 → Odd d ∧ d ≤ totalLevel k := by
  intro d hd
  by_contra hn
  exact hd (presievedRosser_support _ _ _ _ (lowerLevel_budget hu)
    hl.support hr.support largeLower_support (largeUpper_support hN) d hn).1

theorem largeQ_avoids (p : ℕ) (hp : p ∈ largeQ η N) : ¬p ∣ N :=
  (band_mem.mp hp).2.2.1

theorem union_avoids (p : ℕ) (hp : p ∈ primeSet η N ∪ largeQ η N) : ¬p ∣ N :=
  (mem_union.mp hp).elim (fun h => (primeSet_mem.mp h).2.2.1) (largeQ_avoids p)


theorem finalWeight_coprime (hl : Seed η N aL) (hr : Seed η N aU)
    {d : ℕ} (hd : finalWeight η N aL aU d ≠ 0) : Nat.Coprime N d := by
  refine prime_support_coprime (union_avoids (η := η)) ?_ hd
  rw [finalWeight, presievedLower]
  intro n hn
  by_cases he : (aU * largeLower η N) n = 0
  · rw [add_apply, he, zero_add] at hn
    exact prime_support_mul
      (prime_support_le (prime_support_sub hl.prime hr.prime) subset_union_left)
      (prime_support_le largeUpper_prime subset_union_right) n hn
  · exact prime_support_mul (prime_support_le hr.prime subset_union_left)
      (prime_support_le largeLower_prime subset_union_right) n he

theorem final_bound (hl : Seed η N aL) (hr : Seed η N aU) (d : ℕ) :
    |finalWeight η N aL aU d| ≤ 3 * (d.divisors.card:ℝ) :=
  (presievedRosser_abs_bounds _ _ (largeLower η N) (largeUpper η N)
    hl.bounded hr.bounded (rosserArithmeticWeight_abs_le_one _ _ _)
    (rosserArithmeticWeight_abs_le_one _ _ _) d).1

theorem lower_bound (hr : Seed η N aU) (d : ℕ) :
    |(aU * largeLower η N) d| ≤ (d.divisors.card:ℝ)^1 :=
  convolution_abs_le_divisors_pow (J := 0) (K := 0)
    (fun n => by simpa only [pow_zero] using hr.bounded n)
    (fun n => by rw [pow_zero]; exact rosserArithmeticWeight_abs_le_one _ _ _ _) d

theorem upper_budget (hu : N ≤ 2^k) :
    smallLevel N * upperLevel N ≤ lowCutoff k := by
  have h1 := dyadic_one k
  have h0 := zero_lt_one.trans_le h1
  have hn : (N:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast hu
  apply Nat.le_floor
  rw [Nat.cast_mul]
  calc
    _ ≤ ((2^k:ℕ):ℝ)^(1/100000:ℝ) * ((2^k:ℕ):ℝ)^(49/100:ℝ) :=
      mul_le_mul ((Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow (by positivity) hn
        (by norm_num))) ((Nat.floor_le (by positivity)).trans
        (Real.rpow_le_rpow (by positivity) hn (by norm_num))) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add h0]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)


/-- The small-prime adjustment has no support beyond the low-modulus range. -/
theorem high_main (hu : N ≤ 2^k) (hl : Seed η N aL) (hr : Seed η N aU)
    {d : ℕ} (hgt : lowCutoff k < d) :
    finalWeight η N aL aU d = (aU * largeLower η N) d := by
  have ha : Supported (smallLevel N) (aL-aU) := by
    intro n hn
    rw [sub_apply,hl.support n hn,hr.support n hn,sub_zero]
  have hb : Supported (upperLevel N) (largeUpper η N) :=
    rosser_support (fun _ hp => band_info hp) le_rfl
  rw [finalWeight, presievedLower, add_apply,
    oddSupport_convolution (upper_budget hu) ha hb d (fun h => hgt.not_ge h.2), add_zero]

end WeakChenS1.Wang
end

end

section

/-!
The low cut and small seed follow PortWangSieveS1BaseCountLowerPremise.
The disjoint union argument adapts UpperWeights.upper_split_error and
Combination (Goldbach-Proofs, Apache-2.0) to totalLevel, which can exceed
the old hardwired high-modulus cutoff.
-/

noncomputable section
namespace WeakChenS1.Wang
open Filter Finset
open Goldbach.Dyadic2k.HighModulus (DirichletGRH lowCutoff oddInterval
  scale weightedError progressionError)
open Dyadic2k.RI (oddModuli oddTotientMass)
open FIGold (smallMods upperSum)
open WangSieve (Seed dyadic_one)

namespace AP

private theorem split_error (k H : ℕ) (w : ArithmeticFunction ℝ)
    (hc : ∀ d, w d ≠ 0 → Nat.Coprime H d) :
    weightedError (oddModuli (totalLevel k)) w (progressionError H) =
      weightedError (smallMods k H) w (progressionError H) +
      weightedError (largeMods k H) w (progressionError H) := by
  have hlow : lowCutoff k ≤ totalLevel k :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (dyadic_one k) (by norm_num [totalExp]))
  have hh (d : ℕ) : d ∈ largeMods k H ↔
      (lowCutoff k < d ∧ d ≤ totalLevel k) ∧ Odd d ∧ Nat.Coprime H d := by
    simp only [largeMods, highModuli, oddInterval,
      mem_filter, mem_Ioc, and_assoc]
  have hl (d : ℕ) : d ∈ smallMods k H ↔
      (0 < d ∧ d ≤ lowCutoff k) ∧ Odd d ∧ Nat.Coprime H d := by
    simp only [smallMods, mem_filter, mem_Ioc, and_assoc]
  have hdis : Disjoint (smallMods k H) (largeMods k H) := by
    exact disjoint_left.mpr (fun d hd hd' => (not_lt_of_ge ((hl d).mp hd).1.2) ((hh d).mp hd').1.1)
  have hun (d : ℕ) : d ∈ smallMods k H ∪ largeMods k H ↔
      d ∈ oddModuli (totalLevel k) ∧ Nat.Coprime H d := by
    rw [mem_union, hl, hh, oddModuli, mem_filter, mem_Icc]
    constructor
    · rintro (⟨⟨hd0, hd⟩, ho, hcop⟩ | ⟨⟨hd0, hd⟩, ho, hcop⟩)
      · exact ⟨⟨⟨hd0, hd.trans hlow⟩, ho⟩, hcop⟩
      · exact ⟨⟨⟨by omega, hd⟩, ho⟩, hcop⟩
    · rintro ⟨⟨⟨hd0, hd⟩, ho⟩, hcop⟩
      rcases le_or_gt d (lowCutoff k) with h|h
      · exact Or.inl ⟨⟨hd0, h⟩, ho, hcop⟩
      · exact Or.inr ⟨⟨h, hd⟩, ho, hcop⟩
  unfold weightedError
  rw [← sum_union hdis]
  symm
  refine sum_subset (fun d hd => ((hun d).mp hd).1) ?_
  intro d hd hnot
  have hw : w d = 0 := by
    by_contra hne
    exact hnot ((hun d).mpr ⟨hd, hc d hne⟩)
  rw [hw, zero_mul]


variable {η : ℝ} {k N : ℕ} {aL aU : ArithmeticFunction ℝ}

theorem progression (hN : 1 ≤ N) (hu : N ≤ 2^k)
    (hl : Seed η N aL) (hr : Seed η N aU) :
    let w := finalWeight η N aL aU
    upperSum N w = (N:ℝ) * oddTotientMass (totalLevel k) w +
      (weightedError (smallMods k N) w (progressionError N) +
        weightedError (largeMods k N) w (progressionError N)) := by
  dsimp only
  rw [← split_error k N _ (fun _ hd => finalWeight_coprime hl hr hd)]
  exact FIGold.upper_expansion N _ _ (finalWeight_support hN hu hl hr)

theorem high_identity (hu : N ≤ 2^k) (hl : Seed η N aL) (hr : Seed η N aU) :
    weightedError (largeMods k N) (finalWeight η N aL aU) (progressionError N) =
      weightedError (largeMods k N) (↑(aU * largeLower η N) : ℕ → ℝ) (progressionError N) := by
  unfold weightedError
  refine sum_congr rfl (fun d hd => ?_)
  have hgt : lowCutoff k < d := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
  rw [high_main hu hl hr hgt]

theorem low_bound (hl : Seed η N aL) (hr : Seed η N aU)
    {d : ℕ} (hd : d ∈ smallMods k N) :
    |finalWeight η N aL aU d| ≤ ((2:ℕ) + 1 : ℝ) * (d.divisors.card:ℝ)^2 := by
  have hpos : 0 < d := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
  have hcard : (1:ℝ) ≤ d.divisors.card := by
    exact_mod_cast card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hpos.ne'⟩
  refine (final_bound hl hr d).trans ?_
  rw [show ((2:ℕ) + 1 : ℝ) = 3 by norm_num]
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ hcard (by decide : 2 ≠ 0))
    (by norm_num : (0:ℝ) ≤ 3)

theorem dyadic_scale (hhalf : 1/2 ≤ WangSieve.universal) (hN : 1 < N)
    (hl : 2^k ≤ 2*N) (hu : N ≤ 2^k) :
    scale k ≤ 4 * WangSieve.base N := by
  have hn : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have h := mul_le_mul_of_nonneg_right (WangSieve.sing_lower hhalf N) (Nat.cast_nonneg N (α := ℝ))
  refine (FIGold.upper_scale_le hN hl hu).trans ?_
  unfold WangSieve.base
  rw [← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [h]) hn.le

end AP

theorem distribution_of_high_aux (hhalf : 1/2 ≤ WangSieve.universal)
    (hgrh : DirichletGRH) (high : High) : Distribution := by
  intro η hη hη'
  have he : (0:ℝ) < 1/40000000 := by norm_num
  filter_upwards [FIGold.low_estimate hgrh 2 _ he,
    high η hη hη' _ he, eventually_ge_atTop 2] with k hlo hhi hk
  intro N heven hl hu aL aU hL hU
  have hN : 1 < N := by
    have h : 4 ≤ (2:ℕ)^k :=
      (show 4 ≤ (2:ℕ)^2 by decide).trans (Nat.pow_le_pow_right (by decide) hk)
    omega
  have hl' := (abs_le.mp (hlo N heven hl hu (finalWeight η N aL aU)
    (fun _ hd => AP.low_bound hL hU hd))).1
  have hh' := (abs_le.mp (hhi N heven hl hu aU hU)).1
  dsimp only
  rw [AP.progression hN.le hu hL hU, AP.high_identity hu hL hU]
  linarith only [AP.dyadic_scale hhalf hN hl hu, hl', hh']

theorem distribution_of_high (hgrh : DirichletGRH) (high : High) : Distribution :=
  distribution_of_high_aux WangSieve.universal_half hgrh high

end WeakChenS1.Wang
end

end
