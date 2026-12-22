import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Prefixes
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.UpperWeights
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Density

section

/-!
The ordinary lower sieve, the four short upper sieves at exceptional
prefixes, and the error estimate required of the distribution argument.
-/

noncomputable section
namespace WangSieve
open Finset Filter Dyadic2k.RI

def largeLower (η : ℝ) (k N : ℕ) : ArithmeticFunction ℝ :=
  goodLower (WangS1.bad k) (largeQ η N) (lowerLevel N)

def largeUpper (η : ℝ) (N : ℕ) : ArithmeticFunction ℝ :=
  rosserArithmeticWeight (largeQ η N) (upperLevel N) true

def repairUpper (η : ℝ) (i : Fin 4) (N : ℕ) : ArithmeticFunction ℝ :=
  rosserArithmeticWeight (repairQ η i N) (repairLevel i N) true

def repairMark (η : ℝ) (i : Fin 4) (k N : ℕ) : ArithmeticFunction ℝ :=
  marked (WangS1.bad k) i (largeQ η N)

def mainWeight (η : ℝ) (k N : ℕ) (aL aU : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  presievedLower aL aU (largeLower η k N) (largeUpper η N)

def repairWeight (η : ℝ) (i : Fin 4) (k N : ℕ) (aU : ArithmeticFunction ℝ) :
    ArithmeticFunction ℝ :=
  aU * (repairMark η i k N * repairUpper η i N)

def finalWeight (η : ℝ) (k N : ℕ) (aL aU : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  mainWeight η k N aL aU - ∑ i, repairWeight η i k N aU

structure Seed (η : ℝ) (N : ℕ) (s : ArithmeticFunction ℝ) : Prop where
  support : ∀ d, ¬(Odd d ∧ d ≤ smallLevel N) → s d = 0
  bounded : ∀ d, |s d| ≤ 1
  prime : HasPrimeSupport (primeSet η N) s

def Distribution : Prop :=
  ∀ η : ℝ, 0 < η → η < 1/100000 →
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Even N → 2^k ≤ 2*N → N ≤ 2^k →
    ∀ aL aU : ArithmeticFunction ℝ, Seed η N aL → Seed η N aU →
      let w := finalWeight η k N aL aU
      (N:ℝ) * oddTotientMass (totalLevel k) w - (2/10000000) * base N ≤
        FIGold.upperSum N w

end WangSieve

end
end

section

/-!
The lower and upper small-prime weights use the Brun construction
of FouvryIwaniec1983GoldbachUpperBound34over9/UpperBrun, adapted there
from logtrusoul's small prime sieve (Apache-2.0).
The tolerance is arbitrary and both weights are retained.
-/

noncomputable section
namespace WangSieve
open Filter Finset Dyadic2k.RI
open private FIGold.upper_brun_weights from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.UpperWeights

structure SeedPair (η e : ℝ) (N : ℕ) (aL aU : ArithmeticFunction ℝ) : Prop where
  lower : Seed η N aL
  upper : Seed η N aU
  pointwise : ∀ m ≠ 0, divisorSum aL m ≤ sieveSetIndicator (primeSet η N) m ∧
    sieveSetIndicator (primeSet η N) m ≤ divisorSum aU m
  massL : rosserDensityProduct (primeSet η N) * (1 - e * Real.exp e) ≤ oddTotientMass (smallLevel N) aL
  massU : oddTotientMass (smallLevel N) aU ≤ rosserDensityProduct (primeSet η N) * Real.exp e
  massV : rosserDensityProduct (primeSet η N) ≤ oddTotientMass (smallLevel N) aU
  massLU : oddTotientMass (smallLevel N) aL ≤ oddTotientMass (smallLevel N) aU

theorem exists_seed_pair {e : ℝ} (he : 0 < e) :
    ∃ η : ℝ, 0 < η ∧ η < 1/100000 ∧
      ∀ᶠ N : ℕ in atTop, ∃ aL aU, SeedPair η e N aL aU := by
  obtain ⟨M,hM,hsmall⟩ := FIGold.upper_brun_weights e he
  let η := (1/200000) / (M:ℝ)
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hm' : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hη : 0 < η := by unfold η; positivity
  have hη' : η < 1/100000 :=
    (div_le_self (by norm_num : (0:ℝ) ≤ 1/200000) hm').trans_lt (by norm_num)
  refine ⟨η,hη,hη',?_⟩
  filter_upwards [(floor_power_tendsto hη).eventually_ge_atTop 2,
    eventually_ge_atTop 1] with N hz hN
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hbudget : ⌊(N:ℝ)^η⌋₊ ^ M ≤ smallLevel N := by
    apply Nat.le_floor
    rw [Nat.cast_pow]
    calc
      _ ≤ ((N:ℝ)^η)^M := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) _
      _ = (N:ℝ)^(1/200000:ℝ) := by
        rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
        unfold η
        rw [div_mul_cancel₀ _ hm.ne']
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hp : primeSet η N ⊆ oddPrimesUpTo ⌊(N:ℝ)^η⌋₊ := filter_subset _ _
  obtain ⟨aL,aU,hs,hb,hpr,hpt,hL,hU,hV,hLU⟩ := hsmall _ _ hz hbudget _ hp
  refine ⟨aL,aU,⟨fun n hn => (hs n hn).1,fun n => (hb n).1,?_⟩,
    ⟨fun n hn => (hs n hn).2,fun n => (hb n).2,?_⟩,hpt,hL,hU,hV,hLU⟩
  · intro n hn p hp'
    exact Classical.byContradiction (fun h => hn (hpr n p hp' h).1)
  · intro n hn p hp'
    exact Classical.byContradiction (fun h => hn (hpr n p hp' h).2)

end WangSieve

end
end

section

/-! Support, size, and exact main term of the exceptional prime products. -/
noncomputable section
namespace WangSieve
open Finset Dyadic2k.RI
open scoped Classical

theorem marked_nonzero {bad : Fin 4 → Finset ℕ → Prop} {i : Fin 4} {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ Odd p) {n : ℕ} (hn : marked bad i Q n ≠ 0) :
    n ∈ (Q.prod id).divisors ∧ Odd n ∧ n.primeFactors ⊆ Q ∧ bad i n.primeFactors ∧
      marked bad i Q n = 1 := by
  obtain ⟨s, hs, rfl⟩ := marked_support hn
  obtain ⟨hsQ,hb⟩ := mem_badSets.mp hs
  have hp (p) (h : p ∈ Q) := (hQ p h).1
  have hps := fun p h => hp p (hsQ h)
  rw [primeSet_factors hps, marked_prod hp hsQ, ite_eq_left hb]
  refine ⟨Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset _ _ id hsQ,
    (primeSet_prod_pos hp).ne'⟩, ?_, hsQ, hb, rfl⟩
  have ho : ∀ p ∈ s, Odd p := fun p h => (hQ p (hsQ h)).2
  clear * - ho
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [prod_insert hp]
    exact (ho p (mem_insert_self _ _)).mul (ih (fun q hq => ho q (mem_insert_of_mem hq)))

theorem marked_bounded {bad : Fin 4 → Finset ℕ → Prop} {i : Fin 4} {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ Odd p) (n : ℕ) : |marked bad i Q n| ≤ 1 := by
  by_cases hn : marked bad i Q n = 0
  · simp [hn]
  · rw [(marked_nonzero hQ hn).2.2.2.2, abs_one]

theorem bad_support {i : Fin 4} {k : ℕ} {Q : Finset ℕ}
    (hk : 0 < k) (hQ : ∀ p ∈ Q, p.Prime ∧ Odd p)
    {n : ℕ} (hn : marked (WangS1.bad k) i Q n ≠ 0) :
    n ∈ (Q.prod id).divisors ∧ Odd n ∧ n ≤ markLevel i k := by
  obtain ⟨hd,ho,_⟩ := marked_nonzero hQ hn
  refine ⟨hd,ho,?_⟩
  obtain ⟨s,hs,rfl⟩ := marked_support hn
  exact bad_prod_le hk (mem_badSets.mp hs).2

theorem marked_mass {Q : Finset ℕ} {k : ℕ} (hk : 0 < k)
    (hQ : ∀ p ∈ Q, p.Prime ∧ Odd p) (i : Fin 4) :
    oddTotientMass (markLevel i k) (marked (WangS1.bad k) i Q) =
      ∑ s ∈ badSets (WangS1.bad k) i Q, ∏ p ∈ s, phiWeight p := by
  have hp (p) (h : p ∈ Q) := (hQ p h).1
  rw [oddMass_on_sets hp _ (fun _ h => bad_support hk hQ h), badSets, sum_filter]
  apply sum_congr rfl
  intro s hs
  rw [marked_prod hp (mem_powerset.mp hs)]
  split <;> simp

theorem marked_repair_coprime {k N : ℕ} (hk : 1000 ≤ k) (hu : N ≤ 2^k)
    {η : ℝ} {i : Fin 4} {n d : ℕ}
    (hn : marked (WangS1.bad k) i (largeQ η N) n ≠ 0)
    (hd : rosserArithmeticWeight (repairQ η i N) (repairLevel i N) true d ≠ 0) :
    Nat.Coprime n d := by
  obtain ⟨_,_,hsub,hb,_⟩ := marked_nonzero (fun _ hp => band_info hp) hn
  obtain ⟨_,_,_,hdsub⟩ := rosserArithmeticWeight_support _ _ _ (fun _ hp => band_info hp) hd
  apply Nat.coprime_of_dvd
  intro p hp hpn hpd
  have hp' := Nat.mem_primeFactors.mpr ⟨hp,hpn,show n ≠ 0 by rintro rfl; simp at hn⟩
  have hq' := Nat.mem_primeFactors.mpr ⟨hp,hpd,show d ≠ 0 by rintro rfl; simp at hd⟩
  exact (repairPrime_lt hk hu (mem_badSets.mpr ⟨hsub,hb⟩) (hdsub hq') hp').false

end WangSieve

end
end

section

/-! Support and coprimality of the terms in the corrected lower sieve. -/
noncomputable section
namespace WangSieve
open Finset Dyadic2k.RI

abbrev Supported (D : ℕ) (w : ArithmeticFunction ℝ) : Prop :=
  ∀ n, ¬(Odd n ∧ n ≤ D) → w n = 0

theorem prime_support_le {S T : Finset ℕ} {a : ArithmeticFunction ℝ}
    (ha : HasPrimeSupport S a) (h : S ⊆ T) : HasPrimeSupport T a :=
  fun n hn => (ha n hn).trans h

theorem prime_support_mul {S : Finset ℕ} {a b : ArithmeticFunction ℝ}
    (ha : HasPrimeSupport S a) (hb : HasPrimeSupport S b) : HasPrimeSupport S (a*b) := by
  intro n hn
  rw [convolution_apply] at hn
  obtain ⟨d,hd,h⟩ := exists_ne_zero_of_sum_ne_zero hn
  have h₁ := left_ne_zero_of_mul h
  have h₂ := right_ne_zero_of_mul h
  have h₃ : d ≠ 0 := by rintro rfl; simp at h₁
  have h₄ : n/d ≠ 0 := fun he => h₂ (by rw [he]; simp)
  have h' : (d * (n/d)).primeFactors ⊆ S := by
    rw [Nat.primeFactors_mul h₃ h₄]
    exact union_subset (ha d h₁) (hb _ h₂)
  rwa [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)] at h'

theorem prime_support_sub {S : Finset ℕ} {a b : ArithmeticFunction ℝ}
    (ha : HasPrimeSupport S a) (hb : HasPrimeSupport S b) : HasPrimeSupport S (a-b) := by
  intro n hn
  by_cases h : a n = 0
  · exact hb _ (fun h' => hn (by simp [h,h']))
  · exact ha _ h

theorem prime_support_sum {ι : Type*} {S : Finset ℕ} (I : Finset ι)
    (w : ι → ArithmeticFunction ℝ) (h : ∀ i ∈ I, HasPrimeSupport S (w i)) :
    HasPrimeSupport S (∑ i ∈ I, w i) := by
  intro n hn
  rw [arith_sum_apply] at hn
  obtain ⟨i,hi,hne⟩ := exists_ne_zero_of_sum_ne_zero hn
  exact h _ hi _ hne

theorem prime_support_coprime {S : Finset ℕ} {w : ArithmeticFunction ℝ} {N : ℕ}
    (hs : ∀ p ∈ S, ¬p ∣ N) (hw : HasPrimeSupport S w) {d : ℕ} (hd : w d ≠ 0) :
    Nat.Coprime N d := by
  apply Nat.coprime_of_dvd
  intro p hp hN hpd
  exact hs p (hw d hd (Nat.mem_primeFactors.mpr ⟨hp,hpd,fun h0 => hd (by simp [h0])⟩)) hN

theorem rosser_support {P : Finset ℕ} {R D : ℕ} {t : Bool}
    (hp : ∀ p ∈ P, p.Prime ∧ Odd p) (hr : R ≤ D) :
    Supported D (rosserArithmeticWeight P R t) := by
  intro d h
  by_contra hne
  obtain ⟨_,ho,hl,_⟩ := rosserArithmeticWeight_support _ _ _ hp hne
  exact h ⟨ho, hl.le.trans hr⟩

variable {η : ℝ} {k N : ℕ} {i : Fin 4} {aL aU : ArithmeticFunction ℝ}

theorem largeLower_support : Supported (lowerLevel N) (largeLower η k N) := by
  intro n h
  by_contra hn
  exact goodLower_ne_zero hn (rosser_support (fun _ hp => band_info hp) le_rfl n h)

theorem largeUpper_support (hN : 1 ≤ N) : Supported (lowerLevel N) (largeUpper η N) :=
  rosser_support (fun _ hp => band_info hp) (upperLevel_le hN)

theorem repairMark_support (hk : 0 < k) : Supported (markLevel i k) (repairMark η i k N) := by
  intro n h
  by_contra hn
  exact h (bad_support hk (fun _ hp => band_info hp) hn).2

theorem repairUpper_support : Supported (repairLevel i N) (repairUpper η i N) :=
  rosser_support (fun _ hp => band_info hp) le_rfl

theorem largeLower_prime : HasPrimeSupport (largeQ η N) (largeLower η k N) :=
  fun _ hn => (rosserArithmeticWeight_support _ _ _ (fun _ hp => band_info hp)
    (goodLower_ne_zero hn)).2.2.2

theorem largeUpper_prime : HasPrimeSupport (largeQ η N) (largeUpper η N) :=
  fun _ hn => (rosserArithmeticWeight_support _ _ _ (fun _ hp => band_info hp) hn).2.2.2

theorem repairMark_prime : HasPrimeSupport (largeQ η N) (repairMark η i k N) :=
  fun _ hn => (marked_nonzero (fun _ hp => band_info hp) hn).2.2.1

theorem repairUpper_prime : HasPrimeSupport (repairQ η i N) (repairUpper η i N) :=
  fun _ hn => (rosserArithmeticWeight_support _ _ _ (fun _ hp => band_info hp) hn).2.2.2

def residual (η : ℝ) (i : Fin 4) (k N : ℕ) : ArithmeticFunction ℝ :=
  repairMark η i k N * repairUpper η i N

def patched (η : ℝ) (k N : ℕ) : ArithmeticFunction ℝ :=
  largeLower η k N - ∑ i, residual η i k N

theorem residual_prime (hN : 1 ≤ N) : HasPrimeSupport (largeQ η N) (residual η i k N) :=
  prime_support_mul repairMark_prime (prime_support_le repairUpper_prime (repairQ_sub hN i))

theorem patched_prime (hN : 1 ≤ N) : HasPrimeSupport (largeQ η N) (patched η k N) :=
  prime_support_sub largeLower_prime
    (prime_support_sum _ _ (fun _ _ => residual_prime hN))

theorem finalWeight_eq :
    finalWeight η k N aL aU =
      presievedLower aL aU (patched η k N) (largeUpper η N) := by
  unfold finalWeight mainWeight presievedLower patched residual repairWeight
  rw [mul_sub, Finset.mul_sum]
  abel

theorem mainWeight_support (hN : 1 ≤ N) (hu : N ≤ 2^k)
    (hl : Seed η N aL) (hr : Seed η N aU) :
    Supported (totalLevel k) (mainWeight η k N aL aU) :=
  fun d hd => (presievedRosser_support _ _ _ _ (lowerLevel_budget hu)
    hl.support hr.support largeLower_support (largeUpper_support hN) d hd).1

theorem residual_support (hk : 0 < k) :
    Supported (markLevel i k * repairLevel i N) (residual η i k N) :=
  oddSupport_convolution le_rfl (repairMark_support hk) repairUpper_support

theorem repairWeight_support (hk : 0 < k) (hu : N ≤ 2^k) (hr : Seed η N aU) :
    Supported (totalLevel k) (repairWeight η i k N aU) :=
  oddSupport_convolution (repairLevel_total hu i) hr.support (residual_support hk)

theorem finalWeight_support (hk : 0 < k) (hN : 1 ≤ N) (hu : N ≤ 2^k)
    (hl : Seed η N aL) (hr : Seed η N aU) :
    ∀ d, finalWeight η k N aL aU d ≠ 0 → Odd d ∧ d ≤ totalLevel k := by
  intro d hd
  by_contra hn
  apply hd
  rw [finalWeight, sub_apply, mainWeight_support hN hu hl hr d hn, arith_sum_apply,
    sum_eq_zero (fun _ _ => repairWeight_support hk hu hr d hn), sub_zero]

theorem largeQ_avoids (p : ℕ) (hp : p ∈ largeQ η N) : ¬p ∣ N :=
  (band_mem.mp hp).2.2.1

theorem union_avoids (p : ℕ) (hp : p ∈ primeSet η N ∪ largeQ η N) : ¬p ∣ N :=
  (mem_union.mp hp).elim (fun h => (primeSet_mem.mp h).2.2.1) (largeQ_avoids p)

theorem repairWeight_prime (hN : 1 ≤ N) (hr : Seed η N aU) :
    HasPrimeSupport (primeSet η N ∪ largeQ η N) (repairWeight η i k N aU) :=
  prime_support_mul (prime_support_le hr.prime subset_union_left)
    (prime_support_le (residual_prime hN) subset_union_right)

theorem finalWeight_coprime (hN : 1 ≤ N) (hl : Seed η N aL) (hr : Seed η N aU)
    {d : ℕ} (hd : finalWeight η k N aL aU d ≠ 0) : Nat.Coprime N d := by
  refine prime_support_coprime (union_avoids (η := η)) ?_ hd
  rw [finalWeight_eq, presievedLower]
  intro n hn
  by_cases he : (aU * patched η k N) n = 0
  · rw [add_apply, he, zero_add] at hn
    exact prime_support_mul
      (prime_support_le (prime_support_sub hl.prime hr.prime) subset_union_left)
      (prime_support_le largeUpper_prime subset_union_right) n hn
  · exact prime_support_mul (prime_support_le hr.prime subset_union_left)
      (prime_support_le (patched_prime hN) subset_union_right) n he

end WangSieve

end
end

section

/-!
The lower pointwise inequality with four kinds of exceptional prefixes.
No equality between upper-sieve approximants at different cutoffs is needed.
-/

noncomputable section
namespace WangSieve
open Finset Filter Dyadic2k.RI
open scoped Classical

structure UpperReady (η : ℝ) (N : ℕ) : Prop where
  cut : ∀ p ∈ largeQ η N, p < lowerLevel N
  large : ∀ m ≠ 0, sieveSetIndicator (largeQ η N) m ≤ divisorSum (largeUpper η N) m
  repair : ∀ i m, m ≠ 0 → sieveSetIndicator (repairQ η i N) m ≤
    divisorSum (repairUpper η i N) m

private theorem upper_ready {a b : ℝ} (ha : 0 ≤ a) (hb : a < b) :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℝ, ∀ m ≠ 0,
      sieveSetIndicator (band η a N) m ≤
        divisorSum (rosserArithmeticWeight (band η a N) ⌊(N:ℝ)^b⌋₊ true) m := by
  filter_upwards [cut_level ha zero_lt_one (by simpa using hb : a*1 < b),
    (floor_power_tendsto (ha.trans_lt hb)).eventually_ge_atTop 2] with N hcut h2 η m hm
  rw [div_one, Real.rpow_one] at hcut
  have hD (p) (hp : p ∈ band η a N) : p < ⌊(N:ℝ)^b⌋₊ :=
    (Nat.cast_lt (α := ℝ)).mp ((band_mem.mp hp).2.2.2.2.trans_lt hcut)
  exact (rosser_divisor_sum_sandwich _ _ hm (fun _ hp => (band_info hp).1) hD h2).2

theorem eventually_upper_ready :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℝ, UpperReady η N := by
  have hr (i : Fin 4) := upper_ready
    (show 0 ≤ repairExp i by linarith [(repairExp_bounds i).1])
    (show repairExp i < 3 * repairExp i + 1/10000 by linarith [(repairExp_bounds i).1])
  filter_upwards [cut_level (by norm_num : (0:ℝ) ≤ 9/100) zero_lt_one
    (by norm_num : (9:ℝ)/100 * 1 < 54632/100000),
    upper_ready (by norm_num : (0:ℝ) ≤ 9/100) (by norm_num : (9:ℝ)/100 < 49/100),
    eventually_all.mpr hr] with N hcut hU hR η
  rw [div_one, Real.rpow_one] at hcut
  exact ⟨fun p hp => (Nat.cast_lt (α := ℝ)).mp ((band_mem.mp hp).2.2.2.2.trans_lt hcut),
    hU η, fun i => hR i η⟩

variable {η e : ℝ} {k N m : ℕ}

theorem residual_sum (hk : 1000 ≤ k) (hu : N ≤ 2^k) (hm : m ≠ 0) (i : Fin 4) :
    divisorSum (residual η i k N) m =
      ((badSets (WangS1.bad k) i (largeQ η N ∩ m.primeFactors)).card : ℝ) *
        divisorSum (repairUpper η i N) m := by
  rw [residual, divisorSum_convolution_of_coprime (f := repairMark η i k N)
    (g := repairUpper η i N) (fun _ _ => marked_repair_coprime hk hu) hm]
  exact congrArg (fun x : ℝ => x * divisorSum (repairUpper η i N) m)
    (sum_marked (Q := largeQ η N) (bad := WangS1.bad k) (i := i)
      (fun _ h => (band_info h).1) hm)

theorem mask_comparison (hk : 1000 ≤ k) (hu : N ≤ 2^k) (hN : 1 ≤ N)
    (hr : UpperReady η N) (hm : m ≠ 0) :
    divisorSum (largeLower η k N) m ≤ sieveSetIndicator (largeQ η N) m +
      ∑ i, divisorSum (residual η i k N) m := by
  let S := largeQ η N ∩ m.primeFactors
  have hS : S ⊆ largeQ η N := inter_subset_left
  have hEmpty : S = ∅ ↔ ∀ p ∈ largeQ η N, ¬p ∣ m := by
    constructor
    · intro he p hp hd
      have h : p ∈ S := mem_inter.mpr
        ⟨hp, Nat.mem_primeFactors.mpr ⟨(band_info hp).1,hd,hm⟩⟩
      rw [he] at h
      exact notMem_empty _ h
    · intro he
      exact eq_empty_iff_forall_notMem.mpr fun p hp =>
        he p (mem_inter.mp hp).1 (Nat.dvd_of_mem_primeFactors (mem_inter.mp hp).2)
  have hI : sieveSetIndicator (largeQ η N) m = if S = ∅ then 1 else 0 := by
    rw [sieveSetIndicator]
    exact if_congr hEmpty.symm rfl rfl
  have hzero (i : Fin 4) : 0 ≤ divisorSum (repairUpper η i N) m := by
    refine le_trans ?_ (hr.repair i m hm)
    unfold sieveSetIndicator
    split <;> norm_num
  have hd := lower_mask_data (fun _ hp => (band_info hp).1) hr.cut (WangS1.bad_odd k)
  rw [largeLower, good_on_divisors (Q := largeQ η N) (fun _ hp => band_info hp) hm, hI]
  simp_rw [residual_sum hk hu hm]
  apply hd.mask_sum_le hS (fun i => divisorSum (repairUpper η i N) m) hzero
  intro q _ hmin i s hs hb hq
  have hm' : ∀ p ∈ repairQ η i N, ¬p ∣ m := by
    intro p hp hpm
    have hpS : p ∈ S := mem_inter.mpr
      ⟨repairQ_sub hN i hp, Nat.mem_primeFactors.mpr ⟨(band_info hp).1,hpm,hm⟩⟩
    exact (repairPrime_lt hk hu (mem_badSets.mpr ⟨hs.trans hS,hb⟩) hp hq).not_ge (hmin _ hpS)
  have h := hr.repair i m hm
  rwa [sieveSetIndicator, ite_eq_left hm'] at h

theorem patched_pointwise (hk : 1000 ≤ k) (hu : N ≤ 2^k) (hN : 1 ≤ N)
    (hr : UpperReady η N) (hm : m ≠ 0) :
    divisorSum (patched η k N) m ≤ sieveSetIndicator (largeQ η N) m := by
  have he : divisorSum (patched η k N) m =
      divisorSum (largeLower η k N) m - ∑ i, divisorSum (residual η i k N) m := by
    unfold patched divisorSum
    simp only [sub_apply, arith_sum_apply, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := m.divisors) (t := Finset.univ)]
  rw [he, sub_le_iff_le_add]
  exact mask_comparison hk hu hN hr hm

theorem finalWeight_pointwise (hk : 1000 ≤ k) (hu : N ≤ 2^k) (hN : 1 ≤ N)
    (hη : η < 1/100000) (hr : UpperReady η N)
    {aL aU : ArithmeticFunction ℝ} (hs : SeedPair η e N aL aU) (hm : m ≠ 0) :
    divisorSum (finalWeight η k N aL aU) m ≤ if hasSurvived N m then 1 else 0 := by
  rw [finalWeight_eq]
  have h := presievedRosser_pointwise (band_disjoint η (9/100) N)
    _ _ _ _ hs.lower.prime hs.upper.prime (patched_prime hN) largeUpper_prime
    hm (hs.pointwise m hm) ⟨patched_pointwise hk hu hN hr hm, hr.large m hm⟩
  refine h.1.trans ?_
  rw [band_union hN (by linarith : η ≤ 9/100), sieveSetIndicator]
  split
  · rename_i hgood
    rw [ite_eq_left (primeSet_covers hgood)]
  · split <;> norm_num

end WangSieve

end
end
