import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.SieveBlocks

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/UpperDefs.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
Parameters of the upper linear sieve. The two disjoint sets of odd
primes omit divisors of the target even integer. The weights use
logtrusoul's Dyadic2kLitRiNarrowStripSieve.RI (Apache-2.0).
-/

noncomputable section
namespace FIGold
open Dyadic2k.RI

def upperA (H : ℕ) : ℕ := ⌊(H : ℝ) ^ (1 / 100000 : ℝ)⌋₊

def upperD (H : ℕ) : ℕ := ⌊(H : ℝ) ^ (5299 / 10000 : ℝ)⌋₊

def upperZ (H : ℕ) : ℕ := ⌈(H : ℝ) ^ (2649 / 10000 : ℝ)⌉₊

def upperP (η : ℝ) (H : ℕ) : Finset ℕ :=
  (oddPrimesUpTo ⌊(H : ℝ) ^ η⌋₊).filter (fun p => ¬p ∣ H)

def upperQ (η : ℝ) (H : ℕ) : Finset ℕ :=
  (largeRosserPrimes ⌊(H : ℝ) ^ η⌋₊ (upperZ H + 1)).filter (fun p => ¬p ∣ H)

def upperV (η : ℝ) (H : ℕ) : ℝ :=
  ∏ p ∈ upperP η H, (1 - 1 / ((p : ℝ) - 1))

def upperW (η : ℝ) (H : ℕ) (s : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  presievedUpper s (rosserArithmeticWeight (upperQ η H) (upperD H) true)

structure UpperBrun (η : ℝ) (H : ℕ) (s : ArithmeticFunction ℝ) : Prop where
  support : ∀ n, ¬ (Odd n ∧ n ≤ upperA H) → s n = 0
  bounded : ∀ n, |s n| ≤ 1
  prime : HasPrimeSupport (upperP η H) s
  pointwise : ∀ m, m ≠ 0 → sieveSetIndicator (upperP η H) m ≤ divisorSum s m
  mass : oddTotientMass (upperA H) s ≤ upperV η H * Real.exp (1 / 100000)
  le_mass : upperV η H ≤ oddTotientMass (upperA H) s

end FIGold

end
end

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/UpperWeights.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
Support and pointwise bounds for the upper weights.
Adapted from logtrusoul's Dyadic2kLitRiNarrowStripSieve.RI.RosserDesign
and VectorSieve (Apache-2.0).
-/

noncomputable section
namespace FIGold
open Dyadic2k.RI Filter Finset

variable {η : ℝ} {H : ℕ} {s : ArithmeticFunction ℝ}

theorem upper_disjoint (η : ℝ) (H : ℕ) : Disjoint (upperP η H) (upperQ η H) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  exact (mem_sdiff.mp (mem_filter.mp hq).1).2 (mem_filter.mp hp).1

theorem upperQ_info {p : ℕ} (hp : p ∈ upperQ η H) :
    p.Prime ∧ Odd p ∧ ¬p ∣ H ∧ (H : ℝ) ^ η ≤ p ∧ p ≤ upperZ H := by
  obtain ⟨hp, hn⟩ := mem_filter.mp hp
  obtain ⟨ha, hb⟩ := mem_sdiff.mp hp
  obtain ⟨hz, hpr, hod⟩ := mem_filter.mp ha
  refine ⟨hpr, hod, hn, ?_, by have := mem_range.mp hz; omega⟩
  apply le_of_not_gt
  intro hlt
  exact hb (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hlt.le)), hpr, hod⟩)

theorem upper_large_support (η : ℝ) (H : ℕ) :
    HasPrimeSupport (upperQ η H) (rosserArithmeticWeight (upperQ η H) (upperD H) true) :=
  fun _ hn => (rosserArithmeticWeight_support _ _ _ (fun _ hp =>
    ⟨(upperQ_info hp).1, (upperQ_info hp).2.1⟩) hn).2.2.2

theorem upper_large_level (η : ℝ) (H : ℕ) (n : ℕ) (hn : ¬ (Odd n ∧ n ≤ upperD H)) :
    rosserArithmeticWeight (upperQ η H) (upperD H) true n = 0 := by
  by_contra hne
  obtain ⟨_, ho, hl, _⟩ := rosserArithmeticWeight_support _ _ _ (fun _ hp =>
    ⟨(upperQ_info hp).1, (upperQ_info hp).2.1⟩) hne
  exact hn ⟨ho, hl.le⟩

private theorem upper_coprime {P : Finset ℕ} (hP : ∀ p ∈ P, ¬p ∣ H) {f : ArithmeticFunction ℝ}
    (h : HasPrimeSupport P f) {d : ℕ} (hd : f d ≠ 0) : Nat.Coprime H d := by
  apply Nat.coprime_of_dvd
  intro p hp hH hpd
  exact hP p (h d hd (Nat.mem_primeFactors.mpr ⟨hp, hpd, fun h0 => hd (by simp [h0])⟩)) hH

theorem upperW_coprime (h : UpperBrun η H s) {d : ℕ}
    (hd : upperW η H s d ≠ 0) : Nat.Coprime H d := by
  rw [upperW, presievedUpper, convolution_apply] at hd
  obtain ⟨a, ha, hne⟩ := exists_ne_zero_of_sum_ne_zero hd
  have h1 : Nat.Coprime H a :=
    upper_coprime (fun _ hp => (mem_filter.mp hp).2) h.prime (left_ne_zero_of_mul hne)
  have h2 : Nat.Coprime H (d / a) :=
    upper_coprime (fun _ hp => (mem_filter.mp hp).2) (upper_large_support η H)
      (right_ne_zero_of_mul hne)
  simpa only [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)] using h1.mul_right h2

theorem upperW_support (h : UpperBrun η H s) {T : ℕ} (hT : upperA H * upperD H ≤ T)
    {d : ℕ} (hd : upperW η H s d ≠ 0) : Odd d ∧ d ≤ T := by
  by_contra hn
  exact hd (oddSupport_convolution hT h.support (upper_large_level η H) d hn)

theorem upperW_abs (h : UpperBrun η H s) (n : ℕ) : |upperW η H s n| ≤ (n.divisors.card : ℝ) := by
  simpa only [Nat.zero_add, pow_one, upperW, presievedUpper] using
    convolution_abs_le_divisors_pow (f := s)
      (g := rosserArithmeticWeight (upperQ η H) (upperD H) true) (J := 0) (K := 0)
      (fun m => by simpa using h.bounded m)
      (fun m => by simpa using rosserArithmeticWeight_abs_le_one (upperQ η H) (upperD H) true m) n

private theorem upper_indicator_nonneg (P : Finset ℕ) (n : ℕ) :
    0 ≤ sieveSetIndicator P n := by
  unfold sieveSetIndicator
  split <;> norm_num

theorem upperW_pointwise (h : UpperBrun η H s) (hD : 1 < upperD H)
    (hlev : upperZ H < upperD H) {m : ℕ} (hm : m ≠ 0) :
    sieveSetIndicator (upperP η H) m * sieveSetIndicator (upperQ η H) m ≤
      divisorSum (upperW η H s) m := by
  have hpr (p : ℕ) (hp : p ∈ upperQ η H) := (upperQ_info hp).1
  have hlt (p : ℕ) (hp : p ∈ upperQ η H) : p < upperD H :=
    (upperQ_info hp).2.2.2.2.trans_lt hlev
  have hw := rosser_divisor_sum_sandwich _ _ hm hpr hlt hD
  rw [upperW, presievedUpper, divisorSum_convolution_of_coprime
    (fun _ _ => coprime_of_disjoint_prime_support (upper_disjoint η H) h.prime
      (upper_large_support η H)) hm]
  exact vector_sieve_upper (upper_indicator_nonneg _ _) (upper_indicator_nonneg _ _)
    (h.pointwise m hm) hw.2

theorem upperW_nonneg (h : UpperBrun η H s) (hD : 1 < upperD H)
    (hlev : upperZ H < upperD H) {m : ℕ} (hm : m ≠ 0) :
    0 ≤ divisorSum (upperW η H s) m :=
  (mul_nonneg (upper_indicator_nonneg _ _) (upper_indicator_nonneg _ _)).trans
    (upperW_pointwise h hD hlev hm)

private theorem upper_indicator_prime {m : ℕ} (hm : m.Prime) {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p < m) : sieveSetIndicator P m = 1 := by
  unfold sieveSetIndicator
  refine ite_eq_left ?_
  intro p hpp hdiv
  exact (hp p hpp).2.ne ((Nat.prime_dvd_prime_iff_eq (hp p hpp).1 hm).mp hdiv)

theorem upperW_prime (h : UpperBrun η H s) (hD : 1 < upperD H)
    (hlev : upperZ H < upperD H) (hz : ⌊(H : ℝ) ^ η⌋₊ ≤ upperZ H)
    {m : ℕ} (hm : m.Prime) (hmz : upperZ H < m) :
    1 ≤ divisorSum (upperW η H s) m := by
  have hp (p : ℕ) (h : p ∈ upperP η H) : p.Prime ∧ p < m := by
    obtain ⟨hp, hpr, _⟩ := mem_filter.mp (mem_filter.mp h).1
    exact ⟨hpr, (Nat.le_of_lt_succ (mem_range.mp hp)).trans_lt (hz.trans_lt hmz)⟩
  have hq (p : ℕ) (h : p ∈ upperQ η H) : p.Prime ∧ p < m :=
    ⟨(upperQ_info h).1, (upperQ_info h).2.2.2.2.trans_lt hmz⟩
  simpa only [upper_indicator_prime hm hp, upper_indicator_prime hm hq, one_mul] using
    upperW_pointwise h hD hlev hm.ne_zero

end FIGold

end
end

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/UpperCount.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
The upper weights are nonnegative after summation over divisors. Thus
proper prime powers on the progression only increase the bound.
-/

noncomputable section
namespace FIGold
open Filter Finset Dyadic2k.RI
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)

def goldPairs (H : ℕ) : Finset ℕ :=
  (Icc 2 H).filter (fun p => p.Prime ∧ (H - p).Prime)

private def centralPairs (H : ℕ) : Finset ℕ :=
  (goldPairs H).filter (fun p =>
    (H : ℝ) ^ (9999 / 10000 : ℝ) ≤ p ∧ upperZ H < H - p)

def upperSum (H : ℕ) (w : ArithmeticFunction ℝ) : ℝ :=
  ∑ n ∈ Ico 1 H with Odd n, vonMangoldt n * divisorSum w (H - n)

private theorem central_cover (H : ℕ) :
    goldPairs H ⊆ centralPairs H ∪ range ⌈(H : ℝ) ^ (9999 / 10000 : ℝ)⌉₊ ∪
      (range (upperZ H + 1)).image (fun m => H - m) := by
  intro n hn
  have hnH := (mem_Icc.mp (mem_filter.mp hn).1).2
  by_cases hp : (H : ℝ) ^ (9999 / 10000 : ℝ) ≤ n
  · by_cases hq : upperZ H < H - n
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hn, hp, hq⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨H - n, mem_range.mpr (by omega), by omega⟩)
  · exact mem_union_left _ (mem_union_right _ (mem_range.mpr (Nat.lt_ceil.mpr (not_le.mp hp))))

private theorem small_pairs (H : ℕ) (hH : 1 ≤ H) :
    ((goldPairs H).card : ℝ) ≤ ((centralPairs H).card : ℝ) +
      5 * (H : ℝ) ^ (9999 / 10000 : ℝ) := by
  have h := (card_le_card (central_cover H)).trans (card_union_le _ _)
  have hi := h.trans (Nat.add_le_add (card_union_le _ _) card_image_le)
  rw [card_range, card_range] at hi
  have h1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hu := Nat.ceil_lt_add_one (by positivity : 0 ≤ (H : ℝ) ^ (9999/10000:ℝ))
  have hz := Nat.ceil_lt_add_one (by positivity : 0 ≤ (H : ℝ) ^ (2649/10000:ℝ))
  have hpow := Real.rpow_le_rpow_of_exponent_le h1
    (by norm_num : (2649/10000:ℝ) ≤ 9999/10000)
  have hpow1 := Real.one_le_rpow h1 (by norm_num : (0:ℝ) ≤ 9999/10000)
  have ht := Nat.cast_le (α := ℝ) |>.mpr hi
  push_cast at ht
  unfold upperZ at ht
  linarith only [ht, hu, hz, hpow, hpow1]

theorem goldPairs_log_le {η : ℝ} {H : ℕ} {s : ArithmeticFunction ℝ}
    (h : UpperBrun η H s) (hH : 1 ≤ H) (hbig : (2 : ℝ) < (H : ℝ) ^ (9999 / 10000 : ℝ))
    (hD : 1 < upperD H)
    (hlev : upperZ H < upperD H) (hz : ⌊(H : ℝ) ^ η⌋₊ ≤ upperZ H) :
    ((goldPairs H).card : ℝ) * (9999 / 10000 * Real.log H) ≤
      upperSum H (upperW η H s) + 5 * (H : ℝ) ^ (9999 / 10000 : ℝ) * (9999 / 10000 * Real.log H) := by
  have hlog := Real.log_natCast_nonneg H
  refine le_trans (mul_le_mul_of_nonneg_right (small_pairs H hH) (by positivity)) ?_
  rw [add_mul]
  apply add_le_add_left
  have hsub : centralPairs H ⊆ (Ico 1 H).filter Odd := by
    intro n hn
    obtain ⟨hn, hp, hq⟩ := mem_filter.mp hn
    have h2 : 2 < n := by exact_mod_cast hbig.trans_le hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩,
      (mem_filter.mp hn).2.1.odd_of_ne_two h2.ne'⟩
  rw [← nsmul_eq_mul, ← sum_const]
  refine le_trans (b := ∑ n ∈ centralPairs H, vonMangoldt n * divisorSum (upperW η H s) (H - n))
    (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg hsub ?_)
  · intro n hn
    obtain ⟨hn, hp, hq⟩ := mem_filter.mp hn
    obtain ⟨hnp, hnq⟩ := (mem_filter.mp hn).2
    have hH0 : (0 : ℝ) < H := by exact_mod_cast (show 0 < H from hH)
    have h₁ := Real.log_le_log (Real.rpow_pos_of_pos hH0 _) hp
    rw [Real.log_rpow hH0, ← vonMangoldt_apply_prime hnp] at h₁
    exact h₁.trans (le_mul_of_one_le_right vonMangoldt_nonneg (upperW_prime h hD hlev hz hnq hq))
  · intro n hn _
    exact mul_nonneg vonMangoldt_nonneg (upperW_nonneg h hD hlev
      (Nat.sub_pos_of_lt (mem_Ico.mp (mem_filter.mp hn).1).2).ne')

private theorem upper_divisorSum {H T : ℕ} (w : ArithmeticFunction ℝ)
    (hsupp : ∀ d, w d ≠ 0 → Odd d ∧ d ≤ T) {n : ℕ} (hn : n < H) :
    divisorSum w (H - n) = ∑ d ∈ oddModuli T with n % d = H % d, w d := by
  have hiff (d : ℕ) : d ∣ H - n ↔ n % d = H % d := (Nat.modEq_iff_dvd' hn.le).symm
  apply sum_congr_of_eq_on_inter
  · intro d hd hnot
    by_contra hne
    obtain ⟨ho, hl⟩ := hsupp d hne
    have hd0 := Nat.pos_of_mem_divisors hd
    exact hnot (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hd0, hl⟩, ho⟩,
      (hiff d).mp (Nat.dvd_of_mem_divisors hd)⟩)
  · intro d hd hnot
    exact False.elim (hnot (Nat.mem_divisors.mpr ⟨(hiff d).mpr (mem_filter.mp hd).2, by omega⟩))
  · exact fun _ _ _ => rfl

theorem upper_expansion (H T : ℕ) (w : ArithmeticFunction ℝ)
    (hsupp : ∀ d, w d ≠ 0 → Odd d ∧ d ≤ T) :
    upperSum H w = (H : ℝ) * oddTotientMass T w +
      (∑ d ∈ oddModuli T, w d *
        ((∑ n ∈ Ico 1 H with Odd n ∧ n % d = H % d, vonMangoldt n) - (H : ℝ) / d.totient)) := by
  calc
    _ = ∑ n ∈ Ico 1 H with Odd n, ∑ d ∈ oddModuli T,
          w d * (if n % d = H % d then vonMangoldt n else 0) := by
      apply sum_congr rfl
      intro n hn
      rw [upper_divisorSum w hsupp (mem_Ico.mp (mem_filter.mp hn).1).2, mul_comm, sum_filter, sum_mul]
      apply sum_congr rfl
      intro d _
      split <;> simp
    _ = ∑ d ∈ oddModuli T, w d *
          (∑ n ∈ Ico 1 H with Odd n ∧ n % d = H % d, vonMangoldt n) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [← mul_sum, ← sum_filter, filter_filter]
    _ = _ := by
      unfold oddTotientMass
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro d _
      ring

end FIGold

end
end

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/UpperBlock.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
The upper weight is supported inside the fixed dyadic interval of
moduli. The expansion can therefore be evaluated using exactly the
two progression estimates, even though the target itself need not
be a power of two.
-/

noncomputable section
namespace FIGold
open Filter Finset
open Dyadic2k.RI (dyadicFloorPower oddModuli oddTotientMass)
open Goldbach.Dyadic2k.HighModulus

def upperT (k : ℕ) : ℕ := dyadicFloorPower (14 / 25) k

theorem upper_clog_tendsto : Tendsto (Nat.clog 2) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_gt_atTop (2 ^ n)] with H hH
  exact ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hH).le

theorem upper_clog_bounds {H : ℕ} (hH : 1 < H) :
    2 ^ Nat.clog 2 H ≤ 2 * H ∧ H ≤ 2 ^ Nat.clog 2 H := by
  have hpos := Nat.clog_pos (by decide : 1 < 2) hH
  have hlt := Nat.pow_pred_clog_lt_self 2 hH
  refine ⟨?_, Nat.le_pow_clog (by decide) _⟩
  calc
    _ = 2 ^ (Nat.clog 2 H - 1 + 1) := by rw [Nat.sub_add_cancel hpos]
    _ = 2 * 2 ^ (Nat.clog 2 H - 1) := pow_succ' _ _
    _ ≤ _ := Nat.mul_le_mul_left 2 hlt.le

theorem upper_scale_le {H k : ℕ} (hH : 1 < H) (h1 : 2 ^ k ≤ 2 * H) (h2 : H ≤ 2 ^ k) :
    scale k ≤ 2 * ((H : ℝ) / Real.log H) := by
  have hH1 : (1 : ℝ) < H := by exact_mod_cast hH
  have hH0 := zero_lt_one.trans hH1
  have h := Real.log_le_log hH0 (by exact_mod_cast h2 : (H : ℝ) ≤ ((2 ^ k : ℕ) : ℝ))
  rw [← mul_div_assoc]
  exact (div_le_div_of_nonneg_right (by exact_mod_cast h1) ((Real.log_pos hH1).le.trans h)).trans
    (div_le_div_of_nonneg_left (by positivity) (Real.log_pos hH1) h)

theorem upper_level {H k : ℕ} (hH : 1 ≤ H) (h2 : H ≤ 2 ^ k) :
    upperA H * upperD H ≤ upperT k := by
  have h₁ : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h₀ := zero_lt_one.trans_le h₁
  apply (Nat.le_floor_iff (by positivity)).mpr
  rw [Nat.cast_mul]
  calc
    _ ≤ (H : ℝ) ^ (1 / 100000 : ℝ) * (H : ℝ) ^ (5299 / 10000 : ℝ) :=
      mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
        (by positivity) (by positivity)
    _ ≤ (H : ℝ) ^ (14 / 25 : ℝ) := by
      rw [← Real.rpow_add h₀]
      exact Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num)
    _ ≤ _ := Real.rpow_le_rpow h₀.le (by exact_mod_cast h2) (by norm_num)

theorem upperZ_lt_D : ∀ᶠ H : ℕ in atTop, upperZ H < upperD H := by
  have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5299/10000 - 2649/10000)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_ge_atTop 3, eventually_ge_atTop 1] with H hpow hH
  have h₁ : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h₀ := zero_lt_one.trans_le h₁
  have hz : (upperZ H : ℝ) < (H : ℝ) ^ (2649/10000 : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hp := Real.one_le_rpow h₁ (by norm_num : (0 : ℝ) ≤ 2649/10000)
  apply Nat.le_floor
  rw [Nat.cast_succ]
  calc
    _ ≤ 3 * (H : ℝ) ^ (2649/10000 : ℝ) := by linarith
    _ ≤ (H : ℝ) ^ (5299/10000 - 2649/10000 : ℝ) * (H : ℝ) ^ (2649/10000 : ℝ) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = _ := by rw [← Real.rpow_add h₀, sub_add_cancel]

theorem upperZ_small {η : ℝ} (hη : η < 1 / 100000) {H : ℕ} (hH : 1 ≤ H) :
    ⌊(H : ℝ) ^ η⌋₊ ≤ upperZ H := by
  have h₁ : (1 : ℝ) ≤ H := by exact_mod_cast hH
  exact Nat.floor_le_of_le ((Real.rpow_le_rpow_of_exponent_le h₁
    (show η ≤ 2649 / 10000 by linarith)).trans (Nat.le_ceil _))

theorem upperW_bound {η : ℝ} {H : ℕ} {s : ArithmeticFunction ℝ} (hs : UpperBrun η H s)
    {J : ℕ} (hJ : 1 ≤ J) (n : ℕ) : |upperW η H s n| ≤ (J + 1 : ℝ) * (n.divisors.card : ℝ) ^ J := by
  by_cases hn : n = 0
  · rw [hn]
    simp [show J ≠ 0 by omega]
  have hcard : (1 : ℝ) ≤ n.divisors.card := by
    exact_mod_cast card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩
  exact (upperW_abs hs n).trans ((le_self_pow₀ hcard (show J ≠ 0 by omega)).trans
    (le_mul_of_one_le_left (by positivity) (by simp)))

private theorem upper_split_error (k H : ℕ) (w : ArithmeticFunction ℝ)
    (hc : ∀ d, w d ≠ 0 → Nat.Coprime H d) :
    weightedError (oddModuli (upperT k)) w (progressionError H) =
      weightedError (smallMods k H) w (progressionError H) +
      weightedError (largeMods k H) w (progressionError H) := by
  have hlow : lowCutoff k ≤ upperT k := by
    apply Nat.floor_mono
    apply Real.rpow_le_rpow_of_exponent_le _ (by norm_num)
    exact_mod_cast (show 1 ≤ (2 : ℕ) ^ k from one_le_pow₀ (by decide))
  have hh (d : ℕ) : d ∈ largeMods k H ↔
      (lowCutoff k < d ∧ d ≤ upperT k) ∧ Odd d ∧ Nat.Coprime H d := by
    simp only [largeMods, highModuli, oddInterval, lowCutoff, upperT, dyadicFloorPower,
      mem_filter, mem_Ioc, and_assoc]
  have hl (d : ℕ) : d ∈ smallMods k H ↔
      (0 < d ∧ d ≤ lowCutoff k) ∧ Odd d ∧ Nat.Coprime H d := by
    simp only [smallMods, mem_filter, mem_Ioc, and_assoc]
  have hdis : Disjoint (smallMods k H) (largeMods k H) := by
    exact disjoint_left.mpr (fun d hd hd' => (not_lt_of_ge ((hl d).mp hd).1.2) ((hh d).mp hd').1.1)
  have hun (d : ℕ) : d ∈ smallMods k H ∪ largeMods k H ↔
      d ∈ oddModuli (upperT k) ∧ Nat.Coprime H d := by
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

theorem upper_progression_identity {η : ℝ} {H k : ℕ} {s : ArithmeticFunction ℝ}
    (hs : UpperBrun η H s) (hH : 1 ≤ H) (h2 : H ≤ 2 ^ k) :
    upperSum H (upperW η H s) =
      (H : ℝ) * oddTotientMass (upperT k) (upperW η H s) +
        (weightedError (smallMods k H) (upperW η H s) (progressionError H) +
        weightedError (largeMods k H) (upperW η H s) (progressionError H)) := by
  rw [← upper_split_error k H _ (fun _ hd => upperW_coprime hs hd)]
  exact upper_expansion H _ _ (fun _ hd => upperW_support hs (upper_level hH h2) hd)

end FIGold

end
end

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/UpperBrun.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
A Brun sieve restricted to any subset of the odd primes up to a cutoff.
Adapted from logtrusoul's Dyadic2kLitRiNarrowStripSieve.RI.SmallPrimeSieve
and AuxiliaryCutoff (Apache-2.0).
-/

noncomputable section
namespace FIGold
open Dyadic2k.RI Filter Finset

private theorem upper_density_bounds {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    0 ≤ 1 / ((p : ℝ) - 1) ∧ 1 / ((p : ℝ) - 1) ≤ 1 / 2 := by
  have hp3 : (3 : ℕ) ≤ p := by
    by_contra! hlt
    have heq : p = 2 := by have h := hp.two_le; omega
    exact (by decide : ¬ Odd (2 : ℕ)) (heq ▸ hodd)
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hpos : 0 < (p : ℝ) - 1 := by linarith
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

private theorem upper_brun_weights (e : ℝ) (he : 0 < e) :
    ∃ M : ℕ, 0 < M ∧ ∀ (z U : ℕ), 2 ≤ z → z ^ M ≤ U →
      ∀ S : Finset ℕ, S ⊆ oddPrimesUpTo z →
      ∃ lower upper : ArithmeticFunction ℝ,
        (∀ n, ¬ (Odd n ∧ n ≤ U) → lower n = 0 ∧ upper n = 0) ∧
        (∀ n, |lower n| ≤ 1 ∧ |upper n| ≤ 1) ∧
        (∀ n p, p ∈ n.primeFactors → p ∉ S → lower n = 0 ∧ upper n = 0) ∧
        (∀ m, m ≠ 0 → divisorSum lower m ≤ sieveSetIndicator S m ∧
          sieveSetIndicator S m ≤ divisorSum upper m) ∧
        let V := ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))
        V * (1 - e * Real.exp e) ≤ oddTotientMass U lower ∧
          oddTotientMass U upper ≤ V * Real.exp e ∧ V ≤ oddTotientMass U upper ∧
          oddTotientMass U lower ≤ oddTotientMass U upper := by
  classical
  obtain ⟨C, hC, hDensity⟩ := primePresieveBlock_uniform_density
  obtain ⟨L, hL⟩ := brun_tail_arbitrarily_small C e hC he
  refine ⟨8 * (L + 1), by omega, ?_⟩
  intro z U hz hzU S hS
  let P := fun j => primePresieveBlock z j ∩ S
  have hsub (j) : P j ⊆ primePresieveBlock z j := inter_subset_left
  let r : Fin (FareyBrun.blockCount z) → ℕ := fun j => L + j.val
  let B : Fin (FareyBrun.blockCount z) → ℝ := fun j => FareyBrun.edge z j.val
  have hz1 : 1 ≤ z := by omega
  have hpr (j : Fin (FareyBrun.blockCount z)) (p : ℕ) (hp : p ∈ P j) : p.Prime ∧ Odd p :=
    (mem_filter.mp (mem_filter.mp (hsub j hp)).1).2
  have hd : Pairwise fun i j => Disjoint (P i) (P j) :=
    fun i j hij => (primePresieveBlock_disjoint hz1 hij).mono (hsub i) (hsub j)
  have hcover : univ.biUnion P = S := by
    ext p
    constructor
    · intro hp
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp hp
      exact (mem_inter.mp hj).2
    · intro hp
      have hpz := hS hp
      rw [← primePresieveBlock_cover hz] at hpz
      obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp hpz
      exact mem_biUnion.mpr ⟨j, hj, mem_inter.mpr ⟨hpj, hp⟩⟩
  have hDensityS (j) : (∑ p ∈ P j, 1 / ((p : ℝ) - 1)) ≤ C := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (hsub j) ?_) (hDensity z hz j)
    intro p hp _
    have hpp := (mem_filter.mp (mem_filter.mp hp).1).2.1
    exact (upper_density_bounds hpp (mem_filter.mp (mem_filter.mp hp).1).2.2).1
  have hB (j : Fin (FareyBrun.blockCount z)) : 1 ≤ B j := Real.one_le_exp_iff.mpr
    (div_nonneg (Real.log_natCast_nonneg z) (by positivity))
  have hBp (j : Fin (FareyBrun.blockCount z)) (p : ℕ) (hp : p ∈ P j) : (p : ℝ) ≤ B j :=
    (mem_filter.mp (hsub j hp)).2.2
  have hbudget : (∏ j, B j ^ (2 * r j + 1)) ≤ (U : ℝ) := by
    calc
      _ ≤ (z : ℝ) ^ (8 * ((L : ℝ) + 1)) :=
        brun_geometric_budget z (by exact_mod_cast hz1) L (FareyBrun.blockCount z)
      _ = ((z ^ (8 * (L + 1)) : ℕ) : ℝ) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast]
        push_cast
        rfl
      _ ≤ _ := by exact_mod_cast hzU
  have hTail := hL _ P (fun p => 1 / ((p : ℝ) - 1))
    (fun j p hp => upper_density_bounds (hpr j p hp).1 (hpr j p hp).2) hDensityS
  refine ⟨brunLowerWeight P r, brunUpperWeight P r,
    brunWeights_supported P r hpr hd U B hB hBp hbudget, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨brunLowerWeight_abs_le_one P r (fun j p hp => (hpr j p hp).1) hd n,
      brunBlockWeight_abs_le_one P _ (fun j p hp => (hpr j p hp).1) hd n⟩
  · intro n p hp hnot
    exact brunWeights_primeSupport P r (fun j p hp => (hpr j p hp).1) hp (fun h => hnot (hcover ▸ h))
  · intro m hm
    have h := brunWeights_pointwise P r (fun j p hp => (hpr j p hp).1) hm
    have hI : (∀ j p, p ∈ P j → ¬ p ∣ m) ↔ ∀ p ∈ S, ¬ p ∣ m := by
      constructor
      · intro h p hp
        obtain ⟨j, _, hpj⟩ := mem_biUnion.mp (hcover.symm ▸ hp)
        exact h j p hpj
      · intro h j p hp
        exact h p (hcover ▸ mem_biUnion.mpr ⟨j, mem_univ _, hp⟩)
    unfold sieveSetIndicator
    split at h
    · rename_i hzero
      rw [ite_eq_left (hI.mp hzero)]
      exact h
    · rename_i hzero
      rw [ite_eq_right (fun x => hzero (hI.mpr x))]
      exact h
  · have h := brunWeights_totient_bounds P r hpr hd U B hB hBp hbudget e hTail
    have heq : (∏ j, ∏ p ∈ P j, (1 - 1 / ((p : ℝ) - 1))) =
        ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1)) := by
      rw [← prod_biUnion (fun i _ j _ hne => hd hne), hcover]
    simpa only [heq] using h


theorem upper_floor_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun H : ℕ => ⌊(H : ℝ) ^ a⌋₊) atTop atTop := by
  have hpow := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_atTop.2 (fun n => ?_)
  filter_upwards [hpow.eventually_ge_atTop (n : ℝ)] with H hH
  exact (Nat.le_floor_iff (by positivity)).mpr hH

theorem exists_upper_brun :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 100000 ∧
      ∀ᶠ H : ℕ in atTop, ∃ s, UpperBrun η H s := by
  obtain ⟨M, hM, hSmall⟩ := upper_brun_weights (1 / 100000) (by norm_num)
  let η := (1 / 200000) / (M : ℝ)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hη : 0 < η := div_pos (by norm_num) hM0
  have heta : η < 1 / 100000 :=
    (div_le_self (by norm_num : (0 : ℝ) ≤ 1 / 200000) hM1).trans_lt (by norm_num)
  refine ⟨η, hη, heta, ?_⟩
  filter_upwards [(upper_floor_tendsto hη).eventually_ge_atTop (2 : ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 : ℝ)] with H hz hH
  have hpow : ⌊(H : ℝ) ^ η⌋₊ ^ M ≤ upperA H := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    rw [Nat.cast_pow]
    calc
      _ ≤ ((H : ℝ) ^ η) ^ M := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) _
      _ = (H : ℝ) ^ (1 / 200000 : ℝ) := by
        rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (H : ℝ))]
        dsimp [η]
        rw [div_mul_cancel₀ _ hM0.ne']
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hH (by norm_num)
  have hsub : upperP η H ⊆ oddPrimesUpTo ⌊(H : ℝ) ^ η⌋₊ := filter_subset _ _
  obtain ⟨_, g, hs, hb, hpr, hp, _, hu, hv, _⟩ := hSmall _ _ hz hpow _ hsub
  refine ⟨g, fun n hn => (hs n hn).2, fun n => (hb n).2, ?_, fun m hm => (hp m hm).2, hu, hv⟩
  intro n hn p hpn
  by_contra hnot
  exact hn (hpr n p hpn hnot).2

end FIGold

end
end

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/UpperSing.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
Prime divisors above the logarithmic cutoff have a uniformly vanishing
effect on the truncated singular product.
-/

noncomputable section
namespace FIGold
open Filter Finset
open scoped Topology

private theorem upper_prime_count {H : ℕ} (hH : 0 < H) {t : ℝ} (ht : 0 < t)
    {S : Finset ℕ} (hs : S ⊆ H.primeFactors) (hp : ∀ p ∈ S, t ≤ (p : ℝ)) :
    (S.card : ℝ) * Real.log t ≤ Real.log H := by
  have h0 (p : ℕ) (h : p ∈ S) : (0 : ℝ) < p := ht.trans_le (hp p h)
  have hnat : ∏ p ∈ S, p ≤ H := by
    refine le_trans ?_ (Nat.le_of_dvd hH (Nat.prod_primeFactors_dvd H))
    exact prod_le_prod_of_subset_of_one_le hs (fun p h _ => (Nat.prime_of_mem_primeFactors h).pos)
  calc
    _ = ∑ _ ∈ S, Real.log t := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ S, Real.log p := sum_le_sum (fun p h => Real.log_le_log ht (hp p h))
    _ = Real.log (∏ p ∈ S, (p : ℝ)) := (Real.log_prod (fun p h => (h0 p h).ne')).symm
    _ ≤ _ := Real.log_le_log (prod_pos h0) (by rw [← Nat.cast_prod]; exact_mod_cast hnat)

theorem upper_large_divisor_product {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ H.primeFactors →
      (∀ p ∈ S, max 3 ⌊Real.log (H : ℝ)⌋₊ < p) →
      ∏ p ∈ S, (((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ 1 + δ := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim : Tendsto (fun H : ℕ => 2 / Real.log (Real.log (H : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp ht)
  have he := hlim.rexp.eventually_le_const (by simpa using hδ : Real.exp 0 < 1 + δ)
  filter_upwards [he, ht.eventually_ge_atTop 4, eventually_gt_atTop 0] with H hlimit hlog hH
  intro S hs hp
  let t := Real.log (H : ℝ)
  have ht4 : 4 ≤ t := hlog
  have ht0 : 0 < t := by linarith
  have hlt : 0 < Real.log t := Real.log_pos (by linarith)
  have htp (p : ℕ) (h : p ∈ S) : t ≤ (p : ℝ) :=
    (Nat.lt_of_floor_lt ((le_max_right _ _).trans_lt (hp p h))).le
  have hcard : (S.card : ℝ) * Real.log t ≤ t := upper_prime_count hH ht0 hs htp
  calc
    _ ≤ ∏ _ ∈ S, Real.exp (2 / t) := by
      apply Finset.prod_le_prod₀
      · intro p h
        have h' := htp p h
        exact div_nonneg (by linarith) (by linarith)
      · intro p h
        have h' := htp p h
        refine le_trans ?_ (Real.add_one_le_exp (2 / t))
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < p - 2)]
        field_simp
        nlinarith
    _ = Real.exp ((S.card : ℝ) * (2 / t)) := by rw [prod_const, Real.exp_nat_mul]
    _ ≤ Real.exp (2 / Real.log t) := by
      apply Real.exp_le_exp.mpr
      rw [← mul_div_assoc, div_le_div_iff₀ ht0 hlt]
      linarith only [hcard]
    _ ≤ _ := hlimit

end FIGold

/-!
The singular product at the logarithmic cutoff. We use the twin
prime factors and the Mertens product from logtrusoul's
Dyadic2kLitP3starUpperSieveGrh.Proof1 and
Dyadic2kLitRiNarrowStripSieve.RI.FullDensity (Apache-2.0).
-/

noncomputable section
namespace FIGold
open Filter Finset Dyadic2k.RI
open Dyadic2k.P3star (twinFactor twinDefect twinFactor_pos twinFactor_le_one)
open GoldbachReflectedMertens (oddPrimeProduct)

def singCut (H : ℕ) := max 3 ⌊Real.log (H : ℝ)⌋₊

private def twinPart (P : ℕ) := ∏ p ∈ range (P + 1), twinFactor p

private def corrPrimes (H Z : ℕ) := (oddPrimesUpTo Z).filter (fun p => p ∣ H)

private def corrPart (H Z : ℕ) :=
  ∏ p ∈ corrPrimes H Z, (((p : ℝ) - 1) / ((p : ℝ) - 2))

private theorem twinPart_mono {P Z : ℕ} (hp : P ≤ Z) : twinPart Z ≤ twinPart P :=
  prod_le_prod_of_subset_of_le_one₀ (range_mono (Nat.succ_le_succ hp))
    (fun p _ => (twinFactor_pos p).le) (fun p _ _ => twinFactor_le_one p)

private theorem twinPart_lower_aux (P : ℕ) (hP : 2 ≤ P) :
    (P : ℝ) / (2 * (P - 1 : ℝ)) ≤ twinPart P := by
  induction P, hP using Nat.le_induction with
  | base => norm_num [twinPart, prod_range_succ, twinFactor, twinDefect]
  | succ n hn ih =>
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : 0 < (n : ℝ) := by linarith
    have hn1 : 0 < (n : ℝ) - 1 := by linarith
    have hp0 : 0 ≤ (1 : ℝ) - 1 / (n : ℝ)^2 :=
      sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by nlinarith))
    have hp : (1 : ℝ) - 1 / (n : ℝ)^2 ≤ twinFactor (n + 1) := by
      unfold twinFactor twinDefect
      split
      · simp
      · exact sub_le_sub_left (by positivity) _
    have heq : twinPart (n + 1) = twinPart n * twinFactor (n + 1) :=
      prod_range_succ _ _
    rw [heq]
    calc
      _ = (n : ℝ) / (2 * (n - 1 : ℝ)) * (1 - 1 / (n : ℝ)^2) := by
        push_cast
        rw [add_sub_cancel_right]
        field_simp
        ring
      _ ≤ _ := mul_le_mul ih hp hp0 ((by positivity : 0 ≤ (n : ℝ) / (2 * (n - 1 : ℝ))).trans ih)

private theorem twinPart_lower (P : ℕ) : (1 / 2 : ℝ) ≤ twinPart P := by
  by_cases hp : 2 ≤ P
  · have h : (2 : ℝ) ≤ P := by exact_mod_cast hp
    exact le_trans ((le_div_iff₀ (by linarith : 0 < 2 * (P - 1 : ℝ))).mpr
      (by linarith)) (twinPart_lower_aux P hp)
  · have h : twinPart 2 = 1 := by norm_num [twinPart, prod_range_succ, twinFactor, twinDefect]
    exact le_trans (by rw [h]; norm_num) (twinPart_mono (not_le.mp hp).le)

private theorem oddPrime_above_two {p Z : ℕ} (hp : p ∈ oddPrimesUpTo Z) : 2 < p := by
  obtain ⟨_, hp, ho⟩ := mem_filter.mp hp
  have h2 := hp.two_le
  rw [Nat.odd_iff] at ho
  omega

private theorem corrPart_one (H P : ℕ) : 1 ≤ corrPart H P := by
  apply one_le_prod₀
  intro p hp
  have h : (2 : ℝ) < p := by exact_mod_cast oddPrime_above_two (mem_filter.mp hp).1
  exact (one_le_div (by linarith)).mpr (by linarith)

private theorem sing_eq (H : ℕ) :
    sing H = 2 * twinPart (singCut H) * corrPart H (singCut H) := by
  have hc : (Icc 3 (singCut H)).filter (fun p => p.Prime ∧ p ∣ H) = corrPrimes H (singCut H) := by
    ext p
    constructor
    · intro hp
      obtain ⟨ha, hpr, hd⟩ := mem_filter.mp hp
      obtain ⟨hl, hh⟩ := mem_Icc.mp ha
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), hpr,
        hpr.odd_of_ne_two (by omega)⟩, hd⟩
    · intro hp
      obtain ⟨hp, hd⟩ := mem_filter.mp hp
      have hlo := oddPrime_above_two hp
      obtain ⟨ha, hpr, _⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo, Nat.le_of_lt_succ (mem_range.mp ha)⟩, hpr, hd⟩
  have ht : (Icc 3 (singCut H)).filter Nat.Prime =
      (range (singCut H + 1)).filter (fun p => p.Prime ∧ 2 < p) := by
    ext p
    simp only [mem_filter, mem_Icc, mem_range]
    constructor
    · rintro ⟨⟨hl, hh⟩, hp⟩
      exact ⟨by omega, hp, hl⟩
    · rintro ⟨hh, hp, hl⟩
      exact ⟨⟨hl, by omega⟩, hp⟩
  change 2 * (∏ p ∈ (Icc 3 (singCut H)).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
    (∏ p ∈ (Icc 3 (singCut H)).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ H),
      (((p : ℝ) - 1) / ((p : ℝ) - 2))) = _
  rw [hc, ht, prod_filter]
  unfold twinPart corrPart
  congr 2
  refine prod_congr rfl fun p _ => ?_
  by_cases h : p.Prime ∧ 2 < p <;> simp [twinFactor, twinDefect, h]

theorem sing_one (H : ℕ) : 1 ≤ sing H := by
  rw [sing_eq]
  have h := twinPart_lower (singCut H)
  exact one_le_mul_of_one_le_of_one_le (by linarith) (corrPart_one H _)

private theorem corr_split {H P Z : ℕ} (hp : P ≤ Z) :
    corrPart H Z = corrPart H P *
      ∏ p ∈ corrPrimes H Z \ corrPrimes H P, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  have hs : corrPrimes H P ⊆ corrPrimes H Z := by
    intro p h
    obtain ⟨h, hd⟩ := mem_filter.mp h
    obtain ⟨ha, hb⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨range_mono (Nat.succ_le_succ hp) ha, hb⟩, hd⟩
  rw [mul_comm, corrPart, corrPart, prod_sdiff hs]

private theorem corr_eventual :
    ∀ᶠ H : ℕ in atTop, ∀ Z : ℕ, singCut H ≤ Z →
      corrPart H Z ≤ corrPart H (singCut H) * (1 + 1 / 100000) := by
  filter_upwards [upper_large_divisor_product (by norm_num : (0 : ℝ) < 1 / 100000),
    eventually_gt_atTop 0] with H he hH
  intro Z hz
  rw [corr_split hz]
  refine mul_le_mul_of_nonneg_left (he _ ?_ ?_) (zero_le_one.trans (corrPart_one _ _))
  · intro p hp
    obtain ⟨hp, hd⟩ := mem_filter.mp (mem_sdiff.mp hp).1
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2.1, hd, hH.ne'⟩
  · intro p hp
    obtain ⟨hp, hnot⟩ := mem_sdiff.mp hp
    obtain ⟨hp, hd⟩ := mem_filter.mp hp
    obtain ⟨_, hpr⟩ := mem_filter.mp hp
    by_contra! hle
    exact hnot (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), hpr⟩, hd⟩)

private theorem corr_product (H Z : ℕ) :
    rosserDensityProduct ((oddPrimesUpTo Z).filter (fun p => ¬p ∣ H)) =
      goldbachEulerProduct Z * corrPart H Z := by
  unfold rosserDensityProduct goldbachEulerProduct corrPart corrPrimes
  rw [← prod_filter_mul_prod_filter_not (oddPrimesUpTo Z) (fun p => p ∣ H)
    (fun p => 1 - 1 / ((p : ℝ) - 1)), mul_right_comm, ← prod_mul_distrib]
  have he : (∏ p ∈ (oddPrimesUpTo Z).filter (fun p => p ∣ H),
      (1 - 1 / ((p : ℝ) - 1)) * (((p : ℝ) - 1) / ((p : ℝ) - 2))) = 1 := by
    apply prod_eq_one
    intro p hp
    have h : (2 : ℝ) < p := by exact_mod_cast oddPrime_above_two (mem_filter.mp hp).1
    field_simp [(by linarith : (p : ℝ) - 1 ≠ 0), (by linarith : (p : ℝ) - 2 ≠ 0)]
    ring
  rw [he, one_mul]

theorem upper_odd_product_nonneg (Z : ℕ) : 0 ≤ oddPrimeProduct Z := by
  apply prod_nonneg
  intro p hp
  have h := (mem_filter.mp (mem_erase.mp hp).2).2.one_lt
  have h' : (1 : ℝ) < p := by exact_mod_cast h
  exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr h'.le)

theorem upper_density_product :
    ∀ᶠ H : ℕ in atTop, ∀ Z : ℕ, singCut H ≤ Z →
      rosserDensityProduct ((oddPrimesUpTo Z).filter (fun p => ¬p ∣ H)) ≤
        oddPrimeProduct Z * sing H / 2 * (1 + 1 / 100000) := by
  filter_upwards [corr_eventual] with H hc
  intro Z hz
  rw [corr_product, goldbachEulerProduct_factorization, sing_eq]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (twinPart_mono hz)
    (upper_odd_product_nonneg Z)) (hc Z hz) (zero_le_one.trans (corrPart_one _ _))
    (mul_nonneg (upper_odd_product_nonneg _) ((by norm_num : (0 : ℝ) ≤ 1/2).trans
      (twinPart_lower _)))) ?_
  exact le_of_eq (by ring)

end FIGold
end

end
end
