import Mathlib

open scoped BigOperators
open Finset

namespace Dyadic2k.RI

noncomputable section
open Classical

def divisorSum (f : ℕ → ℝ) (m : ℕ) : ℝ := ∑ r ∈ m.divisors, f r

def inBand (a b q : ℕ) : Prop := q.Prime ∧ a ≤ q ∧ q < b

def switchWeight (a b : ℕ) (upper : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ q ∈ m.divisors, if inBand a b q then divisorSum (upper q) (m / q) else 0

def switchCoeff (a b : ℕ) (upper : ℕ → ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ q ∈ r.divisors, if inBand a b q then upper q (r / q) else 0

theorem band_eq (a b m : ℕ) :
    m.divisors.filter (inBand a b) =
      m.primeFactors.filter (fun q => a ≤ q ∧ q < b) := by
  ext q
  simp only [mem_filter, Nat.mem_divisors, Nat.mem_primeFactors, inBand]
  tauto

theorem switchWeight_eq_frozen (a b : ℕ) (upper : ℕ → ℕ → ℝ) (m : ℕ) :
    switchWeight a b upper m =
      ∑ q ∈ m.primeFactors.filter (fun q => a ≤ q ∧ q < b),
        divisorSum (upper q) (m / q) := by
  rw [switchWeight, ← Finset.sum_filter, band_eq]

theorem switchCoeff_eq_frozen (a b : ℕ) (upper : ℕ → ℕ → ℝ) (r : ℕ) :
    switchCoeff a b upper r =
      ∑ q ∈ r.primeFactors.filter (fun q => a ≤ q ∧ q < b), upper q (r / q) := by
  rw [switchCoeff, ← Finset.sum_filter, band_eq]

private theorem mul_mem_divisors_iff {m q d : ℕ} (hm : m ≠ 0) (hq : q ∣ m) :
    q * d ∈ m.divisors ↔ d ∈ (m / q).divisors := by
  have hq0 : 0 < q := Nat.pos_of_dvd_of_pos hq (Nat.pos_of_ne_zero hm)
  have hdecomp : q * (m / q) = m := Nat.mul_div_cancel' hq
  have hquot : m / q ≠ 0 := by
    intro h
    exact hm (by simpa [h] using hdecomp.symm)
  simp only [Nat.mem_divisors]
  constructor
  · rintro ⟨⟨e, he⟩, _⟩
    refine ⟨⟨e, Nat.eq_of_mul_eq_mul_left hq0 ?_⟩, hquot⟩
    simpa [Nat.mul_assoc, hdecomp] using he
  · rintro ⟨⟨e, he⟩, _⟩
    exact ⟨⟨e, by rw [Nat.mul_assoc, ← he, hdecomp]⟩, hm⟩

private theorem sum_over_multiples {m q : ℕ} (hq : q ∈ m.divisors) (f : ℕ → ℝ) :
    divisorSum f (m / q) =
      ∑ r ∈ m.divisors, if q ∣ r then f (r / q) else 0 := by
  rw [divisorSum, ← Finset.sum_filter]
  obtain ⟨hqm, hm⟩ := Nat.mem_divisors.mp hq
  have hq0 : 0 < q := Nat.pos_of_dvd_of_pos hqm (Nat.pos_of_ne_zero hm)
  refine Finset.sum_bij (fun d _ => q * d) ?_ ?_ ?_ ?_
  · intro d hd
    exact mem_filter.mpr ⟨(mul_mem_divisors_iff hm hqm).mpr hd, ⟨d, rfl⟩⟩
  · intro d _ e _ h
    exact Nat.eq_of_mul_eq_mul_left hq0 h
  · intro r hr
    obtain ⟨hrm, hqr⟩ := mem_filter.mp hr
    have heq : q * (r / q) = r := Nat.mul_div_cancel' hqr
    exact ⟨r / q, (mul_mem_divisors_iff hm hqm).mp (by rwa [heq]), heq⟩
  · intro d hd
    rw [Nat.mul_comm q d, Nat.mul_div_cancel _ hq0]

theorem switchWeight_eq_divisorSum
    (a b : ℕ) (upper : ℕ → ℕ → ℝ) (m : ℕ) :
    switchWeight a b upper m = divisorSum (switchCoeff a b upper) m := by
  unfold switchWeight divisorSum switchCoeff
  calc
    _ = ∑ q ∈ m.divisors, ∑ r ∈ m.divisors,
          if inBand a b q then (if q ∣ r then upper q (r / q) else 0) else 0 := by
      apply sum_congr rfl
      intro q hq
      split
      · simpa [*, divisorSum] using sum_over_multiples hq (upper q)
      · simp_all
    _ = ∑ r ∈ m.divisors, ∑ q ∈ r.divisors,
          if inBand a b q then upper q (r / q) else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro r hr
      have hr0 := (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hr).1
        (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hr).2)).ne'
      calc
        _ = ∑ q ∈ r.divisors,
            if inBand a b q then (if q ∣ r then upper q (r / q) else 0) else 0 := by
          symm
          apply Finset.sum_subset
          · intro q hq
            exact Nat.mem_divisors.mpr
              ⟨dvd_trans (Nat.mem_divisors.mp hq).1 (Nat.mem_divisors.mp hr).1,
                (Nat.mem_divisors.mp hr).2⟩
          · intro q _ hq
            have h : ¬ q ∣ r := fun hd => hq (Nat.mem_divisors.mpr ⟨hd, hr0⟩)
            simp [h]
        _ = _ := by
          apply sum_congr rfl
          intro q hq
          simp [(Nat.mem_divisors.mp hq).1]

def rawWeight (z₀ zm z₁ : ℕ) (lower : ℕ → ℝ)
    (upper₁ upper₂ : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  divisorSum lower m - 1 / 2 * switchWeight z₀ zm upper₁ m -
    1 / 2 * switchWeight zm z₁ upper₂ m

def coefficient (z₀ zm z₁ : ℕ) (lower : ℕ → ℝ)
    (upper₁ upper₂ : ℕ → ℕ → ℝ) (r : ℕ) : ℝ :=
  lower r - 1 / 2 * switchCoeff z₀ zm upper₁ r - 1 / 2 * switchCoeff zm z₁ upper₂ r

theorem coefficient_eq_frozen (z₀ zm z₁ : ℕ) (lower : ℕ → ℝ)
    (upper₁ upper₂ : ℕ → ℕ → ℝ) :
    coefficient z₀ zm z₁ lower upper₁ upper₂ =
      fun r => lower r -
        (1 / 2 : ℝ) * (r.primeFactors.filter (fun q => z₀ ≤ q ∧ q < zm)).sum
          (fun q => upper₁ q (r / q)) -
        (1 / 2 : ℝ) * (r.primeFactors.filter (fun q => zm ≤ q ∧ q < z₁)).sum
          (fun q => upper₂ q (r / q)) := by
  funext r
  simp only [coefficient, switchCoeff_eq_frozen]

theorem rawWeight_eq_divisorSum (z₀ zm z₁ : ℕ) (lower : ℕ → ℝ)
    (upper₁ upper₂ : ℕ → ℕ → ℝ) (m : ℕ) :
    rawWeight z₀ zm z₁ lower upper₁ upper₂ m =
      divisorSum (coefficient z₀ zm z₁ lower upper₁ upper₂) m := by
  simp only [rawWeight, switchWeight_eq_divisorSum, divisorSum, coefficient,
    sum_sub_distrib, ← mul_sum]

theorem switchCoeff_eq_zero_of_cutoff
    {a b D : ℕ} {upper : ℕ → ℕ → ℝ}
    (ha : 3 ≤ a)
    (hupper : ∀ q d, ¬ (Odd d ∧ d ≤ D / q) → upper q d = 0)
    {r : ℕ} (hr : ¬ (Odd r ∧ r ≤ D)) :
    switchCoeff a b upper r = 0 := by
  apply Finset.sum_eq_zero
  intro q hq
  split
  · next hband =>
    apply hupper
    rintro ⟨hodd, hle⟩
    have hqr := (Nat.mem_divisors.mp hq).1
    have hqodd : Odd q := Nat.odd_iff.mpr
      (hband.1.eq_two_or_odd.resolve_left (by have := hband.2.1; omega))
    apply hr
    constructor
    · simpa [Nat.mul_div_cancel' hqr] using hqodd.mul hodd
    · calc
        r = q * (r / q) := (Nat.mul_div_cancel' hqr).symm
        _ ≤ q * (D / q) := Nat.mul_le_mul_left q hle
        _ ≤ D := Nat.mul_div_le D q
  · rfl

theorem coefficient_eq_zero_of_cutoff
    {z₀ zm z₁ T D : ℕ} {lower : ℕ → ℝ} {upper₁ upper₂ : ℕ → ℕ → ℝ}
    (hz₀ : 3 ≤ z₀) (hzm : 3 ≤ zm) (hTD : T ≤ D)
    (hlower : ∀ d, ¬ (Odd d ∧ d ≤ D) → lower d = 0)
    (hupper₁ : ∀ q d, ¬ (Odd d ∧ d ≤ D / q) → upper₁ q d = 0)
    (hupper₂ : ∀ q d, ¬ (Odd d ∧ d ≤ T / q) → upper₂ q d = 0)
    {r : ℕ} (hr : ¬ (Odd r ∧ r ≤ D)) :
    coefficient z₀ zm z₁ lower upper₁ upper₂ r = 0 := by
  have hrT : ¬ (Odd r ∧ r ≤ T) := fun ⟨hodd, hle⟩ => hr ⟨hodd, hle.trans hTD⟩
  simp [coefficient, hlower r hr, switchCoeff_eq_zero_of_cutoff hz₀ hupper₁ hr,
    switchCoeff_eq_zero_of_cutoff hzm hupper₂ hrT]

theorem coefficient_eq_of_high
    {z₀ zm z₁ T r : ℕ} (lower : ℕ → ℝ) (upper₁ : ℕ → ℕ → ℝ)
    {upper₂ : ℕ → ℕ → ℝ} (hzm : 3 ≤ zm)
    (hupper₂ : ∀ q d, ¬ (Odd d ∧ d ≤ T / q) → upper₂ q d = 0)
    (hr : T < r) :
    coefficient z₀ zm z₁ lower upper₁ upper₂ r =
      lower r - 1 / 2 * switchCoeff z₀ zm upper₁ r := by
  rw [coefficient, switchCoeff_eq_zero_of_cutoff hzm hupper₂
    (fun h => (not_le_of_gt hr) h.2)]
  ring

def oddModuli (D : ℕ) : Finset ℕ := (Icc 1 D).filter Odd
def highModuli (T D : ℕ) : Finset ℕ := (Ioc T D).filter Odd

private theorem mem_oddModuli {D r : ℕ} :
    r ∈ oddModuli D ↔ 1 ≤ r ∧ r ≤ D ∧ Odd r := by
  simp [oddModuli, and_assoc]

private theorem divisor_mem_oddModuli {q r D : ℕ} (hr : r ∈ oddModuli D) (hqr : q ∣ r) :
    q ∈ oddModuli D := by
  obtain ⟨hr1, hrD, hro⟩ := mem_oddModuli.mp hr
  obtain ⟨d, hd⟩ := hqr
  have hq : q ≠ 0 := by rintro rfl; simp at hd; omega
  have hqo : Odd q := (Nat.odd_mul.mp (hd ▸ hro)).1
  exact mem_oddModuli.mpr
    ⟨Nat.pos_of_ne_zero hq, (Nat.le_of_dvd hr1 ⟨d, hd⟩).trans hrD, hqo⟩

private theorem sum_over_odd_multiples (D q : ℕ) (hqo : Odd q) (f : ℕ → ℝ) :
    (∑ r ∈ oddModuli D, if q ∣ r then f r else 0) =
      ∑ d ∈ oddModuli (D / q), f (q * d) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hqo)
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun d _ => q * d) ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hd1, hdD, hdo⟩ := mem_oddModuli.mp hd
    refine mem_filter.mpr ⟨mem_oddModuli.mpr ⟨Nat.mul_pos hq hd1, ?_, hqo.mul hdo⟩, ⟨d, rfl⟩⟩
    simpa [mul_comm] using (Nat.le_div_iff_mul_le hq).mp hdD
  · intro d _ e _ h
    exact Nat.eq_of_mul_eq_mul_left hq h
  · intro r hr
    obtain ⟨hro, hqr⟩ := mem_filter.mp hr
    obtain ⟨hr1, hrD, hodd⟩ := mem_oddModuli.mp hro
    have heq : q * (r / q) = r := Nat.mul_div_cancel' hqr
    have hd : r / q ≠ 0 := by
      intro h
      simp [h] at heq
      omega
    refine ⟨r / q, mem_oddModuli.mpr ⟨Nat.pos_of_ne_zero hd, ?_, ?_⟩, heq⟩
    · apply (Nat.le_div_iff_mul_le hq).mpr
      simpa [mul_comm, heq] using hrD
    · exact (Nat.odd_mul.mp (by rw [heq]; exact hodd)).2
  · intro _ _
    rfl

theorem switchCoeff_weighted_sum (a b D : ℕ)
    (upper : ℕ → ℕ → ℝ) (g : ℕ → ℝ) :
    (∑ r ∈ oddModuli D, g r * switchCoeff a b upper r) =
      ∑ q ∈ (oddModuli D).filter (inBand a b),
        ∑ d ∈ oddModuli (D / q), g (q * d) * upper q d := by
  calc
    _ = ∑ r ∈ oddModuli D, ∑ q ∈ oddModuli D,
          if inBand a b q then (if q ∣ r then g r * upper q (r / q) else 0)
          else 0 := by
      apply sum_congr rfl
      intro r hr
      rw [switchCoeff, mul_sum]
      have hr0 : r ≠ 0 := by have := (mem_oddModuli.mp hr).1; omega
      calc
        _ = ∑ q ∈ r.divisors, if inBand a b q then
              (if q ∣ r then g r * upper q (r / q) else 0) else 0 := by
          apply sum_congr rfl
          intro q hq
          have hqr := (Nat.mem_divisors.mp hq).1
          by_cases h : inBand a b q <;> simp [h, hqr]
        _ = _ := by
          apply sum_subset
          · intro q hq
            exact divisor_mem_oddModuli hr (Nat.mem_divisors.mp hq).1
          · intro q _ hq
            have h : ¬ q ∣ r := fun hd => hq (Nat.mem_divisors.mpr ⟨hd, hr0⟩)
            simp [h]
    _ = _ := by
      rw [sum_comm, sum_filter]
      apply sum_congr rfl
      intro q hq
      by_cases h : inBand a b q
      · simp only [h, ite_true]
        rw [sum_over_odd_multiples D q (mem_oddModuli.mp hq).2.2]
        apply sum_congr rfl
        intro d _
        have hq0 := h.1.pos
        rw [mul_comm q d, Nat.mul_div_cancel _ hq0, mul_comm d q]
      · simp [h]

theorem switchCoeff_totient_sum (a b D : ℕ) (upper : ℕ → ℕ → ℝ)
    (hcop : ∀ q d, inBand a b q → upper q d ≠ 0 → q.Coprime d) :
    (∑ r ∈ oddModuli D, (1 / (r.totient : ℝ)) * switchCoeff a b upper r) =
      ∑ q ∈ (oddModuli D).filter (inBand a b),
        (1 / (q.totient : ℝ)) *
          ∑ d ∈ oddModuli (D / q), (1 / (d.totient : ℝ)) * upper q d := by
  rw [switchCoeff_weighted_sum]
  apply sum_congr rfl
  intro q hq
  rw [mul_sum]
  apply sum_congr rfl
  intro d _
  by_cases h : upper q d = 0
  · simp [h]
  · rw [Nat.totient_mul (hcop q d (mem_filter.mp hq).2 h), Nat.cast_mul]
    rw [← mul_assoc, one_div_mul_one_div]

def progressionSum (H r : ℕ) : ℝ :=
  ∑ n ∈ (Ico 1 H).filter (fun n => Odd n ∧ n % r = H % r),
    ArithmeticFunction.vonMangoldt n

def progressionError (H r : ℕ) : ℝ :=
  progressionSum H r - (H : ℝ) / r.totient

def psiPrefix (M r a : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 M).filter (fun n => Nat.ModEq r n a), ArithmeticFunction.vonMangoldt n

theorem progressionSum_eq_psiPrefix_double {H r : ℕ} (hH : Even H) (hr : Odd r) :
    progressionSum H r = psiPrefix (H - 1) (2 * r) (H + r) := by
  have hodd : Odd (H + r) := by
    rw [Nat.odd_iff]
    have h₁ := Nat.even_iff.mp hH
    have h₂ := Nat.odd_iff.mp hr
    omega
  have hplus : Nat.ModEq r H (H + r) := by
    apply Nat.modEq_of_dvd' (by omega)
    simp
  have hn2 (n : ℕ) : Odd n ↔ Nat.ModEq 2 n (H + r) := by
    rw [Nat.odd_iff, Nat.ModEq, Nat.odd_iff.mp hodd]
  have hnr (n : ℕ) : (n % r = H % r) ↔ Nat.ModEq r n (H + r) :=
    ⟨fun h => Nat.ModEq.trans h hplus, fun h => Nat.ModEq.trans h hplus.symm⟩
  unfold progressionSum psiPrefix
  congr 1
  ext n
  simp only [mem_filter, mem_Ico, mem_Icc, hn2, hnr,
    Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_two_left.mpr hr)]
  by_cases hn : Nat.ModEq (2 * r) n (H + r)
  · simp [hn]
    omega
  · simp [hn]

theorem dyadic_double_residue_coprime {k r : ℕ} (hk : 0 < k) (hr : Odd r) :
    ((2 ^ k : ℕ) + r).Coprime (2 * r) := by
  have h2r := Nat.coprime_two_left.mpr hr
  have hodd : Odd ((2 ^ k : ℕ) + r) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [pow_succ, Nat.odd_iff]
    have hro := Nat.odd_iff.mp hr
    omega
  exact (Nat.coprime_two_left.mpr hodd).symm.mul_right
    (Nat.coprime_add_self_left.mpr (h2r.pow_left k))

theorem progressionError_abs_le_of_double {H r : ℕ} (hH₁ : 1 ≤ H)
    (hH : Even H) (hr : Odd r) :
    |progressionError H r| ≤
      |psiPrefix (H - 1) (2 * r) (H + r) - ((H - 1 : ℕ) : ℝ) / (2 * r).totient| + 1 := by
  have ht : (2 * r).totient = r.totient := by
    rw [Nat.totient_mul (Nat.coprime_two_left.mpr hr)]
    norm_num
  have hr₁ : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at hr)
  have hφ : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr hr₁
  have hshift : (1 : ℝ) / r.totient ≤ 1 := (div_le_one hφ).mpr (by exact_mod_cast
    (Nat.totient_pos.mpr hr₁ : 1 ≤ r.totient))
  unfold progressionError
  rw [progressionSum_eq_psiPrefix_double hH hr, ht, Nat.cast_sub hH₁, Nat.cast_one]
  have heq : (psiPrefix (H - 1) (2 * r) (H + r) - (H : ℝ) / r.totient) =
      (psiPrefix (H - 1) (2 * r) (H + r) - ((H : ℝ) - 1) / r.totient) -
      (1 : ℝ) / r.totient := by ring
  rw [heq]
  have htri : |(psiPrefix (H - 1) (2 * r) (H + r) - ((H : ℝ) - 1) / r.totient) -
      (1 : ℝ) / r.totient| ≤
      |psiPrefix (H - 1) (2 * r) (H + r) - ((H : ℝ) - 1) / r.totient| +
      |(1 : ℝ) / r.totient| := by
    simpa only [sub_eq_add_neg, abs_neg] using
      abs_add_le (psiPrefix (H - 1) (2 * r) (H + r) - ((H : ℝ) - 1) / r.totient)
        (-((1 : ℝ) / r.totient))
  apply htri.trans
  rw [abs_of_nonneg (le_of_lt (one_div_pos.mpr hφ))]
  linarith

theorem progressionSum_one_eq_psiPrefix_four {H : ℕ} (hH : 0 < H) :
    progressionSum H 1 = psiPrefix (H - 1) 4 1 + psiPrefix (H - 1) 4 3 := by
  unfold progressionSum psiPrefix
  simp only [Nat.mod_one, and_true]
  simp_rw [sum_filter]
  rw [← sum_add_distrib]
  have hset : Ico 1 H = Icc 1 (H - 1) := by
    ext n
    simp only [mem_Ico, mem_Icc]
    omega
  rw [hset]
  apply sum_congr rfl
  intro n _
  change (if Odd n then ArithmeticFunction.vonMangoldt n else 0) =
    (if n % 4 = 1 then ArithmeticFunction.vonMangoldt n else 0) +
    (if n % 4 = 3 then ArithmeticFunction.vonMangoldt n else 0)
  by_cases h₁ : n % 4 = 1
  · have ho : Odd n := Nat.odd_iff.mpr (by omega)
    simp [h₁, ho]
  · by_cases h₂ : n % 4 = 3
    · have ho : Odd n := Nat.odd_iff.mpr (by omega)
      simp [h₂, ho]
    · have he : ¬ Odd n := by rw [Nat.odd_iff]; omega
      simp [h₁, h₂, he]

theorem progressionError_one_abs_le_of_four {H : ℕ} (hH : 0 < H) :
    |progressionError H 1| ≤
      |psiPrefix (H - 1) 4 1 - ((H - 1 : ℕ) : ℝ) / (4 : ℕ).totient| +
      |psiPrefix (H - 1) 4 3 - ((H - 1 : ℕ) : ℝ) / (4 : ℕ).totient| + 1 := by
  have ht : (4 : ℕ).totient = 2 := by decide
  unfold progressionError
  rw [progressionSum_one_eq_psiPrefix_four hH, ht, Nat.totient_one, Nat.cast_one, div_one,
    Nat.cast_sub hH, Nat.cast_one]
  set A := psiPrefix (H - 1) 4 1
  set B := psiPrefix (H - 1) 4 3
  set X : ℝ := ((H : ℝ) - 1) / ↑(2 : ℕ)
  have heq : A + B - H = (A - X) + (B - X) + (-1) := by dsimp [X]; ring
  rw [heq]
  calc
    _ ≤ |(A - X) + (B - X)| + |(-1 : ℝ)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_neg, abs_one]
      have htri := abs_add_le (A - X) (B - X)
      linarith

theorem dyadic_progressionError_le_of_psiPrefix {k T : ℕ} (hk : 0 < k)
    {E : ℝ} (hE : 0 ≤ E)
    (hAP : ∀ q a : ℕ, 3 ≤ q → q ≤ 2 * T + 4 → a.Coprime q →
      |psiPrefix ((2 ^ k : ℕ) - 1) q a - (((2 ^ k : ℕ) - 1 : ℕ) : ℝ) / q.totient| ≤ E) :
    ∀ r : ℕ, Odd r → r ≤ T → |progressionError (2 ^ k) r| ≤ 2 * E + 1 := by
  intro r hr hT
  have hH : Even (2 ^ k : ℕ) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact ⟨2 ^ j, by rw [pow_succ]; ring⟩
  have hH₀ : 0 < (2 ^ k : ℕ) := by positivity
  by_cases h : r = 1
  · subst r
    have h₁ := hAP 4 1 (by decide) (by omega) (by decide)
    have h₃ := hAP 4 3 (by decide) (by omega) (by decide)
    have hb := progressionError_one_abs_le_of_four hH₀
    linarith
  · have h2 : 3 ≤ 2 * r := by
      have := Nat.odd_iff.mp hr
      omega
    have hA := hAP (2 * r) (2 ^ k + r) h2 (by omega)
      (dyadic_double_residue_coprime hk hr)
    have hb := progressionError_abs_le_of_double hH₀ hH hr
    linarith

private theorem divisorSum_eq_cutoff {c : ℕ → ℝ} {D m : ℕ} (hm : m ≠ 0)
    (hsupp : ∀ r, ¬ (Odd r ∧ r ≤ D) → c r = 0) :
    divisorSum c m = ∑ r ∈ oddModuli D, if r ∣ m then c r else 0 := by
  rw [divisorSum, ← Finset.sum_filter]
  symm
  apply Finset.sum_subset
  · intro r hr
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hr).2, hm⟩
  · intro r hmdiv hr
    apply hsupp
    intro ⟨ho, hD⟩
    have hdiv := (Nat.mem_divisors.mp hmdiv).1
    have h1 : 1 ≤ r := Nat.pos_of_dvd_of_pos hdiv (Nat.pos_of_ne_zero hm)
    exact hr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h1, hD⟩, ho⟩, hdiv⟩)

theorem weightedSum_eq_progressionSum {H D : ℕ} (hH : Even H) (c : ℕ → ℝ)
    (hsupp : ∀ r, ¬ (Odd r ∧ r ≤ D) → c r = 0) :
    (∑ n ∈ Ico 1 H, ArithmeticFunction.vonMangoldt n *
      (if Odd (H - n) then divisorSum c (H - n) else 0)) =
    ∑ r ∈ oddModuli D, c r * progressionSum H r := by
  have hodd (n : ℕ) (hn : n ∈ Ico 1 H) : Odd (H - n) ↔ Odd n := by
    rw [Nat.odd_iff, Nat.odd_iff]
    have he := Nat.even_iff.mp hH
    have hnlt := (mem_Ico.mp hn).2
    omega
  calc
    _ = ∑ n ∈ Ico 1 H, ∑ r ∈ oddModuli D,
        if Odd n ∧ n % r = H % r then c r * ArithmeticFunction.vonMangoldt n
        else 0 := by
      apply sum_congr rfl
      intro n hn
      have hlt := (mem_Ico.mp hn).2
      have hm : H - n ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt hlt)
      by_cases h : Odd n
      · simp only [ite_eq_left ((hodd n hn).mpr h), divisorSum_eq_cutoff hm hsupp,
          h, true_and, mul_sum]
        apply sum_congr rfl
        intro r _
        have heq : n % r = H % r ↔ r ∣ H - n :=
          Nat.modEq_iff_dvd' (Nat.le_of_lt hlt)
        simp only [heq]
        split <;> ring
      · have hnot : ¬ Odd (H - n) := fun hnodd => h ((hodd n hn).mp hnodd)
        simp [h, hnot]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      rw [progressionSum, mul_sum, Finset.sum_filter]

theorem mainTerm_sub_high_eq_low {H T D : ℕ} (c : ℕ → ℝ) :
    (∑ r ∈ oddModuli D, c r * progressionSum H r) -
      (∑ r ∈ highModuli T D, c r * progressionError H r) =
    (∑ r ∈ oddModuli D, c r * ((H : ℝ) / r.totient)) +
      ∑ r ∈ (oddModuli D).filter (fun r => r ≤ T), c r * progressionError H r := by
  have hhigh : (oddModuli D).filter (fun r => ¬ r ≤ T) = highModuli T D := by
    ext r
    simp only [oddModuli, highModuli, mem_filter, mem_Icc, mem_Ioc, not_le]
    constructor
    · rintro ⟨⟨⟨_, hD⟩, ho⟩, hT⟩
      exact ⟨⟨hT, hD⟩, ho⟩
    · rintro ⟨⟨hT, hD⟩, ho⟩
      exact ⟨⟨⟨by omega, hD⟩, ho⟩, hT⟩
  have hsum := Finset.sum_filter_add_sum_filter_not (oddModuli D)
    (fun r => r ≤ T) (fun r => c r * progressionError H r)
  rw [hhigh] at hsum
  have hs (r : ℕ) : c r * progressionSum H r =
      c r * ((H : ℝ) / r.totient) + c r * progressionError H r := by
    rw [progressionError]
    ring
  simp_rw [hs, sum_add_distrib, ← hsum]
  ring

theorem mainTerm_with_low_implies_weighted_lower {H T D : ℕ} (hH : Even H)
    (c : ℕ → ℝ) (hsupp : ∀ r, ¬ (Odd r ∧ r ≤ D) → c r = 0)
    (target : ℝ)
    (hbound : target ≤
      (∑ r ∈ oddModuli D, c r * ((H : ℝ) / r.totient)) +
        ∑ r ∈ (oddModuli D).filter (fun r => r ≤ T), c r * progressionError H r) :
    target + (∑ r ∈ highModuli T D, c r * progressionError H r) ≤
      ∑ n ∈ Ico 1 H, ArithmeticFunction.vonMangoldt n *
        (if Odd (H - n) then divisorSum c (H - n) else 0) := by
  rw [weightedSum_eq_progressionSum hH c hsupp]
  rw [← mainTerm_sub_high_eq_low c] at hbound
  linarith

def roughIndicator (z m : ℕ) : ℝ :=
  if m ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ m → z ≤ p then 1 else 0

def SieveWeightsSupported (T D : ℕ) (lower : ℕ → ℝ)
    (upper₁ upper₂ : ℕ → ℕ → ℝ) : Prop :=
  (∀ d : ℕ, ¬ (Odd d ∧ d ≤ D) → lower d = 0) ∧
  (∀ q d : ℕ, ¬ (Odd d ∧ d ≤ D / q) → upper₁ q d = 0) ∧
  (∀ q d : ℕ, ¬ (Odd d ∧ d ≤ T / q) → upper₂ q d = 0)

def SieveWeightsPointwise (z₀ zm z₁ : ℕ) (lower : ℕ → ℝ)
    (upper₁ upper₂ : ℕ → ℕ → ℝ) : Prop :=
  (∀ m : ℕ, Odd m → divisorSum lower m ≤ roughIndicator z₀ m) ∧
  (∀ m : ℕ, Odd m → ∀ q ∈ m.primeFactors.filter (fun q => z₀ ≤ q ∧ q < zm),
    roughIndicator z₀ (m / q) ≤ divisorSum (upper₁ q) (m / q)) ∧
  (∀ m : ℕ, Odd m → ∀ q ∈ m.primeFactors.filter (fun q => zm ≤ q ∧ q < z₁),
    roughIndicator z₀ (m / q) ≤ divisorSum (upper₂ q) (m / q))

def Bilinear (k J T D : ℕ) (c : ℕ → ℝ) : Prop :=
  let H : ℕ := 2 ^ k
  (∀ r : ℕ, T < r → r ≤ D → Odd r →
    |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) ∧
  (∀ x : ℝ, 332 / 1000 ≤ x → x ≤ 14 / 25 →
    ∃ (N : ℕ) (b : Fin N → ℝ) (α β : Fin N → ℕ → ℝ),
      Finset.univ.sum (fun i => |b i|) ≤ (1 + (k : ℝ)) ^ J ∧
      (∀ (i : Fin N) (n : ℕ),
        |α i n| ≤ (n.divisors.card : ℝ) ^ J ∧
        |β i n| ≤ (n.divisors.card : ℝ) ^ J) ∧
      (∀ (i : Fin N) (n : ℕ),
        (⌊(H : ℝ) ^ x⌋₊ < n → α i n = 0) ∧
        (⌊(H : ℝ) ^ (14 / 25 - x : ℝ)⌋₊ < n → β i n = 0)) ∧
      ∀ r : ℕ, T < r → r ≤ D → Odd r →
        c r = Finset.univ.sum
          (fun i => b i * r.divisors.sum (fun d => α i d * β i (r / d))))

def highError (H T D : ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ r ∈ highModuli T D, c r * progressionError H r

def mainTermWithLow (H T D : ℕ) (c : ℕ → ℝ) : ℝ :=
  (∑ r ∈ oddModuli D, c r * ((H : ℝ) / r.totient)) +
    ∑ r ∈ (oddModuli D).filter (fun r => r ≤ T), c r * progressionError H r

theorem switchedMainTerm_implies_weighted_lower
    {H T D z₀ zm z₁ : ℕ} (hH : Even H) (hz₀ : 3 ≤ z₀) (hzm : 3 ≤ zm) (hTD : T ≤ D)
    {lower : ℕ → ℝ} {upper₁ upper₂ : ℕ → ℕ → ℝ}
    (hsupp : SieveWeightsSupported T D lower upper₁ upper₂)
    {target : ℝ} (hbound :
      target ≤ mainTermWithLow H T D (coefficient z₀ zm z₁ lower upper₁ upper₂)) :
    target + highError H T D (coefficient z₀ zm z₁ lower upper₁ upper₂) ≤
      ∑ n ∈ Ico 1 H, ArithmeticFunction.vonMangoldt n *
        (if Odd (H - n) then rawWeight z₀ zm z₁ lower upper₁ upper₂ (H - n) else 0) := by
  unfold highError
  simp only [rawWeight_eq_divisorSum]
  apply mainTerm_with_low_implies_weighted_lower hH
  · exact fun r hr => coefficient_eq_zero_of_cutoff hz₀ hzm hTD
      hsupp.1 hsupp.2.1 hsupp.2.2 hr
  · exact hbound

theorem bilinear_congr_high
    {k J T D : ℕ} {c d : ℕ → ℝ}
    (h : ∀ r : ℕ, T < r → r ≤ D → Odd r → c r = d r)
    (hc : Bilinear k J T D c) :
    Bilinear k J T D d := by
  constructor
  · intro r hT hD ho
    rw [← h r hT hD ho]
    exact hc.1 r hT hD ho
  · intro x hxlo hxhi
    obtain ⟨N, b, α, β, hb, hs, hsp, heq⟩ := hc.2 x hxlo hxhi
    exact ⟨N, b, α, β, hb, hs, hsp,
      fun r hT hD ho => (h r hT hD ho).symm.trans (heq r hT hD ho)⟩

theorem highError_congr
    {H T D : ℕ} {c d : ℕ → ℝ}
    (h : ∀ r : ℕ, T < r → r ≤ D → Odd r → c r = d r) :
    highError H T D c = highError H T D d := by
  apply sum_congr rfl
  intro r hr
  obtain ⟨⟨hT, hD⟩, ho⟩ := (show (T < r ∧ r ≤ D) ∧ Odd r from by
    simpa [highModuli] using hr)
  rw [h r hT hD ho]

def mark (P : ℕ → Prop) : ArithmeticFunction ℝ :=
  ⟨fun n => if n.Prime ∧ P n then 1 else 0, by simp [Nat.not_prime_zero]⟩

theorem mark_apply (P : ℕ → Prop) (q : ℕ) :
    mark P q = if q.Prime ∧ P q then 1 else 0 := rfl

theorem convolution_apply {R : Type*} [CommSemiring R] (f g : ArithmeticFunction R) (n : ℕ) :
    (f * g) n = ∑ d ∈ n.divisors, f d * g (n / d) := by
  rw [mul_comm f g, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun d e => g d * f e)]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem switchCoeff_uniform_eq_convolution (a b : ℕ) (upper : ArithmeticFunction ℝ)
    (r : ℕ) :
    switchCoeff a b (fun _ d => upper d) r =
      (mark (fun q => a ≤ q ∧ q < b) * upper) r := by
  rw [convolution_apply, switchCoeff]
  apply sum_congr rfl
  intro q _
  by_cases h : q.Prime ∧ a ≤ q ∧ q < b
  · rw [ite_eq_left (show inBand a b q from h)]
    simp [mark_apply, h]
  · rw [ite_eq_right (show ¬ inBand a b q from h)]
    simp [mark_apply, h]

theorem mark_convolution_support
    {P : ℕ → Prop} {f : ArithmeticFunction ℝ} {A B n : ℕ}
    (hP : ∀ q, P q → q ≤ A) (hf : ∀ d, B < d → f d = 0) (hn : A * B < n) :
    (mark P * f) n = 0 := by
  rw [convolution_apply]
  apply sum_eq_zero
  intro d hd
  change ((if d.Prime ∧ P d then 1 else 0 : ℝ) * f (n / d)) = 0
  split
  · next h =>
    have hdvd := (Nat.mem_divisors.mp hd).1
    have hB : B < n / d := by
      by_contra! hB
      have h := Nat.mul_le_mul (hP d h.2) hB
      rw [Nat.mul_div_cancel' hdvd] at h
      exact (not_le_of_gt hn) h
    simp [hf _ hB]
  · simp

theorem mark_convolution_abs_le_divisors
    (P : ℕ → Prop) (f : ArithmeticFunction ℝ) (hf : ∀ d, |f d| ≤ 1) (n : ℕ) :
    |(mark P * f) n| ≤ (n.divisors.card : ℝ) := by
  rw [convolution_apply]
  calc
    _ ≤ ∑ d ∈ n.divisors, |mark P d * f (n / d)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := by
      apply sum_le_sum
      intro d _
      change |(if d.Prime ∧ P d then 1 else 0 : ℝ) * f (n / d)| ≤ 1
      split
      · simpa using hf (n / d)
      · simp
    _ = _ := by simp

theorem marked_bilinear_term_eq (P : ℕ → Prop)
    (left right : ArithmeticFunction ℝ) (r : ℕ) :
    (mark P * (left * right)) r =
      ∑ d ∈ r.divisors, (mark P * left) d * right (r / d) := by
  rw [← mul_assoc, convolution_apply]

def prefixSquareBound {α : Type*} (size : α → ℕ) : ℕ → ℕ → List α → Prop
  | _, _, [] => True
  | acc, level, p :: ps =>
    acc * size p * size p ≤ level ∧ prefixSquareBound size (acc * size p) level ps

theorem split_product_of_prefix_square {α : Type*} (size : α → ℕ) (A B : ℕ) :
    ∀ (ps : List α) (u v : ℕ), u ≤ A → v ≤ B →
      prefixSquareBound size (u * v) (A * B) ps →
      ∃ left right : List α, (left ++ right).Perm ps ∧
        u * (left.map size).prod ≤ A ∧ v * (right.map size).prod ≤ B := by
  intro ps
  induction ps with
  | nil =>
    intro u v hu hv _
    exact ⟨[], [], List.Perm.nil, by simpa using hu, by simpa using hv⟩
  | cons p ps ih =>
    intro u v hu hv h
    obtain ⟨hfirst, htail⟩ := h
    by_cases hleft : u * size p ≤ A
    · have ht : prefixSquareBound size (u * size p * v) (A * B) ps := by
        convert htail using 1; ring
      obtain ⟨ls, rs, hperm, hl, hr⟩ := ih (u * size p) v hleft hv ht
      exact ⟨p :: ls, rs, hperm.cons p, by simpa [mul_assoc] using hl, hr⟩
    · have hright : v * size p ≤ B := by
        by_contra! hright
        have hAB : A * B < (u * size p) * (v * size p) := by
          have hA : A < u * size p := lt_of_not_ge hleft
          gcongr
        have heq : (u * size p) * (v * size p) = u * v * size p * size p := by ring
        exact (not_le_of_gt (heq ▸ hAB)) hfirst
      have ht : prefixSquareBound size (u * (v * size p)) (A * B) ps := by
        convert htail using 1; ring
      obtain ⟨ls, rs, hperm, hl, hr⟩ := ih u (v * size p) hu hright ht
      refine ⟨ls, p :: rs, ?_, hl, by simpa [mul_assoc] using hr⟩
      exact (List.perm_middle).trans (hperm.cons p)

theorem convolution_support_mul {R : Type*} [CommSemiring R]
    {f g : ArithmeticFunction R} {A B n : ℕ}
    (hf : ∀ d, A < d → f d = 0) (hg : ∀ d, B < d → g d = 0) (hn : A * B < n) :
    (f * g) n = 0 := by
  rw [convolution_apply]
  apply sum_eq_zero
  intro d hd
  by_cases hA : A < d
  · rw [hf d hA, zero_mul]
  · have hB : B < n / d := by
      by_contra! hB
      have h := Nat.mul_le_mul (le_of_not_gt hA) hB
      rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1] at h
      exact (not_le_of_gt hn) h
    rw [hg _ hB, mul_zero]

theorem convolution_mass_support {R α : Type*} [CommSemiring R] (ps : List α)
    (size : α → ℕ) (weight : α → ArithmeticFunction R)
    (hs : ∀ p, ∀ n, size p < n → weight p n = 0) :
    ∀ n, (ps.map size).prod < n → (ps.map weight).prod n = 0 := by
  induction ps with
  | nil =>
    intro n hn
    simp only [List.map_nil, List.prod_nil] at hn ⊢
    exact ArithmeticFunction.one_apply_ne hn.ne'
  | cons p ps ih =>
    intro n hn
    simp only [List.map_cons, List.prod_cons] at hn ⊢
    exact convolution_support_mul (hs p) ih hn

theorem divisors_card_le_of_dvd {d n : ℕ} (h : d ∣ n) (hn : n ≠ 0) :
    d.divisors.card ≤ n.divisors.card := by
  apply Finset.card_le_card
  intro p hp
  exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hp).1 h, hn⟩

theorem switchCoeff_abs_le_divisors_pow {a b J : ℕ} (upper : ℕ → ℕ → ℝ)
    (hupper : ∀ q d, |upper q d| ≤ (d.divisors.card : ℝ) ^ J) (r : ℕ) :
    |switchCoeff a b upper r| ≤ (r.divisors.card : ℝ) ^ (J + 1) := by
  unfold switchCoeff
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _q ∈ r.divisors, (r.divisors.card : ℝ) ^ J := by
      apply sum_le_sum
      intro q hq
      split
      · have hdiv := (Nat.mem_divisors.mp hq).1
        have hrd : r / q ∣ r := ⟨q, by rw [Nat.mul_comm, Nat.mul_div_cancel' hdiv]⟩
        have hcard := divisors_card_le_of_dvd hrd (Nat.mem_divisors.mp hq).2
        exact (hupper q _).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hcard) _)
      · simp
    _ = _ := by rw [sum_const, nsmul_eq_mul, pow_succ, mul_comm]

theorem richertCoeff_abs_le {z₀ zm z₁ J : ℕ} (hJ : 3 ≤ J) (lower : ℕ → ℝ)
    (upper₁ upper₂ : ℕ → ℕ → ℝ)
    (hL : ∀ d, |lower d| ≤ 3 * (d.divisors.card : ℝ))
    (hU₁ : ∀ q d, |upper₁ q d| ≤ (d.divisors.card : ℝ))
    (hU₂ : ∀ q d, |upper₂ q d| ≤ (d.divisors.card : ℝ) ^ 2)
    {r : ℕ} (hr : r ≠ 0) :
    |coefficient z₀ zm z₁ lower upper₁ upper₂ r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J := by
  let τ : ℝ := r.divisors.card
  have hτ : 1 ≤ τ := by
    dsimp [τ]
    exact_mod_cast (show 1 ≤ r.divisors.card from card_pos.mpr ⟨1, by simp [hr]⟩)
  have h₁ : |switchCoeff z₀ zm upper₁ r| ≤ τ ^ 2 := by
    apply switchCoeff_abs_le_divisors_pow (J := 1)
    intro q d
    simpa using hU₁ q d
  have h₂ : |switchCoeff zm z₁ upper₂ r| ≤ τ ^ 3 := switchCoeff_abs_le_divisors_pow upper₂ hU₂ r
  have hincr (j : ℕ) (hj : j ≤ J) : τ ^ j ≤ τ ^ J := pow_le_pow_right₀ hτ hj
  have hτ' : 0 ≤ τ ^ J := by positivity
  have hJ' : (4 : ℝ) ≤ J + 1 := by exact_mod_cast (show (4 : ℕ) ≤ J + 1 by omega)
  let A := switchCoeff z₀ zm upper₁ r
  let B := switchCoeff zm z₁ upper₂ r
  change |lower r - (1 / 2 : ℝ) * A - (1 / 2 : ℝ) * B| ≤ (J + 1 : ℝ) * τ ^ J
  calc
    _ ≤ |lower r| + (1 / 2 : ℝ) * |A| + (1 / 2 : ℝ) * |B| := by
      have h₀ := abs_add_le (lower r) ((-1 / 2 : ℝ) * A)
      have h₁ := abs_add_le (lower r - (1 / 2 : ℝ) * A) ((-1 / 2 : ℝ) * B)
      rw [show (-1 / 2 : ℝ) * A = -(1 / 2 * A) by ring, ← sub_eq_add_neg,
        abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h₀
      rw [show (-1 / 2 : ℝ) * B = -(1 / 2 * B) by ring, ← sub_eq_add_neg,
        abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h₁
      linarith
    _ ≤ 4 * τ ^ J := by
      have hA := (show |A| ≤ τ ^ 2 from h₁).trans (hincr 2 (by omega))
      have hB := (show |B| ≤ τ ^ 3 from h₂).trans (hincr 3 hJ)
      have hτ₁ : τ ≤ τ ^ J := by simpa using hincr 1 (by omega)
      linarith only [hA, hB, hτ₁, hL r]
    _ ≤ _ := mul_le_mul_of_nonneg_right hJ' hτ'

theorem convolution_norm_le_divisors_pow {R : Type*} [NormedCommRing R]
    {f g : ArithmeticFunction R} {J K : ℕ}
    (hf : ∀ d, ‖f d‖ ≤ (d.divisors.card : ℝ) ^ J)
    (hg : ∀ d, ‖g d‖ ≤ (d.divisors.card : ℝ) ^ K) (n : ℕ) :
    ‖(f * g) n‖ ≤ (n.divisors.card : ℝ) ^ (J + K + 1) := by
  rw [convolution_apply]
  calc
    _ ≤ ∑ d ∈ n.divisors, ‖f d * g (n / d)‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ n.divisors, (n.divisors.card : ℝ) ^ J * (n.divisors.card : ℝ) ^ K := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hdvd, hn⟩ := Nat.mem_divisors.mp hd
      have hq : n / d ∣ n := ⟨d, by rw [Nat.mul_comm (n / d) d, Nat.mul_div_cancel' hdvd]⟩
      have hdcard : (d.divisors.card : ℝ) ≤ n.divisors.card := by
        exact_mod_cast divisors_card_le_of_dvd hdvd hn
      have hqcard : ((n / d).divisors.card : ℝ) ≤ n.divisors.card := by
        exact_mod_cast divisors_card_le_of_dvd hq hn
      calc
        _ ≤ ‖f d‖ * ‖g (n / d)‖ := norm_mul_le _ _
        _ ≤ (d.divisors.card : ℝ) ^ J * ((n / d).divisors.card : ℝ) ^ K :=
          mul_le_mul (hf d) (hg (n / d)) (norm_nonneg _) (by positivity)
        _ ≤ _ := by gcongr
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, pow_succ, pow_add]
      ring

theorem convolution_abs_le_divisors_pow {f g : ArithmeticFunction ℝ} {J K : ℕ}
    (hf : ∀ d, |f d| ≤ (d.divisors.card : ℝ) ^ J)
    (hg : ∀ d, |g d| ≤ (d.divisors.card : ℝ) ^ K) (n : ℕ) :
    |(f * g) n| ≤ (n.divisors.card : ℝ) ^ (J + K + 1) := by
  simp only [← Real.norm_eq_abs] at hf hg ⊢
  exact convolution_norm_le_divisors_pow hf hg n

theorem convolution_box_norm_le_divisors_pow {R α : Type*} [NormedCommRing R] [NormOneClass R]
    (ps : List α) (weight : α → ArithmeticFunction R) (hw : ∀ p d, ‖weight p d‖ ≤ 1) (n : ℕ) :
    ‖(ps.map weight).prod n‖ ≤ (n.divisors.card : ℝ) ^ ps.length := by
  induction ps generalizing n with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero,
      ArithmeticFunction.one_apply]
    split <;> simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    simpa only [zero_add] using convolution_norm_le_divisors_pow (J := 0) (K := ps.length)
      (fun d => by simpa using hw p d) ih n

theorem convolution_box_abs_le_divisors_pow {α : Type*} (ps : List α)
    (weight : α → ArithmeticFunction ℝ) (hw : ∀ p d, |weight p d| ≤ 1) (n : ℕ) :
    |(ps.map weight).prod n| ≤ (n.divisors.card : ℝ) ^ ps.length := by
  simp only [← Real.norm_eq_abs] at hw ⊢
  exact convolution_box_norm_le_divisors_pow ps weight hw n

theorem formalBox_is_wellFactorable {α : Type*} (ps : List α)
    (size : α → ℕ) (weight : α → ArithmeticFunction ℝ)
    (hs : ∀ p, ∀ n, size p < n → weight p n = 0)
    (hw : ∀ p d, |weight p d| ≤ 1)
    {A B level : ℕ} (hA : 0 < A) (hB : 0 < B) (hlevel : level ≤ A * B)
    (hok : prefixSquareBound size 1 level ps) :
    ∃ (f g : ArithmeticFunction ℝ) (j l : ℕ), (ps.map weight).prod = f * g ∧
      (∀ n, A < n → f n = 0) ∧ (∀ n, B < n → g n = 0) ∧
      j + l = ps.length ∧
      (∀ n, |f n| ≤ (n.divisors.card : ℝ) ^ j ∧ |g n| ≤ (n.divisors.card : ℝ) ^ l) := by
  have hmono (xs : List α) (M N acc : ℕ) (hle : M ≤ N) :
      prefixSquareBound size acc M xs → prefixSquareBound size acc N xs := by
    induction xs generalizing acc with
    | nil => exact fun _ => trivial
    | cons p xs ih =>
      intro h
      exact ⟨h.1.trans hle, ih _ h.2⟩
  obtain ⟨ls, rs, hperm, hl, hr⟩ :=
    split_product_of_prefix_square size A B ps 1 1 hA hB
      (by simpa using hmono ps level (A * B) 1 hlevel hok)
  simp only [one_mul] at hl hr
  refine ⟨(ls.map weight).prod, (rs.map weight).prod, ls.length, rs.length,
    ?_, ?_, ?_, ?_, ?_⟩
  · simpa [List.map_append, List.prod_append] using (hperm.map weight).prod_eq.symm
  · exact fun n hn => convolution_mass_support ls size weight hs n (hl.trans_lt hn)
  · exact fun n hn => convolution_mass_support rs size weight hs n (hr.trans_lt hn)
  · simpa using hperm.length_eq
  · exact fun n => ⟨convolution_box_abs_le_divisors_pow ls weight hw n,
      convolution_box_abs_le_divisors_pow rs weight hw n⟩

theorem markedFormalBox_is_wellFactorable {α : Type*} (ps : List α)
    (size : α → ℕ) (weight : α → ArithmeticFunction ℝ) (bin : ℕ → Prop)
    (hs : ∀ p, ∀ n, size p < n → weight p n = 0)
    (hw : ∀ p d, |weight p d| ≤ 1)
    {A B M : ℕ} (hA : M ≤ A) (hB : 0 < B) (hbin : ∀ q, bin q → q ≤ M)
    (hok : prefixSquareBound size M (A * B) ps) :
    ∃ (f g : ArithmeticFunction ℝ) (j l : ℕ), mark bin * (ps.map weight).prod = f * g ∧
      (∀ n, A < n → f n = 0) ∧ (∀ n, B < n → g n = 0) ∧
      j + l = ps.length + 1 ∧
      (∀ n, |f n| ≤ (n.divisors.card : ℝ) ^ j ∧ |g n| ≤ (n.divisors.card : ℝ) ^ l) := by
  obtain ⟨ls, rs, hperm, hl, hr⟩ :=
    split_product_of_prefix_square size A B ps M 1 hA hB (by simpa using hok)
  simp only [one_mul] at hr
  refine ⟨mark bin * (ls.map weight).prod, (rs.map weight).prod, ls.length + 1,
    rs.length, ?_, ?_, ?_, ?_, ?_⟩
  · have h := (hperm.map weight).prod_eq.symm
    rw [List.map_append, List.prod_append] at h
    rw [h, mul_assoc]
  · intro n hn
    exact mark_convolution_support hbin (convolution_mass_support ls size weight hs)
      (hl.trans_lt hn)
  · exact fun n hn => convolution_mass_support rs size weight hs n (hr.trans_lt hn)
  · have h := hperm.length_eq
    rw [List.length_append] at h
    omega
  · intro n
    refine ⟨?_, convolution_box_abs_le_divisors_pow rs weight hw n⟩
    simpa only [zero_add] using convolution_abs_le_divisors_pow (J := 0) (K := ls.length)
      (f := mark bin) (g := (ls.map weight).prod)
      (fun d => by rw [mark_apply, pow_zero]; split <;> norm_num)
      (convolution_box_abs_le_divisors_pow ls weight hw) n

theorem switchCoeff_eq_sum_of_bins
    {ι : Type*} (s : Finset ι) (bin : ι → ℕ → Prop)
    (a b : ℕ) (upper : ℕ → ℕ → ℝ) (weight : ι → ArithmeticFunction ℝ)
    (hbin : ∀ q, q.Prime → a ≤ q → q < b → ∃ i ∈ s,
      bin i q ∧ (∀ j ∈ s, bin j q → j = i) ∧ ∀ d, upper q d = weight i d)
    (hband : ∀ i ∈ s, ∀ q, bin i q → a ≤ q ∧ q < b)
    (r : ℕ) :
    switchCoeff a b upper r = ∑ i ∈ s, (mark (bin i) * weight i) r := by
  simp_rw [convolution_apply]
  rw [sum_comm]
  unfold switchCoeff
  apply sum_congr rfl
  intro q _
  by_cases hq : inBand a b q
  · obtain ⟨i, his, hi, huniq, hup⟩ := hbin q hq.1 hq.2.1 hq.2.2
    have hsingle : (∑ j ∈ s, mark (bin j) q * weight j (r / q)) =
        mark (bin i) q * weight i (r / q) := by
      apply Finset.sum_eq_single_of_mem i his
      intro j hjs hji
      have hnj : ¬ bin j q := fun hj => hji (huniq j hjs hj)
      have hz : mark (bin j) q = 0 := by
        change (if q.Prime ∧ bin j q then 1 else 0 : ℝ) = 0
        simp [hnj]
      rw [hz, zero_mul]
    rw [hsingle, ← hup]
    change (if inBand a b q then upper q (r / q) else 0) =
      (if q.Prime ∧ bin i q then 1 else 0 : ℝ) * upper q (r / q)
    simp [hq, hq.1, hi]
  · rw [ite_eq_right hq]
    symm
    apply sum_eq_zero
    intro j hjs
    change (if q.Prime ∧ bin j q then 1 else 0 : ℝ) * weight j (r / q) = 0
    have hn : ¬ (q.Prime ∧ bin j q) := fun h => hq ⟨h.1, hband j hjs q h.2⟩
    simp [hn]

theorem lowError_abs_le_of_pointwise {H T D : ℕ}
    (c envelope : ℕ → ℝ) {E : ℝ}
    (hc : ∀ r ∈ (oddModuli D).filter (fun r => r ≤ T), |c r| ≤ envelope r)
    (hprog : ∀ r ∈ (oddModuli D).filter (fun r => r ≤ T),
      |progressionError H r| ≤ E) :
    |∑ r ∈ (oddModuli D).filter (fun r => r ≤ T), c r * progressionError H r| ≤
      E * (∑ r ∈ (oddModuli D).filter (fun r => r ≤ T), envelope r) := by
  calc
    _ ≤ ∑ r ∈ (oddModuli D).filter (fun r => r ≤ T), |c r * progressionError H r| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ (oddModuli D).filter (fun r => r ≤ T), E * envelope r := by
      apply sum_le_sum
      intro r hr
      rw [abs_mul, mul_comm E]
      exact mul_le_mul (hc r hr) (hprog r hr) (abs_nonneg _) ((abs_nonneg _).trans (hc r hr))
    _ = _ := (mul_sum ..).symm

def DirichletGRH : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

def sieveLevel (k : ℕ) : ℕ := ⌊((2 ^ k : ℕ) : ℝ) ^ (14 / 25 : ℝ)⌋₊
def lowLevel (k : ℕ) : ℕ := ⌊((2 ^ k : ℕ) : ℝ) ^ (499 / 1000 : ℝ)⌋₊
def cutoffLo (k : ℕ) : ℕ := ⌈((2 ^ k : ℕ) : ℝ) ^ (63 / 500 : ℝ)⌉₊
def cutoffMid (k : ℕ) : ℕ := ⌈((2 ^ k : ℕ) : ℝ) ^ (1 / 3 - 1 / 500 : ℝ)⌉₊
def cutoffHi (k : ℕ) : ℕ := ⌈((2 ^ k : ℕ) : ℝ) ^ (1 / 3 : ℝ)⌉₊

def desiredMass (k : ℕ) : ℝ :=
  let H : ℕ := 2 ^ k
  198 / 100 * ((H : ℝ) / Real.log H)

theorem dyadic_level_data {k : ℕ} (hk : 64 ≤ k) :
    Even (2 ^ k : ℕ) ∧ 3 ≤ cutoffLo k ∧ 3 ≤ cutoffMid k ∧ lowLevel k ≤ sieveLevel k := by
  have hpow : (2 ^ 64 : ℕ) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hH : (4 : ℝ) ^ (32 : ℕ) ≤ ((2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast (show (4 ^ 32 : ℕ) ≤ 2 ^ k by
      exact (show (4 ^ 32 : ℕ) = 2 ^ 64 by norm_num).le.trans hpow)
  have hH1 : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
    exact (by norm_num : (1 : ℝ) ≤ (4 : ℝ) ^ (32 : ℕ)).trans hH
  have hbase : (4 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ (1 / 32 : ℝ) := by
    have h4 : ((4 : ℝ) ^ (32 : ℕ)) ^ (1 / 32 : ℝ) = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    rw [← h4]
    exact Real.rpow_le_rpow (by positivity) hH (by norm_num)
  have hceil (x : ℝ) (hx : 1 / 32 ≤ x) : 3 ≤ ⌈((2 ^ k : ℕ) : ℝ) ^ x⌉₊ := by
    have h4 := hbase.trans (Real.rpow_le_rpow_of_exponent_le hH1 hx)
    have h3 : (3 : ℝ) ≤ (⌈((2 ^ k : ℕ) : ℝ) ^ x⌉₊ : ℝ) :=
      (by norm_num : (3 : ℝ) ≤ 4).trans (h4.trans (Nat.le_ceil _))
    exact_mod_cast h3
  refine ⟨?_, hceil _ (by norm_num), hceil _ (by norm_num), ?_⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    rw [pow_succ]
    exact ⟨2 ^ j, by ring⟩
  · exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num))

def NarrowStripAnalyticCore : Prop :=
  ∃ (lower : ℕ → ℕ → ℝ) (upper₁ upper₂ : ℕ → ℕ → ℕ → ℝ) (J K : ℕ),
    64 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      let T := lowLevel k
      let D := sieveLevel k
      let z₀ := cutoffLo k
      let zm := cutoffMid k
      let z₁ := cutoffHi k
      let c := coefficient z₀ zm z₁ (lower k) (upper₁ k) (upper₂ k)
      SieveWeightsSupported T D (lower k) (upper₁ k) (upper₂ k) ∧
      SieveWeightsPointwise z₀ zm z₁ (lower k) (upper₁ k) (upper₂ k) ∧
      Bilinear k J T D c ∧
      desiredMass k ≤ mainTermWithLow (2 ^ k) T D c

def NarrowStripFrozen : Prop :=
  DirichletGRH →
    ∃ (lower : ℕ → ℕ → ℝ) (upper₁ upper₂ : ℕ → ℕ → ℕ → ℝ) (J K : ℕ),
      64 ≤ K ∧ ∀ k : ℕ, K ≤ k →
        let H : ℕ := 2 ^ k
        let T := lowLevel k
        let D := sieveLevel k
        let z₀ := cutoffLo k
        let zm := cutoffMid k
        let z₁ := cutoffHi k
        let coeff := fun r : ℕ => lower k r -
          (1 / 2 : ℝ) * (r.primeFactors.filter (fun q => z₀ ≤ q ∧ q < zm)).sum
            (fun q => upper₁ k q (r / q)) -
          (1 / 2 : ℝ) * (r.primeFactors.filter (fun q => zm ≤ q ∧ q < z₁)).sum
            (fun q => upper₂ k q (r / q))
        let weight := fun m : ℕ => if Odd m then
          divisorSum (lower k) m -
          (1 / 2 : ℝ) * (m.primeFactors.filter (fun q => z₀ ≤ q ∧ q < zm)).sum
            (fun q => divisorSum (upper₁ k q) (m / q)) -
          (1 / 2 : ℝ) * (m.primeFactors.filter (fun q => zm ≤ q ∧ q < z₁)).sum
            (fun q => divisorSum (upper₂ k q) (m / q))
          else 0
        (SieveWeightsSupported T D (lower k) (upper₁ k) (upper₂ k) ∧
          SieveWeightsPointwise z₀ zm z₁ (lower k) (upper₁ k) (upper₂ k)) ∧
        Bilinear k J T D coeff ∧
        desiredMass k + highError H T D coeff ≤
          (Ico 1 H).sum (fun n => ArithmeticFunction.vonMangoldt n * weight (H - n))

theorem frozen_of_analytic_core (h : DirichletGRH → NarrowStripAnalyticCore) :
    NarrowStripFrozen := by
  intro hGRH
  obtain ⟨lower, upper₁, upper₂, J, K, hK, hs⟩ := h hGRH
  refine ⟨lower, upper₁, upper₂, J, K, hK, ?_⟩
  intro k hk
  obtain ⟨hsupp, hpoint, hbilinear, hmain⟩ := hs k hk
  obtain ⟨hH, hz₀, hzm, hTD⟩ := dyadic_level_data (hK.trans hk)
  have hlower := switchedMainTerm_implies_weighted_lower hH hz₀ hzm hTD hsupp hmain
  refine ⟨⟨hsupp, hpoint⟩, ?_, ?_⟩
  · simpa only [coefficient_eq_frozen] using hbilinear
  · simpa only [coefficient_eq_frozen, rawWeight, switchWeight_eq_frozen]
      using hlower

end
end Dyadic2k.RI
