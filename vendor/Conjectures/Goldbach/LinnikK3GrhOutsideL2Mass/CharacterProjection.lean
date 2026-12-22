import Mathlib
import Conjectures.Goldbach.LinnikK3GrhOutsideL2Mass.SteppedParseval
import Conjectures.Goldbach.LinnikK3GrhOutsideL2Mass.CharacterWindows

open Finset MeasureTheory
open scoped BigOperators

namespace LinnikK3Outside.SteppedVariance

noncomputable section

-- Finite character Parseval from SingleNGallagherMajorArcGrh.
private lemma A_normsq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [Complex.mul_conj']
  push_cast
  rfl

/-- Parseval on the character group, for functions supported on the units. -/
private lemma A_char_parseval (q : ℕ) [NeZero q] (f : ZMod q → ℂ)
    (hf : ∀ x : ZMod q, ¬ IsUnit x → f x = 0) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ x : ZMod q, χ x * f x‖ ^ 2 =
      (Nat.totient q : ℝ) * ∑ x : ZMod q, ‖f x‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.ofReal_pow, A_normsq]
  calc ∑ χ : DirichletCharacter ℂ q, (∑ x : ZMod q, χ x * f x) *
        (starRingEnd ℂ) (∑ y : ZMod q, χ y * f y)
      = ∑ χ : DirichletCharacter ℂ q, ∑ x : ZMod q, ∑ y : ZMod q,
          (χ x * f x) * (starRingEnd ℂ) (χ y * f y) := by
        refine Finset.sum_congr rfl (fun χ _ => ?_)
        rw [map_sum, Finset.sum_mul_sum]
    _ = ∑ x : ZMod q, ∑ y : ZMod q, ∑ χ : DirichletCharacter ℂ q,
          (χ x * f x) * (starRingEnd ℂ) (χ y * f y) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_comm]
    _ = ∑ x : ZMod q, ∑ y : ZMod q,
          if y = x then (Nat.totient q : ℂ) * (f x * (starRingEnd ℂ) (f x)) else 0 := by
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
        by_cases hy : IsUnit y
        · have hterm : ∀ χ : DirichletCharacter ℂ q,
              (χ x * f x) * (starRingEnd ℂ) (χ y * f y) =
                (f x * (starRingEnd ℂ) (f y)) * (χ y⁻¹ * χ x) := by
            intro χ
            have hnorm : ‖χ y‖ = 1 := by
              have := χ.unit_norm_eq_one hy.unit
              simpa using this
            have hinv : χ y⁻¹ = (starRingEnd ℂ) (χ y) := by
              have h1 : χ y⁻¹ * χ y = 1 := by
                rw [← map_mul, ZMod.inv_mul_of_unit y hy, map_one]
              have h2 : (starRingEnd ℂ) (χ y) * χ y = 1 := by
                rw [mul_comm, Complex.mul_conj', hnorm]
                simp
              have hne : χ y ≠ 0 := by
                intro h0
                rw [h0] at hnorm
                simp at hnorm
              exact mul_right_cancel₀ hne (h1.trans h2.symm)
            rw [map_mul, hinv]
            ring
          simp only [hterm]
          rw [← Finset.mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hy x]
          by_cases hxy : y = x
          · subst hxy
            simp
            ring
          · simp [hxy]
        · have hy0 : f y = 0 := hf y hy
          by_cases hxy : y = x
          · subst hxy
            simp [hy0]
          · simp [hxy, hy0]
    _ = (Nat.totient q : ℂ) * ∑ x : ZMod q, f x * (starRingEnd ℂ) (f x) := by
        simp [Finset.mul_sum]

-- Elementary totient ratio from DeepThreeQuartersFromFareyError.
private lemma prod_ratio_le_card_add_one :
    ∀ S : Finset ℕ, (∀ p ∈ S, 2 ≤ p) →
      ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) ≤ (S.card : ℝ) + 1 := by
  intro S
  induction S using Finset.strongInductionOn with
  | _ S IH =>
    intro hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨m, hmS, hmax⟩ : ∃ m, m ∈ S ∧ ∀ p ∈ S, p ≤ m :=
        ⟨S.max' hne, Finset.max'_mem S hne, fun p hp => Finset.le_max' S p hp⟩
      have h2m : 2 ≤ m := hS m hmS
      have hmcast : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2m
      have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
      have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
      have hcard : S.card ≤ m - 1 := by
        have hsub : S ⊆ Finset.Icc 2 m := fun p hp =>
          Finset.mem_Icc.mpr ⟨hS p hp, hmax p hp⟩
        have h1 := Finset.card_le_card hsub
        rw [Nat.card_Icc] at h1
        omega
      have hkey : ((m : ℝ) / ((m : ℝ) - 1)) * (S.card : ℝ) ≤ (S.card : ℝ) + 1 := by
        have hr : (S.card : ℝ) ≤ (m : ℝ) - 1 := by
          have h2 : (S.card : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hcard
          have h3 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          linarith
        have hsplit : ((m : ℝ) / ((m : ℝ) - 1)) * (S.card : ℝ)
            = (S.card : ℝ) + (S.card : ℝ) / ((m : ℝ) - 1) := by
          field_simp [hm1.ne']
          ring
        have h4 : (S.card : ℝ) / ((m : ℝ) - 1) ≤ 1 := (div_le_one hm1).mpr hr
        rw [hsplit]
        linarith
      have hIH : ∏ p ∈ S.erase m, ((p : ℝ) / ((p : ℝ) - 1))
          ≤ ((S.erase m).card : ℝ) + 1 :=
        IH (S.erase m) (Finset.erase_ssubset hmS)
          (fun p hp => hS p (Finset.mem_of_mem_erase hp))
      calc ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1))
          = (∏ p ∈ S.erase m, ((p : ℝ) / ((p : ℝ) - 1))) * ((m : ℝ) / ((m : ℝ) - 1)) :=
            (Finset.prod_erase_mul S (fun p => (p : ℝ) / ((p : ℝ) - 1)) hmS).symm
        _ = ((m : ℝ) / ((m : ℝ) - 1)) * ∏ p ∈ S.erase m, ((p : ℝ) / ((p : ℝ) - 1)) := by
            ring
        _ ≤ ((m : ℝ) / ((m : ℝ) - 1)) * (((S.erase m).card : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hIH (div_pos hm0 hm1).le
        _ = ((m : ℝ) / ((m : ℝ) - 1)) * (S.card : ℝ) := by
            have h1 : 1 ≤ S.card := Finset.one_le_card.mpr ⟨m, hmS⟩
            rw [Finset.card_erase_of_mem hmS, Nat.cast_sub h1]
            ring
        _ ≤ (S.card : ℝ) + 1 := hkey

private lemma one_le_prod_pred :
    ∀ S : Finset ℕ, (∀ p ∈ S, 2 ≤ p) → (1 : ℝ) ≤ ∏ p ∈ S, ((p : ℝ) - 1) := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | @insert a s ha ih =>
    intro hS
    rw [Finset.prod_insert ha]
    have h2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hS a (Finset.mem_insert_self a s)
    nlinarith [ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))]

theorem totient_ratio_le (q : ℕ) (hq : 1 ≤ q) :
    (q : ℝ) / (Nat.totient q : ℝ) ≤ 1 + Real.log q / Real.log 2 := by
  have hqpos : 0 < q := by omega
  have hmem : ∀ p ∈ q.primeFactors, 2 ≤ p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).two_le
  have hphi : (Nat.totient q : ℝ) ≠ 0 := by
    have h1 : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hqpos
    exact h1.ne'
  have hB1 : (1 : ℝ) ≤ ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) :=
    one_le_prod_pred q.primeFactors hmem
  have hB : (∏ p ∈ q.primeFactors, ((p : ℝ) - 1)) ≠ 0 :=
    (ne_of_gt (lt_of_lt_of_le zero_lt_one hB1))
  have hpred : ∀ p ∈ q.primeFactors, ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 :=
    fun p hp => by rw [Nat.cast_sub (by have := hmem p hp; omega), Nat.cast_one]
  have heq : (∏ p ∈ q.primeFactors, ((p - 1 : ℕ) : ℝ))
      = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := Finset.prod_congr rfl hpred
  have hcast : (Nat.totient q : ℝ) * ∏ p ∈ q.primeFactors, (p : ℝ)
      = (q : ℝ) * ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
    calc (Nat.totient q : ℝ) * ∏ p ∈ q.primeFactors, (p : ℝ)
        = ((Nat.totient q * ∏ p ∈ q.primeFactors, p : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_prod]
      _ = ((q * ∏ p ∈ q.primeFactors, (p - 1) : ℕ) : ℝ) := by
          rw [Nat.totient_mul_prod_primeFactors]
      _ = (q : ℝ) * ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_prod, heq]
  have hmain : (q : ℝ) / (Nat.totient q : ℝ)
      = (∏ p ∈ q.primeFactors, (p : ℝ)) / (∏ p ∈ q.primeFactors, ((p : ℝ) - 1)) := by
    refine (div_eq_div_iff hphi hB).mpr ?_
    calc (q : ℝ) * ∏ p ∈ q.primeFactors, ((p : ℝ) - 1)
        = (Nat.totient q : ℝ) * ∏ p ∈ q.primeFactors, (p : ℝ) := hcast.symm
      _ = (∏ p ∈ q.primeFactors, (p : ℝ)) * (Nat.totient q : ℝ) := by ring
  have hpow : 2 ^ q.primeFactors.card ≤ q := by
    calc 2 ^ q.primeFactors.card = ∏ _ ∈ q.primeFactors, (2 : ℕ) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ q.primeFactors, p := Finset.prod_le_prod (fun p hp => hmem p hp)
      _ ≤ q := Nat.le_of_dvd hqpos (Nat.prod_primeFactors_dvd q)
  have hlog : (q.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (q : ℝ) := by
    have h1 : ((2 : ℝ) ^ q.primeFactors.card) ≤ (q : ℝ) := by
      have h1' : ((2 ^ q.primeFactors.card : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpow
      simpa using h1'
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    exact h2
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hcard : (q.primeFactors.card : ℝ) ≤ Real.log (q : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2).mpr hlog
  calc (q : ℝ) / (Nat.totient q : ℝ)
      = (∏ p ∈ q.primeFactors, (p : ℝ)) / (∏ p ∈ q.primeFactors, ((p : ℝ) - 1)) := hmain
    _ = ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
        rw [Finset.prod_div_distrib]
    _ ≤ (q.primeFactors.card : ℝ) + 1 := prod_ratio_le_card_add_one q.primeFactors hmem
    _ ≤ 1 + Real.log q / Real.log 2 := by linarith

open scoped Classical in
def model (d n : ℕ) : ℝ := if Nat.Coprime n d then (d : ℝ) / (d.totient : ℝ) else 0

def errorCoeff (d n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n - model d n

private lemma sum_over_classes {R : Type*} [Semiring R] (d : ℕ) [NeZero d] (I : Finset ℕ)
    (g : ZMod d → R) (f : ℕ → R) :
    (∑ r : ZMod d, g r * ∑ n ∈ I, if (n : ZMod d) = r then f n else 0) =
      ∑ n ∈ I, g (n : ZMod d) * f n := by
  classical
  simp_rw [mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_eq_single (n : ZMod d)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

private lemma class_count {d lo hi : ℕ} [NeZero d] (r : ZMod d) (hlo : lo ≤ hi) :
    |(d : ℝ) * (((Ioc lo hi).filter (fun n : ℕ => (n : ZMod d) = r)).card : ℝ) -
        ((hi - lo : ℕ) : ℝ)| ≤ d := by
  classical
  let S := (Ioc lo hi).filter (fun n : ℕ => (n : ZMod d) = r)
  let L := hi - lo
  let q := L / d
  have hd := NeZero.pos d
  have hdiv := Nat.mod_add_div L d
  have hrem := Nat.mod_lt L hd
  have hmul : d * q ≤ L := by dsimp [q]; omega
  have hgap : L < d * q + d := by dsimp [q]; omega
  have htop : S.card ≤ q + 1 := by
    refine le_trans (Finset.card_le_card_of_injOn (fun n => (n - lo - 1) / d)
      (s := S) (t := range (q + 1)) ?_ ?_) (by simp)
    · intro n hn
      have hn' := mem_Ioc.mp (mem_filter.mp hn).1
      apply mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul hd).mpr
      dsimp [L] at hgap
      rw [Nat.add_mul, one_mul, mul_comm q]
      omega
    · intro x hx y hy he
      obtain ⟨hx', hxr⟩ := mem_filter.mp (mem_coe.mp hx)
      obtain ⟨hy', hyr⟩ := mem_filter.mp (mem_coe.mp hy)
      have hxl := (mem_Ioc.mp hx').1
      have hyl := (mem_Ioc.mp hy').1
      have hxd := Nat.mod_add_div (x - lo - 1) d
      have hyd := Nat.mod_add_div (y - lo - 1) d
      have hmod : Nat.ModEq d (x - lo - 1) (y - lo - 1) := by
        have heq := hxr.trans hyr.symm
        apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
        rw [Nat.cast_sub (by omega : 1 ≤ x - lo), Nat.cast_sub (by omega : 1 ≤ y - lo),
          Nat.cast_sub hxl.le, Nat.cast_sub hyl.le, heq]
      change Nat.mod (x - lo - 1) d = Nat.mod (y - lo - 1) d at hmod
      change (x - lo - 1) / d = (y - lo - 1) / d at he
      change Nat.mod (x - lo - 1) d + d * ((x - lo - 1) / d) = x - lo - 1 at hxd
      change Nat.mod (y - lo - 1) d + d * ((y - lo - 1) / d) = y - lo - 1 at hyd
      rw [he, hmod, hyd] at hxd
      omega
  have hbot : q ≤ S.card := by
    let b := (r - ((lo + 1 : ℕ) : ZMod d)).val
    have hb : b < d := ZMod.val_lt _
    have hc : (((lo + 1 + b : ℕ) : ZMod d)) = r := by
      rw [Nat.cast_add]
      change (((lo + 1 : ℕ) : ZMod d)) + ((r - ((lo + 1 : ℕ) : ZMod d)).val : ZMod d) = r
      rw [ZMod.natCast_val, ZMod.cast_id]
      abel
    have hh := Finset.card_le_card_of_injOn (fun j => lo + 1 + b + d * j)
      (s := range q) (t := S)
      (fun j hj => by
        have hj' : j + 1 ≤ q := mem_range.mp hj
        have h1 := Nat.mul_le_mul_left d hj'
        rw [Nat.mul_succ] at h1
        apply mem_filter.mpr
        refine ⟨mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩
        · change lo < lo + 1 + b + d * j
          omega
        · change lo + 1 + b + d * j ≤ hi
          dsimp [L] at hmul
          omega
        · change (((lo + 1 + b + d * j : ℕ) : ZMod d)) = r
          rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, hc])
      (fun j _ k _ he => by
        change lo + 1 + b + d * j = lo + 1 + b + d * k at he
        exact Nat.eq_of_mul_eq_mul_left hd (by omega))
    simpa using hh
  have hbotR : (q : ℝ) ≤ S.card := by exact_mod_cast hbot
  have htopR : (S.card : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast htop
  have hmulR : (d : ℝ) * (q : ℝ) ≤ (L : ℝ) := by exact_mod_cast hmul
  have hgapR : (L : ℝ) ≤ (d : ℝ) * (q : ℝ) + (d : ℝ) := by exact_mod_cast hgap.le
  change |(d : ℝ) * (S.card : ℝ) - (L : ℝ)| ≤ (d : ℝ)
  apply abs_le.mpr
  constructor <;> nlinarith only [hmulR, hgapR,
    mul_le_mul_of_nonneg_left hbotR (Nat.cast_nonneg (α := ℝ) d),
    mul_le_mul_of_nonneg_left htopR (Nat.cast_nonneg (α := ℝ) d)]

private lemma sum_character (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) :
    (∑ r : ZMod d, χ r) = if χ = 1 then (d.totient : ℂ) else 0 := by
  classical
  by_cases hχ : χ = 1
  · subst χ
    rw [ite_eq_left rfl, ← ZMod.card_units_eq_totient d]
    exact MulChar.sum_one_eq_card_units
  · rw [ite_eq_right hχ]
    exact MulChar.sum_eq_zero_of_ne_one hχ

set_option maxHeartbeats 800000 in
/-- At one endpoint the unit-residue energy is a character average plus the count discrepancy. -/
theorem window_energy (N d H s : ℕ) [NeZero d] (hN : 100 ≤ N)
    (hh : d * H ≤ N) (hH : 0 < H) (hs : s < N + d * H) :
    ∑ r : ZMod d, (window N d H (errorCoeff d) s r) ^ 2 ≤
      3 / (d.totient : ℝ) * (∑ χ : DirichletCharacter ℂ d, ‖charWindow χ N (d * H) s‖ ^ 2) +
        3 * (d : ℝ) * ((d : ℝ) / (d.totient : ℝ)) ^ 2 + 48 * Real.log (N : ℝ) ^ 4 := by
  classical
  let lo := s - d * H
  let hi := min s N
  let I := Ioc lo hi
  let L : ℕ := hi - lo
  let v := fun n : ℕ => ArithmeticFunction.vonMangoldt n
  let P (r : ZMod d) : ℝ := ∑ n ∈ I, if (n : ZMod d) = r then v n else 0
  let c (r : ZMod d) := (I.filter (fun n : ℕ => (n : ZMod d) = r)).card
  let φ : ℝ := d.totient
  have hd := NeZero.pos d
  have hdN : d ≤ N := (Nat.le_mul_of_pos_right d hH).trans hh
  have hφ : 0 < φ := by dsimp [φ]; exact_mod_cast (Nat.totient_pos.mpr hd)
  let A (r : ZMod d) := if IsUnit r then P r - (L : ℝ) / φ else 0
  let D (r : ZMod d) := if IsUnit r then 0 else P r
  let T (r : ZMod d) := if IsUnit r then ((L : ℝ) - (d : ℝ) * (c r : ℝ)) / φ else 0
  have hlo : lo ≤ hi := le_min (Nat.sub_le _ _) (by dsimp [lo]; omega)
  have hf (r : ZMod d) : window N d H (errorCoeff d) s r = A r + D r + T r := by
    unfold window
    have hI : ((Icc 1 N).filter (fun n => n ≤ s ∧ s < n + d * H ∧ (n : ZMod d) = r)) =
        I.filter (fun n : ℕ => (n : ZMod d) = r) := by
      ext n
      simp only [I, hi, lo, mem_filter, mem_Icc, mem_Ioc, le_min_iff]
      constructor
      · rintro ⟨⟨hn, hnN⟩, hns, hsn, hr⟩
        exact ⟨⟨by omega, hns, hnN⟩, hr⟩
      · rintro ⟨⟨hlo', hns, hnN⟩, hr⟩
        exact ⟨⟨by omega, hnN⟩, hns, by omega, hr⟩
    rw [← sum_filter, hI]
    simp only [errorCoeff, sum_sub_distrib]
    have hm : ∑ n ∈ I.filter (fun n : ℕ => (n : ZMod d) = r), model d n =
        if IsUnit r then (c r : ℝ) * ((d : ℝ) / φ) else 0 := by
      calc
        _ = ∑ n ∈ I.filter (fun n : ℕ => (n : ZMod d) = r), (if IsUnit r then (d : ℝ) / φ else 0) := by
          refine sum_congr rfl fun n hn => ?_
          have he := (mem_filter.mp hn).2
          simp only [model, ← ZMod.isUnit_iff_coprime, he, φ]
        _ = _ := by split_ifs <;> simp [c, nsmul_eq_mul]
    rw [hm]
    have hv : ∑ n ∈ I.filter (fun n : ℕ => (n : ZMod d) = r), v n = P r := sum_filter _ _
    change (∑ n ∈ I.filter (fun n : ℕ => (n : ZMod d) = r), v n) - _ = _
    rw [hv]
    simp only [A,D,T]
    split_ifs <;> ring
  have hA_nu : ∀ r, ¬ IsUnit r → ((A r : ℝ) : ℂ) = 0 := fun r hr => by simp [A,hr]
  have htw (χ : DirichletCharacter ℂ d) :
      (∑ r : ZMod d, χ r * ((A r : ℝ) : ℂ)) = charWindow χ N (d * H) s := by
    have hid (r : ZMod d) : χ r * ((A r : ℝ) : ℂ) =
        χ r * ((P r : ℝ) : ℂ) - χ r * (((L : ℝ) / φ : ℝ) : ℂ) := by
      by_cases h : IsUnit r
      · simp [A, h, mul_sub]
      · simp [A, h, MulChar.map_nonunit χ h]
    simp_rw [hid, sum_sub_distrib, ← sum_mul]
    have hsP (r : ZMod d) : ((P r : ℝ) : ℂ) =
        ∑ n ∈ I, if (n : ZMod d) = r then (v n : ℂ) else 0 := by
      unfold P
      push_cast
      exact sum_congr rfl fun n _ => by split_ifs <;> simp
    simp_rw [hsP]
    rw [sum_over_classes]
    rw [sum_character]
    change _ = ∑ n ∈ I, centered χ n
    rw [show (∑ n ∈ I, centered χ n) =
        (∑ n ∈ I, χ (n : ZMod d) * (v n : ℂ)) - (if χ = 1 then (L : ℂ) else 0) by
      simp only [centered, sum_sub_distrib]
      by_cases hχ : χ = 1 <;> simp [hχ, v, I, L, nsmul_eq_mul]]
    by_cases hχ : χ = 1
    · simp only [hχ, ite_true, Complex.ofReal_div, Complex.ofReal_natCast]
      have hφC : (d.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd).ne'
      dsimp only [φ]
      push_cast
      congr 1
      field_simp
    · simp [hχ]
  have hsumA : ∑ r : ZMod d, (A r) ^ 2 =
      (∑ χ : DirichletCharacter ℂ d, ‖charWindow χ N (d * H) s‖ ^ 2) / φ := by
    apply (eq_div_iff hφ.ne').mpr
    have h := A_char_parseval d (fun r => ((A r : ℝ) : ℂ)) hA_nu
    simp only [htw, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
    exact (mul_comm _ _).trans h.symm
  have hsumT : ∑ r : ZMod d, (T r) ^ 2 ≤ (d : ℝ) * ((d : ℝ) / φ) ^ 2 := by
    calc
      _ ≤ ∑ _r : ZMod d, ((d : ℝ) / φ) ^ 2 := by
        refine sum_le_sum fun r _ => ?_
        dsimp only [T]
        split_ifs
        · rw [← sq_abs (_ / _), abs_div, abs_of_pos hφ]
          apply pow_le_pow_left₀ (by positivity)
          apply div_le_div_of_nonneg_right _ hφ.le
          rw [abs_sub_comm]
          exact class_count (lo := lo) (hi := hi) r hlo
        · simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using sq_nonneg ((d : ℝ) / φ)
      _ = _ := by simp [ZMod.card, nsmul_eq_mul]
  let W := ∑ n ∈ (Icc 1 (4 * N)).filter (fun n => ¬ Nat.Coprime n d), v n
  have hD (r : ZMod d) : 0 ≤ D r := by
    dsimp only [D, P]
    split_ifs
    · rfl
    · exact sum_nonneg fun n _ => by split_ifs <;> first | exact ArithmeticFunction.vonMangoldt_nonneg | exact le_rfl
  have hsumD0 : ∑ r : ZMod d, D r ≤ W := by
    have hD' (r : ZMod d) : D r = ∑ n ∈ I,
        if (n : ZMod d) = r then (if IsUnit (n : ZMod d) then 0 else v n) else 0 := by
      simp only [D,P]
      split_ifs with hr
      · symm
        exact sum_eq_zero fun n _ => by
          by_cases hu : (n : ZMod d) = r
          · simp [hu, hr]
          · simp [hu]
      · refine sum_congr rfl fun n _ => ?_
        by_cases hu : (n : ZMod d) = r <;> simp [hu, hr]
    simp_rw [hD']
    have hid := sum_over_classes d I (fun _ => (1 : ℝ)) (fun n => if IsUnit (n : ZMod d) then 0 else v n)
    simp only [one_mul] at hid
    rw [hid]
    have hid' (n : ℕ) : (if IsUnit (n : ZMod d) then 0 else v n) =
        if ¬ Nat.Coprime n d then v n else 0 := by
      by_cases h : Nat.Coprime n d
      · simp [h, (ZMod.isUnit_iff_coprime n d).mpr h]
      · have hu : ¬IsUnit (n : ZMod d) := fun hu => h ((ZMod.isUnit_iff_coprime n d).mp hu)
        simp [h, hu]
    simp_rw [hid', ← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    intro n hn
    obtain ⟨hnI, hnpr⟩ := mem_filter.mp hn
    have ⟨hl, hu⟩ := mem_Ioc.mp hnI
    have huN := hu.trans (min_le_right s N)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hnpr⟩
  have hW := euler_loss_sum_le hN hd hdN
  have hDsum : ∑ r : ZMod d, (D r) ^ 2 ≤ 16 * Real.log (N : ℝ) ^ 4 := by
    have hDn : 0 ≤ ∑ r : ZMod d, D r := sum_nonneg fun r _ => hD r
    calc
      _ ≤ (∑ r : ZMod d, D r) ^ 2 := by
        rw [pow_two, sum_mul]
        refine sum_le_sum fun r _ => ?_
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (single_le_sum (fun x _ => hD x) (mem_univ r)) (hD r)
      _ ≤ (4 * Real.log (N : ℝ) ^ 2) ^ 2 :=
        pow_le_pow_left₀ hDn (hsumD0.trans hW) 2
      _ = _ := by ring
  have hsq (r : ZMod d) : (window N d H (errorCoeff d) s r) ^ 2 ≤
      3 * (A r) ^ 2 + 3 * (D r) ^ 2 + 3 * (T r) ^ 2 := by
    rw [hf r]
    nlinarith only [sq_nonneg (A r - D r), sq_nonneg (A r - T r), sq_nonneg (D r - T r)]
  have hh' := sum_le_sum (s := (univ : Finset (ZMod d))) fun r _ => hsq r
  simp only [sum_add_distrib, ← mul_sum] at hh'
  rw [hsumA] at hh'
  dsimp only [φ] at hh' hsumT
  refine hh'.trans ?_
  calc
    _ ≤ 3 * ((∑ χ : DirichletCharacter ℂ d, ‖charWindow χ N (d * H) s‖ ^ 2) /
          (d.totient : ℝ)) + 3 * (16 * Real.log (N : ℝ) ^ 4) +
          3 * ((d : ℝ) * ((d : ℝ) / (d.totient : ℝ)) ^ 2) :=
      (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hDsum (by norm_num)))
        (mul_le_mul_of_nonneg_left hsumT (by norm_num)))
    _ = _ := by ring

end

end LinnikK3Outside.SteppedVariance
