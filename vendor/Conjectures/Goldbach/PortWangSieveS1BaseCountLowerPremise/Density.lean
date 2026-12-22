import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Prefixes
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.UpperWeights
import Mathlib

section

/-! Facts about the target-dependent prime sets and fixed sieve exponents. -/
noncomputable section
namespace WangSieve

open Finset Filter

theorem primeSet_mem {a : ℝ} {N p : ℕ} :
    p ∈ primeSet a N ↔ p.Prime ∧ Odd p ∧ ¬p ∣ N ∧ (p:ℝ) ≤ (N:ℝ)^a := by
  simp only [primeSet, mem_filter, mem_range, Nat.lt_succ_iff, Nat.le_floor_iff
    (by positivity : 0 ≤ (N:ℝ)^a)]
  tauto

theorem primeSet_mono {a b : ℝ} {N : ℕ} (hN : 1 ≤ N) (hab : a ≤ b) :
    primeSet a N ⊆ primeSet b N := by
  intro p hp
  obtain ⟨hp,ho,hn,ha⟩ := primeSet_mem.mp hp
  exact primeSet_mem.mpr ⟨hp,ho,hn,ha.trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hN : (1:ℝ) ≤ N) hab)⟩

theorem band_mem {η a : ℝ} {N p : ℕ} :
    p ∈ band η a N ↔ p.Prime ∧ Odd p ∧ ¬p ∣ N ∧
      (N:ℝ)^η < p ∧ (p:ℝ) ≤ (N:ℝ)^a := by
  simp only [band, Finset.mem_sdiff, primeSet_mem]
  constructor
  · rintro ⟨⟨hp,ho,hn,ha⟩,h⟩
    exact ⟨hp,ho,hn,lt_of_not_ge fun he => h ⟨hp,ho,hn,he⟩,ha⟩
  · rintro ⟨hp,ho,hn,he,ha⟩
    exact ⟨⟨hp,ho,hn,ha⟩,fun h => he.not_ge h.2.2.2⟩

theorem band_info {η a : ℝ} {N p : ℕ} (hp : p ∈ band η a N) : p.Prime ∧ Odd p :=
  ⟨(band_mem.mp hp).1, (band_mem.mp hp).2.1⟩

theorem band_gt {η a : ℝ} {N p : ℕ} (hp : p ∈ band η a N) : p.Prime ∧ 2 < p := by
  obtain ⟨hpr,ho⟩ := band_info hp
  refine ⟨hpr, lt_of_le_of_ne hpr.two_le ?_⟩
  intro h
  subst p
  exact (by decide : ¬ Odd (2:ℕ)) ho

theorem band_disjoint (η a : ℝ) (N : ℕ) :
    Disjoint (primeSet η N) (band η a N) :=
  disjoint_left.mpr (fun _ hp hq => (mem_sdiff.mp hq).2 hp)

theorem band_union {η a : ℝ} {N : ℕ} (hN : 1 ≤ N) (hη : η ≤ a) :
    primeSet η N ∪ band η a N = primeSet a N := by
  ext p
  simp only [band, Finset.mem_union, Finset.mem_sdiff]
  exact ⟨fun h => h.elim (fun h => primeSet_mono hN hη h) And.left,
    fun h => or_iff_not_imp_left.mpr fun h' => ⟨h,h'⟩⟩

theorem primeSet_covers {N m : ℕ}
    (h : ∀ p ∈ primeSet (9/100) N, ¬p ∣ m) : hasSurvived N m := by
  intro p hp hb
  obtain ⟨_,hpr,h2,hN⟩ := mem_filter.mp hp
  exact h p (primeSet_mem.mpr ⟨hpr, hpr.odd_of_ne_two (by omega), hN,hb.le⟩)

theorem eventually_on_block {P : ℕ → Prop} (h : ∀ᶠ N : ℕ in atTop, P N) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2^k ≤ 2*N → P N := by
  obtain ⟨N₀, h₀⟩ := eventually_atTop.1 h
  have hd : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [hd.eventually_ge_atTop (2*N₀)] with k hk N hn
  exact h₀ _ (by omega)

theorem eventually_of_block {P : ℕ → Prop}
    (h : ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2^k ≤ 2*N → N ≤ 2^k → P N) :
    ∀ᶠ N : ℕ in atTop, P N := by
  obtain ⟨k₀, h₀⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (2^k₀ : ℕ), eventually_gt_atTop 0] with N hn hN
  let k := Nat.log 2 N
  have h1 : 2^k ≤ N := Nat.pow_log_le_self 2 hN.ne'
  have h2 : N ≤ 2^(k+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  apply h₀ (k+1) _ N _ h2
  · exact le_trans (Nat.le_log_of_pow_le (by decide : 1 < 2) hn) (Nat.le_succ _)
  · rw [pow_succ]
    omega

theorem cut_level {a b s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hgap : a*s < b) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^a <
      (⌊(N:ℝ)^b⌋₊ : ℝ)^(1/s) := by
  have hlim := (tendsto_rpow_atTop (sub_pos.mpr hgap)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlim.eventually_ge_atTop 2, eventually_ge_atTop 1] with N h2 hN
  change 2 ≤ (N:ℝ)^(b-a*s) at h2
  have h1 : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have h0 := zero_lt_one.trans_le h1
  have hpow := Real.one_le_rpow h1 (mul_nonneg ha hs.le)
  have hh : (N:ℝ)^(a*s) < ⌊(N:ℝ)^b⌋₊ := by
    have hb : 2 * (N:ℝ)^(a*s) ≤ (N:ℝ)^b := by
      have h := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (N:ℝ)^(a*s))
      rwa [← Real.rpow_add h0, sub_add_cancel] at h
    linarith only [hb, hpow, Nat.lt_floor_add_one ((N:ℝ)^b)]
  have h := Real.rpow_lt_rpow (by positivity) hh (by positivity : (0:ℝ) < 1/s)
  rwa [← Real.rpow_mul h0.le, show a*s*(1/s) = a by field_simp] at h

theorem band_cut {a b s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hgap : a*s < b) :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℝ, ∀ p ∈ band η a N,
      p < ⌈(⌊(N:ℝ)^b⌋₊ : ℝ)^(1/s)⌉₊ := by
  filter_upwards [cut_level ha hs hgap] with N hn η p hp
  exact Nat.lt_ceil.mpr ((band_mem.mp hp).2.2.2.2.trans_lt hn)

end WangSieve

end
end

section

/-! Logarithmic normalization of a moving prime cutoff. -/
noncomputable section
namespace WangSieve
open Filter
open scoped Topology

theorem floor_power_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => ⌊(N:ℝ)^a⌋₊) atTop atTop := by
  have h := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_atTop.2 ?_
  intro b
  filter_upwards [h.eventually_ge_atTop (b:ℝ)] with N hN
  exact Nat.le_floor hN

theorem log_floor_power {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => Real.log (⌊(N:ℝ)^a⌋₊ : ℝ) / Real.log N)
      atTop (𝓝 a) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro b hb
    have hgap : max b 0 * 1 < a := by simpa using max_lt hb ha
    filter_upwards [cut_level (le_max_right b 0) zero_lt_one hgap,
      eventually_gt_atTop 1] with N hn hN
    rw [div_one, Real.rpow_one] at hn
    have h1 : 1 < (N:ℝ) := by exact_mod_cast hN
    have h0 := zero_lt_one.trans h1
    have hlog := Real.log_lt_log (by positivity) hn
    rw [Real.log_rpow h0] at hlog
    exact (lt_div_iff₀ (Real.log_pos h1)).mpr
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_pos h1).le).trans_lt hlog)
  · intro b hb
    filter_upwards [(floor_power_tendsto ha).eventually_ge_atTop 1,
      eventually_gt_atTop 1] with N hn hN
    have h1 : 1 < (N:ℝ) := by exact_mod_cast hN
    have h0 := zero_lt_one.trans h1
    have hp : (0:ℝ) < ⌊(N:ℝ)^a⌋₊ := by exact_mod_cast hn
    have hlog := Real.log_le_log hp (Nat.floor_le (by positivity))
    rw [Real.log_rpow h0] at hlog
    exact (div_lt_iff₀ (Real.log_pos h1)).mpr
      (hlog.trans_lt (mul_lt_mul_of_pos_right hb (Real.log_pos h1)))

theorem floor_power_above_log {a : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, max 3 ⌊Real.log N⌋₊ ≤ ⌊(N:ℝ)^a⌋₊ := by
  have h := (isLittleO_log_rpow_rpow_atTop 1 ha).bound zero_lt_one
  filter_upwards [(floor_power_tendsto ha).eventually_ge_atTop 3,
    tendsto_natCast_atTop_atTop.eventually h] with N hn hp
  refine max_le hn (Nat.floor_mono ?_)
  simpa only [Real.rpow_one, one_mul, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_natCast_nonneg _), abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) a)]
    using hp

end WangSieve

end
end

section

/-! Sizes and disjoint supports of the four exceptional initial products. -/
noncomputable section
namespace WangSieve
open Finset
open WangS1 (bad bin)

theorem repairExp_bounds (i : Fin 4) :
    1/100000 < repairExp i ∧ repairExp i < 26/1000 := by
  fin_cases i <;> norm_num [repairExp]

theorem repairBudget (i : Fin 4) :
    1/100000 + (markExp i + (3*repairExp i + 1/10000)) ≤ (5299/10000:ℝ) := by
  fin_cases i <;> norm_num [repairExp, markExp]

theorem bin_mono (k : ℕ) {p q : ℕ} (hpq : p ≤ q) : bin k p ≤ bin k q := by
  apply min_le_min le_rfl
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Nat.succ_le_succ (Nat.log_mono_right hpq))) (Nat.cast_nonneg _)

theorem bad_bin_lower {k : ℕ} {i : Fin 4} {s : Finset ℕ} (hb : bad k i s)
    {r : ℕ} (hr : r ∈ s) :
    (if i.val = 2 then 27/1000 else 54633/100000 - markExp i) ≤ bin k r := by
  have h := hb.2.2.2
  fin_cases i
  · norm_num at h
    norm_num [markExp]
    linarith only [(h r hr).1]
  · norm_num at h
    rcases h r hr with h' | h' <;> norm_num [markExp] <;> linarith only [h'.1]
  · norm_num at h
    obtain ⟨p,q,_,_,hall,hl,_,hp,_⟩ := h
    norm_num [markExp]
    by_cases hrp : r = p
    · subst r
      linarith only [hp]
    by_cases hrq : r = q
    · subst r
      linarith only [hl]
    rcases hall r (mem_erase.mpr ⟨hrq, mem_erase.mpr ⟨hrp,hr⟩⟩) with h' | h' <;>
      linarith only [h'.1]
  · norm_num at h
    rcases h r hr with h' | h' <;> norm_num [markExp] <;> linarith only [h'.1]

theorem bad_bin_le {k : ℕ} {i : Fin 4} {s : Finset ℕ} (hb : bad k i s) :
    ∑ r ∈ s, bin k r ≤ markExp i := by
  obtain ⟨p,q,⟨hp,hq,hmin,hn⟩,hs⟩ := hb.2.2.1
  have hpq := bin_mono k (hmin q (mem_erase.mp hq).2)
  rw [← add_sum_erase _ _ hp]
  by_cases h2 : i.val = 2
  · have h9 : WangS1.rightNine k s := by
      simpa only [h2, show (2:ℕ) ≠ 0 by decide, show (2:ℕ) ≠ 1 by decide,
        ite_true, ite_false] using hb.2.2.2
    obtain ⟨p', q', hpr, _, _, hl, _⟩ := h9
    obtain ⟨_, he⟩ := WangS1.finalPair_unique
      (show WangS1.finalPair s p q from ⟨hp,hq,hmin,hn⟩) hpr
    subst q'
    norm_num [markExp, h2]
    linarith only [hpq, hl, hs]
  · have hl := bad_bin_lower hb hp
    rw [ite_eq_right h2] at hl
    linarith only [hpq, hl, hs]

theorem bad_bin_min {k : ℕ} {i : Fin 4} {s : Finset ℕ} (hb : bad k i s)
    {r : ℕ} (hr : r ∈ s) : 27/1000 ≤ bin k r := by
  refine le_trans ?_ (bad_bin_lower hb hr)
  fin_cases i <;> norm_num [markExp]

theorem cast_le_pow_bin {k p : ℕ} (hk : 0 < k)
    (h : (p:ℝ) ≤ (2^k:ℝ) ^ (9/100 : ℝ)) :
    (p:ℝ) ≤ ((2^k:ℕ):ℝ) ^ bin k p := by
  rw [Nat.cast_pow, Nat.cast_ofNat, bin]
  rcases min_choice ((9:ℝ)/100) (((Nat.log 2 p + 1:ℕ):ℝ) / k) with he | he
  · rw [he]; exact h
  · rw [he, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      mul_div_cancel₀ _ (show (k:ℝ) ≠ 0 by positivity), Real.rpow_natCast]
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le

theorem bad_prod_le {k : ℕ} {i : Fin 4} {s : Finset ℕ} (hk : 0 < k)
    (hb : bad k i s) : s.prod id ≤ markLevel i k := by
  have h1 : 1 ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast (Nat.one_le_pow k 2 (by decide))
  apply Nat.le_floor
  rw [Nat.cast_prod]
  refine le_trans (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
    (fun p hp => cast_le_pow_bin hk (hb.2.1 p hp))) ?_
  rw [← Real.rpow_sum_of_pos (zero_lt_one.trans_le h1)]
  exact Real.rpow_le_rpow_of_exponent_le h1 (bad_bin_le hb)

theorem bad_prime_lower {k : ℕ} {i : Fin 4} {s : Finset ℕ} (hk : 1000 ≤ k)
    (hb : bad k i s) {p : ℕ} (hp : p ∈ s) (hp0 : p ≠ 0) :
    ((2^k:ℕ):ℝ) ^ (26/1000:ℝ) ≤ p := by
  have hkR : (1000:ℝ) ≤ k := by exact_mod_cast hk
  have hl := (bad_bin_min hb hp).trans (min_le_right _ _)
  rw [le_div_iff₀ (by linarith : (0:ℝ) < k), Nat.cast_add, Nat.cast_one] at hl
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ (2:ℝ)^((Nat.log 2 p : ℕ):ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hkR, hl])
    _ ≤ p := by rw [Real.rpow_natCast]; exact_mod_cast Nat.pow_log_le_self 2 hp0

end WangSieve

end
end

section

/-! Uniform bounds on the supports of the ordinary and repair sieve weights. -/
noncomputable section
namespace WangSieve
open Finset

theorem dyadic_one (k : ℕ) : (1:ℝ) ≤ ((2^k:ℕ):ℝ) :=
  by exact_mod_cast (Nat.one_le_pow k 2 (by decide))

theorem lowerLevel_budget {k N : ℕ} (hu : N ≤ 2^k) :
    smallLevel N * lowerLevel N ≤ totalLevel k := by
  have h1 := dyadic_one k
  have h0 := zero_lt_one.trans_le h1
  have hn : (N:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast hu
  apply Nat.le_floor
  rw [Nat.cast_mul]
  calc
    _ ≤ ((2^k:ℕ):ℝ)^(1/100000:ℝ) * ((2^k:ℕ):ℝ)^(54632/100000:ℝ) :=
      mul_le_mul ((Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow (by positivity) hn
        (by norm_num))) ((Nat.floor_le (by positivity)).trans
        (Real.rpow_le_rpow (by positivity) hn (by norm_num))) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add h0]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

theorem upperLevel_le {N : ℕ} (hN : 1 ≤ N) : upperLevel N ≤ lowerLevel N :=
  Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hN : (1:ℝ) ≤ N) (by norm_num))

theorem repairLevel_budget {k N : ℕ} (hu : N ≤ 2^k) (i : Fin 4) :
    smallLevel N * (markLevel i k * repairLevel i N) ≤
      ⌊((2^k:ℕ):ℝ)^(5299/10000:ℝ)⌋₊ := by
  have h1 := dyadic_one k
  have h0 := zero_lt_one.trans_le h1
  have hn : (N:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast hu
  have hr : 0 ≤ 3 * repairExp i + 1/10000 := by linarith [(repairExp_bounds i).1]
  apply Nat.le_floor
  rw [Nat.cast_mul, Nat.cast_mul]
  calc
    _ ≤ ((2^k:ℕ):ℝ)^(1/100000:ℝ) *
        (((2^k:ℕ):ℝ)^markExp i * ((2^k:ℕ):ℝ)^(3*repairExp i + 1/10000)) :=
      mul_le_mul ((Nat.floor_le (by positivity)).trans
        (Real.rpow_le_rpow (by positivity) hn (by norm_num)))
        (mul_le_mul (Nat.floor_le (by positivity))
          ((Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow (by positivity) hn hr))
          (by positivity) (by positivity)) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add h0, ← Real.rpow_add h0]
      exact Real.rpow_le_rpow_of_exponent_le h1 (repairBudget i)

theorem repairLevel_total {k N : ℕ} (hu : N ≤ 2^k) (i : Fin 4) :
    smallLevel N * (markLevel i k * repairLevel i N) ≤ totalLevel k :=
  (repairLevel_budget hu i).trans
    (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (dyadic_one k) (by norm_num)))

theorem repairQ_sub {η : ℝ} {N : ℕ} (hN : 1 ≤ N) (i : Fin 4) :
    repairQ η i N ⊆ largeQ η N := by
  intro p hp
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
  exact mem_sdiff.mpr ⟨primeSet_mono hN
    (show repairExp i ≤ 9/100 by linarith [(repairExp_bounds i).2]) hp,hn⟩

theorem repairPrime_lt {η : ℝ} {k N : ℕ} (hk : 1000 ≤ k) (hu : N ≤ 2^k)
    {i : Fin 4} {s : Finset ℕ} (hs : s ∈ badSets (WangS1.bad k) i (largeQ η N))
    {q p : ℕ} (hq : q ∈ repairQ η i N) (hp : p ∈ s) :
    q < p := by
  have hpos : 1 < ((2^k:ℕ):ℝ) := by
    exact_mod_cast (Nat.one_lt_pow (by omega : k ≠ 0) (by decide : 1 < 2))
  have hr : 0 ≤ repairExp i := by linarith [(repairExp_bounds i).1]
  have hn : (N:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast hu
  obtain ⟨hsub,hb⟩ := mem_badSets.mp hs
  have hp0 := (band_info (hsub hp)).1.ne_zero
  refine (Nat.cast_lt (α := ℝ)).mp ?_
  calc
    (q:ℝ) ≤ (N:ℝ)^(repairExp i) := (band_mem.mp hq).2.2.2.2
    _ ≤ ((2^k:ℕ):ℝ)^repairExp i := Real.rpow_le_rpow (by positivity) hn hr
    _ < ((2^k:ℕ):ℝ)^(26/1000:ℝ) := Real.rpow_lt_rpow_of_exponent_lt hpos (repairExp_bounds i).2
    _ ≤ p := bad_prime_lower hk hb hp hp0

end WangSieve

end
end

section

/-! Continuity and exact arithmetic for the ordinary and exceptional sieve masses. -/

noncomputable section
namespace WangSieve
open Finset Filter
open scoped Topology

def densityLimit (a : ℝ) := 2 * Real.exp (-Real.eulerMascheroniConstant) / a

def upperThree : ℝ := 2 * Real.exp Real.eulerMascheroniConstant / 3

def cleanRate (f e : ℝ) :=
  f - e - (Real.exp e - 1 + e * Real.exp e) * (upperThree + e)

def repairRate (e : ℝ) (i : Fin 4) :=
  (densityLimit (repairExp i) + e) * (Real.exp e * ((badLimit i + e) * (upperThree + e)))

theorem upperThree_pos : 0 < upperThree := by unfold upperThree; positivity

theorem repairLimit_pos (i : Fin 4) : 0 < badLimit i := by
  fin_cases i <;> norm_num [badLimit]

theorem repairRate_zero (i : Fin 4) :
    repairRate 0 i = 4 * badLimit i / (3 * repairExp i) := by
  have h := (repairExp_bounds i).1
  have h' : 0 < repairExp i := by linarith
  have he := Real.exp_pos Real.eulerMascheroniConstant
  rw [repairRate, densityLimit, upperThree, Real.exp_zero, Real.exp_neg]
  field_simp
  ring

theorem repairLimit_total : (∑ i, repairRate 0 i) < (14/1000000 : ℝ) := by
  simp_rw [repairRate_zero]
  norm_num [Fin.sum_univ_succ, badLimit, repairExp]

structure Tolerance (f e : ℝ) : Prop where
  pos : 0 < e
  factor : 0 ≤ f - e
  rate : 0 ≤ cleanRate f e
  ordinary : 124758110 / 10000000 ≤ (densityLimit (9/100) - e) * cleanRate f e
  exceptional : (∑ i, repairRate e i) ≤ 14/1000000

theorem choose_tolerance {f : ℝ}
    (hm : 124758111 / 10000000 < densityLimit (9/100) * f) :
    ∃ e : ℝ, Tolerance f e := by
  have hd : 0 < densityLimit (9/100) := by unfold densityLimit; positivity
  have hf : 0 < f := pos_of_mul_pos_right (by linarith : 0 < densityLimit (9/100) * f) hd.le
  have hc : Continuous (cleanRate f) := by unfold cleanRate; fun_prop
  have hc0 : cleanRate f 0 = f := by simp [cleanRate]
  have ht : Continuous (fun e : ℝ => ∑ i, repairRate e i) := by unfold repairRate; fun_prop
  have ho : Continuous (fun e : ℝ => (densityLimit (9/100) - e) * cleanRate f e) := by fun_prop
  have h0 : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  have h₁ : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), e < f :=
    (gt_mem_nhds hf).filter_mono nhdsWithin_le_nhds
  have h₂ : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), 0 < cleanRate f e :=
    (hc.continuousAt.eventually (lt_mem_nhds (show 0 < cleanRate f 0 by rwa [hc0]))).filter_mono
      nhdsWithin_le_nhds
  have h₃ : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ),
      124758110 / 10000000 < (densityLimit (9/100) - e) * cleanRate f e := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    apply ho.continuousAt.eventually
    exact lt_mem_nhds (show 124758110 / 10000000 < (densityLimit (9/100) - 0) * cleanRate f 0 by
      rw [sub_zero, hc0]
      linarith)
  have h₄ : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), (∑ i, repairRate e i) < 14/1000000 :=
    (ht.continuousAt.eventually (gt_mem_nhds repairLimit_total)).filter_mono nhdsWithin_le_nhds
  obtain ⟨e, hpos, h₁, h₂, h₃, h₄⟩ := (h0.and (h₁.and (h₂.and (h₃.and h₄)))).exists
  exact ⟨e,hpos, sub_nonneg.mpr h₁.le, h₂.le, h₃.le, h₄.le⟩

end WangSieve

end
end

section

/-!
Uniform normalization with the full singular factor of the target.
Uses the Euler product and the logarithmic tail estimate of
FouvryIwaniec1983GoldbachUpperBound34over9, with the Mertens and twin
factors supplied there by logtrusoul's development (Apache-2.0).
-/

noncomputable section
namespace WangSieve
open Finset Filter Dyadic2k.RI
open Dyadic2k.P3star (twinFactor twinConstant twinFactor_multipliable)
open scoped Topology
open private FIGold.twinPart from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.UpperWeights
open private FIGold.twinPart_lower from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.UpperWeights
open private FIGold.corrPrimes from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.UpperWeights
open private FIGold.corrPart from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.UpperWeights
open private FIGold.corrPart_one from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.UpperWeights
open private FIGold.corr_split from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.UpperWeights
open private FIGold.corr_product from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.UpperWeights

theorem universal_half : 1/2 ≤ universal := by
  have hr : Tendsto (fun n : ℕ => range (n+1)) atTop atTop :=
    tendsto_atTop_finset_of_monotone
      (fun _ _ h => range_mono (Nat.succ_le_succ h)) (fun p => ⟨p,mem_range.mpr (by omega)⟩)
  have ht : Tendsto FIGold.twinPart atTop (𝓝 universal) :=
    twinFactor_multipliable.hasProd.comp hr
  exact ge_of_tendsto ht (Eventually.of_forall FIGold.twinPart_lower)

theorem sing_half (N : ℕ) : 1/2 ≤ sing N := sing_lower universal_half N

private theorem divisorFactor_eq {N : ℕ} (hn : 0 < N) :
    divisorFactor N = FIGold.corrPart N N := by
  have h :
      N.primeFactors.filter (2 < ·) = FIGold.corrPrimes N N := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,h2⟩ := mem_filter.mp hp
      obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
        (Nat.lt_succ_of_le (Nat.le_of_dvd hn hd)),hpr,hpr.odd_of_ne_two (by omega)⟩, hd⟩
    · intro hp
      obtain ⟨hx,hd⟩ := mem_filter.mp hp
      obtain ⟨_,hpr,ho⟩ := mem_filter.mp hx
      have h2 : 2 < p := lt_of_le_of_ne hpr.two_le (by
        rintro rfl
        exact (by decide : ¬Odd (2:ℕ)) ho)
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr,hd,hn.ne'⟩,h2⟩
  rw [divisorFactor,h]
  rfl

private def removed (a : ℝ) (N : ℕ) : Finset ℕ :=
  FIGold.corrPrimes N N \ FIGold.corrPrimes N ⌊(N:ℝ)^a⌋₊

private def tailFactor (a : ℝ) (N : ℕ) : ℝ :=
  ∏ p ∈ removed a N, ((p:ℝ)-1) / ((p:ℝ)-2)

private theorem tailFactor_one (a : ℝ) (N : ℕ) : 1 ≤ tailFactor a N := by
  apply one_le_prod₀
  intro p hp
  obtain ⟨_,hpr,ho⟩ := mem_filter.mp (mem_filter.mp (mem_sdiff.mp hp).1).1
  have h2 : 2 < p := lt_of_le_of_ne hpr.two_le (by
    rintro rfl
    exact (by decide : ¬Odd (2:ℕ)) ho)
  have h : (2:ℝ) < p := by exact_mod_cast h2
  exact (one_le_div (by linarith)).mpr (by linarith)

private theorem tailFactor_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (tailFactor a) atTop (𝓝 1) := by
  refine tendsto_order.2 ⟨fun _ h => Eventually.of_forall (fun N =>
    h.trans_le (tailFactor_one _ N)),?_⟩
  intro b hb
  filter_upwards [FIGold.upper_large_divisor_product (half_pos (sub_pos.mpr hb)),
    floor_power_above_log ha, eventually_gt_atTop 0] with N hu hlog hN
  refine lt_of_le_of_lt (hu (removed a N) ?_ ?_) (by linarith)
  · intro p hp
    obtain ⟨hx,hd⟩ := mem_filter.mp (mem_sdiff.mp hp).1
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hx).2.1,hd,hN.ne'⟩
  · intro p hp
    obtain ⟨hp,hnot⟩ := mem_sdiff.mp hp
    obtain ⟨hx,hd⟩ := mem_filter.mp hp
    obtain ⟨_,hpr⟩ := mem_filter.mp hx
    exact lt_of_not_ge (fun hle => hnot (mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hle.trans hlog)), hpr⟩, hd⟩))

def densityRatio (a : ℝ) (N : ℕ) : ℝ :=
  Real.log N * rosserDensityProduct (primeSet a N) / sing N

theorem densityRatio_tendsto {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    Tendsto (densityRatio a) atTop (𝓝 (densityLimit a)) := by
  have hc : 0 < universal := by linarith [universal_half]
  have ht : Tendsto
      (fun N : ℕ => Real.log (⌊(N:ℝ)^a⌋₊ : ℝ) * goldbachEulerProduct ⌊(N:ℝ)^a⌋₊)
      atTop (𝓝 (2 * Real.exp (-Real.eulerMascheroniConstant) * universal)) :=
    goldbachEulerProduct_log_tendsto.comp (floor_power_tendsto ha)
  have h := ((((log_floor_power ha).inv₀ ha.ne').mul ht).div_const universal).div
    (tailFactor_tendsto ha) one_ne_zero
  rw [show (a⁻¹ * (2 * Real.exp (-Real.eulerMascheroniConstant) * universal) / universal) / 1 =
    densityLimit a by unfold densityLimit; field_simp] at h
  refine h.congr' ?_
  filter_upwards [(floor_power_tendsto ha).eventually_ge_atTop 2,
    eventually_gt_atTop 1] with N hz hN
  let z := ⌊(N:ℝ)^a⌋₊
  have hn : 1 < (N:ℝ) := by exact_mod_cast hN
  have hz' : (1:ℝ) < z := by exact_mod_cast hz
  have hle : z ≤ N :=
    Nat.floor_le_of_le ((Real.rpow_le_rpow_of_exponent_le hn.le ha').trans_eq (Real.rpow_one _))
  have hd : divisorFactor N = FIGold.corrPart N z * tailFactor a N :=
    (divisorFactor_eq (by omega)).trans (FIGold.corr_split hle)
  have he : rosserDensityProduct (primeSet a N) =
      goldbachEulerProduct z * FIGold.corrPart N z := FIGold.corr_product _ _
  have hl := Real.log_pos hn
  have ht' := Real.log_pos hz'
  have ht0 := zero_lt_one.trans_le (tailFactor_one a N)
  have hp0 := zero_lt_one.trans_le (FIGold.corrPart_one N z)
  change (Real.log z / Real.log N)⁻¹ * (Real.log z * goldbachEulerProduct z) /
      universal / tailFactor a N = densityRatio a N
  rw [densityRatio, sing, hd, he]
  field_simp

theorem densityRatio_bounds {a e : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, densityLimit a - e ≤ densityRatio a N ∧
      densityRatio a N ≤ densityLimit a + e := by
  have hd := densityRatio_tendsto ha ha'
  exact (hd.eventually_const_le (sub_lt_self _ he)).and
    (hd.eventually_le_const (lt_add_of_pos_right _ he))

theorem densityRatio_eq {a : ℝ} {N : ℕ} (hN : 1 < N) :
    densityRatio a N * base N = (N:ℝ) * rosserDensityProduct (primeSet a N) := by
  have h1 := sing_half N
  have hs : 0 < sing N := by linarith
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  unfold densityRatio base
  field_simp

end WangSieve

end
end

section

/-!
An interval estimate uniform in its two endpoints. The logarithm of the
Mertens product controls the sum of the local weights without a Taylor
error, using log(1-x) ≤ -x.
-/

noncomputable section
namespace WangSieve
open Finset Filter Dyadic2k.RI
open scoped Topology

theorem oddPrime_mem {p Z : ℕ} :
    p ∈ oddPrimesUpTo Z ↔ p ≤ Z ∧ p.Prime ∧ 2 < p := by
  simp only [oddPrimesUpTo, mem_filter, mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hle,hp,ho⟩
    refine ⟨hle,hp,lt_of_le_of_ne hp.two_le ?_⟩
    rintro rfl
    exact (by decide : ¬Odd (2:ℕ)) ho
  · rintro ⟨hle,hp,ht⟩
    exact ⟨hle,hp,hp.odd_of_ne_two (by omega)⟩

private theorem factor_pos {p : ℕ} (hp : 2 < p) : 0 < 1-phiWeight p := by
  have h : (2:ℝ) < p := by exact_mod_cast hp
  exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ) < p-1)).mpr (by linarith))

theorem full_density_pos (n : ℕ) : 0 < goldbachEulerProduct n :=
  prod_pos (fun _ hp => factor_pos (oddPrime_mem.mp hp).2.2)

private theorem log_product (n : ℕ) :
    Real.log (goldbachEulerProduct n) =
      ∑ p ∈ oddPrimesUpTo n, Real.log (1-phiWeight p) :=
  Real.log_prod (fun _ hp => (factor_pos (oddPrime_mem.mp hp).2.2).ne')

theorem sum_phiWeight_log {X Y : ℕ} (hXY : X ≤ Y) {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ 2 < p) (hlo : ∀ p ∈ Q, X < p) (hhi : ∀ p ∈ Q, p ≤ Y) :
    (∑ p ∈ Q, phiWeight p) ≤
      Real.log (goldbachEulerProduct X) - Real.log (goldbachEulerProduct Y) := by
  have hsub : oddPrimesUpTo X ⊆ oddPrimesUpTo Y := by
    intro p hp
    obtain ⟨h1,h2⟩ := oddPrime_mem.mp hp
    exact oddPrime_mem.mpr ⟨h1.trans hXY,h2⟩
  have hs : Q ⊆ oddPrimesUpTo Y \ oddPrimesUpTo X := by
    intro p hp
    refine mem_sdiff.mpr ⟨oddPrime_mem.mpr ⟨hhi p hp,hQ p hp⟩,?_⟩
    exact fun h => (hlo p hp).not_ge (oddPrime_mem.mp h).1
  rw [log_product, log_product, ← sum_sdiff hsub]
  have he := sum_le_sum_of_subset_of_nonneg (f := phiWeight) hs
    (fun _ h _ => (phiWeight_bounds (oddPrime_mem.mp (mem_sdiff.mp h).1).2.2).1)
  refine he.trans ?_
  rw [show ∀ a b : ℝ, a-(b+a) = -b by intro a b; ring, ← sum_neg_distrib]
  apply sum_le_sum
  intro p hp
  have h := Real.log_le_sub_one_of_pos (factor_pos (oddPrime_mem.mp (mem_sdiff.mp hp).1).2.2)
  linarith only [h]

private def logMass (n : ℕ) := Real.log (Real.log n * goldbachEulerProduct n)

private theorem logMass_tendsto :
    Tendsto logMass atTop
      (𝓝 (Real.log (2 * Real.exp (-Real.eulerMascheroniConstant) * universal))) := by
  have hu : 0 < universal := by linarith [universal_half]
  exact goldbachEulerProduct_log_tendsto.log
    (by change 2 * Real.exp (-Real.eulerMascheroniConstant) * universal ≠ 0; positivity)

theorem phiWeight_gap {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ X Y : ℕ, M ≤ X → X ≤ Y → ∀ Q : Finset ℕ,
      (∀ p ∈ Q, p.Prime ∧ 2 < p) → (∀ p ∈ Q, X < p) → (∀ p ∈ Q, p ≤ Y) →
      (∑ p ∈ Q, phiWeight p) ≤ Real.log (Real.log Y / Real.log X) + 2 * δ := by
  let C := Real.log (2 * Real.exp (-Real.eulerMascheroniConstant) * universal)
  obtain ⟨M,hM⟩ := eventually_atTop.1
    (((logMass_tendsto.eventually_const_le (sub_lt_self C hδ)).and
      (logMass_tendsto.eventually_le_const (lt_add_of_pos_right C hδ))).and
      (eventually_ge_atTop 2))
  refine ⟨M,(hM M le_rfl).2,?_⟩
  intro X Y hMX hXY Q hQ hlo hhi
  have hMY := hMX.trans hXY
  have hx : 0 < Real.log X := Real.log_pos (by exact_mod_cast (hM X hMX).2)
  have hy : 0 < Real.log Y := Real.log_pos (by exact_mod_cast (hM Y hMY).2)
  have h₁ := (hM X hMX).1.2
  have h₂ := (hM Y hMY).1.1
  rw [logMass, Real.log_mul hx.ne' (full_density_pos X).ne'] at h₁
  rw [logMass, Real.log_mul hy.ne' (full_density_pos Y).ne'] at h₂
  rw [Real.log_div hy.ne' hx.ne']
  linarith only [h₁, h₂, sum_phiWeight_log hXY hQ hlo hhi]

end WangSieve

end
end

section

/-!
A factorial upper bound on sums over unordered sets with nonnegative weights.
-/

noncomputable section
namespace WangSieve

open Finset

private theorem pow_linear_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (j : ℕ) :
    x^(j+1) + ((j:ℝ)+1) * y * x^j ≤ (x+y)^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hn : 0 ≤ ((j:ℝ)+1)*y^2*x^j := by positivity
    refine le_trans ?_ (show (x^(j+1) + ((j:ℝ)+1)*y*x^j)*(x+y) ≤ (x+y)^(j+1+1)
      from (mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)).trans_eq (pow_succ _ _).symm)
    rw [Nat.cast_succ, pow_succ x (j+1), pow_succ x j]
    linarith only [hn]

theorem powersetCard_split {Q : Finset ℕ} {p : ℕ} (hp : p ∉ Q) (g : ℕ → ℝ) (j : ℕ) :
    (∑ s ∈ (insert p Q).powersetCard (j+1), ∏ r ∈ s, g r) =
      (∑ s ∈ Q.powersetCard (j+1), ∏ r ∈ s, g r) +
      g p * ∑ s ∈ Q.powersetCard j, ∏ r ∈ s, g r := by
  have hnot {s : Finset ℕ} {a : ℕ} (hs : s ∈ Q.powersetCard a) : p ∉ s :=
    fun h => hp ((mem_powersetCard.mp hs).1 h)
  have hd : Disjoint (Q.powersetCard (j+1)) ((Q.powersetCard j).image (insert p)) := by
    refine disjoint_left.mpr ?_
    intro s hs h
    obtain ⟨t,_,rfl⟩ := mem_image.mp h
    exact hnot hs (mem_insert_self _ _)
  have hinj : Set.InjOn (fun s : Finset ℕ => insert p s) (Q.powersetCard j : Set (Finset ℕ)) := by
    intro s hs t ht h
    have h' := congrArg (fun u : Finset ℕ => u.erase p) h
    simpa only [erase_insert (hnot hs), erase_insert (hnot ht)] using h'
  rw [powersetCard_succ_insert hp, sum_union hd, sum_image hinj, mul_sum]
  congr 1
  apply sum_congr rfl
  intro s hs
  rw [prod_insert (hnot hs)]

private theorem powersetCard_mul_factorial (Q : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ Q, 0 ≤ g p) (j : ℕ) :
    (∑ s ∈ Q.powersetCard j, ∏ p ∈ s, g p) * (j.factorial:ℝ) ≤ (∑ p ∈ Q, g p)^j := by
  induction Q using Finset.induction_on generalizing j with
  | empty =>
    cases j with
    | zero => simp
    | succ j =>
      rw [powersetCard_eq_empty.mpr (by simp : (∅ : Finset ℕ).card < j+1)]
      simp
  | @insert p Q hp ih =>
    have hp0 := hg p (mem_insert_self _ _)
    have hg' : ∀ q ∈ Q, 0 ≤ g q := fun q h => hg q (mem_insert_of_mem h)
    cases j with
    | zero => simp
    | succ j =>
      rw [powersetCard_split hp, sum_insert hp, add_comm (g p)]
      refine le_trans ?_ (pow_linear_le (sum_nonneg hg') hp0 j)
      rw [add_mul]
      refine add_le_add (ih hg' (j+1)) ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
        (ih hg' j) (by positivity : 0 ≤ ((j:ℝ)+1)*g p))
      ring

theorem powersetCard_weight_le (Q : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ Q, 0 ≤ g p) (j : ℕ) :
    (∑ s ∈ Q.powersetCard j, ∏ p ∈ s, g p) ≤ (∑ p ∈ Q, g p)^j / (j.factorial:ℝ) := by
  rw [le_div_iff₀ (by positivity)]
  exact powersetCard_mul_factorial Q g hg j

end WangSieve

end
end

section

/-!
Uniform harmonic bounds on dyadic bins, including singleton intervals
and the endpoint at 9/100 where the bin label has been truncated.
-/

noncomputable section
namespace WangSieve
open Finset Filter
open WangS1 (bin)

private theorem bin_lower_log {k p : ℕ} {a : ℝ} (hk : 0 < k) (hp : 2 < p)
    (ha : a ≤ bin k p) :
    a * ((k:ℝ) * Real.log 2) ≤ Real.log ((p-1:ℕ):ℝ) + 2 * Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp0 : p ≠ 0 := by omega
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have he := ha.trans (min_le_right _ _)
  rw [le_div_iff₀ hk', Nat.cast_add, Nat.cast_one] at he
  have h₁ : (Nat.log 2 p : ℝ) * Real.log 2 ≤ Real.log p := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hp0)
  have h₀ : 0 < ((p-1:ℕ):ℝ) := by exact_mod_cast (show 0 < p-1 by omega)
  have h₂ : Real.log p ≤ Real.log 2 + Real.log ((p-1:ℕ):ℝ) := by
    rw [← Real.log_mul (by norm_num) h₀.ne']
    exact Real.log_le_log (by positivity) (by exact_mod_cast (show p ≤ 2*(p-1) by omega))
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_right he h2.le]

private theorem bin_upper_log {k p : ℕ} {b : ℝ} (hk : 0 < k) (hp : 2 < p)
    (hb : bin k p ≤ b) (hc : (p:ℝ) ≤ (2^k:ℝ)^(9/100:ℝ)) :
    Real.log p ≤ b * ((k:ℝ) * Real.log 2) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have h := Real.log_le_log hp0 (cast_le_pow_bin hk hc)
  rw [Real.log_rpow (by positivity), Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_right hb (by positivity))

private theorem harmonic_ratio {X Y : ℕ} {a b δ t : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hδ : 0 < δ) (hx : 0 < Real.log X) (hy : 0 < Real.log Y)
    (hl : a*t ≤ Real.log X + 2 * Real.log 2) (hu : Real.log Y ≤ b*t)
    (he : 2 * Real.log 2 * (1+δ) ≤ δ * (a*t)) :
    Real.log (Real.log Y / Real.log X) ≤ Real.log (b/a) + δ := by
  have hb := ha.trans_le hab
  have hx' : a*t ≤ (1+δ)*Real.log X := by
    linarith only [he, mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 1+δ)]
  have hratio : Real.log Y / Real.log X ≤ b / a * (1+δ) := by
    rw [div_le_iff₀ hx, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith only [mul_le_mul_of_nonneg_left hx' hb.le, mul_le_mul_of_nonneg_right hu ha.le]
  have h := Real.log_le_log (div_pos hy hx) hratio
  rw [Real.log_mul (by positivity) (by positivity)] at h
  linarith only [h, Real.log_le_sub_one_of_pos (show 0 < 1+δ by positivity)]

theorem prime_harmonic (ε a₀ : ℝ) (he : 0 < ε) (ha₀ : 0 < a₀) :
    ∀ᶠ k : ℕ in atTop, ∀ Q : Finset ℕ,
    (∀ p ∈ Q, p.Prime ∧ 2 < p) → ∀ a b : ℝ, a₀ ≤ a → a ≤ b → b ≤ 1 →
    (∀ p ∈ Q, a ≤ bin k p ∧ bin k p ≤ b ∧ (p:ℝ) ≤ (2^k:ℝ)^(9/100:ℝ)) →
    (∑ p ∈ Q, phiWeight p) ≤ Real.log (b/a) + ε := by
  let δ := ε/3
  have hδ : 0 < δ := by unfold δ; positivity
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨M,hM,hgap⟩ := phiWeight_gap hδ
  let C := max (Real.log M + 2 * Real.log 2) (2 * Real.log 2 * (1+δ) / δ)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (C / (a₀*Real.log 2)), eventually_gt_atTop 0] with k hbig hk Q hp a b h₀ hab _ hb
  have ha := ha₀.trans_le h₀
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · rw [sum_empty]
    exact add_nonneg (Real.log_nonneg ((one_le_div ha).mpr hab)) he.le
  let p := Q.min' hne
  let Y := Q.max' hne
  let X := p-1
  have hmin : p ∈ Q := Q.min'_mem hne
  have hmax : Y ∈ Q := Q.max'_mem hne
  have hpx := (hp p hmin).2
  have hpy := (hp Y hmax).2
  have hx : 0 < Real.log X := Real.log_pos
    (by exact_mod_cast (show 1 < X by unfold X; omega))
  have hy : 0 < Real.log Y := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  let t := (k:ℝ) * Real.log 2
  have hc : C ≤ a*t := by
    have h₁ := (div_le_iff₀ (by positivity : 0 < a₀ * Real.log 2)).mp hbig
    calc
      _ ≤ a₀ * t := h₁.trans_eq (by unfold t; ring)
      _ ≤ _ := mul_le_mul_of_nonneg_right h₀ (by unfold t; positivity)
  have hlo := bin_lower_log hk hpx (hb p hmin).1
  have hhi := bin_upper_log hk hpy (hb Y hmax).2.1 (hb Y hmax).2.2
  have hMX : M ≤ X := by
    have h₁ : Real.log M + 2 * Real.log 2 ≤ a*t := (le_max_left _ _).trans hc
    have hM0 : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hX0 : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by unfold X; omega)
    refine (Nat.cast_le (α := ℝ)).mp ((Real.log_le_log_iff hM0 hX0).mp ?_)
    exact le_of_add_le_add_right (h₁.trans hlo)
  have hXY : X ≤ Y := (Nat.sub_le _ _).trans (Q.le_max' p hmin)
  have hlow (r) (hr : r ∈ Q) : X < r :=
    lt_of_lt_of_le (Nat.sub_lt (by omega : 0 < p) (by decide : 0 < 1)) (Q.min'_le r hr)
  have hratio : 2 * Real.log 2 * (1+δ) ≤ δ * (a*t) := by
    rw [mul_comm δ]
    exact (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hc)
  have h₁ := harmonic_ratio ha hab hδ hx hy hlo hhi hratio
  have h₂ := hgap X Y hMX hXY Q hp hlow (fun r hr => Q.le_max' r hr)
  unfold δ at *
  linarith only [h₁,h₂]

end WangSieve

end
end

section

/-! A rational upper test for a real logarithm. -/
namespace WangSieve

theorem log_le_pow_upper {x y : ℝ} {n : ℕ} (hn : 0 < n) (hx : 0 < x) (hy : 0 ≤ y)
    (h : x ≤ (1+y/(n:ℝ))^n) : Real.log x ≤ y := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl := Real.log_le_log hx h
  rw [Real.log_pow] at hl
  have he := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+y/(n:ℝ))
  refine hl.trans ((mul_le_mul_of_nonneg_left he hn'.le).trans_eq ?_)
  rw [add_sub_cancel_left, mul_div_cancel₀ _ hn'.ne']

theorem left_log_sum :
    Real.log ((466/10000 : ℝ)/(425/10000)) + Real.log ((9/100:ℝ)/(81/1000)) ≤
      1979/10000 := by
  rw [← Real.log_mul (by norm_num) (by norm_num)]
  exact log_le_pow_upper (n := 64) (by decide) (by norm_num) (by norm_num) (by norm_num)

theorem right_log_sum :
    Real.log ((351/10000 : ℝ)/(27/1000)) + Real.log ((9/100:ℝ)/(581/10000)) ≤
      7040/10000 := by
  rw [← Real.log_mul (by norm_num) (by norm_num)]
  exact log_le_pow_upper (n := 64) (by decide) (by norm_num) (by norm_num) (by norm_num)

end WangSieve

end

section

/-! The two exceptional families contained in thin disjoint bands. -/

noncomputable section
namespace WangSieve
open Finset Filter
open WangS1 (bin bad)
open scoped Classical

private def cell (k : ℕ) (a b : ℝ) (p : ℕ) : Prop :=
  a ≤ bin k p ∧ bin k p ≤ b ∧ (p:ℝ) ≤ (2^k:ℝ)^(9/100:ℝ)

private def Uniform (k : ℕ) : Prop :=
  ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime ∧ 2 < p) →
    ∀ a b : ℝ, 27/1000 ≤ a → a ≤ b → b ≤ 1 →
    (∀ p ∈ Q, cell k a b p) →
    (∑ p ∈ Q, phiWeight p) ≤ Real.log (b/a) + 1/100000

private theorem uniform_eventually : ∀ᶠ k : ℕ in atTop, Uniform k :=
  prime_harmonic _ _ (by norm_num) (by norm_num)

private theorem two_bands {k : ℕ} (hk : Uniform k) {i : Fin 4} {j : ℕ}
    {a b c d u : ℝ} (ha : 27/1000 ≤ a) (hb : a ≤ b) (hc : b < c) (hd : c ≤ d) (he : d ≤ 1)
    (hu : Real.log (b/a) + Real.log (d/c) + 2/100000 ≤ u)
    (hdom : ∀ s, bad k i s → s.card = j ∧ ∀ p ∈ s, cell k a b p ∨ cell k c d p)
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime ∧ Odd p) :
    (∑ s ∈ badSets (bad k) i Q, ∏ p ∈ s, phiWeight p) ≤ u^j / (j.factorial:ℝ) := by
  let A := Q.filter (cell k a b)
  let B := Q.filter (cell k c d)
  have hp (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ 2 < p := by
    obtain ⟨hpr,ho⟩ := hQ p hp
    exact ⟨hpr, lt_of_le_of_ne hpr.two_le (by rintro rfl; exact (by decide : ¬Odd (2:ℕ)) ho)⟩
  have hA : A ⊆ Q := filter_subset _ _
  have hB : B ⊆ Q := filter_subset _ _
  have h₁ := hk A (fun p h => hp p (hA h)) a b ha hb (by linarith)
    (fun _ h => (mem_filter.mp h).2)
  have h₂ := hk B (fun p h => hp p (hB h)) c d (by linarith) hd he
    (fun _ h => (mem_filter.mp h).2)
  have hdis : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro p hpA hpB
    exact hc.not_ge (le_trans (mem_filter.mp hpB).2.1 (mem_filter.mp hpA).2.2.1)
  have hs : (∑ p ∈ A ∪ B, phiWeight p) ≤ u := by
    rw [sum_union hdis]
    linarith only [h₁,h₂,hu]
  have h0 (p) (h : p ∈ A ∪ B) : 0 ≤ phiWeight p :=
    (phiWeight_bounds (hp p (union_subset hA hB h)).2).1
  have hsub : badSets (bad k) i Q ⊆ (A ∪ B).powersetCard j := by
    intro s hs'
    obtain ⟨hsQ, hbs⟩ := mem_badSets.mp hs'
    obtain ⟨hj,hbins⟩ := hdom s hbs
    refine mem_powersetCard.mpr ⟨?_,hj⟩
    intro p hp'
    rcases hbins p hp' with h | h
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hsQ hp',h⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hsQ hp',h⟩))
  refine le_trans (sum_le_sum_of_subset_of_nonneg hsub ?_) ?_
  · exact fun _ h _ => prod_nonneg fun p hp' => h0 _ ((mem_powersetCard.mp h).1 hp')
  · exact (powersetCard_weight_le _ _ h0 j).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg h0) hs j) (Nat.cast_nonneg _))

theorem mark_left : ∀ᶠ k : ℕ in atTop, ∀ Q : Finset ℕ,
    (∀ p ∈ Q, p.Prime ∧ Odd p) →
    (∑ s ∈ badSets (bad k) 1 Q, ∏ p ∈ s, phiWeight p) ≤ badLimit 1 := by
  filter_upwards [uniform_eventually] with k hk Q hQ
  have hdom : ∀ s, bad k 1 s → s.card = 7 ∧ ∀ p ∈ s,
      cell k (425/10000) (466/10000) p ∨ cell k (81/1000) (9/100) p := by
    intro s h
    have hh : WangS1.leftSeven k s := by simpa using h.2.2.2
    refine ⟨h.1,?_⟩
    intro p hp
    have hc := h.2.1 p hp
    rcases hh p hp with h' | h'
    · exact Or.inl ⟨h'.1,h'.2,hc⟩
    · exact Or.inr ⟨h'.1,h'.2,hc⟩
  refine (two_bands (u := 198/1000) hk (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith only [left_log_sum]) hdom Q hQ).trans ?_
  norm_num [badLimit, Nat.factorial]

theorem mark_eleven : ∀ᶠ k : ℕ in atTop, ∀ Q : Finset ℕ,
    (∀ p ∈ Q, p.Prime ∧ Odd p) →
    (∑ s ∈ badSets (bad k) 3 Q, ∏ p ∈ s, phiWeight p) ≤ badLimit 3 := by
  filter_upwards [uniform_eventually] with k hk Q hQ
  have hdom : ∀ s, bad k 3 s → s.card = 11 ∧ ∀ p ∈ s,
      cell k (27/1000) (351/10000) p ∨ cell k (581/10000) (9/100) p := by
    intro s h
    have hh : WangS1.rightEleven k s := by simpa using h.2.2.2
    refine ⟨h.1,?_⟩
    intro p hp
    have hc := h.2.1 p hp
    rcases hh p hp with h' | h'
    · exact Or.inl ⟨h'.1,h'.2,hc⟩
    · exact Or.inr ⟨h'.1,h'.2,hc⟩
  refine (two_bands (u := 705/1000) hk (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith only [right_log_sum]) hdom Q hQ).trans ?_
  norm_num [badLimit, Nat.factorial]

end WangSieve

end
end
