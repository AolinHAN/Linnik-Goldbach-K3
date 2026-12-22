import Mathlib
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.SieveLayers

section

/-!
Four odd prefixes at which the descending lower-sieve expansion is stopped.
Prime sizes are rounded up on a dyadic grid. On the sieve support the
cut at 9/100 still gives an upper bound and keeps the endpoint fixed.
-/

noncomputable section
namespace WangS1
open Finset

def bin (k p : ℕ) : ℝ :=
  min (9 / 100) (((Nat.log 2 p + 1 : ℕ) : ℝ) / (k : ℝ))

def badDepth (i : Fin 4) : ℕ :=
  if i.val < 2 then 7 else if i.val = 2 then 9 else 11

def finalPair (s : Finset ℕ) (p q : ℕ) : Prop :=
  p ∈ s ∧ q ∈ s.erase p ∧ (∀ r ∈ s, p ≤ r) ∧ ∀ r ∈ s.erase p, q ≤ r

def largeSeven (k : ℕ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, 5815/100000 ≤ bin k p ∧ 9994/10000 ≤ 2 * (∑ r ∈ s, bin k r) + bin k p

def leftBand (x : ℝ) : Prop :=
  (425/10000 ≤ x ∧ x ≤ 466/10000) ∨ (81/1000 ≤ x ∧ x ≤ 9/100)

def leftSeven (k : ℕ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, leftBand (bin k p)

def rightBand (lo x : ℝ) : Prop :=
  (lo ≤ x ∧ x ≤ 351/10000) ∨ (581/10000 ≤ x ∧ x ≤ 9/100)

def rightNine (k : ℕ) (s : Finset ℕ) : Prop :=
  ∃ p q : ℕ, finalPair s p q ∧
    4842/10000 ≤ (∑ r ∈ s.erase p, bin k r) ∧
    (∀ r ∈ (s.erase p).erase q, rightBand (29/1000) (bin k r)) ∧
    2905/100000 ≤ bin k q ∧ bin k q ≤ 3106/100000 ∧
    27/1000 ≤ bin k p ∧ 581/10000 ≤ bin k p + bin k q

def rightEleven (k : ℕ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, rightBand (27/1000) (bin k p)

def evenCut (k : ℕ) (s : Finset ℕ) : Prop :=
  ∃ p q : ℕ, finalPair s p q ∧
    (∑ r ∈ s.erase p, bin k r) + 2 * bin k q ≤ 54633/100000

def bad (k : ℕ) (i : Fin 4) (s : Finset ℕ) : Prop :=
  s.card = badDepth i ∧ (∀ p ∈ s, (p : ℝ) ≤ (2 ^ k : ℝ) ^ (9/100 : ℝ)) ∧
    evenCut k s ∧
    if i.val = 0 then largeSeven k s else if i.val = 1 then leftSeven k s
    else if i.val = 2 then rightNine k s else rightEleven k s

theorem bad_card {k : ℕ} {i : Fin 4} {s : Finset ℕ} (h : bad k i s) :
    s.card = badDepth i := h.1

theorem bad_odd (k : ℕ) (i : Fin 4) (s : Finset ℕ) (h : bad k i s) : Odd s.card := by
  rw [bad_card h]
  fin_cases i <;> norm_num [badDepth]

theorem finalPair_unique {s : Finset ℕ} {p q a b : ℕ}
    (h : finalPair s p q) (h' : finalPair s a b) : p = a ∧ q = b := by
  obtain ⟨hp,hq,hm,hn⟩ := h
  obtain ⟨ha,hb,hi,hj⟩ := h'
  have he := le_antisymm (hm a ha) (hi p hp)
  subst a
  exact ⟨rfl,le_antisymm (hn b hb) (hj q hq)⟩

end WangS1

end
end

section

/-!
An initial segment of a finite set of distinct primes is the set of elements
at least as large as a given one. The four exceptional families need
not be pairwise disjoint.
-/
noncomputable section
namespace WangSieve
open Finset
open scoped Classical

def Covered (bad : Fin 4 → Finset ℕ → Prop) (s : Finset ℕ) : Prop :=
  ∃ p ∈ s, ∃ i, bad i (s.filter (fun q => p ≤ q))

def badSets (bad : Fin 4 → Finset ℕ → Prop) (i : Fin 4) (Q : Finset ℕ) : Finset (Finset ℕ) :=
  Q.powerset.filter (bad i)

theorem mem_badSets {bad : Fin 4 → Finset ℕ → Prop} {i : Fin 4} {Q s : Finset ℕ} :
    s ∈ badSets bad i Q ↔ s ⊆ Q ∧ bad i s := by
  simp [badSets]

def mark (d : ℕ) : ArithmeticFunction ℝ where
  toFun n := if n = d ∧ n ≠ 0 then 1 else 0
  map_zero' := by simp

theorem mark_apply (d n : ℕ) : mark d n = if n = d ∧ n ≠ 0 then 1 else 0 := rfl

def marked (bad : Fin 4 → Finset ℕ → Prop) (i : Fin 4) (Q : Finset ℕ) :
    ArithmeticFunction ℝ :=
  ∑ s ∈ badSets bad i Q, mark (s.prod id)

def mask (bad : Fin 4 → Finset ℕ → Prop) (f : Finset ℕ → ℝ) (s : Finset ℕ) : ℝ :=
  if Covered bad s then 0 else f s

end WangSieve

end
end

section

/-!
Squarefree divisors, finite subsets and densities with denominator φ(d).
The passage from squarefree divisors to the powerset uses the same Mathlib
identity as SieveLayers.lean in FouvryIwaniec1983GoldbachUpperBound34over9,
adapted there from logtrusoul (Apache-2.0).
-/

noncomputable section
namespace WangSieve
open Finset
open scoped Classical

theorem arith_sum_apply {ι : Type*} (S : Finset ι) (f : ι → ArithmeticFunction ℝ) (n : ℕ) :
    (∑ i ∈ S, f i) n = ∑ i ∈ S, f i n := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi, add_apply, ih]

theorem sum_on_support {S T : Finset ℕ} {f : ℕ → ℝ}
    (hs : ∀ n ∈ S, f n ≠ 0 → n ∈ T) (ht : ∀ n ∈ T, f n ≠ 0 → n ∈ S) :
    ∑ n ∈ S, f n = ∑ n ∈ T, f n := by
  trans ∑ n ∈ S ∩ T, f n
  · symm
    apply sum_subset inter_subset_left
    exact fun n hn hnot => Classical.byContradiction fun h => hnot (mem_inter.mpr ⟨hn, hs n hn h⟩)
  · apply sum_subset inter_subset_right
    exact fun n hn hnot => Classical.byContradiction fun h => hnot (mem_inter.mpr ⟨ht n hn h, hn⟩)

theorem primeSet_prod_pos {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) :
    0 < Q.prod id := Finset.prod_pos (fun p hp => (hQ p hp).pos)

theorem primeSet_factors {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) :
    (Q.prod id).primeFactors = Q := Nat.primeFactors_prod hQ

theorem sum_divisors_primeSet {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (f : ℕ → ℝ) :
    ∑ d ∈ (Q.prod id).divisors, f d =
      ∑ s ∈ Q.powerset, f (s.prod id) := by
  have hsq : Squarefree (Q.prod id) := by
    have h := Nat.squarefree_prod_primeFactors (Q.prod id)
    rwa [primeSet_factors hQ] at h
  simpa only [Nat.divisors_filter_squarefree_of_squarefree hsq, Nat.factors_eq,
    List.toFinset_coe, Nat.toFinset_factors, Finset.prod_val, primeSet_factors hQ] using
    (Nat.sum_divisors_filter_squarefree (f := f) hsq.ne_zero)

theorem primeSet_prod_dvd_iff {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) {n : ℕ}
    (hn : n ≠ 0) : Q.prod id ∣ n ↔ ∀ p ∈ Q, p ∣ n := by
  constructor
  · exact fun h p hp => dvd_trans (dvd_prod_of_mem id hp) h
  · intro h
    have hs : Q ⊆ n.primeFactors :=
      fun p hp => Nat.mem_primeFactors.mpr ⟨hQ p hp, h p hp, hn⟩
    exact dvd_trans (prod_dvd_prod_of_subset Q n.primeFactors id hs)
      (Nat.prod_primeFactors_dvd n)

theorem sum_on_primeSet {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (f : ℕ → ℝ)
    (hf : ∀ n, f n ≠ 0 → n ∈ (Q.prod id).divisors) {m : ℕ} (hm : m ≠ 0) :
    ∑ n ∈ m.divisors, f n = ∑ s ∈ (Q ∩ m.primeFactors).powerset, f (s.prod id) := by
  let d := (Q.prod id).gcd m
  have hd1 : d ∣ Q.prod id := Nat.gcd_dvd_left _ _
  have hd2 : d ∣ m := Nat.gcd_dvd_right _ _
  have hd : d ≠ 0 := (Nat.pos_of_dvd_of_pos hd2 (Nat.pos_of_ne_zero hm)).ne'
  have hsq : Squarefree d := by
    have h := Nat.squarefree_prod_primeFactors (Q.prod id)
    rw [primeSet_factors hQ] at h
    exact h.squarefree_of_dvd hd1
  have hfac : d.primeFactors = Q ∩ m.primeFactors := by
    rw [Nat.primeFactors_gcd (primeSet_prod_pos hQ).ne' hm, primeSet_factors hQ]
  trans ∑ n ∈ d.divisors, f n
  · apply sum_on_support
    · exact fun n hn h => Nat.mem_divisors.mpr ⟨Nat.dvd_gcd
        (Nat.mem_divisors.mp (hf n h)).1 (Nat.mem_divisors.mp hn).1, hd⟩
    · exact fun _ hn _ => Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hn).1.trans hd2, hm⟩
  · simpa only [Nat.divisors_filter_squarefree_of_squarefree hsq, Nat.factors_eq,
      List.toFinset_coe, Nat.toFinset_factors, Finset.prod_val, hfac] using
      (Nat.sum_divisors_filter_squarefree (f := f) hd)

def phiWeight (p : ℕ) : ℝ := 1 / ((p:ℝ)-1)

theorem phiWeight_bounds {p : ℕ} (hp : 2 < p) :
    0 ≤ phiWeight p ∧ phiWeight p ≤ 1 := by
  have h : (2:ℝ) < p := by exact_mod_cast hp
  have hp' : 0 < (p:ℝ)-1 := by linarith
  exact ⟨by unfold phiWeight; positivity, (div_le_one hp').mpr (by linarith)⟩

theorem phiWeight_prod {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ∏ p ∈ s, phiWeight p = 1 / ((s.prod id).totient : ℝ) := by
  have h := Nat.totient_mul_prod_primeFactors (s.prod id)
  rw [primeSet_factors hs, mul_comm (s.prod id).totient] at h
  have h' : (s.prod id).totient = ∏ p ∈ s, (p-1) :=
    Nat.eq_of_mul_eq_mul_left (primeSet_prod_pos hs) h
  unfold phiWeight
  rw [prod_div_distrib, prod_const_one, h', Nat.cast_prod]
  congr 1
  apply prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (hs p hp).pos, Nat.cast_one]

theorem marked_support {bad : Fin 4 → Finset ℕ → Prop} {i : Fin 4} {Q : Finset ℕ}
    {n : ℕ} (hn : marked bad i Q n ≠ 0) :
    ∃ s ∈ badSets bad i Q, n = s.prod id := by
  rw [marked, arith_sum_apply] at hn
  obtain ⟨s, hs, h⟩ := exists_ne_zero_of_sum_ne_zero hn
  rw [mark_apply] at h
  refine ⟨s, hs, ?_⟩
  by_contra he
  exact h (ite_eq_right (fun hc => he hc.1))

theorem marked_prod {bad : Fin 4 → Finset ℕ → Prop} {i : Fin 4} {Q s : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime) (hs : s ⊆ Q) :
    marked bad i Q (s.prod id) = if bad i s then 1 else 0 := by
  have hps := fun p hp => hQ p (hs hp)
  rw [marked, arith_sum_apply]
  trans ∑ t ∈ badSets bad i Q, if t = s then (1:ℝ) else 0
  · apply sum_congr rfl
    intro t ht
    have hpt := fun p hp => hQ p ((mem_badSets.mp ht).1 hp)
    by_cases he : t = s
    · subst t
      rw [mark_apply, ite_eq_left ⟨rfl, (primeSet_prod_pos hps).ne'⟩, ite_eq_left rfl]
    · have hne : s.prod id ≠ t.prod id := by
        intro h
        apply he
        rw [← primeSet_factors hpt, ← h, primeSet_factors hps]
      rw [mark_apply, ite_eq_right (fun hc => hne hc.1), ite_eq_right he]
  · simp [mem_badSets, hs]

theorem sum_marked {bad : Fin 4 → Finset ℕ → Prop} {i : Fin 4} {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime) {m : ℕ} (hm : m ≠ 0) :
    (∑ d ∈ m.divisors, marked bad i Q d) =
      ((badSets bad i (Q ∩ m.primeFactors)).card : ℝ) := by
  have hs (d) (hd : marked bad i Q d ≠ 0) : d ∈ (Q.prod id).divisors := by
    obtain ⟨s,h,he⟩ := marked_support hd
    rw [he]
    exact Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset _ _ id (mem_badSets.mp h).1,
      (primeSet_prod_pos hQ).ne'⟩
  rw [sum_on_primeSet hQ _ hs hm]
  trans ∑ s ∈ (Q ∩ m.primeFactors).powerset, if bad i s then (1:ℝ) else 0
  · exact sum_congr rfl (fun _ h => marked_prod hQ ((mem_powerset.mp h).trans inter_subset_left))
  · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, badSets]

end WangSieve

end
end

section

/-!
From an odd von Mangoldt sum to the exact prime count in the S₁ target.
The inequalities also cover prime powers and primes dividing the target.
-/

noncomputable section
namespace WangSieve
open Finset
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)
open scoped Classical

def defect (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1)^2 else 0

def universal : ℝ := ∏' p : ℕ, (1 - defect p)

def divisorFactor (N : ℕ) : ℝ :=
  ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1) / ((p : ℝ)-2)

def sing (N : ℕ) : ℝ := universal * divisorFactor N

def H (N : ℕ) : ℝ := sing N * (N : ℝ) / Real.log (N : ℝ)^2

def primeInputs (N : ℕ) : Finset ℕ :=
  (range N).filter (fun p => p.Prime ∧ ¬ p ∣ N)

def allowed (N : ℕ) : Finset ℕ :=
  (range (N+1)).filter (fun q => q.Prime ∧ 2 < q ∧ ¬ q ∣ N)

def hasSurvived (N m : ℕ) : Prop :=
  ∀ q ∈ allowed N, (q : ℝ) < (N : ℝ) ^ (9 / 100 : ℝ) → ¬ q ∣ m

def primeFlag (N p : ℕ) : ℝ :=
  if p ∈ primeInputs N ∧ hasSurvived N (N-p) then 1 else 0

def count (N : ℕ) : ℝ := ∑ p ∈ range N, primeFlag N p

def normalizedSieve (N : ℕ) : ℝ := count N / H N

theorem divisorFactor_one (N : ℕ) : 1 ≤ divisorFactor N := by
  apply one_le_prod₀
  intro p hp
  have h : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
  exact (one_le_div (by linarith : (0:ℝ) < p-2)).mpr (by linarith)

private theorem prime_divisor_sum {N : ℕ} (hN : 0 < N) :
    (∑ n ∈ Ico 1 N with Odd n, if n.Prime ∧ n ∣ N then Real.log n else 0) ≤
      Real.log N := by
  rw [← sum_filter]
  let S := ((Ico 1 N).filter Odd).filter (fun n => n.Prime ∧ n ∣ N)
  have hs : S ⊆ N.primeFactors := by
    intro n hn
    obtain ⟨hp, hd⟩ := (mem_filter.mp hn).2
    exact Nat.mem_primeFactors.mpr ⟨hp, hd, hN.ne'⟩
  have hp (n : ℕ) (hn : n ∈ S) : 0 < (n:ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors (hs hn)).pos
  have hprod : (∏ n ∈ S, n) ≤ N :=
    le_trans (prod_le_prod_of_subset_of_one_le hs
      (fun n hn _ => (Nat.prime_of_mem_primeFactors hn).pos))
      (Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N))
  change (∑ n ∈ S, Real.log n) ≤ _
  rw [← Real.log_prod (fun n hn => (hp n hn).ne')]
  exact Real.log_le_log (prod_pos hp) (by rw [← Nat.cast_prod]; exact_mod_cast hprod)

private theorem nonprime_sum {N : ℕ} (hN : 0 < N) :
    (∑ n ∈ Ico 1 N with Odd n, if ¬n.Prime then vonMangoldt n else 0) ≤
      2 * Real.sqrt N * Real.log N := by
  have h := Chebyshev.psi_sub_theta_le (show (1:ℝ) ≤ N by exact_mod_cast hN)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at h
  rw [← sum_filter]
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) h
  · intro n hn
    obtain ⟨hx,hp⟩ := mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (mem_filter.mp hx).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₁,h₂.le⟩, hp⟩
  · exact fun _ _ _ => vonMangoldt_nonneg

private theorem term_bound {N n : ℕ} (hn : n ∈ Ico 1 N) {s : ℕ → ℝ}
    (hs : ∀ m ≠ 0, s m ≤ if hasSurvived N m then 1 else 0) :
    vonMangoldt n * s (N-n) ≤ Real.log N * primeFlag N n +
      (if n.Prime ∧ n ∣ N then Real.log n else 0) +
      (if ¬n.Prime then vonMangoldt n else 0) := by
  have hlt := (mem_Ico.mp hn).2
  have h := hs (N-n) (Nat.sub_ne_zero_of_lt hlt)
  have h1 : s (N-n) ≤ 1 := h.trans (by split <;> norm_num)
  by_cases hp : n.Prime
  · have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg _
    have hNn := Real.log_le_log (show 0 < (n:ℝ) by exact_mod_cast hp.pos)
      (Nat.cast_le (α := ℝ) |>.mpr hlt.le)
    rw [vonMangoldt_apply_prime hp]
    by_cases hd : n ∣ N
    · simpa [primeFlag, primeInputs, hd, hp] using mul_le_of_le_one_right hl h1
    · by_cases hsur : hasSurvived N (N-n)
      · simpa [primeFlag, primeInputs, hd, hp, hlt, hsur] using
          (mul_le_of_le_one_right hl h1).trans hNn
      · rw [ite_eq_right hsur] at h
        simpa [primeFlag, hp, hd, hsur] using mul_nonpos_of_nonneg_of_nonpos hl h
  · simpa [primeFlag, primeInputs, hp] using mul_le_of_le_one_right vonMangoldt_nonneg h1

theorem count_comparison {N : ℕ} (hN : 0 < N) {s : ℕ → ℝ}
    (hs : ∀ m ≠ 0, s m ≤ if hasSurvived N m then 1 else 0) :
    (∑ n ∈ Ico 1 N with Odd n, vonMangoldt n * s (N-n)) ≤
      Real.log N * count N + Real.log N + 2 * Real.sqrt N * Real.log N := by
  have hsum := sum_le_sum (s := (Ico 1 N).filter Odd)
    (fun n hn => term_bound (mem_filter.mp hn).1 hs)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at hsum
  refine hsum.trans (add_le_add (add_le_add ?_ (prime_divisor_sum hN)) (nonprime_sum hN))
  apply mul_le_mul_of_nonneg_left _ (Real.log_natCast_nonneg _)
  apply sum_le_sum_of_subset_of_nonneg
  · exact fun n hn => mem_range.mpr (mem_Ico.mp (mem_filter.mp hn).1).2
  · intro n _ _
    unfold primeFlag
    split <;> norm_num

end WangSieve

end
end

section

/-! Normalization and explicit slack for S₁. -/

noncomputable section
namespace WangSieve

open Filter Finset
open ArithmeticFunction (vonMangoldt)
open scoped Classical

def base (N : ℕ) : ℝ := sing N * (N:ℝ) / Real.log N

theorem sing_lower (h : 1/2 ≤ universal) (N : ℕ) : 1/2 ≤ sing N := by
  exact h.trans (le_mul_of_one_le_right (by linarith) (divisorFactor_one N))

theorem base_pos {N : ℕ} (h : 1/2 ≤ universal) (hN : 1 < N) : 0 < base N := by
  have hs := sing_lower h N
  have hs' : 0 < sing N := by linarith
  have h0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  exact div_pos (mul_pos hs' h0) (Real.log_pos (by exact_mod_cast hN))

theorem base_eq {N : ℕ} (hN : 1 < N) : base N = Real.log N * H N := by
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  unfold base H
  field_simp

private theorem log_sq_small :
    ∀ᶠ N : ℕ in atTop,
      Real.log N ^ 2 ≤ (1/100000000 : ℝ) * Real.sqrt N := by
  have ho := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/2)).bound
    (by norm_num : (0:ℝ) < 1/100000000)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ho] with N hn
  rw [Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) ((1:ℝ)/2))] at hn
  exact (le_abs_self _).trans hn

theorem count_error (h : 1/2 ≤ universal) :
    ∀ᶠ N : ℕ in atTop,
      Real.log N + 2 * Real.sqrt N * Real.log N ≤ 1/10000000 * base N := by
  filter_upwards [log_sq_small, eventually_gt_atTop 1] with N hs hN
  have ho : (1:ℝ) ≤ N := by exact_mod_cast hN.le
  have hr : 1 ≤ Real.sqrt N := by
    simpa using Real.sqrt_le_sqrt ho
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  rw [base, ← mul_div_assoc, le_div_iff₀ hl]
  calc
    _ = (1 + 2 * Real.sqrt N) * Real.log N ^ 2 := by ring
    _ ≤ 3 * Real.sqrt N * (1/100000000 * Real.sqrt N) :=
      mul_le_mul (by linarith) hs (sq_nonneg _) (by positivity)
    _ = (3/100000000) * N := by
      rw [show 3 * Real.sqrt N * (1/100000000 * Real.sqrt N) =
        (3/100000000)*Real.sqrt N ^ 2 by ring, Real.sq_sqrt (Nat.cast_nonneg _)]
    _ ≤ 1/10000000 * (sing N * N) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [sing_lower h N]) (by positivity)

theorem finish_count (h : 1/2 ≤ universal) :
    ∀ᶠ N : ℕ in atTop, ∀ s : ℕ → ℝ,
    (∀ m ≠ 0, s m ≤ if hasSurvived N m then 1 else 0) →
    (124757968 / 10000000 : ℝ) * base N ≤
      (∑ n ∈ Ico 1 N with Odd n, vonMangoldt n * s (N-n)) →
    (9356847524533 / 750000000000 : ℝ) ≤ normalizedSieve N := by
  filter_upwards [count_error h, eventually_gt_atTop 1] with N he hN s hs hsum
  have hv := hsum.trans (count_comparison (by omega : 0 < N) hs)
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hb := base_pos h hN
  have hH : 0 < H N := by
    have h0 := hb
    rw [base_eq hN] at h0
    exact pos_of_mul_pos_right h0 hl.le
  rw [normalizedSieve, le_div_iff₀ hH]
  apply le_of_mul_le_mul_left _ hl
  rw [← mul_assoc, mul_comm (Real.log _), mul_assoc, ← base_eq hN]
  linarith only [he, hv, hb]

end WangSieve

end
end

section

/-! Common parameters of the four repairs and the two Rosser levels. -/
noncomputable section
namespace WangSieve
open Finset Filter

def primeSet (a : ℝ) (N : ℕ) : Finset ℕ :=
  ((range (⌊(N:ℝ)^a⌋₊ + 1)).filter (fun p => p.Prime ∧ Odd p)).filter (fun p => ¬ p ∣ N)

def band (η a : ℝ) (N : ℕ) := primeSet a N \ primeSet η N

def largeQ (η : ℝ) (N : ℕ) := band η (9/100) N

def smallLevel (N : ℕ) := ⌊(N : ℝ) ^ (1/100000 : ℝ)⌋₊
def lowerLevel (N : ℕ) := ⌊(N : ℝ) ^ (54632/100000 : ℝ)⌋₊
def upperLevel (N : ℕ) := ⌊(N : ℝ) ^ (49/100 : ℝ)⌋₊
def totalLevel (k : ℕ) := ⌊((2^k : ℕ):ℝ) ^ (10927/20000 : ℝ)⌋₊

def repairExp (i : Fin 4) : ℝ :=
  if i.val = 0 then 135/10000 else if i.val = 1 then 47/10000
  else if i.val = 2 then 4/1000 else 34/10000

def repairLevel (i : Fin 4) (N : ℕ) :=
  ⌊(N:ℝ) ^ (3 * repairExp i + 1/10000)⌋₊

def repairQ (η : ℝ) (i : Fin 4) (N : ℕ) := band η (repairExp i) N

def badLimit (i : Fin 4) : ℝ :=
  if i.val = 0 then 105/1000000000 else if i.val = 1 then 24/10000000000
  else if i.val = 2 then 64/10000000000 else 6/10000000000

def markExp (i : Fin 4) : ℝ :=
  if i.val = 0 then 48818/100000 else if i.val = 1 then 50383/100000
  else if i.val = 2 then 51733/100000 else 51933/100000

def markLevel (i : Fin 4) (k : ℕ) := ⌊((2^k:ℕ):ℝ) ^ markExp i⌋₊

def MarkEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ i : Fin 4, ∀ Q : Finset ℕ,
    (∀ p ∈ Q, p.Prime ∧ Odd p) →
    (∑ s ∈ badSets (WangS1.bad k) i Q, ∏ p ∈ s, phiWeight p) ≤ badLimit i + ε

end WangSieve

end
end

section

noncomputable section
namespace WangSieve

open Finset Dyadic2k.RI
open scoped Classical

def goodLower (bad : Fin 4 → Finset ℕ → Prop) (Q : Finset ℕ) (D : ℕ) :
    ArithmeticFunction ℝ where
  toFun d := if Covered bad d.primeFactors then 0 else rosserArithmeticWeight Q D false d
  map_zero' := by simp

theorem goodLower_apply (bad : Fin 4 → Finset ℕ → Prop) (Q : Finset ℕ) (D d : ℕ) :
    goodLower bad Q D d =
      if Covered bad d.primeFactors then 0 else rosserArithmeticWeight Q D false d :=
  rfl

theorem goodLower_ne_zero {bad : Fin 4 → Finset ℕ → Prop} {Q : Finset ℕ} {D d : ℕ}
    (h : goodLower bad Q D d ≠ 0) : rosserArithmeticWeight Q D false d ≠ 0 := by
  intro he
  simp [goodLower_apply, he] at h

theorem goodLower_abs_le_one (bad : Fin 4 → Finset ℕ → Prop) (Q : Finset ℕ) (D d : ℕ) :
    |goodLower bad Q D d| ≤ 1 := by
  rw [goodLower_apply]
  split
  · norm_num
  · apply rosserArithmeticWeight_abs_le_one

end WangSieve

end
end

section

/-!
When a lower Rosser inclusion-exclusion tree is pruned at odd prefixes,
all removed weights together have a nonpositive sum on every powerset.
Any increase in that sum is paid for by exceptional subsets containing
the least available prime. This proof permits overlapping exceptional families.
-/

noncomputable section
namespace WangSieve
open Finset
open scoped Classical

variable {bad : Fin 4 → Finset ℕ → Prop} {f : Finset ℕ → ℝ}

theorem covered_insert {q : ℕ} {s : Finset ℕ} (hq : ∀ p ∈ s, q < p) :
    Covered bad (insert q s) ↔ Covered bad s ∨ ∃ i, bad i (insert q s) := by
  have hmin : (insert q s).filter (fun p => q ≤ p) = insert q s := by
    refine filter_eq_self.mpr ?_
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact le_rfl
    · exact (hq p hp).le
  have hge (p) (hp : p ∈ s) :
      (insert q s).filter (fun r => p ≤ r) = s.filter (fun r => p ≤ r) := by
    simp [Finset.filter_insert, not_le.mpr (hq p hp)]
  constructor
  · rintro ⟨p, hp, i, hi⟩
    rcases mem_insert.mp hp with rfl | hp
    · rw [hmin] at hi
      exact Or.inr ⟨i, hi⟩
    · rw [hge p hp] at hi
      exact Or.inl ⟨p, hp, i, hi⟩
  · rintro (⟨p,hp,i,hi⟩ | ⟨i,hi⟩)
    · exact ⟨p, mem_insert_of_mem hp, i, by rwa [hge p hp]⟩
    · exact ⟨q, mem_insert_self _ _, i, by rwa [hmin]⟩

/-- The exceptional predicate may also depend on the large ambient set Q.
All assumptions are local to subsets of Q. -/
structure MaskData (bad : Fin 4 → Finset ℕ → Prop) (Q : Finset ℕ) (f : Finset ℕ → ℝ) :
    Prop where
  pair : ∀ q ∈ Q, ∀ s ⊆ Q, (∀ p ∈ s, q < p) → f s + f (insert q s) ≤ 0
  bad_nonpos : ∀ i s, s ⊆ Q → bad i s → f s ≤ 0
  le_one : ∀ s, s ⊆ Q → f s ≤ 1

namespace MaskData
variable {Q S : Finset ℕ} (h : MaskData bad Q f)

include h

theorem before_le_mask {q : ℕ} (hq : q ∈ Q) {s : Finset ℕ} (hs : s ⊆ Q)
    (hmin : ∀ p ∈ s, q < p) :
    f s + f (insert q s) ≤ mask bad f s + mask bad f (insert q s) := by
  have hp := h.pair q hq s hs hmin
  by_cases ha : Covered bad s
  · have hb := (covered_insert hmin).mpr (Or.inl ha)
    simpa [mask, ha, hb] using hp
  · by_cases hb : Covered bad (insert q s)
    · obtain ⟨i,hi⟩ := ((covered_insert hmin).mp hb).resolve_left ha
      simp only [mask, ite_eq_right ha, ite_eq_left hb]
      exact add_le_add le_rfl (h.bad_nonpos i _ (insert_subset hq hs) hi)
    · simp [mask, ha, hb]

theorem before_sum_le_mask (hS : S ⊆ Q) :
    ∑ s ∈ S.powerset, f s ≤ ∑ s ∈ S.powerset, mask bad f s := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [mask, Covered]
  let q := S.min' hne
  have hq : q ∈ S := S.min'_mem hne
  rw [← insert_erase hq, sum_powerset_insert (notMem_erase q S),
    sum_powerset_insert (notMem_erase q S), ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro s hs
  have hs' := mem_powerset.mp hs
  refine h.before_le_mask (hS hq) (hs'.trans ((erase_subset q S).trans hS)) ?_
  intro p hp
  obtain ⟨hne,hpS⟩ := mem_erase.mp (hs' hp)
  exact lt_of_le_of_ne (S.min'_le p hpS) hne.symm

theorem mask_sum_le (hS : S ⊆ Q) (C : Fin 4 → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hcover : ∀ q ∈ S, (∀ p ∈ S, q ≤ p) →
      ∀ i s, s ⊆ S → bad i s → q ∈ s → 1 ≤ C i) :
    ∑ s ∈ S.powerset, mask bad f s ≤ (if S = ∅ then (1:ℝ) else 0) +
      ∑ i, ((badSets bad i S).card : ℝ) * C i := by
  let loss := fun s : Finset ℕ => ∑ i, if bad i s then C i else 0
  have hl (s : Finset ℕ) : 0 ≤ loss s := by
    apply sum_nonneg
    intro i _
    split
    · exact hC i
    · exact le_rfl
  have heq : ∑ s ∈ S.powerset, loss s =
      ∑ i, ((badSets bad i S).card : ℝ) * C i := by
    unfold loss
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  rw [← heq, ← sub_le_iff_le_add, ← sum_sub_distrib]
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [powerset_empty, sum_singleton, ite_true]
    have h0 := h.le_one ∅ (empty_subset _)
    have h1 := hl ∅
    rw [mask, ite_eq_right (by simp [Covered])]
    linarith
  rw [ite_eq_right hne.ne_empty]
  let q := S.min' hne
  have hq : q ∈ S := S.min'_mem hne
  have hqmin : ∀ p ∈ S, q ≤ p := fun p hp => S.min'_le p hp
  rw [← insert_erase hq, sum_powerset_insert (notMem_erase q S), ← sum_add_distrib]
  apply sum_nonpos
  intro s hs
  have hs' := mem_powerset.mp hs
  have hsS := hs'.trans (erase_subset q S)
  have hsQ := hsS.trans hS
  have hmin : ∀ p ∈ s, q < p := by
    intro p hp
    obtain ⟨hnep,hpS⟩ := mem_erase.mp (hs' hp)
    exact lt_of_le_of_ne (hqmin p hpS) hnep.symm
  have ha := hl s
  have hb := hl (insert q s)
  by_cases h₁ : Covered bad s
  · have h₂ := (covered_insert hmin).mpr (Or.inl h₁)
    simp only [mask, ite_eq_left h₁, ite_eq_left h₂]
    linarith only [ha, hb]
  · by_cases h₂ : Covered bad (insert q s)
    · obtain ⟨i,hi⟩ := ((covered_insert hmin).mp h₂).resolve_left h₁
      have hi1 : 1 ≤ C i := hcover q hq hqmin i _ (insert_subset hq hsS) hi (mem_insert_self _ _)
      have hi2 : C i ≤ loss (insert q s) := by
        have ht : 0 ≤ (fun i => if bad i (insert q s) then C i else 0) := by
          intro i
          simp only [Pi.zero_apply]
          split
          · exact hC i
          · exact le_rfl
        simpa only [ite_eq_left hi] using single_le_sum
          (f := fun i => if bad i (insert q s) then C i else 0) (fun i _ => ht i) (mem_univ i)
      simp only [mask, ite_eq_right h₁, ite_eq_left h₂]
      linarith only [ha, hi1, hi2, h.le_one s hsQ]
    · simp only [mask, ite_eq_right h₁, ite_eq_right h₂]
      linarith only [ha, hb, h.pair q (hS hq) s hsQ hmin]

end MaskData

/-- Extension of a powerset inequality to independent selections of
each prime with its prescribed probability g p. -/
theorem weight_nonneg (Q : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ Q, 0 ≤ g p ∧ g p ≤ 1) (w : Finset ℕ → ℝ)
    (hw : ∀ S ⊆ Q, 0 ≤ ∑ s ∈ S.powerset, w s) :
    0 ≤ ∑ s ∈ Q.powerset, w s * ∏ p ∈ s, g p := by
  induction Q using Finset.induction_on generalizing w with
  | empty => simpa using hw ∅ (by simp)
  | @insert p Q hp ih =>
    have hQ : Q ⊆ insert p Q := subset_insert _ _
    have hgQ := fun q hq => hg q (hQ hq)
    have hg' := hg p (mem_insert_self _ _)
    have h₀ := ih hgQ w (fun _ hs => hw _ (hs.trans hQ))
    let w' := fun s : Finset ℕ => w s + w (insert p s)
    have hw' : ∀ S ⊆ Q, 0 ≤ ∑ s ∈ S.powerset, w' s := by
      intro S hS
      have h := hw (insert p S) (insert_subset_insert p hS)
      rw [sum_powerset_insert (show p ∉ S from fun he => hp (hS he)), ← sum_add_distrib] at h
      exact h
    have h₁ := ih hgQ w' hw'
    refine (add_nonneg (mul_nonneg (sub_nonneg.mpr hg'.2) h₀) (mul_nonneg hg'.1 h₁)).trans_eq ?_
    rw [sum_powerset_insert hp, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro s hs
    rw [prod_insert (show p ∉ s from fun he => hp (mem_powerset.mp hs he))]
    unfold w'
    ring

theorem MaskData.weighted_le {Q : Finset ℕ} (h : MaskData bad Q f) (g : ℕ → ℝ)
    (hg : ∀ p ∈ Q, 0 ≤ g p ∧ g p ≤ 1) :
    (∑ s ∈ Q.powerset, f s * ∏ p ∈ s, g p) ≤
      ∑ s ∈ Q.powerset, mask bad f s * ∏ p ∈ s, g p := by
  have hw : ∀ S ⊆ Q, 0 ≤ ∑ s ∈ S.powerset, (mask bad f s - f s) := by
    intro S hS
    rw [sum_sub_distrib]
    exact sub_nonneg.mpr (h.before_sum_le_mask hS)
  have h' := weight_nonneg Q g hg (fun s => mask bad f s - f s) hw
  simpa only [sub_mul, sum_sub_distrib, sub_nonneg] using h'

end WangSieve

end
end

section

/-!
Pruning and the odd totient mass. The Rosser pairing and its identification
on a squarefree product are supplied by SieveLayers.lean, adapted there
from logtrusoul's Dyadic2kLitRiNarrowStripSieve (Apache-2.0).
-/

noncomputable section
namespace WangSieve

open Finset Dyadic2k.RI
open scoped Classical
open private Dyadic2k.RI.lowerRosserSetWeight_pair_nonpos from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.SieveLayers
open private Dyadic2k.RI.lowerRosserWeight_prod_eq_setWeight from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.SieveLayers

variable {bad : Fin 4 → Finset ℕ → Prop} {Q : Finset ℕ} {D : ℕ}

theorem lower_mask_data (hQ : ∀ p ∈ Q, p.Prime) (hD : ∀ p ∈ Q, p < D)
    (hb : ∀ i s, bad i s → Odd s.card) :
    MaskData bad Q (lowerRosserSetWeight D) where
  pair q hq s _ hmin :=
    Dyadic2k.RI.lowerRosserSetWeight_pair_nonpos (fun h => (hmin q h).false)
      (hQ q hq) (hD q hq) (fun p hp => (hmin p hp).le)
  bad_nonpos i s _ h := by
    have hne : ¬Even s.card := Nat.not_even_iff_odd.mpr (hb i s h)
    unfold lowerRosserSetWeight
    split
    · norm_num
    · exact le_rfl
  le_one s _ := by
    unfold lowerRosserSetWeight
    split_ifs <;> norm_num

theorem lower_on_prod {s : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (hs : s ⊆ Q) :
    rosserArithmeticWeight Q D false (s.prod id) = lowerRosserSetWeight D s := by
  have hsq : Squarefree (Q.prod id) := by
    have h := Nat.squarefree_prod_primeFactors (Q.prod id)
    rwa [primeSet_factors hQ] at h
  exact Dyadic2k.RI.lowerRosserWeight_prod_eq_setWeight hsq (by rwa [primeSet_factors hQ])

theorem good_on_prod {s : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (hs : s ⊆ Q) :
    goodLower bad Q D (s.prod id) = mask bad (lowerRosserSetWeight D) s := by
  rw [goodLower_apply, primeSet_factors (fun p hp => hQ p (hs hp)), lower_on_prod hQ hs]
  rfl

theorem good_on_divisors (hQ : ∀ p ∈ Q, p.Prime ∧ Odd p) {m : ℕ} (hm : m ≠ 0) :
    divisorSum (goodLower bad Q D) m =
      ∑ s ∈ (Q ∩ m.primeFactors).powerset, mask bad (lowerRosserSetWeight D) s := by
  have hp (p) (hq : p ∈ Q) := (hQ p hq).1
  have hs (d) (hd : goodLower bad Q D d ≠ 0) : d ∈ (Q.prod id).divisors :=
    (rosserArithmeticWeight_support _ _ _ hQ (goodLower_ne_zero hd)).1
  rw [divisorSum, sum_on_primeSet hp _ hs hm]
  exact sum_congr rfl (fun _ h => good_on_prod hp ((mem_powerset.mp h).trans inter_subset_left))

theorem oddMass_on_sets (hQ : ∀ p ∈ Q, p.Prime) (w : ArithmeticFunction ℝ)
    (hs : ∀ d, w d ≠ 0 → d ∈ (Q.prod id).divisors ∧ Odd d ∧ d ≤ D) :
    oddTotientMass D w = ∑ s ∈ Q.powerset, w (s.prod id) * ∏ p ∈ s, phiWeight p := by
  trans ∑ d ∈ (Q.prod id).divisors, w d / d.totient
  · apply sum_on_support
    · intro d _ h
      exact (hs d (fun he => h (by rw [he, zero_div]))).1
    · intro d _ h
      have hne : w d ≠ 0 := fun he => h (by rw [he, zero_div])
      obtain ⟨_, ho, hl⟩ := hs _ hne
      have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hne)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,hl⟩,ho⟩
  · rw [sum_divisors_primeSet hQ]
    apply sum_congr rfl
    intro s hs
    rw [phiWeight_prod (fun p hp => hQ p (mem_powerset.mp hs hp)), mul_one_div]

theorem goodLower_mass (hQ : ∀ p ∈ Q, p.Prime ∧ Odd p) (hD : ∀ p ∈ Q, p < D)
    (hb : ∀ i s, bad i s → Odd s.card) :
    oddTotientMass D (rosserArithmeticWeight Q D false) ≤
      oddTotientMass D (goodLower bad Q D) := by
  have hp (p) (hq : p ∈ Q) := (hQ p hq).1
  have hg (p) (hq : p ∈ Q) : 0 ≤ phiWeight p ∧ phiWeight p ≤ 1 := by
    have h2 : 2 < p := lt_of_le_of_ne (hp p hq).two_le (by
      rintro rfl
      exact (by decide : ¬Odd (2:ℕ)) (hQ 2 hq).2)
    exact phiWeight_bounds h2
  have hs (n) (hn : rosserArithmeticWeight Q D false n ≠ 0) :
      n ∈ (Q.prod id).divisors ∧ Odd n ∧ n ≤ D := by
    obtain ⟨hd,ho,hl,_⟩ := rosserArithmeticWeight_support _ _ _ hQ hn
    exact ⟨hd,ho,hl.le⟩
  rw [oddMass_on_sets hp _ hs, oddMass_on_sets hp _ (fun n hn => hs n (goodLower_ne_zero hn))]
  refine le_trans ?_ ((lower_mask_data hp hD hb).weighted_le phiWeight hg |>.trans_eq ?_)
  · exact le_of_eq (sum_congr rfl (fun _ h => by rw [lower_on_prod hp (mem_powerset.mp h)]))
  · exact sum_congr rfl (fun _ h => by rw [good_on_prod hp (mem_powerset.mp h)])

end WangSieve

end
end
