import Conjectures.Cuts.Taske724d7d203de1af512de02c5
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.TotientDensity
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.SieveRegions
import Conjectures.Goldbach.RoughFifthMass

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/SieveLayers.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
# Pointwise Rosser inequalities and main terms

Adapted from logtrusoul, Dyadic2kLitRiNarrowStripSieve (Apache-2.0).
These excerpts use the shared Fourier and character lemmas from
Dyadic2kLitHighModulusGhClosure to avoid duplicate declarations.
-/

/- RosserPointwise -/
section
/-! The pointwise Rosser combinatorics are adapted from the Goldbach workbench's
`Conjectures.Cuts.Task99e80d58f6e0903252cdff36`. -/

namespace Dyadic2k.RI
noncomputable section

open Finset
open scoped Classical

private def IsLowerMoebiusOn (P : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, n ∣ P → (∑ d ∈ n.divisors, f d) ≤ if n = 1 then 1 else 0

private def IsUpperMoebiusOn (P : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, n ∣ P → (if n = 1 then 1 else 0) ≤ ∑ d ∈ n.divisors, f d

def LowerRosserAdmissibleSet (D : ℕ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, Even ((s.filter (fun q => p ≤ q)).card) →
    (s.filter (fun q => p ≤ q)).prod id * p ^ 2 < D

def LowerRosserAdmissible (D d : ℕ) : Prop :=
  LowerRosserAdmissibleSet D d.primeFactors

noncomputable def lowerRosserSetWeight (D : ℕ) (s : Finset ℕ) : ℝ :=
  if s.prod id < D ∧ LowerRosserAdmissibleSet D s then
    if Even s.card then 1 else -1
  else 0

private theorem sum_divisors_eq_sum_primeFactors_powerset {n : ℕ}
    (hn : Squarefree n) (f : ℕ → ℝ) :
    ∑ d ∈ n.divisors, f d =
      ∑ s ∈ n.primeFactors.powerset, f (s.prod id) := by
  simpa only [Nat.divisors_filter_squarefree_of_squarefree hn, Nat.factors_eq,
    List.toFinset_coe, Nat.toFinset_factors, Finset.prod_val] using
    (Nat.sum_divisors_filter_squarefree (f := f) hn.ne_zero)

private theorem lowerRosserAdmissibleSet_insert_min_of_even
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p) (hs : LowerRosserAdmissibleSet D s)
    (heven : Even s.card) :
    LowerRosserAdmissibleSet D (insert q s) := by
  intro p hp hcard
  obtain hp_eq | hp_s := Finset.mem_insert.mp hp
  · subst p
    have hfilter : (insert q s).filter (fun r ↦ q ≤ r) = insert q s :=
      Finset.filter_eq_self.mpr fun r hr ↦ by
        obtain rfl | hr_s := Finset.mem_insert.mp hr
        · exact le_rfl
        · exact hqmin r hr_s
    rw [hfilter, Finset.card_insert_of_notMem hqs, Nat.even_add_one] at hcard
    exact (hcard heven).elim
  · have hpq : ¬p ≤ q := by
      rw [not_le]
      exact lt_of_le_of_ne (hqmin p hp_s) (Ne.symm fun h ↦ hqs (h ▸ hp_s))
    have hfilter : (insert q s).filter (fun r ↦ p ≤ r) =
        s.filter (fun r ↦ p ≤ r) := by
      simp [Finset.filter_insert, hpq]
    rw [hfilter] at hcard ⊢
    exact hs p hp_s hcard

private theorem lowerRosserAdmissibleSet_of_insert_min
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : LowerRosserAdmissibleSet D (insert q s)) :
    LowerRosserAdmissibleSet D s := by
  intro p hp hcard
  have hpq : ¬p ≤ q := by
    rw [not_le]
    exact lt_of_le_of_ne (hqmin p hp) (Ne.symm fun h ↦ hqs (h ▸ hp))
  have hfilter : (insert q s).filter (fun r ↦ p ≤ r) =
      s.filter (fun r ↦ p ≤ r) := by
    simp [Finset.filter_insert, hpq]
  rw [← hfilter] at hcard ⊢
  exact hs p (Finset.mem_insert_of_mem hp) hcard

private theorem prod_insert_min_lt_of_lowerRosserAdmissibleSet_even
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : LowerRosserAdmissibleSet D s) (heven : Even s.card) :
    (insert q s).prod id < D := by
  by_cases hs0 : s = ∅
  · subst s
    simpa using hqD
  · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs0
    let p := s.min' hsne
    have hp : p ∈ s := Finset.min'_mem s hsne
    have hpmin : ∀ r ∈ s, p ≤ r := fun r hr ↦ Finset.min'_le s r hr
    have hfilter : s.filter (fun r ↦ p ≤ r) = s :=
      Finset.filter_eq_self.mpr hpmin
    have htest := hs p hp (by simpa [hfilter] using heven)
    rw [hfilter] at htest
    have hqp2 : q ≤ p ^ 2 := by
      calc
        q ≤ p := hqmin p hp
        _ ≤ p * p := Nat.le_mul_of_pos_right p
          (lt_of_lt_of_le hqprime.pos (hqmin p hp))
        _ = p ^ 2 := by ring
    rw [Finset.prod_insert hqs]
    exact lt_of_le_of_lt (by
      simpa [mul_comm] using Nat.mul_le_mul_right (s.prod id) hqp2) htest

private theorem lowerRosserSetWeight_pair_nonpos
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p) :
    lowerRosserSetWeight D s + lowerRosserSetWeight D (insert q s) ≤ 0 := by
  have hcard : (insert q s).card = s.card + 1 :=
    Finset.card_insert_of_notMem hqs
  by_cases heven : Even s.card
  · have hodd : ¬Even (insert q s).card := by
      rw [hcard, Nat.even_add_one]
      exact not_not_intro heven
    by_cases hbase :
        s.prod id < D ∧ LowerRosserAdmissibleSet D s
    · have hins :
          (insert q s).prod id < D ∧
            LowerRosserAdmissibleSet D (insert q s) :=
        ⟨prod_insert_min_lt_of_lowerRosserAdmissibleSet_even
            hqs hqprime hqD hqmin hbase.2 heven,
          lowerRosserAdmissibleSet_insert_min_of_even
            hqs hqmin hbase.2 heven⟩
      unfold lowerRosserSetWeight
      rw [ite_eq_left hbase, ite_eq_left hins, ite_eq_left heven, ite_eq_right hodd]
      norm_num
    · unfold lowerRosserSetWeight
      rw [ite_eq_right hbase]
      split <;> norm_num
  · have hinsEven : Even (insert q s).card := by
      rw [hcard, Nat.even_add_one]
      exact heven
    have hback :
        (insert q s).prod id < D ∧
            LowerRosserAdmissibleSet D (insert q s) →
          s.prod id < D ∧ LowerRosserAdmissibleSet D s := by
      intro hins
      refine ⟨?_, lowerRosserAdmissibleSet_of_insert_min hqs hqmin hins.2⟩
      exact lt_of_le_of_lt (by
        rw [Finset.prod_insert hqs]
        exact Nat.le_mul_of_pos_left (s.prod id) hqprime.pos) hins.1
    by_cases hbase :
        s.prod id < D ∧ LowerRosserAdmissibleSet D s
    · unfold lowerRosserSetWeight
      rw [ite_eq_left hbase, ite_eq_right heven]
      split <;> norm_num
    · have hins :
          ¬((insert q s).prod id < D ∧
            LowerRosserAdmissibleSet D (insert q s)) :=
        fun h ↦ hbase (hback h)
      unfold lowerRosserSetWeight
      rw [ite_eq_right hbase, ite_eq_right hins]
      norm_num

private theorem sum_lowerRosserSetWeight_nonpos
    {D : ℕ} {S : Finset ℕ} (hS : S.Nonempty)
    (hprime : ∀ p ∈ S, p.Prime) (hD : ∀ p ∈ S, p < D) :
    ∑ s ∈ S.powerset, lowerRosserSetWeight D s ≤ 0 := by
  let q := S.min' hS
  let T := S.erase q
  have hqS : q ∈ S := Finset.min'_mem S hS
  have hqT : q ∉ T := by simp [T]
  have hST : insert q T = S := Finset.insert_erase hqS
  rw [← hST, Finset.sum_powerset_insert hqT, ← Finset.sum_add_distrib]
  apply Finset.sum_nonpos
  intro s hs
  have hsubT : s ⊆ T := Finset.mem_powerset.mp hs
  have hqs : q ∉ s := fun h ↦ hqT (hsubT h)
  apply lowerRosserSetWeight_pair_nonpos hqs (hprime q hqS) (hD q hqS)
  intro p hp
  exact Finset.min'_le S p (Finset.erase_subset q S (hsubT hp))

noncomputable def lowerRosserWeight (P D d : ℕ) : ℝ :=
  if d ∈ P.divisors ∧ d < D ∧ LowerRosserAdmissible D d then
    if Even d.primeFactors.card then 1 else -1
  else 0

private theorem lowerRosserWeight_prod_eq_setWeight {P D : ℕ}
    (hP : Squarefree P) {s : Finset ℕ} (hsub : s ⊆ P.primeFactors) :
    lowerRosserWeight P D (s.prod id) = lowerRosserSetWeight D s := by
  have hprime : ∀ p ∈ s, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (hsub hp)
  have hdiv : s.prod id ∈ P.divisors := by
    rw [Nat.mem_divisors]
    refine ⟨?_, hP.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hP]
    simpa only [id_eq] using
      Finset.prod_dvd_prod_of_subset s P.primeFactors id hsub
  have hpf : (s.prod id).primeFactors = s := by
    simpa only [id_eq] using Nat.primeFactors_prod hprime
  unfold lowerRosserWeight lowerRosserSetWeight LowerRosserAdmissible
  rw [hpf]
  simp only [hdiv, true_and]

def IsLowerRosserCertificate (P D : ℕ) : Prop :=
  IsLowerMoebiusOn P (lowerRosserWeight P D)

theorem lowerRosserWeight_certificate {P D : ℕ} (hP : Squarefree P)
    (hP0 : P ≠ 0) (hD : ∀ p ∈ P.primeFactors, p < D) :
    IsLowerRosserCertificate P D := by
  intro n hn
  have hnSquarefree : Squarefree n := Squarefree.squarefree_of_dvd hn hP
  rw [sum_divisors_eq_sum_primeFactors_powerset hnSquarefree]
  by_cases hn1 : n = 1
  · subst n
    simp only [Nat.primeFactors_one, Finset.powerset_empty,
      Finset.sum_singleton, Finset.prod_empty]
    unfold lowerRosserWeight
    split <;> norm_num
  · rw [ite_eq_right hn1]
    have hnFactors : n.primeFactors.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rcases Nat.primeFactors_eq_empty.mp hempty with hn0 | hn_one
      · exact hnSquarefree.ne_zero hn0
      · exact hn1 hn_one
    have hsub : n.primeFactors ⊆ P.primeFactors :=
      Nat.primeFactors_mono hn hP0
    calc
      ∑ s ∈ n.primeFactors.powerset, lowerRosserWeight P D (s.prod id) =
          ∑ s ∈ n.primeFactors.powerset, lowerRosserSetWeight D s := by
        apply Finset.sum_congr rfl
        intro s hs
        exact lowerRosserWeight_prod_eq_setWeight hP
          ((Finset.mem_powerset.mp hs).trans hsub)
      _ ≤ 0 := sum_lowerRosserSetWeight_nonpos hnFactors
        (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
        (fun p hp ↦ hD p (hsub hp))

theorem lowerRosserWeight_divisor_sum {P D n : ℕ}
    (hcert : IsLowerRosserCertificate P D) (hn : n ∣ P) :
    ∑ d ∈ n.divisors, lowerRosserWeight P D d ≤ if n = 1 then 1 else 0 :=
  hcert n hn

def UpperRosserAdmissibleSet (D : ℕ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, ¬Even ((s.filter (fun q => p ≤ q)).card) →
    (s.filter (fun q => p ≤ q)).prod id * p ^ 2 < D

def UpperRosserAdmissible (D d : ℕ) : Prop :=
  UpperRosserAdmissibleSet D d.primeFactors

noncomputable def upperRosserSetWeight (D : ℕ) (s : Finset ℕ) : ℝ :=
  if s.prod id < D ∧ UpperRosserAdmissibleSet D s then
    if Even s.card then 1 else -1
  else 0

def UpperRosserBoundarySet (D q : ℕ) (s : Finset ℕ) : Prop :=
  Even s.card ∧
    s.prod id < D ∧ UpperRosserAdmissibleSet D s ∧
    ¬((insert q s).prod id < D ∧
      UpperRosserAdmissibleSet D (insert q s))

private theorem upperRosserAdmissibleSet_insert_min_of_odd
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p) (hs : UpperRosserAdmissibleSet D s)
    (hodd : ¬Even s.card) :
    UpperRosserAdmissibleSet D (insert q s) := by
  intro p hp hcard
  obtain hp_eq | hp_s := Finset.mem_insert.mp hp
  · subst p
    have hfilter : (insert q s).filter (fun r ↦ q ≤ r) = insert q s :=
      Finset.filter_eq_self.mpr fun r hr ↦ by
        obtain rfl | hr_s := Finset.mem_insert.mp hr
        · exact le_rfl
        · exact hqmin r hr_s
    have hinsEven : Even (insert q s).card := by
      rw [Finset.card_insert_of_notMem hqs, Nat.even_add_one]
      exact hodd
    rw [hfilter] at hcard
    exact (hcard hinsEven).elim
  · have hpq : ¬p ≤ q := by
      rw [not_le]
      exact lt_of_le_of_ne (hqmin p hp_s) (Ne.symm fun h ↦ hqs (h ▸ hp_s))
    have hfilter : (insert q s).filter (fun r ↦ p ≤ r) =
        s.filter (fun r ↦ p ≤ r) := by
      simp [Finset.filter_insert, hpq]
    rw [hfilter] at hcard ⊢
    exact hs p hp_s hcard

private theorem upperRosserAdmissibleSet_of_insert_min
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : UpperRosserAdmissibleSet D (insert q s)) :
    UpperRosserAdmissibleSet D s := by
  intro p hp hcard
  have hpq : ¬p ≤ q := by
    rw [not_le]
    exact lt_of_le_of_ne (hqmin p hp) (Ne.symm fun h ↦ hqs (h ▸ hp))
  have hfilter : (insert q s).filter (fun r ↦ p ≤ r) =
      s.filter (fun r ↦ p ≤ r) := by
    simp [Finset.filter_insert, hpq]
  rw [← hfilter] at hcard ⊢
  exact hs p (Finset.mem_insert_of_mem hp) hcard

private theorem prod_insert_min_lt_of_upperRosserAdmissibleSet_odd
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : UpperRosserAdmissibleSet D s) (hodd : ¬Even s.card) :
    (insert q s).prod id < D := by
  by_cases hs0 : s = ∅
  · subst s
    simpa using hqD
  · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs0
    let p := s.min' hsne
    have hp : p ∈ s := Finset.min'_mem s hsne
    have hpmin : ∀ r ∈ s, p ≤ r := fun r hr ↦ Finset.min'_le s r hr
    have hfilter : s.filter (fun r ↦ p ≤ r) = s :=
      Finset.filter_eq_self.mpr hpmin
    have htest := hs p hp (by simpa [hfilter] using hodd)
    rw [hfilter] at htest
    have hqp2 : q ≤ p ^ 2 := by
      calc
        q ≤ p := hqmin p hp
        _ ≤ p * p := Nat.le_mul_of_pos_right p
          (lt_of_lt_of_le hqprime.pos (hqmin p hp))
        _ = p ^ 2 := by ring
    rw [Finset.prod_insert hqs]
    exact lt_of_le_of_lt (by
      simpa [mul_comm] using Nat.mul_le_mul_right (s.prod id) hqp2) htest

theorem upperRosserSetWeight_pair_eq_euler_add_boundary
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p) (nuq : ℝ) :
    upperRosserSetWeight D s +
        nuq * upperRosserSetWeight D (insert q s) =
      (1 - nuq) * upperRosserSetWeight D s +
        if UpperRosserBoundarySet D q s then nuq else 0 := by
  have hcard : (insert q s).card = s.card + 1 :=
    Finset.card_insert_of_notMem hqs
  by_cases hbase :
      s.prod id < D ∧ UpperRosserAdmissibleSet D s
  · by_cases heven : Even s.card
    · have hodd : ¬Even (insert q s).card := by
        rw [hcard, Nat.even_add_one]
        exact not_not_intro heven
      have hsD : (∏ p ∈ s, p) < D := by
        simpa only [id_eq] using hbase.1
      by_cases hins :
          (insert q s).prod id < D ∧
            UpperRosserAdmissibleSet D (insert q s)
      · have hinsD : (∏ p ∈ insert q s, p) < D := by
          simpa only [id_eq] using hins.1
        simp [upperRosserSetWeight, UpperRosserBoundarySet, hsD, hbase.2,
          heven, hinsD, hins.2, hodd]
        ring
      · have hins' :
            ¬((∏ p ∈ insert q s, p) < D ∧
              UpperRosserAdmissibleSet D (insert q s)) := by
          simpa only [id_eq] using hins
        simp [upperRosserSetWeight, UpperRosserBoundarySet, hsD, hbase.2,
          heven, hins']
    · have hinsEven : Even (insert q s).card := by
        rw [hcard, Nat.even_add_one]
        exact heven
      have hins :
          (insert q s).prod id < D ∧
            UpperRosserAdmissibleSet D (insert q s) :=
        ⟨prod_insert_min_lt_of_upperRosserAdmissibleSet_odd
            hqs hqprime hqD hqmin hbase.2 heven,
          upperRosserAdmissibleSet_insert_min_of_odd
            hqs hqmin hbase.2 heven⟩
      have hsD : (∏ p ∈ s, p) < D := by
        simpa only [id_eq] using hbase.1
      have hinsD : (∏ p ∈ insert q s, p) < D := by
        simpa only [id_eq] using hins.1
      simp [upperRosserSetWeight, UpperRosserBoundarySet, hsD, hbase.2,
        heven, hinsD, hins.2, hinsEven]
      ring
  · have hins :
        ¬((insert q s).prod id < D ∧
          UpperRosserAdmissibleSet D (insert q s)) := by
      intro hins
      apply hbase
      refine ⟨?_, upperRosserAdmissibleSet_of_insert_min hqs hqmin hins.2⟩
      exact lt_of_le_of_lt (by
        rw [Finset.prod_insert hqs]
        exact Nat.le_mul_of_pos_left (s.prod id) hqprime.pos) hins.1
    have hbase' :
        ¬((∏ p ∈ s, p) < D ∧ UpperRosserAdmissibleSet D s) := by
      simpa only [id_eq] using hbase
    have hins' :
        ¬((∏ p ∈ insert q s, p) < D ∧
          UpperRosserAdmissibleSet D (insert q s)) := by
      simpa only [id_eq] using hins
    simp [upperRosserSetWeight, UpperRosserBoundarySet, hbase', hins']

private theorem upperRosserSetWeight_pair_nonneg
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p) :
    0 ≤ upperRosserSetWeight D s + upperRosserSetWeight D (insert q s) := by
  -- Specialize the Euler-factor identity to unit density: only the boundary remains.
  have hpair := upperRosserSetWeight_pair_eq_euler_add_boundary
    hqs hqprime hqD hqmin (1 : ℝ)
  simp only [one_mul, sub_self, zero_mul, zero_add] at hpair
  rw [hpair]
  split_ifs <;> norm_num

private theorem sum_upperRosserSetWeight_nonneg
    {D : ℕ} {S : Finset ℕ} (hS : S.Nonempty)
    (hprime : ∀ p ∈ S, p.Prime) (hD : ∀ p ∈ S, p < D) :
    0 ≤ ∑ s ∈ S.powerset, upperRosserSetWeight D s := by
  let q := S.min' hS
  let T := S.erase q
  have hqS : q ∈ S := Finset.min'_mem S hS
  have hqT : q ∉ T := by simp [T]
  have hST : insert q T = S := Finset.insert_erase hqS
  have hdis : Disjoint T.powerset (T.powerset.image (insert q)) := by
    rw [Finset.disjoint_left]
    intro s hs hsi
    have hqnot : q ∉ s :=
      fun hqs ↦ hqT (Finset.mem_powerset.mp hs hqs)
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hsi
    exact hqnot (Finset.mem_insert_self q u)
  have hinj :
      Set.InjOn (insert q) (↑T.powerset : Set (Finset ℕ)) := by
    intro s hs u hu hsu
    have hqs : q ∉ s :=
      fun h ↦ hqT (Finset.mem_powerset.mp hs h)
    have hqu : q ∉ u :=
      fun h ↦ hqT (Finset.mem_powerset.mp hu h)
    have heq := congrArg (fun v : Finset ℕ ↦ v.erase q) hsu
    simpa [Finset.erase_insert, hqs, hqu] using heq
  rw [← hST, Finset.powerset_insert, Finset.sum_union hdis,
    Finset.sum_image hinj, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro s hs
  have hsubT : s ⊆ T := Finset.mem_powerset.mp hs
  have hqs : q ∉ s := fun h ↦ hqT (hsubT h)
  apply upperRosserSetWeight_pair_nonneg hqs (hprime q hqS) (hD q hqS)
  intro p hp
  exact Finset.min'_le S p (Finset.erase_subset q S (hsubT hp))

noncomputable def upperRosserWeight (P D d : ℕ) : ℝ :=
  if d ∈ P.divisors ∧ d < D ∧ UpperRosserAdmissible D d then
    if Even d.primeFactors.card then 1 else -1
  else 0

private theorem upperRosserWeight_prod_eq_setWeight {P D : ℕ}
    (hP : Squarefree P) {s : Finset ℕ} (hsub : s ⊆ P.primeFactors) :
    upperRosserWeight P D (s.prod id) = upperRosserSetWeight D s := by
  have hprime : ∀ p ∈ s, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (hsub hp)
  have hdiv : s.prod id ∈ P.divisors := by
    rw [Nat.mem_divisors]
    refine ⟨?_, hP.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hP]
    simpa only [id_eq] using
      Finset.prod_dvd_prod_of_subset s P.primeFactors id hsub
  have hpf : (s.prod id).primeFactors = s := by
    simpa only [id_eq] using Nat.primeFactors_prod hprime
  unfold upperRosserWeight upperRosserSetWeight UpperRosserAdmissible
  rw [hpf]
  simp only [hdiv, true_and]

theorem abs_upperRosserWeight_le_one (P D d : ℕ) :
    |upperRosserWeight P D d| ≤ 1 := by
  unfold upperRosserWeight
  split
  · split <;> norm_num
  · norm_num

def IsUpperRosserCertificate (P D : ℕ) : Prop :=
  IsUpperMoebiusOn P (upperRosserWeight P D)

theorem upperRosserWeight_certificate {P D : ℕ} (hP : Squarefree P)
    (hP0 : P ≠ 0) (hD1 : 1 < D) (hD : ∀ p ∈ P.primeFactors, p < D) :
    IsUpperRosserCertificate P D := by
  intro n hn
  have hnSquarefree : Squarefree n := Squarefree.squarefree_of_dvd hn hP
  rw [sum_divisors_eq_sum_primeFactors_powerset hnSquarefree]
  by_cases hn1 : n = 1
  · subst n
    simp [upperRosserWeight, UpperRosserAdmissible,
      UpperRosserAdmissibleSet, hP0, hD1]
  · rw [ite_eq_right hn1]
    have hnFactors : n.primeFactors.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rcases Nat.primeFactors_eq_empty.mp hempty with hn0 | hn_one
      · exact hnSquarefree.ne_zero hn0
      · exact hn1 hn_one
    have hsub : n.primeFactors ⊆ P.primeFactors :=
      Nat.primeFactors_mono hn hP0
    calc
      0 ≤ ∑ s ∈ n.primeFactors.powerset, upperRosserSetWeight D s :=
        sum_upperRosserSetWeight_nonneg hnFactors
          (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
          (fun p hp ↦ hD p (hsub hp))
      _ = ∑ s ∈ n.primeFactors.powerset,
          upperRosserWeight P D (s.prod id) := by
        apply Finset.sum_congr rfl
        intro s hs
        symm
        exact upperRosserWeight_prod_eq_setWeight hP
          ((Finset.mem_powerset.mp hs).trans hsub)

theorem upperRosserWeight_divisor_sum {P D n : ℕ}
    (hcert : IsUpperRosserCertificate P D) (hn : n ∣ P) :
    (if n = 1 then 1 else 0) ≤
      ∑ d ∈ n.divisors, upperRosserWeight P D d :=
  hcert n hn

def mainRosser (P : Finset ℕ) (D : ℕ) (t : Bool) (d : ℕ) : ℝ :=
  if t then upperRosserWeight (∏ p ∈ P, p) D d else lowerRosserWeight (∏ p ∈ P, p) D d

open Finset in
noncomputable def tuplePrimes {r : ℕ} (x : Fin r → ℕ) : Finset ℕ := univ.image x
open Finset in
theorem tuple_primes_facts {r : ℕ} {x : Fin r → ℕ} (hx : StrictAnti x) (hp : ∀ i,(x i).Prime) :
    (∏ i,x i).primeFactors=tuplePrimes x ∧ (tuplePrimes x).card=r ∧
    ∀ i : Fin r,((tuplePrimes x).filter (x i ≤ ·))=(Iic i).image x := by
  classical
  have hpr (p : ℕ) (h : p∈tuplePrimes x) : p.Prime := by obtain ⟨i,_,rfl⟩ := mem_image.mp h; exact hp i
  have he : (∏ p∈tuplePrimes x,p)=∏ i,x i := by
    dsimp only [tuplePrimes]; rw [prod_image (fun i _ j _ (h : x i=x j) => hx.injective h)]
  refine ⟨he ▸ Nat.primeFactors_prod hpr,?_,?_⟩
  · simp [tuplePrimes,card_image_of_injective _ hx.injective]
  · intro i; ext p; constructor
    · intro h; obtain ⟨hv,hle⟩ := mem_filter.mp h; obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨j,mem_Iic.mpr (hx.le_iff_ge.mp hle),rfl⟩
    · rintro h; obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_image.mpr ⟨j,mem_univ _,rfl⟩,hx.antitone (mem_Iic.mp hj)⟩
open Finset in
noncomputable def descendingTuple (S : Finset ℕ) {r : ℕ} (h : S.card=r) (i : Fin r) :=
  S.orderEmbOfFin h i.rev
theorem descending_tuple_anti (S : Finset ℕ) {r : ℕ} (h : S.card=r) : StrictAnti (descendingTuple S h) :=
  fun _ _ hij => (S.orderEmbOfFin h).strictMono (Fin.rev_lt_rev.mpr hij)
theorem descending_tuple_unique {r : ℕ} {x : Fin r → ℕ} (hx : StrictAnti x)
    {S : Finset ℕ} (hcard : S.card=r) (hmem : ∀ i,x i∈S) : x=descendingTuple S hcard := by
  have hm : StrictMono (fun i : Fin r => x i.rev) := fun _ _ h => hx (Fin.rev_lt_rev.mpr h)
  have he := Finset.orderEmbOfFin_unique hcard (fun i : Fin r => hmem i.rev) hm
  funext i; simpa only [Fin.rev_rev,descendingTuple] using congrFun he i.rev
open Finset in
theorem descending_tuple_product {d r : ℕ} (hd : Squarefree d) (h : d.primeFactors.card=r) :
    ∏ i : Fin r,descendingTuple d.primeFactors h i=d := by
  let x := descendingTuple d.primeFactors h
  have hx := descending_tuple_anti d.primeFactors h
  have hmem (i : Fin r) : x i∈d.primeFactors := d.primeFactors.orderEmbOfFin_mem h i.rev
  have hsub : tuplePrimes x⊆d.primeFactors := by intro p hp; obtain ⟨i,_,rfl⟩ := mem_image.mp hp; exact hmem i
  have hcard := (tuple_primes_facts hx (fun i => Nat.prime_of_mem_primeFactors (hmem i))).2.1
  change (tuplePrimes x).card=r at hcard
  have he := eq_of_subset_of_card_le hsub (h.trans hcard.symm).le
  calc
    _ = ∏ p∈tuplePrimes x,p := by dsimp only [tuplePrimes]; rw [prod_image (fun i _ j _ (h : x i=x j) => hx.injective h)]
    _ = _ := by rw [he,Nat.prod_primeFactors_of_squarefree hd]

open Finset in
theorem tuple_rosser_admissibility {r D : ℕ} (t : Bool) {x : Fin r → ℕ}
    (hx : StrictAnti x) (hp : ∀ i,(x i).Prime) :
    tupleRosserCut D t x ↔ (∏ i,x i) < D ∧
      (if t then UpperRosserAdmissibleSet D (tuplePrimes x) else LowerRosserAdmissibleSet D (tuplePrimes x)) := by
  classical
  have h := tuple_primes_facts hx hp
  have hcard (i : Fin r) : ((tuplePrimes x).filter (x i ≤ ·)).card=i.val+1 := by
    rw [h.2.2 i,card_image_of_injective _ hx.injective]; simp
  have hprod (i : Fin r) : (((tuplePrimes x).filter (x i ≤ ·)).prod id)=∏ j∈Iic i,x j := by
    rw [h.2.2 i,prod_image (fun a _ b _ (he : x a=x b) => hx.injective he)]; rfl
  have hm (i : Fin r) : x i∈tuplePrimes x := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  constructor
  · rintro ⟨_,hv,hh⟩; refine ⟨hv,?_⟩
    cases t
    · intro p hpm he; obtain ⟨i,_,rfl⟩ := mem_image.mp hpm
      rw [hprod i]; apply hh i; simpa only [hcard i,Bool.false_eq_true,ite_false] using he
    · intro p hpm he; obtain ⟨i,_,rfl⟩ := mem_image.mp hpm
      rw [hprod i]; apply hh i; simpa only [hcard i,ite_true] using he
  · rintro ⟨hv,hh⟩; refine ⟨hx,hv,?_⟩; intro i he
    cases t
    · change LowerRosserAdmissibleSet D (tuplePrimes x) at hh
      rw [←hprod i]; apply hh _ (hm i); rwa [hcard i]
    · change UpperRosserAdmissibleSet D (tuplePrimes x) at hh
      rw [←hprod i]; apply hh _ (hm i); rwa [hcard i]
open scoped Classical in
open Finset in
def rosserPermitted (P : Finset ℕ) (D : ℕ) (t : Bool) (d : ℕ) : Prop :=
  d∈(∏ p∈P,p).divisors ∧ d < D ∧
    (if t then UpperRosserAdmissibleSet D d.primeFactors else LowerRosserAdmissibleSet D d.primeFactors)
open scoped Classical in
open Finset in
theorem rosser_signed_indicator (P : Finset ℕ) (D : ℕ) (t : Bool) (d : ℕ) :
    mainRosser P D t d = if rosserPermitted P D t d then (-1:ℝ)^d.primeFactors.card else 0 := by
  classical
  by_cases h : rosserPermitted P D t d
  · rw [ite_eq_left h,neg_one_pow_eq_ite]
    cases t
    · unfold mainRosser; rw [ite_eq_right Bool.false_ne_true,lowerRosserWeight,ite_eq_left (show d∈(∏ p∈P,p).divisors ∧ d < D ∧ LowerRosserAdmissible D d from h)]
    · unfold mainRosser; rw [ite_eq_left rfl,upperRosserWeight,ite_eq_left (show d∈(∏ p∈P,p).divisors ∧ d < D ∧ UpperRosserAdmissible D d from h)]
  · rw [ite_eq_right h]; cases t
    · unfold mainRosser; rw [ite_eq_right Bool.false_ne_true,lowerRosserWeight,ite_eq_right (show ¬(d∈(∏ p∈P,p).divisors ∧ d < D ∧ LowerRosserAdmissible D d) from h)]
    · unfold mainRosser; rw [ite_eq_left rfl,upperRosserWeight,ite_eq_right (show ¬(d∈(∏ p∈P,p).divisors ∧ d < D ∧ UpperRosserAdmissible D d) from h)]
open Finset in
theorem legal_tuple_properties {P : Finset ℕ} (hp : ∀ p∈P,p.Prime)
    {r D : ℕ} {t : Bool} {x : Fin r → ℕ} (hmem : ∀ i,x i∈P) (hx : tupleRosserCut D t x) :
    let d := ∏ i,x i
    rosserPermitted P D t d ∧ d.primeFactors.card=r ∧ ∀ i,x i∈d.primeFactors := by
  classical
  intro d
  have hpr (i : Fin r) := hp _ (hmem i)
  have ht := tuple_primes_facts hx.1 hpr
  have hpf : d.primeFactors=tuplePrimes x := ht.1
  have hprod : (∏ p∈tuplePrimes x,p)=d := by
    dsimp only [tuplePrimes]; rw [prod_image (fun a _ b _ (he : x a=x b) => hx.1.injective he)]
  have hsub : tuplePrimes x⊆P := by intro p h; obtain ⟨i,_,rfl⟩ := mem_image.mp h; exact hmem i
  have hdv : d∣∏ p∈P,p := hprod ▸ prod_dvd_prod_of_subset (tuplePrimes x) P id hsub
  have h₀ := prod_pos (fun p h => (hp p h).pos)
  have hab := (tuple_rosser_admissibility t hx.1 hpr).mp hx
  refine ⟨⟨Nat.mem_divisors.mpr ⟨hdv,h₀.ne'⟩,hab.1,?_⟩,hpf ▸ ht.2.1,?_⟩
  · rw [hpf]; exact hab.2
  · intro i; rw [hpf]; exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
open Finset in
theorem permitted_tuple_exists {P : Finset ℕ} (hp : ∀ p∈P,p.Prime)
    {r D d : ℕ} {t : Bool} (h : rosserPermitted P D t d) (hc : d.primeFactors.card=r) :
    ∃ x : Fin r → ℕ,(∀ i,x i∈P) ∧ tupleRosserCut D t x ∧ ∏ i,x i=d := by
  classical
  let M := ∏ p∈P,p
  have hpf : M.primeFactors=P := Nat.primeFactors_prod hp
  have hM : 0 < M := prod_pos fun p h => (hp p h).pos
  have hsq : Squarefree M := by have hs := Nat.squarefree_prod_primeFactors M; rwa [hpf] at hs
  have hd := Nat.dvd_of_mem_divisors h.1
  have hpr (p : ℕ) (h : p∈d.primeFactors) : p∈P := hpf ▸ Nat.primeFactors_mono hd hM.ne' h
  let x := descendingTuple d.primeFactors hc
  have hx : StrictAnti x := descending_tuple_anti _ _
  have hm (i : Fin r) : x i∈d.primeFactors := d.primeFactors.orderEmbOfFin_mem hc i.rev
  have he : ∏ i,x i=d := descending_tuple_product (hsq.squarefree_of_dvd hd) hc
  have hp' (i : Fin r) := Nat.prime_of_mem_primeFactors (hm i)
  have hset := (tuple_primes_facts hx hp').1; rw [he] at hset
  refine ⟨x,fun i => hpr _ (hm i),(tuple_rosser_admissibility t hx hp').mpr ⟨he ▸ h.2.1,?_⟩,he⟩
  rw [←hset]; exact h.2.2
open scoped Classical in
open Finset in
theorem rosser_degree_exact (r D d : ℕ) (P : Finset ℕ) (hp : ∀ p∈P,p.Prime) (t : Bool) :
    (if d.primeFactors.card=r then mainRosser P D t d else 0) =
      (-1:ℝ)^r * ∑ x∈Fintype.piFinset (fun _ : Fin r => P),
        if tupleRosserCut D t x ∧ (∏ i,x i)=d then 1 else 0 := by
  classical
  let S := Fintype.piFinset (fun _ : Fin r => P)
  have mem {x : Fin r → ℕ} (hx : x∈S) (h : tupleRosserCut D t x) (he : (∏ i,x i)=d) :
      rosserPermitted P D t d ∧ d.primeFactors.card=r ∧ ∀ i,x i∈d.primeFactors := by
    exact he ▸ legal_tuple_properties hp (Fintype.mem_piFinset.mp hx) h
  rw [rosser_signed_indicator]
  by_cases h : rosserPermitted P D t d ∧ d.primeFactors.card=r
  · obtain ⟨x,hx,hl,he⟩ := permitted_tuple_exists hp h.1 h.2
    have hmem : x∈S := Fintype.mem_piFinset.mpr hx
    have hu (y : Fin r → ℕ) (hy : y∈S) (hyl : tupleRosserCut D t y) (hey : (∏ i,y i)=d) : y=x := by
      rw [descending_tuple_unique hyl.1 h.2 (mem hy hyl hey).2.2,
        descending_tuple_unique hl.1 h.2 (mem hmem hl he).2.2]
    rw [sum_eq_single_of_mem x hmem (fun y hy hne => ite_eq_right (fun hh => hne (hu y hy hh.1 hh.2)))]
    simp only [ite_eq_left h.1, ite_eq_left (And.intro hl he), h.2, mul_one, ite_true]
  · have hz (x : Fin r → ℕ) (hx : x∈S) : ¬(tupleRosserCut D t x ∧ (∏ i,x i)=d) := by
      rintro ⟨hl,he⟩; exact h ⟨(mem hx hl he).1,(mem hx hl he).2.1⟩
    rw [sum_eq_zero (fun x hx => ite_eq_right (hz x hx)),mul_zero]
    by_cases hc : d.primeFactors.card=r
    · rw [ite_eq_left hc,ite_eq_right (fun h' => h ⟨h',hc⟩)]
    · rw [ite_eq_right hc]

theorem rosser_degree_eq_count (P : Finset ℕ) (D r d : ℕ) (t : Bool)
    (hp : ∀ p ∈ P, p.Prime) :
    (if d.primeFactors.card = r then mainRosser P D t d else 0) =
      (-1 : ℝ) ^ r * (rosserDegreeCount P r D t d).re := by
  rw [rosser_degree_exact r D d P hp t]
  unfold rosserDegreeCount
  rw [Complex.re_sum]
  congr 1
  exact sum_congr rfl (fun x _ => by split <;> simp)

def sieveSetIndicator (P : Finset ℕ) (m : ℕ) : ℝ :=
  if ∀ p ∈ P, ¬ p ∣ m then 1 else 0

private theorem divisorSum_eq_gcd_of_support (f : ℕ → ℝ) {m W : ℕ} (hm : m ≠ 0) (hW : W ≠ 0)
    (hf : ∀ d, d ∉ W.divisors → f d = 0) :
    divisorSum f m = divisorSum f (m.gcd W) := by
  unfold divisorSum
  symm
  apply sum_subset
  · exact fun d hd => Nat.mem_divisors.mpr
      ⟨(Nat.mem_divisors.mp hd).1.trans (Nat.gcd_dvd_left _ _), hm⟩
  · intro d hd hnot
    apply hf
    intro hdW
    exact hnot (Nat.mem_divisors.mpr
      ⟨Nat.dvd_gcd (Nat.mem_divisors.mp hd).1 (Nat.mem_divisors.mp hdW).1,
        by simp [hm, hW]⟩)

/-- Both Rosser pointwise inequalities hold for every positive argument,
    including those divisible by prime powers. -/
theorem rosser_divisor_sum_sandwich (P : Finset ℕ) (D : ℕ) {m : ℕ} (hm : m ≠ 0)
    (hPr : ∀ p ∈ P, p.Prime) (hD : ∀ p ∈ P, p < D) (hD1 : 1 < D) :
    divisorSum (mainRosser P D false) m ≤ sieveSetIndicator P m ∧
      sieveSetIndicator P m ≤ divisorSum (mainRosser P D true) m := by
  let W := ∏ p ∈ P, p
  have hW : 0 < W := prod_pos (fun p hp => (hPr p hp).pos)
  have hPf : W.primeFactors = P := Nat.primeFactors_prod hPr
  have hsq : Squarefree W := by
    have h := Nat.squarefree_prod_primeFactors W
    rwa [hPf] at h
  have hAvoid : m.gcd W = 1 ↔ ∀ p ∈ P, ¬ p ∣ m := by
    constructor
    · intro hg p hp hpm
      have hpW : p ∣ W := dvd_prod_of_mem _ hp
      exact (hPr p hp).not_dvd_one (hg ▸ Nat.dvd_gcd hpm hpW)
    · intro h
      exact Nat.coprime_of_dvd (fun p hp hd hdW =>
        h p (hPf ▸ Nat.mem_primeFactors.mpr ⟨hp, hdW, hW.ne'⟩) hd)
  have hles := lowerRosserWeight_divisor_sum
    (lowerRosserWeight_certificate hsq hW.ne' (fun p hp => hD p (hPf ▸ hp))) (Nat.gcd_dvd_right m W)
  have hues := upperRosserWeight_divisor_sum
    (upperRosserWeight_certificate hsq hW.ne' hD1 (fun p hp => hD p (hPf ▸ hp))) (Nat.gcd_dvd_right m W)
  have hl : divisorSum (lowerRosserWeight W D) m = divisorSum (lowerRosserWeight W D) (m.gcd W) :=
    divisorSum_eq_gcd_of_support _ hm hW.ne' (fun d hd => by simp [lowerRosserWeight, hd])
  have hu : divisorSum (upperRosserWeight W D) m = divisorSum (upperRosserWeight W D) (m.gcd W) :=
    divisorSum_eq_gcd_of_support _ hm hW.ne' (fun d hd => by simp [upperRosserWeight, hd])
  change divisorSum (lowerRosserWeight W D) m ≤ (if ∀ p ∈ P, ¬ p ∣ m then 1 else 0) ∧
    (if ∀ p ∈ P, ¬ p ∣ m then 1 else 0) ≤ divisorSum (upperRosserWeight W D) m
  have hI : (if ∀ p ∈ P, ¬ p ∣ m then (1 : ℝ) else 0) = if m.gcd W = 1 then 1 else 0 := by
    by_cases h : m.gcd W = 1
    · rw [ite_eq_left (hAvoid.mp h), ite_eq_left h]
    · rw [ite_eq_right (fun hh => h (hAvoid.mpr hh)), ite_eq_right h]
  rw [hl, hu, hI]
  exact ⟨hles, hues⟩

end
end Dyadic2k.RI
end

/- WholeRosser -/
section
namespace Dyadic2k.RI
noncomputable section

open Finset

def rosserArithmeticWeight (P : Finset ℕ) (D : ℕ) (t : Bool) : ArithmeticFunction ℝ :=
  ⟨mainRosser P D t, by cases t <;> simp [mainRosser, lowerRosserWeight, upperRosserWeight]⟩

private theorem rosserArithmeticWeight_apply (P : Finset ℕ) (D : ℕ) (t : Bool) (n : ℕ) :
    rosserArithmeticWeight P D t n = mainRosser P D t n := rfl

theorem rosserArithmeticWeight_abs_le_one (P : Finset ℕ) (D : ℕ) (t : Bool) (n : ℕ) :
    |rosserArithmeticWeight P D t n| ≤ 1 := by
  rw [rosserArithmeticWeight_apply, rosser_signed_indicator]
  split <;> simp [abs_pow]

theorem rosserArithmeticWeight_support (P : Finset ℕ) (D : ℕ) (t : Bool)
    (hP : ∀ p ∈ P, p.Prime ∧ Odd p) {n : ℕ} (hn : rosserArithmeticWeight P D t n ≠ 0) :
    n ∈ (∏ p ∈ P, p).divisors ∧ Odd n ∧ n < D ∧ n.primeFactors ⊆ P := by
  have hpos : rosserPermitted P D t n := by
    by_contra h
    exact hn (by rw [rosserArithmeticWeight_apply, rosser_signed_indicator, ite_eq_right h])
  have hp : (∏ p ∈ P, p).primeFactors = P := Nat.primeFactors_prod (fun p hp => (hP p hp).1)
  have hdvd := Nat.mem_divisors.mp hpos.1
  have hodd : Odd (∏ p ∈ P, p) := by
    have hP' : ∀ p ∈ P, Odd p := fun p hp => (hP p hp).2
    clear * - hP'
    induction P using Finset.induction_on with
    | empty => simp
    | insert p P hp ih =>
      rw [prod_insert hp]
      exact (hP' p (mem_insert_self _ _)).mul (ih (fun q hq => hP' q (mem_insert_of_mem hq)))
  have hn' : Odd n := by
    obtain ⟨u, hu⟩ := hdvd.1
    rw [hu] at hodd
    exact (Nat.odd_mul.mp hodd).1
  exact ⟨hpos.1, hn', hpos.2.1, hp ▸ Nat.primeFactors_mono hdvd.1 hdvd.2⟩

def rosserExpansionCost (N r : ℕ) : ℝ :=
  (((Nat.log 2 N + 1 : ℕ) : ℝ) ^ r) *
    (4 * (3 + 2 * Real.log (rosserGridModulus N r)) ^ Fintype.card (RosserRow r))

private theorem rosser_weight_eq_sum_ranks {N D R : ℕ} {b : ℝ} (hb : 0 < b)
    (hN : 1 < N) (hD : D ≤ N) (hR : ⌈1 / b⌉₊ ≤ R)
    (P : Finset ℕ) (t : Bool) (hp : ∀ p ∈ P, p.Prime ∧ (N : ℝ) ^ b ≤ p) (n : ℕ) :
    mainRosser P D t n = ∑ r : Fin (R + 1), (-1 : ℝ) ^ r.val * (rosserDegreeCount P r.val D t n).re := by
  classical
  let main := fun r : ℕ => (-1 : ℝ) ^ r * (rosserDegreeCount P r D t n).re
  change _ = ∑ r : Fin (R + 1), main r.val
  rw [Fin.sum_univ_eq_sum_range main]
  have hpr (p : ℕ) (hp' : p ∈ P) := (hp p hp').1
  simp_rw [main, ← rosser_degree_eq_count P D _ n t hpr]
  by_cases hn : rosserPermitted P D t n
  · obtain ⟨x, hx, htx, _⟩ := permitted_tuple_exists hpr hn rfl
    have hcard := (rosser_tuple_rank_le hb hN hD (fun i => (hp _ (hx i)).2) htx).trans hR
    rw [sum_eq_single_of_mem n.primeFactors.card (mem_range.mpr (by omega))]
    · simp
    · exact fun r _ hr => ite_eq_right (fun he => hr he.symm)
  · rw [rosser_signed_indicator, ite_eq_right hn] at *
    simp

/-- A full Rosser coefficient supported on primes bounded below by a fixed
    power of `N` has the finite, real two-factor expansion. The initial seed
    may incorporate a small-prime weight and a switching-prime mark. -/
theorem seeded_rosser_real_split {N D R A B u J : ℕ} {b : ℝ} (hb : 0 < b)
    (hD : 2 ≤ D) (hDN : D ≤ N) (hR : ⌈1 / b⌉₊ ≤ R)
    (t : Bool) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ (N : ℝ) ^ b ≤ p ∧ p ≤ N)
    (hhead : t = false → ∀ p ∈ P, p ^ 2 ≤ D)
    (hlevel : u * (2 ^ (R + 2) * D) ≤ A * B)
    (seed : ArithmeticFunction ℝ) (S : Finset ℕ) (hu : u ≤ A) (hB : 1 ≤ B)
    (hseed : ∀ n, u < n → seed n = 0) (hseedBound : ∀ n, |seed n| ≤ (n.divisors.card : ℝ) ^ J) :
    RealBilinearExpansion S (↑(seed * rosserArithmeticWeight P D t) : ℕ → ℝ) A B (J + R + 1)
      (∑ r : Fin (R + 1), rosserExpansionCost N r.val) := by
  classical
  let seed' : ArithmeticFunction ℂ := ⟨fun n => (seed n : ℂ), by simp⟩
  let c (r : Fin (R + 1)) (n : ℕ) :=
    (∑ d ∈ n.divisors, seed' d * rosserDegreeCount P r.val D t (n / d)).re
  let c' (r : Fin (R + 1)) (n : ℕ) := (-1 : ℝ) ^ r.val * c r n
  have hseed' (n : ℕ) (hn : u < n) : seed' n = 0 := by
    change (seed n : ℂ) = 0
    simp [hseed n hn]
  have hseedBound' (n : ℕ) : ‖seed' n‖ ≤ (n.divisors.card : ℝ) ^ J := by
    change ‖(seed n : ℂ)‖ ≤ _
    simpa [Complex.norm_real, Real.norm_eq_abs] using hseedBound n
  have hbox (r : Fin (R + 1)) : RealBilinearExpansion S (c' r) A B (J + R + 1)
      (rosserExpansionCost N r.val) := by
    have hr : r.val ≤ R := by omega
    have hlevel' : u * (2 ^ (r.val + 2) * D) ≤ A * B := by
      exact (Nat.mul_le_mul_left u (Nat.mul_le_mul_right D
        (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega)))).trans hlevel
    have he := rosser_degree_real_split (r := r.val) t P hD hDN
      (fun p hp' => ⟨(hp p hp').1, (hp p hp').2.2⟩) hhead hlevel' seed' S hu hB hseed' hseedBound'
    change RealBilinearExpansion S (c r) A B (J + r.val + 1) (rosserExpansionCost N r.val) at he
    have he' := he.exponent_mono (by omega : 0 < J + r.val + 1) (by omega : J + r.val + 1 ≤ J + R + 1)
    simpa [c', abs_pow] using he'.scale ((-1 : ℝ) ^ r.val)
  apply (realBilinearExpansion_sum c' (fun r => rosserExpansionCost N r.val) hbox).congr
  intro n _
  rw [convolution_apply]
  simp only [rosserArithmeticWeight_apply, c', c, Complex.re_sum]
  simp_rw [rosser_weight_eq_sum_ranks hb (by omega : 1 < N) hDN hR P t
    (fun p hp' => ⟨(hp p hp').1, (hp p hp').2.1⟩), mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro d _
  change seed d * ((-1 : ℝ) ^ r.val * (rosserDegreeCount P r.val D t (n / d)).re) =
    (-1 : ℝ) ^ r.val * ((seed d : ℂ) * rosserDegreeCount P r.val D t (n / d)).re
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

end
end Dyadic2k.RI
end

/- RosserSource -/
section
/-! The dimension-one density source specializes the Goldbach workbench's
`Conjectures.Cuts.Task24493166608cc9fd082eccfc` to the RI sieve weights. -/

namespace Dyadic2k.RI
noncomputable section

open Filter Finset
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

open Finset GoldbachRoughFifth in
noncomputable def rosserBand (P : Finset ℕ) (hp : ∀ p∈P,p.Prime ∧ 2<p) : BoundingSieve where
  support := (Icc 1 (∏ p∈P,p)).filter fun n => n.Coprime (∏ p∈P,p)
  prodPrimes := ∏ p∈P,p
  prodPrimes_squarefree := by
    have h := Nat.squarefree_prod_primeFactors (∏ p∈P,p)
    rwa [Nat.primeFactors_prod (fun p h => (hp p h).1)] at h
  weights _ := 1
  weights_nonneg _ := zero_le_one
  totalMass := ((∏ p∈P,p).totient:ℝ)
  nu := progressionDensity
  nu_mult := progressionDensity_mult
  nu_pos_of_prime p h _ := by
    rw [progressionDensity_prime h]
    have h₁ : (1:ℝ)<p := by exact_mod_cast h.one_lt
    exact one_div_pos.mpr (sub_pos.mpr h₁)
  nu_lt_one_of_prime p h hd := by
    have h₀ := prod_pos (fun q hq => (hp q hq).1.pos)
    have hm := Nat.mem_primeFactors.mpr ⟨h,hd,h₀.ne'⟩
    rw [Nat.primeFactors_prod (fun q hq => (hp q hq).1)] at hm
    have h₂ : (2:ℝ)<p := by exact_mod_cast (hp p hm).2
    rw [progressionDensity_prime h]; exact (div_lt_one (by linarith)).mpr (by linarith)
open Finset MathlibNt.SieveTheory.SwitchingPrinciple in
theorem rosser_band_local :
    ∃ K : ℝ,2≤K ∧ ∀ (P : Finset ℕ) (hp : ∀ p∈P,p.Prime ∧ 2<p),
      HasDimensionOneLocalProductBound (rosserBand P hp) K := by
  obtain ⟨J,hJ,hmain⟩ := RoughFifthLocalProduct.exists_goldbach_inverse_interval_bound
  refine ⟨max 2 J,le_max_left ..,?_⟩; intro P hp a b ha hab
  have hf : (rosserBand P hp).prodPrimes.primeFactors=P := Nat.primeFactors_prod fun p h => (hp p h).1
  rw [hf]
  let B := P.filter fun (p : ℕ) => a≤(p:ℝ) ∧ (p:ℝ)<b
  have hb (p : ℕ) (h : p∈B) := hp p (mem_filter.mp h).1
  have h := hmain B hb a b ha hab (fun p h => (mem_filter.mp h).2)
  have hla : 0<Real.log a := Real.log_pos (by linarith)
  have hlb : 0≤Real.log b := Real.log_nonneg (by linarith)
  calc
    _ = ∏ p∈B,(1-1/((p:ℝ)-1))⁻¹ := by
      apply prod_congr rfl; intro p hp'; change (1-GoldbachRoughFifth.progressionDensity p)⁻¹=_
      rw [GoldbachRoughFifth.progressionDensity_prime (hb p hp').1]
    _ ≤ _ := h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right (le_max_right 2 J) hla.le))
      (div_nonneg hlb hla.le))

def rosserDensityProduct (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 - 1 / ((p : ℝ) - 1))

theorem rosserBand_mainSum_eq_oddTotientMass (P : Finset ℕ) (D : ℕ) (t : Bool)
    (hp : ∀ p ∈ P, p.Prime ∧ 2 < p) :
    (rosserBand P hp).mainSum (rosserArithmeticWeight P D t) =
      oddTotientMass D (rosserArithmeticWeight P D t) := by
  classical
  let W := ∏ p ∈ P, p
  let f := rosserArithmeticWeight P D t
  have hprime (p : ℕ) (hp' : p ∈ P) : p.Prime ∧ Odd p :=
    ⟨(hp p hp').1, Nat.odd_iff.mpr ((hp p hp').1.eq_two_or_odd.resolve_left (by have := (hp p hp').2; omega))⟩
  have hcover (d : ℕ) (hd : f d ≠ 0) : d ∈ W.divisors ∧ d ∈ oddModuli D := by
    have hs := rosserArithmeticWeight_support P D t hprime hd
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hs.1).1
      (prod_pos (fun p h => (hp p h).1.pos))
    exact ⟨hs.1, mem_filter.mpr ⟨mem_Icc.mpr ⟨hd1, hs.2.2.1.le⟩, hs.2.1⟩⟩
  unfold BoundingSieve.mainSum oddTotientMass
  change (∑ d ∈ W.divisors, f d * GoldbachRoughFifth.progressionDensity d) =
    ∑ d ∈ oddModuli D, f d / d.totient
  change (∑ d ∈ W.divisors, f d * (d.totient : ℝ)⁻¹) = ∑ d ∈ oddModuli D, f d / d.totient
  simp only [← div_eq_mul_inv]
  have hl : (∑ d ∈ W.divisors ∩ oddModuli D, f d / d.totient) =
      ∑ d ∈ W.divisors, f d / d.totient := by
    apply sum_subset inter_subset_left
    intro d hd hnot
    have h : f d = 0 := by
      by_contra! hf
      exact hnot (mem_inter.mpr ⟨hd, (hcover d hf).2⟩)
    simp [h]
  have hr : (∑ d ∈ W.divisors ∩ oddModuli D, f d / d.totient) =
      ∑ d ∈ oddModuli D, f d / d.totient := by
    apply sum_subset inter_subset_right
    intro d hd hnot
    have h : f d = 0 := by
      by_contra! hf
      exact hnot (mem_inter.mpr ⟨(hcover d hf).1, hd⟩)
    simp [h]
  exact hl.symm.trans hr

/-- The workbench's dimension-one lower density estimate, for the actual
    Rosser arithmetic function used by the RI factorization. -/
theorem rosser_lower_density {s ε : ℝ} (hs : 2 ≤ s) (hε : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p) → (∀ p ∈ P, p < ⌈(D : ℝ) ^ (1 / s)⌉₊) →
      rosserDensityProduct P * (suzukiContinuousLowerFactor s - ε) ≤
        oddTotientMass D (rosserArithmeticWeight P D false) := by
  classical
  obtain ⟨K, hK, hlocal⟩ := rosser_band_local
  have hsrc : SuzukiClaim145SourceParameters (16 : ℝ) (1 / 2 : ℝ) (7 : ℝ) := by constructor <;> norm_num
  obtain ⟨C₁, _, h₁⟩ := exists_lowerRosserDensity_continuousLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source
    jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc
  obtain ⟨_, _, A, _, _, hA, hlo⟩ := h₁ C₁ le_rfl
  obtain ⟨Dσ, _, hσ⟩ := exists_sourceSigma_fixed_lower_threshold (16 : ℝ) s (by norm_num)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLA := ht.eventually (eventually_all_depth_suzuki_error_half
    jr1965Section13HatLayers (K := K) (s := s) jr1965Section13HatSourceContract.toSection13HatContract
    (show 0 ≤ A by linarith) (by linarith) ε hε)
  filter_upwards [hLA, ht.eventually_ge_atTop Dσ, eventually_ge_atTop (2 : ℕ)] with D hLA hD hD₂
  intro P hp hcut
  let S := rosserBand P hp
  let V := rosserDensityProduct P
  let z := ⌈(D : ℝ) ^ (1 / s)⌉₊
  have hf : S.prodPrimes.primeFactors = P := Nat.primeFactors_prod fun p hp' => (hp p hp').1
  have hz : 2 ≤ z := Nat.lt_ceil.mpr (by
    change (1 : ℝ) < (D : ℝ) ^ (1 / s)
    exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < D)) (by positivity : 0 < 1 / s))
  have hc (p : ℕ) (h : p ∈ S.prodPrimes.primeFactors) : p < z := hcut p (hf ▸ h)
  have he : suzukiVProduct S (z : ℝ) = V := by
    unfold suzukiVProduct
    rw [filter_eq_self.mpr (fun p h => by exact_mod_cast hc p h), hf]
    apply prod_congr rfl
    intro p h
    change 1 - GoldbachRoughFifth.progressionDensity p = _
    rw [GoldbachRoughFifth.progressionDensity_prime (hp p h).1]
  have hV : 0 ≤ V := he ▸ (suzukiVProduct_pos S (z : ℝ)).le
  have hlower := hlo S K hK (hlocal P hp) D hD₂ s hs (hσ _ hD) hz
  change suzukiVProduct S (z : ℝ) * (suzukiContinuousLowerFactor s - _) ≤
    MathlibNt.SieveTheory.LinearSieve.lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) at hlower
  rw [he, ← mainSum_lowerRosserWeight_eq_suzukiLowerDensity_of_all_lt S D hc] at hlower
  have hmass := rosserBand_mainSum_eq_oddTotientMass P D false hp
  change S.mainSum (MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight S.prodPrimes D) = _ at hmass
  rw [hmass] at hlower
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (hLA _).2.le _) hV).trans hlower

end
end Dyadic2k.RI
end

/- RosserCost -/
section
namespace Dyadic2k.RI
noncomputable section

open Finset Filter

private theorem rosserGridModulus_le {N : ℕ} (hN : 0 < N) (r : ℕ) :
    rosserGridModulus N r ≤ (6 * (r + 4)) ^ 3 * N ^ 3 := by
  let R := r + 4
  let X := R * N
  have hRX : R ≤ X := Nat.le_mul_of_pos_right _ hN
  have hNX : N ≤ X := Nat.le_mul_of_pos_left _ (by dsimp only [R]; omega)
  have hX : 1 ≤ X := by omega
  have hU : rosserGridScale N r ≤ 2 * X := by
    change R * (N + 1) ≤ 2 * X
    rw [Nat.mul_add_one]
    change X + R ≤ 2 * X
    omega
  have huN := Nat.mul_le_mul hU hNX
  have hx2 : X ≤ X ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hX
  have hmid : 3 * (rosserGridScale N r * N + 1) + 2 * N + 1 ≤ 12 * X ^ 2 := by
    nlinarith only [huN, hNX, hx2, hX]
  have hq := Nat.mul_le_mul hRX hmid
  have hx3 : 1 ≤ X ^ 3 := Nat.one_le_pow _ _ hX
  change R * (3 * (rosserGridScale N r * N + 1) + 2 * N + 1) + 2 ≤ (6 * R) ^ 3 * N ^ 3
  rw [show (6 * R) ^ 3 * N ^ 3 = 216 * X ^ 3 by dsimp only [X]; ring]
  nlinarith only [hq, hx3]

theorem rosserExpansionCost_dyadic (r : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
    rosserExpansionCost (2 ^ k) r ≤ C * (1 + (k : ℝ)) ^ ((r + 1) ^ 2) := by
  let M : ℝ := ((6 * (r + 4) : ℕ) : ℝ) ^ 3
  let A := 3 + 2 * Real.log M + 6 * Real.log 2
  have hM : 1 ≤ M := by
    apply one_le_pow₀
    exact_mod_cast (show 1 ≤ (6 * (r + 4) : ℕ) by omega)
  have hlogM := Real.log_nonneg hM
  have hlog2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have hA : 0 ≤ A := by dsimp [A]; linarith
  let m := Fintype.card (RosserRow r)
  refine ⟨4 * A ^ m, by positivity, ?_⟩
  intro k
  have hgrid : (rosserGridModulus (2 ^ k) r : ℝ) ≤ M * ((2 ^ k : ℕ) : ℝ) ^ 3 := by
    dsimp [M]
    exact_mod_cast rosserGridModulus_le (N := 2 ^ k) (by positivity) r
  have hq : (0 : ℝ) < rosserGridModulus (2 ^ k) r := by exact_mod_cast NeZero.pos _
  have hl := Real.log_le_log hq hgrid
  rw [Real.log_mul (zero_lt_one.trans_le hM).ne' (by positivity), Real.log_pow (((2 ^ k : ℕ) : ℝ)) 3,
    Nat.cast_pow] at hl
  change Real.log (rosserGridModulus (2 ^ k) r : ℝ) ≤ Real.log M + 3 * Real.log ((2 : ℝ) ^ k) at hl
  rw [Real.log_pow (2 : ℝ) k] at hl
  have hlog : 3 + 2 * Real.log (rosserGridModulus (2 ^ k) r : ℝ) ≤ A * (1 + (k : ℝ)) := by
    dsimp [A]
    nlinarith only [hl, hlogM, hlog2, Nat.cast_nonneg (α := ℝ) k,
      mul_nonneg hlogM (Nat.cast_nonneg (α := ℝ) k)]
  have hnon : 0 ≤ 3 + 2 * Real.log (rosserGridModulus (2 ^ k) r : ℝ) := by
    linarith only [Real.log_natCast_nonneg (rosserGridModulus (2 ^ k) r)]
  have hcard : r + m = (r + 1) ^ 2 := by
    dsimp [m, RosserRow]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin]
    ring
  unfold rosserExpansionCost
  rw [Nat.log_pow (by norm_num : 1 < (2 : ℕ)), Nat.cast_add, Nat.cast_one, add_comm (k : ℝ) 1]
  change _ ≤ 4 * A ^ m * (1 + (k : ℝ)) ^ ((r + 1) ^ 2)
  calc
    _ ≤ (1 + (k : ℝ)) ^ r * (4 * (A * (1 + (k : ℝ))) ^ m) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnon hlog _) (by norm_num)) (by positivity)
    _ = _ := by rw [← hcard, mul_pow, pow_add]; ring

theorem rosserWholeCost_dyadic (R : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
    (∑ r : Fin (R + 1), rosserExpansionCost (2 ^ k) r.val) ≤
      C * (1 + (k : ℝ)) ^ ((R + 1) ^ 2) := by
  classical
  choose C hC hbound using rosserExpansionCost_dyadic
  refine ⟨∑ r : Fin (R + 1), C r.val, sum_nonneg (fun _ _ => hC _), ?_⟩
  intro k
  rw [sum_mul]
  apply sum_le_sum
  intro r _
  exact (hbound r.val k).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) k] : 1 ≤ 1 + (k : ℝ))
      (Nat.pow_le_pow_left (by have := r.isLt; omega) 2)) (hC _))

end
end Dyadic2k.RI
end

/- RosserUpperDensity -/
section
namespace Dyadic2k.RI
noncomputable section

open Filter Finset
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2Sieve

theorem rosserSieveAmplitude_eq :
    suzukiLowerSieveAmplitude = 2 * Real.exp Real.eulerMascheroniConstant :=
  suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract
    jr1965Section13HatSourceContract

/-- The workbench's uniform upper density theorem specializes to the actual
    Rosser coefficients used here with multiplicative density `1/φ(d)`. -/
theorem rosser_upper_density {s ε : ℝ} (hs : 3 / 2 ≤ s) (hs' : s ≤ 4) (hε : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p) → (∀ p ∈ P, p < ⌈(D : ℝ) ^ (1 / s)⌉₊) →
      oddTotientMass D (rosserArithmeticWeight P D true) ≤
        rosserDensityProduct P * (suzukiContinuousUpperFactor s + ε) := by
  classical
  obtain ⟨K, hK, hlocal⟩ := rosser_band_local
  have hsrc : SuzukiClaim145SourceParameters (16 : ℝ) (1 / 2 : ℝ) (7 : ℝ) := by constructor <;> norm_num
  obtain ⟨C₁, _, h₁⟩ := exists_upperRosserDensity_at_natCeil_of_suzuki_allDepth
    jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc
  obtain ⟨_, _, A, _, _, hA, hup⟩ := h₁ C₁ le_rfl
  obtain ⟨Dσ, _, hσ⟩ := exists_sourceSigma_fixed_lower_threshold (16 : ℝ) s (by norm_num)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hUB := ht.eventually (eventually_all_depth_suzuki_error_half
    jr1965Section13HatLayers (K := K) (s := s) jr1965Section13HatSourceContract.toSection13HatContract
    (show 0 ≤ A by linarith) (by linarith) ε hε)
  filter_upwards [hUB, ht.eventually_ge_atTop Dσ, eventually_ge_atTop (2 : ℕ)] with D hUB hD hD₂
  intro P hp hcut
  let S := rosserBand P hp
  let V := rosserDensityProduct P
  let z := ⌈(D : ℝ) ^ (1 / s)⌉₊
  have hf : S.prodPrimes.primeFactors = P := Nat.primeFactors_prod fun p hp' => (hp p hp').1
  have hz : 2 ≤ z := Nat.lt_ceil.mpr (by
    change (1 : ℝ) < (D : ℝ) ^ (1 / s)
    exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < D)) (by positivity : 0 < 1 / s))
  have hc (p : ℕ) (h : p ∈ S.prodPrimes.primeFactors) : p < z := hcut p (hf ▸ h)
  have he : suzukiVProduct S (z : ℝ) = V := by
    unfold suzukiVProduct
    rw [filter_eq_self.mpr (fun p h => by exact_mod_cast hc p h), hf]
    apply prod_congr rfl
    intro p h
    change 1 - GoldbachRoughFifth.progressionDensity p = _
    rw [GoldbachRoughFifth.progressionDensity_prime (hp p h).1]
  have hV : 0 ≤ V := he ▸ (suzukiVProduct_pos S (z : ℝ)).le
  have h := hup S K hK (hlocal P hp) D hD₂ s hs hs' (hσ _ hD) hz hc
  have hp' := suzukiVProduct_eq_sieveProductPrimeFactors_of_all_lt S (z := (z : ℝ))
    (fun p h => by exact_mod_cast hc p h)
  rw [← hp', he] at h
  have hmass := rosserBand_mainSum_eq_oddTotientMass P D true hp
  change S.mainSum (MathlibNt.SieveTheory.LinearSieve.upperRosserWeight S.prodPrimes D) = _ at hmass
  rw [hmass] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hUB _).2.le) hV)

end
end Dyadic2k.RI
end

end
