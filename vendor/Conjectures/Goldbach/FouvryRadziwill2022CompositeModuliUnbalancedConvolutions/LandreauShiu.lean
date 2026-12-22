import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.DivisorMoments
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.Defs

open Finset BigOperators

namespace FouvryRadziwillComp

/-! ### Elementary Helpers -/

private lemma divisors_card_mul_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  have h := FouvryRadziwill.tau_mul_le a b ha hb
  unfold FouvryRadziwill.tau at h
  exact_mod_cast h

private lemma divisors_card_prime {p : ℕ} (hp : p.Prime) : p.divisors.card = 2 := by
  rw [hp.divisors]
  have hne : (1 : ℕ) ≠ p := hp.ne_one.symm
  simp [hne]

private lemma list_prod_pos {l : List ℕ} (hl : ∀ x ∈ l, 1 ≤ x) : 1 ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.prod_cons]
    have ha : 1 ≤ a := hl a (List.mem_cons_self ..)
    have ht : 1 ≤ t.prod := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact Nat.mul_pos ha ht

private lemma divisors_card_list_prod_le {l : List ℕ} (hl : ∀ x ∈ l, 1 ≤ x) :
    l.prod.divisors.card ≤ (l.map (fun x => x.divisors.card)).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.prod_cons, List.map_cons]
    have ha : 1 ≤ a := hl a (List.mem_cons_self ..)
    have ht : 1 ≤ t.prod := list_prod_pos (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    have h1 := divisors_card_mul_le ha ht
    have h2 := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact h1.trans (Nat.mul_le_mul_left _ h2)

private lemma divisors_card_prime_list_prod_le {l : List ℕ} (hl : ∀ p ∈ l, p.Prime) :
    l.prod.divisors.card ≤ 2 ^ l.length := by
  have hmap : l.map (fun x => x.divisors.card) = List.replicate l.length 2 := by
    induction l with
    | nil => simp
    | cons p t ih =>
      simp only [List.map_cons, List.length_cons, List.replicate_succ]
      rw [divisors_card_prime (hl p (List.mem_cons_self ..)),
        ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
  have h1 := divisors_card_list_prod_le (fun p hp => (hl p hp).pos)
  rw [hmap, List.prod_replicate] at h1
  exact h1

private lemma list_prod_split (l : List ℕ) (P : ℕ → Bool) :
    l.prod = (l.filter P).prod * (l.filter (fun x => !P x)).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hPa : P a <;> simp [hPa, ih] <;> ring

private lemma list_pow_gt_prod_gt {n k : ℕ} (hn : 1 ≤ n) (l : List ℕ)
    (hl : ∀ x ∈ l, n < x ^ k) :
    n ^ l.length ≤ l.prod ^ k ∧ (l ≠ [] → n ^ l.length < l.prod ^ k) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : n < a ^ k := hl a (List.mem_cons_self ..)
    have ht := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    have hnt_pos : 0 < n ^ t.length := Nat.pow_pos hn
    have hlt : n ^ (a :: t).length < (a :: t).prod ^ k := by
      simp only [List.length_cons, List.prod_cons, pow_succ', mul_pow]
      have h1 : n * n ^ t.length < a ^ k * n ^ t.length :=
        Nat.mul_lt_mul_of_pos_right ha hnt_pos
      have h2 : a ^ k * n ^ t.length ≤ a ^ k * t.prod ^ k :=
        Nat.mul_le_mul_left _ ht.1
      exact lt_of_lt_of_le h1 h2
    exact ⟨hlt.le, fun _ => hlt⟩

private lemma length_le_sub_one_of_pow_gt {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (l : List ℕ)
    (hprod : l.prod ≤ n) (hl : ∀ x ∈ l, n < x ^ k) : l.length ≤ k - 1 := by
  by_contra h
  have hge : k ≤ l.length := by omega
  have hne : l ≠ [] := by
    intro heq
    subst heq
    simp at hge
    omega
  have hlt : n ^ l.length < l.prod ^ k := (list_pow_gt_prod_gt hn l hl).2 hne
  have hnk : n ^ k ≤ n ^ l.length := Nat.pow_le_pow_right hn hge
  have hle : l.prod ^ k ≤ n ^ k := Nat.pow_le_pow_left hprod k
  omega

private def packSmallAux (s n : ℕ) : ℕ → List ℕ → List ℕ
  | acc, [] => [acc]
  | acc, p :: ps =>
    if (acc * p) ^ s ≤ n then
      packSmallAux s n (acc * p) ps
    else
      acc :: packSmallAux s n p ps

private def packSmall (s n : ℕ) : List ℕ → List ℕ
  | [] => []
  | p :: ps => packSmallAux s n p ps

private lemma packSmallAux_ne_nil (s n acc : ℕ) (ps : List ℕ) :
    packSmallAux s n acc ps ≠ [] := by
  induction ps generalizing acc with
  | nil => simp [packSmallAux]
  | cons p ps ih =>
    unfold packSmallAux
    split_ifs
    · exact ih (acc * p)
    · exact List.cons_ne_nil _ _

private lemma packSmallAux_prod (s n acc : ℕ) (ps : List ℕ) :
    (packSmallAux s n acc ps).prod = acc * ps.prod := by
  induction ps generalizing acc with
  | nil => simp [packSmallAux]
  | cons p ps ih =>
    unfold packSmallAux
    split_ifs
    · rw [ih (acc * p), List.prod_cons, mul_assoc]
    · rw [List.prod_cons, ih p, List.prod_cons]

private lemma packSmallAux_mem (s n : ℕ) (hs : 1 ≤ s) (acc : ℕ) (ps : List ℕ)
    (hacc1 : 1 ≤ acc) (hacc_le : acc ^ s ≤ n)
    (hps1 : ∀ p ∈ ps, 1 ≤ p) (hps_le : ∀ p ∈ ps, p ^ (2 * s) ≤ n) :
    ∀ b ∈ packSmallAux s n acc ps, 1 ≤ b ∧ b ^ s ≤ n := by
  induction ps generalizing acc with
  | nil =>
    intro b hb
    simp [packSmallAux] at hb
    subst hb
    exact ⟨hacc1, hacc_le⟩
  | cons p ps ih =>
    unfold packSmallAux
    have hp1 : 1 ≤ p := hps1 p (List.mem_cons_self ..)
    have hp2s : p ^ (2 * s) ≤ n := hps_le p (List.mem_cons_self ..)
    have hps1' : ∀ q ∈ ps, 1 ≤ q := fun q hq => hps1 q (List.mem_cons_of_mem _ hq)
    have hps_le' : ∀ q ∈ ps, q ^ (2 * s) ≤ n := fun q hq => hps_le q (List.mem_cons_of_mem _ hq)
    split_ifs with hcond
    · exact ih (acc * p) (Nat.mul_pos hacc1 hp1) hcond hps1' hps_le'
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact ⟨hacc1, hacc_le⟩
      · have hps_s : p ^ s ≤ n := (Nat.pow_le_pow_right hp1 (by omega : s ≤ 2 * s)).trans hp2s
        exact ih p hp1 hps_s hps1' hps_le' b hb'

private lemma packSmallAux_dropLast_gt (s n : ℕ) (acc : ℕ) (ps : List ℕ)
    (hps_le : ∀ p ∈ ps, p ^ (2 * s) ≤ n) :
    ∀ b ∈ (packSmallAux s n acc ps).dropLast, n < b ^ (2 * s) := by
  induction ps generalizing acc with
  | nil => simp [packSmallAux]
  | cons p ps ih =>
    unfold packSmallAux
    have hp2s : p ^ (2 * s) ≤ n := hps_le p (List.mem_cons_self ..)
    have hps_le' : ∀ q ∈ ps, q ^ (2 * s) ≤ n := fun q hq => hps_le q (List.mem_cons_of_mem _ hq)
    split_ifs with hcond
    · exact ih (acc * p) hps_le'
    · have htail_ne : packSmallAux s n p ps ≠ [] := packSmallAux_ne_nil s n p ps
      have hdl : (acc :: packSmallAux s n p ps).dropLast =
          acc :: (packSmallAux s n p ps).dropLast := by
        cases h : packSmallAux s n p ps with
        | nil => exact absurd h htail_ne
        | cons x xs => rfl
      rw [hdl]
      intro b hb
      rcases List.mem_cons.mp hb with hb_eq | hb'
      · rw [hb_eq]
        have hgt : n < (acc * p) ^ s := Nat.lt_of_not_ge hcond
        have hsq : n * n < ((acc * p) ^ s) * ((acc * p) ^ s) := Nat.mul_lt_mul'' hgt hgt
        have hpow : ((acc * p) ^ s) * ((acc * p) ^ s) = acc ^ (2 * s) * p ^ (2 * s) := by
          rw [← pow_add, show s + s = 2 * s by omega, mul_pow]
        rw [hpow] at hsq
        have hle : acc ^ (2 * s) * p ^ (2 * s) ≤ acc ^ (2 * s) * n :=
          Nat.mul_le_mul_left _ hp2s
        have hmul : n * n < acc ^ (2 * s) * n := lt_of_lt_of_le hsq hle
        exact Nat.lt_of_mul_lt_mul_right hmul
      · exact ih p hps_le' b hb'

private lemma list_dropLast_prod_dvd (l : List ℕ) : l.dropLast.prod ∣ l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b bs =>
      have hdl : (a :: b :: bs).dropLast = a :: (b :: bs).dropLast := rfl
      rw [hdl, List.prod_cons, List.prod_cons]
      exact Nat.mul_dvd_mul_left a ih

private lemma list_exists_max_divisors {l : List ℕ} (hl : l ≠ []) :
    ∃ u₀ ∈ l, ∀ u ∈ l, u.divisors.card ≤ u₀.divisors.card := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil =>
      refine ⟨a, List.mem_cons_self .., fun u hu => ?_⟩
      simp at hu
      subst hu
      exact le_rfl
    | cons b bs =>
      obtain ⟨u₁, hu₁_mem, hu₁_max⟩ := ih (List.cons_ne_nil _ _)
      by_cases hcmp : a.divisors.card ≤ u₁.divisors.card
      · refine ⟨u₁, List.mem_cons_of_mem _ hu₁_mem, fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hcmp
        · exact hu₁_max u hu'
      · refine ⟨a, List.mem_cons_self .., fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact le_rfl
        · exact (hu₁_max u hu').trans (le_of_not_ge hcmp)

private lemma list_map_prod_le_pow {l : List ℕ} {M : ℕ} (hM : ∀ x ∈ l, x ≤ M) :
    l.prod ≤ M ^ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (hM a (List.mem_cons_self ..))
      (ih (fun x hx => hM x (List.mem_cons_of_mem _ hx)))

private lemma landreau_tau_pow_nat (s r : ℕ) (hs : 1 ≤ s) (n : ℕ) (hn : 1 ≤ n) :
    (n.divisors.card) ^ r ≤
      2 ^ (r * (s - 1)) *
        ∑ u ∈ n.divisors.filter (fun u : ℕ => u ^ s ≤ n),
          (u.divisors.card) ^ (4 * r * s) := by
  have hn0 : n ≠ 0 := by omega
  let L : List ℕ := n.primeFactorsList
  have hL_prod : L.prod = n := Nat.prod_primeFactorsList hn0
  have hL_prime : ∀ p ∈ L, p.Prime := fun p hp => Nat.prime_of_mem_primeFactorsList hp
  let big : List ℕ := L.filter (fun p => decide (n < p ^ s))
  let rest : List ℕ := L.filter (fun p => !decide (n < p ^ s))
  let mid : List ℕ := rest.filter (fun p => decide (n < p ^ (2 * s)))
  let small : List ℕ := rest.filter (fun p => !decide (n < p ^ (2 * s)))
  have hsplit1 : L.prod = big.prod * rest.prod := list_prod_split L (fun p => decide (n < p ^ s))
  have hsplit2 : rest.prod = mid.prod * small.prod :=
    list_prod_split rest (fun p => decide (n < p ^ (2 * s)))
  have hbig_prime : ∀ p ∈ big, p.Prime := fun p hp => hL_prime p (List.mem_of_mem_filter hp)
  have hrest_prime : ∀ p ∈ rest, p.Prime := fun p hp => hL_prime p (List.mem_of_mem_filter hp)
  have hmid_prime : ∀ p ∈ mid, p.Prime := fun p hp => hrest_prime p (List.mem_of_mem_filter hp)
  have hsmall_prime : ∀ p ∈ small, p.Prime := fun p hp => hrest_prime p (List.mem_of_mem_filter hp)
  have hbig_gt : ∀ p ∈ big, n < p ^ s := fun p hp =>
    of_decide_eq_true (List.mem_filter.mp hp).2
  have hrest_le : ∀ p ∈ rest, p ^ s ≤ n := by
    intro p hp
    have h := (List.mem_filter.mp hp).2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h
    exact h
  have hmid_le : ∀ p ∈ mid, p ^ s ≤ n := fun p hp => hrest_le p (List.mem_of_mem_filter hp)
  have hmid_gt : ∀ p ∈ mid, n < p ^ (2 * s) := fun p hp =>
    of_decide_eq_true (List.mem_filter.mp hp).2
  have hsmall_le : ∀ p ∈ small, p ^ (2 * s) ≤ n := by
    intro p hp
    have h := (List.mem_filter.mp hp).2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h
    exact h
  let blocks : List ℕ := packSmall s n small
  have hblocks_prod : blocks.prod = small.prod := by
    cases hsm : small with
    | nil => simp [blocks, packSmall, hsm]
    | cons p ps => simp [blocks, packSmall, hsm, packSmallAux_prod]
  have hblocks_mem : ∀ b ∈ blocks, 1 ≤ b ∧ b ^ s ≤ n := by
    cases hsm : small with
    | nil => simp [blocks, packSmall, hsm]
    | cons p ps =>
      dsimp [blocks]
      rw [hsm, packSmall]
      have hp1 : 1 ≤ p := (hsmall_prime p (hsm ▸ List.mem_cons_self ..)).pos
      have hp2s : p ^ (2 * s) ≤ n := hsmall_le p (hsm ▸ List.mem_cons_self ..)
      have hps_s : p ^ s ≤ n := (Nat.pow_le_pow_right hp1 (by omega : s ≤ 2 * s)).trans hp2s
      exact packSmallAux_mem s n hs p ps hp1 hps_s
        (fun q hq => (hsmall_prime q (hsm ▸ List.mem_cons_of_mem _ hq)).pos)
        (fun q hq => hsmall_le q (hsm ▸ List.mem_cons_of_mem _ hq))
  let us : List ℕ := mid ++ blocks
  have hus_prod : us.prod = rest.prod := by
    rw [List.prod_append, hblocks_prod, hsplit2]
  have hn_eq : big.prod * us.prod = n := by
    rw [hus_prod, ← hsplit1, hL_prod]
  have hbig_pos : 1 ≤ big.prod := list_prod_pos (fun p hp => (hbig_prime p hp).pos)
  have hus_pos : 1 ≤ us.prod := list_prod_pos (fun u hu => by
    rcases List.mem_append.mp hu with h | h
    · exact (hmid_prime u h).pos
    · exact (hblocks_mem u h).1)
  have hbig_le_n : big.prod ≤ n := Nat.le_of_dvd hn ⟨us.prod, hn_eq.symm⟩
  have hbig_len : big.length ≤ s - 1 := length_le_sub_one_of_pow_gt hn hs big hbig_le_n hbig_gt
  have hmid_le_n : mid.prod ≤ n := by
    have hdvd : mid.prod ∣ n := by
      rw [← hn_eq, hus_prod, hsplit2]
      exact ⟨big.prod * small.prod, by ring⟩
    exact Nat.le_of_dvd hn hdvd
  have hmid_len : mid.length ≤ 2 * s - 1 :=
    length_le_sub_one_of_pow_gt hn (by omega) mid hmid_le_n hmid_gt
  have hblocks_len : blocks.length ≤ 2 * s := by
    cases hsm : small with
    | nil =>
      dsimp [blocks]
      rw [hsm, packSmall]
      simp
    | cons p ps =>
      have hne : blocks ≠ [] := by
        dsimp [blocks]
        rw [hsm, packSmall]
        exact packSmallAux_ne_nil s n p ps
      have hdl_gt : ∀ b ∈ blocks.dropLast, n < b ^ (2 * s) := by
        dsimp [blocks]
        rw [hsm, packSmall]
        exact packSmallAux_dropLast_gt s n p ps
          (fun q hq => hsmall_le q (hsm ▸ List.mem_cons_of_mem _ hq))
      have hdl_le_n : blocks.dropLast.prod ≤ n := by
        have h1 : blocks.dropLast.prod ∣ blocks.prod := list_dropLast_prod_dvd blocks
        have h2 : blocks.prod ∣ n := by
          rw [← hn_eq, List.prod_append]
          exact ⟨big.prod * mid.prod, by ring⟩
        exact Nat.le_of_dvd hn (h1.trans h2)
      have hdl_len : blocks.dropLast.length ≤ 2 * s - 1 :=
        length_le_sub_one_of_pow_gt hn (by omega) blocks.dropLast hdl_le_n hdl_gt
      have hlen_eq : blocks.dropLast.length = blocks.length - 1 := List.length_dropLast
      have hpos : 1 ≤ blocks.length := List.length_pos_of_ne_nil hne
      omega
  have hus_len : us.length ≤ 4 * s := by
    rw [List.length_append]
    omega
  have hbig_tau : big.prod.divisors.card ≤ 2 ^ (s - 1) :=
    (divisors_card_prime_list_prod_le hbig_prime).trans (Nat.pow_le_pow_right (by norm_num) hbig_len)
  have htau_n : n.divisors.card ≤ 2 ^ (s - 1) * us.prod.divisors.card := by
    rw [← hn_eq]
    exact (divisors_card_mul_le hbig_pos hus_pos).trans (Nat.mul_le_mul_right _ hbig_tau)
  let S : Finset ℕ := n.divisors.filter (fun u : ℕ => u ^ s ≤ n)
  by_cases hus_empty : us = []
  · have hus1 : us.prod.divisors.card = 1 := by simp [hus_empty]
    have htau_n' : n.divisors.card ≤ 2 ^ (s - 1) := by simpa [hus1] using htau_n
    have h1_mem : 1 ∈ S := by
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd n, hn0⟩, ?_⟩
      simpa using hn
    have hsum_ge1 : 1 ≤ ∑ u ∈ S, (u.divisors.card) ^ (4 * r * s) := by
      have hterm : (1 : ℕ).divisors.card ^ (4 * r * s) = 1 := by simp
      calc
        1 = (1 : ℕ).divisors.card ^ (4 * r * s) := hterm.symm
        _ ≤ ∑ u ∈ S, (u.divisors.card) ^ (4 * r * s) :=
            Finset.single_le_sum (f := fun u : ℕ => u.divisors.card ^ (4 * r * s))
              (fun _ _ => Nat.zero_le _) h1_mem
    calc
      (n.divisors.card) ^ r ≤ (2 ^ (s - 1)) ^ r := Nat.pow_le_pow_left htau_n' r
      _ = 2 ^ (r * (s - 1)) * 1 := by rw [← pow_mul, mul_comm, mul_one]
      _ ≤ 2 ^ (r * (s - 1)) * ∑ u ∈ S, (u.divisors.card) ^ (4 * r * s) :=
          Nat.mul_le_mul_left _ hsum_ge1
  · obtain ⟨u₀, hu₀_mem, hu₀_max⟩ := list_exists_max_divisors hus_empty
    have hu₀_props : 1 ≤ u₀ ∧ u₀ ^ s ≤ n := by
      rcases List.mem_append.mp hu₀_mem with h | h
      · exact ⟨(hmid_prime u₀ h).pos, hmid_le u₀ h⟩
      · exact hblocks_mem u₀ h
    have hu₀_dvd : u₀ ∣ n := by
      rw [← hn_eq]
      exact (List.dvd_prod hu₀_mem).trans (dvd_mul_left us.prod big.prod)
    have hu₀_S : u₀ ∈ S :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hu₀_dvd, hn0⟩, hu₀_props.2⟩
    have hu₀_tau_pos : 1 ≤ u₀.divisors.card := by
      have h1 : 1 ∈ u₀.divisors := Nat.mem_divisors.mpr ⟨one_dvd u₀, by omega⟩
      exact Finset.card_pos.mpr ⟨1, h1⟩
    have hus_tau : us.prod.divisors.card ≤ u₀.divisors.card ^ (4 * s) := by
      have h1 : us.prod.divisors.card ≤ (us.map (fun u => u.divisors.card)).prod :=
        divisors_card_list_prod_le (fun u hu => by
          rcases List.mem_append.mp hu with h | h
          · exact (hmid_prime u h).pos
          · exact (hblocks_mem u h).1)
      have h2 : (us.map (fun u => u.divisors.card)).prod ≤
          u₀.divisors.card ^ (us.map (fun u => u.divisors.card)).length :=
        list_map_prod_le_pow (fun x hx => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
          exact hu₀_max u hu)
      rw [List.length_map] at h2
      have h3 : u₀.divisors.card ^ us.length ≤ u₀.divisors.card ^ (4 * s) :=
        Nat.pow_le_pow_right hu₀_tau_pos hus_len
      exact h1.trans (h2.trans h3)
    have htau_n2 : n.divisors.card ≤ 2 ^ (s - 1) * u₀.divisors.card ^ (4 * s) :=
      htau_n.trans (Nat.mul_le_mul_left _ hus_tau)
    have hsingle : u₀.divisors.card ^ (4 * r * s) ≤
        ∑ u ∈ S, (u.divisors.card) ^ (4 * r * s) :=
      Finset.single_le_sum (f := fun u : ℕ => u.divisors.card ^ (4 * r * s))
        (fun _ _ => Nat.zero_le _) hu₀_S
    calc
      (n.divisors.card) ^ r
        ≤ (2 ^ (s - 1) * u₀.divisors.card ^ (4 * s)) ^ r := Nat.pow_le_pow_left htau_n2 r
      _ = 2 ^ (r * (s - 1)) * u₀.divisors.card ^ (4 * r * s) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (s - 1) r,
            show 4 * s * r = 4 * r * s by ring]
      _ ≤ 2 ^ (r * (s - 1)) * ∑ u ∈ S, (u.divisors.card) ^ (4 * r * s) :=
          Nat.mul_le_mul_left _ hsingle

theorem landreau_tau_pow (s r : ℕ) (hs : 1 ≤ s) (hr : 1 ≤ r) (n : ℕ) (hn : 1 ≤ n) :
    ((n.divisors.card : ℝ) ^ r) ≤
      (2 : ℝ) ^ (r * (s - 1)) *
        ∑ u ∈ n.divisors.filter (fun u : ℕ => u ^ s ≤ n),
          ((u.divisors.card : ℝ) ^ (4 * r * s)) := by
  have _ := hr
  have h := landreau_tau_pow_nat s r hs n hn
  exact_mod_cast h

/-! ### Counting Congruence Classes and Auxiliary Analytic Lemmas -/

private lemma card_subset_Ioc_of_mod_eq {A B d : ℕ} (hd : 1 ≤ d) {S : Finset ℕ}
    (hsub : S ⊆ Finset.Ioc A B)
    (hmod : ∀ x ∈ S, ∀ y ∈ S, x % d = y % d) :
    S.card ≤ (B - A) / d + 1 := by
  by_cases hne : S.Nonempty
  · let m₀ : ℕ := S.min' hne
    have hm₀_mem : m₀ ∈ S := Finset.min'_mem S hne
    have hm₀_Ioc : m₀ ∈ Finset.Ioc A B := hsub hm₀_mem
    have hm₀_gt : A < m₀ := (Finset.mem_Ioc.mp hm₀_Ioc).1
    have himg : S ⊆ (Finset.range ((B - A) / d + 1)).image (fun k => m₀ + d * k) := by
      intro x hx
      have hx_le_B : x ≤ B := (Finset.mem_Ioc.mp (hsub hx)).2
      have hm₀_le_x : m₀ ≤ x := Finset.min'_le S x hx
      have hmod_eq : x % d = m₀ % d := hmod x hx m₀ hm₀_mem
      have hx_div : d * (x / d) + x % d = x := Nat.div_add_mod x d
      have hm₀_div : d * (m₀ / d) + m₀ % d = m₀ := Nat.div_add_mod m₀ d
      have hq_le : m₀ / d ≤ x / d := Nat.div_le_div_right hm₀_le_x
      let k : ℕ := x / d - m₀ / d
      have hdk : d * k = x - m₀ := by
        have h1 : d * (m₀ / d) + d * k = d * (x / d) := by
          rw [← Nat.mul_add, Nat.add_sub_of_le hq_le]
        omega
      have hdk_le : k * d ≤ B - A := by
        rw [mul_comm, hdk]
        omega
      have hk_le : k ≤ (B - A) / d := (Nat.le_div_iff_mul_le hd).mpr hdk_le
      refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le), ?_⟩
      omega
    calc
      S.card ≤ ((Finset.range ((B - A) / d + 1)).image (fun k => m₀ + d * k)).card :=
        Finset.card_le_card himg
      _ ≤ (Finset.range ((B - A) / d + 1)).card := Finset.card_image_le
      _ = (B - A) / d + 1 := Finset.card_range _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

private lemma nat_div_cast_le {a d : ℕ} (hd : 1 ≤ d) :
    ((a / d : ℕ) : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [le_div_iff₀ hd_pos]
  have h : (a / d) * d ≤ a := Nat.div_mul_le_self a d
  exact_mod_cast h

private lemma nat_le_rpow_inv_of_pow_le {u s : ℕ} {X : ℝ} (hs : 1 ≤ s)
    (h : (u : ℝ) ^ s ≤ X) : (u : ℝ) ≤ X ^ ((1 : ℝ) / (s : ℝ)) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hu_nn : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
  have h1 : ((u : ℝ) ^ (s : ℝ)) ^ ((1 : ℝ) / (s : ℝ)) ≤ X ^ ((1 : ℝ) / (s : ℝ)) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    rwa [Real.rpow_natCast]
  rw [← Real.rpow_mul hu_nn, mul_one_div_cancel hs_pos.ne', Real.rpow_one] at h1
  exact h1

private lemma one_le_log_of_four_le {X : ℝ} (hX : 4 ≤ X) : 1 ≤ Real.log X := by
  have hexp : Real.exp 1 ≤ X := by
    have h := Real.exp_one_lt_d9
    linarith
  have hlog := Real.log_le_log (Real.exp_pos 1) hexp
  rwa [Real.log_exp] at hlog

private lemma sum_divisors_tau_pow_le (n E : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, FouvryRadziwill.tau d ^ E ≤ FouvryRadziwill.tau n ^ (E + 1) := by
  have hn0 : n ≠ 0 := by omega
  have hle : ∀ d ∈ n.divisors, FouvryRadziwill.tau d ^ E ≤ FouvryRadziwill.tau n ^ E := by
    intro d hd
    have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hsub : d.divisors ⊆ n.divisors := by
      intro k hk
      exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hk).1.trans hdn, hn0⟩
    have hcard : FouvryRadziwill.tau d ≤ FouvryRadziwill.tau n := by
      unfold FouvryRadziwill.tau
      exact_mod_cast Finset.card_le_card hsub
    exact pow_le_pow_left₀ (FouvryRadziwill.tau_nonneg d) hcard E
  calc
    ∑ d ∈ n.divisors, FouvryRadziwill.tau d ^ E
      ≤ ∑ _d ∈ n.divisors, FouvryRadziwill.tau n ^ E := Finset.sum_le_sum hle
    _ = FouvryRadziwill.tau n * FouvryRadziwill.tau n ^ E := by
        rw [Finset.sum_const, nsmul_eq_mul, FouvryRadziwill.tau]
    _ = FouvryRadziwill.tau n ^ (E + 1) := by rw [pow_succ']

private lemma mod_eq_of_dvd_sub {x y d : ℕ} (hxy : x ≤ y) (hd : d ∣ (y - x)) :
    x % d = y % d := by
  obtain ⟨k, hk⟩ := hd
  have hy : y = x + d * k := by omega
  rw [hy, Nat.add_mul_mod_self_left]

private lemma dvd_sub_of_mod_eq {x y d : ℕ} (hxy : x ≤ y) (hmod : x % d = y % d) :
    d ∣ (y - x) := by
  have hx := Nat.div_add_mod x d
  have hy := Nat.div_add_mod y d
  have hq : x / d ≤ y / d := Nat.div_le_div_right hxy
  refine ⟨y / d - x / d, ?_⟩
  have h1 : d * (x / d) + d * (y / d - x / d) = d * (y / d) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hq]
  omega

private lemma mod_eq_lcm_of_mod_eq {x y a b : ℕ}
    (ha : x % a = y % a) (hb : x % b = y % b) :
    x % Nat.lcm a b = y % Nat.lcm a b := by
  rcases le_total x y with hxy | hyx
  · exact mod_eq_of_dvd_sub hxy
      (Nat.lcm_dvd (dvd_sub_of_mod_eq hxy ha) (dvd_sub_of_mod_eq hxy hb))
  · exact (mod_eq_of_dvd_sub hyx
      (Nat.lcm_dvd (dvd_sub_of_mod_eq hyx ha.symm) (dvd_sub_of_mod_eq hyx hb.symm))).symm

/-! ### Short-Interval Divisor Moment Bound -/

theorem sum_tau_pow_Ioc_short (r : ℕ) (hr : 1 ≤ r) :
    ∃ (C : ℝ) (κ : ℕ), 0 < C ∧
    ∀ (Y Δ : ℝ), 0 ≤ Y → 1 ≤ Δ → (Y + Δ) ^ ((1 : ℝ) / 4) ≤ Δ →
      ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊Y + Δ⌋₊, ((n.divisors.card : ℝ) ^ r) ≤
        C * Δ * (Real.log (2 * (Y + Δ) + 2)) ^ κ := by
  obtain ⟨C₁, hC₁, hdiv⟩ := FouvryRadziwill.sum_tau_pow_div_le (16 * r)
  obtain ⟨C₂, hC₂, hsum⟩ := FouvryRadziwill.sum_tau_pow_le (16 * r)
  let κ : ℕ := 2 ^ (16 * r) + 1
  refine ⟨(2 : ℝ) ^ (r * 3) * (2 * C₁ + C₂), κ, by positivity, ?_⟩
  intro Y Δ hY hΔ hU_le_Δ
  let U : ℝ := (Y + Δ) ^ ((1 : ℝ) / 4)
  have hYΔ1 : 1 ≤ Y + Δ := by linarith
  have hU1 : 1 ≤ U := by
    dsimp [U]
    calc
      (1 : ℝ) = (1 : ℝ) ^ ((1 : ℝ) / 4) := by simp
      _ ≤ (Y + Δ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) hYΔ1 (by norm_num)
  have hU_le_YΔ : U ≤ Y + Δ := by
    dsimp [U]
    calc
      (Y + Δ) ^ ((1 : ℝ) / 4) ≤ (Y + Δ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hYΔ1 (by norm_num)
      _ = Y + Δ := Real.rpow_one _
  have hlog_le : Real.log (2 * U) ≤ Real.log (2 * (Y + Δ) + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlogU_nn : 0 ≤ Real.log (2 * U) := Real.log_nonneg (by linarith)
  have hlogX_ge1 : 1 ≤ Real.log (2 * (Y + Δ) + 2) := one_le_log_of_four_le (by linarith)
  have hstep1 : ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊Y + Δ⌋₊, ((n.divisors.card : ℝ) ^ r) ≤
      (2 : ℝ) ^ (r * 3) *
        ∑ u ∈ Finset.Icc 1 ⌊U⌋₊,
          FouvryRadziwill.tau u ^ (16 * r) *
            (((Finset.Ioc ⌊Y⌋₊ ⌊Y + Δ⌋₊).filter (fun n => u ∣ n)).card : ℝ) := by
    have hinner : ∀ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊Y + Δ⌋₊,
        ((n.divisors.card : ℝ) ^ r) ≤
          (2 : ℝ) ^ (r * 3) *
            ∑ u ∈ Finset.Icc 1 ⌊U⌋₊,
              if u ∣ n then FouvryRadziwill.tau u ^ (16 * r) else 0 := by
      intro n hn
      have hn1 : 1 ≤ n := by
        have := (Finset.mem_Ioc.mp hn).1
        omega
      have hn_le : (n : ℝ) ≤ Y + Δ :=
        ((Nat.le_floor_iff (by linarith)).mp (Finset.mem_Ioc.mp hn).2)
      have hland := landreau_tau_pow 4 r (by norm_num) hr n hn1
      have hsub : n.divisors.filter (fun u : ℕ => u ^ 4 ≤ n) ⊆
          (Finset.Icc 1 ⌊U⌋₊).filter (fun u : ℕ => u ∣ n) := by
        intro u hu
        obtain ⟨hu_div, hu_pow⟩ := Finset.mem_filter.mp hu
        have hu_dvd : u ∣ n := (Nat.mem_divisors.mp hu_div).1
        have hu1 : 1 ≤ u := Nat.pos_of_dvd_of_pos hu_dvd hn1
        have hu4R : (u : ℝ) ^ 4 ≤ Y + Δ := by
          have h1 : ((u ^ 4 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hu_pow
          push_cast at h1
          exact h1.trans hn_le
        have hu_le_U : (u : ℝ) ≤ U :=
          nat_le_rpow_inv_of_pow_le (s := 4) (by norm_num) hu4R
        have hu_fl : u ≤ ⌊U⌋₊ := (Nat.le_floor_iff (by linarith)).mpr hu_le_U
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, hu_fl⟩, hu_dvd⟩
      have hexp : 4 * r * 4 = 16 * r := by ring
      have hsum_le : ∑ u ∈ n.divisors.filter (fun u : ℕ => u ^ 4 ≤ n),
            ((u.divisors.card : ℝ) ^ (4 * r * 4)) ≤
          ∑ u ∈ Finset.Icc 1 ⌊U⌋₊,
            if u ∣ n then FouvryRadziwill.tau u ^ (16 * r) else 0 := by
        rw [← Finset.sum_filter]
        have h1 : ∑ u ∈ n.divisors.filter (fun u : ℕ => u ^ 4 ≤ n),
              FouvryRadziwill.tau u ^ (16 * r) ≤
            ∑ u ∈ (Finset.Icc 1 ⌊U⌋₊).filter (fun u : ℕ => u ∣ n),
              FouvryRadziwill.tau u ^ (16 * r) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            pow_nonneg (FouvryRadziwill.tau_nonneg _) _
        simpa only [FouvryRadziwill.tau, hexp] using h1
      have hland' : ((n.divisors.card : ℝ) ^ r) ≤
          (2 : ℝ) ^ (r * 3) *
            ∑ u ∈ n.divisors.filter (fun u : ℕ => u ^ 4 ≤ n),
              ((u.divisors.card : ℝ) ^ (4 * r * 4)) := by
        simpa using hland
      exact hland'.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
    calc
      ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊Y + Δ⌋₊, ((n.divisors.card : ℝ) ^ r)
        ≤ ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊Y + Δ⌋₊,
            (2 : ℝ) ^ (r * 3) *
              ∑ u ∈ Finset.Icc 1 ⌊U⌋₊,
                if u ∣ n then FouvryRadziwill.tau u ^ (16 * r) else 0 :=
          Finset.sum_le_sum hinner
      _ = (2 : ℝ) ^ (r * 3) *
            ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊Y + Δ⌋₊,
              ∑ u ∈ Finset.Icc 1 ⌊U⌋₊,
                if u ∣ n then FouvryRadziwill.tau u ^ (16 * r) else 0 := by
          rw [← Finset.mul_sum]
      _ = (2 : ℝ) ^ (r * 3) *
            ∑ u ∈ Finset.Icc 1 ⌊U⌋₊,
              FouvryRadziwill.tau u ^ (16 * r) *
                (((Finset.Ioc ⌊Y⌋₊ ⌊Y + Δ⌋₊).filter (fun n => u ∣ n)).card : ℝ) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard : ∀ u ∈ Finset.Icc 1 ⌊U⌋₊,
      (((Finset.Ioc ⌊Y⌋₊ ⌊Y + Δ⌋₊).filter (fun n => u ∣ n)).card : ℝ) ≤
        2 * Δ / (u : ℝ) + 1 := by
    intro u hu
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
    have hc_nat : ((Finset.Ioc ⌊Y⌋₊ ⌊Y + Δ⌋₊).filter (fun n => u ∣ n)).card ≤
        (⌊Y + Δ⌋₊ - ⌊Y⌋₊) / u + 1 := by
      refine card_subset_Ioc_of_mod_eq hu1 (Finset.filter_subset _ _) ?_
      intro x hx y hy
      have hx0 : x % u = 0 := Nat.mod_eq_zero_of_dvd (Finset.mem_filter.mp hx).2
      have hy0 : y % u = 0 := Nat.mod_eq_zero_of_dvd (Finset.mem_filter.mp hy).2
      rw [hx0, hy0]
    have hfl_le : ⌊Y⌋₊ ≤ ⌊Y + Δ⌋₊ := Nat.floor_mono (by linarith)
    have hdiff : ((⌊Y + Δ⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ) ≤ 2 * Δ := by
      rw [Nat.cast_sub hfl_le]
      have h1 : (⌊Y + Δ⌋₊ : ℝ) ≤ Y + Δ := Nat.floor_le (by linarith)
      have h2 : Y < (⌊Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y
      linarith
    have hc_R : (((Finset.Ioc ⌊Y⌋₊ ⌊Y + Δ⌋₊).filter (fun n => u ∣ n)).card : ℝ) ≤
        (((⌊Y + Δ⌋₊ - ⌊Y⌋₊) / u : ℕ) : ℝ) + 1 := by exact_mod_cast hc_nat
    have hdiv_R : (((⌊Y + Δ⌋₊ - ⌊Y⌋₊) / u : ℕ) : ℝ) ≤ 2 * Δ / (u : ℝ) :=
      (nat_div_cast_le hu1).trans (div_le_div_of_nonneg_right hdiff (Nat.cast_nonneg u))
    linarith
  have hsum_u : ∑ u ∈ Finset.Icc 1 ⌊U⌋₊,
        FouvryRadziwill.tau u ^ (16 * r) *
          (((Finset.Ioc ⌊Y⌋₊ ⌊Y + Δ⌋₊).filter (fun n => u ∣ n)).card : ℝ) ≤
      (2 * C₁ + C₂) * Δ * (Real.log (2 * (Y + Δ) + 2)) ^ κ := by
    have h1 : ∑ u ∈ Finset.Icc 1 ⌊U⌋₊,
          FouvryRadziwill.tau u ^ (16 * r) *
            (((Finset.Ioc ⌊Y⌋₊ ⌊Y + Δ⌋₊).filter (fun n => u ∣ n)).card : ℝ) ≤
        2 * Δ * (∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ (16 * r) / (u : ℝ)) +
          ∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ (16 * r) := by
      calc
        ∑ u ∈ Finset.Icc 1 ⌊U⌋₊,
            FouvryRadziwill.tau u ^ (16 * r) *
              (((Finset.Ioc ⌊Y⌋₊ ⌊Y + Δ⌋₊).filter (fun n => u ∣ n)).card : ℝ)
          ≤ ∑ u ∈ Finset.Icc 1 ⌊U⌋₊,
              FouvryRadziwill.tau u ^ (16 * r) * (2 * Δ / (u : ℝ) + 1) :=
            Finset.sum_le_sum fun u hu =>
              mul_le_mul_of_nonneg_left (hcard u hu) (pow_nonneg (FouvryRadziwill.tau_nonneg u) _)
        _ = ∑ u ∈ Finset.Icc 1 ⌊U⌋₊,
              (2 * Δ * (FouvryRadziwill.tau u ^ (16 * r) / (u : ℝ)) +
                FouvryRadziwill.tau u ^ (16 * r)) := by
            refine Finset.sum_congr rfl fun u _ => by ring
        _ = 2 * Δ * (∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ (16 * r) / (u : ℝ)) +
              ∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ (16 * r) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hdiv_bound : ∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ (16 * r) / (u : ℝ) ≤
        C₁ * (Real.log (2 * (Y + Δ) + 2)) ^ κ := by
      exact (hdiv U hU1).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogU_nn hlog_le κ) hC₁.le)
    have hsum_bound : ∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ (16 * r) ≤
        C₂ * Δ * (Real.log (2 * (Y + Δ) + 2)) ^ κ := by
      have hp1 : (Real.log (2 * U)) ^ (2 ^ (16 * r)) ≤
          (Real.log (2 * (Y + Δ) + 2)) ^ (2 ^ (16 * r)) :=
        pow_le_pow_left₀ hlogU_nn hlog_le _
      have hp2 : (Real.log (2 * (Y + Δ) + 2)) ^ (2 ^ (16 * r)) ≤
          (Real.log (2 * (Y + Δ) + 2)) ^ κ :=
        pow_le_pow_right₀ hlogX_ge1 (Nat.le_succ _)
      calc
        ∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ (16 * r)
          ≤ C₂ * U * (Real.log (2 * U)) ^ (2 ^ (16 * r)) := hsum U hU1
        _ ≤ C₂ * Δ * (Real.log (2 * U)) ^ (2 ^ (16 * r)) := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hlogU_nn _)
            exact mul_le_mul_of_nonneg_left hU_le_Δ hC₂.le
        _ ≤ C₂ * Δ * (Real.log (2 * (Y + Δ) + 2)) ^ κ :=
            mul_le_mul_of_nonneg_left (hp1.trans hp2) (by positivity)
    have h2 : 2 * Δ * (∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ (16 * r) / (u : ℝ)) ≤
        2 * C₁ * Δ * (Real.log (2 * (Y + Δ) + 2)) ^ κ := by
      calc
        2 * Δ * (∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ (16 * r) / (u : ℝ))
          ≤ 2 * Δ * (C₁ * (Real.log (2 * (Y + Δ) + 2)) ^ κ) :=
            mul_le_mul_of_nonneg_left hdiv_bound (by positivity)
        _ = 2 * C₁ * Δ * (Real.log (2 * (Y + Δ) + 2)) ^ κ := by ring
    linarith
  calc
    ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊Y + Δ⌋₊, ((n.divisors.card : ℝ) ^ r)
      ≤ (2 : ℝ) ^ (r * 3) *
          ∑ u ∈ Finset.Icc 1 ⌊U⌋₊,
            FouvryRadziwill.tau u ^ (16 * r) *
              (((Finset.Ioc ⌊Y⌋₊ ⌊Y + Δ⌋₊).filter (fun n => u ∣ n)).card : ℝ) := hstep1
    _ ≤ (2 : ℝ) ^ (r * 3) * ((2 * C₁ + C₂) * Δ * (Real.log (2 * (Y + Δ) + 2)) ^ κ) :=
        mul_le_mul_of_nonneg_left hsum_u (by positivity)
    _ = (2 : ℝ) ^ (r * 3) * (2 * C₁ + C₂) * Δ * (Real.log (2 * (Y + Δ) + 2)) ^ κ := by ring

/-! ### Shifted Arithmetic Progression Divisor Sum -/

private lemma ap_shifted_mod_eq {q r₀ n₁ u x y : ℕ} {a : ℤ}
    (hq : 1 ≤ q) (hn₁ : 1 ≤ n₁) (hu : 1 ≤ u)
    (hxq : x % q = r₀ % q) (hyq : y % q = r₀ % q)
    (hxu : u ∣ (((x * n₁ : ℕ) : ℤ) - a).natAbs)
    (hyu : u ∣ (((y * n₁ : ℕ) : ℤ) - a).natAbs) :
    let g₁ := Nat.gcd n₁ u
    let u' := u / g₁
    let w := u' / Nat.gcd q u'
    x % (q * w) = y % (q * w) := by
  intro g₁ u' w
  have hg₁_pos : 1 ≤ g₁ := Nat.gcd_pos_of_pos_left u hn₁
  have hg₁_dvd_n₁ : g₁ ∣ n₁ := Nat.gcd_dvd_left n₁ u
  have hg₁_dvd_u : g₁ ∣ u := Nat.gcd_dvd_right n₁ u
  have hu_eq : g₁ * u' = u := Nat.mul_div_cancel' hg₁_dvd_u
  have hn₁_eq : g₁ * (n₁ / g₁) = n₁ := Nat.mul_div_cancel' hg₁_dvd_n₁
  have hu'_pos : 1 ≤ u' := by
    by_contra h
    push Not at h
    interval_cases u'
    simp at hu_eq
    omega
  have hg₂_pos : 1 ≤ Nat.gcd q u' := Nat.gcd_pos_of_pos_left u' hq
  have hg₂_dvd_u' : Nat.gcd q u' ∣ u' := Nat.gcd_dvd_right q u'
  have hu'_eq : Nat.gcd q u' * w = u' := Nat.mul_div_cancel' hg₂_dvd_u'
  have hlcm_eq : Nat.lcm q u' = q * w := by
    have h1 : Nat.gcd q u' * Nat.lcm q u' = q * u' := Nat.gcd_mul_lcm q u'
    have h2 : Nat.gcd q u' * Nat.lcm q u' = Nat.gcd q u' * (q * w) := by
      calc
        Nat.gcd q u' * Nat.lcm q u' = q * u' := h1
        _ = q * (Nat.gcd q u' * w) := by rw [hu'_eq]
        _ = Nat.gcd q u' * (q * w) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg₂_pos h2
  have hmod_u' : x % u' = y % u' := by
    have hcop : Nat.Coprime (n₁ / g₁) u' := Nat.coprime_div_gcd_div_gcd hg₁_pos
    have hxuZ : (u : ℤ) ∣ (((x * n₁ : ℕ) : ℤ) - a) := Int.natCast_dvd.mpr hxu
    have hyuZ : (u : ℤ) ∣ (((y * n₁ : ℕ) : ℤ) - a) := Int.natCast_dvd.mpr hyu
    have hsub_dvd : ∀ p p' : ℕ, p ≤ p' →
        (u : ℤ) ∣ (((p * n₁ : ℕ) : ℤ) - a) →
        (u : ℤ) ∣ (((p' * n₁ : ℕ) : ℤ) - a) →
        p % u' = p' % u' := by
      intro p p' hle hp hp'
      have hdiffZ : (u : ℤ) ∣ (((p' * n₁ : ℕ) : ℤ) - ((p * n₁ : ℕ) : ℤ)) := by
        have heq : (((p' * n₁ : ℕ) : ℤ) - ((p * n₁ : ℕ) : ℤ)) =
            ((((p' * n₁ : ℕ) : ℤ) - a) - (((p * n₁ : ℕ) : ℤ) - a)) := by ring
        rw [heq]
        exact dvd_sub hp' hp
      have hcast : (((p' * n₁ : ℕ) : ℤ) - ((p * n₁ : ℕ) : ℤ)) =
          (((p' - p) * n₁ : ℕ) : ℤ) := by
        rw [Nat.sub_mul, Nat.cast_sub (Nat.mul_le_mul_right n₁ hle)]
      rw [hcast] at hdiffZ
      have hdiffN : u ∣ (p' - p) * n₁ := Int.natCast_dvd_natCast.mp hdiffZ
      have hmul_dvd : g₁ * u' ∣ g₁ * ((p' - p) * (n₁ / g₁)) := by
        rw [hu_eq, ← mul_assoc, mul_comm g₁ (p' - p), mul_assoc, hn₁_eq]
        exact hdiffN
      have hu'_dvd_mul : u' ∣ (p' - p) * (n₁ / g₁) :=
        Nat.dvd_of_mul_dvd_mul_left hg₁_pos hmul_dvd
      have hu'_dvd : u' ∣ (p' - p) := hcop.symm.dvd_of_dvd_mul_right hu'_dvd_mul
      exact mod_eq_of_dvd_sub hle hu'_dvd
    rcases le_total x y with hxy | hyx
    · exact hsub_dvd x y hxy hxuZ hyuZ
    · exact (hsub_dvd y x hyx hyuZ hxuZ).symm
  rw [← hlcm_eq]
  exact mod_eq_lcm_of_mod_eq (hxq.trans hyq.symm) hmod_u'

theorem sum_tau_pow_ap_shifted (r s : ℕ) (hr : 1 ≤ r) (hs : 2 ≤ s) :
    ∃ (C : ℝ) (κ B : ℕ), 0 < C ∧
    ∀ (M : ℝ) (q r₀ n₁ : ℕ) (a : ℤ),
      2 ≤ M → 1 ≤ q → 1 ≤ n₁ → Nat.Coprime q a.natAbs →
      (10 * M * (n₁ : ℝ) + (a.natAbs : ℝ) + 2) ^ ((1 : ℝ) / (s : ℝ)) ≤ M / (q : ℝ) →
      ∑ m ∈ (Finset.Ioc ⌊M / 2⌋₊ ⌊5 * M / 2⌋₊).filter
          (fun m : ℕ => m % q = r₀ % q ∧ ((m * n₁ : ℕ) : ℤ) ≠ a),
        (((((m * n₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ r) ≤
        C * (M / (q : ℝ)) * ((n₁.divisors.card : ℝ) ^ B) * ((q.divisors.card : ℝ) ^ B) *
          (Real.log (10 * M * (n₁ : ℝ) + (a.natAbs : ℝ) + 2)) ^ κ := by
  let E : ℕ := 4 * r * s
  let κ : ℕ := 2 ^ E + 1
  let B : ℕ := E + 1
  obtain ⟨C₁, hC₁, hdiv⟩ := FouvryRadziwill.sum_tau_pow_div_le E
  obtain ⟨C₂, hC₂, hsum⟩ := FouvryRadziwill.sum_tau_pow_le E
  refine ⟨(2 : ℝ) ^ (r * (s - 1)) * (3 * C₁ + C₂), κ, B, by positivity, ?_⟩
  intro M q r₀ n₁ a hM hq hn₁ hcop hU_le
  have _ := hcop
  let X : ℝ := 10 * M * (n₁ : ℝ) + (a.natAbs : ℝ) + 2
  let U : ℝ := X ^ ((1 : ℝ) / (s : ℝ))
  have hs1 : 1 ≤ s := by omega
  have hX_ge22 : 22 ≤ X := by
    have hn1R : (1 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn₁
    have ha_nn : (0 : ℝ) ≤ (a.natAbs : ℝ) := Nat.cast_nonneg _
    dsimp [X]
    nlinarith
  have hX1 : 1 ≤ X := by linarith
  have hU1 : 1 ≤ U := by
    dsimp [U]
    calc
      (1 : ℝ) = (1 : ℝ) ^ ((1 : ℝ) / (s : ℝ)) := by simp
      _ ≤ X ^ ((1 : ℝ) / (s : ℝ)) := Real.rpow_le_rpow (by norm_num) hX1 (by positivity)
  have h2U_le_X : 2 * U ≤ X := by
    have hinv_le : (1 : ℝ) / (s : ℝ) ≤ (1 : ℝ) / 2 := by
      have hsR : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      exact one_div_le_one_div_of_le (by norm_num) hsR
    have hU_sqrt : U ≤ X ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hX1 hinv_le
    have hsq : (2 * X ^ ((1 : ℝ) / 2)) ^ 2 ≤ X ^ 2 := by
      have hr2 : (X ^ ((1 : ℝ) / 2)) ^ 2 = X := by
        rw [← Real.rpow_natCast (X ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul (by linarith)]
        norm_num
      have hl : (2 * X ^ ((1 : ℝ) / 2)) ^ 2 = 4 * X := by
        rw [mul_pow, hr2]
        ring
      rw [hl]
      nlinarith
    have h2sqrt : 2 * X ^ ((1 : ℝ) / 2) ≤ X := by nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ X) ((1 : ℝ) / 2)]
    linarith
  have hlog_le : Real.log (2 * U) ≤ Real.log X := Real.log_le_log (by linarith) h2U_le_X
  have hlogU_nn : 0 ≤ Real.log (2 * U) := Real.log_nonneg (by linarith)
  have hlogX_ge1 : 1 ≤ Real.log X := one_le_log_of_four_le (by linarith)
  let S_all : Finset ℕ := (Finset.Ioc ⌊M / 2⌋₊ ⌊5 * M / 2⌋₊).filter
    (fun m : ℕ => m % q = r₀ % q ∧ ((m * n₁ : ℕ) : ℤ) ≠ a)
  let S_u : ℕ → Finset ℕ := fun u => S_all.filter
    (fun m : ℕ => u ∣ (((m * n₁ : ℕ) : ℤ) - a).natAbs)
  have hstep1 : ∑ m ∈ S_all,
        (((((m * n₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ r) ≤
      (2 : ℝ) ^ (r * (s - 1)) *
        ∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ E * ((S_u u).card : ℝ) := by
    have hinner : ∀ m ∈ S_all,
        (((((m * n₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ r) ≤
          (2 : ℝ) ^ (r * (s - 1)) *
            ∑ u ∈ Finset.Icc 1 ⌊U⌋₊,
              if u ∣ (((m * n₁ : ℕ) : ℤ) - a).natAbs then FouvryRadziwill.tau u ^ E else 0 := by
      intro m hm
      obtain ⟨hmI, _, hmne⟩ := Finset.mem_filter.mp hm
      let ℓ : ℕ := (((m * n₁ : ℕ) : ℤ) - a).natAbs
      have hℓ1 : 1 ≤ ℓ := by
        have hne0 : ((m * n₁ : ℕ) : ℤ) - a ≠ 0 := sub_ne_zero.mpr hmne
        exact Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne0)
      have hm_le : (m : ℝ) ≤ 5 * M / 2 :=
        (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Ioc.mp hmI).2
      have hℓ_le_X : (ℓ : ℝ) ≤ X := by
        have hnat : ℓ ≤ m * n₁ + a.natAbs := by
          have h1 := Int.natAbs_sub_le ((m * n₁ : ℕ) : ℤ) a
          rwa [Int.natAbs_natCast] at h1
        have hR : (ℓ : ℝ) ≤ (m : ℝ) * (n₁ : ℝ) + (a.natAbs : ℝ) := by exact_mod_cast hnat
        have hn1_nn : (0 : ℝ) ≤ (n₁ : ℝ) := Nat.cast_nonneg _
        dsimp [X]
        nlinarith
      have hland := landreau_tau_pow s r hs1 hr ℓ hℓ1
      have hsub : ℓ.divisors.filter (fun u : ℕ => u ^ s ≤ ℓ) ⊆
          (Finset.Icc 1 ⌊U⌋₊).filter (fun u : ℕ => u ∣ ℓ) := by
        intro u hu
        obtain ⟨hu_div, hu_pow⟩ := Finset.mem_filter.mp hu
        have hu_dvd : u ∣ ℓ := (Nat.mem_divisors.mp hu_div).1
        have hu1 : 1 ≤ u := Nat.pos_of_dvd_of_pos hu_dvd hℓ1
        have hu_sR : (u : ℝ) ^ s ≤ X := by
          have h1 : ((u ^ s : ℕ) : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hu_pow
          push_cast at h1
          exact h1.trans hℓ_le_X
        have hu_le_U : (u : ℝ) ≤ U :=
          nat_le_rpow_inv_of_pow_le hs1 hu_sR
        have hu_fl : u ≤ ⌊U⌋₊ := (Nat.le_floor_iff (by linarith)).mpr hu_le_U
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, hu_fl⟩, hu_dvd⟩
      have hsum_le : ∑ u ∈ ℓ.divisors.filter (fun u : ℕ => u ^ s ≤ ℓ),
            ((u.divisors.card : ℝ) ^ (4 * r * s)) ≤
          ∑ u ∈ Finset.Icc 1 ⌊U⌋₊,
            if u ∣ ℓ then FouvryRadziwill.tau u ^ E else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
        intro _ _ _
        exact pow_nonneg (FouvryRadziwill.tau_nonneg _) _
      exact hland.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
    calc
      ∑ m ∈ S_all, (((((m * n₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ r)
        ≤ ∑ m ∈ S_all,
            (2 : ℝ) ^ (r * (s - 1)) *
              ∑ u ∈ Finset.Icc 1 ⌊U⌋₊,
                if u ∣ (((m * n₁ : ℕ) : ℤ) - a).natAbs then FouvryRadziwill.tau u ^ E else 0 :=
          Finset.sum_le_sum hinner
      _ = (2 : ℝ) ^ (r * (s - 1)) *
            ∑ m ∈ S_all,
              ∑ u ∈ Finset.Icc 1 ⌊U⌋₊,
                if u ∣ (((m * n₁ : ℕ) : ℤ) - a).natAbs then FouvryRadziwill.tau u ^ E else 0 := by
          rw [← Finset.mul_sum]
      _ = (2 : ℝ) ^ (r * (s - 1)) *
            ∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ E * ((S_u u).card : ℝ) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  let decomp : ℕ → ℕ × ℕ × ℕ := fun u =>
    let g₁ := Nat.gcd n₁ u
    let u' := u / g₁
    let g₂ := Nat.gcd q u'
    (g₁, g₂, u' / g₂)
  have hdecomp_mul : ∀ u : ℕ, 1 ≤ u → (decomp u).1 * (decomp u).2.1 * (decomp u).2.2 = u := by
    intro u _
    dsimp [decomp]
    rw [mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right q _),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right n₁ u)]
  have hdecomp_mem : ∀ u ∈ Finset.Icc 1 ⌊U⌋₊,
      decomp u ∈ n₁.divisors ×ˢ (q.divisors ×ˢ Finset.Icc 1 ⌊U⌋₊) := by
    intro u hu
    obtain ⟨hu1, huU⟩ := Finset.mem_Icc.mp hu
    have hmul := hdecomp_mul u hu1
    have hg₁_mem : (decomp u).1 ∈ n₁.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n₁ u, by omega⟩
    have hg₂_mem : (decomp u).2.1 ∈ q.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q _, by omega⟩
    have hw1 : 1 ≤ (decomp u).2.2 := by
      by_contra h
      push Not at h
      have h0 : (decomp u).2.2 = 0 := by omega
      rw [h0, mul_zero] at hmul
      omega
    have hw_le_u : (decomp u).2.2 ≤ u := by
      have hg12_pos : 1 ≤ (decomp u).1 * (decomp u).2.1 :=
        Nat.mul_pos (Nat.gcd_pos_of_pos_left u hn₁) (Nat.gcd_pos_of_pos_left _ hq)
      have h1 : (decomp u).2.2 ≤ (decomp u).1 * (decomp u).2.1 * (decomp u).2.2 :=
        Nat.le_mul_of_pos_left _ hg12_pos
      omega
    exact Finset.mem_product.mpr
      ⟨hg₁_mem, Finset.mem_product.mpr ⟨hg₂_mem, Finset.mem_Icc.mpr ⟨hw1, hw_le_u.trans huU⟩⟩⟩
  have hcard : ∀ u ∈ Finset.Icc 1 ⌊U⌋₊,
      ((S_u u).card : ℝ) ≤ 3 * M / ((q : ℝ) * ((decomp u).2.2 : ℝ)) + 1 := by
    intro u hu
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
    have hw1 : 1 ≤ (decomp u).2.2 :=
      (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp (hdecomp_mem u hu)).2).2).1
    have hqw1 : 1 ≤ q * (decomp u).2.2 := Nat.mul_pos hq hw1
    have hc_nat : (S_u u).card ≤ (⌊5 * M / 2⌋₊ - ⌊M / 2⌋₊) / (q * (decomp u).2.2) + 1 := by
      refine card_subset_Ioc_of_mod_eq hqw1
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) ?_
      intro x hx y hy
      obtain ⟨hxS, hxu⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyS, hyu⟩ := Finset.mem_filter.mp hy
      exact ap_shifted_mod_eq hq hn₁ hu1
        (Finset.mem_filter.mp hxS).2.1 (Finset.mem_filter.mp hyS).2.1 hxu hyu
    have hfl_le : ⌊M / 2⌋₊ ≤ ⌊5 * M / 2⌋₊ := Nat.floor_mono (by linarith)
    have hdiff : ((⌊5 * M / 2⌋₊ - ⌊M / 2⌋₊ : ℕ) : ℝ) ≤ 3 * M := by
      rw [Nat.cast_sub hfl_le]
      have h1 : (⌊5 * M / 2⌋₊ : ℝ) ≤ 5 * M / 2 := Nat.floor_le (by linarith)
      have h2 : M / 2 < (⌊M / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (M / 2)
      linarith
    have hc_R : ((S_u u).card : ℝ) ≤
        (((⌊5 * M / 2⌋₊ - ⌊M / 2⌋₊) / (q * (decomp u).2.2) : ℕ) : ℝ) + 1 := by
      exact_mod_cast hc_nat
    have hdiv_R : (((⌊5 * M / 2⌋₊ - ⌊M / 2⌋₊) / (q * (decomp u).2.2) : ℕ) : ℝ) ≤
        3 * M / ((q : ℝ) * ((decomp u).2.2 : ℝ)) := by
      have h1 := nat_div_cast_le (a := ⌊5 * M / 2⌋₊ - ⌊M / 2⌋₊) hqw1
      push_cast at h1
      exact h1.trans (div_le_div_of_nonneg_right hdiff (by positivity))
    linarith
  have hmain_sum : ∑ u ∈ Finset.Icc 1 ⌊U⌋₊,
        FouvryRadziwill.tau u ^ E / ((decomp u).2.2 : ℝ) ≤
      FouvryRadziwill.tau n₁ ^ B * FouvryRadziwill.tau q ^ B * (C₁ * (Real.log X) ^ κ) := by
    let F : ℕ × ℕ × ℕ → ℝ := fun t =>
      FouvryRadziwill.tau t.1 ^ E * FouvryRadziwill.tau t.2.1 ^ E *
        (FouvryRadziwill.tau t.2.2 ^ E / (t.2.2 : ℝ))
    have hterm : ∀ u ∈ Finset.Icc 1 ⌊U⌋₊,
        FouvryRadziwill.tau u ^ E / ((decomp u).2.2 : ℝ) ≤ F (decomp u) := by
      intro u hu
      have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
      have hmul := hdecomp_mul u hu1
      have hmem := hdecomp_mem u hu
      have hg1 : 1 ≤ (decomp u).1 := Nat.pos_of_mem_divisors (Finset.mem_product.mp hmem).1
      have hg2 : 1 ≤ (decomp u).2.1 :=
        Nat.pos_of_mem_divisors (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).1
      have hw1 : 1 ≤ (decomp u).2.2 :=
        (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).2).1
      have htau_u : FouvryRadziwill.tau u ≤
          FouvryRadziwill.tau (decomp u).1 * FouvryRadziwill.tau (decomp u).2.1 *
            FouvryRadziwill.tau (decomp u).2.2 := by
        conv_lhs => rw [← hmul]
        have h1 := FouvryRadziwill.tau_mul_le ((decomp u).1 * (decomp u).2.1) (decomp u).2.2
          (Nat.mul_pos hg1 hg2) hw1
        have h2 := FouvryRadziwill.tau_mul_le (decomp u).1 (decomp u).2.1 hg1 hg2
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (FouvryRadziwill.tau_nonneg _))
      have hpow : FouvryRadziwill.tau u ^ E ≤
          FouvryRadziwill.tau (decomp u).1 ^ E * FouvryRadziwill.tau (decomp u).2.1 ^ E *
            FouvryRadziwill.tau (decomp u).2.2 ^ E := by
        have h1 := pow_le_pow_left₀ (FouvryRadziwill.tau_nonneg u) htau_u E
        simpa only [mul_pow] using h1
      dsimp [F]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)
    have hinj : Set.InjOn decomp (Finset.Icc 1 ⌊U⌋₊ : Set ℕ) := by
      intro u₁ hu₁ u₂ hu₂ heq
      have h1 := hdecomp_mul u₁ (Finset.mem_Icc.mp hu₁).1
      have h2 := hdecomp_mul u₂ (Finset.mem_Icc.mp hu₂).1
      rw [heq] at h1
      exact h1.symm.trans h2
    have himg_sub : (Finset.Icc 1 ⌊U⌋₊).image decomp ⊆
        n₁.divisors ×ˢ (q.divisors ×ˢ Finset.Icc 1 ⌊U⌋₊) := by
      intro t ht
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
      exact hdecomp_mem u hu
    have hfact : ∑ t ∈ n₁.divisors ×ˢ (q.divisors ×ˢ Finset.Icc 1 ⌊U⌋₊), F t =
        (∑ g₁ ∈ n₁.divisors, FouvryRadziwill.tau g₁ ^ E) *
        (∑ g₂ ∈ q.divisors, FouvryRadziwill.tau g₂ ^ E) *
        (∑ w ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau w ^ E / (w : ℝ)) := by
      rw [Finset.sum_product, mul_assoc, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g₁ _ => ?_
      rw [Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g₂ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => by dsimp [F]; ring
    have hdiv_bound : ∑ w ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau w ^ E / (w : ℝ) ≤
        C₁ * (Real.log X) ^ κ :=
      (hdiv U hU1).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogU_nn hlog_le κ) hC₁.le)
    calc
      ∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ E / ((decomp u).2.2 : ℝ)
        ≤ ∑ u ∈ Finset.Icc 1 ⌊U⌋₊, F (decomp u) := Finset.sum_le_sum hterm
      _ = ∑ t ∈ (Finset.Icc 1 ⌊U⌋₊).image decomp, F t := (Finset.sum_image hinj).symm
      _ ≤ ∑ t ∈ n₁.divisors ×ˢ (q.divisors ×ˢ Finset.Icc 1 ⌊U⌋₊), F t :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun t _ _ => by
            dsimp [F]
            exact mul_nonneg (mul_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) _)
              (pow_nonneg (FouvryRadziwill.tau_nonneg _) _))
              (div_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) _) (Nat.cast_nonneg _))
      _ = (∑ g₁ ∈ n₁.divisors, FouvryRadziwill.tau g₁ ^ E) *
          (∑ g₂ ∈ q.divisors, FouvryRadziwill.tau g₂ ^ E) *
          (∑ w ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau w ^ E / (w : ℝ)) := hfact
      _ ≤ FouvryRadziwill.tau n₁ ^ B * FouvryRadziwill.tau q ^ B * (C₁ * (Real.log X) ^ κ) := by
          have h1 := sum_divisors_tau_pow_le n₁ E hn₁
          have h2 := sum_divisors_tau_pow_le q E hq
          have h12 : (∑ g₁ ∈ n₁.divisors, FouvryRadziwill.tau g₁ ^ E) *
              (∑ g₂ ∈ q.divisors, FouvryRadziwill.tau g₂ ^ E) ≤
              FouvryRadziwill.tau n₁ ^ B * FouvryRadziwill.tau q ^ B :=
            mul_le_mul h1 h2
              (Finset.sum_nonneg fun _ _ => pow_nonneg (FouvryRadziwill.tau_nonneg _) _)
              (pow_nonneg (FouvryRadziwill.tau_nonneg _) _)
          exact mul_le_mul h12 hdiv_bound
            (Finset.sum_nonneg fun _ _ =>
              div_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) _) (Nat.cast_nonneg _))
            (mul_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) _)
              (pow_nonneg (FouvryRadziwill.tau_nonneg _) _))
  have htail_sum : ∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ E ≤
      C₂ * (M / (q : ℝ)) * FouvryRadziwill.tau n₁ ^ B * FouvryRadziwill.tau q ^ B *
        (Real.log X) ^ κ := by
    have htau_n1 : 1 ≤ FouvryRadziwill.tau n₁ ^ B :=
      one_le_pow₀ (FouvryRadziwill.tau_pos hn₁)
    have htau_q : 1 ≤ FouvryRadziwill.tau q ^ B :=
      one_le_pow₀ (FouvryRadziwill.tau_pos hq)
    have hp1 : (Real.log (2 * U)) ^ (2 ^ E) ≤ (Real.log X) ^ (2 ^ E) :=
      pow_le_pow_left₀ hlogU_nn hlog_le _
    have hp2 : (Real.log X) ^ (2 ^ E) ≤ (Real.log X) ^ κ :=
      pow_le_pow_right₀ hlogX_ge1 (Nat.le_succ _)
    have hC2M : C₂ * U ≤ C₂ * (M / (q : ℝ)) := mul_le_mul_of_nonneg_left hU_le hC₂.le
    have hC2M_nn : 0 ≤ C₂ * (M / (q : ℝ)) := by positivity
    have hmul1 : C₂ * (M / (q : ℝ)) ≤
        C₂ * (M / (q : ℝ)) * FouvryRadziwill.tau n₁ ^ B * FouvryRadziwill.tau q ^ B := by
      have h12 : 1 ≤ FouvryRadziwill.tau n₁ ^ B * FouvryRadziwill.tau q ^ B := by nlinarith
      nlinarith
    calc
      ∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ E
        ≤ C₂ * U * (Real.log (2 * U)) ^ (2 ^ E) := hsum U hU1
      _ ≤ C₂ * (M / (q : ℝ)) * (Real.log X) ^ κ :=
          mul_le_mul hC2M (hp1.trans hp2) (pow_nonneg hlogU_nn _) hC2M_nn
      _ ≤ C₂ * (M / (q : ℝ)) * FouvryRadziwill.tau n₁ ^ B * FouvryRadziwill.tau q ^ B *
            (Real.log X) ^ κ :=
          mul_le_mul_of_nonneg_right hmul1 (by positivity)
  have hsum_u : ∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ E * ((S_u u).card : ℝ) ≤
      (3 * C₁ + C₂) * (M / (q : ℝ)) * FouvryRadziwill.tau n₁ ^ B * FouvryRadziwill.tau q ^ B *
        (Real.log X) ^ κ := by
    have hsplit : ∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ E * ((S_u u).card : ℝ) ≤
        3 * (M / (q : ℝ)) *
          (∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ E / ((decomp u).2.2 : ℝ)) +
          ∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ E := by
      calc
        ∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ E * ((S_u u).card : ℝ)
          ≤ ∑ u ∈ Finset.Icc 1 ⌊U⌋₊,
              FouvryRadziwill.tau u ^ E * (3 * M / ((q : ℝ) * ((decomp u).2.2 : ℝ)) + 1) :=
            Finset.sum_le_sum fun u hu =>
              mul_le_mul_of_nonneg_left (hcard u hu) (pow_nonneg (FouvryRadziwill.tau_nonneg u) _)
        _ = ∑ u ∈ Finset.Icc 1 ⌊U⌋₊,
              (3 * (M / (q : ℝ)) * (FouvryRadziwill.tau u ^ E / ((decomp u).2.2 : ℝ)) +
                FouvryRadziwill.tau u ^ E) := by
            refine Finset.sum_congr rfl fun u _ => by ring
        _ = 3 * (M / (q : ℝ)) *
              (∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ E / ((decomp u).2.2 : ℝ)) +
              ∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ E := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hmain' : 3 * (M / (q : ℝ)) *
          (∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ E / ((decomp u).2.2 : ℝ)) ≤
        3 * C₁ * (M / (q : ℝ)) * FouvryRadziwill.tau n₁ ^ B * FouvryRadziwill.tau q ^ B *
          (Real.log X) ^ κ := by
      calc
        3 * (M / (q : ℝ)) *
            (∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ E / ((decomp u).2.2 : ℝ))
          ≤ 3 * (M / (q : ℝ)) *
              (FouvryRadziwill.tau n₁ ^ B * FouvryRadziwill.tau q ^ B * (C₁ * (Real.log X) ^ κ)) :=
            mul_le_mul_of_nonneg_left hmain_sum (by positivity)
        _ = 3 * C₁ * (M / (q : ℝ)) * FouvryRadziwill.tau n₁ ^ B * FouvryRadziwill.tau q ^ B *
              (Real.log X) ^ κ := by ring
    linarith
  calc
    ∑ m ∈ S_all, (((((m * n₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ r)
      ≤ (2 : ℝ) ^ (r * (s - 1)) *
          ∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ E * ((S_u u).card : ℝ) := hstep1
    _ ≤ (2 : ℝ) ^ (r * (s - 1)) *
          ((3 * C₁ + C₂) * (M / (q : ℝ)) * FouvryRadziwill.tau n₁ ^ B *
            FouvryRadziwill.tau q ^ B * (Real.log X) ^ κ) :=
        mul_le_mul_of_nonneg_left hsum_u (by positivity)
    _ = (2 : ℝ) ^ (r * (s - 1)) * (3 * C₁ + C₂) * (M / (q : ℝ)) *
          ((n₁.divisors.card : ℝ) ^ B) * ((q.divisors.card : ℝ) ^ B) *
            (Real.log X) ^ κ := by
        unfold FouvryRadziwill.tau
        ring

/-! ### Simple Arithmetic Progression Divisor Sum -/

theorem sum_tau_pow_ap_simple (r : ℕ) (hr : 1 ≤ r) :
    ∃ (C : ℝ) (κ B : ℕ), 0 < C ∧
    ∀ (N : ℝ) (δ r₀ : ℕ),
      2 ≤ N → 1 ≤ δ → (2 * N) ^ ((1 : ℝ) / 4) ≤ N / (δ : ℝ) →
      ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n : ℕ => n % δ = r₀ % δ),
        ((n.divisors.card : ℝ) ^ r) ≤
        C * (N / (δ : ℝ)) * ((δ.divisors.card : ℝ) ^ B) * (Real.log (2 * N)) ^ κ := by
  let E : ℕ := 16 * r
  let κ : ℕ := 2 ^ E + 1
  let B : ℕ := E + 1
  obtain ⟨C₁, hC₁, hdiv⟩ := FouvryRadziwill.sum_tau_pow_div_le E
  obtain ⟨C₂, hC₂, hsum⟩ := FouvryRadziwill.sum_tau_pow_le E
  refine ⟨(2 : ℝ) ^ (r * 3) * (2 * C₁ + C₂), κ, B, by positivity, ?_⟩
  intro N δ r₀ hN hδ hU_le
  let U : ℝ := (2 * N) ^ ((1 : ℝ) / 4)
  have h2N4 : 4 ≤ 2 * N := by linarith
  have hU1 : 1 ≤ U := by
    dsimp [U]
    calc
      (1 : ℝ) = (1 : ℝ) ^ ((1 : ℝ) / 4) := by simp
      _ ≤ (2 * N) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have h2U_le : 2 * U ≤ 2 * N := by
    have hpow4 : (2 * U) ^ 4 ≤ (2 * N) ^ 4 := by
      have hU4 : U ^ 4 = 2 * N := by
        dsimp [U]
        rw [← Real.rpow_natCast ((2 * N) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul (by linarith)]
        norm_num
      have hl : (2 * U) ^ 4 = 16 * (2 * N) := by
        rw [mul_pow, hU4]
        ring
      rw [hl]
      nlinarith [sq_nonneg (N - 2)]
    by_contra hlt
    push Not at hlt
    have hlt4 : (2 * N) ^ 4 < (2 * U) ^ 4 := pow_lt_pow_left₀ hlt (by linarith) (by norm_num)
    linarith
  have hlog_le : Real.log (2 * U) ≤ Real.log (2 * N) := Real.log_le_log (by linarith) h2U_le
  have hlogU_nn : 0 ≤ Real.log (2 * U) := Real.log_nonneg (by linarith)
  have hlog2N_ge1 : 1 ≤ Real.log (2 * N) := one_le_log_of_four_le h2N4
  let S_all : Finset ℕ := (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n : ℕ => n % δ = r₀ % δ)
  let S_u : ℕ → Finset ℕ := fun u => S_all.filter (fun n : ℕ => u ∣ n)
  have hstep1 : ∑ n ∈ S_all, ((n.divisors.card : ℝ) ^ r) ≤
      (2 : ℝ) ^ (r * 3) *
        ∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ E * ((S_u u).card : ℝ) := by
    have hinner : ∀ n ∈ S_all,
        ((n.divisors.card : ℝ) ^ r) ≤
          (2 : ℝ) ^ (r * 3) *
            ∑ u ∈ Finset.Icc 1 ⌊U⌋₊,
              if u ∣ n then FouvryRadziwill.tau u ^ E else 0 := by
      intro n hn
      have hnI : n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ := (Finset.mem_filter.mp hn).1
      have hn1 : 1 ≤ n := by
        have := (Finset.mem_Ioc.mp hnI).1
        omega
      have hn_le : (n : ℝ) ≤ 2 * N :=
        (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Ioc.mp hnI).2
      have hland := landreau_tau_pow 4 r (by norm_num) hr n hn1
      have hsub : n.divisors.filter (fun u : ℕ => u ^ 4 ≤ n) ⊆
          (Finset.Icc 1 ⌊U⌋₊).filter (fun u : ℕ => u ∣ n) := by
        intro u hu
        obtain ⟨hu_div, hu_pow⟩ := Finset.mem_filter.mp hu
        have hu_dvd : u ∣ n := (Nat.mem_divisors.mp hu_div).1
        have hu1 : 1 ≤ u := Nat.pos_of_dvd_of_pos hu_dvd hn1
        have hu4R : (u : ℝ) ^ 4 ≤ 2 * N := by
          have h1 : ((u ^ 4 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hu_pow
          push_cast at h1
          exact h1.trans hn_le
        have hu_le_U : (u : ℝ) ≤ U :=
          nat_le_rpow_inv_of_pow_le (s := 4) (by norm_num) hu4R
        have hu_fl : u ≤ ⌊U⌋₊ := (Nat.le_floor_iff (by linarith)).mpr hu_le_U
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, hu_fl⟩, hu_dvd⟩
      have hexp : 4 * r * 4 = E := by dsimp [E]; ring
      have hsum_le : ∑ u ∈ n.divisors.filter (fun u : ℕ => u ^ 4 ≤ n),
            ((u.divisors.card : ℝ) ^ (4 * r * 4)) ≤
          ∑ u ∈ Finset.Icc 1 ⌊U⌋₊,
            if u ∣ n then FouvryRadziwill.tau u ^ E else 0 := by
        rw [← Finset.sum_filter]
        have h1 : ∑ u ∈ n.divisors.filter (fun u : ℕ => u ^ 4 ≤ n),
              FouvryRadziwill.tau u ^ E ≤
            ∑ u ∈ (Finset.Icc 1 ⌊U⌋₊).filter (fun u : ℕ => u ∣ n),
              FouvryRadziwill.tau u ^ E :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            pow_nonneg (FouvryRadziwill.tau_nonneg _) _
        simpa only [FouvryRadziwill.tau, hexp] using h1
      have hland' : ((n.divisors.card : ℝ) ^ r) ≤
          (2 : ℝ) ^ (r * 3) *
            ∑ u ∈ n.divisors.filter (fun u : ℕ => u ^ 4 ≤ n),
              ((u.divisors.card : ℝ) ^ (4 * r * 4)) := by
        simpa using hland
      exact hland'.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
    calc
      ∑ n ∈ S_all, ((n.divisors.card : ℝ) ^ r)
        ≤ ∑ n ∈ S_all,
            (2 : ℝ) ^ (r * 3) *
              ∑ u ∈ Finset.Icc 1 ⌊U⌋₊,
                if u ∣ n then FouvryRadziwill.tau u ^ E else 0 :=
          Finset.sum_le_sum hinner
      _ = (2 : ℝ) ^ (r * 3) *
            ∑ n ∈ S_all,
              ∑ u ∈ Finset.Icc 1 ⌊U⌋₊,
                if u ∣ n then FouvryRadziwill.tau u ^ E else 0 := by
          rw [← Finset.mul_sum]
      _ = (2 : ℝ) ^ (r * 3) *
            ∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ E * ((S_u u).card : ℝ) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  let decomp : ℕ → ℕ × ℕ := fun u => (Nat.gcd δ u, u / Nat.gcd δ u)
  have hdecomp_mul : ∀ u : ℕ, (decomp u).1 * (decomp u).2 = u := fun u =>
    Nat.mul_div_cancel' (Nat.gcd_dvd_right δ u)
  have hdecomp_mem : ∀ u ∈ Finset.Icc 1 ⌊U⌋₊,
      decomp u ∈ δ.divisors ×ˢ Finset.Icc 1 ⌊U⌋₊ := by
    intro u hu
    obtain ⟨hu1, huU⟩ := Finset.mem_Icc.mp hu
    have hmul := hdecomp_mul u
    have hg_mem : (decomp u).1 ∈ δ.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left δ u, by omega⟩
    have hw1 : 1 ≤ (decomp u).2 := by
      by_contra h
      push Not at h
      have h0 : (decomp u).2 = 0 := by omega
      rw [h0, mul_zero] at hmul
      omega
    have hw_le : (decomp u).2 ≤ u := by
      have hg1 : 1 ≤ (decomp u).1 := Nat.gcd_pos_of_pos_left u hδ
      have h1 : (decomp u).2 ≤ (decomp u).1 * (decomp u).2 := Nat.le_mul_of_pos_left _ hg1
      omega
    exact Finset.mem_product.mpr ⟨hg_mem, Finset.mem_Icc.mpr ⟨hw1, hw_le.trans huU⟩⟩
  have hcard : ∀ u ∈ Finset.Icc 1 ⌊U⌋₊,
      ((S_u u).card : ℝ) ≤ 2 * N / ((δ : ℝ) * ((decomp u).2 : ℝ)) + 1 := by
    intro u hu
    have hw1 : 1 ≤ (decomp u).2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (hdecomp_mem u hu)).2).1
    have hδw1 : 1 ≤ δ * (decomp u).2 := Nat.mul_pos hδ hw1
    have hlcm_eq : Nat.lcm δ u = δ * (decomp u).2 := by
      have hg_pos : 1 ≤ Nat.gcd δ u := Nat.gcd_pos_of_pos_left u hδ
      have h1 : Nat.gcd δ u * Nat.lcm δ u = δ * u := Nat.gcd_mul_lcm δ u
      have h2 : Nat.gcd δ u * Nat.lcm δ u = Nat.gcd δ u * (δ * (decomp u).2) := by
        calc
          Nat.gcd δ u * Nat.lcm δ u = δ * u := h1
          _ = δ * ((decomp u).1 * (decomp u).2) := by rw [hdecomp_mul u]
          _ = Nat.gcd δ u * (δ * (decomp u).2) := by dsimp [decomp]; ring
      exact Nat.eq_of_mul_eq_mul_left hg_pos h2
    have hc_nat : (S_u u).card ≤ (⌊2 * N⌋₊ - ⌊N⌋₊) / (δ * (decomp u).2) + 1 := by
      refine card_subset_Ioc_of_mod_eq hδw1
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) ?_
      intro x hx y hy
      obtain ⟨hxS, hxu⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyS, hyu⟩ := Finset.mem_filter.mp hy
      have hmodδ : x % δ = y % δ :=
        (Finset.mem_filter.mp hxS).2.trans (Finset.mem_filter.mp hyS).2.symm
      have hmodu : x % u = y % u := by
        rw [Nat.mod_eq_zero_of_dvd hxu, Nat.mod_eq_zero_of_dvd hyu]
      rw [← hlcm_eq]
      exact mod_eq_lcm_of_mod_eq hmodδ hmodu
    have hfl_le : ⌊N⌋₊ ≤ ⌊2 * N⌋₊ := Nat.floor_mono (by linarith)
    have hdiff : ((⌊2 * N⌋₊ - ⌊N⌋₊ : ℕ) : ℝ) ≤ 2 * N := by
      rw [Nat.cast_sub hfl_le]
      have h1 : (⌊2 * N⌋₊ : ℝ) ≤ 2 * N := Nat.floor_le (by linarith)
      have h2 : N < (⌊N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one N
      linarith
    have hc_R : ((S_u u).card : ℝ) ≤
        (((⌊2 * N⌋₊ - ⌊N⌋₊) / (δ * (decomp u).2) : ℕ) : ℝ) + 1 := by
      exact_mod_cast hc_nat
    have hdiv_R : (((⌊2 * N⌋₊ - ⌊N⌋₊) / (δ * (decomp u).2) : ℕ) : ℝ) ≤
        2 * N / ((δ : ℝ) * ((decomp u).2 : ℝ)) := by
      have h1 := nat_div_cast_le (a := ⌊2 * N⌋₊ - ⌊N⌋₊) hδw1
      push_cast at h1
      exact h1.trans (div_le_div_of_nonneg_right hdiff (by positivity))
    linarith
  have hmain_sum : ∑ u ∈ Finset.Icc 1 ⌊U⌋₊,
        FouvryRadziwill.tau u ^ E / ((decomp u).2 : ℝ) ≤
      FouvryRadziwill.tau δ ^ B * (C₁ * (Real.log (2 * N)) ^ κ) := by
    let F : ℕ × ℕ → ℝ := fun t =>
      FouvryRadziwill.tau t.1 ^ E * (FouvryRadziwill.tau t.2 ^ E / (t.2 : ℝ))
    have hterm : ∀ u ∈ Finset.Icc 1 ⌊U⌋₊,
        FouvryRadziwill.tau u ^ E / ((decomp u).2 : ℝ) ≤ F (decomp u) := by
      intro u hu
      have hmem := hdecomp_mem u hu
      have hg1 : 1 ≤ (decomp u).1 := Nat.pos_of_mem_divisors (Finset.mem_product.mp hmem).1
      have hw1 : 1 ≤ (decomp u).2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hmem).2).1
      have htau_u : FouvryRadziwill.tau u ≤
          FouvryRadziwill.tau (decomp u).1 * FouvryRadziwill.tau (decomp u).2 := by
        conv_lhs => rw [← hdecomp_mul u]
        exact FouvryRadziwill.tau_mul_le _ _ hg1 hw1
      have hpow : FouvryRadziwill.tau u ^ E ≤
          FouvryRadziwill.tau (decomp u).1 ^ E * FouvryRadziwill.tau (decomp u).2 ^ E := by
        have h1 := pow_le_pow_left₀ (FouvryRadziwill.tau_nonneg u) htau_u E
        simpa only [mul_pow] using h1
      dsimp [F]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)
    have hinj : Set.InjOn decomp (Finset.Icc 1 ⌊U⌋₊ : Set ℕ) := by
      intro u₁ _ u₂ _ heq
      have h1 := hdecomp_mul u₁
      have h2 := hdecomp_mul u₂
      rw [heq] at h1
      exact h1.symm.trans h2
    have himg_sub : (Finset.Icc 1 ⌊U⌋₊).image decomp ⊆
        δ.divisors ×ˢ Finset.Icc 1 ⌊U⌋₊ := by
      intro t ht
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
      exact hdecomp_mem u hu
    have hfact : ∑ t ∈ δ.divisors ×ˢ Finset.Icc 1 ⌊U⌋₊, F t =
        (∑ g ∈ δ.divisors, FouvryRadziwill.tau g ^ E) *
        (∑ w ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau w ^ E / (w : ℝ)) := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.mul_sum]
    have hdiv_bound : ∑ w ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau w ^ E / (w : ℝ) ≤
        C₁ * (Real.log (2 * N)) ^ κ :=
      (hdiv U hU1).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogU_nn hlog_le κ) hC₁.le)
    calc
      ∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ E / ((decomp u).2 : ℝ)
        ≤ ∑ u ∈ Finset.Icc 1 ⌊U⌋₊, F (decomp u) := Finset.sum_le_sum hterm
      _ = ∑ t ∈ (Finset.Icc 1 ⌊U⌋₊).image decomp, F t := (Finset.sum_image hinj).symm
      _ ≤ ∑ t ∈ δ.divisors ×ˢ Finset.Icc 1 ⌊U⌋₊, F t :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun t _ _ => by
            dsimp [F]
            exact mul_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) _)
              (div_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) _) (Nat.cast_nonneg _))
      _ = (∑ g ∈ δ.divisors, FouvryRadziwill.tau g ^ E) *
          (∑ w ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau w ^ E / (w : ℝ)) := hfact
      _ ≤ FouvryRadziwill.tau δ ^ B * (C₁ * (Real.log (2 * N)) ^ κ) :=
          mul_le_mul (sum_divisors_tau_pow_le δ E hδ) hdiv_bound
            (Finset.sum_nonneg fun _ _ =>
              div_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) _) (Nat.cast_nonneg _))
            (pow_nonneg (FouvryRadziwill.tau_nonneg _) _)
  have htail_sum : ∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ E ≤
      C₂ * (N / (δ : ℝ)) * FouvryRadziwill.tau δ ^ B * (Real.log (2 * N)) ^ κ := by
    have htau_δ : 1 ≤ FouvryRadziwill.tau δ ^ B := one_le_pow₀ (FouvryRadziwill.tau_pos hδ)
    have hp1 : (Real.log (2 * U)) ^ (2 ^ E) ≤ (Real.log (2 * N)) ^ (2 ^ E) :=
      pow_le_pow_left₀ hlogU_nn hlog_le _
    have hp2 : (Real.log (2 * N)) ^ (2 ^ E) ≤ (Real.log (2 * N)) ^ κ :=
      pow_le_pow_right₀ hlog2N_ge1 (Nat.le_succ _)
    have hC2N : C₂ * U ≤ C₂ * (N / (δ : ℝ)) := mul_le_mul_of_nonneg_left hU_le hC₂.le
    have hC2N_nn : 0 ≤ C₂ * (N / (δ : ℝ)) := by positivity
    have hmul1 : C₂ * (N / (δ : ℝ)) ≤ C₂ * (N / (δ : ℝ)) * FouvryRadziwill.tau δ ^ B := by
      nlinarith
    calc
      ∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ E
        ≤ C₂ * U * (Real.log (2 * U)) ^ (2 ^ E) := hsum U hU1
      _ ≤ C₂ * (N / (δ : ℝ)) * (Real.log (2 * N)) ^ κ :=
          mul_le_mul hC2N (hp1.trans hp2) (pow_nonneg hlogU_nn _) hC2N_nn
      _ ≤ C₂ * (N / (δ : ℝ)) * FouvryRadziwill.tau δ ^ B * (Real.log (2 * N)) ^ κ :=
          mul_le_mul_of_nonneg_right hmul1 (by positivity)
  have hsum_u : ∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ E * ((S_u u).card : ℝ) ≤
      (2 * C₁ + C₂) * (N / (δ : ℝ)) * FouvryRadziwill.tau δ ^ B * (Real.log (2 * N)) ^ κ := by
    have hsplit : ∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ E * ((S_u u).card : ℝ) ≤
        2 * (N / (δ : ℝ)) *
          (∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ E / ((decomp u).2 : ℝ)) +
          ∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ E := by
      calc
        ∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ E * ((S_u u).card : ℝ)
          ≤ ∑ u ∈ Finset.Icc 1 ⌊U⌋₊,
              FouvryRadziwill.tau u ^ E * (2 * N / ((δ : ℝ) * ((decomp u).2 : ℝ)) + 1) :=
            Finset.sum_le_sum fun u hu =>
              mul_le_mul_of_nonneg_left (hcard u hu) (pow_nonneg (FouvryRadziwill.tau_nonneg u) _)
        _ = ∑ u ∈ Finset.Icc 1 ⌊U⌋₊,
              (2 * (N / (δ : ℝ)) * (FouvryRadziwill.tau u ^ E / ((decomp u).2 : ℝ)) +
                FouvryRadziwill.tau u ^ E) := by
            refine Finset.sum_congr rfl fun u _ => by ring
        _ = 2 * (N / (δ : ℝ)) *
              (∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ E / ((decomp u).2 : ℝ)) +
              ∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ E := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hmain' : 2 * (N / (δ : ℝ)) *
          (∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ E / ((decomp u).2 : ℝ)) ≤
        2 * C₁ * (N / (δ : ℝ)) * FouvryRadziwill.tau δ ^ B * (Real.log (2 * N)) ^ κ := by
      calc
        2 * (N / (δ : ℝ)) *
            (∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ E / ((decomp u).2 : ℝ))
          ≤ 2 * (N / (δ : ℝ)) * (FouvryRadziwill.tau δ ^ B * (C₁ * (Real.log (2 * N)) ^ κ)) :=
            mul_le_mul_of_nonneg_left hmain_sum (by positivity)
        _ = 2 * C₁ * (N / (δ : ℝ)) * FouvryRadziwill.tau δ ^ B * (Real.log (2 * N)) ^ κ := by ring
    linarith
  calc
    ∑ n ∈ S_all, ((n.divisors.card : ℝ) ^ r)
      ≤ (2 : ℝ) ^ (r * 3) *
          ∑ u ∈ Finset.Icc 1 ⌊U⌋₊, FouvryRadziwill.tau u ^ E * ((S_u u).card : ℝ) := hstep1
    _ ≤ (2 : ℝ) ^ (r * 3) *
          ((2 * C₁ + C₂) * (N / (δ : ℝ)) * FouvryRadziwill.tau δ ^ B * (Real.log (2 * N)) ^ κ) :=
        mul_le_mul_of_nonneg_left hsum_u (by positivity)
    _ = (2 : ℝ) ^ (r * 3) * (2 * C₁ + C₂) * (N / (δ : ℝ)) *
          ((δ.divisors.card : ℝ) ^ B) * (Real.log (2 * N)) ^ κ := by
        unfold FouvryRadziwill.tau
        ring

/-! ### Totient and Reciprocal Divisor Sums on `[Q, 2Q]` -/

private lemma prod_one_add_eq_sum_powerset {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℝ) :
    ∏ i ∈ S, (1 + f i) = ∑ T ∈ S.powerset, ∏ i ∈ T, f i := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert,
      Finset.sum_union (Finset.disjoint_left.mpr fun T hT1 hT2 => by
        obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT2
        exact ha (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a U)))]
    have himg : ∑ T ∈ S.powerset.image (insert a), ∏ i ∈ T, f i =
        f a * ∑ U ∈ S.powerset, ∏ i ∈ U, f i := by
      rw [Finset.sum_image (fun U₁ hU₁ U₂ hU₂ heq => by
        have h1 : a ∉ U₁ := fun h => ha (Finset.mem_powerset.mp hU₁ h)
        have h2 : a ∉ U₂ := fun h => ha (Finset.mem_powerset.mp hU₂ h)
        have := congrArg (fun s => Finset.erase s a) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U hU => ?_
      have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
      rw [Finset.prod_insert haU]
    rw [himg]
    ring

private lemma primeFactors_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, p).primeFactors = T := by
  have hprod0 : ∏ p ∈ T, p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hT p hp).ne_zero
  ext r
  simp only [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hr, hrdvd, _⟩
    obtain ⟨p, hpT, hrp⟩ := hr.prime.exists_mem_finset_dvd hrdvd
    have hreq : r = p := (Nat.prime_dvd_prime_iff_eq hr (hT p hpT)).mp hrp
    exact hreq ▸ hpT
  · intro hrT
    exact ⟨hT r hrT, Finset.dvd_prod_of_mem _ hrT, hprod0⟩

private lemma prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (S : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) (hfg : ∀ i ∈ S, f i ≤ g i) :
    ∏ i ∈ S, f i ≤ ∏ i ∈ S, g i := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a S))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a S)).trans (hfg a (Finset.mem_insert_self a S)))

private lemma self_div_totient_le {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) / (Nat.totient q : ℝ) ≤
      ∑ d ∈ q.divisors, FouvryRadziwill.tau d / (d : ℝ) := by
  have hq0 : q ≠ 0 := by omega
  have htot_eq_nat : q * ∏ p ∈ q.primeFactors, (p - 1) =
      q.totient * ∏ p ∈ q.primeFactors, p := by
    have hself : q = ∏ p ∈ q.primeFactors, p ^ (q.factorization p) := by
      have h := Nat.prod_factorization_pow_eq_self hq0
      simpa [Finsupp.prod, Nat.support_factorization] using h.symm
    have htot : q.totient = ∏ p ∈ q.primeFactors, (p ^ (q.factorization p - 1) * (p - 1)) := by
      have h := Nat.totient_eq_prod_factorization hq0
      simpa [Finsupp.prod, Nat.support_factorization] using h
    calc
      q * ∏ p ∈ q.primeFactors, (p - 1)
        = (∏ p ∈ q.primeFactors, p ^ (q.factorization p)) * ∏ p ∈ q.primeFactors, (p - 1) :=
            congrArg (· * _) hself
      _ = ∏ p ∈ q.primeFactors, (p ^ (q.factorization p) * (p - 1)) :=
            (Finset.prod_mul_distrib).symm
      _ = ∏ p ∈ q.primeFactors, (p ^ (q.factorization p - 1) * (p - 1) * p) := by
            refine Finset.prod_congr rfl fun p hp => ?_
            have hpos : 1 ≤ q.factorization p := Nat.Prime.factorization_pos_of_dvd
              (Nat.prime_of_mem_primeFactors hp) hq0 (Nat.dvd_of_mem_primeFactors hp)
            have hpow : p ^ q.factorization p = p ^ (q.factorization p - 1) * p := by
              conv_lhs => rw [show q.factorization p = (q.factorization p - 1) + 1 by omega, pow_succ]
            rw [hpow]
            ring
      _ = (∏ p ∈ q.primeFactors, (p ^ (q.factorization p - 1) * (p - 1))) *
            ∏ p ∈ q.primeFactors, p := Finset.prod_mul_distrib
      _ = q.totient * ∏ p ∈ q.primeFactors, p := congrArg (· * _) htot.symm
  have htot_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < ∏ p ∈ q.primeFactors, ((p - 1 : ℕ) : ℝ) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    exact_mod_cast (by omega : 0 < p - 1)
  have htot_eq_R : (q : ℝ) / (Nat.totient q : ℝ) =
      ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
    rw [Finset.prod_div_distrib, div_eq_div_iff htot_pos.ne' hden_pos.ne']
    have hcast : ((q * ∏ p ∈ q.primeFactors, (p - 1) : ℕ) : ℝ) =
        ((q.totient * ∏ p ∈ q.primeFactors, p : ℕ) : ℝ) := by exact_mod_cast htot_eq_nat
    rw [mul_comm (∏ x ∈ q.primeFactors, (x : ℝ)) (q.totient : ℝ)]
    simpa [Nat.cast_mul, Nat.cast_prod] using hcast
  have hprod_le : ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) ≤
      ∏ p ∈ q.primeFactors, (1 + 2 / (p : ℝ)) := by
    refine prod_le_prod_nonneg q.primeFactors _ _ (fun p hp => by
      have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
      have : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
      positivity) (fun p hp => ?_)
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have hsubR : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsubR]
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    rw [div_le_iff₀ hp1_pos]
    have hrhs : (1 + 2 / (p : ℝ)) * ((p : ℝ) - 1) = (p : ℝ) + ((p : ℝ) - 2) / (p : ℝ) := by
      field_simp [hp_pos.ne']
      ring
    rw [hrhs]
    have hnn : 0 ≤ ((p : ℝ) - 2) / (p : ℝ) := div_nonneg (by linarith) hp_pos.le
    linarith
  have hexpand : ∏ p ∈ q.primeFactors, (1 + 2 / (p : ℝ)) =
      ∑ T ∈ q.primeFactors.powerset,
        (2 : ℝ) ^ T.card / ((∏ p ∈ T, p : ℕ) : ℝ) := by
    rw [prod_one_add_eq_sum_powerset]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Nat.cast_prod]
  have hterm_le : ∀ T ∈ q.primeFactors.powerset,
      (2 : ℝ) ^ T.card / ((∏ p ∈ T, p : ℕ) : ℝ) ≤
        FouvryRadziwill.tau (∏ p ∈ T, p) / ((∏ p ∈ T, p : ℕ) : ℝ) := by
    intro T hT
    have hT_primes : ∀ p ∈ T, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT hp)
    have hd_pos : 1 ≤ ∏ p ∈ T, p := Finset.one_le_prod fun p hp => (hT_primes p hp).pos
    have hpf : (∏ p ∈ T, p).primeFactors = T := primeFactors_prod_primes hT_primes
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    conv_lhs => rw [← hpf]
    exact FouvryRadziwill.two_pow_card_primeFactors_le_tau hd_pos
  have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (q.primeFactors.powerset : Set (Finset ℕ)) := by
    intro T₁ hT₁ T₂ hT₂ heq
    dsimp only at heq
    have h1 := primeFactors_prod_primes (fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT₁ hp))
    have h2 := primeFactors_prod_primes (fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT₂ hp))
    rw [← h1, ← h2, heq]
  have himg_sub : q.primeFactors.powerset.image (fun T : Finset ℕ => ∏ p ∈ T, p) ⊆ q.divisors := by
    intro d hd
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hd
    have hTsub : T ⊆ q.primeFactors := Finset.mem_powerset.mp hT
    have h1 : ∏ p ∈ T, p ∣ ∏ p ∈ q.primeFactors, p :=
      Finset.prod_dvd_prod_of_subset T q.primeFactors (fun p => p) hTsub
    have h2 : ∏ p ∈ q.primeFactors, p ∣ ∏ p ∈ q.primeFactors, p ^ (q.factorization p) := by
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
      have hpos : 1 ≤ q.factorization p := Nat.Prime.factorization_pos_of_dvd
        (Nat.prime_of_mem_primeFactors hp) hq0 (Nat.dvd_of_mem_primeFactors hp)
      exact dvd_pow_self p (by omega)
    have h3 : ∏ p ∈ q.primeFactors, p ^ (q.factorization p) = q := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hq0
    have h2' : ∏ p ∈ q.primeFactors, p ∣ q := by
      conv_rhs => rw [← h3]
      exact h2
    exact Nat.mem_divisors.mpr ⟨h1.trans h2', hq0⟩
  calc
    (q : ℝ) / (Nat.totient q : ℝ)
      = ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) := htot_eq_R
    _ ≤ ∏ p ∈ q.primeFactors, (1 + 2 / (p : ℝ)) := hprod_le
    _ = ∑ T ∈ q.primeFactors.powerset, (2 : ℝ) ^ T.card / ((∏ p ∈ T, p : ℕ) : ℝ) := hexpand
    _ ≤ ∑ T ∈ q.primeFactors.powerset,
          FouvryRadziwill.tau (∏ p ∈ T, p) / ((∏ p ∈ T, p : ℕ) : ℝ) :=
        Finset.sum_le_sum hterm_le
    _ = ∑ d ∈ q.primeFactors.powerset.image (fun T : Finset ℕ => ∏ p ∈ T, p),
          FouvryRadziwill.tau d / (d : ℝ) :=
        (Finset.sum_image (f := fun d : ℕ => FouvryRadziwill.tau d / (d : ℝ)) hinj).symm
    _ ≤ ∑ d ∈ q.divisors, FouvryRadziwill.tau d / (d : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ =>
          div_nonneg (FouvryRadziwill.tau_nonneg _) (Nat.cast_nonneg _)

private lemma half_Q_le_mem_Icc_filter {Q : ℝ} (hQ : 1 ≤ Q) {q : ℕ}
    (hq : q ∈ (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q : ℕ => 1 ≤ q)) :
    Q / 2 ≤ (q : ℝ) := by
  have hfl : ⌊Q⌋₊ ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  have hfl1 : 1 ≤ ⌊Q⌋₊ := Nat.le_floor (by norm_cast)
  have h1 : Q < (⌊Q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Q
  have h2 : (1 : ℝ) ≤ (⌊Q⌋₊ : ℝ) := by exact_mod_cast hfl1
  have h3 : (⌊Q⌋₊ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hfl
  linarith

theorem sum_inv_totient_Icc_le :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℝ, 1 ≤ Q →
      ∑ q ∈ (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q : ℕ => 1 ≤ q),
        (1 / (Nat.totient q : ℝ)) ≤ C := by
  obtain ⟨C₀, hC₀, hsq⟩ := FouvryRadziwill.sum_tau_pow_div_sq_all 1
  refine ⟨4 * C₀, by positivity, fun Q hQ => ?_⟩
  let S : Finset ℕ := (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q : ℕ => 1 ≤ q)
  have hS_sub : S ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := by
    intro q hq
    obtain ⟨hqI, hq1⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_Icc.mpr ⟨hq1, (Finset.mem_Icc.mp hqI).2⟩
  have hterm : ∀ q ∈ S,
      1 / (Nat.totient q : ℝ) ≤
        (2 / Q) * ∑ d ∈ Finset.Icc 1 ⌊2 * Q⌋₊,
          if d ∣ q then FouvryRadziwill.tau d / (d : ℝ) else 0 := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_filter.mp hq).2
    have hq_le : q ≤ ⌊2 * Q⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
    have hq_ge : Q / 2 ≤ (q : ℝ) := half_Q_le_mem_Icc_filter hQ hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have hdiv_eq : q.divisors = (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun d => d ∣ q) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hdq, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdq hq1, (Nat.le_of_dvd hq1 hdq).trans hq_le⟩, hdq⟩
      · rintro ⟨_, hdq⟩
        exact ⟨hdq, by omega⟩
    have h1 : 1 / (Nat.totient q : ℝ) = ((q : ℝ) / (Nat.totient q : ℝ)) / (q : ℝ) := by
      field_simp [hq_pos.ne']
    have h2 : ((q : ℝ) / (Nat.totient q : ℝ)) / (q : ℝ) ≤
        ((q : ℝ) / (Nat.totient q : ℝ)) / (Q / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) hq_ge
    have h3 : ((q : ℝ) / (Nat.totient q : ℝ)) / (Q / 2) =
        (2 / Q) * ((q : ℝ) / (Nat.totient q : ℝ)) := by ring
    rw [h1]
    calc
      ((q : ℝ) / (Nat.totient q : ℝ)) / (q : ℝ)
        ≤ (2 / Q) * ((q : ℝ) / (Nat.totient q : ℝ)) := by linarith
      _ ≤ (2 / Q) * ∑ d ∈ q.divisors, FouvryRadziwill.tau d / (d : ℝ) :=
          mul_le_mul_of_nonneg_left (self_div_totient_le hq1) (by positivity)
      _ = (2 / Q) * ∑ d ∈ Finset.Icc 1 ⌊2 * Q⌋₊,
            if d ∣ q then FouvryRadziwill.tau d / (d : ℝ) else 0 := by
          rw [hdiv_eq, Finset.sum_filter]
  have hmult_card : ∀ d ∈ Finset.Icc 1 ⌊2 * Q⌋₊,
      (((Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun q => d ∣ q)).card : ℝ) ≤ 2 * Q / (d : ℝ) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hsub : (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun q => d ∣ q) ⊆
        (Finset.Icc 1 (⌊2 * Q⌋₊ / d)).image (fun m => d * m) := by
      intro q hq
      obtain ⟨hqI, hdv⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hqI
      obtain ⟨m, rfl⟩ := hdv
      refine Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra hm0; push Not at hm0; interval_cases m; simp at hq1
      · exact (Nat.le_div_iff_mul_le hd1).mpr (by rw [mul_comm]; exact hqQ)
    have hc : ((Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun q => d ∣ q)).card ≤ ⌊2 * Q⌋₊ / d := by
      calc
        ((Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun q => d ∣ q)).card
          ≤ ((Finset.Icc 1 (⌊2 * Q⌋₊ / d)).image (fun m => d * m)).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (⌊2 * Q⌋₊ / d)).card := Finset.card_image_le
        _ = ⌊2 * Q⌋₊ / d := by simp
    have h1 : (((Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun q => d ∣ q)).card : ℝ) ≤
        ((⌊2 * Q⌋₊ / d : ℕ) : ℝ) := by exact_mod_cast hc
    exact h1.trans ((nat_div_cast_le hd1).trans
      (div_le_div_of_nonneg_right (Nat.floor_le (by linarith)) (Nat.cast_nonneg d)))
  calc
    ∑ q ∈ S, (1 / (Nat.totient q : ℝ))
      ≤ ∑ q ∈ S, (2 / Q) * ∑ d ∈ Finset.Icc 1 ⌊2 * Q⌋₊,
          if d ∣ q then FouvryRadziwill.tau d / (d : ℝ) else 0 := Finset.sum_le_sum hterm
    _ ≤ ∑ q ∈ Finset.Icc 1 ⌊2 * Q⌋₊, (2 / Q) * ∑ d ∈ Finset.Icc 1 ⌊2 * Q⌋₊,
          if d ∣ q then FouvryRadziwill.tau d / (d : ℝ) else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ =>
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by
            split_ifs
            · exact div_nonneg (FouvryRadziwill.tau_nonneg _) (Nat.cast_nonneg _)
            · exact le_rfl)
    _ = (2 / Q) * ∑ d ∈ Finset.Icc 1 ⌊2 * Q⌋₊,
          (FouvryRadziwill.tau d / (d : ℝ)) *
            (((Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun q => d ∣ q)).card : ℝ) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ (2 / Q) * ∑ d ∈ Finset.Icc 1 ⌊2 * Q⌋₊,
          (FouvryRadziwill.tau d / (d : ℝ)) * (2 * Q / (d : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d hd =>
          mul_le_mul_of_nonneg_left (hmult_card d hd)
            (div_nonneg (FouvryRadziwill.tau_nonneg d) (Nat.cast_nonneg d))) (by positivity)
    _ = 4 * ∑ d ∈ Finset.Icc 1 ⌊2 * Q⌋₊, FouvryRadziwill.tau d ^ 1 / ((d : ℝ) ^ 2) := by
        have hQne : Q ≠ 0 := by linarith
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by
          rw [pow_one]
          field_simp [hQne]
          ring
    _ ≤ 4 * C₀ := mul_le_mul_of_nonneg_left (hsq ⌊2 * Q⌋₊) (by norm_num)

theorem sum_tau_pow_div_totient_Icc_le (r : ℕ) :
    ∃ (C : ℝ) (κ : ℕ), 0 < C ∧ ∀ Q : ℝ, 1 ≤ Q →
      ∑ q ∈ (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q : ℕ => 1 ≤ q),
        ((q.divisors.card : ℝ) ^ r / (Nat.totient q : ℝ)) ≤
        C * (Real.log (4 * Q)) ^ κ := by
  obtain ⟨C₁, hC₁, hpow⟩ := FouvryRadziwill.sum_tau_pow_le r
  obtain ⟨C₂, hC₂, hsq⟩ := FouvryRadziwill.sum_tau_pow_div_sq_all (r + 1)
  refine ⟨4 * C₁ * C₂, 2 ^ r, by positivity, fun Q hQ => ?_⟩
  let S : Finset ℕ := (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q : ℕ => 1 ≤ q)
  have hS_sub : S ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := by
    intro q hq
    obtain ⟨hqI, hq1⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_Icc.mpr ⟨hq1, (Finset.mem_Icc.mp hqI).2⟩
  have hterm : ∀ q ∈ S,
      ((q.divisors.card : ℝ) ^ r / (Nat.totient q : ℝ)) ≤
        (2 / Q) * ∑ d ∈ Finset.Icc 1 ⌊2 * Q⌋₊,
          if d ∣ q then (FouvryRadziwill.tau d / (d : ℝ)) * FouvryRadziwill.tau q ^ r else 0 := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_filter.mp hq).2
    have hq_le : q ≤ ⌊2 * Q⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
    have hq_ge : Q / 2 ≤ (q : ℝ) := half_Q_le_mem_Icc_filter hQ hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have hdiv_eq : q.divisors = (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun d => d ∣ q) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hdq, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdq hq1, (Nat.le_of_dvd hq1 hdq).trans hq_le⟩, hdq⟩
      · rintro ⟨_, hdq⟩
        exact ⟨hdq, by omega⟩
    have h1 : FouvryRadziwill.tau q ^ r / (Nat.totient q : ℝ) =
        (FouvryRadziwill.tau q ^ r * ((q : ℝ) / (Nat.totient q : ℝ))) / (q : ℝ) := by
      field_simp [hq_pos.ne']
    have h2 : (FouvryRadziwill.tau q ^ r * ((q : ℝ) / (Nat.totient q : ℝ))) / (q : ℝ) ≤
        (FouvryRadziwill.tau q ^ r * ((q : ℝ) / (Nat.totient q : ℝ))) / (Q / 2) :=
      div_le_div_of_nonneg_left
        (mul_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg q) r) (by positivity))
        (by linarith) hq_ge
    have h3 : (FouvryRadziwill.tau q ^ r * ((q : ℝ) / (Nat.totient q : ℝ))) / (Q / 2) =
        (2 / Q) * (((q : ℝ) / (Nat.totient q : ℝ)) * FouvryRadziwill.tau q ^ r) := by ring
    change FouvryRadziwill.tau q ^ r / (Nat.totient q : ℝ) ≤ _
    rw [h1]
    calc
      (FouvryRadziwill.tau q ^ r * ((q : ℝ) / (Nat.totient q : ℝ))) / (q : ℝ)
        ≤ (2 / Q) * (((q : ℝ) / (Nat.totient q : ℝ)) * FouvryRadziwill.tau q ^ r) := by linarith
      _ ≤ (2 / Q) * ((∑ d ∈ q.divisors, FouvryRadziwill.tau d / (d : ℝ)) *
            FouvryRadziwill.tau q ^ r) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (self_div_totient_le hq1)
              (pow_nonneg (FouvryRadziwill.tau_nonneg q) r)) (by positivity)
      _ = (2 / Q) * ∑ d ∈ Finset.Icc 1 ⌊2 * Q⌋₊,
            if d ∣ q then (FouvryRadziwill.tau d / (d : ℝ)) * FouvryRadziwill.tau q ^ r else 0 := by
          rw [Finset.sum_mul, hdiv_eq, Finset.sum_filter]
  have hinner_d : ∀ d ∈ Finset.Icc 1 ⌊2 * Q⌋₊,
      ∑ q ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun q => d ∣ q), FouvryRadziwill.tau q ^ r ≤
        FouvryRadziwill.tau d ^ r * (C₁ * (2 * Q / (d : ℝ)) * (Real.log (4 * Q)) ^ (2 ^ r)) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_fl : d ≤ ⌊2 * Q⌋₊ := (Finset.mem_Icc.mp hd).2
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hd_le : (d : ℝ) ≤ 2 * Q := (Nat.le_floor_iff (by linarith)).mp hd_fl
    have h2Qd_ge1 : 1 ≤ 2 * Q / (d : ℝ) := (one_le_div hd_pos).mpr hd_le
    have hsub : (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun q => d ∣ q) ⊆
        (Finset.Icc 1 ⌊2 * Q / (d : ℝ)⌋₊).image (fun m => d * m) := by
      intro q hq
      obtain ⟨hqI, hdv⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hqI
      obtain ⟨m, rfl⟩ := hdv
      refine Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra hm0; push Not at hm0; interval_cases m; simp at hq1
      · have hdm : (d : ℝ) * (m : ℝ) ≤ 2 * Q := by
          have h1 : ((d * m : ℕ) : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ) := by exact_mod_cast hqQ
          push_cast at h1
          exact h1.trans (Nat.floor_le (by linarith))
        have hm_le : (m : ℝ) ≤ 2 * Q / (d : ℝ) := (le_div_iff₀ hd_pos).mpr (by linarith)
        exact (Nat.le_floor_iff (by positivity)).mpr hm_le
    have hlog_le : Real.log (2 * (2 * Q / (d : ℝ))) ≤ Real.log (4 * Q) := by
      refine Real.log_le_log (by positivity) ?_
      have h1 : 2 * Q / (d : ℝ) ≤ 2 * Q := div_le_self (by linarith) hd1R
      linarith
    have hlog_nn : 0 ≤ Real.log (2 * (2 * Q / (d : ℝ))) := Real.log_nonneg (by linarith)
    calc
      ∑ q ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun q => d ∣ q), FouvryRadziwill.tau q ^ r
        ≤ ∑ q ∈ (Finset.Icc 1 ⌊2 * Q / (d : ℝ)⌋₊).image (fun m => d * m),
            FouvryRadziwill.tau q ^ r :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            pow_nonneg (FouvryRadziwill.tau_nonneg _) r
      _ ≤ ∑ m ∈ Finset.Icc 1 ⌊2 * Q / (d : ℝ)⌋₊, FouvryRadziwill.tau (d * m) ^ r :=
          Finset.sum_image_le_of_nonneg fun _ _ => pow_nonneg (FouvryRadziwill.tau_nonneg _) r
      _ ≤ ∑ m ∈ Finset.Icc 1 ⌊2 * Q / (d : ℝ)⌋₊,
            FouvryRadziwill.tau d ^ r * FouvryRadziwill.tau m ^ r := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [← mul_pow]
          exact pow_le_pow_left₀ (FouvryRadziwill.tau_nonneg _)
            (FouvryRadziwill.tau_mul_le d m hd1 (Finset.mem_Icc.mp hm).1) r
      _ = FouvryRadziwill.tau d ^ r *
            ∑ m ∈ Finset.Icc 1 ⌊2 * Q / (d : ℝ)⌋₊, FouvryRadziwill.tau m ^ r := by
          rw [Finset.mul_sum]
      _ ≤ FouvryRadziwill.tau d ^ r *
            (C₁ * (2 * Q / (d : ℝ)) * (Real.log (2 * (2 * Q / (d : ℝ)))) ^ (2 ^ r)) :=
          mul_le_mul_of_nonneg_left (hpow (2 * Q / (d : ℝ)) h2Qd_ge1)
            (pow_nonneg (FouvryRadziwill.tau_nonneg d) r)
      _ ≤ FouvryRadziwill.tau d ^ r * (C₁ * (2 * Q / (d : ℝ)) * (Real.log (4 * Q)) ^ (2 ^ r)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog_le _) (by positivity))
            (pow_nonneg (FouvryRadziwill.tau_nonneg d) r)
  have hlog4Q_nn : 0 ≤ Real.log (4 * Q) := Real.log_nonneg (by linarith)
  calc
    ∑ q ∈ S, ((q.divisors.card : ℝ) ^ r / (Nat.totient q : ℝ))
      ≤ ∑ q ∈ S, (2 / Q) * ∑ d ∈ Finset.Icc 1 ⌊2 * Q⌋₊,
          if d ∣ q then (FouvryRadziwill.tau d / (d : ℝ)) * FouvryRadziwill.tau q ^ r else 0 :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ q ∈ Finset.Icc 1 ⌊2 * Q⌋₊, (2 / Q) * ∑ d ∈ Finset.Icc 1 ⌊2 * Q⌋₊,
          if d ∣ q then (FouvryRadziwill.tau d / (d : ℝ)) * FouvryRadziwill.tau q ^ r else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ =>
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by
            split_ifs
            · exact mul_nonneg (div_nonneg (FouvryRadziwill.tau_nonneg _) (Nat.cast_nonneg _))
                (pow_nonneg (FouvryRadziwill.tau_nonneg _) r)
            · exact le_rfl)
    _ = (2 / Q) * ∑ d ∈ Finset.Icc 1 ⌊2 * Q⌋₊,
          (FouvryRadziwill.tau d / (d : ℝ)) *
            ∑ q ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun q => d ∣ q), FouvryRadziwill.tau q ^ r := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_filter, Finset.mul_sum]
    _ ≤ (2 / Q) * ∑ d ∈ Finset.Icc 1 ⌊2 * Q⌋₊,
          (FouvryRadziwill.tau d / (d : ℝ)) *
            (FouvryRadziwill.tau d ^ r * (C₁ * (2 * Q / (d : ℝ)) * (Real.log (4 * Q)) ^ (2 ^ r))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d hd =>
          mul_le_mul_of_nonneg_left (hinner_d d hd)
            (div_nonneg (FouvryRadziwill.tau_nonneg d) (Nat.cast_nonneg d))) (by positivity)
    _ = (4 * C₁ * (Real.log (4 * Q)) ^ (2 ^ r)) *
          ∑ d ∈ Finset.Icc 1 ⌊2 * Q⌋₊, FouvryRadziwill.tau d ^ (r + 1) / ((d : ℝ) ^ 2) := by
        have hQne : Q ≠ 0 := by linarith
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by
          rw [pow_succ']
          field_simp [hQne]
          ring
    _ ≤ (4 * C₁ * (Real.log (4 * Q)) ^ (2 ^ r)) * C₂ :=
        mul_le_mul_of_nonneg_left (hsq ⌊2 * Q⌋₊) (by positivity)
    _ = 4 * C₁ * C₂ * (Real.log (4 * Q)) ^ (2 ^ r) := by ring

theorem sum_tau_pow_div_self_Icc_le (r : ℕ) :
    ∃ (C : ℝ) (κ : ℕ), 0 < C ∧ ∀ Q : ℝ, 1 ≤ Q →
      ∑ q ∈ (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q : ℕ => 1 ≤ q),
        ((q.divisors.card : ℝ) ^ r / (q : ℝ)) ≤
        C * (Real.log (4 * Q)) ^ κ := by
  obtain ⟨C, hC, hdiv⟩ := FouvryRadziwill.sum_tau_pow_div_le r
  refine ⟨C, 2 ^ r + 1, hC, fun Q hQ => ?_⟩
  have hsub : (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q : ℕ => 1 ≤ q) ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := by
    intro q hq
    obtain ⟨hqI, hq1⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_Icc.mpr ⟨hq1, (Finset.mem_Icc.mp hqI).2⟩
  have h1 : ∑ q ∈ (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q : ℕ => 1 ≤ q),
        ((q.divisors.card : ℝ) ^ r / (q : ℝ)) ≤
      ∑ q ∈ Finset.Icc 1 ⌊2 * Q⌋₊, FouvryRadziwill.tau q ^ r / (q : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      div_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) r) (Nat.cast_nonneg _)
  have h2 := hdiv (2 * Q) (by linarith)
  have harg : 2 * (2 * Q) = 4 * Q := by ring
  rw [harg] at h2
  exact h1.trans h2

end FouvryRadziwillComp
