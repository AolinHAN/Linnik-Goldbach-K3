import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part012


/- Source module DispersionMultiplicity

-/
section
open Finset

namespace Goldbach.Dyadic2k.HighModulus

  
def dispersionFrequencyPairs (B A A' : ℕ) (K : ℤ) : Finset (ℤ × ℤ) :=
  ((Icc (-(B : ℤ)) B).product (Icc (-(B : ℤ)) B)).filter fun p =>
    p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ (A' : ℤ) * p.1 - (A : ℤ) * p.2 = K

 
 
theorem dispersionFrequency_difference {A A' : ℕ} (hA : 0 < A)
    {K : ℤ} {p p₀ : ℤ × ℤ}
    (hp : (A' : ℤ) * p.1 - (A : ℤ) * p.2 = K)
    (hp₀ : (A' : ℤ) * p₀.1 - (A : ℤ) * p₀.2 = K) :
    ∃ t : ℤ,
      p.1 = p₀.1 + ((A / A.gcd A' : ℕ) : ℤ) * t ∧
      p.2 = p₀.2 + ((A' / A.gcd A' : ℕ) : ℤ) * t := by
  let g := A.gcd A'
  let a : ℤ := ((A / g : ℕ) : ℤ)
  let a' : ℤ := ((A' / g : ℕ) : ℤ)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hA
  have hga : (g : ℤ) * a = A := by
    dsimp [g, a]
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left A A')
  have hga' : (g : ℤ) * a' = A' := by
    dsimp [g, a']
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right A A')
  have ha : 0 < a := by
    dsimp [g, a]
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd hA (Nat.gcd_dvd_left A A')) hg
  have hcop : IsCoprime a a' := (Nat.coprime_div_gcd_div_gcd hg).isCoprime
  have hcross : a' * (p.1 - p₀.1) = a * (p.2 - p₀.2) := by
    apply Int.eq_of_mul_eq_mul_left (a := (g : ℤ)) (by exact_mod_cast hg.ne')
    rw [← mul_assoc, ← mul_assoc, hga, hga']
    linear_combination hp - hp₀
  obtain ⟨t, ht⟩ := hcop.dvd_of_dvd_mul_left (show a ∣ a' * (p.1 - p₀.1) by
    rw [hcross]
    exact dvd_mul_right _ _)
  refine ⟨t, ?_, ?_⟩
  · change p.1 = p₀.1 + a * t
    linarith
  · change p.2 = p₀.2 + a' * t
    have hh : p.2 - p₀.2 = a' * t := by
      apply Int.eq_of_mul_eq_mul_left (a := a) (ne_of_gt ha)
      rw [← hcross, ht]
      ring
    linarith

  
theorem dispersionFrequencyPairs_card_le (B : ℕ) {A A' : ℕ} (hA : 0 < A)
    (K : ℤ) :
    (dispersionFrequencyPairs B A A' K).card ≤ 2 * B / (A / A.gcd A') + 1 := by
  let s := dispersionFrequencyPairs B A A' K
  let d := A / A.gcd A'
  let d' := A' / A.gcd A'
  have hd : 0 < d := Nat.div_pos
    (Nat.le_of_dvd hA (Nat.gcd_dvd_left A A')) (Nat.gcd_pos_of_pos_left _ hA)
  have hdZ : 0 < (d : ℤ) := by exact_mod_cast hd
  by_cases hs : s.Nonempty
  · obtain ⟨p₀, hp₀, hmin⟩ := s.exists_min_image Prod.fst hs
    have hbox {p : ℤ × ℤ} (hp : p ∈ s) :
        (-(B : ℤ) ≤ p.1 ∧ p.1 ≤ B) ∧
        (A' : ℤ) * p.1 - (A : ℤ) * p.2 = K := by
      change p ∈ dispersionFrequencyPairs B A A' K at hp
      change p ∈ ((Icc (-(B : ℤ)) B ×ˢ Icc (-(B : ℤ)) B).filter _) at hp
      rw [mem_filter, mem_product, mem_Icc, mem_Icc] at hp
      exact ⟨hp.1.1, hp.2.2.2⟩
    let index (p : ℤ × ℤ) := (p.1 - p₀.1) / (d : ℤ)
    have hindex {p : ℤ × ℤ} (hp : p ∈ s) :
        p.1 = p₀.1 + (d : ℤ) * index p ∧
          p.2 = p₀.2 + (d' : ℤ) * index p := by
      obtain ⟨t, hfirst, hsecond⟩ :=
        dispersionFrequency_difference hA (hbox hp).2 (hbox hp₀).2
      change p.1 = p₀.1 + (d : ℤ) * t at hfirst
      have ht : index p = t := by
        dsimp [index]
        rw [show p.1 - p₀.1 = (d : ℤ) * t by linarith, Int.mul_ediv_cancel_left _ hdZ.ne']
      rw [ht]
      exact ⟨hfirst, hsecond⟩
    have hcard : s.card ≤ (Icc (0 : ℤ) ((2 * (B : ℤ)) / d)).card := by
      apply card_le_card_of_injOn index
      · intro p hp
        change p ∈ s at hp
        rw [Finset.mem_coe, mem_Icc]
        constructor
        · apply (Int.le_ediv_iff_mul_le hdZ).2
          simpa using sub_nonneg.mpr (hmin p hp)
        · apply (Int.le_ediv_iff_mul_le hdZ).2
          have hupper := (hbox hp).1.2
          have hlower := (hbox hp₀).1.1
          linarith [(hindex hp).1]
      · intro p hp q hq he
        change p ∈ s at hp
        change q ∈ s at hq
        apply Prod.ext
        · rw [(hindex hp).1, (hindex hq).1, he]
        · rw [(hindex hp).2, (hindex hq).2, he]
    rw [Int.card_Icc, sub_zero] at hcard
    have hcast : (2 * (B : ℤ)) / (d : ℤ) + 1 = ((2 * B / d + 1 : ℕ) : ℤ) := by
      push_cast
      rw [Int.natCast_ediv]
    rw [hcast, Int.toNat_natCast] at hcard
    exact hcard
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    change s.card ≤ _
    rw [hs, card_empty]
    exact Nat.zero_le _

 
 
theorem dispersionCoefficient_norm_sq_le {ι : Type*} (S : Finset ι) (B : ℕ)
    (A A' : ι → ℕ) (K : ι → ℤ) (w : ι → ℤ × ℤ → ℂ)
    (hA : ∀ i ∈ S, 0 < A i)
    (hw : ∀ i ∈ S, ∀ p ∈ dispersionFrequencyPairs B (A i) (A' i) (K i), ‖w i p‖ ≤ 1) :
    ‖∑ i ∈ S, ∑ p ∈ dispersionFrequencyPairs B (A i) (A' i) (K i), w i p‖ ^ 2 ≤
      (S.card : ℝ) * ∑ i ∈ S,
        ((2 * B / (A i / (A i).gcd (A' i)) + 1 : ℕ) : ℝ) *
          ((dispersionFrequencyPairs B (A i) (A' i) (K i)).card : ℝ) := by
  let P i := dispersionFrequencyPairs B (A i) (A' i) (K i)
  let W i := ∑ p ∈ P i, w i p
  have hnorm : ∀ i ∈ S, ‖W i‖ ≤ ((P i).card : ℝ) := by
    intro i hi
    calc
      ‖W i‖ ≤ ∑ p ∈ P i, ‖w i p‖ := norm_sum_le (P i) (w i)
      _ ≤ ∑ _p ∈ P i, (1 : ℝ) := sum_le_sum (hw i hi)
      _ = ((P i).card : ℝ) := by simp
  change ‖∑ i ∈ S, W i‖ ^ 2 ≤ _
  calc
    ‖∑ i ∈ S, W i‖ ^ 2 ≤ (∑ i ∈ S, ‖W i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S W) _
    _ ≤ (S.card : ℝ) * ∑ i ∈ S, ‖W i‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => ‖W i‖)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro i hi
      have hcount : ((P i).card : ℝ) ≤
          ((2 * B / (A i / (A i).gcd (A' i)) + 1 : ℕ) : ℝ) := by
        exact_mod_cast dispersionFrequencyPairs_card_le B (hA i hi) (K i)
      rw [pow_two]
      exact mul_le_mul ((hnorm i hi).trans hcount) (hnorm i hi) (norm_nonneg _) (Nat.cast_nonneg _)

 

 
structure DispersionIndex where
  f : ℕ
  r₁ : ℕ
  r₁' : ℕ
  r₂ : ℕ
  r₂' : ℕ
  k : ℕ
  deriving DecidableEq

  
def DispersionIndex.output (e : ℕ) (i : DispersionIndex) : ℕ × ℕ × ℕ :=
  (e * i.f * i.k, i.r₁ * i.r₁', i.r₂.lcm i.r₂')

 
 
theorem dispersionReconstruction_card_le (S : Finset DispersionIndex) {e : ℕ}
    (he : 0 < e) (n ρ σ : ℕ)
    (hS : ∀ i ∈ S, 0 < i.f ∧ 0 < i.r₁)
    (hout : ∀ i ∈ S, i.output e = (n, ρ, σ))
    (hn : n ≠ 0) (hρ : ρ ≠ 0) (hσ : σ ≠ 0) :
    S.card ≤ n.divisors.card * (ρ.divisors.card * (σ.divisors.card * σ.divisors.card)) := by
  let coordinates (i : DispersionIndex) := (i.f, i.r₁, i.r₂, i.r₂')
  let T := n.divisors ×ˢ ρ.divisors ×ˢ σ.divisors ×ˢ σ.divisors
  have hcard : S.card ≤ T.card := by
    apply card_le_card_of_injOn coordinates
    · intro i hi
      change i ∈ S at hi
      have h := hout i hi
      change (e * i.f * i.k, i.r₁ * i.r₁', i.r₂.lcm i.r₂') = (n, ρ, σ) at h
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg (fun x : ℕ × ℕ × ℕ => x.2.1) h
      have h₃ := congrArg (fun x : ℕ × ℕ × ℕ => x.2.2) h
      change e * i.f * i.k = n at h₁
      change i.r₁ * i.r₁' = ρ at h₂
      change i.r₂.lcm i.r₂' = σ at h₃
      change (i.f, i.r₁, i.r₂, i.r₂') ∈ T
      simp only [T, mem_product, Nat.mem_divisors]
      exact ⟨⟨h₁ ▸ ⟨e * i.k, by ac_rfl⟩, hn⟩, ⟨h₂ ▸ dvd_mul_right _ _, hρ⟩,
        ⟨h₃ ▸ Nat.dvd_lcm_left _ _, hσ⟩, ⟨h₃ ▸ Nat.dvd_lcm_right _ _, hσ⟩⟩
    · intro i hi j hj hij
      change i ∈ S at hi
      change j ∈ S at hj
      have hf : i.f = j.f := congrArg Prod.fst hij
      have hr₁ : i.r₁ = j.r₁ := congrArg (fun x : ℕ × ℕ × ℕ × ℕ => x.2.1) hij
      have hr₂ : i.r₂ = j.r₂ := congrArg (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1) hij
      have hr₂' : i.r₂' = j.r₂' := congrArg (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2) hij
      have hout' := (hout i hi).trans (hout j hj).symm
      have hk : i.k = j.k := by
        have heq : e * i.f * i.k = e * j.f * j.k := congrArg Prod.fst hout'
        rw [← hf] at heq
        exact mul_left_cancel₀ (Nat.ne_of_gt (Nat.mul_pos he (hS i hi).1)) heq
      have hr₁' : i.r₁' = j.r₁' := by
        have heq : i.r₁ * i.r₁' = j.r₁ * j.r₁' :=
          congrArg (fun x : ℕ × ℕ × ℕ => x.2.1) hout'
        rw [← hr₁] at heq
        exact mul_left_cancel₀ (Nat.ne_of_gt (hS i hi).2) heq
      cases i
      cases j
      simp_all
  simpa only [T, card_product] using hcard

private theorem card_Icc_dvd_le (R d : ℕ) (hd : 0 < d) :
    ((Icc 1 R).filter fun n => d ∣ n).card ≤ R / d := by
  have hc : ((Icc 1 R).filter fun n => d ∣ n).card ≤ (Icc 1 (R / d)).card := by
    apply card_le_card_of_injOn (fun n : ℕ => n / d)
    · intro n hn
      change n ∈ (Icc 1 R).filter _ at hn
      rw [mem_filter, mem_Icc] at hn
      change n / d ∈ Icc 1 (R / d)
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) hd,
        Nat.div_le_div_right hn.1.2⟩
    · intro n hn m hm hdiv
      change n ∈ (Icc 1 R).filter _ at hn
      change m ∈ (Icc 1 R).filter _ at hm
      rw [mem_filter] at hn hm
      exact (Nat.div_mul_cancel hn.2).symm.trans
        ((congrArg (fun j : ℕ => j * d) hdiv).trans (Nat.div_mul_cancel hm.2))
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hc

  
theorem sum_gcd_Icc_le (R : ℕ) :
    (∑ u ∈ Icc 1 R, ∑ v ∈ Icc 1 R, (u.gcd v : ℝ)) ≤ (R : ℝ)^2 * (harmonic R : ℝ) := by
  let S := Icc 1 R
  let indicator (d n : ℕ) : ℝ := if d ∣ n then 1 else 0
  have hterm {u v : ℕ} (hu : u ∈ S) :
      (u.gcd v : ℝ) = ∑ d ∈ S, (d.totient : ℝ) * indicator d u * indicator d v := by
    have hu₁ : 0 < u := (mem_Icc.mp hu).1
    have hg : 0 < u.gcd v := Nat.gcd_pos_of_pos_left _ hu₁
    have hsub : (u.gcd v).divisors ⊆ S := by
      intro d hd
      have hdvd := (Nat.mem_divisors.mp hd).1
      refine mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdvd hg, ?_⟩
      exact (Nat.le_of_dvd hg hdvd).trans ((Nat.gcd_le_left _ hu₁).trans (mem_Icc.mp hu).2)
    have hfilter : S.filter (fun d => d ∣ u.gcd v) = (u.gcd v).divisors := by
      ext d
      simp only [mem_filter, Nat.mem_divisors]
      exact ⟨fun hd => ⟨hd.2, hg.ne'⟩, fun hd => ⟨hsub (Nat.mem_divisors.mpr hd), hd.1⟩⟩
    calc
      (u.gcd v : ℝ) = ∑ d ∈ (u.gcd v).divisors, (d.totient : ℝ) := by
        exact_mod_cast (Nat.sum_totient (u.gcd v)).symm
      _ = ∑ d ∈ S, (d.totient : ℝ) * indicator d u * indicator d v := by
        rw [← hfilter, sum_filter]
        apply sum_congr rfl
        intro d _
        by_cases hdu : d ∣ u <;> by_cases hdv : d ∣ v <;>
          simp [indicator, Nat.dvd_gcd_iff, hdu, hdv]
  have hcount {d : ℕ} (hd : d ∈ S) : ∑ u ∈ S, indicator d u ≤ (R : ℝ) / d := by
    have hd₁ : 0 < d := (mem_Icc.mp hd).1
    calc
      ∑ u ∈ S, indicator d u = ((S.filter fun u => d ∣ u).card : ℝ) := by
        calc
          ∑ u ∈ S, indicator d u = ∑ _u ∈ S.filter (fun u => d ∣ u), (1 : ℝ) :=
            (sum_filter _ _).symm
          _ = _ := by simp
      _ ≤ (R / d : ℕ) := by exact_mod_cast card_Icc_dvd_le R d hd₁
      _ ≤ (R : ℝ) / d := Nat.cast_div_le
  change (∑ u ∈ S, ∑ v ∈ S, (u.gcd v : ℝ)) ≤ _
  calc
    (∑ u ∈ S, ∑ v ∈ S, (u.gcd v : ℝ)) =
        ∑ d ∈ S, (d.totient : ℝ) * (∑ u ∈ S, indicator d u)^2 := by
      trans ∑ u ∈ S, ∑ v ∈ S, ∑ d ∈ S, (d.totient : ℝ) * indicator d u * indicator d v
      · exact sum_congr rfl (fun u hu => sum_congr rfl (fun _ _ => hterm hu))
      · calc
          _ = ∑ u ∈ S, ∑ d ∈ S, ∑ v ∈ S, (d.totient : ℝ) * indicator d u * indicator d v :=
            sum_congr rfl (fun _ _ => sum_comm)
          _ = ∑ d ∈ S, ∑ u ∈ S, ∑ v ∈ S, (d.totient : ℝ) * indicator d u * indicator d v := sum_comm
          _ = _ := by
            apply sum_congr rfl
            intro d _
            simp_rw [← mul_sum]
            simp_rw [mul_assoc]
            rw [← mul_sum, ← sum_mul, pow_two]
    _ ≤ ∑ d ∈ S, (R : ℝ)^2 * (d : ℝ)⁻¹ := by
      apply sum_le_sum
      intro d hd
      have hd₀ : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
      have hS₀ : 0 ≤ ∑ u ∈ S, indicator d u := sum_nonneg fun u _ => by
        by_cases hu : d ∣ u <;> simp [indicator, hu]
      calc
        (d.totient : ℝ) * (∑ u ∈ S, indicator d u)^2
            ≤ (d.totient : ℝ) * ((R : ℝ) / d)^2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS₀ (hcount hd) 2) (Nat.cast_nonneg _)
        _ ≤ (d : ℝ) * ((R : ℝ) / d)^2 := mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.totient_le d) (sq_nonneg _)
        _ = (R : ℝ)^2 * (d : ℝ)⁻¹ := by field_simp
    _ = _ := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum, mul_sum]
      simp [S]

  
theorem sum_gcd_Icc_le_log (R : ℕ) :
    (∑ u ∈ Icc 1 R, ∑ v ∈ Icc 1 R, (u.gcd v : ℝ)) ≤
      (R : ℝ)^2 * (1 + Real.log R) :=
  (sum_gcd_Icc_le R).trans (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log R) (sq_nonneg _))

 
 
theorem dispersionFrequencyPairs_card_sum_le (B A A' : ℕ) {c : ℤ}
    (hc : c ≠ 0) (K : Finset ℕ) :
    ∑ k ∈ K, (dispersionFrequencyPairs B A A' (c * (k : ℤ))).card ≤ (2 * B)^2 := by
  let I := (Icc (-(B : ℤ)) B).erase 0
  let P (k : ℕ) := dispersionFrequencyPairs B A A' (c * (k : ℤ))
  have hd : (K : Set ℕ).PairwiseDisjoint P := by
    intro i _ j _ hij
    change Disjoint (P i) (P j)
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have h₁ := (mem_filter.mp hpi).2.2.2
    have h₂ := (mem_filter.mp hpj).2.2.2
    apply hij
    have heq := mul_left_cancel₀ hc (h₁.symm.trans h₂)
    exact_mod_cast heq
  have hp : K.biUnion P ⊆ I ×ˢ I := by
    intro p hp
    obtain ⟨k, _, hk⟩ := mem_biUnion.mp hp
    change p ∈ ((Icc (-(B : ℤ)) B ×ˢ Icc (-(B : ℤ)) B).filter _) at hk
    rw [mem_filter, mem_product] at hk
    exact mem_product.mpr
      ⟨mem_erase.mpr ⟨hk.2.1, hk.1.1⟩, mem_erase.mpr ⟨hk.2.2.1, hk.1.2⟩⟩
  have hI : I.card = 2 * B := by
    have hzero : (0 : ℤ) ∈ Icc (-(B : ℤ)) B := by simp
    rw [Finset.card_erase_of_mem hzero, Int.card_Icc]
    have hlen : (B : ℤ) + 1 - -(B : ℤ) = ((2 * B + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hlen, Int.toNat_natCast, Nat.add_sub_cancel]
  calc
    ∑ k ∈ K, (P k).card = (K.biUnion P).card := (Finset.card_biUnion hd).symm
    _ ≤ (I ×ˢ I).card := card_le_card hp
    _ = (2 * B)^2 := by rw [card_product, hI, pow_two]

 
 
theorem dispersionOutput_norm_sq_sum_le (S : Finset DispersionIndex) (B : ℕ)
    {e : ℕ} (he : 0 < e) (C : ℕ) (sign : ℤ) (w : DispersionIndex → ℤ × ℤ → ℂ)
    (hS : ∀ i ∈ S, 0 < i.f ∧ 0 < i.r₁ ∧ 0 < i.r₁' ∧ 0 < i.r₂ ∧ 0 < i.r₂' ∧ 0 < i.k)
    (hC : ∀ j ∈ S.image (DispersionIndex.output e),
      j.1.divisors.card * (j.2.1.divisors.card * (j.2.2.divisors.card * j.2.2.divisors.card)) ≤ C)
    (hw : ∀ i ∈ S, ∀ p ∈ dispersionFrequencyPairs B (i.r₁ * i.r₂) (i.r₁' * i.r₂')
      (sign * (i.r₂.gcd i.r₂' : ℤ) * i.k), ‖w i p‖ ≤ 1) :
    (∑ j ∈ S.image (DispersionIndex.output e),
      ‖∑ i ∈ S.filter (fun i => i.output e = j),
        ∑ p ∈ dispersionFrequencyPairs B (i.r₁ * i.r₂) (i.r₁' * i.r₂')
          (sign * (i.r₂.gcd i.r₂' : ℤ) * i.k), w i p‖ ^ 2) ≤
      (C : ℝ) * ∑ i ∈ S, ((2 * B / ((i.r₁ * i.r₂) / (i.r₁ * i.r₂).gcd (i.r₁' * i.r₂'))
        + 1 : ℕ) : ℝ) * ((dispersionFrequencyPairs B (i.r₁ * i.r₂) (i.r₁' * i.r₂')
          (sign * (i.r₂.gcd i.r₂' : ℤ) * i.k)).card : ℝ) := by
  let T := S.image (DispersionIndex.output e)
  let A (i : DispersionIndex) := i.r₁ * i.r₂
  let A' (i : DispersionIndex) := i.r₁' * i.r₂'
  let K (i : DispersionIndex) : ℤ := sign * (i.r₂.gcd i.r₂' : ℤ) * i.k
  let P (i : DispersionIndex) : ℝ :=
    ((2 * B / (A i / (A i).gcd (A' i)) + 1 : ℕ) : ℝ) *
      ((dispersionFrequencyPairs B (A i) (A' i) (K i)).card : ℝ)
  let V (j : ℕ × ℕ × ℕ) := S.filter (fun i => i.output e = j)
  change (∑ j ∈ T, ‖∑ i ∈ V j,
    ∑ p ∈ dispersionFrequencyPairs B (A i) (A' i) (K i), w i p‖ ^ 2) ≤
      (C : ℝ) * ∑ i ∈ S, P i
  calc
    _ ≤ ∑ j ∈ T, (C : ℝ) * ∑ i ∈ V j, P i := by
      apply sum_le_sum
      intro j hj
      obtain ⟨i₀, hi₀, hji⟩ := mem_image.mp hj
      have h₀ := hS i₀ hi₀
      have hj₁ : j.1 ≠ 0 := by
        rw [← hji]
        exact (Nat.mul_pos (Nat.mul_pos he h₀.1) h₀.2.2.2.2.2).ne'
      have hj₂ : j.2.1 ≠ 0 := by
        rw [← hji]
        exact (Nat.mul_pos h₀.2.1 h₀.2.2.1).ne'
      have hj₃ : j.2.2 ≠ 0 := by
        rw [← hji]
        exact (Nat.lcm_pos h₀.2.2.2.1 h₀.2.2.2.2.1).ne'
      have hvc : (V j).card ≤ C := by
        refine (dispersionReconstruction_card_le (V j) he j.1 j.2.1 j.2.2 ?_ ?_ hj₁ hj₂ hj₃).trans
          (hC j hj)
        · intro i hi
          have h := hS i (mem_filter.mp hi).1
          exact ⟨h.1, h.2.1⟩
        · intro i hi
          exact (mem_filter.mp hi).2
      refine (dispersionCoefficient_norm_sq_le (V j) B A A' K w ?_ ?_).trans ?_
      · intro i hi
        have h := hS i (mem_filter.mp hi).1
        exact Nat.mul_pos h.2.1 h.2.2.2.1
      · intro i hi
        exact hw i (mem_filter.mp hi).1
      · apply mul_le_mul_of_nonneg_right (by exact_mod_cast hvc)
        exact sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by
      rw [← mul_sum]
      congr 1
      exact sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem _ hi) P

 
 
theorem dispersion_gcd_product_of_coprime {a a' b b' : ℕ}
    (h : (a * a').Coprime (b * b')) :
    (a * b).gcd (a' * b') = a.gcd a' * b.gcd b' := by
  have ha : a.Coprime (b * b') := h.coprime_dvd_left (dvd_mul_right _ _)
  have ha' : a'.Coprime (b * b') := h.coprime_dvd_left (dvd_mul_left _ _)
  have hab : a.Coprime b := ha.coprime_dvd_right (dvd_mul_right _ _)
  have hab' : a.Coprime b' := ha.coprime_dvd_right (dvd_mul_left _ _)
  have ha'b : a'.Coprime b := ha'.coprime_dvd_right (dvd_mul_right _ _)
  have ha'b' : a'.Coprime b' := ha'.coprime_dvd_right (dvd_mul_left _ _)
  rw [ha'b'.gcd_mul, Nat.gcd_comm (a * b) a', Nat.gcd_comm (a * b) b',
    hab.gcd_mul, hab.gcd_mul, ha'b.gcd_eq_one, hab'.symm.gcd_eq_one, mul_one,
    one_mul, Nat.gcd_comm a' a, Nat.gcd_comm b' b]

  
theorem dispersionSpacing_le (B : ℕ) {A A' : ℕ} {L : ℝ} (hL : 0 < L)
    (hA : L ≤ A) :
    ((2 * B / (A / A.gcd A') + 1 : ℕ) : ℝ) ≤ 1 + 2 * B / L * (A.gcd A' : ℝ) := by
  have hA₀ : 0 < A := by exact_mod_cast hL.trans_le hA
  have hg : 0 < A.gcd A' := Nat.gcd_pos_of_pos_left _ hA₀
  have hd : 0 < A / A.gcd A' :=
    Nat.div_pos (Nat.le_of_dvd hA₀ (Nat.gcd_dvd_left _ _)) hg
  have hdR : 0 < ((A / A.gcd A' : ℕ) : ℝ) := by exact_mod_cast hd
  have hAR : 0 < (A : ℝ) := hL.trans_le hA
  have hmul : (A.gcd A' : ℝ) * ((A / A.gcd A' : ℕ) : ℝ) = A := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left A A')
  push_cast
  calc
    _ ≤ ((2 * B : ℕ) : ℝ) / ((A / A.gcd A' : ℕ) : ℝ) + 1 := add_le_add (Nat.cast_div_le (m := 2 * B) (n := A / A.gcd A')) le_rfl
    _ = 1 + 2 * (B : ℝ) / A * (A.gcd A' : ℝ) := by
      push_cast
      field_simp
      rw [← hmul]
      ring
    _ ≤ _ := by
      gcongr

 
 
theorem dispersionFrequencyRow_sum_le (B : ℕ) {A A' : ℕ} {L : ℝ} (hL : 0 < L)
    (hA : L ≤ A) {c : ℤ} (hc : c ≠ 0) (K : Finset ℕ) :
    (∑ k ∈ K, ((2 * B / (A / A.gcd A') + 1 : ℕ) : ℝ) *
      ((dispersionFrequencyPairs B A A' (c * (k : ℤ))).card : ℝ)) ≤
        (2 * (B : ℝ))^2 * (1 + 2 * B / L * (A.gcd A' : ℝ)) := by
  have hsum : (∑ k ∈ K, ((dispersionFrequencyPairs B A A' (c * (k : ℤ))).card : ℝ)) ≤
      (2 * (B : ℝ))^2 := by exact_mod_cast dispersionFrequencyPairs_card_sum_le B A A' hc K
  rw [← mul_sum, mul_comm ((2 * (B : ℝ))^2)]
  exact mul_le_mul (dispersionSpacing_le B hL hA) hsum (sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (by positivity)

 
 
theorem dispersionSpacing_sum_le (S : Finset DispersionIndex) (B F : ℕ) {R : ℕ}
    (hR : 0 < R) {sign : ℤ} (hSign : sign ≠ 0)
    (hf : ∀ i ∈ S, i.f ∈ Icc 1 F)
    (hr₁ : ∀ i ∈ S, i.r₁ ∈ Icc R (2 * R))
    (hr₁' : ∀ i ∈ S, i.r₁' ∈ Icc 1 (2 * R))
    (hr₂ : ∀ i ∈ S, i.r₂ ∈ Icc R (2 * R))
    (hr₂' : ∀ i ∈ S, i.r₂' ∈ Icc 1 (2 * R))
    (hcop : ∀ i ∈ S, (i.r₁ * i.r₁').Coprime (i.r₂ * i.r₂')) :
    (∑ i ∈ S, ((2 * B / ((i.r₁ * i.r₂) / (i.r₁ * i.r₂).gcd (i.r₁' * i.r₂'))
        + 1 : ℕ) : ℝ) * ((dispersionFrequencyPairs B (i.r₁ * i.r₂) (i.r₁' * i.r₂')
          (sign * (i.r₂.gcd i.r₂' : ℤ) * i.k)).card : ℝ)) ≤
      (F : ℝ) * (2 * (B : ℝ))^2 *
        ((2 * (R : ℝ))^4 + (2 * B / (R : ℝ)^2) *
          ((2 * (R : ℝ))^2 * (1 + Real.log ((2 * R : ℕ) : ℝ)))^2) := by
  let Q := Icc 1 (2 * R)
  let U := Q ×ˢ Q
  let T := Icc 1 F ×ˢ U ×ˢ U
  let row (i : DispersionIndex) := (i.f, (i.r₁, i.r₁'), (i.r₂, i.r₂'))
  let g (p : ℕ × ℕ) := (p.1.gcd p.2 : ℝ)
  let V (j : ℕ × (ℕ × ℕ) × (ℕ × ℕ)) := S.filter (fun i => row i = j)
  let P (i : DispersionIndex) : ℝ :=
    ((2 * B / ((i.r₁ * i.r₂) / (i.r₁ * i.r₂).gcd (i.r₁' * i.r₂')) + 1 : ℕ) : ℝ) *
      ((dispersionFrequencyPairs B (i.r₁ * i.r₂) (i.r₁' * i.r₂')
        (sign * (i.r₂.gcd i.r₂' : ℤ) * i.k)).card : ℝ)
  have hTo : ∀ i ∈ S, row i ∈ T := by
    intro i hi
    have hrOne {r : ℕ} (hp : r ∈ Icc R (2 * R)) : r ∈ Q :=
      mem_Icc.mpr ⟨hR.trans_le (mem_Icc.mp hp).1, (mem_Icc.mp hp).2⟩
    exact mem_product.mpr ⟨hf i hi, mem_product.mpr
      ⟨mem_product.mpr ⟨hrOne (hr₁ i hi), hr₁' i hi⟩, mem_product.mpr
        ⟨hrOne (hr₂ i hi), hr₂' i hi⟩⟩⟩
  have hR' : 0 < (R : ℝ)^2 := by positivity
  have hrow (j : ℕ × (ℕ × ℕ) × (ℕ × ℕ)) :
      (∑ i ∈ V j, P i) ≤ (2 * (B : ℝ))^2 * (1 + (2 * B / (R : ℝ)^2) * g j.2.1 * g j.2.2) := by
    by_cases hV : (V j).Nonempty
    · obtain ⟨i₀, hi₀⟩ := hV
      have hj := (mem_filter.mp hi₀).2
      have hS₀ := (mem_filter.mp hi₀).1
      let A := j.2.1.1 * j.2.2.1
      let A' := j.2.1.2 * j.2.2.2
      let c : ℤ := sign * (j.2.2.1.gcd j.2.2.2 : ℤ)
      let W (k : ℕ) : ℝ := ((2 * B / (A / A.gcd A') + 1 : ℕ) : ℝ) *
        ((dispersionFrequencyPairs B A A' (c * (k : ℤ))).card : ℝ)
      have hpinj : Set.InjOn DispersionIndex.k ↑(V j) := by
        intro i hi i' hi' hk
        have heq := (mem_filter.mp hi).2.trans (mem_filter.mp hi').2.symm
        have h₁ := congrArg Prod.fst heq
        have h₂ := congrArg (fun x : ℕ × (ℕ × ℕ) × (ℕ × ℕ) => x.2.1.1) heq
        have h₃ := congrArg (fun x : ℕ × (ℕ × ℕ) × (ℕ × ℕ) => x.2.1.2) heq
        have h₄ := congrArg (fun x : ℕ × (ℕ × ℕ) × (ℕ × ℕ) => x.2.2.1) heq
        have h₅ := congrArg (fun x : ℕ × (ℕ × ℕ) × (ℕ × ℕ) => x.2.2.2) heq
        dsimp [row] at h₁ h₂ h₃ h₄ h₅
        cases i
        cases i'
        simp_all
      have hW : ∑ i ∈ V j, P i = ∑ k ∈ (V j).image DispersionIndex.k, W k := by
        rw [sum_image hpinj]
        apply sum_congr rfl
        intro i hi
        dsimp [W, A, A', c]
        rw [← (mem_filter.mp hi).2]
      have hA : (R : ℝ)^2 ≤ (A : ℝ) := by
        have hnat : R^2 ≤ A := by
          rw [pow_two]
          change R * R ≤ j.2.1.1 * j.2.2.1
          rw [← hj]
          exact Nat.mul_le_mul (mem_Icc.mp (hr₁ i₀ hS₀)).1 (mem_Icc.mp (hr₂ i₀ hS₀)).1
        exact_mod_cast hnat
      have hc : c ≠ 0 := by
        apply mul_ne_zero hSign
        apply Nat.cast_ne_zero.mpr
        rw [← hj]
        exact (Nat.gcd_pos_of_pos_left _ (hR.trans_le (mem_Icc.mp (hr₂ i₀ hS₀)).1)).ne'
      have hsep : (A.gcd A' : ℝ) = g j.2.1 * g j.2.2 := by
        change ((j.2.1.1 * j.2.2.1).gcd (j.2.1.2 * j.2.2.2) : ℝ) = _
        rw [← hj]
        dsimp [row, g]
        exact_mod_cast dispersion_gcd_product_of_coprime (hcop i₀ hS₀)
      rw [hW]
      refine (dispersionFrequencyRow_sum_le B hR' hA hc _).trans_eq ?_
      rw [hsep, mul_assoc (2 * (B : ℝ) / (R : ℝ)^2)]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hV, sum_empty]
      positivity
  have hq : Q.card = 2 * R := by simp [Q, Nat.card_Icc]
  have hsum : ∑ ab ∈ U, g ab ≤
      (2 * (R : ℝ))^2 * (1 + Real.log ((2 * R : ℕ) : ℝ)) := by
    rw [show U = Q ×ˢ Q by rfl, sum_product]
    simpa only [Q, g, Nat.cast_mul, Nat.cast_ofNat] using sum_gcd_Icc_le_log (2 * R)
  have hsum₀ : 0 ≤ ∑ ab ∈ U, g ab := sum_nonneg fun _ _ => Nat.cast_nonneg _
  change (∑ i ∈ S, P i) ≤ _
  calc
    (∑ i ∈ S, P i) = ∑ j ∈ T, ∑ i ∈ V j, P i := (sum_fiberwise_of_maps_to hTo P).symm
    _ ≤ ∑ j ∈ T, (2 * (B : ℝ))^2 * (1 + (2 * B / (R : ℝ)^2) * g j.2.1 * g j.2.2) :=
      sum_le_sum fun j _ => hrow j
    _ = (F : ℝ) * (2 * (B : ℝ))^2 *
        ((2 * (R : ℝ))^4 + (2 * B / (R : ℝ)^2) * (∑ ab ∈ U, g ab)^2) := by
      rw [show T = Icc 1 F ×ˢ U ×ˢ U by rfl, sum_product]
      simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      rw [mul_assoc (F : ℝ)]
      congr 1
      simp_rw [sum_product, ← mul_sum]
      congr 1
      rw [show (∑ x ∈ U, ∑ y ∈ U, (1 + 2 * (B : ℝ) / (R : ℝ)^2 * g x * g y)) =
          (∑ _x ∈ U, ∑ _y ∈ U, (1 : ℝ)) +
            ∑ x ∈ U, ∑ y ∈ U, 2 * (B : ℝ) / (R : ℝ)^2 * g x * g y by
        simp_rw [sum_add_distrib]]
      rw [show (∑ _x ∈ U, ∑ _y ∈ U, (1 : ℝ)) = (2 * (R : ℝ))^4 by
        simp only [sum_const, nsmul_eq_mul, mul_one, U, card_product, hq, Nat.cast_mul,
          Nat.cast_ofNat]
        ring]
      simp_rw [← mul_sum, mul_assoc]
      rw [← mul_sum, ← sum_mul]
      simp only [pow_two]
    _ ≤ _ := by gcongr

 
 
theorem dispersionOutput_norm_sq_sum_le_log (S : Finset DispersionIndex) (B F : ℕ)
    {e R : ℕ} (he : 0 < e) (hR : 0 < R) (C : ℕ) {sign : ℤ} (hSign : sign ≠ 0)
    (w : DispersionIndex → ℤ × ℤ → ℂ)
    (hf : ∀ i ∈ S, i.f ∈ Icc 1 F)
    (hr₁ : ∀ i ∈ S, i.r₁ ∈ Icc R (2 * R))
    (hr₁' : ∀ i ∈ S, i.r₁' ∈ Icc 1 (2 * R))
    (hr₂ : ∀ i ∈ S, i.r₂ ∈ Icc R (2 * R))
    (hr₂' : ∀ i ∈ S, i.r₂' ∈ Icc 1 (2 * R))
    (hk : ∀ i ∈ S, 0 < i.k)
    (hcop : ∀ i ∈ S, (i.r₁ * i.r₁').Coprime (i.r₂ * i.r₂'))
    (hC : ∀ j ∈ S.image (DispersionIndex.output e),
      j.1.divisors.card * (j.2.1.divisors.card * (j.2.2.divisors.card * j.2.2.divisors.card)) ≤ C)
    (hw : ∀ i ∈ S, ∀ p ∈ dispersionFrequencyPairs B (i.r₁ * i.r₂) (i.r₁' * i.r₂')
      (sign * (i.r₂.gcd i.r₂' : ℤ) * i.k), ‖w i p‖ ≤ 1) :
    (∑ j ∈ S.image (DispersionIndex.output e),
      ‖∑ i ∈ S.filter (fun i => i.output e = j),
        ∑ p ∈ dispersionFrequencyPairs B (i.r₁ * i.r₂) (i.r₁' * i.r₂')
          (sign * (i.r₂.gcd i.r₂' : ℤ) * i.k), w i p‖ ^ 2) ≤
      (C : ℝ) * ((F : ℝ) * (2 * (B : ℝ))^2 *
        ((2 * (R : ℝ))^4 + (2 * B / (R : ℝ)^2) *
          ((2 * (R : ℝ))^2 * (1 + Real.log ((2 * R : ℕ) : ℝ)))^2)) := by
  have hS : ∀ i ∈ S, 0 < i.f ∧ 0 < i.r₁ ∧ 0 < i.r₁' ∧ 0 < i.r₂ ∧ 0 < i.r₂' ∧ 0 < i.k := by
    intro i hi
    exact ⟨(mem_Icc.mp (hf i hi)).1, hR.trans_le (mem_Icc.mp (hr₁ i hi)).1,
      (mem_Icc.mp (hr₁' i hi)).1, hR.trans_le (mem_Icc.mp (hr₂ i hi)).1,
      (mem_Icc.mp (hr₂' i hi)).1, hk i hi⟩
  exact (dispersionOutput_norm_sq_sum_le S B he C sign w hS hC hw).trans
    (mul_le_mul_of_nonneg_left
      (dispersionSpacing_sum_le S B F hR hSign hf hr₁ hr₁' hr₂ hr₂' hcop) (Nat.cast_nonneg _))

end Goldbach.Dyadic2k.HighModulus
end

/- Source module DispersionPhase

-/
section
open Finset

namespace Goldbach.Dyadic2k.HighModulus

 
 
noncomputable def dispersionInversePhase (m : ℕ) (a : ℤ) (x : ℕ) : ℂ :=
  if h : m ≠ 0 then
    letI : NeZero m := ⟨h⟩
    ZMod.stdAddChar ((a : ZMod m) * (x : ZMod m)⁻¹)
  else 1

theorem dispersionInversePhase_of_neZero (m : ℕ) [NeZero m] (a : ℤ) (x : ℕ) :
    dispersionInversePhase m a x = ZMod.stdAddChar ((a : ZMod m) * (x : ZMod m)⁻¹) := by
  simp [dispersionInversePhase, NeZero.ne m]

private theorem reduce_combined_inverse {d m x y : ℕ} (hd : d ∣ m)
    (hcop : (x * y).Coprime m) :
    (x : ZMod d)⁻¹ = (y : ZMod d) * ZMod.castHom hd (ZMod d) ((x * y : ℕ) : ZMod m)⁻¹ := by
  have hx : IsUnit (x : ZMod d) := (ZMod.isUnit_iff_coprime x d).2
    ((hcop.coprime_dvd_left (dvd_mul_right x y)).coprime_dvd_right hd)
  have hxy : IsUnit ((x * y : ℕ) : ZMod m) := (ZMod.isUnit_iff_coprime _ _).2 hcop
  have hmul : (x : ZMod d) *
      ((y : ZMod d) * ZMod.castHom hd (ZMod d) ((x * y : ℕ) : ZMod m)⁻¹) = 1 := by
    simpa only [map_mul, map_natCast, map_one, Nat.cast_mul, mul_assoc] using
      congrArg (ZMod.castHom hd (ZMod d))
        (ZMod.mul_inv_of_unit ((x * y : ℕ) : ZMod m) hxy)
  calc
    (x : ZMod d)⁻¹ = (x : ZMod d)⁻¹ * 1 := by simp
    _ = (x : ZMod d)⁻¹ * ((x : ZMod d) *
        ((y : ZMod d) * ZMod.castHom hd (ZMod d) ((x * y : ℕ) : ZMod m)⁻¹)) := by
      rw [hmul]
    _ = _ := by rw [← mul_assoc, ZMod.inv_mul_of_unit _ hx, one_mul]

private theorem stdAddChar_reduce_mul {d m t : ℕ} [NeZero d] [NeZero m]
    (hdt : d * t = m) (hd : d ∣ m) (a : ℤ) (z : ZMod m) :
    ZMod.stdAddChar ((a : ZMod d) * ZMod.castHom hd (ZMod d) z) =
      ZMod.stdAddChar ((a : ZMod m) * (t : ZMod m) * z) := by
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, (j : ZMod m) = z :=
    ⟨(z.val : ℤ), by simp⟩
  rw [map_intCast, ← Int.cast_mul]
  rw [← Int.cast_natCast (R := ZMod m), ← Int.cast_mul, ← Int.cast_mul]
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have ht : t ≠ 0 := by
    intro ht
    exact NeZero.ne m (by simpa [ht] using hdt.symm)
  rw [← hdt]
  push_cast
  field_simp

private theorem lcm_mul_div_gcd {a b : ℕ} (ha : 0 < a) :
    a * (b / a.gcd b) = a.lcm b := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  apply mul_left_cancel₀ (Nat.ne_of_gt hg)
  rw [Nat.gcd_mul_lcm, mul_left_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]

 
 
def dispersionSignedFrequency (r₁ r₁' r₂ r₂' : ℕ) (h h' : ℤ) : ℤ :=
  (h * (r₁' * r₂' : ℕ) - h' * (r₁ * r₂ : ℕ)) / (r₂.gcd r₂' : ℕ)

 
 
theorem dispersionSignedFrequency_mul_gcd {r₁ r₁' r₂ r₂' : ℕ} (h h' : ℤ) :
    dispersionSignedFrequency r₁ r₁' r₂ r₂' h h' * (r₂.gcd r₂' : ℕ) =
      h * (r₁' * r₂' : ℕ) - h' * (r₁ * r₂ : ℕ) := by
  apply Int.ediv_mul_cancel
  have h₁ : ((r₂.gcd r₂' : ℕ) : ℤ) ∣ (r₂ : ℤ) := by exact_mod_cast Nat.gcd_dvd_left r₂ r₂'
  have h₂ : ((r₂.gcd r₂' : ℕ) : ℤ) ∣ (r₂' : ℤ) := by exact_mod_cast Nat.gcd_dvd_right r₂ r₂'
  push_cast
  exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h₂ _) _)
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h₁ _) _)

private theorem dispersionSignedFrequency_eq {r₁ r₁' r₂ r₂' : ℕ}
    (hr₂ : 0 < r₂) (h h' : ℤ) :
    dispersionSignedFrequency r₁ r₁' r₂ r₂' h h' =
      h * (r₁' : ℤ) * ((r₂' / r₂.gcd r₂' : ℕ) : ℤ) -
        h' * (r₁ : ℤ) * ((r₂ / r₂.gcd r₂' : ℕ) : ℤ) := by
  have hg : ((r₂.gcd r₂' : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_left _ hr₂).ne'
  apply mul_right_cancel₀ hg
  have h₁ : ((r₂ / r₂.gcd r₂' : ℕ) : ℤ) * (r₂.gcd r₂' : ℕ) = r₂ := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left r₂ r₂')
  have h₂ : ((r₂' / r₂.gcd r₂' : ℕ) : ℤ) * (r₂.gcd r₂' : ℕ) = r₂' := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right r₂ r₂')
  rw [dispersionSignedFrequency_mul_gcd, sub_mul, mul_assoc (h * (r₁' : ℤ)),
    mul_assoc (h' * (r₁ : ℤ)), h₁, h₂]
  push_cast
  ring

 
 
theorem dispersionInversePhase_merge {n₁ n₂ r₁ r₁' r₂ r₂' : ℕ}
    (hn₁ : 0 < n₁) (hr₂ : 0 < r₂) (hr₂' : 0 < r₂')
    (hcop : (n₂ * (r₁ * r₁')).Coprime (n₁ * r₂.lcm r₂'))
    (a h h' : ℤ) :
    dispersionInversePhase (n₁ * r₂) (a * h) (n₂ * r₁) *
      dispersionInversePhase (n₁ * r₂') (-a * h') (n₂ * r₁') =
        dispersionInversePhase (n₁ * r₂.lcm r₂')
          (a * dispersionSignedFrequency r₁ r₁' r₂ r₂' h h') (n₂ * (r₁ * r₁')) := by
  let m := n₁ * r₂.lcm r₂'
  let z := ((n₂ * (r₁ * r₁') : ℕ) : ZMod m)⁻¹
  have : NeZero (n₁ * r₂.lcm r₂') := ⟨(Nat.mul_pos hn₁ (Nat.lcm_pos hr₂ hr₂')).ne'⟩
  have : NeZero (n₁ * r₂) := ⟨(Nat.mul_pos hn₁ hr₂).ne'⟩
  have : NeZero (n₁ * r₂') := ⟨(Nat.mul_pos hn₁ hr₂').ne'⟩
  have hd : n₁ * r₂ ∣ m := Nat.mul_dvd_mul_left _ (Nat.dvd_lcm_left _ _)
  have hd' : n₁ * r₂' ∣ m := Nat.mul_dvd_mul_left _ (Nat.dvd_lcm_right _ _)
  have hdt : n₁ * r₂ * (r₂' / r₂.gcd r₂') = m := by
    rw [mul_assoc, lcm_mul_div_gcd hr₂]
  have hdt' : n₁ * r₂' * (r₂ / r₂.gcd r₂') = m := by
    rw [mul_assoc, Nat.gcd_comm r₂ r₂', lcm_mul_div_gcd hr₂', Nat.lcm_comm]
  have hc₁ : (n₂ * r₁ * r₁').Coprime m := by simpa [mul_assoc] using hcop
  have hc₂ : (n₂ * r₁' * r₁).Coprime m := by simpa [mul_assoc, mul_comm r₁ r₁'] using hcop
  simp only [dispersionInversePhase_of_neZero]
  rw [reduce_combined_inverse hd hc₁, reduce_combined_inverse hd' hc₂]
  simp only [mul_assoc n₂, mul_comm r₁' r₁]
  change ZMod.stdAddChar (((a * h : ℤ) : ZMod (n₁ * r₂)) *
      ((r₁' : ZMod (n₁ * r₂)) * ZMod.castHom hd _ z)) *
    ZMod.stdAddChar (((-a * h' : ℤ) : ZMod (n₁ * r₂')) *
      ((r₁ : ZMod (n₁ * r₂')) * ZMod.castHom hd' _ z)) =
    ZMod.stdAddChar (((a * dispersionSignedFrequency r₁ r₁' r₂ r₂' h h' : ℤ) : ZMod m) * z)
  rw [← mul_assoc, ← mul_assoc, ← Int.cast_natCast (R := ZMod (n₁ * r₂)) r₁',
    ← Int.cast_natCast (R := ZMod (n₁ * r₂')) r₁, ← Int.cast_mul, ← Int.cast_mul,
    stdAddChar_reduce_mul hdt hd, stdAddChar_reduce_mul hdt' hd', ← AddChar.map_add_eq_mul,
    dispersionSignedFrequency_eq hr₂]
  congr 1
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast]
  ring

 
 
theorem dispersionInversePhase_eq_crossCuspExp (m : ℕ) [NeZero m] (a : ℤ) (x : ℕ) :
    dispersionInversePhase m a x =
      crossCuspExp ((a : ℝ) * (((x : ZMod m)⁻¹).val : ℕ) / m) := by
  rw [dispersionInversePhase_of_neZero]
  let z := (x : ZMod m)⁻¹
  have hz : (z.val : ZMod m) = z := ZMod.natCast_zmod_val z
  change ZMod.stdAddChar ((a : ZMod m) * z) = _
  rw [← hz, ← Int.cast_natCast (R := ZMod m), ← Int.cast_mul, ZMod.stdAddChar_coe, crossCuspExp]
  congr 1
  push_cast
  ring

 
 
theorem dispersionOutput_coprime_iff {e ρ n₁ n₂ r₂ r₂' : ℕ}
    (heσ : e.Coprime (r₂ * r₂')) (hρσ : ρ.Coprime (r₂ * r₂'))
    (he₁ : n₁.Coprime e) :
    (e * (ρ * n₂)).Coprime (n₁ * r₂.lcm r₂') ↔
      n₁.Coprime n₂ ∧ n₁.Coprime ρ ∧ n₂.Coprime (r₂ * r₂') := by
  have hd : r₂.lcm r₂' ∣ r₂ * r₂' := Nat.lcm_dvd
    (dvd_mul_right r₂ r₂') (dvd_mul_left r₂' r₂)
  have h₁ : n₂.Coprime (r₂.lcm r₂') ↔ n₂.Coprime (r₂ * r₂') := by
    refine ⟨fun h => ?_, fun h => h.coprime_dvd_right hd⟩
    exact (h.coprime_dvd_right (Nat.dvd_lcm_left _ _)).mul_right
      (h.coprime_dvd_right (Nat.dvd_lcm_right _ _))
  have he' := heσ.coprime_dvd_right hd
  have hρ' := hρσ.coprime_dvd_right hd
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right, h₁]
  constructor
  · rintro ⟨⟨_, hρ, h₁₂⟩, _, _, h₂⟩
    exact ⟨h₁₂.symm, hρ.symm, h₂⟩
  · rintro ⟨h₁₂, hρ, h₂⟩
    exact ⟨⟨he₁.symm, hρ.symm, h₁₂.symm⟩, he', hρ', h₂⟩

 
 
noncomputable def dispersionOriginalPhase (H : ℤ) (e : ℕ) (i : DispersionIndex)
    (v : ℕ × ℕ) (p : ℤ × ℤ) : ℂ :=
  let a : ℤ := H * e * i.f
  dispersionInversePhase (v.1 * i.r₂) (a * p.1) (v.2 * i.r₁) *
    dispersionInversePhase (v.1 * i.r₂') (-a * p.2) (v.2 * i.r₁')

 
 
noncomputable def dispersionOutputPhase (H sign : ℤ) (j : ℕ × ℕ × ℕ) (v : ℕ × ℕ) : ℂ :=
  dispersionInversePhase (v.1 * j.2.2) (H * sign * j.1) (v.2 * j.2.1)

 
 
theorem dispersionOriginalPhase_eq_output (H sign : ℤ) (e B : ℕ) (i : DispersionIndex)
    (v : ℕ × ℕ) (p : ℤ × ℤ) (hv : 0 < v.1) (hr₂ : 0 < i.r₂) (hr₂' : 0 < i.r₂')
    (hcop : (e * ((i.output e).2.1 * v.2)).Coprime (v.1 * (i.output e).2.2))
    (hp : p ∈ dispersionFrequencyPairs B (i.r₁ * i.r₂) (i.r₁' * i.r₂')
      (sign * (i.r₂.gcd i.r₂' : ℤ) * i.k)) :
    dispersionOriginalPhase H e i v p = dispersionOutputPhase H sign (i.output e) v := by
  have hg : ((i.r₂.gcd i.r₂' : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.gcd_pos_of_pos_left _ hr₂).ne'
  have hEq := (mem_filter.mp hp).2.2.2
  have hfreq : dispersionSignedFrequency i.r₁ i.r₁' i.r₂ i.r₂' p.1 p.2 = sign * i.k := by
    apply mul_right_cancel₀ hg
    rw [dispersionSignedFrequency_mul_gcd]
    have heq :
        p.1 * ((i.r₁' * i.r₂' : ℕ) : ℤ) - p.2 * ((i.r₁ * i.r₂ : ℕ) : ℤ) =
          sign * (i.r₂.gcd i.r₂' : ℤ) * i.k := by
      simpa only [mul_comm p.1, mul_comm p.2] using hEq
    rw [heq]
    ring
  have hcop' : (v.2 * (i.r₁ * i.r₁')).Coprime (v.1 * i.r₂.lcm i.r₂') := by
    simpa only [DispersionIndex.output, mul_comm v.2] using hcop.coprime_mul_left
  unfold dispersionOriginalPhase dispersionOutputPhase
  rw [dispersionInversePhase_merge hv hr₂ hr₂' hcop', hfreq]
  congr 1
  simp only [DispersionIndex.output, Nat.cast_mul]
  ring

 

 
noncomputable def dispersionCollectedCoefficient (S : Finset DispersionIndex) (B e : ℕ)
    (sign : ℤ) (w : DispersionIndex → ℤ × ℤ → ℂ) (j : ℕ × ℕ × ℕ) : ℂ :=
  ∑ i ∈ S.filter (fun i => i.output e = j),
    ∑ p ∈ dispersionFrequencyPairs B (i.r₁ * i.r₂) (i.r₁' * i.r₂')
      (sign * (i.r₂.gcd i.r₂' : ℤ) * i.k), w i p

 

 
theorem dispersionOffDiagonal_group (S : Finset DispersionIndex) (V : Finset (ℕ × ℕ))
    (H sign : ℤ) (B e : ℕ) (w : DispersionIndex → ℤ × ℤ → ℂ)
    (g : (ℕ × ℕ × ℕ) → (ℕ × ℕ) → ℂ)
    (hr : ∀ i ∈ S, 0 < i.r₂ ∧ 0 < i.r₂') (hv : ∀ v ∈ V, 0 < v.1) :
    (∑ i ∈ S,
      ∑ p ∈ dispersionFrequencyPairs B (i.r₁ * i.r₂) (i.r₁' * i.r₂')
        (sign * (i.r₂.gcd i.r₂' : ℤ) * i.k),
        w i p * ∑ v ∈ V.filter
          (fun v => (e * ((i.output e).2.1 * v.2)).Coprime (v.1 * (i.output e).2.2)),
          g (i.output e) v * dispersionOriginalPhase H e i v p) =
      ∑ j ∈ S.image (DispersionIndex.output e),
        dispersionCollectedCoefficient S B e sign w j * ∑ v ∈ V.filter
          (fun v => (e * (j.2.1 * v.2)).Coprime (v.1 * j.2.2)),
          g j v * dispersionOutputPhase H sign j v := by
  let P (i : DispersionIndex) := dispersionFrequencyPairs B (i.r₁ * i.r₂) (i.r₁' * i.r₂')
    (sign * (i.r₂.gcd i.r₂' : ℤ) * i.k)
  let T (j : ℕ × ℕ × ℕ) := V.filter (fun v => (e * (j.2.1 * v.2)).Coprime (v.1 * j.2.2))
  let F (j : ℕ × ℕ × ℕ) := ∑ v ∈ T j, g j v * dispersionOutputPhase H sign j v
  let W (i : DispersionIndex) := ∑ p ∈ P i, w i p
  calc
    _ = ∑ i ∈ S, W i * F (i.output e) := by
      apply sum_congr rfl
      intro i hi
      change (∑ p ∈ P i, w i p * ∑ v ∈ T (i.output e),
        g (i.output e) v * dispersionOriginalPhase H e i v p) = _
      rw [show W i * F (i.output e) = ∑ p ∈ P i, w i p * F (i.output e) from sum_mul ..]
      apply sum_congr rfl
      intro p hp
      congr 1
      apply sum_congr rfl
      intro v hv'
      rw [dispersionOriginalPhase_eq_output H sign e B i v p
        (hv v (mem_filter.mp hv').1) (hr i hi).1 (hr i hi).2 (mem_filter.mp hv').2 hp]
    _ = ∑ j ∈ S.image (DispersionIndex.output e),
        ∑ i ∈ S.filter (fun i => i.output e = j), W i * F (i.output e) :=
      (sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem _ hi) _).symm
    _ = _ := by
      apply sum_congr rfl
      intro j _
      change (∑ i ∈ S.filter (fun i => i.output e = j), W i * F (i.output e)) =
        (∑ i ∈ S.filter (fun i => i.output e = j), W i) * F j
      rw [sum_mul]
      apply sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]

 
 
def dispersionSignedPairs (B r₁ r₁' r₂ r₂' : ℕ) (sign : ℤ) : Finset (ℤ × ℤ) :=
  ((Icc (-(B : ℤ)) B ×ˢ Icc (-(B : ℤ)) B).filter fun p =>
    p.1 ≠ 0 ∧ p.2 ≠ 0).filter fun p =>
      0 < sign * dispersionSignedFrequency r₁ r₁' r₂ r₂' p.1 p.2

private theorem sign_mul_natAbs_iff {sign x : ℤ} {k : ℕ}
    (hsign : sign = 1 ∨ sign = -1) (hk : 0 < k) :
    (0 < sign * x ∧ x.natAbs = k) ↔ x = sign * (k : ℤ) := by
  rcases hsign with h | h
  · rw [h, one_mul, one_mul]
    constructor
    · rintro ⟨hpos, habs⟩
      exact (Int.natAbs_of_nonneg hpos.le).symm.trans (congrArg (fun n : ℕ => (n : ℤ)) habs)
    · rintro rfl
      exact ⟨by exact_mod_cast hk, by simp⟩
  · rw [h, neg_mul, neg_mul, one_mul, one_mul]
    constructor
    · rintro ⟨hpos, habs⟩
      have hc := Int.natAbs_of_nonneg hpos.le
      rw [Int.natAbs_neg, habs] at hc
      omega
    · rintro rfl
      exact ⟨by simpa using (show (0 : ℤ) < k by exact_mod_cast hk), by simp⟩

 
 
theorem dispersionSignedPairs_filter_natAbs_eq {r₁ r₁' r₂ r₂' : ℕ} (hr₂ : 0 < r₂)
    (B : ℕ) {sign : ℤ} (hsign : sign = 1 ∨ sign = -1) {k : ℕ} (hk : 0 < k) :
    (dispersionSignedPairs B r₁ r₁' r₂ r₂' sign).filter
      (fun p => (dispersionSignedFrequency r₁ r₁' r₂ r₂' p.1 p.2).natAbs = k) =
    dispersionFrequencyPairs B (r₁ * r₂) (r₁' * r₂')
      (sign * (r₂.gcd r₂' : ℤ) * k) := by
  ext p
  simp only [dispersionSignedPairs, dispersionFrequencyPairs, mem_filter]
  have hmem : p ∈ (Icc (-(B : ℤ)) B).product (Icc (-(B : ℤ)) B) ↔
      p.1 ∈ Icc (-(B : ℤ)) B ∧ p.2 ∈ Icc (-(B : ℤ)) B := mem_product
  simp only [mem_product, hmem]
  have hfreq :
      dispersionSignedFrequency r₁ r₁' r₂ r₂' p.1 p.2 = sign * (k : ℤ) ↔
        ((r₁' * r₂' : ℕ) : ℤ) * p.1 - ((r₁ * r₂ : ℕ) : ℤ) * p.2 =
          sign * (r₂.gcd r₂' : ℤ) * k := by
    have hg : ((r₂.gcd r₂' : ℕ) : ℤ) ≠ 0 := by
      exact_mod_cast (Nat.gcd_pos_of_pos_left _ hr₂).ne'
    rw [mul_comm _ p.1, mul_comm _ p.2, ← dispersionSignedFrequency_mul_gcd,
      show sign * (r₂.gcd r₂' : ℤ) * k = sign * (k : ℤ) * (r₂.gcd r₂' : ℤ) by ring]
    exact (mul_left_inj' hg).symm
  rw [← hfreq, ← sign_mul_natAbs_iff hsign hk]
  tauto

 
 
theorem sum_dispersionSignedPairs_eq_sum_fibers {r₁ r₁' r₂ r₂' : ℕ} (hr₂ : 0 < r₂)
    (B : ℕ) {sign : ℤ} (hsign : sign = 1 ∨ sign = -1) (w : ℤ × ℤ → ℂ) :
    (∑ p ∈ dispersionSignedPairs B r₁ r₁' r₂ r₂' sign, w p) =
      ∑ k ∈ (dispersionSignedPairs B r₁ r₁' r₂ r₂' sign).image
        (fun p => (dispersionSignedFrequency r₁ r₁' r₂ r₂' p.1 p.2).natAbs),
        ∑ p ∈ dispersionFrequencyPairs B (r₁ * r₂) (r₁' * r₂')
          (sign * (r₂.gcd r₂' : ℤ) * k), w p := by
  let P := dispersionSignedPairs B r₁ r₁' r₂ r₂' sign
  let frequency (p : ℤ × ℤ) := (dispersionSignedFrequency r₁ r₁' r₂ r₂' p.1 p.2).natAbs
  have hTo : ∀ p ∈ P, frequency p ∈ P.image frequency := fun _ hp => mem_image_of_mem _ hp
  rw [← sum_fiberwise_of_maps_to hTo w]
  apply sum_congr rfl
  intro k hk
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
  have hsignp := (mem_filter.mp hp).2
  have hnonzero : dispersionSignedFrequency r₁ r₁' r₂ r₂' p.1 p.2 ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hsignp
    exact (lt_irrefl 0) hsignp
  exact congrArg (fun s : Finset (ℤ × ℤ) => ∑ q ∈ s, w q)
    (dispersionSignedPairs_filter_natAbs_eq hr₂ B hsign (Int.natAbs_pos.mpr hnonzero))

  
structure DispersionModulusRow where
  f : ℕ
  r₁ : ℕ
  r₁' : ℕ
  r₂ : ℕ
  r₂' : ℕ
  deriving DecidableEq

def DispersionModulusRow.index (r : DispersionModulusRow) (k : ℕ) : DispersionIndex :=
  ⟨r.f, r.r₁, r.r₁', r.r₂, r.r₂', k⟩

def DispersionIndex.modulusRow (i : DispersionIndex) : DispersionModulusRow :=
  ⟨i.f, i.r₁, i.r₁', i.r₂, i.r₂'⟩

def DispersionModulusRow.signedPairs (r : DispersionModulusRow) (B : ℕ) (sign : ℤ) :
    Finset (ℤ × ℤ) :=
  dispersionSignedPairs B r.r₁ r.r₁' r.r₂ r.r₂' sign

def DispersionModulusRow.magnitude (r : DispersionModulusRow) (p : ℤ × ℤ) : ℕ :=
  (dispersionSignedFrequency r.r₁ r.r₁' r.r₂ r.r₂' p.1 p.2).natAbs

  
def dispersionIndices (R : Finset DispersionModulusRow) (B : ℕ) (sign : ℤ) :
    Finset DispersionIndex :=
  R.biUnion fun r => ((r.signedPairs B sign).image r.magnitude).image r.index

 
 
theorem sum_dispersionRows_eq_sum_indices (R : Finset DispersionModulusRow) (B : ℕ)
    {sign : ℤ} (hsign : sign = 1 ∨ sign = -1) (hr : ∀ r ∈ R, 0 < r.r₂)
    (w : DispersionIndex → ℤ × ℤ → ℂ) :
    (∑ r ∈ R, ∑ p ∈ r.signedPairs B sign, w (r.index (r.magnitude p)) p) =
      ∑ i ∈ dispersionIndices R B sign,
        ∑ p ∈ dispersionFrequencyPairs B (i.r₁ * i.r₂) (i.r₁' * i.r₂')
          (sign * (i.r₂.gcd i.r₂' : ℤ) * i.k), w i p := by
  let T (r : DispersionModulusRow) := (r.signedPairs B sign).image r.magnitude
  have hdis : (R : Set DispersionModulusRow).PairwiseDisjoint (fun r => (T r).image r.index) := by
    intro r _ s _ hrs
    change Disjoint ((T r).image r.index) ((T s).image s.index)
    rw [Finset.disjoint_left]
    intro i hir his
    obtain ⟨k, _, hk⟩ := mem_image.mp hir
    obtain ⟨l, _, hl⟩ := mem_image.mp his
    exact hrs (congrArg DispersionIndex.modulusRow (hk.trans hl.symm))
  change (∑ r ∈ R, ∑ p ∈ r.signedPairs B sign, w (r.index (r.magnitude p)) p) =
    ∑ i ∈ R.biUnion (fun r => (T r).image r.index),
      ∑ p ∈ dispersionFrequencyPairs B (i.r₁ * i.r₂) (i.r₁' * i.r₂')
        (sign * (i.r₂.gcd i.r₂' : ℤ) * i.k), w i p
  rw [sum_biUnion hdis]
  apply sum_congr rfl
  intro r hrR
  have hinj : Set.InjOn r.index ↑(T r) := by
    intro k _ l _ h
    exact congrArg DispersionIndex.k h
  rw [sum_image hinj]
  refine (sum_dispersionSignedPairs_eq_sum_fibers (hr r hrR) B hsign _).trans ?_
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro p hp
  have hp' : p ∈ (r.signedPairs B sign).filter (fun p => r.magnitude p = k) := by
    have hkpos : 0 < k := by
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hk
      have hqsign := (mem_filter.mp hq).2
      apply Int.natAbs_pos.mpr
      intro hzero
      rw [hzero, mul_zero] at hqsign
      exact (lt_irrefl 0) hqsign
    have hFiber : (r.signedPairs B sign).filter (fun p => r.magnitude p = k) =
        dispersionFrequencyPairs B (r.r₁ * r.r₂) (r.r₁' * r.r₂')
          (sign * (r.r₂.gcd r.r₂' : ℤ) * k) :=
      dispersionSignedPairs_filter_natAbs_eq (r₁ := r.r₁) (r₁' := r.r₁') (r₂' := r.r₂')
        (hr r hrR) B hsign hkpos
    rwa [hFiber]
  rw [(mem_filter.mp hp').2]

 

 
theorem dispersionOffDiagonal_group_from_pairs (R : Finset DispersionModulusRow)
    (V : Finset (ℕ × ℕ)) (H : ℤ) {sign : ℤ} (hsign : sign = 1 ∨ sign = -1) (B e : ℕ)
    (w : DispersionIndex → ℤ × ℤ → ℂ) (g : (ℕ × ℕ × ℕ) → (ℕ × ℕ) → ℂ)
    (hr : ∀ r ∈ R, 0 < r.r₂ ∧ 0 < r.r₂') (hv : ∀ v ∈ V, 0 < v.1) :
    (∑ r ∈ R, ∑ p ∈ r.signedPairs B sign,
      let i := r.index (r.magnitude p)
      w i p * ∑ v ∈ V.filter
        (fun v => (e * ((i.output e).2.1 * v.2)).Coprime (v.1 * (i.output e).2.2)),
        g (i.output e) v * dispersionOriginalPhase H e i v p) =
      ∑ j ∈ (dispersionIndices R B sign).image (DispersionIndex.output e),
        dispersionCollectedCoefficient (dispersionIndices R B sign) B e sign w j *
          ∑ v ∈ V.filter (fun v => (e * (j.2.1 * v.2)).Coprime (v.1 * j.2.2)),
            g j v * dispersionOutputPhase H sign j v := by
  let a (i : DispersionIndex) (p : ℤ × ℤ) := w i p *
    ∑ v ∈ V.filter (fun v => (e * ((i.output e).2.1 * v.2)).Coprime (v.1 * (i.output e).2.2)),
      g (i.output e) v * dispersionOriginalPhase H e i v p
  refine (sum_dispersionRows_eq_sum_indices R B hsign (fun r hrR => (hr r hrR).1) a).trans ?_
  apply dispersionOffDiagonal_group (dispersionIndices R B sign) V H sign B e w g _ hv
  intro i hi
  obtain ⟨r, hrR, hri⟩ := mem_biUnion.mp hi
  obtain ⟨k, _, rfl⟩ := mem_image.mp hri
  exact hr r hrR

end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3DispSpacing

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
theorem r3_disp_spacing (S : Finset DispersionIndex) (B F : ℕ) {R D : ℕ}
    (hR : 0 < R) (hD : 0 < D) {sign : ℤ} (hSign : sign ≠ 0)
    (hf : ∀ i ∈ S, i.f ∈ Icc 1 F)
    (hr₁ : ∀ i ∈ S, i.r₁ ∈ Icc R (2 * R))
    (hr₁' : ∀ i ∈ S, i.r₁' ∈ Icc 1 (2 * R))
    (hr₂ : ∀ i ∈ S, i.r₂ ∈ Icc D (2 * D))
    (hr₂' : ∀ i ∈ S, i.r₂' ∈ Icc 1 (2 * D))
    (hcop : ∀ i ∈ S, (i.r₁ * i.r₁').Coprime (i.r₂ * i.r₂')) :
    (∑ i ∈ S, ((2 * B / ((i.r₁ * i.r₂) / (i.r₁ * i.r₂).gcd (i.r₁' * i.r₂'))
        + 1 : ℕ) : ℝ) * ((dispersionFrequencyPairs B (i.r₁ * i.r₂) (i.r₁' * i.r₂')
          (sign * (i.r₂.gcd i.r₂' : ℤ) * i.k)).card : ℝ)) ≤
      (F : ℝ) * (2 * (B : ℝ))^2 *
        ((2 * (R : ℝ))^2 * (2 * (D : ℝ))^2 + (2 * B / ((R : ℝ) * D)) *
          ((2 * (R : ℝ))^2 * (1 + Real.log ((2 * R : ℕ) : ℝ))) *
          ((2 * (D : ℝ))^2 * (1 + Real.log ((2 * D : ℕ) : ℝ)))) := by
  let Q := Icc 1 (2 * R)
  let U := Q ×ˢ Q
  let Qd := Icc 1 (2 * D)
  let Ud := Qd ×ˢ Qd
  let T := Icc 1 F ×ˢ U ×ˢ Ud
  let row (i : DispersionIndex) := (i.f, (i.r₁, i.r₁'), (i.r₂, i.r₂'))
  let g (p : ℕ × ℕ) := (p.1.gcd p.2 : ℝ)
  let V (j : ℕ × (ℕ × ℕ) × (ℕ × ℕ)) := S.filter (fun i => row i = j)
  let P (i : DispersionIndex) : ℝ :=
    ((2 * B / ((i.r₁ * i.r₂) / (i.r₁ * i.r₂).gcd (i.r₁' * i.r₂')) + 1 : ℕ) : ℝ) *
      ((dispersionFrequencyPairs B (i.r₁ * i.r₂) (i.r₁' * i.r₂')
        (sign * (i.r₂.gcd i.r₂' : ℤ) * i.k)).card : ℝ)
  have hTo : ∀ i ∈ S, row i ∈ T := by
    intro i hi
    have hrOne {r : ℕ} (hp : r ∈ Icc R (2 * R)) : r ∈ Q :=
      mem_Icc.mpr ⟨hR.trans_le (mem_Icc.mp hp).1, (mem_Icc.mp hp).2⟩
    exact mem_product.mpr ⟨hf i hi, mem_product.mpr
      ⟨mem_product.mpr ⟨hrOne (hr₁ i hi), hr₁' i hi⟩, mem_product.mpr
        ⟨mem_Icc.mpr ⟨hD.trans_le (mem_Icc.mp (hr₂ i hi)).1, (mem_Icc.mp (hr₂ i hi)).2⟩, hr₂' i hi⟩⟩⟩
  have hR' : 0 < ((R : ℝ) * D) := by positivity
  have hrow (j : ℕ × (ℕ × ℕ) × (ℕ × ℕ)) :
      (∑ i ∈ V j, P i) ≤ (2 * (B : ℝ))^2 * (1 + (2 * B / ((R : ℝ) * D)) * g j.2.1 * g j.2.2) := by
    by_cases hV : (V j).Nonempty
    · obtain ⟨i₀, hi₀⟩ := hV
      have hj := (mem_filter.mp hi₀).2
      have hS₀ := (mem_filter.mp hi₀).1
      let A := j.2.1.1 * j.2.2.1
      let A' := j.2.1.2 * j.2.2.2
      let c : ℤ := sign * (j.2.2.1.gcd j.2.2.2 : ℤ)
      let W (k : ℕ) : ℝ := ((2 * B / (A / A.gcd A') + 1 : ℕ) : ℝ) *
        ((dispersionFrequencyPairs B A A' (c * (k : ℤ))).card : ℝ)
      have hpinj : Set.InjOn DispersionIndex.k ↑(V j) := by
        intro i hi i' hi' hk
        have heq := (mem_filter.mp hi).2.trans (mem_filter.mp hi').2.symm
        have h₁ := congrArg Prod.fst heq
        have h₂ := congrArg (fun x : ℕ × (ℕ × ℕ) × (ℕ × ℕ) => x.2.1.1) heq
        have h₃ := congrArg (fun x : ℕ × (ℕ × ℕ) × (ℕ × ℕ) => x.2.1.2) heq
        have h₄ := congrArg (fun x : ℕ × (ℕ × ℕ) × (ℕ × ℕ) => x.2.2.1) heq
        have h₅ := congrArg (fun x : ℕ × (ℕ × ℕ) × (ℕ × ℕ) => x.2.2.2) heq
        dsimp [row] at h₁ h₂ h₃ h₄ h₅
        cases i
        cases i'
        simp_all
      have hW : ∑ i ∈ V j, P i = ∑ k ∈ (V j).image DispersionIndex.k, W k := by
        rw [sum_image hpinj]
        apply sum_congr rfl
        intro i hi
        dsimp [W, A, A', c]
        rw [← (mem_filter.mp hi).2]
      have hA : ((R : ℝ) * D) ≤ (A : ℝ) := by
        have hnat : R * D ≤ A := by
          change R * D ≤ j.2.1.1 * j.2.2.1
          rw [← hj]
          exact Nat.mul_le_mul (mem_Icc.mp (hr₁ i₀ hS₀)).1 (mem_Icc.mp (hr₂ i₀ hS₀)).1
        exact_mod_cast hnat
      have hc : c ≠ 0 := by
        apply mul_ne_zero hSign
        apply Nat.cast_ne_zero.mpr
        rw [← hj]
        exact (Nat.gcd_pos_of_pos_left _ (hD.trans_le (mem_Icc.mp (hr₂ i₀ hS₀)).1)).ne'
      have hsep : (A.gcd A' : ℝ) = g j.2.1 * g j.2.2 := by
        change ((j.2.1.1 * j.2.2.1).gcd (j.2.1.2 * j.2.2.2) : ℝ) = _
        rw [← hj]
        dsimp [row, g]
        exact_mod_cast dispersion_gcd_product_of_coprime (hcop i₀ hS₀)
      rw [hW]
      refine (dispersionFrequencyRow_sum_le B hR' hA hc _).trans_eq ?_
      rw [hsep, mul_assoc (2 * (B : ℝ) / ((R : ℝ) * D))]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hV, sum_empty]
      positivity
  have hq : Q.card = 2 * R := by simp [Q, Nat.card_Icc]
  have hsum : ∑ ab ∈ U, g ab ≤
      (2 * (R : ℝ))^2 * (1 + Real.log ((2 * R : ℕ) : ℝ)) := by
    rw [show U = Q ×ˢ Q by rfl, sum_product]
    simpa only [Q, g, Nat.cast_mul, Nat.cast_ofNat] using sum_gcd_Icc_le_log (2 * R)
  have hsum₀ : 0 ≤ ∑ ab ∈ U, g ab := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hqd : Qd.card = 2 * D := by simp [Qd, Nat.card_Icc]
  have hsumd : ∑ ab ∈ Ud, g ab ≤
      (2 * (D : ℝ))^2 * (1 + Real.log ((2 * D : ℕ) : ℝ)) := by
    rw [show Ud = Qd ×ˢ Qd by rfl, sum_product]
    simpa only [Qd, g, Nat.cast_mul, Nat.cast_ofNat] using sum_gcd_Icc_le_log (2 * D)
  have hsumd₀ : 0 ≤ ∑ ab ∈ Ud, g ab := sum_nonneg fun _ _ => Nat.cast_nonneg _
  change (∑ i ∈ S, P i) ≤ _
  calc
    (∑ i ∈ S, P i) = ∑ j ∈ T, ∑ i ∈ V j, P i := (sum_fiberwise_of_maps_to hTo P).symm
    _ ≤ ∑ j ∈ T, (2 * (B : ℝ))^2 * (1 + (2 * B / ((R : ℝ) * D)) * g j.2.1 * g j.2.2) :=
      sum_le_sum fun j _ => hrow j
    _ = (F : ℝ) * (2 * (B : ℝ))^2 *
        ((2 * (R : ℝ))^2 * (2 * (D : ℝ))^2 + (2 * B / ((R : ℝ) * D)) * (∑ ab ∈ U, g ab) * (∑ ab ∈ Ud, g ab)) := by
      rw [show T = Icc 1 F ×ˢ U ×ˢ Ud by rfl, sum_product]
      simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      rw [mul_assoc (F : ℝ)]
      congr 1
      simp_rw [sum_product, ← mul_sum]
      congr 1
      rw [show (∑ x ∈ U, ∑ y ∈ Ud, (1 + 2 * (B : ℝ) / ((R : ℝ) * D) * g x * g y)) =
          (∑ _x ∈ U, ∑ _y ∈ Ud, (1 : ℝ)) +
            ∑ x ∈ U, ∑ y ∈ Ud, 2 * (B : ℝ) / ((R : ℝ) * D) * g x * g y by
        simp_rw [sum_add_distrib]]
      rw [show (∑ _x ∈ U, ∑ _y ∈ Ud, (1 : ℝ)) = (2 * (R : ℝ))^2 * (2 * (D : ℝ))^2 by
        simp only [sum_const, nsmul_eq_mul, mul_one, U, Ud, card_product, hq, hqd, Nat.cast_mul,
          Nat.cast_ofNat]
        ring]
      simp_rw [← mul_sum, mul_assoc]
      rw [← mul_sum, ← sum_mul]
    _ ≤ _ := by
      have h0 := hsum₀.trans hsum
      gcongr

end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3DispSquare

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Finset Complex
open scoped ComplexConjugate

noncomputable section

theorem r3_inversePhase_neg (m : ℕ) (a : ℤ) (x : ℕ) :
    dispersionInversePhase m (-a) x = starRingEnd ℂ (dispersionInversePhase m a x) := by
  by_cases hm : m = 0
  · simp [hm, dispersionInversePhase]
  have : NeZero m := ⟨hm⟩
  rw [dispersionInversePhase_eq_crossCuspExp, dispersionInversePhase_eq_crossCuspExp]
  simp only [crossCuspExp, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal, Int.cast_neg]
  push_cast
  ring

def r3SignedFrequencies (B : ℕ) : Finset ℤ := (Icc (-(B : ℤ)) B).erase 0

 
 
theorem r3_second_exponential_coprime_eq {e n₁ n₂ : ℕ} (r r' : ℕ × ℕ)
    (h₁₂ : n₁.Coprime n₂) (he : n₁.Coprime e)
    (heσ : e.Coprime (r.2 * r'.2)) (hρσ : (r.1 * r'.1).Coprime (r.2 * r'.2)) :
    ((n₁.Coprime r.1 ∧ n₂.Coprime r.2) ∧ (n₁.Coprime r'.1 ∧ n₂.Coprime r'.2)) ↔
      (e * ((r.1 * r'.1) * n₂)).Coprime (n₁ * r.2.lcm r'.2) := by
  rw [dispersionOutput_coprime_iff heσ hρσ he, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
  tauto

 
 
theorem r3_second_exponential_term_mul_conj (H : ℤ) (e f : ℕ)
    (r r' v : ℕ × ℕ) (h h' : ℤ) (a b : ℂ) :
    (a * dispersionInversePhase (v.1 * r.2) (H * e * f * h) (v.2 * r.1)) *
      conj (b * dispersionInversePhase (v.1 * r'.2) (H * e * f * h') (v.2 * r'.1)) =
      (a * conj b) * dispersionOriginalPhase H e (⟨f, r.1, r'.1, r.2, r'.2, 0⟩ : DispersionIndex) v (h, h') := by
  rw [map_mul, ← r3_inversePhase_neg]
  simp only [dispersionOriginalPhase, neg_mul]
  ring

set_option maxHeartbeats 1000000 in
 
 
theorem r3_second_exponential_sq_expand (R : Finset (ℕ × ℕ)) (B e f : ℕ) (H : ℤ)
    (v : ℕ × ℕ) (ξ : ℤ → ℕ × ℕ → ℂ)
    (h₁₂ : v.1.Coprime v.2) (he : v.1.Coprime e)
    (hr : ∀ r ∈ R, 0 < r.2 ∧ e.Coprime r.2)
    (hCross : ∀ r ∈ R, ∀ r' ∈ R, (r.1 * r'.1).Coprime (r.2 * r'.2)) :
    let K (r : ℕ × ℕ) (h : ℤ) :=
      ξ h r * dispersionInversePhase (v.1 * r.2) (H * e * f * h) (v.2 * r.1)
    ((‖∑ r ∈ R.filter (fun r => v.1.Coprime r.1 ∧ v.2.Coprime r.2),
      ∑ h ∈ r3SignedFrequencies B, K r h‖ ^ 2 : ℝ) : ℂ) =
      ∑ r ∈ R, ∑ r' ∈ R, ∑ h ∈ r3SignedFrequencies B, ∑ h' ∈ r3SignedFrequencies B,
        if (e * ((r.1 * r'.1) * v.2)).Coprime (v.1 * r.2.lcm r'.2) then
          (ξ h r * conj (ξ h' r')) *
            dispersionOriginalPhase H e (⟨f, r.1, r'.1, r.2, r'.2, 0⟩ : DispersionIndex) v (h, h')
        else 0 := by
  intro K
  let P (r : ℕ × ℕ) := v.1.Coprime r.1 ∧ v.2.Coprime r.2
  let D := R.filter P
  let T := r3SignedFrequencies B
  let F (r r' : ℕ × ℕ) (h h' : ℤ) :=
    (ξ h r * conj (ξ h' r')) *
      dispersionOriginalPhase H e (⟨f, r.1, r'.1, r.2, r'.2, 0⟩ : DispersionIndex) v (h, h')
  have hEq : (((‖∑ r ∈ D, ∑ h ∈ T, K r h‖ ^ 2 : ℝ) : ℂ)) =
      ∑ r ∈ D, ∑ r' ∈ D, ∑ h ∈ T, ∑ h' ∈ T, F r r' h h' := by
    rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun r' _ => ?_
    rw [map_sum, sum_mul]
    refine sum_congr rfl fun h _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun h' _ => r3_second_exponential_term_mul_conj
      H e f r r' v h h' (ξ h r) (ξ h' r')
  rw [hEq]
  simp only [D, sum_filter]
  refine sum_congr rfl fun r hr₀ => ?_
  by_cases hr₁ : P r
  · rw [ite_eq_left hr₁]
    refine sum_congr rfl fun r' hr₀' => ?_
    have hmask := r3_second_exponential_coprime_eq r r' h₁₂ he
      ((hr r hr₀).2.mul_right (hr r' hr₀').2) (hCross r hr₀ r' hr₀')
    by_cases hr₁' : P r'
    · have hYes : (e * ((r.1 * r'.1) * v.2)).Coprime (v.1 * r.2.lcm r'.2) :=
        hmask.mp ⟨hr₁, hr₁'⟩
      simp only [ite_eq_left hr₁', ite_eq_left hYes, T, F]
    · have hNo : ¬ (e * ((r.1 * r'.1) * v.2)).Coprime (v.1 * r.2.lcm r'.2) :=
        fun h => hr₁' (hmask.mpr h).2
      simp only [hr₁', hNo, ite_false, sum_const_zero]
  · rw [ite_eq_right hr₁]
    symm
    apply sum_eq_zero
    intro r' hr₀'
    have hmask := r3_second_exponential_coprime_eq r r' h₁₂ he
      ((hr r hr₀).2.mul_right (hr r' hr₀').2) (hCross r hr₀ r' hr₀')
    have hNo : ¬ (e * ((r.1 * r'.1) * v.2)).Coprime (v.1 * r.2.lcm r'.2) :=
      fun h => hr₁ (hmask.mpr h).1
    simp only [hNo, ite_false, sum_const_zero]

def r3PhysicalModulusRows (F : Finset ℕ) (R : Finset (ℕ × ℕ)) : Finset DispersionModulusRow :=
  (F ×ˢ (R ×ˢ R)).image (fun a => ⟨a.1, a.2.1.1, a.2.2.1, a.2.1.2, a.2.2.2⟩)

theorem mem_r3PhysicalModulusRows {F : Finset ℕ} {R : Finset (ℕ × ℕ)} {r : DispersionModulusRow} :
    r ∈ r3PhysicalModulusRows F R ↔ r.f ∈ F ∧ (r.r₁, r.r₂) ∈ R ∧ (r.r₁', r.r₂') ∈ R := by
  constructor
  · intro hr
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hr
    exact ⟨(mem_product.mp ha).1, mem_product.mp (mem_product.mp ha).2⟩
  · intro h
    exact mem_image.mpr ⟨(r.f, (r.r₁, r.r₂), (r.r₁', r.r₂')),
      mem_product.mpr ⟨h.1, mem_product.mpr h.2⟩, by cases r; rfl⟩

def r3SecondExponentialSquare (B e : ℕ) (H : ℤ) (F : Finset ℕ) (V : Finset (ℕ × ℕ)) (R : Finset (ℕ × ℕ))
    (ξ : ℤ → ℕ × ℕ → ℂ) (Ψ : ℕ × ℕ → ℝ) : ℝ :=
  ∑ f ∈ F, ∑ p ∈ V.filter (fun p => p.1.Coprime p.2),
    Ψ p * ‖∑ r ∈ R.filter (fun r => p.1.Coprime r.1 ∧ p.2.Coprime r.2),
      ∑ h ∈ r3SignedFrequencies B,
        ξ h r * dispersionInversePhase (p.1 * r.2) (H * e * f * h) (p.2 * r.1)‖ ^ 2

def r3SecondExponentialRowTerm (e : ℕ) (H : ℤ) (V : Finset (ℕ × ℕ))
    (ξ : ℤ → ℕ × ℕ → ℂ) (Ψ : ℕ × ℕ → ℝ) (r : DispersionModulusRow) (h : ℤ × ℤ) : ℂ :=
  (ξ h.1 (r.r₁, r.r₂) * conj (ξ h.2 (r.r₁', r.r₂'))) *
    ∑ p ∈ V.filter (fun p => (e * ((r.r₁ * r.r₁') * p.2)).Coprime
      (p.1 * r.r₂.lcm r.r₂')),
      (Ψ p : ℂ) * dispersionOriginalPhase H e (r.index 0) p h

set_option maxHeartbeats 1500000 in
 
 
theorem r3_second_exponential_square_eq_rows (B e : ℕ) (H : ℤ) (F : Finset ℕ) (V : Finset (ℕ × ℕ))
    (R : Finset (ℕ × ℕ)) (ξ : ℤ → ℕ × ℕ → ℂ) (Ψ : ℕ × ℕ → ℝ)
    (hv : ∀ v ∈ V, v.1.Coprime e)
    (hr : ∀ r ∈ R, 0 < r.2 ∧ e.Coprime r.2)
    (hCross : ∀ r ∈ R, ∀ r' ∈ R, (r.1 * r'.1).Coprime (r.2 * r'.2)) :
    (r3SecondExponentialSquare B e H F V R ξ Ψ : ℂ) =
      ∑ r ∈ r3PhysicalModulusRows F R, ∑ h ∈ r3SignedFrequencies B ×ˢ r3SignedFrequencies B,
        r3SecondExponentialRowTerm e H V ξ Ψ r h := by
  classical
  let S := V.filter (fun p => p.1.Coprime p.2)
  let T := r3SignedFrequencies B
  let row (f : ℕ) (r r' : ℕ × ℕ) : DispersionModulusRow := ⟨f, r.1, r'.1, r.2, r'.2⟩
  let mask (r r' p : ℕ × ℕ) := (e * ((r.1 * r'.1) * p.2)).Coprime (p.1 * r.2.lcm r'.2)
  let G (f : ℕ) (p r r' : ℕ × ℕ) (h h' : ℤ) :=
    if mask r r' p then
      (Ψ p : ℂ) * ((ξ h r * conj (ξ h' r')) * dispersionOriginalPhase H e ((row f r r').index 0) p (h, h'))
    else 0
  have hf (f : ℕ) (p : ℕ × ℕ) (hp : p ∈ S) :
      ((‖∑ r ∈ R.filter (fun r => p.1.Coprime r.1 ∧ p.2.Coprime r.2), ∑ h ∈ T,
          ξ h r * dispersionInversePhase (p.1 * r.2) (H * e * f * h) (p.2 * r.1)‖ ^ 2 : ℝ) : ℂ) =
        ∑ r ∈ R, ∑ r' ∈ R, ∑ h ∈ T, ∑ h' ∈ T,
          if mask r r' p then (ξ h r * conj (ξ h' r')) *
            dispersionOriginalPhase H e ((row f r r').index 0) p (h, h') else 0 := by
    have hp₀ := hv p (mem_filter.mp hp).1
    exact r3_second_exponential_sq_expand R B e f H p ξ (mem_filter.mp hp).2 hp₀ hr hCross
  calc
    _ = ∑ f ∈ F, ∑ p ∈ S, ∑ r ∈ R, ∑ r' ∈ R, ∑ h ∈ T, ∑ h' ∈ T, G f p r r' h h' := by
      unfold r3SecondExponentialSquare
      push_cast
      refine sum_congr rfl fun f _ => sum_congr rfl fun p hp => ?_
      rw [← Complex.ofReal_pow, hf f p hp]
      simp only [mul_sum, mul_ite, mul_zero, G]
    _ = ∑ f ∈ F, ∑ r ∈ R, ∑ r' ∈ R, ∑ h ∈ T, ∑ h' ∈ T, ∑ p ∈ S, G f p r r' h h' := by
      apply sum_congr rfl
      intro f _
      rw [sum_comm (s := S) (t := R)]
      apply sum_congr rfl
      intro r _
      rw [sum_comm (s := S) (t := R)]
      apply sum_congr rfl
      intro r' _
      rw [sum_comm (s := S) (t := T)]
      apply sum_congr rfl
      intro h _
      exact sum_comm (s := S) (t := T)
    _ = _ := by
      let Q (a : ℕ × (ℕ × ℕ) × (ℕ × ℕ)) := row a.1 a.2.1 a.2.2
      have hQ : Function.Injective Q := by
        intro a b h
        have he := congrArg (fun r : DispersionModulusRow => (r.f, (r.r₁, r.r₂), (r.r₁', r.r₂'))) h
        exact he
      change _ = ∑ r ∈ (F ×ˢ (R ×ˢ R)).image Q, _
      rw [sum_image hQ.injOn, sum_product]
      refine sum_congr rfl (fun f _ => ?_)
      rw [sum_product]
      refine sum_congr rfl (fun r _ => sum_congr rfl fun r' _ => ?_)
      rw [sum_product]
      refine sum_congr rfl (fun h _ => sum_congr rfl fun h' _ => ?_)
      have hFilter : S.filter (mask r r') = V.filter (mask r r') := by
        ext p
        simp only [S, mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by
          exact h.2.coprime_mul_left.coprime_mul_left.symm.coprime_mul_right⟩, h.2⟩⟩
      dsimp only [G]
      rw [← sum_filter, hFilter]
      dsimp only [Q, r3SecondExponentialRowTerm, row, mask]
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      ring

 
 
theorem r3_sum_signed_frequency_split (r : DispersionModulusRow) (B : ℕ)
    (f : ℤ × ℤ → ℂ) :
    (∑ h ∈ r3SignedFrequencies B ×ˢ r3SignedFrequencies B, f h) =
      (∑ h ∈ (r3SignedFrequencies B ×ˢ r3SignedFrequencies B).filter
        (fun h => dispersionSignedFrequency r.r₁ r.r₁' r.r₂ r.r₂' h.1 h.2 = 0), f h) +
      (∑ h ∈ r.signedPairs B 1, f h) + (∑ h ∈ r.signedPairs B (-1), f h) := by
  let W := r3SignedFrequencies B ×ˢ r3SignedFrequencies B
  let k (h : ℤ × ℤ) := dispersionSignedFrequency r.r₁ r.r₁' r.r₂ r.r₂' h.1 h.2
  have hF (s : ℤ) : W.filter (fun h => 0 < s * k h) = r.signedPairs B s := by
    ext h
    simp only [W, r3SignedFrequencies, DispersionModulusRow.signedPairs, dispersionSignedPairs, mem_filter,
      mem_product, mem_erase, k]
    tauto
  rw [← hF 1, ← hF (-1)]
  simp only [sum_filter]
  change (∑ h ∈ W, f h) = ((∑ h ∈ W, if k h = 0 then f h else 0) +
    (∑ h ∈ W, if 0 < 1 * k h then f h else 0)) + (∑ h ∈ W, if 0 < -1 * k h then f h else 0)
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro h _
  rcases lt_trichotomy (k h) 0 with hneg | hzero | hpos
  · have h1 : ¬ 0 < 1 * k h := by rw [one_mul]; exact hneg.not_gt
    have h2 : 0 < -1 * k h := by rw [neg_one_mul]; omega
    have h0 : k h ≠ 0 := hneg.ne
    simp only [ite_eq_right h1, ite_eq_left h2, ite_eq_right h0, zero_add]
  · have h1 : ¬ 0 < 1 * k h := by rw [hzero]; norm_num
    have h2 : ¬ 0 < -1 * k h := by rw [hzero]; norm_num
    simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_left hzero, add_zero]
  · have h1 : 0 < 1 * k h := by rwa [one_mul]
    have h2 : ¬ 0 < -1 * k h := by rw [neg_one_mul]; omega
    have h0 : k h ≠ 0 := hpos.ne'
    simp only [ite_eq_left h1, ite_eq_right h2, ite_eq_right h0, zero_add, add_zero]

 
 
def r3J (B : ℕ) (F : Finset ℕ) (P : Finset (ℕ × ℕ)) (s : ℤ) :=
  (dispersionIndices (r3PhysicalModulusRows F P) B s).image (DispersionIndex.output 1)

def r3Weight (ξ : ℤ → ℕ × ℕ → ℂ) (i : DispersionIndex) (h : ℤ × ℤ) :=
  ξ h.1 (i.r₁, i.r₂) * conj (ξ h.2 (i.r₁', i.r₂'))

def r3β (B : ℕ) (F : Finset ℕ) (P : Finset (ℕ × ℕ)) (s : ℤ) (ξ : ℤ → ℕ × ℕ → ℂ) :=
  dispersionCollectedCoefficient (dispersionIndices (r3PhysicalModulusRows F P) B s)
    B 1 s (r3Weight ξ)

def r3Off (B : ℕ) (H : ℤ) (F : Finset ℕ) (V P : Finset (ℕ × ℕ))
    (ξ : ℤ → ℕ × ℕ → ℂ) (Ψ : ℕ × ℕ → ℝ) (s : ℤ) : ℂ :=
  ∑ j ∈ r3J B F P s, r3β B F P s ξ j *
    ∑ v ∈ V.filter (fun v => (j.2.1 * v.2).Coprime (v.1 * j.2.2)),
      (Ψ v : ℂ) * dispersionOutputPhase H s j v

def r3Diag (B : ℕ) (H : ℤ) (F : Finset ℕ) (V P : Finset (ℕ × ℕ))
    (ξ : ℤ → ℕ × ℕ → ℂ) (Ψ : ℕ × ℕ → ℝ) : ℂ :=
  ∑ r ∈ r3PhysicalModulusRows F P,
    ∑ h ∈ (r3SignedFrequencies B ×ˢ r3SignedFrequencies B).filter
        (fun h => dispersionSignedFrequency r.r₁ r.r₁' r.r₂ r.r₂' h.1 h.2 = 0),
      r3SecondExponentialRowTerm 1 H V ξ Ψ r h

 
 
theorem r3_sq_eq (B : ℕ) (H : ℤ) (F : Finset ℕ) (V P : Finset (ℕ × ℕ))
    (ξ : ℤ → ℕ × ℕ → ℂ) (Ψ : ℕ × ℕ → ℝ)
    (hv : ∀ v ∈ V, 0 < v.1) (hr : ∀ r ∈ P, 0 < r.2)
    (hCross : ∀ r ∈ P, ∀ r' ∈ P, (r.1 * r'.1).Coprime (r.2 * r'.2)) :
    (r3SecondExponentialSquare B 1 H F V P ξ Ψ : ℂ) =
      r3Diag B H F V P ξ Ψ + r3Off B H F V P ξ Ψ 1 + r3Off B H F V P ξ Ψ (-1) := by
  let W := r3PhysicalModulusRows F P
  have hR (r : DispersionModulusRow) (hrW : r ∈ W) : 0 < r.r₂ ∧ 0 < r.r₂' :=
    ⟨hr _ (mem_r3PhysicalModulusRows.mp hrW).2.1, hr _ (mem_r3PhysicalModulusRows.mp hrW).2.2⟩
  have hOff (s : ℤ) (hs : s = 1 ∨ s = -1) :
      (∑ r ∈ W, ∑ h ∈ r.signedPairs B s,
        r3SecondExponentialRowTerm 1 H V ξ Ψ r h) = r3Off B H F V P ξ Ψ s := by
    have h := dispersionOffDiagonal_group_from_pairs W V H hs B 1 (r3Weight ξ)
      (fun _ v => (Ψ v : ℂ)) hR hv
    simpa only [r3Off, r3β, r3J, W, r3SecondExponentialRowTerm, r3Weight,
      dispersionOriginalPhase, DispersionModulusRow.index, DispersionIndex.output, one_mul] using h
  rw [r3_second_exponential_square_eq_rows B 1 H F V P ξ Ψ (fun _ _ => Nat.coprime_one_right _)
      (fun r h => ⟨hr _ h, Nat.coprime_one_left _⟩) hCross,
    ← hOff 1 (Or.inl rfl), ← hOff (-1) (Or.inr rfl)]
  unfold r3Diag
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun r _ => r3_sum_signed_frequency_split r B _

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3DispSupport

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus
private theorem int_natAbs_le_of_mem_Icc {B : ℕ} {x : ℤ}
    (hx : x ∈ Icc (-(B : ℤ)) B) : x.natAbs ≤ B := by
  have h := mem_Icc.mp hx
  by_cases hx₀ : 0 ≤ x
  · have hcast : ((x.natAbs : ℕ) : ℤ) ≤ B := by
      rw [Int.natAbs_of_nonneg hx₀]
      exact h.2
    exact_mod_cast hcast
  · have hcast : (((-x).natAbs : ℕ) : ℤ) ≤ B := by
      rw [Int.natAbs_of_nonneg (by omega)]
      omega
    rw [Int.natAbs_neg] at hcast
    exact_mod_cast hcast

 
 
theorem r3_magnitude_le (r : DispersionModulusRow) (B K : ℕ) (sign : ℤ)
    {p : ℤ × ℤ} (hp : p ∈ r.signedPairs B sign) (hr₂ : 0 < r.r₂)
    (h₁ : r.r₁ ≤ 2 * K * r.r₂') (h₂ : r.r₁' ≤ 2 * K * r.r₂) :
    r.magnitude p ≤ 4 * B * K * r.r₂.lcm r.r₂' := by
  have hbox : p ∈ (Icc (-(B : ℤ)) B ×ˢ Icc (-(B : ℤ)) B) := by
    exact (mem_filter.mp (mem_filter.mp hp).1).1
  have hh := int_natAbs_le_of_mem_Icc (mem_product.mp hbox).1
  have hh' := int_natAbs_le_of_mem_Icc (mem_product.mp hbox).2
  let g := r.r₂.gcd r.r₂'
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hr₂
  have hkg : r.magnitude p * g =
      (p.1 * ((r.r₁' * r.r₂' : ℕ) : ℤ) - p.2 * ((r.r₁ * r.r₂ : ℕ) : ℤ)).natAbs := by
    change (dispersionSignedFrequency r.r₁ r.r₁' r.r₂ r.r₂' p.1 p.2).natAbs *
      (r.r₂.gcd r.r₂') = _
    rw [← show ((r.r₂.gcd r.r₂' : ℕ) : ℤ).natAbs = r.r₂.gcd r.r₂' by simp,
      ← Int.natAbs_mul, dispersionSignedFrequency_mul_gcd]
  apply Nat.le_of_mul_le_mul_right (c := g) (hc := hg)
  calc
    r.magnitude p * g = _ := hkg
    _ ≤ B * (r.r₁' * r.r₂') + B * (r.r₁ * r.r₂) := by
      refine (Int.natAbs_sub_le _ _).trans ?_
      simp only [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hh) (Nat.mul_le_mul_right _ hh')
    _ ≤ B * ((2 * K * r.r₂) * r.r₂') + B * ((2 * K * r.r₂') * r.r₂) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₂))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₁))
    _ = (4 * B * K * r.r₂.lcm r.r₂') * g := by
      rw [mul_assoc (4 * B * K), Nat.lcm_mul_gcd]
      ring

 
 
theorem r3_support {F R D K : ℕ} (_hR : 0 < R) (hD : 0 < D) (hK : R ≤ K * D)
    (B : ℕ) (A : Finset ℕ) (P : Finset (ℕ × ℕ)) (sign : ℤ) (hF : A ⊆ Icc 1 F)
    (hP : ∀ r ∈ P, r.1 ∈ Icc R (2 * R) ∧ r.2 ∈ Icc D (2 * D))
    (hX : ∀ r ∈ P, ∀ r' ∈ P, (r.1 * r'.1).Coprime (r.2 * r'.2)) :
    ∀ j ∈ r3J B A P sign, 0 < j.1 ∧ j.1 ≤ 4 * F * B * K * j.2.2 ∧
      j.2.1 ∈ Icc (R ^ 2) (4 * R ^ 2) ∧ j.2.2 ∈ Icc D (4 * D ^ 2) ∧
      j.2.1.Coprime j.2.2 := by
  intro j hj
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
  obtain ⟨r, hr, hir⟩ := mem_biUnion.mp hi
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hir
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
  obtain ⟨hf₀, hr₁, hr₂⟩ := mem_r3PhysicalModulusRows.mp hr
  have hf := hF hf₀
  obtain ⟨h₁, h₂⟩ := hP _ hr₁
  obtain ⟨h₁', h₂'⟩ := hP _ hr₂
  have h₀ : 0 < r.r₂ := hD.trans_le (mem_Icc.mp h₂).1
  have h₀' : 0 < r.r₂' := hD.trans_le (mem_Icc.mp h₂').1
  have hk₀ : 0 < r.magnitude p := by
    have hsign := (mem_filter.mp hp).2
    apply Int.natAbs_pos.mpr
    intro hzero
    rw [hzero, mul_zero] at hsign
    exact (lt_irrefl 0) hsign
  have hcross {x y : ℕ} (hx : x ∈ Icc R (2 * R)) (hy : y ∈ Icc D (2 * D)) :
      x ≤ 2 * K * y := by
    rw [mul_assoc]
    exact (mem_Icc.mp hx).2.trans (Nat.mul_le_mul_left _
      (hK.trans (Nat.mul_le_mul_left _ (mem_Icc.mp hy).1)))
  have hkm := r3_magnitude_le r B K sign hp h₀ (hcross h₁ h₂') (hcross h₁' h₂)
  have hd : r.r₂.lcm r.r₂' ∣ r.r₂ * r.r₂' := Nat.lcm_dvd
    (dvd_mul_right _ _) (dvd_mul_left _ _)
  have hscale (x : ℕ) : (2 * x) * (2 * x) = 4 * x ^ 2 := by ring
  simp only [DispersionModulusRow.index, DispersionIndex.output, one_mul]
  refine ⟨Nat.mul_pos (mem_Icc.mp hf).1 hk₀, ?_, mem_Icc.mpr ⟨?_, ?_⟩,
    mem_Icc.mpr ⟨?_, ?_⟩, (hX _ hr₁ _ hr₂).coprime_dvd_right hd⟩
  · calc
      _ ≤ F * (4 * B * K * r.r₂.lcm r.r₂') := Nat.mul_le_mul (mem_Icc.mp hf).2 hkm
      _ = _ := by ring
  · rw [pow_two]
    exact Nat.mul_le_mul (mem_Icc.mp h₁).1 (mem_Icc.mp h₁').1
  · rw [← hscale]
    exact Nat.mul_le_mul (mem_Icc.mp h₁).2 (mem_Icc.mp h₁').2
  · exact (mem_Icc.mp h₂).1.trans
      (Nat.le_of_dvd (Nat.lcm_pos h₀ h₀') (Nat.dvd_lcm_left _ _))
  · rw [← hscale]
    exact (Nat.le_of_dvd (Nat.mul_pos h₀ h₀') hd).trans
      (Nat.mul_le_mul (mem_Icc.mp h₂).2 (mem_Icc.mp h₂').2)

theorem r3_short_sigma (B : ℕ) (A : Finset ℕ) (P : Finset (ℕ × ℕ)) (sign : ℤ)
    (hP : ∀ r ∈ P, r.2 = 1) :
    ∀ j ∈ r3J B A P sign, j.2.2 = 1 := by
  intro j hj
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
  obtain ⟨r, hr, hir⟩ := mem_biUnion.mp hi
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hir
  obtain ⟨hf, h, h'⟩ := mem_r3PhysicalModulusRows.mp hr
  change r.r₂.lcm r.r₂' = 1
  rw [show r.r₂ = 1 from hP _ h, show r.r₂' = 1 from hP _ h']
  decide

  
def r3Tau (X : ℕ) := (Icc 1 X).sup fun n : ℕ => n.divisors.card

theorem r3Tau_bound {X n : ℕ} (hn : 0 < n) (hx : n ≤ X) : n.divisors.card ≤ r3Tau X :=
  le_sup (f := fun m : ℕ => m.divisors.card) (mem_Icc.mpr ⟨hn, hx⟩)

theorem r3Tau_rpow (X a : ℕ) (ha : 0 < a) :
    (r3Tau X : ℝ) ≤ (a : ℝ) ^ (2 ^ a : ℕ) * (X : ℝ) ^ (1 / (a : ℝ)) := by
  by_cases hp : (Icc 1 X).Nonempty
  · obtain ⟨n, hn, he⟩ := Finset.exists_mem_eq_sup (Icc 1 X) hp (fun m : ℕ => m.divisors.card)
    rw [r3Tau, he]
    refine (card_divisors_le_rpow a n ha (Nat.ne_of_gt (mem_Icc.mp hn).1)).trans ?_
    gcongr
    exact (mem_Icc.mp hn).2
  · rw [r3Tau, not_nonempty_iff_eq_empty.mp hp, Finset.sup_empty]
    change ((0 : ℕ) : ℝ) ≤ _
    positivity

end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3DispEnergy

-/
section
open Finset
open scoped ComplexConjugate
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r3_card_freq (B : ℕ) : (r3SignedFrequencies B).card = 2 * B := by
  have hzero : (0 : ℤ) ∈ Icc (-(B : ℤ)) B := by simp
  rw [r3SignedFrequencies, Finset.card_erase_of_mem hzero, Int.card_Icc]
  omega

theorem r3_index {B : ℕ} {A : Finset ℕ} {P : Finset (ℕ × ℕ)} {s : ℤ} {i : DispersionIndex}
    (hi : i ∈ dispersionIndices (r3PhysicalModulusRows A P) B s) :
    i.f ∈ A ∧ (i.r₁, i.r₂) ∈ P ∧ (i.r₁', i.r₂') ∈ P ∧ 0 < i.k := by
  obtain ⟨r, hr, hi⟩ := mem_biUnion.mp hi
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hi
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
  obtain ⟨hf, h₁, h₂⟩ := mem_r3PhysicalModulusRows.mp hr
  refine ⟨hf, h₁, h₂, Int.natAbs_pos.mpr ?_⟩
  have hp₀ := (mem_filter.mp hp).2
  intro hz
  change 0 < s * dispersionSignedFrequency r.r₁ r.r₁' r.r₂ r.r₂' p.1 p.2 at hp₀
  rw [hz, mul_zero] at hp₀
  exact (lt_irrefl 0) hp₀

theorem r3_norm_weight {B : ℕ} {A : Finset ℕ} {P : Finset (ℕ × ℕ)} {s : ℤ}
    {ξ : ℤ → ℕ × ℕ → ℂ} (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ h r‖ ≤ 1)
    (i : DispersionIndex) (hi : i ∈ dispersionIndices (r3PhysicalModulusRows A P) B s)
    (p : ℤ × ℤ) (hp : p ∈ dispersionFrequencyPairs B (i.r₁ * i.r₂) (i.r₁' * i.r₂')
      (s * (i.r₂.gcd i.r₂' : ℤ) * i.k)) :
    ‖r3Weight ξ i p‖ ≤ 1 := by
  obtain ⟨_, h₁, h₂, _⟩ := r3_index hi
  obtain ⟨ht, ha, hb, _⟩ := mem_filter.mp hp
  obtain ⟨hta, htb⟩ := mem_product.mp ht
  rw [r3Weight, norm_mul, Complex.norm_conj]
  exact (mul_le_mul (hξ _ (mem_erase.mpr ⟨ha, hta⟩) _ h₁)
    (hξ _ (mem_erase.mpr ⟨hb, htb⟩) _ h₂) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

def r3Height (B F R D K : ℕ) := 4 * R^2 + 4 * D^2 + 4 * F * B * K * (4 * D^2)

def r3Energy (B F R D K : ℕ) : ℝ :=
  (r3Tau (r3Height B F R D K) : ℝ)^4 * ((F : ℝ) * (2 * (B : ℝ))^2 *
    ((2 * (R : ℝ))^2 * (2 * (D : ℝ))^2 + (2 * B / ((R : ℝ) * D)) *
      ((2 * (R : ℝ))^2 * (1 + Real.log ((2 * R : ℕ) : ℝ))) *
      ((2 * (D : ℝ))^2 * (1 + Real.log ((2 * D : ℕ) : ℝ)))))

  
theorem r3_energy {F R D K : ℕ} (hR : 0 < R) (hD : 0 < D) (hK : R ≤ K * D)
    (B : ℕ) (A : Finset ℕ) (P : Finset (ℕ × ℕ)) {s : ℤ} (hs : s ≠ 0)
    (hF : A ⊆ Icc 1 F) (hP : ∀ r ∈ P, r.1 ∈ Icc R (2 * R) ∧ r.2 ∈ Icc D (2 * D))
    (hX : ∀ r ∈ P, ∀ r' ∈ P, (r.1 * r'.1).Coprime (r.2 * r'.2))
    (ξ : ℤ → ℕ × ℕ → ℂ) (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ h r‖ ≤ 1) :
    (∑ j ∈ r3J B A P s, ‖r3β B A P s ξ j‖ ^ 2) ≤ r3Energy B F R D K := by
  let S := dispersionIndices (r3PhysicalModulusRows A P) B s
  let X := r3Height B F R D K
  have hC (j : ℕ × ℕ × ℕ) (hj : j ∈ S.image (DispersionIndex.output 1)) :
      j.1.divisors.card * (j.2.1.divisors.card *
        (j.2.2.divisors.card * j.2.2.divisors.card)) ≤ (r3Tau X)^4 := by
    obtain ⟨h₁, h₂, hρ, hσ, _⟩ := r3_support hR hD hK B A P s hF hP hX j hj
    obtain ⟨hρ₀, hρ₁⟩ := mem_Icc.mp hρ
    obtain ⟨hσ₀, hσ₁⟩ := mem_Icc.mp hσ
    have hy := h₂.trans (Nat.mul_le_mul_left _ hσ₁)
    have hty := r3Tau_bound (X := X) h₁ (by unfold X r3Height; omega)
    have htρ := r3Tau_bound (X := X) ((pow_pos hR 2).trans_le hρ₀) (by unfold X r3Height; omega)
    have htσ := r3Tau_bound (X := X) (hD.trans_le hσ₀) (by unfold X r3Height; omega)
    exact (Nat.mul_le_mul hty (Nat.mul_le_mul htρ (Nat.mul_le_mul htσ htσ))).trans_eq (by ring)
  have hA (i : DispersionIndex) (hi : i ∈ S) := hP _ (r3_index hi).2.1
  have hA' (i : DispersionIndex) (hi : i ∈ S) := hP _ (r3_index hi).2.2.1
  have hf (i : DispersionIndex) (hi : i ∈ S) := hF (r3_index hi).1
  have hpos (i : DispersionIndex) (hi : i ∈ S) :
      0 < i.f ∧ 0 < i.r₁ ∧ 0 < i.r₁' ∧ 0 < i.r₂ ∧ 0 < i.r₂' ∧ 0 < i.k :=
    ⟨(mem_Icc.mp (hf i hi)).1, hR.trans_le (mem_Icc.mp (hA i hi).1).1,
      hR.trans_le (mem_Icc.mp (hA' i hi).1).1, hD.trans_le (mem_Icc.mp (hA i hi).2).1,
      hD.trans_le (mem_Icc.mp (hA' i hi).2).1, (r3_index hi).2.2.2⟩
  refine (dispersionOutput_norm_sq_sum_le S B (by decide : 0 < 1) ((r3Tau X)^4) s
    (r3Weight ξ) hpos hC (r3_norm_weight hξ)).trans ?_
  rw [Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left (r3_disp_spacing S B F hR hD hs hf
    (fun i hi => (hA i hi).1)
    (fun i hi => mem_Icc.mpr ⟨(hpos i hi).2.2.1, (mem_Icc.mp (hA' i hi).1).2⟩)
    (fun i hi => (hA i hi).2)
    (fun i hi => mem_Icc.mpr ⟨(hpos i hi).2.2.2.2.1, (mem_Icc.mp (hA' i hi).2).2⟩)
    (fun i hi => hX _ (r3_index hi).2.1 _ (r3_index hi).2.2.1)) (by positivity)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module ABLComplementaryDivisor

-/
section
namespace Goldbach.Dyadic2k.HighModulus

 
 
theorem abl_complementary_divisor_congruence {a ℓ r₁ r₂ n₁ n₂ x Δ : ℤ}
    (hℓ : ℓ ≠ 0) (hn₁ : n₁ ≠ 0) (hΔ : n₁ - n₂ = ℓ * Δ) (hC : IsCoprime n₁ n₂) :
    (∃ m : ℤ, m * n₁ = a + ℓ * r₁ * x ∧ ℓ * r₂ ∣ m * n₂ - a) ↔
      n₁ * r₂ ∣ r₁ * n₂ * x - a * Δ := by
  have hIdentity (m : ℤ) (hm : m * n₁ = a + ℓ * r₁ * x) :
      n₁ * (m * n₂ - a) = ℓ * (r₁ * n₂ * x - a * Δ) := by
    linear_combination n₂ * hm - a * hΔ
  constructor
  · rintro ⟨m, hm, c, hc⟩
    refine ⟨c, mul_left_cancel₀ hℓ ?_⟩
    calc
      _ = n₁ * (m * n₂ - a) := (hIdentity m hm).symm
      _ = _ := by rw [hc]; ring
  · rintro ⟨c, hc⟩
    let Y := a + ℓ * r₁ * x
    have h₀ : n₂ * Y = n₁ * (a + ℓ * r₂ * c) := by
      dsimp only [Y]
      linear_combination ℓ * hc - a * hΔ
    have hY : n₁ ∣ Y := by
      obtain ⟨u, v, huv⟩ := hC
      refine ⟨u * Y + v * (a + ℓ * r₂ * c), ?_⟩
      linear_combination -(Y * huv) + v * h₀
    obtain ⟨m, hm⟩ := hY
    have hm' : m * n₁ = a + ℓ * r₁ * x := by rw [mul_comm]; exact hm.symm
    refine ⟨m, hm', ⟨c, mul_left_cancel₀ hn₁ ?_⟩⟩
    calc
      _ = ℓ * (r₁ * n₂ * x - a * Δ) := hIdentity m hm'
      _ = _ := by rw [hc]; ring

theorem abl_complementary_divisor_phase_argument {a ℓ r₁ r₂ n₁ x m : ℝ}
    (hℓ : ℓ ≠ 0) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hn₁ : n₁ ≠ 0)
    (hx : m * n₁ = a + ℓ * r₁ * x) :
    m / (ℓ * r₁ * r₂) = x / (n₁ * r₂) + a / (ℓ * r₁ * r₂ * n₁) := by
  field_simp
  linear_combination hx

end Goldbach.Dyadic2k.HighModulus
end

/- Source module ABLComplementaryDivisorPhase

-/
section
namespace Goldbach.Dyadic2k.HighModulus

 
 
theorem abl_complementary_divisor_phase
    {a ℓ x m Δ : ℤ} {r₁ r₂ n₁ n₂ : ℕ} (hℓ : ℓ ≠ 0)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hn₁ : 0 < n₁)
    (hΔ : (n₁ : ℤ) - n₂ = ℓ * Δ) (hn : n₁.Coprime n₂)
    (hUnit : (r₁ * n₂).Coprime (n₁ * r₂))
    (hm : m * n₁ = a + ℓ * r₁ * x) (hResidue : ℓ * r₂ ∣ m * n₂ - a) (h : ℤ) :
    crossCuspExp ((h : ℝ) * m / ((ℓ : ℝ) * r₁ * r₂)) =
      dispersionInversePhase (n₁ * r₂) (a * Δ * h) (r₁ * n₂) *
        crossCuspExp ((a : ℝ) * h / ((ℓ : ℝ) * r₁ * r₂ * n₁)) := by
  let N := n₁ * r₂
  let u := r₁ * n₂
  have hN : 0 < N := Nat.mul_pos hn₁ hr₂
  letI : NeZero N := ⟨hN.ne'⟩
  have hC : IsCoprime (n₁ : ℤ) (n₂ : ℤ) := by exact_mod_cast hn
  have hD := (abl_complementary_divisor_congruence hℓ (by exact_mod_cast hn₁.ne') hΔ hC).mp
    ⟨m, hm, hResidue⟩
  have hD' : ((N : ℕ) : ℤ) ∣ (u : ℤ) * x - a * Δ := by
    simpa only [N, u, Nat.cast_mul] using hD
  have hU : IsUnit (u : ZMod N) := (ZMod.isUnit_iff_coprime u N).mpr hUnit
  have hMod : (u : ZMod N) * (x : ZMod N) = ((a * Δ : ℤ) : ZMod N) := by
    apply sub_eq_zero.mp
    have h₀ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((u : ℤ) * x - a * Δ) N).mpr hD'
    simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast] using h₀
  have hX : (x : ZMod N) = ((a * Δ : ℤ) : ZMod N) * (u : ZMod N)⁻¹ := by
    calc
      _ = ((u : ZMod N)⁻¹ * (u : ZMod N)) * (x : ZMod N) := by rw [ZMod.inv_mul_of_unit _ hU, one_mul]
      _ = _ := by rw [mul_assoc, hMod, mul_comm]
  have hPhase : crossCuspExp ((h : ℝ) * x / N) = dispersionInversePhase N (a * Δ * h) u := by
    have hEq : (((h * x : ℤ) : ZMod N)) = ((a * Δ * h : ℤ) : ZMod N) * (u : ZMod N)⁻¹ := by
      simp only [Int.cast_mul, hX]
      ring
    rw [dispersionInversePhase_of_neZero, ← hEq, ZMod.stdAddChar_coe]
    unfold crossCuspExp
    congr 1
    push_cast
    ring
  have hReal := abl_complementary_divisor_phase_argument
    (show (ℓ : ℝ) ≠ 0 by exact_mod_cast hℓ) (show (r₁ : ℝ) ≠ 0 by exact_mod_cast hr₁.ne')
    (show (r₂ : ℝ) ≠ 0 by exact_mod_cast hr₂.ne') (show (n₁ : ℝ) ≠ 0 by exact_mod_cast hn₁.ne')
    (show (m : ℝ) * n₁ = a + (ℓ : ℝ) * r₁ * x by exact_mod_cast hm)
  have hSplit : (h : ℝ) * m / ((ℓ : ℝ) * r₁ * r₂) =
      (h : ℝ) * x / N + (a : ℝ) * h / ((ℓ : ℝ) * r₁ * r₂ * n₁) := by
    calc
      _ = (h : ℝ) * ((m : ℝ) / ((ℓ : ℝ) * r₁ * r₂)) := by ring
      _ = _ := by rw [hReal]; simp only [N, Nat.cast_mul]; ring
  rw [hSplit, ← hPhase]
  simp only [crossCuspExp, ← Complex.exp_add, Complex.ofReal_add]
  congr 1
  ring

end Goldbach.Dyadic2k.HighModulus
end

/- Source module ABLJointProgression

-/
section
namespace Goldbach.Dyadic2k.HighModulus

 
 
theorem exists_abl_joint_progression
    {a ℓ Δ : ℤ} {r₁ r₂ n₁ n₂ : ℕ} (hℓ : ℓ ≠ 0)
    (hr₂ : 0 < r₂) (hn₁ : 0 < n₁)
    (hΔ : (n₁ : ℤ) - n₂ = ℓ * Δ) (hn : n₁.Coprime n₂)
    (hUnit : (r₁ * n₂).Coprime (n₁ * r₂)) (hR : r₁.Coprime r₂)
    (hC₁ : IsCoprime (ℓ * r₁) (n₁ : ℤ)) (hC₂ : IsCoprime (ℓ * r₂) (n₂ : ℤ)) :
    ∃ μ x : ℤ, μ * n₁ = a + ℓ * r₁ * x ∧ ℓ * r₂ ∣ μ * n₂ - a ∧
      ∀ m : ℤ, (ℓ * r₁ ∣ m * n₁ - a) ∧ (ℓ * r₂ ∣ m * n₂ - a) ↔ ℓ * r₁ * r₂ ∣ m - μ := by
  let N := n₁ * r₂
  let u := r₁ * n₂
  let _ : NeZero N := ⟨(Nat.mul_pos hn₁ hr₂).ne'⟩
  let z : ZMod N := ((a * Δ : ℤ) : ZMod N) * (u : ZMod N)⁻¹
  let x : ℤ := z.val
  have hC : IsCoprime (n₁ : ℤ) (n₂ : ℤ) := by exact_mod_cast hn
  have hU : IsUnit (u : ZMod N) := (ZMod.isUnit_iff_coprime u N).mpr hUnit
  have hD : (N : ℤ) ∣ (u : ℤ) * x - a * Δ := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, x, ZMod.natCast_zmod_val]
    change (u : ZMod N) * z - (a : ZMod N) * (Δ : ZMod N) = 0
    dsimp only [z]
    rw [Int.cast_mul, mul_left_comm, ZMod.mul_inv_of_unit _ hU, mul_one, sub_self]
  have hD' : (n₁ : ℤ) * r₂ ∣ (r₁ : ℤ) * n₂ * x - a * Δ := by
    simpa only [N, u, Nat.cast_mul] using hD
  obtain ⟨μ, hμ₁, hμ₂⟩ := (abl_complementary_divisor_congruence hℓ (by exact_mod_cast hn₁.ne') hΔ hC).mpr hD'
  have hμ₁' : ℓ * r₁ ∣ μ * n₁ - a := ⟨x, by linarith only [hμ₁]⟩
  have hCancel {d n y : ℤ} (hcop : IsCoprime d n) (hy : d ∣ y * n) : d ∣ y := by
    obtain ⟨w, hw⟩ := hy
    obtain ⟨u, v, hu⟩ := hcop
    exact ⟨u * y + v * w, by linear_combination -y * hu + v * hw⟩
  refine ⟨μ, x, hμ₁, hμ₂, ?_⟩
  intro v
  constructor
  · rintro ⟨hv₁, hv₂⟩
    have hd₁ : ℓ * r₁ ∣ v - μ := hCancel hC₁ (by convert dvd_sub hv₁ hμ₁' using 1 <;> ring)
    have hd₂ : ℓ * r₂ ∣ v - μ := hCancel hC₂ (by convert dvd_sub hv₂ hμ₂ using 1 <;> ring)
    obtain ⟨t, ht⟩ := dvd_trans (dvd_mul_right ℓ (r₁ : ℤ)) hd₁
    have hFactor (r : ℕ) (hr : ℓ * r ∣ v - μ) : (r : ℤ) ∣ t := by
      obtain ⟨j, hj⟩ := hr
      exact ⟨j, mul_left_cancel₀ hℓ (by rw [mul_assoc] at hj; exact ht.symm.trans hj)⟩
    obtain ⟨j₁, hj₁⟩ := hFactor _ hd₁
    obtain ⟨j₂, hj₂⟩ := hFactor _ hd₂
    have hR' : IsCoprime (r₁ : ℤ) (r₂ : ℤ) := by exact_mod_cast hR
    obtain ⟨u, w, hu⟩ := hR'
    refine ⟨u * j₂ + w * j₁, ?_⟩
    rw [ht]
    linear_combination -ℓ * t * hu + ℓ * u * r₁ * hj₂ + ℓ * w * r₂ * hj₁
  · intro hv
    have hd₁ : ℓ * r₁ ∣ v - μ := dvd_trans (dvd_mul_right _ _) hv
    have hd₂ : ℓ * r₂ ∣ v - μ := dvd_trans ⟨r₁, by ring⟩ hv
    exact ⟨by convert dvd_add (dvd_mul_of_dvd_left hd₁ (n₁ : ℤ)) hμ₁' using 1 <;> ring,
      by convert dvd_add (dvd_mul_of_dvd_left hd₂ (n₂ : ℤ)) hμ₂ using 1 <;> ring⟩

end Goldbach.Dyadic2k.HighModulus
end

/- Source module HBWideCRT

-/
section
open Finset
namespace Goldbach.Dyadic2k.HighModulus

 

 
theorem hbWide_joint_phase {ℓ e r₁ r₂ n₁ n₂ : ℕ} {f : ℤ} (H : ℤ)
    (hℓ : 0 < ℓ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hn₁ : 0 < n₁)
    (hd : (n₁ : ℤ) - n₂ = (ℓ : ℤ) * (e * f))
    (hn : n₁.Coprime n₂) (hr : r₁.Coprime r₂)
    (h₁ : (ℓ * r₁).Coprime n₁) (h₂ : (ℓ * r₂).Coprime n₂) :
    ∃ μ : ℤ, (∀ v : ℤ, ((ℓ : ℤ) * r₁ ∣ v * n₁ - H) ∧ ((ℓ : ℤ) * r₂ ∣ v * n₂ - H) ↔
      (ℓ : ℤ) * r₁ * r₂ ∣ v - μ) ∧
      ∀ v : ℤ, (ℓ : ℤ) * r₁ * r₂ ∣ v - μ → ∀ h : ℤ,
        crossCuspExp ((h : ℝ) * v / ((ℓ : ℝ) * r₁ * r₂)) =
          dispersionInversePhase (n₁ * r₂) (H * h * e * f) (n₂ * r₁) *
          crossCuspExp ((H : ℝ) * h / ((ℓ : ℝ) * r₁ * r₂ * n₁)) := by
  have hU : (r₁ * n₂).Coprime (n₁ * r₂) :=
    ((Nat.coprime_mul_iff_left.mp h₁).2.mul_right hr).mul_left
      (hn.symm.mul_right (Nat.coprime_mul_iff_left.mp h₂).2.symm)
  have hℓ' : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ.ne'
  obtain ⟨μ, _, _, _, hμ⟩ := exists_abl_joint_progression (a := H) hℓ' hr₂ hn₁ hd hn hU hr
    (by exact_mod_cast h₁) (by exact_mod_cast h₂)
  refine ⟨μ, hμ, ?_⟩
  intro v hv h
  obtain ⟨⟨x, hx⟩, hv₂⟩ := (hμ v).mpr hv
  have hx' : v * n₁ = H + (ℓ : ℤ) * r₁ * x := by linarith only [hx]
  simpa only [Int.cast_natCast, Nat.mul_comm r₁ n₂,
    show H * ((e : ℤ) * f) * h = H * h * e * f by ring] using
    abl_complementary_divisor_phase hℓ' hr₁ hr₂ hn₁ hd hn hU hx' hv₂ h

private theorem hbWide_stdAddChar_intCast (q : ℕ) [NeZero q] (n : ℤ) :
    ZMod.stdAddChar (n : ZMod q) = crossCuspExp ((n : ℝ) / q) := by
  rw [ZMod.stdAddChar_coe, crossCuspExp]
  push_cast
  congr 1
  ring

private theorem hbWide_addChar_crt {A Q : ℕ} [NeZero A] [NeZero Q] [NeZero (A * Q)]
    {u v : ℤ} (hbez : u * (Q : ℤ) + v * (A : ℤ) = 1) (n : ℤ) :
    ZMod.stdAddChar (n : ZMod (A * Q)) =
      ZMod.stdAddChar ((u * n : ℤ) : ZMod A) * ZMod.stdAddChar ((v * n : ℤ) : ZMod Q) := by
  have hA : (A : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne A
  have hQ : (Q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  have hbez' : (u : ℝ) * Q + (v : ℝ) * A = 1 := by exact_mod_cast hbez
  have h : (n : ℝ) / ((A * Q : ℕ) : ℝ) =
      ((u * n : ℤ) : ℝ) / A + ((v * n : ℤ) : ℝ) / Q := by
    push_cast
    field_simp
    linear_combination -(n : ℝ) * hbez'
  rw [hbWide_stdAddChar_intCast, hbWide_stdAddChar_intCast, hbWide_stdAddChar_intCast, h]
  unfold crossCuspExp
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem hbWide_crt {e Q : ℕ} [NeZero e] [NeZero Q] [NeZero (e * Q)]
    (he : e.Coprime Q) {u v : ℤ} (hbez : u * (Q : ℤ) + v * (e : ℤ) = 1)
    (z : ZMod (e * Q)) :
    ZMod.stdAddChar z =
      ZMod.stdAddChar ((u : ZMod e) * ((ZMod.chineseRemainder he) z).1) *
      ZMod.stdAddChar ((v : ZMod Q) * ((ZMod.chineseRemainder he) z).2) := by
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, (j : ZMod (e * Q)) = z := ⟨(z.val : ℤ), by simp⟩
  rw [hbWide_addChar_crt hbez j, map_intCast (ZMod.chineseRemainder he)]
  simp only [Int.cast_mul, Prod.fst_intCast, Prod.snd_intCast]

  
noncomputable def hbWideFiber {e Q : ℕ} [NeZero e] [NeZero Q] [NeZero (e * Q)]
    (he : e.Coprime Q) (c : ℕ) : Finset (ZMod (e * Q)) := by
  classical
  exact univ.filter fun b => ((ZMod.chineseRemainder he) b).1 = c ∧
    IsUnit ((ZMod.chineseRemainder he) b).2

theorem hbWide_fiber_sum {e Q : ℕ} [NeZero e] [NeZero Q] [NeZero (e * Q)]
    (he : e.Coprime Q) (c : ℕ) (F : ZMod (e * Q) → ℂ) :
    ∑ b ∈ hbWideFiber he c, F b =
      ∑ x : (ZMod Q)ˣ, F ((ZMod.chineseRemainder he).symm (c, (x : ZMod Q))) := by
  classical
  let E := ZMod.chineseRemainder he
  symm
  refine sum_bij (fun x _ => E.symm (c, (x : ZMod Q))) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x _
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [show ZMod.chineseRemainder he = E from rfl, E.apply_symm_apply]
    exact ⟨rfl, x.isUnit⟩
  · intro x _ y _ h
    exact Units.ext (congrArg Prod.snd (E.symm.injective h))
  · intro b hb
    obtain ⟨hc, x, hx⟩ := (mem_filter.mp hb).2
    refine ⟨x, mem_univ _, ?_⟩
    apply E.injective
    rw [E.apply_symm_apply]
    exact Prod.ext hc.symm hx

 
 
theorem hbWide_complete {e Q σ c ρ : ℕ} [NeZero e] [NeZero Q] [NeZero (e * Q)]
    (he : e.Coprime Q) (hQ : Q = σ * c) (hρ : ρ.Coprime Q) (j H y : ℤ) :
    ∑ b ∈ hbWideFiber he c,
      ZMod.stdAddChar ((j : ZMod (e * Q)) * b) *
      ZMod.stdAddChar (((H * e * y : ℤ) : ZMod Q) *
        ((ρ : ZMod Q) * ((ZMod.chineseRemainder he) b).2)⁻¹) =
    ZMod.stdAddChar ((j : ZMod e) * (σ : ZMod e)⁻¹) *
      kloostermanSum Q (j : ZMod Q) (((H * y : ℤ) : ZMod Q) * (ρ : ZMod Q)⁻¹) := by
  obtain ⟨u, v, hbez⟩ : IsCoprime (Q : ℤ) (e : ℤ) := by exact_mod_cast he.symm
  have hu : (u : ZMod e) * (Q : ZMod e) = 1 := by
    simpa using congrArg (fun z : ℤ => (z : ZMod e)) hbez
  have hv : (e : ZMod Q) * (v : ZMod Q) = 1 := by
    rw [mul_comm]
    simpa using congrArg (fun z : ℤ => (z : ZMod Q)) hbez
  have hσ : (σ : ZMod e)⁻¹ = (u : ZMod e) * (c : ZMod e) := by
    apply ZMod.inv_eq_of_mul_eq_one
    rw [hQ, Nat.cast_mul] at hu
    rw [mul_left_comm, hu]
  let B := ((H * y : ℤ) : ZMod Q) * (ρ : ZMod Q)⁻¹
  have hK : kloostermanSum Q (v * (j : ZMod Q)) ((e : ZMod Q) * B) =
      kloostermanSum Q (j : ZMod Q) B := by
    have ht := kloostermanSum_transfer_unit Q (v * (j : ZMod Q)) B (ZMod.unitOfCoprime e he)
    rw [ZMod.coe_unitOfCoprime, ← mul_assoc (e : ZMod Q) (v : ZMod Q) (j : ZMod Q), hv, one_mul] at ht
    exact ht
  change _ = _ * kloostermanSum Q (j : ZMod Q) B
  rw [hbWide_fiber_sum, ← hK, kloostermanSum, mul_sum]
  apply sum_congr rfl
  intro x _
  have hi : ((ρ : ZMod Q) * (x : ZMod Q))⁻¹ = (ρ : ZMod Q)⁻¹ * (↑x⁻¹ : ZMod Q) := by
    apply ZMod.inv_eq_of_mul_eq_one
    rw [mul_mul_mul_comm, ZMod.coe_mul_inv_eq_one _ hρ, one_mul]
    exact x.val_inv
  rw [hbWide_crt he hbez, map_mul (ZMod.chineseRemainder he),
    map_intCast (ZMod.chineseRemainder he), RingEquiv.apply_symm_apply]
  simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_intCast, Prod.snd_intCast, hi]
  rw [mul_assoc, ← AddChar.map_add_eq_mul, hσ]
  congr 2
  · ring
  · simp only [B, Int.cast_mul, Int.cast_natCast]
    ring

end Goldbach.Dyadic2k.HighModulus
end

/- Source module HBWidePoisson

-/
section
open Finset
open scoped FourierTransform SchwartzMap
namespace Goldbach.Dyadic2k.HighModulus

  
theorem hbWide_mem_iff {e Q ρ : ℕ} [NeZero e] [NeZero Q] [NeZero (e * Q)]
    (he : e.Coprime Q) (hρ : ρ.Coprime Q) (c b : ℕ) :
    (b : ZMod (e * Q)) ∈ hbWideFiber he c ↔ b ≡ c [MOD e] ∧ (ρ * b).Coprime Q := by
  classical
  simp only [hbWideFiber, mem_filter, mem_univ, true_and, map_natCast, Prod.fst_natCast,
    Prod.snd_natCast, ZMod.natCast_eq_natCast_iff, ZMod.isUnit_iff_coprime,
    Nat.coprime_mul_iff_left]
  exact ⟨fun h => ⟨h.1, hρ, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

  
private theorem hbWide_fourier_char {q : ℕ} [NeZero q] (z : ZMod q) (m : ℤ) :
    fourier m (((z.val : ℝ) / q : ℝ) : UnitAddCircle) =
      ZMod.stdAddChar ((m : ZMod q) * z) := by
  rw [show (m : ZMod q) * z = (↑(m * (z.val : ℤ)) : ZMod q) by
    simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val], ZMod.stdAddChar_coe,
    fourier_coe_apply]
  push_cast
  congr 1
  ring

 
 
theorem hbWide_poisson {e Q σ c ρ : ℕ} [NeZero e] [NeZero Q] [NeZero (e * Q)]
    (he : e.Coprime Q) (hQ : Q = σ * c) (hρ : ρ.Coprime Q) (H y : ℤ)
    (G : 𝓢(ℝ, ℂ)) {N : ℝ} (hN : 0 < N) :
    ∑ b ∈ hbWideFiber he c,
      ZMod.stdAddChar (((H * e * y : ℤ) : ZMod Q) *
        ((ρ : ZMod Q) * ((ZMod.chineseRemainder he) b).2)⁻¹) *
        (∑' n : ℤ, G (((b.val : ℝ) + ((e * Q : ℕ) : ℝ) * n) / N)) =
    ∑' j : ℤ, (↑((((e * Q : ℕ) : ℝ) / N)⁻¹) : ℂ) *
      𝓕 (G : ℝ → ℂ) ((j : ℝ) / (((e * Q : ℕ) : ℝ) / N)) *
      (ZMod.stdAddChar ((j : ZMod e) * (σ : ZMod e)⁻¹) *
        kloostermanSum Q (j : ZMod Q) (((H * y : ℤ) : ZMod Q) * (ρ : ZMod Q)⁻¹)) := by
  let L := ((e * Q : ℕ) : ℝ) / N
  have hL : 0 < L := div_pos (by exact_mod_cast NeZero.pos (e * Q)) hN
  let F (j : ℤ) := (↑L⁻¹ : ℂ) * 𝓕 (G : ℝ → ℂ) ((j : ℝ) / L)
  let K (b : ZMod (e * Q)) := ZMod.stdAddChar (((H * e * y : ℤ) : ZMod Q) *
    ((ρ : ZMod Q) * ((ZMod.chineseRemainder he) b).2)⁻¹)
  let W (b : ZMod (e * Q)) (j : ℤ) := K b *
    (F j * ZMod.stdAddChar ((j : ZMod (e * Q)) * b))
  have hF : Summable F := summable_schwartz_fourier_scaled G hL
  have hW (b : ZMod (e * Q)) : Summable (W b) := by
    have hK : ‖K b‖ = 1 := (ZMod.toCircle _).norm_coe
    have hA (z : ZMod (e * Q)) : ‖ZMod.stdAddChar z‖ = 1 := (ZMod.toCircle _).norm_coe
    apply Summable.of_norm
    simpa only [W, norm_mul, hK, hA, one_mul, mul_one] using hF.norm
  calc
    _ = ∑ b ∈ hbWideFiber he c, ∑' j : ℤ, W b j := by
      apply sum_congr rfl
      intro b _
      have hp (n : ℤ) : ((b.val : ℝ) + ((e * Q : ℕ) : ℝ) * n) / N =
          (b.val : ℝ) / N + L * n := by dsimp only [L]; ring
      have hq : (b.val : ℝ) / N / L = (b.val : ℝ) / ((e * Q : ℕ) : ℝ) := by
        dsimp only [L]
        rw [div_div_div_cancel_right₀ hN.ne']
      simp_rw [hp]
      rw [schwartz_shifted_lattice_poisson G hL, ← tsum_mul_left, hq]
      simp only [hbWide_fourier_char, W, F, K]
    _ = ∑' j : ℤ, ∑ b ∈ hbWideFiber he c, W b j :=
      (Summable.tsum_finsetSum (fun b _ => hW b)).symm
    _ = _ := by
      apply tsum_congr
      intro j
      rw [← hbWide_complete he hQ hρ j H y, mul_sum]
      apply sum_congr rfl
      intro b _
      dsimp only [W, K, F, L]
      ring

  
theorem hbWide_joint_poisson {ℓ e r₁ r₂ n₁ n₂ : ℕ} {f : ℤ} (H : ℤ)
    (hℓ : 0 < ℓ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hn₁ : 0 < n₁)
    (hd : (n₁ : ℤ) - n₂ = (ℓ : ℤ) * (e * f))
    (hn : n₁.Coprime n₂) (hr : r₁.Coprime r₂)
    (h₁ : (ℓ * r₁).Coprime n₁) (h₂ : (ℓ * r₂).Coprime n₂)
    (G : 𝓢(ℝ, ℂ)) {M : ℝ} (hM : 0 < M) :
    ∃ μ : ℤ, (∀ v : ℤ, ((ℓ : ℤ) * r₁ ∣ v * n₁ - H) ∧ ((ℓ : ℤ) * r₂ ∣ v * n₂ - H) ↔
      (ℓ : ℤ) * r₁ * r₂ ∣ v - μ) ∧
    (∑' n : ℤ, G (((μ : ℝ) + (ℓ : ℝ) * r₁ * r₂ * n) / M)) =
    ∑' h : ℤ, (↑(((ℓ : ℝ) * r₁ * r₂ / M)⁻¹) : ℂ) *
      𝓕 (G : ℝ → ℂ) ((h : ℝ) / ((ℓ : ℝ) * r₁ * r₂ / M)) *
      (dispersionInversePhase (n₁ * r₂) (H * h * e * f) (n₂ * r₁) *
        crossCuspExp ((H : ℝ) * h / ((ℓ : ℝ) * r₁ * r₂ * n₁))) := by
  obtain ⟨μ, hμ, hp⟩ := hbWide_joint_phase H hℓ hr₁ hr₂ hn₁ hd hn hr h₁ h₂
  refine ⟨μ, hμ, ?_⟩
  let L := (ℓ : ℝ) * r₁ * r₂ / M
  have hL : 0 < L := by dsimp only [L]; positivity
  have ht (n : ℤ) : ((μ : ℝ) + (ℓ : ℝ) * r₁ * r₂ * n) / M =
      (μ : ℝ) / M + L * n := by dsimp only [L]; ring
  have hq : (μ : ℝ) / M / L = (μ : ℝ) / ((ℓ : ℝ) * r₁ * r₂) :=
    div_div_div_cancel_right₀ hM.ne' _ _
  simp_rw [ht]
  rw [schwartz_shifted_lattice_poisson G hL, hq]
  apply tsum_congr
  intro h
  rw [← hp μ (by simp) h]
  apply congrArg (fun z : ℂ => (↑L⁻¹ : ℂ) * 𝓕 (G : ℝ → ℂ) ((h : ℝ) / L) * z)
  rw [fourier_coe_apply, crossCuspExp]
  push_cast
  congr 1
  ring

  
theorem hbWide_repr_iff {e Q : ℕ} [NeZero e] [NeZero Q] [NeZero (e * Q)]
    (z : ZMod (e * Q)) (b : ℤ) :
    (b : ZMod (e * Q)) = z ↔
      ∃! n : ℤ, b = (z.val : ℤ) + ((e * Q : ℕ) : ℤ) * n := by
  constructor
  · intro hb
    have hd : ((e * Q : ℕ) : ℤ) ∣ b - (z.val : ℤ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, hb, sub_self]
    obtain ⟨n, hn⟩ := hd
    refine ⟨n, by linarith only [hn], ?_⟩
    intro m hm
    apply mul_left_cancel₀ (show ((e * Q : ℕ) : ℤ) ≠ 0 by exact_mod_cast NeZero.ne (e * Q))
    linarith only [hn, hm]
  · rintro ⟨n, rfl, _⟩
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_self, zero_mul, add_zero]

open scoped ComplexConjugate

 
 
theorem hbWide_long_square {b c r₁ r₁' r₂ r₂' : ℕ}
    (hc : 0 < c) (hr₂ : 0 < r₂) (hr₂' : 0 < r₂')
    (hcop : (b * (r₁ * r₁')).Coprime (c * r₂.lcm r₂'))
    (e : ℕ) (H f h h' : ℤ) :
    dispersionInversePhase (c * r₂) (H * h * e * f) (b * r₁) *
      conj (dispersionInversePhase (c * r₂') (H * h' * e * f) (b * r₁')) =
        dispersionInversePhase (r₂.lcm r₂' * c)
          (H * e * (f * dispersionSignedFrequency r₁ r₁' r₂ r₂' h h')) (r₁ * r₁' * b) := by
  have hz : NeZero (c * r₂') := ⟨(Nat.mul_pos hc hr₂').ne'⟩
  have hconj : conj (dispersionInversePhase (c * r₂') (H * h' * e * f) (b * r₁')) =
      dispersionInversePhase (c * r₂') (-(H * e * f) * h') (b * r₁') := by
    rw [dispersionInversePhase_of_neZero, dispersionInversePhase_of_neZero,
      ← AddChar.map_neg_eq_conj]
    congr 1
    push_cast
    ring
  rw [hconj, show H * h * e * f = H * e * f * h by ring,
    dispersionInversePhase_merge hc hr₂ hr₂' hcop, Nat.mul_comm c (r₂.lcm r₂'),
    Nat.mul_comm b (r₁ * r₁'), mul_assoc (H * e) f]

  
theorem hbWide_short_square {b c r r' : ℕ} (hc : 0 < c)
    (hcop : (b * (r * r')).Coprime c) (H f h h' : ℤ) :
    dispersionInversePhase c (H * h * f) (b * r) *
      conj (dispersionInversePhase c (H * h' * f) (b * r')) =
        dispersionInversePhase c (H * (f * (h * r' - h' * r))) (r * r' * b) := by
  have hcop' : (b * (r * r')).Coprime (c * Nat.lcm 1 1) := by simpa using hcop
  simpa [dispersionSignedFrequency] using
    hbWide_long_square hc (by decide : 0 < 1) (by decide : 0 < 1) hcop' 1 H f h h'

end Goldbach.Dyadic2k.HighModulus
end

