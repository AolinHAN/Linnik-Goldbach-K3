import Mathlib
import Conjectures.SieveParity.KloostermanGeneralWeilBound
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common

open Finset BigOperators

namespace BettinChandee

private lemma finsupp_sum_apply_ik {ι α : Type*} (s : Finset ι) (f : ι → α →₀ ℕ) (p : α) :
    (∑ q ∈ s, f q) p = ∑ q ∈ s, (f q) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

private lemma factorization_prod_prime_pow (S : Finset ℕ) (f : ℕ → ℕ)
    (hS : ∀ q ∈ S, q.Prime) (p : ℕ) :
    (∏ q ∈ S, q ^ f q).factorization p = if p ∈ S then f p else 0 := by
  have hne : ∀ q ∈ S, q ^ f q ≠ 0 := fun q hq => pow_ne_zero _ (hS q hq).ne_zero
  rw [Nat.factorization_prod hne, finsupp_sum_apply_ik]
  have hterm : ∀ q ∈ S, (q ^ f q).factorization p = if q = p then f q else 0 := by
    intro q hq
    rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      (hS q hq).factorization, Finsupp.single_apply]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  simp [Finset.sum_ite_eq']

def gcdInfty (k γ : ℕ) : ℕ :=
  if γ = 0 then 0 else ∏ p ∈ γ.primeFactors.filter (fun p => p ∣ k), p ^ (γ.factorization p)

lemma gcdInfty_pos {k γ : ℕ} (hγ : 1 ≤ γ) : 1 ≤ gcdInfty k γ := by
  unfold gcdInfty
  rw [ite_eq_right (by omega : γ ≠ 0)]
  exact Finset.one_le_prod fun p hp =>
    Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

private lemma gcdInfty_mul_compl {k γ : ℕ} (hγ : γ ≠ 0) :
    gcdInfty k γ *
      ∏ p ∈ γ.primeFactors.filter (fun p => ¬ p ∣ k), p ^ (γ.factorization p) = γ := by
  unfold gcdInfty
  rw [ite_eq_right hγ, Finset.prod_filter_mul_prod_filter_not]
  simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hγ

lemma gcdInfty_dvd (k γ : ℕ) : gcdInfty k γ ∣ γ := by
  by_cases hγ : γ = 0
  · subst hγ; simp [gcdInfty]
  · exact ⟨_, (gcdInfty_mul_compl hγ).symm⟩

lemma gcdInfty_mul_div (k γ : ℕ) : gcdInfty k γ * (γ / gcdInfty k γ) = γ :=
  Nat.mul_div_cancel' (gcdInfty_dvd k γ)

private lemma div_gcdInfty_eq {k γ : ℕ} (hγ : 1 ≤ γ) :
    γ / gcdInfty k γ =
      ∏ p ∈ γ.primeFactors.filter (fun p => ¬ p ∣ k), p ^ (γ.factorization p) := by
  have h1 : gcdInfty k γ * (γ / gcdInfty k γ) =
      gcdInfty k γ * ∏ p ∈ γ.primeFactors.filter (fun p => ¬ p ∣ k), p ^ (γ.factorization p) := by
    rw [gcdInfty_mul_div, gcdInfty_mul_compl (by omega)]
  exact Nat.eq_of_mul_eq_mul_left (gcdInfty_pos hγ) h1

private lemma factorization_gcdInfty {k γ : ℕ} (hγ : 1 ≤ γ) (p : ℕ) :
    (gcdInfty k γ).factorization p = if p ∣ k then γ.factorization p else 0 := by
  have hγ0 : γ ≠ 0 := by omega
  unfold gcdInfty
  rw [ite_eq_right hγ0, factorization_prod_prime_pow _ _ (fun q hq =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Finset.mem_filter.mp h1).2 h2
  · have hnot : p ∉ γ.primeFactors := fun hm => h1 (Finset.mem_filter.mpr ⟨hm, h2⟩)
    by_cases hp : p.Prime
    · exact (Nat.factorization_eq_zero_of_not_dvd fun hd =>
        hnot (Nat.mem_primeFactors.mpr ⟨hp, hd, hγ0⟩)).symm
    · exact (Nat.factorization_eq_zero_of_not_prime γ hp).symm
  · rfl

lemma gcd_dvd_gcdInfty {k γ : ℕ} (hγ : 1 ≤ γ) : Nat.gcd k γ ∣ gcdInfty k γ := by
  by_cases hk : k = 0
  · subst hk
    have h0 : γ.primeFactors.filter (fun p => p ∣ 0) = γ.primeFactors := by ext p; simp
    have heq : gcdInfty 0 γ = γ := by
      unfold gcdInfty; rw [ite_eq_right (by omega), h0]
      simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self (by omega)
    rw [heq, Nat.gcd_zero_left]
  · have hgi_ne : gcdInfty k γ ≠ 0 := by have := gcdInfty_pos (k := k) hγ; omega
    rw [← Nat.factorization_le_iff_dvd (Nat.gcd_ne_zero_right (by omega)) hgi_ne]
    intro p
    rw [Nat.factorization_gcd hk (by omega), Finsupp.inf_apply, factorization_gcdInfty hγ]
    split_ifs with hpk
    · exact min_le_right _ _
    · rw [Nat.factorization_eq_zero_of_not_dvd hpk, min_eq_left (Nat.zero_le _)]

lemma gcdInfty_coprime_div {k γ : ℕ} (hγ : 1 ≤ γ) :
    Nat.Coprime (gcdInfty k γ) (γ / gcdInfty k γ) := by
  rw [div_gcdInfty_eq hγ]
  unfold gcdInfty
  rw [ite_eq_right (by omega)]
  refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq =>
    Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ ?_)
  have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hne : p ≠ q := fun heq => (Finset.mem_filter.mp hq).2 (heq ▸ (Finset.mem_filter.mp hp).2)
  exact (Nat.coprime_primes hpp hqp).mpr hne

lemma coprime_div_gcdInfty {k γ : ℕ} (_hk : 1 ≤ k) (hγ : 1 ≤ γ) :
    Nat.Coprime k (γ / gcdInfty k γ) := by
  rw [div_gcdInfty_eq hγ]
  refine Nat.Coprime.prod_right fun p hp => Nat.Coprime.pow_right _ ?_
  have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  exact (hpp.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hp).2).symm

lemma gcdInfty_mul {k a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gcdInfty k (a * b) = gcdInfty k a * gcdInfty k b := by
  have hab : 1 ≤ a * b := Nat.mul_pos ha hb
  have h1 : gcdInfty k (a * b) ≠ 0 := by have := gcdInfty_pos (k := k) hab; omega
  have h2a : gcdInfty k a ≠ 0 := by have := gcdInfty_pos (k := k) ha; omega
  have h2b : gcdInfty k b ≠ 0 := by have := gcdInfty_pos (k := k) hb; omega
  apply Nat.eq_of_factorization_eq h1 (mul_ne_zero h2a h2b)
  intro p
  rw [factorization_gcdInfty hab, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
    Nat.factorization_mul h2a h2b, Finsupp.add_apply,
    factorization_gcdInfty ha, factorization_gcdInfty hb]
  split_ifs <;> simp

lemma gcdInfty_eq_one_of_coprime {k γ : ℕ} (hγ : 1 ≤ γ) (hcop : Nat.Coprime k γ) :
    gcdInfty k γ = 1 := by
  unfold gcdInfty
  rw [ite_eq_right (by omega)]
  have hempty : γ.primeFactors.filter (fun p => p ∣ k) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp hpk
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one
      (hcop ▸ Nat.dvd_gcd hpk (Nat.dvd_of_mem_primeFactors hp))
  rw [hempty, Finset.prod_empty]

lemma gcdInfty_eq_gcd_of_factorization_le {k γ : ℕ} (hk : 1 ≤ k) (hγ : 1 ≤ γ)
    (hle : ∀ p ∈ γ.primeFactors, p ∣ k → γ.factorization p ≤ k.factorization p) :
    gcdInfty k γ = Nat.gcd k γ := by
  have h1 : gcdInfty k γ ≠ 0 := by have := gcdInfty_pos (k := k) hγ; omega
  apply Nat.eq_of_factorization_eq h1 (Nat.gcd_ne_zero_right (by omega))
  intro p
  rw [factorization_gcdInfty hγ, Nat.factorization_gcd (by omega) (by omega), Finsupp.inf_apply]
  split_ifs with hpk
  · by_cases hmem : p ∈ γ.primeFactors
    · exact (min_eq_right (hle p hmem hpk)).symm
    · have h0 : γ.factorization p = 0 := by
        by_cases hp : p.Prime
        · exact Nat.factorization_eq_zero_of_not_dvd fun hd =>
            hmem (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩)
        · exact Nat.factorization_eq_zero_of_not_prime γ hp
      rw [h0, min_eq_right (Nat.zero_le _)]
  · rw [Nat.factorization_eq_zero_of_not_dvd hpk, min_eq_left (Nat.zero_le _)]

lemma gcdInfty_eq_gcd_of_squarefree {k γ : ℕ} (hγ : 1 ≤ γ) (hsq : Squarefree γ) :
    gcdInfty k γ = Nat.gcd k γ := by
  by_cases hk : k = 0
  · subst hk
    have h0 : γ.primeFactors.filter (fun p => p ∣ 0) = γ.primeFactors := by ext p; simp
    unfold gcdInfty
    rw [ite_eq_right (by omega), h0, Nat.gcd_zero_left]
    simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self (by omega)
  · apply gcdInfty_eq_gcd_of_factorization_le (by omega) hγ
    intro p hp hpk
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hle1 : γ.factorization p ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hpow : p ^ 2 ∣ γ := (hpp.pow_dvd_iff_le_factorization (by omega)).mpr hgt
      exact hpp.not_isUnit (hsq p (by simpa [sq] using hpow))
    have hge1 : 1 ≤ k.factorization p := Nat.Prime.factorization_pos_of_dvd hpp hk hpk
    omega

private lemma stdAddChar_int_eq_eC (q : ℕ) [NeZero q] (z : ℤ) :
    ZMod.stdAddChar (z : ZMod q) = eC ((z : ℝ) / (q : ℝ)) := by
  rw [ZMod.stdAddChar_coe]
  unfold eC
  congr 1; push_cast; ring

private lemma sum_zmod_eq_range_real (q : ℕ) [NeZero q] (f : ZMod q → ℝ) :
    ∑ u : ZMod q, f u = ∑ k ∈ Finset.range q, f (k : ZMod q) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => congrArg f (ZMod.natCast_zmod_val i).symm

private lemma norm_moebius_le_one (d : ℕ) :
    ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
  rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> simp [h]

private lemma sum_moebius_divisors_eq (n : ℕ) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) = if n = 1 then 1 else 0 := by
  have h := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) n
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  have hC : ((∑ d ∈ n.divisors, ArithmeticFunction.moebius d : ℤ) : ℂ) =
      ((if n = 1 then (1 : ℤ) else 0 : ℤ) : ℂ) := congrArg Int.cast h
  push_cast at hC
  simpa using hC

private lemma moebius_coprime_indicator (x m : ℕ) (hm : 1 ≤ m) :
    (if Nat.Coprime x m then (1 : ℂ) else 0) =
      ∑ d ∈ m.divisors, if d ∣ x then (ArithmeticFunction.moebius d : ℂ) else 0 := by
  rw [← Finset.sum_filter]
  have hfilt : m.divisors.filter (fun d => d ∣ x) = (Nat.gcd x m).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    have hgm : Nat.gcd x m ≠ 0 := Nat.gcd_ne_zero_right (by omega)
    exact ⟨fun ⟨⟨hdm, _⟩, hdx⟩ => ⟨Nat.dvd_gcd hdx hdm, hgm⟩,
      fun ⟨hdg, _⟩ => ⟨⟨hdg.trans (Nat.gcd_dvd_right x m), by omega⟩, hdg.trans (Nat.gcd_dvd_left x m)⟩⟩
  rw [hfilt, sum_moebius_divisors_eq]

private lemma norm_sum_filter_coprime_le (S : Finset ℕ) (f : ℕ → ℂ) (g : ℕ → ℕ)
    (m : ℕ) (hm : 1 ≤ m) :
    ‖∑ x ∈ S.filter (fun x => Nat.Coprime (g x) m), f x‖ ≤
      ∑ d ∈ m.divisors, ‖∑ x ∈ S.filter (fun x => d ∣ g x), f x‖ := by
  have heq : ∑ x ∈ S.filter (fun x => Nat.Coprime (g x) m), f x =
      ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℂ) *
        ∑ x ∈ S.filter (fun x => d ∣ g x), f x := by
    rw [Finset.sum_filter]
    have h1 : ∑ x ∈ S, (if Nat.Coprime (g x) m then f x else 0) =
        ∑ x ∈ S, ∑ d ∈ m.divisors,
          if d ∣ g x then (ArithmeticFunction.moebius d : ℂ) * f x else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hmul := congrArg (fun z => z * f x) (moebius_coprime_indicator (g x) m hm)
      simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul] at hmul
      exact hmul
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum, Finset.sum_filter]
  rw [heq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [norm_mul]
  calc
    ‖(ArithmeticFunction.moebius d : ℂ)‖ * ‖∑ x ∈ S.filter (fun x => d ∣ g x), f x‖
      ≤ 1 * ‖∑ x ∈ S.filter (fun x => d ∣ g x), f x‖ :=
        mul_le_mul_of_nonneg_right (norm_moebius_le_one d) (norm_nonneg _)
    _ = _ := one_mul _

private lemma sum_range_eC_div (m : ℕ) (hm : 1 ≤ m) (a : ℤ) :
    ∑ j ∈ Finset.range m, eC (((a * (j : ℤ) : ℤ) : ℝ) / (m : ℝ)) =
      if (m : ℤ) ∣ a then (m : ℂ) else 0 := by
  set z : ℂ := eC ((a : ℝ) / (m : ℝ))
  have hpow : ∀ j : ℕ, eC (((a * (j : ℤ) : ℤ) : ℝ) / (m : ℝ)) = z ^ j := by
    intro j
    induction j with
    | zero => simp [eC_zero]
    | succ k ih => rw [pow_succ, ← ih, ← eC_add]; congr 1; push_cast; ring
  simp_rw [hpow]
  split_ifs with hdiv
  · obtain ⟨t, ht⟩ := hdiv
    have hz1 : z = 1 := by
      dsimp [z]
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      have h1 : (a : ℝ) = (m : ℝ) * (t : ℝ) := by exact_mod_cast ht
      have harg : (a : ℝ) / (m : ℝ) = (t : ℝ) := by field_simp [hm0]; linarith only [h1]
      rw [harg, eC_int]
    simp [hz1]
  · have hzne : z ≠ 1 := by
      intro hz1
      dsimp [z] at hz1; unfold eC at hz1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hz1
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
      have harg : (((a : ℝ) / (m : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ hpi
        calc 2 * (Real.pi : ℂ) * Complex.I * (((a : ℝ) / (m : ℝ) : ℝ) : ℂ)
            = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
          _ = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) := by ring
      have hR : (a : ℝ) / (m : ℝ) = (k : ℝ) := by exact_mod_cast harg
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      have haR : (a : ℝ) = (m : ℝ) * (k : ℝ) := by
        have := (div_eq_iff hm0).mp hR; linarith only [this]
      exact hdiv ⟨k, by exact_mod_cast haR⟩
    have hzm : z ^ m = 1 := by
      rw [← hpow m]
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      have harg : (((a * (m : ℤ) : ℤ) : ℝ) / (m : ℝ)) = (a : ℝ) := by push_cast; field_simp [hm0]
      rw [harg, eC_int]
    have hgeom : (∑ j ∈ Finset.range m, z ^ j) * (z - 1) = 0 := by
      rw [geom_sum_mul, hzm, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hzne)

private lemma gcd_toNat_mod_eq (d : ℤ) (q : ℕ) (hq : 1 ≤ q) :
    Nat.gcd (d % (q : ℤ)).toNat q = Nat.gcd d.natAbs q := by
  set d' : ℕ := (d % (q : ℤ)).toNat
  have hd'_eq : (d' : ℤ) = d % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg d (by omega))
  have hdiv_eq : d = (q : ℤ) * (d / (q : ℤ)) + (d' : ℤ) := by
    rw [hd'_eq]; exact (Int.mul_ediv_add_emod d (q : ℤ)).symm
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right d' q)
    have h1 : ((Nat.gcd d' q : ℕ) : ℤ) ∣ (d' : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left d' q)
    have h2 : ((Nat.gcd d' q : ℕ) : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right d' q)
    exact Int.natCast_dvd.mp (hdiv_eq ▸ dvd_add (dvd_mul_of_dvd_left h2 _) h1)
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right d.natAbs q)
    have h1 : ((Nat.gcd d.natAbs q : ℕ) : ℤ) ∣ d := Int.natCast_dvd.mpr (Nat.gcd_dvd_left d.natAbs q)
    have h2 : ((Nat.gcd d.natAbs q : ℕ) : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right d.natAbs q)
    have h3 : (d' : ℤ) = d - (q : ℤ) * (d / (q : ℤ)) := by linarith only [hdiv_eq]
    exact Int.natCast_dvd_natCast.mp (h3 ▸ dvd_sub h1 (dvd_mul_of_dvd_left h2 _))

section KloostermanCore

open Conjectures.SieveParity.KloostermanGeneralWeilBound_aux

private lemma sum_units_eq_completeKloosterman (q : ℕ) [NeZero q] (m n : ℕ) :
    (∑ x : (ZMod q)ˣ,
      Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) *
        (((m * (x : ZMod q).val + n * ((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℂ) / (q : ℂ)))) =
      completeKloosterman q (m : ZMod q) (n : ℤ) := by
  classical
  rw [completeKloosterman_eq, ← Finset.sum_filter]
  refine Finset.sum_bij (fun (x : (ZMod q)ˣ) _ => (x : ZMod q))
    (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isUnit⟩)
    (fun _ _ _ _ h => Units.ext h)
    (fun u hu => let ⟨x, hx⟩ := (Finset.mem_filter.mp hu).2; ⟨x, Finset.mem_univ _, hx⟩)
    (fun x _ => ?_)
  rw [ZMod.inv_coe_unit x]
  have hcast :
      (m : ZMod q) * (x : ZMod q) + ((n : ℤ) : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q) =
        (((m * (x : ZMod q).val + n * ((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℤ) : ZMod q) := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hcast, ZMod.stdAddChar_coe]; push_cast; rw [mul_div_assoc]

theorem completeKloosterman_weil_bound (q : ℕ) [NeZero q] (m : ZMod q) (d : ℤ) :
    ‖Conjectures.SieveParity.KloostermanGeneralWeilBound_aux.completeKloosterman q m d‖ ≤
      ((Nat.divisors q).card : ℝ) *
        Real.sqrt ((Nat.gcd (Nat.gcd m.val d.natAbs) q : ℝ) * (q : ℝ)) := by
  have hq : 1 ≤ q := NeZero.pos q
  set d' : ℕ := (d % (q : ℤ)).toNat
  have hd'_eq : (d' : ℤ) = d % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg d (by omega))
  have hd'_zmod : ((d' : ℤ) : ZMod q) = (d : ZMod q) := by rw [hd'_eq, ZMod.intCast_mod]
  have hkl_eq : completeKloosterman q m d = completeKloosterman q (m.val : ZMod q) (d' : ℤ) := by
    rw [completeKloosterman_eq, completeKloosterman_eq]
    refine Finset.sum_congr rfl fun u _ => by rw [ZMod.natCast_zmod_val, hd'_zmod]
  rw [hkl_eq, ← sum_units_eq_completeKloosterman q m.val d']
  have hmain := Conjectures.SieveParity.KloostermanGeneralWeilBound q m.val d' hq
  dsimp only at hmain
  rw [dite_eq_right (NeZero.ne q)] at hmain
  have hgcd : Nat.gcd (Nat.gcd m.val d') q = Nat.gcd (Nat.gcd m.val d.natAbs) q := by
    rw [Nat.gcd_assoc, gcd_toNat_mod_eq d q hq, ← Nat.gcd_assoc]
  rwa [hgcd] at hmain

theorem ramanujan_sum_bound (q : ℕ) [NeZero q] (d : ℤ) :
    ‖Conjectures.SieveParity.KloostermanGeneralWeilBound_aux.completeKloosterman q 0 d‖ ≤
      ((Nat.divisors (Nat.gcd d.natAbs q)).card : ℝ) * (Nat.gcd d.natAbs q : ℝ) := by
  classical
  have hq : 1 ≤ q := NeZero.pos q
  have hq0 : q ≠ 0 := NeZero.ne q
  have hsum_units :
      completeKloosterman q 0 d =
        ∑ x ∈ (Finset.range q).filter (fun x => Nat.Coprime x q),
          eC (((d * (x : ℤ) : ℤ) : ℝ) / (q : ℝ)) := by
    rw [completeKloosterman_eq, ← Finset.sum_filter]
    have h1 : ∑ u ∈ Finset.univ.filter (fun u : ZMod q => IsUnit u),
          ZMod.stdAddChar (0 * u + (d : ZMod q) * u⁻¹) =
        ∑ x : (ZMod q)ˣ, ZMod.stdAddChar ((d : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q)) :=
      (Finset.sum_bij (fun (x : (ZMod q)ˣ) _ => (x : ZMod q))
        (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isUnit⟩)
        (fun _ _ _ _ h => Units.ext h)
        (fun u hu => let ⟨x, hx⟩ := (Finset.mem_filter.mp hu).2; ⟨x, Finset.mem_univ _, hx⟩)
        (fun x _ => by simp [ZMod.inv_coe_unit])).symm
    have hinv_sum :
        ∑ x : (ZMod q)ˣ, ZMod.stdAddChar ((d : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q)) =
          ∑ x : (ZMod q)ˣ, ZMod.stdAddChar ((d : ZMod q) * (x : ZMod q)) :=
      Fintype.sum_equiv (Equiv.inv (ZMod q)ˣ) _ _ (fun _ => rfl)
    rw [h1, hinv_sum]
    refine Finset.sum_bij (fun (x : (ZMod q)ˣ) _ => (x : ZMod q).val) ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _),
        (ZMod.isUnit_iff_coprime _ q).mp (by rw [ZMod.natCast_zmod_val]; exact x.isUnit)⟩
    · intro x₁ _ x₂ _ h
      exact Units.ext (by rw [← ZMod.natCast_zmod_val (x₁ : ZMod q), ← ZMod.natCast_zmod_val (x₂ : ZMod q), h])
    · intro n hn
      obtain ⟨hnr, hcop⟩ := Finset.mem_filter.mp hn
      obtain ⟨x, hx⟩ := (ZMod.isUnit_iff_coprime n q).mpr hcop
      exact ⟨x, Finset.mem_univ _, by rw [hx, ZMod.val_natCast_of_lt (Finset.mem_range.mp hnr)]⟩
    · intro x _
      have hcast : (d : ZMod q) * (x : ZMod q) = ((d * ((x : ZMod q).val : ℤ) : ℤ) : ZMod q) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [hcast, stdAddChar_int_eq_eC]
  rw [hsum_units]
  have hmob :
      ∑ x ∈ (Finset.range q).filter (fun x => Nat.Coprime x q),
          eC (((d * (x : ℤ) : ℤ) : ℝ) / (q : ℝ)) =
        ∑ e ∈ q.divisors, (ArithmeticFunction.moebius e : ℂ) *
          (if ((q / e : ℕ) : ℤ) ∣ d then ((q / e : ℕ) : ℂ) else 0) := by
    rw [Finset.sum_filter]
    have h1 :
        ∑ x ∈ Finset.range q,
            (if Nat.Coprime x q then eC (((d * (x : ℤ) : ℤ) : ℝ) / (q : ℝ)) else 0) =
          ∑ x ∈ Finset.range q, ∑ e ∈ q.divisors,
            if e ∣ x then (ArithmeticFunction.moebius e : ℂ) * eC (((d * (x : ℤ) : ℤ) : ℝ) / (q : ℝ)) else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hmul := congrArg (fun z => z * eC (((d * (x : ℤ) : ℤ) : ℝ) / (q : ℝ))) (moebius_coprime_indicator x q hq)
      simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul] at hmul
      exact hmul
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    apply congrArg ((ArithmeticFunction.moebius e : ℂ) * ·)
    have he_dvd : e ∣ q := Nat.dvd_of_mem_divisors he
    have he_pos : 0 < e := Nat.pos_of_mem_divisors he
    have hm_pos : 1 ≤ q / e := Nat.div_pos (Nat.le_of_dvd (by omega) he_dvd) he_pos
    have hem : e * (q / e) = q := Nat.mul_div_cancel' he_dvd
    have hbij :
        ∑ x ∈ (Finset.range q).filter (fun x => e ∣ x), eC (((d * (x : ℤ) : ℤ) : ℝ) / (q : ℝ)) =
          ∑ j ∈ Finset.range (q / e), eC (((d * (j : ℤ) : ℤ) : ℝ) / ((q / e : ℕ) : ℝ)) := by
      refine (Finset.sum_bij (fun j _ => e * j) ?_ ?_ ?_ ?_).symm
      · intro j hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, dvd_mul_right e j⟩
        calc e * j < e * (q / e) := Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hj) he_pos
          _ = q := hem
      · intro _ _ _ _ h; exact Nat.eq_of_mul_eq_mul_left he_pos h
      · intro x hx
        obtain ⟨hxr, ⟨j, rfl⟩⟩ := Finset.mem_filter.mp hx
        exact ⟨j, Finset.mem_range.mpr (Nat.lt_of_mul_lt_mul_left (by rw [hem]; exact Finset.mem_range.mp hxr)), rfl⟩
      · intro j _
        congr 1
        have heR : (e : ℝ) ≠ 0 := by positivity
        have hmR : ((q / e : ℕ) : ℝ) ≠ 0 := by positivity
        have hqR : (q : ℝ) = (e : ℝ) * ((q / e : ℕ) : ℝ) := by exact_mod_cast hem.symm
        rw [hqR]; push_cast; field_simp [heR, hmR]
    rw [hbij, sum_range_eC_div (q / e) hm_pos d]
  rw [hmob]
  calc
    ‖∑ e ∈ q.divisors, (ArithmeticFunction.moebius e : ℂ) *
        (if ((q / e : ℕ) : ℤ) ∣ d then ((q / e : ℕ) : ℂ) else 0)‖
      ≤ ∑ e ∈ q.divisors, ‖(ArithmeticFunction.moebius e : ℂ) *
          (if ((q / e : ℕ) : ℤ) ∣ d then ((q / e : ℕ) : ℂ) else 0)‖ := norm_sum_le _ _
    _ ≤ ∑ e ∈ q.divisors, if ((q / e : ℕ) : ℤ) ∣ d then ((q / e : ℕ) : ℝ) else 0 := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [norm_mul]
        have hnorm_ite : ‖if ((q / e : ℕ) : ℤ) ∣ d then ((q / e : ℕ) : ℂ) else 0‖ =
            if ((q / e : ℕ) : ℤ) ∣ d then ((q / e : ℕ) : ℝ) else 0 := by split_ifs <;> simp
        rw [hnorm_ite]
        calc _ ≤ 1 * (if ((q / e : ℕ) : ℤ) ∣ d then ((q / e : ℕ) : ℝ) else 0) :=
              mul_le_mul_of_nonneg_right (norm_moebius_le_one e) (by split_ifs <;> positivity)
          _ = _ := one_mul _
    _ = ∑ m ∈ q.divisors, if (m : ℤ) ∣ d then (m : ℝ) else 0 := by
        refine Finset.sum_bij (fun e _ => q / e)
          (fun e he => Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors he), hq0⟩)
          ?_ ?_ (fun _ _ => rfl)
        · intro e₁ he₁ e₂ he₂ h
          have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors he₁)
          have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors he₂)
          have hmpos : 0 < q / e₁ := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors he₁))
            (Nat.pos_of_mem_divisors he₁)
          rw [← h] at h2
          exact Nat.eq_of_mul_eq_mul_right hmpos (h1.trans h2.symm)
        · intro m hm
          have hmd := Nat.dvd_of_mem_divisors hm
          exact ⟨q / m, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hmd, hq0⟩, Nat.div_div_self hmd hq0⟩
    _ = ∑ m ∈ (Nat.gcd d.natAbs q).divisors, (m : ℝ) := by
        rw [← Finset.sum_filter]
        congr 1; ext m
        simp only [Finset.mem_filter, Nat.mem_divisors]
        have hgm : Nat.gcd d.natAbs q ≠ 0 := Nat.gcd_ne_zero_right hq0
        exact ⟨fun ⟨⟨hmq, _⟩, hmd⟩ => ⟨Nat.dvd_gcd (Int.natCast_dvd.mp hmd) hmq, hgm⟩,
          fun ⟨hmg, _⟩ => ⟨⟨hmg.trans (Nat.gcd_dvd_right d.natAbs q), hq0⟩,
            Int.natCast_dvd.mpr (hmg.trans (Nat.gcd_dvd_left d.natAbs q))⟩⟩
    _ ≤ ∑ _m ∈ (Nat.gcd d.natAbs q).divisors, (Nat.gcd d.natAbs q : ℝ) :=
        Finset.sum_le_sum fun m hm => by
          exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) (Nat.dvd_of_mem_divisors hm)
    _ = ((Nat.divisors (Nat.gcd d.natAbs q)).card : ℝ) * (Nat.gcd d.natAbs q : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]

private lemma sum_Icc_inv_le_log_add_one (N : ℕ) :
    ∑ u ∈ Finset.Icc 1 N, (u : ℝ)⁻¹ ≤ Real.log (N : ℝ) + 1 := by
  have hh := harmonic_le_one_add_log N
  have heq : (harmonic N : ℝ) = ∑ u ∈ Finset.Icc 1 N, (u : ℝ)⁻¹ := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    simp only [Rat.cast_inv, Rat.cast_natCast]
  linarith only [hh, heq]

private lemma sum_Ico_inv_le_log_add_one (q : ℕ) :
    ∑ k ∈ Finset.Ico 1 q, (k : ℝ)⁻¹ ≤ Real.log (q : ℝ) + 1 := by
  calc
    ∑ k ∈ Finset.Ico 1 q, (k : ℝ)⁻¹
      ≤ ∑ k ∈ Finset.Icc 1 q, (k : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk => Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2.le⟩)
          (fun _ _ _ => by positivity)
    _ ≤ Real.log (q : ℝ) + 1 := sum_Icc_inv_le_log_add_one q

private lemma gcd_sub_right_of_dvd {k q g : ℕ} (hkq : k ≤ q) (hgq : g ∣ q) :
    Nat.gcd (q - k) g = Nat.gcd k g := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right (q - k) g)
    have h1 : Nat.gcd (q - k) g ∣ q := (Nat.gcd_dvd_right (q - k) g).trans hgq
    have h3 : Nat.gcd (q - k) g ∣ q - (q - k) := Nat.dvd_sub h1 (Nat.gcd_dvd_left (q - k) g)
    rwa [show q - (q - k) = k by omega] at h3
  · exact Nat.dvd_gcd (Nat.dvd_sub ((Nat.gcd_dvd_right k g).trans hgq) (Nat.gcd_dvd_left k g))
      (Nat.gcd_dvd_right k g)

private lemma sum_Ico_sqrt_gcd_div_le (q g : ℕ) (hq : 1 ≤ q) (hgq : g ∣ q) :
    ∑ k ∈ Finset.Ico 1 q, (k : ℝ)⁻¹ * Real.sqrt (Nat.gcd k g : ℝ) ≤
      ((Nat.divisors q).card : ℝ) * (Real.log (q : ℝ) + 1) := by
  have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos hgq (by omega)
  have hlog_nn : 0 ≤ Real.log (q : ℝ) + 1 := by
    have := Real.log_nonneg (by exact_mod_cast hq : (1 : ℝ) ≤ (q : ℝ)); linarith only [this]
  have h1 : ∀ k ∈ Finset.Ico 1 q,
      (k : ℝ)⁻¹ * Real.sqrt (Nat.gcd k g : ℝ) ≤
        ∑ d ∈ g.divisors, if d ∣ k then (k : ℝ)⁻¹ * Real.sqrt (d : ℝ) else 0 := by
    intro k _
    have hmem : Nat.gcd k g ∈ g.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k g, by omega⟩
    calc
      (k : ℝ)⁻¹ * Real.sqrt (Nat.gcd k g : ℝ)
        = if Nat.gcd k g ∣ k then (k : ℝ)⁻¹ * Real.sqrt (Nat.gcd k g : ℝ) else 0 :=
          (ite_eq_left (Nat.gcd_dvd_left k g)).symm
      _ ≤ ∑ d ∈ g.divisors, if d ∣ k then (k : ℝ)⁻¹ * Real.sqrt (d : ℝ) else 0 :=
          Finset.single_le_sum (f := fun d => if d ∣ k then (k : ℝ)⁻¹ * Real.sqrt (d : ℝ) else 0)
            (fun d _ => by split_ifs <;> positivity) hmem
  calc
    ∑ k ∈ Finset.Ico 1 q, (k : ℝ)⁻¹ * Real.sqrt (Nat.gcd k g : ℝ)
      ≤ ∑ k ∈ Finset.Ico 1 q, ∑ d ∈ g.divisors,
          if d ∣ k then (k : ℝ)⁻¹ * Real.sqrt (d : ℝ) else 0 := Finset.sum_le_sum h1
    _ = ∑ d ∈ g.divisors, Real.sqrt (d : ℝ) *
          ∑ k ∈ (Finset.Ico 1 q).filter (fun k => d ∣ k), (k : ℝ)⁻¹ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_filter, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    _ ≤ ∑ _d ∈ g.divisors, (Real.log (q : ℝ) + 1) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
        have hsub : (Finset.Ico 1 q).filter (fun k => d ∣ k) ⊆
            (Finset.Icc 1 q).image (fun j => d * j) := by
          intro k hk
          obtain ⟨hkI, ⟨j, rfl⟩⟩ := Finset.mem_filter.mp hk
          obtain ⟨hk1, hkq⟩ := Finset.mem_Ico.mp hkI
          refine Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
          · by_contra hj0; push Not at hj0; interval_cases j; simp at hk1
          · have hle : j ≤ d * j := Nat.le_mul_of_pos_left j hd_pos; omega
        have hinner : ∑ k ∈ (Finset.Ico 1 q).filter (fun k => d ∣ k), (k : ℝ)⁻¹ ≤
            (d : ℝ)⁻¹ * (Real.log (q : ℝ) + 1) := by
          calc
            _ ≤ ∑ k ∈ (Finset.Icc 1 q).image (fun j => d * j), (k : ℝ)⁻¹ :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
            _ ≤ ∑ j ∈ Finset.Icc 1 q, ((d * j : ℕ) : ℝ)⁻¹ :=
                Finset.sum_image_le_of_nonneg fun _ _ => by positivity
            _ = (d : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 q, (j : ℝ)⁻¹ := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => by push_cast; rw [mul_inv]
            _ ≤ (d : ℝ)⁻¹ * (Real.log (q : ℝ) + 1) :=
                mul_le_mul_of_nonneg_left (sum_Icc_inv_le_log_add_one q) (by positivity)
        have hsqrt_le : Real.sqrt (d : ℝ) * (d : ℝ)⁻¹ ≤ 1 := by
          have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
          have hdpos : (0 : ℝ) < (d : ℝ) := by linarith only [hdR]
          rw [← div_eq_mul_inv, div_le_one hdpos, Real.sqrt_le_left hdpos.le]
          nlinarith only [hdR]
        calc
          Real.sqrt (d : ℝ) * ∑ k ∈ (Finset.Ico 1 q).filter (fun k => d ∣ k), (k : ℝ)⁻¹
            ≤ Real.sqrt (d : ℝ) * ((d : ℝ)⁻¹ * (Real.log (q : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hinner (Real.sqrt_nonneg _)
          _ = (Real.sqrt (d : ℝ) * (d : ℝ)⁻¹) * (Real.log (q : ℝ) + 1) := by ring
          _ ≤ 1 * (Real.log (q : ℝ) + 1) := mul_le_mul_of_nonneg_right hsqrt_le hlog_nn
          _ = Real.log (q : ℝ) + 1 := one_mul _
    _ = ((Nat.divisors g).card : ℝ) * (Real.log (q : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Nat.divisors q).card : ℝ) * (Real.log (q : ℝ) + 1) := by
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hgq)) hlog_nn

private lemma reciprocalPhase_nat_eq (q : ℕ) [NeZero q] (α : ℤ) (x : ℕ) :
    reciprocalPhase q α (x : ZMod q) =
      if Nat.Coprime x q then eC (((α * (invVal x q : ℤ) : ℤ) : ℝ) / (q : ℝ)) else 0 := by
  unfold reciprocalPhase
  by_cases hcop : Nat.Coprime x q
  · rw [ite_eq_left ((ZMod.isUnit_iff_coprime x q).mpr hcop), ite_eq_left hcop]
    have hcast : (α : ZMod q) * (x : ZMod q)⁻¹ = ((α * (invVal x q : ℤ) : ℤ) : ZMod q) := by
      push_cast; unfold invVal; rw [ZMod.natCast_zmod_val]
    rw [hcast, stdAddChar_int_eq_eC]
  · rw [ite_eq_right (fun h => hcop ((ZMod.isUnit_iff_coprime x q).mp h)), ite_eq_right hcop]

theorem incomplete_kloosterman_basic (L R q : ℕ) (hq : 1 ≤ q) (α : ℤ) :
    ‖∑ x ∈ (Finset.Icc L R).filter (fun x => Nat.Coprime x q),
      eC (((α * (invVal x q : ℤ) : ℤ) : ℝ) / (q : ℝ))‖ ≤
    ((Nat.divisors q).card : ℝ) * (Nat.gcd α.natAbs q : ℝ) * (((R + 1 - L : ℕ) : ℝ) / (q : ℝ)) +
    2 * ((Nat.divisors q).card : ℝ) ^ 2 * (Real.log (q : ℝ) + 1) * Real.sqrt (q : ℝ) := by
  have hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  by_cases hLR : R < L
  · rw [Finset.Icc_eq_empty (by omega), Finset.filter_empty, Finset.sum_empty, norm_zero]
    positivity
  · push Not at hLR
    have : NeZero q := ⟨by omega⟩
    set N : ℕ := R + 1 - L
    have hsum_eq :
        ∑ x ∈ (Finset.Icc L R).filter (fun x => Nat.Coprime x q),
            eC (((α * (invVal x q : ℤ) : ℤ) : ℝ) / (q : ℝ)) =
          incompleteReciprocal q α (L : ℤ) N := by
      unfold incompleteReciprocal
      rw [Finset.sum_filter]
      refine (Finset.sum_bij (fun j _ => L + j)
        (fun j hj => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
        (fun _ _ _ _ h => by omega)
        (fun x hx => ⟨x - L, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hx; omega),
          by have := Finset.mem_Icc.mp hx; omega⟩)
        (fun j _ => ?_)).symm
      have hcast : ((L : ℤ) : ZMod q) + (j : ZMod q) = ((L + j : ℕ) : ZMod q) := by push_cast; ring
      rw [hcast, reciprocalPhase_nat_eq]
    rw [hsum_eq, incompleteReciprocal_completion, norm_mul, norm_inv, Complex.norm_natCast]
    have hstep1 :
        ‖∑ m : ZMod q, intervalFourier q (L : ℤ) N m * completeKloosterman q (-m) α‖ ≤
          ‖intervalFourier q (L : ℤ) N 0‖ * ‖completeKloosterman q 0 α‖ +
          ∑ k ∈ Finset.Ico 1 q,
            ‖intervalFourier q (L : ℤ) N (k : ZMod q)‖ *
            ‖completeKloosterman q (-(k : ZMod q)) α‖ := by
      calc
        _ ≤ ∑ m : ZMod q, ‖intervalFourier q (L : ℤ) N m‖ * ‖completeKloosterman q (-m) α‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => le_of_eq (norm_mul _ _))
        _ = ∑ k ∈ Finset.range q,
            ‖intervalFourier q (L : ℤ) N (k : ZMod q)‖ *
            ‖completeKloosterman q (-(k : ZMod q)) α‖ := sum_zmod_eq_range_real q _
        _ = _ := by rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < q)]; simp
    have hzero :
        (q : ℝ)⁻¹ * (‖intervalFourier q (L : ℤ) N 0‖ * ‖completeKloosterman q 0 α‖) ≤
          ((Nat.divisors q).card : ℝ) * (Nat.gcd α.natAbs q : ℝ) * ((N : ℝ) / (q : ℝ)) := by
      have hif := intervalFourier_norm_le_length (q := q) (L : ℤ) N 0
      have hdiv_le : ((Nat.divisors (Nat.gcd α.natAbs q)).card : ℝ) ≤ ((Nat.divisors q).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) (Nat.gcd_dvd_right _ _))
      have hram := (ramanujan_sum_bound q α).trans (mul_le_mul_of_nonneg_right hdiv_le (Nat.cast_nonneg _))
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul hif hram (norm_nonneg _) (Nat.cast_nonneg _))
        (by positivity : (0 : ℝ) ≤ (q : ℝ)⁻¹)
      calc _ ≤ _ := hmul
        _ = _ := by rw [div_eq_mul_inv]; ring
    set g : ℕ := Nat.gcd α.natAbs q
    have hgq : g ∣ q := Nat.gcd_dvd_right α.natAbs q
    have hnonzero :
        (q : ℝ)⁻¹ * ∑ k ∈ Finset.Ico 1 q,
            ‖intervalFourier q (L : ℤ) N (k : ZMod q)‖ * ‖completeKloosterman q (-(k : ZMod q)) α‖ ≤
          2 * ((Nat.divisors q).card : ℝ) ^ 2 * (Real.log (q : ℝ) + 1) * Real.sqrt (q : ℝ) := by
      have hterm : ∀ k ∈ Finset.Ico 1 q,
          ‖intervalFourier q (L : ℤ) N (k : ZMod q)‖ * ‖completeKloosterman q (-(k : ZMod q)) α‖ ≤
            (q : ℝ) * ((Nat.divisors q).card : ℝ) * Real.sqrt (q : ℝ) *
              (((k : ℝ)⁻¹ + ((q - k : ℕ) : ℝ)⁻¹) * Real.sqrt (Nat.gcd k g : ℝ)) := by
        intro k hk
        obtain ⟨hk1, hkq⟩ := Finset.mem_Ico.mp hk
        have hif := intervalFourier_norm_le_reciprocals (q := q) (L : ℤ) N k (by omega) hkq
        have hweil := completeKloosterman_weil_bound q (-(k : ZMod q)) α
        have hval : (-(k : ZMod q)).val = q - k := by
          have h1 : (-(k : ZMod q)) = ((q - k : ℕ) : ZMod q) := by
            have : ((k : ZMod q) + ((q - k : ℕ) : ZMod q)) = 0 := by
              rw [← Nat.cast_add, Nat.add_sub_of_le hkq.le, ZMod.natCast_self]
            exact (eq_neg_of_add_eq_zero_right this).symm
          rw [h1, ZMod.val_natCast_of_lt (by omega)]
        have hgcd_eq : Nat.gcd (Nat.gcd (-(k : ZMod q)).val α.natAbs) q = Nat.gcd k g := by
          rw [hval, Nat.gcd_assoc]; exact gcd_sub_right_of_dvd hkq.le hgq
        rw [hgcd_eq, Real.sqrt_mul (Nat.cast_nonneg _)] at hweil
        calc _ ≤ _ := mul_le_mul hif hweil (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hrefl :
          ∑ k ∈ Finset.Ico 1 q, (((k : ℝ)⁻¹ + ((q - k : ℕ) : ℝ)⁻¹) * Real.sqrt (Nat.gcd k g : ℝ)) =
            2 * ∑ k ∈ Finset.Ico 1 q, (k : ℝ)⁻¹ * Real.sqrt (Nat.gcd k g : ℝ) := by
        simp_rw [add_mul]; rw [Finset.sum_add_distrib]
        have heq : ∑ k ∈ Finset.Ico 1 q, ((q - k : ℕ) : ℝ)⁻¹ * Real.sqrt (Nat.gcd k g : ℝ) =
            ∑ k ∈ Finset.Ico 1 q, ((q - k : ℕ) : ℝ)⁻¹ * Real.sqrt (Nat.gcd (q - k) g : ℝ) :=
          Finset.sum_congr rfl fun k hk => by rw [gcd_sub_right_of_dvd (Finset.mem_Ico.mp hk).2.le hgq]
        have hsr := Finset.sum_Ico_reflect (fun n : ℕ => (n : ℝ)⁻¹ * Real.sqrt (Nat.gcd n g : ℝ)) 1
          (m := q) (n := q) (by omega)
        simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel_right] at hsr
        rw [heq, hsr]; ring
      have hqne : (q : ℝ) ≠ 0 := by positivity
      calc
        _ ≤ (q : ℝ)⁻¹ * ∑ k ∈ Finset.Ico 1 q,
              (q : ℝ) * ((Nat.divisors q).card : ℝ) * Real.sqrt (q : ℝ) *
              (((k : ℝ)⁻¹ + ((q - k : ℕ) : ℝ)⁻¹) * Real.sqrt (Nat.gcd k g : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
        _ = ((Nat.divisors q).card : ℝ) * Real.sqrt (q : ℝ) *
              (2 * ∑ k ∈ Finset.Ico 1 q, (k : ℝ)⁻¹ * Real.sqrt (Nat.gcd k g : ℝ)) := by
            rw [← Finset.mul_sum, hrefl]; field_simp [hqne]
        _ ≤ ((Nat.divisors q).card : ℝ) * Real.sqrt (q : ℝ) *
              (2 * (((Nat.divisors q).card : ℝ) * (Real.log (q : ℝ) + 1))) := by
            gcongr; exact sum_Ico_sqrt_gcd_div_le q g hq hgq
        _ = _ := by ring
    calc
      _ ≤ (q : ℝ)⁻¹ * (‖intervalFourier q (L : ℤ) N 0‖ * ‖completeKloosterman q 0 α‖ +
          ∑ k ∈ Finset.Ico 1 q,
            ‖intervalFourier q (L : ℤ) N (k : ZMod q)‖ * ‖completeKloosterman q (-(k : ZMod q)) α‖) :=
          mul_le_mul_of_nonneg_left hstep1 (by positivity)
      _ = (q : ℝ)⁻¹ * (‖intervalFourier q (L : ℤ) N 0‖ * ‖completeKloosterman q 0 α‖) +
          (q : ℝ)⁻¹ * ∑ k ∈ Finset.Ico 1 q,
            ‖intervalFourier q (L : ℤ) N (k : ZMod q)‖ * ‖completeKloosterman q (-(k : ZMod q)) α‖ :=
          mul_add _ _ _
      _ ≤ _ := add_le_add hzero hnonzero

theorem incomplete_kloosterman_basic_linear (L R q : ℕ) (hq : 1 ≤ q) (α β : ℤ) :
    ‖∑ x ∈ (Finset.Icc L R).filter (fun x => Nat.Coprime x q),
      eC ((((α * (invVal x q : ℤ) + β * (x : ℤ)) : ℤ) : ℝ) / (q : ℝ))‖ ≤
    ((Nat.divisors q).card : ℝ) * Real.sqrt ((Nat.gcd α.natAbs q : ℝ) * (q : ℝ)) *
      (((R + 1 - L : ℕ) : ℝ) / (q : ℝ) + 2 * (Real.log (q : ℝ) + 1)) := by
  have hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  by_cases hLR : R < L
  · rw [Finset.Icc_eq_empty (by omega), Finset.filter_empty, Finset.sum_empty, norm_zero]
    positivity
  · push Not at hLR
    have : NeZero q := ⟨by omega⟩
    set N : ℕ := R + 1 - L
    have hsum_eq :
        ∑ x ∈ (Finset.Icc L R).filter (fun x => Nat.Coprime x q),
            eC ((((α * (invVal x q : ℤ) + β * (x : ℤ)) : ℤ) : ℝ) / (q : ℝ)) =
          (q : ℂ)⁻¹ * ∑ u : ZMod q,
            intervalFourier q (L : ℤ) N u * completeKloosterman q ((β : ZMod q) - u) α := by
      have h1 :
          ∑ x ∈ (Finset.Icc L R).filter (fun x => Nat.Coprime x q),
              eC ((((α * (invVal x q : ℤ) + β * (x : ℤ)) : ℤ) : ℝ) / (q : ℝ)) =
            ∑ j ∈ Finset.range N,
              ZMod.stdAddChar ((β : ZMod q) * (((L : ℤ) : ZMod q) + (j : ZMod q))) *
              reciprocalPhase q α (((L : ℤ) : ZMod q) + (j : ZMod q)) := by
        rw [Finset.sum_filter]
        refine (Finset.sum_bij (fun j _ => L + j)
          (fun j hj => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
          (fun _ _ _ _ h => by omega)
          (fun x hx => ⟨x - L, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hx; omega),
            by have := Finset.mem_Icc.mp hx; omega⟩)
          (fun j _ => ?_)).symm
        have hcast : (((L : ℤ) : ZMod q) + (j : ZMod q)) = ((L + j : ℕ) : ZMod q) := by push_cast; ring
        rw [hcast, reciprocalPhase_nat_eq]
        by_cases hcop : Nat.Coprime (L + j) q
        · rw [ite_eq_left hcop, ite_eq_left hcop]
          have hlin : (β : ZMod q) * ((L + j : ℕ) : ZMod q) = ((β * ((L + j : ℕ) : ℤ) : ℤ) : ZMod q) := by
            push_cast; ring
          rw [hlin, stdAddChar_int_eq_eC, ← eC_add]; congr 1; push_cast; ring
        · rw [ite_eq_right hcop, ite_eq_right hcop, mul_zero]
      have h2 :
          ∑ j ∈ Finset.range N,
              ZMod.stdAddChar ((β : ZMod q) * (((L : ℤ) : ZMod q) + (j : ZMod q))) *
              reciprocalPhase q α (((L : ℤ) : ZMod q) + (j : ZMod q)) =
            (q : ℂ)⁻¹ * ∑ m : ZMod q,
              intervalFourier q (L : ℤ) N (m + (β : ZMod q)) * completeKloosterman q (-m) α := by
        have hstep : ∀ j ∈ Finset.range N,
            ZMod.stdAddChar ((β : ZMod q) * (((L : ℤ) : ZMod q) + (j : ZMod q))) *
              reciprocalPhase q α (((L : ℤ) : ZMod q) + (j : ZMod q)) =
            (q : ℂ)⁻¹ * ∑ m : ZMod q,
              ZMod.stdAddChar ((m + (β : ZMod q)) * (((L : ℤ) : ZMod q) + (j : ZMod q))) *
              completeKloosterman q (-m) α := by
          intro j _
          rw [reciprocalPhase_fourier, mul_left_comm]
          apply congrArg ((q : ℂ)⁻¹ * ·)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← mul_assoc, ← AddChar.map_add_eq_mul]
          exact congrArg (fun a => ZMod.stdAddChar a * completeKloosterman q (-m) α) (by ring)
        rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, Finset.sum_comm]
        apply congrArg ((q : ℂ)⁻¹ * ·)
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.sum_mul]; rfl
      rw [h1, h2]
      apply congrArg ((q : ℂ)⁻¹ * ·)
      refine Fintype.sum_equiv (Equiv.addRight (β : ZMod q)) _ _ fun m => ?_
      have hsub : (β : ZMod q) - (m + (β : ZMod q)) = -m := by ring
      change intervalFourier q (L : ℤ) N (m + (β : ZMod q)) * completeKloosterman q (-m) α =
        intervalFourier q (L : ℤ) N (m + (β : ZMod q)) *
          completeKloosterman q ((β : ZMod q) - (m + (β : ZMod q))) α
      rw [hsub]
    rw [hsum_eq, norm_mul, norm_inv, Complex.norm_natCast]
    set B : ℝ := ((Nat.divisors q).card : ℝ) * Real.sqrt ((Nat.gcd α.natAbs q : ℝ) * (q : ℝ))
    have hkl_le : ∀ u : ZMod q, ‖completeKloosterman q ((β : ZMod q) - u) α‖ ≤ B := by
      intro u
      refine (completeKloosterman_weil_bound q ((β : ZMod q) - u) α).trans ?_
      have hgcd_le : Nat.gcd (Nat.gcd ((β : ZMod q) - u).val α.natAbs) q ≤ Nat.gcd α.natAbs q :=
        Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega))
          (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_right _ _))
      dsimp [B]; gcongr
    have hL1 : (q : ℝ)⁻¹ * ∑ u : ZMod q, ‖intervalFourier q (L : ℤ) N u‖ ≤
        (N : ℝ) / (q : ℝ) + 2 * (Real.log (q : ℝ) + 1) := by
      rw [sum_zmod_eq_range_real q, Finset.sum_range_eq_add_Ico _ (by omega : 0 < q), mul_add]
      have h0 : (q : ℝ)⁻¹ * ‖intervalFourier q (L : ℤ) N ((0 : ℕ) : ZMod q)‖ ≤ (N : ℝ) / (q : ℝ) := by
        rw [Nat.cast_zero, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (intervalFourier_norm_le_length _ _ _) (by positivity)
      have hqne : (q : ℝ) ≠ 0 := by positivity
      have hpos : (q : ℝ)⁻¹ * ∑ k ∈ Finset.Ico 1 q, ‖intervalFourier q (L : ℤ) N (k : ZMod q)‖ ≤
          2 * (Real.log (q : ℝ) + 1) := by
        calc
          _ ≤ (q : ℝ)⁻¹ * ∑ k ∈ Finset.Ico 1 q, (q : ℝ) * ((k : ℝ)⁻¹ + ((q - k : ℕ) : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk =>
                intervalFourier_norm_le_reciprocals (L : ℤ) N k
                  (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2) (by positivity)
          _ = 2 * ∑ k ∈ Finset.Ico 1 q, (k : ℝ)⁻¹ := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib]
              have hsr := Finset.sum_Ico_reflect (fun n : ℕ => (n : ℝ)⁻¹) 1 (m := q) (n := q) (by omega)
              simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel_right] at hsr
              rw [hsr]; field_simp [hqne]; ring
          _ ≤ 2 * (Real.log (q : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left (sum_Ico_inv_le_log_add_one q) (by norm_num)
      exact add_le_add h0 hpos
    calc
      _ ≤ (q : ℝ)⁻¹ * ∑ u : ZMod q, ‖intervalFourier q (L : ℤ) N u‖ * B :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hkl_le u) (norm_nonneg _))) (by positivity)
      _ = B * ((q : ℝ)⁻¹ * ∑ u : ZMod q, ‖intervalFourier q (L : ℤ) N u‖) := by rw [← Finset.sum_mul]; ring
      _ ≤ B * ((N : ℝ) / (q : ℝ) + 2 * (Real.log (q : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hL1 (by positivity)

end KloostermanCore

private lemma modEq_coprime_iff {a b m : ℕ} (h : a ≡ b [MOD m]) :
    Nat.Coprime a m ↔ Nat.Coprime b m := by
  unfold Nat.Coprime; rw [h.gcd_eq]

private lemma coprime_invVal {a n : ℕ} (hn : 1 ≤ n) (ha : Nat.Coprime a n) :
    Nat.Coprime (invVal a n) n := by
  obtain ⟨z, hz⟩ := Nat.modEq_iff_dvd.mp (invVal_mul_modEq hn ha)
  refine Nat.coprime_of_dvd fun p hp hpi hpn => ?_
  have h1 : (p : ℤ) ∣ ((a * invVal a n : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hpi a)
  have h2 : (p : ℤ) ∣ (n : ℤ) * z := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpn) z
  have h3 : (1 : ℤ) = ((a * invVal a n : ℕ) : ℤ) + (n : ℤ) * z := by
    have hz' : (1 : ℤ) - ((a * invVal a n : ℕ) : ℤ) = (n : ℤ) * z := by simpa using hz
    linarith only [hz']
  have h4 : (p : ℤ) ∣ (1 : ℤ) := by rw [h3]; exact dvd_add h1 h2
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using h4))

private lemma eC_crt_inv_split {x h₁ γ₁ : ℕ} (hh₁ : 1 ≤ h₁) (hγ₁ : 1 ≤ γ₁)
    (hcop : Nat.Coprime h₁ γ₁) (hx : Nat.Coprime x (h₁ * γ₁)) (α : ℤ) :
    eC (((α * (invVal x (h₁ * γ₁) : ℤ) : ℤ) : ℝ) / ((h₁ * γ₁ : ℕ) : ℝ)) =
      eC (((α * (invVal (x * γ₁) h₁ : ℤ) : ℤ) : ℝ) / (h₁ : ℝ)) *
        eC (((α * (invVal (x * h₁) γ₁ : ℤ) : ℤ) : ℝ) / (γ₁ : ℝ)) := by
  by_cases hx0 : x = 0
  · subst hx0
    have hmul1 : h₁ * γ₁ = 1 := by simpa using hx
    have hh1 : h₁ = 1 := Nat.eq_one_of_mul_eq_one_right hmul1
    have hg1 : γ₁ = 1 := Nat.eq_one_of_mul_eq_one_left hmul1
    subst hh1; subst hg1
    have hinv : invVal 0 1 = 0 := by have := invVal_lt (m := 0) (n := 1) le_rfl; omega
    simp [hinv, eC_zero]
  · obtain ⟨k, hk⟩ := crt_inv_split (by omega : 1 ≤ x) hh₁ hγ₁ hcop hx
    rw [← eC_add]
    apply eC_eq_of_int_sub (k := α * k)
    have h1 : (α : ℝ) * ((invVal x (h₁ * γ₁) : ℝ) / ((h₁ * γ₁ : ℕ) : ℝ) -
        (invVal (x * h₁) γ₁ : ℝ) / (γ₁ : ℝ) - (invVal (x * γ₁) h₁ : ℝ) / (h₁ : ℝ)) =
        (α : ℝ) * (k : ℝ) := by rw [hk]
    have h2 : (α : ℝ) * (invVal x (h₁ * γ₁) : ℝ) / ((h₁ : ℝ) * (γ₁ : ℝ)) -
        ((α : ℝ) * (invVal (x * γ₁) h₁ : ℝ) / (h₁ : ℝ) +
          (α : ℝ) * (invVal (x * h₁) γ₁ : ℝ) / (γ₁ : ℝ)) =
        (α : ℝ) * ((invVal x (h₁ * γ₁) : ℝ) / ((h₁ : ℝ) * (γ₁ : ℝ)) -
          (invVal (x * h₁) γ₁ : ℝ) / (γ₁ : ℝ) - (invVal (x * γ₁) h₁ : ℝ) / (h₁ : ℝ)) := by ring
    push_cast at h1 ⊢
    linarith only [h1, h2]

private lemma modEq_and_modEq_iff (m₁ m₂ : ℕ) (v₁ v₂ : ℤ) :
    (∀ x : ℤ, ¬ (x ≡ v₁ [ZMOD (m₁ : ℤ)] ∧ x ≡ v₂ [ZMOD (m₂ : ℤ)])) ∨
    ∃ w : ℤ, ∀ x : ℤ,
      (x ≡ v₁ [ZMOD (m₁ : ℤ)] ∧ x ≡ v₂ [ZMOD (m₂ : ℤ)]) ↔
        x ≡ w [ZMOD (Nat.lcm m₁ m₂ : ℤ)] := by
  by_cases hcompat : v₁ ≡ v₂ [ZMOD (Nat.gcd m₁ m₂ : ℤ)]
  · right
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hcompat
    have hbez : (Nat.gcd m₁ m₂ : ℤ) = (m₁ : ℤ) * Nat.gcdA m₁ m₂ + (m₂ : ℤ) * Nat.gcdB m₁ m₂ :=
      Nat.gcd_eq_gcd_ab m₁ m₂
    set w : ℤ := v₁ + (m₁ : ℤ) * Nat.gcdA m₁ m₂ * t
    have hw1 : w ≡ v₁ [ZMOD (m₁ : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨-(Nat.gcdA m₁ m₂ * t), by dsimp [w]; ring⟩
    have hw2 : w ≡ v₂ [ZMOD (m₂ : ℤ)] := by
      refine Int.modEq_iff_dvd.mpr ⟨Nat.gcdB m₁ m₂ * t, ?_⟩
      have hmul : (Nat.gcd m₁ m₂ : ℤ) * t =
          (m₁ : ℤ) * Nat.gcdA m₁ m₂ * t + (m₂ : ℤ) * Nat.gcdB m₁ m₂ * t := by rw [hbez]; ring
      dsimp [w]; linarith only [ht, hmul]
    refine ⟨w, fun x => ⟨fun ⟨h1, h2⟩ => ?_, fun h =>
      ⟨(h.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left m₁ m₂))).trans hw1,
       (h.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right m₁ m₂))).trans hw2⟩⟩⟩
    exact Int.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr (Nat.lcm_dvd
      (Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp (h1.trans hw1.symm)))
      (Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp (h2.trans hw2.symm)))))
  · left
    intro x ⟨h1, h2⟩
    exact hcompat ((h1.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left m₁ m₂))).symm.trans
      (h2.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right m₁ m₂))))

private lemma filter_Icc_modEq_eq_image (L R K : ℕ) (hK : 1 ≤ K) (w : ℤ)
    (hne : ((Finset.Icc L R).filter (fun x : ℕ => (x : ℤ) ≡ w [ZMOD (K : ℤ)])).Nonempty) :
    ∃ (x₀ M : ℕ), 1 ≤ M ∧ L ≤ x₀ ∧ x₀ ≤ R ∧ (x₀ : ℤ) ≡ w [ZMOD (K : ℤ)] ∧
      ((M : ℝ) ≤ ((R + 1 - L : ℕ) : ℝ) / (K : ℝ) + 1) ∧
      (Finset.Icc L R).filter (fun x : ℕ => (x : ℤ) ≡ w [ZMOD (K : ℤ)]) =
        (Finset.range M).image (fun j => x₀ + K * j) := by
  set S := (Finset.Icc L R).filter (fun x : ℕ => (x : ℤ) ≡ w [ZMOD (K : ℤ)])
  set x₀ := S.min' hne
  obtain ⟨hx₀I, hx₀w⟩ := Finset.mem_filter.mp (S.min'_mem hne)
  obtain ⟨hLx₀, hx₀R⟩ := Finset.mem_Icc.mp hx₀I
  set M := (R - x₀) / K + 1
  refine ⟨x₀, M, Nat.succ_pos _, hLx₀, hx₀R, hx₀w, ?_, ?_⟩
  · have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hmul : ((R - x₀) / K) * K ≤ R + 1 - L :=
      (Nat.div_mul_le_self (R - x₀) K).trans (by omega)
    have hdiv : (((R - x₀) / K : ℕ) : ℝ) ≤ ((R + 1 - L : ℕ) : ℝ) / (K : ℝ) :=
      (le_div_iff₀ hKpos).mpr (by exact_mod_cast hmul)
    dsimp [M]; push_cast; linarith only [hdiv]
  · ext x
    simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hLx, hxR⟩, hxw⟩
      have hx₀le : x₀ ≤ x := S.min'_le x (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hLx, hxR⟩, hxw⟩)
      have hdiff : (K : ℤ) ∣ (x : ℤ) - (x₀ : ℤ) := Int.modEq_iff_dvd.mp (hx₀w.trans hxw.symm)
      obtain ⟨j, hj⟩ := Int.natCast_dvd_natCast.mp ((show ((x - x₀ : ℕ) : ℤ) = (x : ℤ) - (x₀ : ℤ) by omega) ▸ hdiff)
      have hjle : j ≤ (R - x₀) / K := (Nat.le_div_iff_mul_le hK).mpr (by rw [mul_comm]; omega)
      exact ⟨j, by omega, by omega⟩
    · rintro ⟨j, hjM, rfl⟩
      have hKj : K * j ≤ R - x₀ := (Nat.mul_le_mul_left K (by omega : j ≤ (R - x₀) / K)).trans (Nat.mul_div_le _ _)
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      exact (Int.modEq_iff_dvd.mpr ⟨-(j : ℤ), by push_cast; ring⟩).trans hx₀w

private lemma single_prog_reduce (L R h₁ γ₁ K r : ℕ)
    (hh₁ : 1 ≤ h₁) (hγ₁ : 1 ≤ γ₁) (hK : 1 ≤ K)
    (hcop_hγ : Nat.Coprime h₁ γ₁) (hh₁K : h₁ ∣ K) (hKγ : Nat.Coprime K γ₁)
    (hr : Nat.Coprime r h₁) (w α β : ℤ)
    (hw_r : ∀ x : ℕ, (x : ℤ) ≡ w [ZMOD (K : ℤ)] → x ≡ r [MOD h₁])
    (hne : ((Finset.Icc L R).filter (fun x : ℕ => (x : ℤ) ≡ w [ZMOD (K : ℤ)])).Nonempty) :
    ∃ (j₀ M : ℕ) (α' β' : ℤ),
      1 ≤ M ∧
      ((M : ℝ) ≤ ((R + 1 - L : ℕ) : ℝ) / (K : ℝ) + 1) ∧
      Nat.gcd α'.natAbs γ₁ = Nat.gcd α.natAbs γ₁ ∧
      (β = 0 → β' = 0) ∧
      ‖∑ x ∈ (Finset.Icc L R).filter (fun x : ℕ =>
          (x : ℤ) ≡ w [ZMOD (K : ℤ)] ∧ Nat.Coprime x (h₁ * γ₁)),
        eC ((((α * (invVal x (h₁ * γ₁) : ℤ) + β * (x : ℤ)) : ℤ) : ℝ) / ((h₁ * γ₁ : ℕ) : ℝ))‖ =
      ‖∑ y ∈ (Finset.Icc j₀ (j₀ + M - 1)).filter (fun y => Nat.Coprime y γ₁),
        eC ((((α' * (invVal y γ₁ : ℤ) + β' * (y : ℤ)) : ℤ) : ℝ) / (γ₁ : ℝ))‖ := by
  obtain ⟨x₀, M, hM1, _, _, _, hMle, himg⟩ := filter_Icc_modEq_eq_image L R K hK w hne
  set K_inv := invVal K γ₁
  set j₀ := (K_inv * x₀) % γ₁
  set c_inv := invVal (K * h₁) γ₁
  set qK : ℕ := K / h₁
  set α' : ℤ := α * (c_inv : ℤ)
  set β' : ℤ := β * (qK : ℤ)
  have hc_cop : Nat.Coprime c_inv γ₁ := coprime_invVal hγ₁ (hKγ.mul_left hcop_hγ)
  refine ⟨j₀, M, α', β', hM1, hMle,
    by rw [Int.natAbs_mul, Int.natAbs_natCast]; exact hc_cop.gcd_mul_right_cancel α.natAbs,
    fun hb => by simp [β', hb], ?_⟩
  set C : ℂ := eC (((α * (invVal (r * γ₁) h₁ : ℤ) : ℤ) : ℝ) / (h₁ : ℝ)) *
    eC (((β * (x₀ : ℤ) : ℤ) : ℝ) / ((h₁ * γ₁ : ℕ) : ℝ) - ((β' * (j₀ : ℤ) : ℤ) : ℝ) / (γ₁ : ℝ))
  have hCnorm : ‖C‖ = 1 := by dsimp [C]; rw [norm_mul, norm_eC, norm_eC, one_mul]
  have hcong_y : ∀ j : ℕ, x₀ + K * j ≡ K * (j₀ + j) [MOD γ₁] := by
    intro j
    have h1 : K * (j₀ + j) ≡ K * (K_inv * x₀ + j) [MOD γ₁] := ((Nat.mod_modEq _ _).add_right j).mul_left K
    have h2 : (K * K_inv) * x₀ + K * j ≡ 1 * x₀ + K * j [MOD γ₁] :=
      ((invVal_mul_modEq hγ₁ hKγ).mul_right x₀).add_right (K * j)
    rw [one_mul] at h2
    exact (h1.trans ((show K * (K_inv * x₀ + j) = (K * K_inv) * x₀ + K * j by ring) ▸ h2)).symm
  have hcop_iff : ∀ j ∈ Finset.range M,
      Nat.Coprime (x₀ + K * j) (h₁ * γ₁) ↔ Nat.Coprime (j₀ + j) γ₁ := by
    intro j hj
    have hmem : x₀ + K * j ∈ (Finset.Icc L R).filter (fun x : ℕ => (x : ℤ) ≡ w [ZMOD (K : ℤ)]) := by
      rw [himg]; exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
    have hxw : ((x₀ + K * j : ℕ) : ℤ) ≡ w [ZMOD (K : ℤ)] := (Finset.mem_filter.mp hmem).2
    have hxh₁ : Nat.Coprime (x₀ + K * j) h₁ := (modEq_coprime_iff (hw_r _ hxw)).mpr hr
    rw [Nat.coprime_mul_iff_right, and_iff_right hxh₁,
      modEq_coprime_iff (hcong_y j), Nat.coprime_mul_iff_left, and_iff_right hKγ]
  have hsum_eq :
      ∑ x ∈ (Finset.Icc L R).filter (fun x : ℕ =>
          (x : ℤ) ≡ w [ZMOD (K : ℤ)] ∧ Nat.Coprime x (h₁ * γ₁)),
        eC ((((α * (invVal x (h₁ * γ₁) : ℤ) + β * (x : ℤ)) : ℤ) : ℝ) / ((h₁ * γ₁ : ℕ) : ℝ)) =
      C * ∑ y ∈ (Finset.Icc j₀ (j₀ + M - 1)).filter (fun y => Nat.Coprime y γ₁),
        eC ((((α' * (invVal y γ₁ : ℤ) + β' * (y : ℤ)) : ℤ) : ℝ) / (γ₁ : ℝ)) := by
    have hfilt1 :
        (Finset.Icc L R).filter (fun x : ℕ => (x : ℤ) ≡ w [ZMOD (K : ℤ)] ∧ Nat.Coprime x (h₁ * γ₁)) =
          ((Finset.Icc L R).filter (fun x : ℕ => (x : ℤ) ≡ w [ZMOD (K : ℤ)])).filter
            (fun x => Nat.Coprime x (h₁ * γ₁)) := by ext x; simp only [Finset.mem_filter]; tauto
    rw [hfilt1, himg, Finset.mul_sum]
    refine (Finset.sum_bij (fun y _ => x₀ + K * (y - j₀)) ?_ ?_ ?_ ?_).symm
    · intro y hy
      obtain ⟨hyI, hycop⟩ := Finset.mem_filter.mp hy
      obtain ⟨hy1, hy2⟩ := Finset.mem_Icc.mp hyI
      have hjmem : y - j₀ ∈ Finset.range M := Finset.mem_range.mpr (by omega)
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨y - j₀, hjmem, rfl⟩, ?_⟩
      rw [hcop_iff (y - j₀) hjmem, show j₀ + (y - j₀) = y by omega]; exact hycop
    · intro y₁ hy₁ y₂ hy₂ heq
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy₁).1).1
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy₂).1).1
      have := Nat.eq_of_mul_eq_mul_left hK (by omega : K * (y₁ - j₀) = K * (y₂ - j₀)); omega
    · intro x hx
      obtain ⟨hximg, hxcop⟩ := Finset.mem_filter.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hximg
      have hjlt := Finset.mem_range.mp hj
      exact ⟨j₀ + j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        (hcop_iff j hj).mp hxcop⟩, by simp⟩
    · intro y hy
      obtain ⟨hyI, hycop⟩ := Finset.mem_filter.mp hy
      obtain ⟨hy1, hy2⟩ := Finset.mem_Icc.mp hyI
      set j := y - j₀
      have hyj : j₀ + j = y := by omega
      have hjmem : j ∈ Finset.range M := Finset.mem_range.mpr (by omega)
      have hxcop : Nat.Coprime (x₀ + K * j) (h₁ * γ₁) := by rw [hcop_iff j hjmem, hyj]; exact hycop
      have hmem : x₀ + K * j ∈ (Finset.Icc L R).filter (fun x : ℕ => (x : ℤ) ≡ w [ZMOD (K : ℤ)]) := by
        rw [himg]; exact Finset.mem_image.mpr ⟨j, hjmem, rfl⟩
      have hxw : ((x₀ + K * j : ℕ) : ℤ) ≡ w [ZMOD (K : ℤ)] := (Finset.mem_filter.mp hmem).2
      have hxr : x₀ + K * j ≡ r [MOD h₁] := hw_r _ hxw
      have hsplit_add :
          eC ((((α * (invVal (x₀ + K * j) (h₁ * γ₁) : ℤ) + β * ((x₀ + K * j : ℕ) : ℤ)) : ℤ) : ℝ) /
            ((h₁ * γ₁ : ℕ) : ℝ)) =
          eC (((α * (invVal (x₀ + K * j) (h₁ * γ₁) : ℤ) : ℤ) : ℝ) / ((h₁ * γ₁ : ℕ) : ℝ)) *
            eC (((β * ((x₀ + K * j : ℕ) : ℤ) : ℤ) : ℝ) / ((h₁ * γ₁ : ℕ) : ℝ)) := by
        rw [← eC_add]; congr 1; push_cast; ring
      rw [hsplit_add, eC_crt_inv_split hh₁ hγ₁ hcop_hγ hxcop α,
        invVal_eq_of_modEq (hxr.mul_right γ₁)]
      have hpart2 :
          eC (((α * (invVal ((x₀ + K * j) * h₁) γ₁ : ℤ) : ℤ) : ℝ) / (γ₁ : ℝ)) =
            eC (((α' * (invVal y γ₁ : ℤ) : ℤ) : ℝ) / (γ₁ : ℝ)) := by
        have h1 : (x₀ + K * j) * h₁ ≡ (K * h₁) * y [MOD γ₁] := by
          have := (hcong_y j).mul_right h₁; rw [hyj] at this
          simpa only [mul_assoc, mul_comm y h₁, mul_left_comm] using this
        rw [invVal_eq_of_modEq h1]
        obtain ⟨z, hz⟩ := Nat.modEq_iff_dvd.mp (invVal_mul_mod hγ₁ (hKγ.mul_left hcop_hγ) hycop).symm
        apply eC_eq_of_int_sub (k := α * z)
        have hγ0 : (γ₁ : ℝ) ≠ 0 := by positivity
        have hzR : (invVal ((K * h₁) * y) γ₁ : ℝ) - (c_inv : ℝ) * (invVal y γ₁ : ℝ) =
            (γ₁ : ℝ) * (z : ℝ) := by exact_mod_cast hz
        dsimp [α']; push_cast; field_simp [hγ0]
        linarith only [congrArg (fun t => (α : ℝ) * t) hzR]
      have hpart3 :
          eC (((β * ((x₀ + K * j : ℕ) : ℤ) : ℤ) : ℝ) / ((h₁ * γ₁ : ℕ) : ℝ)) =
            eC (((β * (x₀ : ℤ) : ℤ) : ℝ) / ((h₁ * γ₁ : ℕ) : ℝ) - ((β' * (j₀ : ℤ) : ℤ) : ℝ) / (γ₁ : ℝ)) *
            eC (((β' * (y : ℤ) : ℤ) : ℝ) / (γ₁ : ℝ)) := by
        rw [← eC_add]; congr 1
        have hh0 : (h₁ : ℝ) ≠ 0 := by positivity
        have hγ0 : (γ₁ : ℝ) ≠ 0 := by positivity
        have hKR : (K : ℝ) = (h₁ : ℝ) * (qK : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hh₁K).symm
        have hyR : (y : ℝ) = (j₀ : ℝ) + (j : ℝ) := by exact_mod_cast hyj.symm
        dsimp [β']; push_cast; rw [hKR, hyR]; field_simp [hh0, hγ0]; ring
      have hlast :
          eC ((((α' * (invVal y γ₁ : ℤ) + β' * (y : ℤ)) : ℤ) : ℝ) / (γ₁ : ℝ)) =
            eC (((α' * (invVal y γ₁ : ℤ) : ℤ) : ℝ) / (γ₁ : ℝ)) *
            eC (((β' * (y : ℤ) : ℤ) : ℝ) / (γ₁ : ℝ)) := by rw [← eC_add]; congr 1; push_cast; ring
      rw [hpart2, hpart3, hlast]; dsimp [C]; ring
  rw [hsum_eq, norm_mul, hCnorm, one_mul]

private lemma ap_single_d_bound
    (L R k γ d : ℕ) (hk : 1 ≤ k) (hγ : 1 ≤ γ) (hd : 1 ≤ d) (v α β : ℤ)
    (B : ℝ) (hB_nn : 0 ≤ B)
    (hstep : ∀ (j₀ M : ℕ) (α' β' : ℤ), 1 ≤ M →
      ((M : ℝ) ≤ ((R + 1 - L : ℕ) : ℝ) / (((k * (gcdInfty k γ / Nat.gcd k γ) : ℕ) : ℝ)) + 1) →
      Nat.gcd α'.natAbs (γ / gcdInfty k γ) = Nat.gcd α.natAbs (γ / gcdInfty k γ) →
      (β = 0 → β' = 0) →
      ‖∑ y ∈ (Finset.Icc j₀ (j₀ + M - 1)).filter (fun y => Nat.Coprime y (γ / gcdInfty k γ)),
        eC ((((α' * (invVal y (γ / gcdInfty k γ) : ℤ) + β' * (y : ℤ)) : ℤ) : ℝ) /
          ((γ / gcdInfty k γ : ℕ) : ℝ))‖ ≤ B) :
    ‖∑ x ∈ ((Finset.Icc L R).filter (fun x : ℕ => (x : ℤ) ≡ v [ZMOD (k : ℤ)] ∧ Nat.Coprime x γ)).filter
        (fun x => d ∣ x),
      eC ((((α * (invVal x γ : ℤ) + β * (x : ℤ)) : ℤ) : ℝ) / (γ : ℝ))‖ ≤
    ((gcdInfty k γ / Nat.gcd k γ : ℕ) : ℝ) * B := by
  set h := Nat.gcd k γ
  set h₁ := gcdInfty k γ
  set γ₁ := γ / h₁
  have hh_pos : 1 ≤ h := Nat.gcd_pos_of_pos_left γ (by omega)
  have hh₁_pos : 1 ≤ h₁ := gcdInfty_pos hγ
  have hh_dvd_h₁ : h ∣ h₁ := gcd_dvd_gcdInfty hγ
  have hq_pos : 1 ≤ h₁ / h := Nat.div_pos (Nat.le_of_dvd hh₁_pos hh_dvd_h₁) hh_pos
  have hhq : h * (h₁ / h) = h₁ := Nat.mul_div_cancel' hh_dvd_h₁
  have hγ₁_pos : 1 ≤ γ₁ := Nat.div_pos (Nat.le_of_dvd (by omega) (gcdInfty_dvd k γ)) hh₁_pos
  have hh₁γ₁ : h₁ * γ₁ = γ := gcdInfty_mul_div k γ
  have hcop_hγ : Nat.Coprime h₁ γ₁ := gcdInfty_coprime_div hγ
  have hcop_kγ : Nat.Coprime k γ₁ := coprime_div_gcdInfty hk hγ
  have hgcd_kh₁ : Nat.gcd k h₁ = h :=
    Nat.dvd_antisymm (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (gcdInfty_dvd k γ)))
      (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hh_dvd_h₁)
  have hlcm_kh₁ : Nat.lcm k h₁ = k * (h₁ / h) := by
    have hmul := Nat.gcd_mul_lcm k h₁; rw [hgcd_kh₁] at hmul
    exact Nat.eq_of_mul_eq_mul_left hh_pos (hmul.trans (by calc k * h₁ = k * (h * (h₁ / h)) := by rw [hhq]
      _ = h * (k * (h₁ / h)) := by ring))
  by_cases hdγ : Nat.Coprime d γ
  · set v₀ : ℕ := (v % (h : ℤ)).toNat
    have hv₀_eq : (v₀ : ℤ) = v % (h : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg v (by omega))
    have hv₀_lt : v₀ < h := by have := Int.emod_lt_of_pos v (by omega : (0 : ℤ) < (h : ℤ)); omega
    have hv₀_mod : (v₀ : ℤ) ≡ v [ZMOD (h : ℤ)] := by rw [hv₀_eq]; exact Int.mod_modEq v (h : ℤ)
    set Sd := ((Finset.Icc L R).filter (fun x : ℕ => (x : ℤ) ≡ v [ZMOD (k : ℤ)] ∧ Nat.Coprime x γ)).filter
      (fun x => d ∣ x)
    have hpart :
        ∑ x ∈ Sd, eC ((((α * (invVal x γ : ℤ) + β * (x : ℤ)) : ℤ) : ℝ) / (γ : ℝ)) =
          ∑ t ∈ Finset.range (h₁ / h),
            ∑ x ∈ Sd.filter (fun x => x ≡ v₀ + h * t [MOD h₁]),
              eC ((((α * (invVal x γ : ℤ) + β * (x : ℤ)) : ℤ) : ℝ) / (γ : ℝ)) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext x
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        refine ⟨fun hx => ?_, fun ⟨_, _, hx, _⟩ => hx⟩
        have hxk := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1
        have hxh_nat : x ≡ v₀ [MOD h] := Int.natCast_modEq_iff.mp
          ((hxk.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left k γ))).trans hv₀_mod.symm)
        have hmodh : (x % h₁) % h = v₀ := by
          rw [Nat.mod_mod_of_dvd x hh_dvd_h₁, hxh_nat, Nat.mod_eq_of_lt hv₀_lt]
        set t := (x % h₁) / h
        have hxm : x % h₁ = v₀ + h * t := by
          have := Nat.mod_add_div (x % h₁) h
          rw [hmodh] at this; exact this.symm
        have ht_lt : t < h₁ / h := by
          have hxlt : x % h₁ < h * (h₁ / h) := by rw [hhq]; exact Nat.mod_lt x hh₁_pos
          exact Nat.lt_of_mul_lt_mul_left (by omega : h * t < h * (h₁ / h))
        refine ⟨t, ht_lt, hx, ?_⟩
        change x % h₁ = (v₀ + h * t) % h₁
        rw [hxm, Nat.mod_eq_of_lt (by rw [← hxm]; exact Nat.mod_lt x hh₁_pos)]
      · intro t₁ ht₁ t₂ ht₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro x hx₁ hx₂
        have hcong : v₀ + h * t₁ ≡ v₀ + h * t₂ [MOD h₁] :=
          (Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2
        have hlt1 : v₀ + h * t₁ < h₁ := by
          have h1 : h * t₁ + h = h * (t₁ + 1) := by ring
          have h2 : h * (t₁ + 1) ≤ h * (h₁ / h) := Nat.mul_le_mul_left h (Finset.mem_range.mp ht₁); omega
        have hlt2 : v₀ + h * t₂ < h₁ := by
          have h1 : h * t₂ + h = h * (t₂ + 1) := by ring
          have h2 : h * (t₂ + 1) ≤ h * (h₁ / h) := Nat.mul_le_mul_left h (Finset.mem_range.mp ht₂); omega
        change (v₀ + h * t₁) % h₁ = (v₀ + h * t₂) % h₁ at hcong
        rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hcong
        exact hne (Nat.eq_of_mul_eq_mul_left hh_pos (by omega))
    rw [hpart]
    calc
      _ ≤ ∑ t ∈ Finset.range (h₁ / h),
            ‖∑ x ∈ Sd.filter (fun x => x ≡ v₀ + h * t [MOD h₁]),
              eC ((((α * (invVal x γ : ℤ) + β * (x : ℤ)) : ℤ) : ℝ) / (γ : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ _t ∈ Finset.range (h₁ / h), B := by
          refine Finset.sum_le_sum fun t _ => ?_
          set r := v₀ + h * t
          by_cases hr : Nat.Coprime r h₁
          · rcases modEq_and_modEq_iff k h₁ v (r : ℤ) with hno1 | ⟨w₁, hw₁⟩
            · have hempty : Sd.filter (fun x => x ≡ r [MOD h₁]) = ∅ := Finset.filter_eq_empty_iff.mpr fun x hx hxr =>
                hno1 (x : ℤ) ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1, Int.natCast_modEq_iff.mpr hxr⟩
              rw [hempty, Finset.sum_empty, norm_zero]; exact hB_nn
            · rcases modEq_and_modEq_iff (Nat.lcm k h₁) d w₁ 0 with hno2 | ⟨w, hw⟩
              · have hempty : Sd.filter (fun x => x ≡ r [MOD h₁]) = ∅ := Finset.filter_eq_empty_iff.mpr fun x hx hxr =>
                  hno2 (x : ℤ) ⟨(hw₁ (x : ℤ)).mp ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1,
                      Int.natCast_modEq_iff.mpr hxr⟩,
                    Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr (Finset.mem_filter.mp hx).2)⟩
                rw [hempty, Finset.sum_empty, norm_zero]; exact hB_nn
              · set K := Nat.lcm (Nat.lcm k h₁) d
                have hK_pos : 1 ≤ K :=
                  Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.lcm_ne_zero (by omega) (by omega)) (by omega))
                have hlcm_dvd_K : Nat.lcm k h₁ ∣ K := Nat.dvd_lcm_left _ _
                have hh₁K : h₁ ∣ K := (Nat.dvd_lcm_right k h₁).trans hlcm_dvd_K
                have hKγ : Nat.Coprime K γ₁ := by
                  have h1 : Nat.Coprime (Nat.lcm k h₁) γ₁ :=
                    (hcop_kγ.mul_left hcop_hγ).coprime_dvd_left (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
                  have hdγ₁ : Nat.Coprime d γ₁ := hdγ.coprime_dvd_right (hh₁γ₁ ▸ dvd_mul_left γ₁ h₁)
                  exact (h1.mul_left hdγ₁).coprime_dvd_left (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
                have hfilt_eq :
                    Sd.filter (fun x => x ≡ r [MOD h₁]) =
                      (Finset.Icc L R).filter (fun x : ℕ => (x : ℤ) ≡ w [ZMOD (K : ℤ)] ∧ Nat.Coprime x (h₁ * γ₁)) := by
                  ext x; simp only [Sd, Finset.mem_filter, hh₁γ₁]
                  constructor
                  · rintro ⟨⟨⟨hxI, hxk, hxc⟩, hxd⟩, hxr⟩
                    exact ⟨hxI, (hw (x : ℤ)).mp ⟨(hw₁ (x : ℤ)).mp ⟨hxk, Int.natCast_modEq_iff.mpr hxr⟩,
                      Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hxd)⟩, hxc⟩
                  · rintro ⟨hxI, hxw, hxc⟩
                    obtain ⟨hx1, hx2⟩ := (hw (x : ℤ)).mpr hxw
                    obtain ⟨hxk, hxr⟩ := (hw₁ (x : ℤ)).mpr hx1
                    exact ⟨⟨⟨hxI, hxk, hxc⟩, Int.natCast_dvd_natCast.mp (Int.modEq_zero_iff_dvd.mp hx2)⟩,
                      Int.natCast_modEq_iff.mp hxr⟩
                have hw_r : ∀ x : ℕ, (x : ℤ) ≡ w [ZMOD (K : ℤ)] → x ≡ r [MOD h₁] := fun x hxw =>
                  Int.natCast_modEq_iff.mp ((hw₁ (x : ℤ)).mpr ((hw (x : ℤ)).mpr hxw).1).2
                rw [hfilt_eq]
                by_cases hne : ((Finset.Icc L R).filter (fun x : ℕ => (x : ℤ) ≡ w [ZMOD (K : ℤ)])).Nonempty
                · have hγeq : ∑ x ∈ (Finset.Icc L R).filter (fun x : ℕ => (x : ℤ) ≡ w [ZMOD (K : ℤ)] ∧ Nat.Coprime x (h₁ * γ₁)),
                        eC ((((α * (invVal x γ : ℤ) + β * (x : ℤ)) : ℤ) : ℝ) / (γ : ℝ)) =
                      ∑ x ∈ (Finset.Icc L R).filter (fun x : ℕ => (x : ℤ) ≡ w [ZMOD (K : ℤ)] ∧ Nat.Coprime x (h₁ * γ₁)),
                        eC ((((α * (invVal x (h₁ * γ₁) : ℤ) + β * (x : ℤ)) : ℤ) : ℝ) / ((h₁ * γ₁ : ℕ) : ℝ)) := by
                    simp only [hh₁γ₁]
                  rw [hγeq]
                  obtain ⟨j₀, M, α', β', hM1, hMle, hgcd_eq, hβ0, hnorm_eq⟩ :=
                    single_prog_reduce L R h₁ γ₁ K r hh₁_pos hγ₁_pos hK_pos hcop_hγ hh₁K hKγ hr w α β hw_r hne
                  rw [hnorm_eq]
                  have hKle : k * (h₁ / h) ≤ K := hlcm_kh₁ ▸ Nat.le_of_dvd hK_pos hlcm_dvd_K
                  have hMle' : (M : ℝ) ≤ ((R + 1 - L : ℕ) : ℝ) / ((k * (h₁ / h) : ℕ) : ℝ) + 1 := by
                    have h1 : ((R + 1 - L : ℕ) : ℝ) / (K : ℝ) ≤ ((R + 1 - L : ℕ) : ℝ) / ((k * (h₁ / h) : ℕ) : ℝ) := by
                      gcongr
                    linarith only [hMle, h1]
                  exact hstep j₀ M α' β' hM1 hMle' hgcd_eq hβ0
                · rw [Finset.not_nonempty_iff_eq_empty] at hne
                  have hempty : (Finset.Icc L R).filter (fun x : ℕ => (x : ℤ) ≡ w [ZMOD (K : ℤ)] ∧ Nat.Coprime x (h₁ * γ₁)) = ∅ :=
                    Finset.eq_empty_iff_forall_notMem.mpr fun x hx => Finset.notMem_empty x
                      (hne ▸ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.1⟩)
                  rw [hempty, Finset.sum_empty, norm_zero]; exact hB_nn
          · have hempty : Sd.filter (fun x => x ≡ r [MOD h₁]) = ∅ := Finset.filter_eq_empty_iff.mpr fun x hx hxr =>
              hr ((modEq_coprime_iff hxr).mp ((Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.2.coprime_dvd_right (gcdInfty_dvd k γ)))
            rw [hempty, Finset.sum_empty, norm_zero]; exact hB_nn
      _ = ((h₁ / h : ℕ) : ℝ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · have hempty : ((Finset.Icc L R).filter (fun x : ℕ => (x : ℤ) ≡ v [ZMOD (k : ℤ)] ∧ Nat.Coprime x γ)).filter
        (fun x => d ∣ x) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x hx hdx => hdγ ((Finset.mem_filter.mp hx).2.2.coprime_dvd_left hdx)
    rw [hempty, Finset.sum_empty, norm_zero]; positivity

private lemma incomplete_kloosterman_ap_core
    (L R k γ δ : ℕ) (hk : 1 ≤ k) (hγ : 1 ≤ γ) (hδ : 1 ≤ δ) (v α β : ℤ)
    (B : ℝ) (hB_nn : 0 ≤ B)
    (hstep : ∀ (j₀ M : ℕ) (α' β' : ℤ), 1 ≤ M →
      ((M : ℝ) ≤ ((R + 1 - L : ℕ) : ℝ) / (((k * (gcdInfty k γ / Nat.gcd k γ) : ℕ) : ℝ)) + 1) →
      Nat.gcd α'.natAbs (γ / gcdInfty k γ) = Nat.gcd α.natAbs (γ / gcdInfty k γ) →
      (β = 0 → β' = 0) →
      ‖∑ y ∈ (Finset.Icc j₀ (j₀ + M - 1)).filter (fun y => Nat.Coprime y (γ / gcdInfty k γ)),
        eC ((((α' * (invVal y (γ / gcdInfty k γ) : ℤ) + β' * (y : ℤ)) : ℤ) : ℝ) /
          ((γ / gcdInfty k γ : ℕ) : ℝ))‖ ≤ B) :
    ‖∑ x ∈ (Finset.Icc L R).filter (fun x : ℕ =>
        (x : ℤ) ≡ v [ZMOD (k : ℤ)] ∧ Nat.Coprime x (γ * δ)),
      eC ((((α * (invVal x γ : ℤ) + β * (x : ℤ)) : ℤ) : ℝ) / (γ : ℝ))‖ ≤
    ((Nat.divisors δ).card : ℝ) * (((gcdInfty k γ / Nat.gcd k γ : ℕ) : ℝ) * B) := by
  have hfilt_δ :
      (Finset.Icc L R).filter (fun x : ℕ => (x : ℤ) ≡ v [ZMOD (k : ℤ)] ∧ Nat.Coprime x (γ * δ)) =
        ((Finset.Icc L R).filter (fun x : ℕ => (x : ℤ) ≡ v [ZMOD (k : ℤ)] ∧ Nat.Coprime x γ)).filter
          (fun x => Nat.Coprime x δ) := by
    ext x; simp only [Finset.mem_filter, Nat.coprime_mul_iff_right]; tauto
  rw [hfilt_δ]
  refine (norm_sum_filter_coprime_le _ _ id δ hδ).trans ?_
  calc
    _ ≤ ∑ _d ∈ δ.divisors, (((gcdInfty k γ / Nat.gcd k γ : ℕ) : ℝ) * B) :=
        Finset.sum_le_sum fun d hd =>
          ap_single_d_bound L R k γ d hk hγ (Nat.pos_of_mem_divisors hd) v α β B hB_nn hstep
    _ = ((Nat.divisors δ).card : ℝ) * (((gcdInfty k γ / Nat.gcd k γ : ℕ) : ℝ) * B) := by
        rw [Finset.sum_const, nsmul_eq_mul]

theorem incomplete_kloosterman_ap (L R k γ δ : ℕ) (hk : 1 ≤ k) (hγ : 1 ≤ γ) (hδ : 1 ≤ δ)
    (v α : ℤ) :
    let h := Nat.gcd k γ
    let h₁ := gcdInfty k γ
    let γ₁ := γ / h₁
    ‖∑ x ∈ (Finset.Icc L R).filter (fun x : ℕ =>
        (x : ℤ) ≡ v [ZMOD (k : ℤ)] ∧ Nat.Coprime x (γ * δ)),
      eC (((α * (invVal x γ : ℤ) : ℤ) : ℝ) / (γ : ℝ))‖ ≤
    ((Nat.divisors δ).card : ℝ) *
      (((Nat.divisors γ₁).card : ℝ) * (Nat.gcd α.natAbs γ₁ : ℝ) *
        (((R + 1 - L : ℕ) : ℝ) / ((γ₁ : ℝ) * (k : ℝ))) +
       3 * ((h₁ : ℝ) / (h : ℝ)) * ((Nat.divisors γ₁).card : ℝ) ^ 2 *
        (Real.log (γ₁ : ℝ) + 1) * Real.sqrt (γ₁ : ℝ)) := by
  dsimp only
  set h := Nat.gcd k γ
  set h₁ := gcdInfty k γ
  set γ₁ := γ / h₁
  have hh_pos : 1 ≤ h := Nat.gcd_pos_of_pos_left γ (by omega)
  have hh₁_pos : 1 ≤ h₁ := gcdInfty_pos hγ
  have hh_dvd_h₁ : h ∣ h₁ := gcd_dvd_gcdInfty hγ
  have hq_pos : 1 ≤ h₁ / h := Nat.div_pos (Nat.le_of_dvd hh₁_pos hh_dvd_h₁) hh_pos
  have hγ₁_pos : 1 ≤ γ₁ := Nat.div_pos (Nat.le_of_dvd (by omega) (gcdInfty_dvd k γ)) hh₁_pos
  have hlog_nn : 0 ≤ Real.log (γ₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hγ₁_pos)
  set B : ℝ :=
    ((Nat.divisors γ₁).card : ℝ) * (Nat.gcd α.natAbs γ₁ : ℝ) *
      (((R + 1 - L : ℕ) : ℝ) / ((γ₁ : ℝ) * ((k * (h₁ / h) : ℕ) : ℝ))) +
    3 * ((Nat.divisors γ₁).card : ℝ) ^ 2 * (Real.log (γ₁ : ℝ) + 1) * Real.sqrt (γ₁ : ℝ)
  have hcore := incomplete_kloosterman_ap_core L R k γ δ hk hγ hδ v α 0 B (by positivity) (by
    intro j₀ M α' β' hM1 hMle hgcd_eq hβ0
    rw [hβ0 rfl]; simp only [zero_mul, add_zero]
    have hbas := incomplete_kloosterman_basic j₀ (j₀ + M - 1) γ₁ hγ₁_pos α'
    rw [show j₀ + M - 1 + 1 - j₀ = M by omega, hgcd_eq] at hbas
    refine hbas.trans ?_
    have hγ₁R : (0 : ℝ) < (γ₁ : ℝ) := by exact_mod_cast hγ₁_pos
    have hMdiv : (M : ℝ) / (γ₁ : ℝ) ≤
        ((R + 1 - L : ℕ) : ℝ) / ((γ₁ : ℝ) * ((k * (h₁ / h) : ℕ) : ℝ)) + 1 / (γ₁ : ℝ) := by
      have h1 := div_le_div_of_nonneg_right hMle hγ₁R.le
      rwa [add_div, div_div, mul_comm ((k * (h₁ / h) : ℕ) : ℝ) (γ₁ : ℝ)] at h1
    have hdiv_le1 : (Nat.gcd α.natAbs γ₁ : ℝ) * (1 / (γ₁ : ℝ)) ≤ 1 := by
      rw [mul_one_div, div_le_one hγ₁R]
      exact_mod_cast Nat.le_of_dvd hγ₁_pos (Nat.gcd_dvd_right α.natAbs γ₁)
    have htau_ge1 : (1 : ℝ) ≤ ((Nat.divisors γ₁).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd γ₁, by omega⟩⟩
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (γ₁ : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _), one_pow]; exact_mod_cast hγ₁_pos
    have h1 : ((Nat.divisors γ₁).card : ℝ) * (Nat.gcd α.natAbs γ₁ : ℝ) * (1 / (γ₁ : ℝ)) ≤
        ((Nat.divisors γ₁).card : ℝ) * 1 := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hdiv_le1 (Nat.cast_nonneg _)
    have h2 : ((Nat.divisors γ₁).card : ℝ) ≤ ((Nat.divisors γ₁).card : ℝ) ^ 2 := by nlinarith only [htau_ge1]
    have h3 : (1 : ℝ) ≤ (Real.log (γ₁ : ℝ) + 1) * Real.sqrt (γ₁ : ℝ) := by nlinarith only [hlog_nn, hsqrt_ge1]
    have hterm_extra : ((Nat.divisors γ₁).card : ℝ) * (Nat.gcd α.natAbs γ₁ : ℝ) * (1 / (γ₁ : ℝ)) ≤
        ((Nat.divisors γ₁).card : ℝ) ^ 2 * (Real.log (γ₁ : ℝ) + 1) * Real.sqrt (γ₁ : ℝ) := by
      nlinarith only [h1, h2, h3, htau_ge1]
    have hm := mul_le_mul_of_nonneg_left hMdiv
      (by positivity : (0 : ℝ) ≤ ((Nat.divisors γ₁).card : ℝ) * (Nat.gcd α.natAbs γ₁ : ℝ))
    dsimp [B]; linarith only [hm, hterm_extra])
  simp only [zero_mul, add_zero] at hcore
  have hcast_q : ((h₁ / h : ℕ) : ℝ) = (h₁ : ℝ) / (h : ℝ) :=
    eq_div_of_mul_eq (by positivity) (by
      have h1 : (h : ℝ) * ((h₁ / h : ℕ) : ℝ) = (h₁ : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hh_dvd_h₁
      linarith only [h1])
  have hB_eq : ((h₁ / h : ℕ) : ℝ) * B =
      ((Nat.divisors γ₁).card : ℝ) * (Nat.gcd α.natAbs γ₁ : ℝ) *
        (((R + 1 - L : ℕ) : ℝ) / ((γ₁ : ℝ) * (k : ℝ))) +
      3 * ((h₁ : ℝ) / (h : ℝ)) * ((Nat.divisors γ₁).card : ℝ) ^ 2 *
        (Real.log (γ₁ : ℝ) + 1) * Real.sqrt (γ₁ : ℝ) := by
    have hq0 : ((h₁ / h : ℕ) : ℝ) ≠ 0 := by positivity
    have hγ0 : (γ₁ : ℝ) ≠ 0 := by positivity
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    dsimp [B]; rw [mul_add]; congr 1
    · push_cast; field_simp [hq0, hγ0, hk0]
    · rw [hcast_q]; ring
  rwa [hB_eq] at hcore

theorem incomplete_kloosterman_ap_linear (L R k γ δ : ℕ) (hk : 1 ≤ k) (hγ : 1 ≤ γ) (hδ : 1 ≤ δ)
    (v α β : ℤ) :
    let h := Nat.gcd k γ
    let h₁ := gcdInfty k γ
    let γ₁ := γ / h₁
    ‖∑ x ∈ (Finset.Icc L R).filter (fun x : ℕ =>
        (x : ℤ) ≡ v [ZMOD (k : ℤ)] ∧ Nat.Coprime x (γ * δ)),
      eC ((((α * (invVal x γ : ℤ) + β * (x : ℤ)) : ℤ) : ℝ) / (γ : ℝ))‖ ≤
    ((Nat.divisors δ).card : ℝ) * ((Nat.divisors γ₁).card : ℝ) *
      Real.sqrt ((Nat.gcd α.natAbs γ₁ : ℝ) * (γ₁ : ℝ)) *
      (((R + 1 - L : ℕ) : ℝ) / ((γ₁ : ℝ) * (k : ℝ)) +
       3 * ((h₁ : ℝ) / (h : ℝ)) * (Real.log (γ₁ : ℝ) + 1)) := by
  dsimp only
  set h := Nat.gcd k γ
  set h₁ := gcdInfty k γ
  set γ₁ := γ / h₁
  have hh_pos : 1 ≤ h := Nat.gcd_pos_of_pos_left γ (by omega)
  have hh₁_pos : 1 ≤ h₁ := gcdInfty_pos hγ
  have hh_dvd_h₁ : h ∣ h₁ := gcd_dvd_gcdInfty hγ
  have hq_pos : 1 ≤ h₁ / h := Nat.div_pos (Nat.le_of_dvd hh₁_pos hh_dvd_h₁) hh_pos
  have hγ₁_pos : 1 ≤ γ₁ := Nat.div_pos (Nat.le_of_dvd (by omega) (gcdInfty_dvd k γ)) hh₁_pos
  have hlog_nn : 0 ≤ Real.log (γ₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hγ₁_pos)
  set B : ℝ :=
    ((Nat.divisors γ₁).card : ℝ) * Real.sqrt ((Nat.gcd α.natAbs γ₁ : ℝ) * (γ₁ : ℝ)) *
      (((R + 1 - L : ℕ) : ℝ) / ((γ₁ : ℝ) * ((k * (h₁ / h) : ℕ) : ℝ)) + 3 * (Real.log (γ₁ : ℝ) + 1))
  have hcore := incomplete_kloosterman_ap_core L R k γ δ hk hγ hδ v α β B (by positivity) (by
    intro j₀ M α' β' hM1 hMle hgcd_eq _
    have hbas := incomplete_kloosterman_basic_linear j₀ (j₀ + M - 1) γ₁ hγ₁_pos α' β'
    rw [show j₀ + M - 1 + 1 - j₀ = M by omega, hgcd_eq] at hbas
    refine hbas.trans ?_
    have hγ₁R : (0 : ℝ) < (γ₁ : ℝ) := by exact_mod_cast hγ₁_pos
    have hMdiv : (M : ℝ) / (γ₁ : ℝ) ≤
        ((R + 1 - L : ℕ) : ℝ) / ((γ₁ : ℝ) * ((k * (h₁ / h) : ℕ) : ℝ)) + 1 / (γ₁ : ℝ) := by
      have h1 := div_le_div_of_nonneg_right hMle hγ₁R.le
      rwa [add_div, div_div, mul_comm ((k * (h₁ / h) : ℕ) : ℝ) (γ₁ : ℝ)] at h1
    have hinv_le1 : 1 / (γ₁ : ℝ) ≤ 1 := (div_le_one hγ₁R).mpr (by exact_mod_cast hγ₁_pos)
    dsimp [B]
    exact mul_le_mul_of_nonneg_left (by linarith only [hMdiv, hinv_le1, hlog_nn]) (by positivity))
  have hcast_q : ((h₁ / h : ℕ) : ℝ) = (h₁ : ℝ) / (h : ℝ) :=
    eq_div_of_mul_eq (by positivity) (by
      have h1 : (h : ℝ) * ((h₁ / h : ℕ) : ℝ) = (h₁ : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hh_dvd_h₁
      linarith only [h1])
  have hRHS_eq : ((Nat.divisors δ).card : ℝ) * (((h₁ / h : ℕ) : ℝ) * B) =
      ((Nat.divisors δ).card : ℝ) * ((Nat.divisors γ₁).card : ℝ) *
        Real.sqrt ((Nat.gcd α.natAbs γ₁ : ℝ) * (γ₁ : ℝ)) *
        (((R + 1 - L : ℕ) : ℝ) / ((γ₁ : ℝ) * (k : ℝ)) +
         3 * ((h₁ : ℝ) / (h : ℝ)) * (Real.log (γ₁ : ℝ) + 1)) := by
    have hq0 : ((h₁ / h : ℕ) : ℝ) ≠ 0 := by positivity
    have hγ0 : (γ₁ : ℝ) ≠ 0 := by positivity
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hinner : ((h₁ / h : ℕ) : ℝ) *
        (((R + 1 - L : ℕ) : ℝ) / ((γ₁ : ℝ) * ((k * (h₁ / h) : ℕ) : ℝ)) + 3 * (Real.log (γ₁ : ℝ) + 1)) =
        ((R + 1 - L : ℕ) : ℝ) / ((γ₁ : ℝ) * (k : ℝ)) +
          3 * ((h₁ : ℝ) / (h : ℝ)) * (Real.log (γ₁ : ℝ) + 1) := by
      rw [mul_add]; congr 1
      · push_cast; field_simp [hq0, hγ0, hk0]
      · rw [hcast_q]; ring
    dsimp [B]
    calc _ = ((Nat.divisors δ).card : ℝ) * ((Nat.divisors γ₁).card : ℝ) *
          Real.sqrt ((Nat.gcd α.natAbs γ₁ : ℝ) * (γ₁ : ℝ)) *
          (((h₁ / h : ℕ) : ℝ) * (((R + 1 - L : ℕ) : ℝ) / ((γ₁ : ℝ) * ((k * (h₁ / h) : ℕ) : ℝ)) + 3 * (Real.log (γ₁ : ℝ) + 1))) := by ring
      _ = _ := by rw [hinner]
  rwa [hRHS_eq] at hcore

private lemma linear_dvd_iff_modEq (M : ℕ) (hM : 1 ≤ M) (a_lin b_lin : ℤ)
    (hcop : Nat.Coprime a_lin.natAbs M) :
    ∃ v_g : ℤ, ∀ x : ℤ, ((M : ℤ) ∣ a_lin * x + b_lin) ↔ x ≡ v_g [ZMOD (M : ℤ)] := by
  set a_mod : ℕ := (a_lin % (M : ℤ)).toNat
  have ha_mod_eq : (a_mod : ℤ) = a_lin % (M : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a_lin (by omega))
  have ha_cop : Nat.Coprime a_mod M := by unfold Nat.Coprime; rw [gcd_toNat_mod_eq a_lin M hM]; exact hcop
  set a_inv : ℕ := invVal a_mod M
  have hinv_zmod : a_lin * (a_inv : ℤ) ≡ 1 [ZMOD (M : ℤ)] := by
    have h1 : a_lin ≡ (a_mod : ℤ) [ZMOD (M : ℤ)] := by rw [ha_mod_eq]; exact (Int.mod_modEq a_lin (M : ℤ)).symm
    have h2 : (a_mod : ℤ) * (a_inv : ℤ) ≡ 1 [ZMOD (M : ℤ)] := by
      simpa using Int.natCast_modEq_iff.mpr (invVal_mul_modEq hM ha_cop)
    exact (h1.mul_right (a_inv : ℤ)).trans h2
  refine ⟨-(a_inv : ℤ) * b_lin, fun x => ⟨fun hdiv => ?_, fun hcong => ?_⟩⟩
  · obtain ⟨t, ht⟩ := hdiv
    have h1 : a_lin * x ≡ -b_lin [ZMOD (M : ℤ)] := Int.modEq_iff_dvd.mpr ⟨-t, by linarith only [ht]⟩
    have h2 : (a_lin * (a_inv : ℤ)) * x ≡ -(a_inv : ℤ) * b_lin [ZMOD (M : ℤ)] := by
      convert h1.mul_left (a_inv : ℤ) using 1 <;> ring
    have h3 : (a_lin * (a_inv : ℤ)) * x ≡ x [ZMOD (M : ℤ)] := by
      simpa only [one_mul] using hinv_zmod.mul_right x
    exact h3.symm.trans h2
  · have h2 : a_lin * (-(a_inv : ℤ) * b_lin) ≡ -b_lin [ZMOD (M : ℤ)] := by
      convert hinv_zmod.mul_right (-b_lin) using 1 <;> ring
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp ((hcong.mul_left a_lin).trans h2)
    exact ⟨-t, by linarith only [ht]⟩

private lemma sqrt_mul_div_mul_eq (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hd : 0 < d) :
    Real.sqrt (a * b) * (c / (b * d)) = Real.sqrt a * c / (Real.sqrt b * d) := by
  rw [Real.sqrt_mul ha]
  have hs : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  field_simp [hs, hb.ne', hd.ne']
  rw [Real.sq_sqrt hb.le]; ring

private lemma div_coprime_rhs_mono
    (N k k' step g₁ f₁ f₂ γ δ : ℕ) (α α' : ℤ)
    (hk : 1 ≤ k) (hstep : 1 ≤ step) (hstep_dvd : step ∣ k) (hγ : 1 ≤ γ)
    (hg₁ : 1 ≤ g₁) (hf₁ : 1 ≤ f₁) (hf₂ : 1 ≤ f₂)
    (hf₁_dvd_g₁ : f₁ ∣ g₁) (hf₁f₂ : f₁ * f₂ = γ)
    (hcop_g₁f₂ : Nat.Coprime g₁ f₂) (hcop_f₁f₂ : Nat.Coprime f₁ f₂)
    (hk'_eq : k' = Nat.lcm k (g₁ * step))
    (hα' : α' = α * (invVal f₁ f₂ : ℤ)) :
    let h := Nat.gcd k γ; let h₁ := gcdInfty k γ; let γ₁ := γ / h₁
    let h' := Nat.gcd k' f₂; let h₁' := gcdInfty k' f₂; let γ₁' := f₂ / h₁'
    ((Nat.divisors δ).card : ℝ) * ((Nat.divisors γ₁').card : ℝ) *
      Real.sqrt ((Nat.gcd α'.natAbs γ₁' : ℝ) * (γ₁' : ℝ)) *
      ((N : ℝ) / ((γ₁' : ℝ) * (k' : ℝ)) + 3 * ((h₁' : ℝ) / (h' : ℝ)) * (Real.log (γ₁' : ℝ) + 1)) ≤
    ((Nat.divisors δ).card : ℝ) * ((Nat.divisors γ₁).card : ℝ) *
      Real.sqrt ((Nat.gcd α.natAbs γ₁ : ℝ) * (γ₁ : ℝ)) *
      ((N : ℝ) / ((γ₁ : ℝ) * (k : ℝ)) + 3 * ((h₁ : ℝ) / (h : ℝ)) * (Real.log (γ₁ : ℝ) + 1)) := by
  dsimp only
  subst hk'_eq; subst hα'
  set k' := Nat.lcm k (g₁ * step)
  set h := Nat.gcd k γ; set h₁ := gcdInfty k γ; set γ₁ := γ / h₁
  set h' := Nat.gcd k' f₂; set h₁' := gcdInfty k' f₂; set γ₁' := f₂ / h₁'
  have hk'_pos : 1 ≤ k' := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by positivity))
  have hh_pos : 1 ≤ h := Nat.gcd_pos_of_pos_left γ (by omega)
  have hh₁_pos : 1 ≤ h₁ := gcdInfty_pos hγ
  have hγ₁_pos : 1 ≤ γ₁ := Nat.div_pos (Nat.le_of_dvd (by omega) (gcdInfty_dvd k γ)) hh₁_pos
  have hγ₁'_pos : 1 ≤ γ₁' := Nat.div_pos (Nat.le_of_dvd (by omega) (gcdInfty_dvd k' f₂)) (gcdInfty_pos hf₂)
  have hf₁_dvd_k' : f₁ ∣ k' := (hf₁_dvd_g₁.trans (dvd_mul_right g₁ step)).trans (Nat.dvd_lcm_right k (g₁ * step))
  have hh'_eq : h' = Nat.gcd k f₂ := by
    apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_right (by omega)) (Nat.gcd_ne_zero_right (by omega))
    intro p
    rw [Nat.factorization_gcd (by omega) (by omega), Nat.factorization_gcd (by omega) (by omega),
      Finsupp.inf_apply, Finsupp.inf_apply]
    by_cases hpf₂ : f₂.factorization p = 0
    · rw [hpf₂]; simp
    · have hp : p.Prime := by by_contra hnp; exact hpf₂ (Nat.factorization_eq_zero_of_not_prime f₂ hnp)
      have hpf₂_dvd : p ∣ f₂ := (hp.dvd_iff_one_le_factorization (by omega)).mpr (by omega)
      have hg₁0 : g₁.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hpg₁ => hp.not_dvd_one (hcop_g₁f₂ ▸ Nat.dvd_gcd hpg₁ hpf₂_dvd)
      have hstep_le : step.factorization p ≤ k.factorization p :=
        (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hstep_dvd p
      have hk'_fac : k'.factorization p = k.factorization p := by
        rw [Nat.factorization_lcm (by omega) (by positivity), Finsupp.sup_apply,
          Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hg₁0, zero_add]
        exact max_eq_left hstep_le
      rw [hk'_fac]
  have hh₁'_eq : h₁' = gcdInfty k f₂ := by
    have hne1 : h₁' ≠ 0 := by have := gcdInfty_pos (k := k') hf₂; omega
    have hne2 : gcdInfty k f₂ ≠ 0 := by have := gcdInfty_pos (k := k) hf₂; omega
    apply Nat.eq_of_factorization_eq hne1 hne2
    intro p
    rw [factorization_gcdInfty hf₂, factorization_gcdInfty hf₂]
    by_cases hpf₂ : f₂.factorization p = 0
    · rw [hpf₂]; split_ifs <;> rfl
    · have hp : p.Prime := by by_contra hnp; exact hpf₂ (Nat.factorization_eq_zero_of_not_prime f₂ hnp)
      have hpf₂_dvd : p ∣ f₂ := (hp.dvd_iff_one_le_factorization (by omega)).mpr (by omega)
      have hiff : p ∣ k' ↔ p ∣ k := ⟨fun hpk' => by
        rcases hp.dvd_mul.mp (hpk'.trans (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))) with hpk | hpgs
        · exact hpk
        · rcases hp.dvd_mul.mp hpgs with hpg₁ | hps
          · exact False.elim (hp.not_dvd_one (hcop_g₁f₂ ▸ Nat.dvd_gcd hpg₁ hpf₂_dvd))
          · exact hps.trans hstep_dvd,
        fun hpk => hpk.trans (Nat.dvd_lcm_left k (g₁ * step))⟩
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h2) h1
      · rfl
  have hh_split : h = Nat.gcd k f₁ * h' := by dsimp [h]; rw [← hf₁f₂, hh'_eq]; exact hcop_f₁f₂.gcd_mul k
  have hh₁_split : h₁ = gcdInfty k f₁ * h₁' := by dsimp [h₁]; rw [← hf₁f₂, hh₁'_eq]; exact gcdInfty_mul hf₁ hf₂
  have hγ₁_split : γ₁ = (f₁ / gcdInfty k f₁) * γ₁' := by
    apply Nat.eq_of_mul_eq_mul_left hh₁_pos
    calc h₁ * γ₁ = γ := gcdInfty_mul_div k γ
      _ = f₁ * f₂ := hf₁f₂.symm
      _ = (gcdInfty k f₁ * (f₁ / gcdInfty k f₁)) * (h₁' * γ₁') := by rw [gcdInfty_mul_div k f₁, gcdInfty_mul_div k' f₂]
      _ = (gcdInfty k f₁ * h₁') * ((f₁ / gcdInfty k f₁) * γ₁') := by ring
      _ = h₁ * ((f₁ / gcdInfty k f₁) * γ₁') := by rw [hh₁_split]
  have hγ₁'_dvd : γ₁' ∣ γ₁ := ⟨f₁ / gcdInfty k f₁, by rw [mul_comm]; exact hγ₁_split⟩
  have hγ₁'_le : γ₁' ≤ γ₁ := Nat.le_of_dvd hγ₁_pos hγ₁'_dvd
  have htau_le : ((Nat.divisors γ₁').card : ℝ) ≤ ((Nat.divisors γ₁).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hγ₁'_dvd)
  have hlog_le : Real.log (γ₁' : ℝ) + 1 ≤ Real.log (γ₁ : ℝ) + 1 := by
    have hposR : (0 : ℝ) < (γ₁' : ℝ) := by exact_mod_cast (by omega : 0 < γ₁')
    have hleR : (γ₁' : ℝ) ≤ (γ₁ : ℝ) := by exact_mod_cast hγ₁'_le
    have := Real.log_le_log hposR hleR; linarith only [this]
  have hratio_le : (h₁' : ℝ) / (h' : ℝ) ≤ (h₁ : ℝ) / (h : ℝ) := by
    have hh'_pos : (0 : ℝ) < (h' : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_right k' (by omega : 0 < f₂)
    rw [div_le_div_iff₀ hh'_pos (by exact_mod_cast hh_pos)]
    have hgd : Nat.gcd k f₁ ≤ gcdInfty k f₁ := Nat.le_of_dvd (gcdInfty_pos hf₁) (gcd_dvd_gcdInfty hf₁)
    have hle_nat : h₁' * h ≤ h₁ * h' := by
      rw [hh_split, hh₁_split]
      calc h₁' * (Nat.gcd k f₁ * h') = Nat.gcd k f₁ * (h₁' * h') := by ring
        _ ≤ gcdInfty k f₁ * (h₁' * h') := Nat.mul_le_mul_right _ hgd
        _ = gcdInfty k f₁ * h₁' * h' := by ring
    exact_mod_cast hle_nat
  have hgcd_α_le : Nat.gcd (α * (invVal f₁ f₂ : ℤ)).natAbs γ₁' ≤ Nat.gcd α.natAbs γ₁ := by
    have hinv_cop : Nat.Coprime (invVal f₁ f₂) γ₁' :=
      (coprime_invVal hf₂ hcop_f₁f₂).coprime_dvd_right (Nat.div_dvd_of_dvd (gcdInfty_dvd k' f₂))
    rw [Int.natAbs_mul, Int.natAbs_natCast, hinv_cop.gcd_mul_right_cancel α.natAbs]
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hγ₁_pos)
      (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hγ₁'_dvd))
  have hmain_nat : γ₁ * k ^ 2 ≤ γ₁' * k' ^ 2 := by
    set d₁ := Nat.gcd k f₁; set d₁_inf := gcdInfty k f₁
    have hd₁_pos : 1 ≤ d₁ := Nat.gcd_pos_of_pos_left f₁ (by omega)
    have hd₁_inf_pos : 1 ≤ d₁_inf := gcdInfty_pos hf₁
    have hlcm_le : Nat.lcm k f₁ ≤ k' :=
      Nat.le_of_dvd hk'_pos (Nat.lcm_dvd (Nat.dvd_lcm_left k (g₁ * step)) hf₁_dvd_k')
    have hstep_nat : d₁_inf * d₁ ^ 2 * (γ₁ * k ^ 2) ≤ d₁_inf * d₁ ^ 2 * (γ₁' * k' ^ 2) := by
      calc d₁_inf * d₁ ^ 2 * (γ₁ * k ^ 2)
          = (d₁_inf * (f₁ / d₁_inf)) * γ₁' * k ^ 2 * d₁ ^ 2 := by rw [hγ₁_split]; ring
        _ = f₁ * γ₁' * k ^ 2 * (d₁ * d₁) := by rw [gcdInfty_mul_div k f₁]; ring
        _ ≤ f₁ * γ₁' * k ^ 2 * (f₁ * d₁_inf) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_of_dvd hf₁ (Nat.gcd_dvd_right k f₁))
              (Nat.le_of_dvd hd₁_inf_pos (gcd_dvd_gcdInfty hf₁)))
        _ = d₁_inf * γ₁' * (k * f₁) ^ 2 := by ring
        _ = d₁_inf * γ₁' * (d₁ * Nat.lcm k f₁) ^ 2 := by rw [Nat.gcd_mul_lcm k f₁]
        _ ≤ d₁_inf * γ₁' * (d₁ * k') ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left d₁ hlcm_le) 2)
        _ = d₁_inf * d₁ ^ 2 * (γ₁' * k' ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left hstep_nat (by positivity)
  have hγ₁'R : (0 : ℝ) < (γ₁' : ℝ) := by exact_mod_cast hγ₁'_pos
  have hγ₁R : (0 : ℝ) < (γ₁ : ℝ) := by exact_mod_cast hγ₁_pos
  have hk'R : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast hk'_pos
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hmain_real :
      Real.sqrt ((Nat.gcd (α * (invVal f₁ f₂ : ℤ)).natAbs γ₁' : ℝ) * (γ₁' : ℝ)) *
        ((N : ℝ) / ((γ₁' : ℝ) * (k' : ℝ))) ≤
      Real.sqrt ((Nat.gcd α.natAbs γ₁ : ℝ) * (γ₁ : ℝ)) * ((N : ℝ) / ((γ₁ : ℝ) * (k : ℝ))) := by
    rw [sqrt_mul_div_mul_eq _ _ _ _ (Nat.cast_nonneg _) hγ₁'R hk'R,
      sqrt_mul_div_mul_eq _ _ _ _ (Nat.cast_nonneg _) hγ₁R hkR]
    have hsqrt_comp : Real.sqrt (γ₁ : ℝ) * (k : ℝ) ≤ Real.sqrt (γ₁' : ℝ) * (k' : ℝ) := by
      have hsq_le : (Real.sqrt (γ₁ : ℝ) * (k : ℝ)) ^ 2 ≤ (Real.sqrt (γ₁' : ℝ) * (k' : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hγ₁R.le, mul_pow, Real.sq_sqrt hγ₁'R.le]; exact_mod_cast hmain_nat
      have hnn1 : 0 ≤ Real.sqrt (γ₁ : ℝ) * (k : ℝ) := mul_nonneg (Real.sqrt_nonneg _) hkR.le
      have hnn2 : 0 ≤ Real.sqrt (γ₁' : ℝ) * (k' : ℝ) := mul_nonneg (Real.sqrt_nonneg _) hk'R.le
      nlinarith only [hsq_le, hnn1, hnn2]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hgcd_α_le)) (Nat.cast_nonneg _))
      (by positivity) hsqrt_comp
  have hlog'_nn : 0 ≤ Real.log (γ₁' : ℝ) + 1 := by
    have := Real.log_nonneg (by exact_mod_cast hγ₁'_pos : (1 : ℝ) ≤ (γ₁' : ℝ)); linarith only [this]
  have hlog_nn : 0 ≤ Real.log (γ₁ : ℝ) + 1 := by linarith only [hlog'_nn, hlog_le]
  have hsqrt_le : Real.sqrt ((Nat.gcd (α * (invVal f₁ f₂ : ℤ)).natAbs γ₁' : ℝ) * (γ₁' : ℝ)) ≤
      Real.sqrt ((Nat.gcd α.natAbs γ₁ : ℝ) * (γ₁ : ℝ)) :=
    Real.sqrt_le_sqrt (mul_le_mul (by exact_mod_cast hgcd_α_le) (by exact_mod_cast hγ₁'_le) (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hsec :
      Real.sqrt ((Nat.gcd (α * (invVal f₁ f₂ : ℤ)).natAbs γ₁' : ℝ) * (γ₁' : ℝ)) *
        (3 * ((h₁' : ℝ) / (h' : ℝ)) * (Real.log (γ₁' : ℝ) + 1)) ≤
      Real.sqrt ((Nat.gcd α.natAbs γ₁ : ℝ) * (γ₁ : ℝ)) *
        (3 * ((h₁ : ℝ) / (h : ℝ)) * (Real.log (γ₁ : ℝ) + 1)) :=
    mul_le_mul hsqrt_le (by gcongr) (by positivity) (Real.sqrt_nonneg _)
  have hsum_inner :
      Real.sqrt ((Nat.gcd (α * (invVal f₁ f₂ : ℤ)).natAbs γ₁' : ℝ) * (γ₁' : ℝ)) *
        ((N : ℝ) / ((γ₁' : ℝ) * (k' : ℝ)) + 3 * ((h₁' : ℝ) / (h' : ℝ)) * (Real.log (γ₁' : ℝ) + 1)) ≤
      Real.sqrt ((Nat.gcd α.natAbs γ₁ : ℝ) * (γ₁ : ℝ)) *
        ((N : ℝ) / ((γ₁ : ℝ) * (k : ℝ)) + 3 * ((h₁ : ℝ) / (h : ℝ)) * (Real.log (γ₁ : ℝ) + 1)) := by
    rw [mul_add]
    exact (add_le_add hmain_real hsec).trans (le_of_eq (mul_add _ _ _).symm)
  calc
    _ = ((Nat.divisors δ).card : ℝ) * (((Nat.divisors γ₁').card : ℝ) *
          (Real.sqrt ((Nat.gcd (α * (invVal f₁ f₂ : ℤ)).natAbs γ₁' : ℝ) * (γ₁' : ℝ)) *
            ((N : ℝ) / ((γ₁' : ℝ) * (k' : ℝ)) + 3 * ((h₁' : ℝ) / (h' : ℝ)) * (Real.log (γ₁' : ℝ) + 1)))) := by ring
    _ ≤ ((Nat.divisors δ).card : ℝ) * (((Nat.divisors γ₁).card : ℝ) *
          (Real.sqrt ((Nat.gcd α.natAbs γ₁ : ℝ) * (γ₁ : ℝ)) *
            ((N : ℝ) / ((γ₁ : ℝ) * (k : ℝ)) + 3 * ((h₁ : ℝ) / (h : ℝ)) * (Real.log (γ₁ : ℝ) + 1)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul htau_le hsum_inner (by positivity) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by ring

private lemma div_coprime_split_r (k step γ c₀ r : ℕ)
    (hstep_dvd : step ∣ k) (hγ : 1 ≤ γ) (hc₀ : 1 ≤ c₀) (hr_pos : 1 ≤ r) (hr_dvd : r ∣ c₀)
    (hck_sqf : ∀ p ∈ c₀.primeFactors, p ∣ k → γ.factorization p ≤ 1) :
    ∃ g₁ g₂ f₁ f₂ : ℕ,
      1 ≤ g₁ ∧ 1 ≤ g₂ ∧ g₁ * g₂ = r ∧ Nat.Coprime g₁ g₂ ∧
      1 ≤ f₁ ∧ 1 ≤ f₂ ∧ f₁ ∣ g₁ ∧ f₁ * f₂ = γ ∧
      Nat.Coprime g₁ f₂ ∧ Nat.Coprime f₁ f₂ ∧ g₂ ∣ f₂ ∧ Nat.Coprime g₂ (g₁ * step) := by
  set g₁ : ℕ := ∏ p ∈ r.primeFactors.filter (fun p => γ.factorization p ≤ r.factorization p), p ^ (r.factorization p)
  set g₂ : ℕ := ∏ p ∈ r.primeFactors.filter (fun p => ¬ (γ.factorization p ≤ r.factorization p)), p ^ (r.factorization p)
  have hg₁_pos : 1 ≤ g₁ := Finset.one_le_prod fun p hp =>
    Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hg₂_pos : 1 ≤ g₂ := Finset.one_le_prod fun p hp =>
    Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hg₁g₂ : g₁ * g₂ = r := by
    dsimp [g₁, g₂]; rw [Finset.prod_filter_mul_prod_filter_not]
    simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self (by omega)
  have hg₁_fac : ∀ p, g₁.factorization p =
      if p ∈ r.primeFactors ∧ γ.factorization p ≤ r.factorization p then r.factorization p else 0 := fun p => by
    rw [factorization_prod_prime_pow _ _ (fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)]
    simp only [Finset.mem_filter]
  have hg₂_fac : ∀ p, g₂.factorization p =
      if p ∈ r.primeFactors ∧ ¬ (γ.factorization p ≤ r.factorization p) then r.factorization p else 0 := fun p => by
    rw [factorization_prod_prime_pow _ _ (fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)]
    simp only [Finset.mem_filter]
  have hcop_g₁g₂ : Nat.Coprime g₁ g₂ := by
    refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq =>
      Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ ?_)
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    exact (Nat.coprime_primes hpp hqp).mpr fun heq => (Finset.mem_filter.mp hq).2 (heq ▸ (Finset.mem_filter.mp hp).2)
  set f₁ : ℕ := Nat.gcd γ g₁; set f₂ : ℕ := γ / f₁
  have hf₁_pos : 1 ≤ f₁ := Nat.gcd_pos_of_pos_left g₁ (by omega)
  have hf₁_dvd_γ : f₁ ∣ γ := Nat.gcd_dvd_left γ g₁
  have hf₁_dvd_g₁ : f₁ ∣ g₁ := Nat.gcd_dvd_right γ g₁
  have hf₂_pos : 1 ≤ f₂ := Nat.div_pos (Nat.le_of_dvd (by omega) hf₁_dvd_γ) hf₁_pos
  have hf₁f₂ : f₁ * f₂ = γ := Nat.mul_div_cancel' hf₁_dvd_γ
  have hsum_fac : ∀ p, f₁.factorization p + f₂.factorization p = γ.factorization p := fun p => by
    have := congrArg (fun fn : ℕ →₀ ℕ => fn p) (Nat.factorization_mul (by omega : f₁ ≠ 0) (by omega : f₂ ≠ 0))
    rw [hf₁f₂, Finsupp.add_apply] at this; exact this.symm
  have hcop_g₁f₂ : Nat.Coprime g₁ f₂ := by
    refine Nat.coprime_of_dvd fun p hp hpg₁ hpf₂ => ?_
    have h1 := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpg₁
    rw [hg₁_fac] at h1
    have hmem : p ∈ r.primeFactors ∧ γ.factorization p ≤ r.factorization p := by
      by_contra hnot; rw [ite_eq_right hnot] at h1; omega
    have hf₁_fac : f₁.factorization p = γ.factorization p := by
      rw [Nat.factorization_gcd (by omega) (by omega), Finsupp.inf_apply, hg₁_fac, ite_eq_left hmem]
      exact min_eq_left hmem.2
    have hpf₂_pos := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpf₂
    have := hsum_fac p; omega
  have hg₂_dvd_f₂ : g₂ ∣ f₂ := by
    rw [← Nat.factorization_le_iff_dvd (by omega) (by omega)]
    intro p; rw [hg₂_fac]
    split_ifs with hmem
    · have hg₁0 : g₁.factorization p = 0 := by rw [hg₁_fac, ite_eq_right (fun h => hmem.2 h.2)]
      have hf₁0 : f₁.factorization p = 0 := by
        rw [Nat.factorization_gcd (by omega) (by omega), Finsupp.inf_apply, hg₁0, min_eq_right (Nat.zero_le _)]
      have := hsum_fac p; omega
    · exact Nat.zero_le _
  have hcop_g₂k : Nat.Coprime g₂ k := by
    refine Nat.coprime_of_dvd fun p hp hpg₂ hpk => ?_
    have h1 := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpg₂
    rw [hg₂_fac] at h1
    have hmem : p ∈ r.primeFactors ∧ ¬ (γ.factorization p ≤ r.factorization p) := by
      by_contra hnot; rw [ite_eq_right hnot] at h1; omega
    have hpc₀ : p ∈ c₀.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, (Nat.dvd_of_mem_primeFactors hmem.1).trans hr_dvd, by omega⟩
    have hle1 := hck_sqf p hpc₀ hpk
    have hr_ge1 := Nat.Prime.factorization_pos_of_dvd hp (by omega) (Nat.dvd_of_mem_primeFactors hmem.1)
    omega
  exact ⟨g₁, g₂, f₁, f₂, hg₁_pos, hg₂_pos, hg₁g₂, hcop_g₁g₂, hf₁_pos, hf₂_pos,
    hf₁_dvd_g₁, hf₁f₂, hcop_g₁f₂, hcop_g₁f₂.coprime_dvd_left hf₁_dvd_g₁, hg₂_dvd_f₂,
    hcop_g₁g₂.symm.mul_right (hcop_g₂k.coprime_dvd_right hstep_dvd)⟩

theorem incomplete_kloosterman_ap_div_coprime
    (L R k step γ δ c₀ : ℕ) (hk : 1 ≤ k) (hstep : 1 ≤ step)
    (hstep_dvd : step ∣ k) (hγ : 1 ≤ γ) (hδ : 1 ≤ δ) (hc₀ : 1 ≤ c₀)
    (v α a_lin b_lin : ℤ)
    (hd_cop : Nat.Coprime a_lin.natAbs (c₀ * step))
    (hstep_cong : ∀ m : ℕ, (m : ℤ) ≡ v [ZMOD (k : ℤ)] → (step : ℤ) ∣ a_lin * (m : ℤ) + b_lin)
    (hck_sqf : ∀ p ∈ c₀.primeFactors, p ∣ k → γ.factorization p ≤ 1) :
    let h := Nat.gcd k γ
    let h₁ := gcdInfty k γ
    let γ₁ := γ / h₁
    ‖∑ x ∈ (Finset.Icc L R).filter (fun x : ℕ =>
        (x : ℤ) ≡ v [ZMOD (k : ℤ)] ∧ Nat.Coprime x (γ * δ) ∧
        Nat.Coprime ((a_lin * (x : ℤ) + b_lin) / (step : ℤ)).natAbs c₀),
      eC (((α * (invVal x γ : ℤ) : ℤ) : ℝ) / (γ : ℝ))‖ ≤
    ((Nat.divisors c₀).card : ℝ) * ((Nat.divisors δ).card : ℝ) *
      ((Nat.divisors γ₁).card : ℝ) *
      Real.sqrt ((Nat.gcd α.natAbs γ₁ : ℝ) * (γ₁ : ℝ)) *
      (((R + 1 - L : ℕ) : ℝ) / ((γ₁ : ℝ) * (k : ℝ)) +
       3 * ((h₁ : ℝ) / (h : ℝ)) * (Real.log (γ₁ : ℝ) + 1)) := by
  dsimp only
  set h := Nat.gcd k γ; set h₁ := gcdInfty k γ; set γ₁ := γ / h₁
  have hγ₁_pos : 1 ≤ γ₁ := Nat.div_pos (Nat.le_of_dvd (by omega) (gcdInfty_dvd k γ)) (gcdInfty_pos hγ)
  have hlog_nn : 0 ≤ Real.log (γ₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hγ₁_pos)
  set RHS_r : ℝ :=
    ((Nat.divisors δ).card : ℝ) * ((Nat.divisors γ₁).card : ℝ) *
      Real.sqrt ((Nat.gcd α.natAbs γ₁ : ℝ) * (γ₁ : ℝ)) *
      (((R + 1 - L : ℕ) : ℝ) / ((γ₁ : ℝ) * (k : ℝ)) +
       3 * ((h₁ : ℝ) / (h : ℝ)) * (Real.log (γ₁ : ℝ) + 1))
  have hRHS_nn : 0 ≤ RHS_r := by positivity
  have hfilt_c₀ :
      (Finset.Icc L R).filter (fun x : ℕ =>
          (x : ℤ) ≡ v [ZMOD (k : ℤ)] ∧ Nat.Coprime x (γ * δ) ∧
          Nat.Coprime ((a_lin * (x : ℤ) + b_lin) / (step : ℤ)).natAbs c₀) =
        ((Finset.Icc L R).filter (fun x : ℕ =>
          (x : ℤ) ≡ v [ZMOD (k : ℤ)] ∧ Nat.Coprime x (γ * δ))).filter
          (fun x : ℕ => Nat.Coprime ((a_lin * (x : ℤ) + b_lin) / (step : ℤ)).natAbs c₀) := by
    ext x; simp only [Finset.mem_filter]; tauto
  rw [hfilt_c₀]
  refine (norm_sum_filter_coprime_le _ _ (fun x : ℕ => ((a_lin * (x : ℤ) + b_lin) / (step : ℤ)).natAbs) c₀ hc₀).trans ?_
  calc
    _ ≤ ∑ _r ∈ c₀.divisors, RHS_r := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hr_pos : 1 ≤ r := Nat.pos_of_mem_divisors hr
        have hr_dvd : r ∣ c₀ := Nat.dvd_of_mem_divisors hr
        obtain ⟨g₁, g₂, f₁, f₂, hg₁_pos, hg₂_pos, hg₁g₂, _, hf₁_pos, hf₂_pos,
            hf₁_dvd_g₁, hf₁f₂, hcop_g₁f₂, hcop_f₁f₂, hg₂_dvd_f₂, hcop_g₂_g₁s⟩ :=
          div_coprime_split_r k step γ c₀ r hstep_dvd hγ hc₀ hr_pos hr_dvd hck_sqf
        have ha_cop_g₁s : Nat.Coprime a_lin.natAbs (g₁ * step) :=
          hd_cop.coprime_dvd_right (Nat.mul_dvd_mul (dvd_trans ⟨g₂, hg₁g₂.symm⟩ hr_dvd) dvd_rfl)
        obtain ⟨v_g, hv_g⟩ := linear_dvd_iff_modEq (g₁ * step) (Nat.mul_pos hg₁_pos hstep) a_lin b_lin ha_cop_g₁s
        rcases modEq_and_modEq_iff k (g₁ * step) v v_g with hno | ⟨w, hw⟩
        · have hempty :
              ((Finset.Icc L R).filter (fun x : ℕ => (x : ℤ) ≡ v [ZMOD (k : ℤ)] ∧ Nat.Coprime x (γ * δ))).filter
                (fun x : ℕ => r ∣ ((a_lin * (x : ℤ) + b_lin) / (step : ℤ)).natAbs) = ∅ := by
            refine Finset.filter_eq_empty_iff.mpr fun x hx hrx => ?_
            have hxk := (Finset.mem_filter.mp hx).2.1
            obtain ⟨q, hq⟩ := Int.natCast_dvd.mpr hrx
            have hrs_dvd : ((r * step : ℕ) : ℤ) ∣ a_lin * (x : ℤ) + b_lin :=
              ⟨q, by rw [← Int.ediv_mul_cancel (hstep_cong x hxk), hq]; push_cast; ring⟩
            exact hno (x : ℤ) ⟨hxk, (hv_g (x : ℤ)).mp
              ((Int.natCast_dvd_natCast.mpr (Nat.mul_dvd_mul ⟨g₂, hg₁g₂.symm⟩ dvd_rfl)).trans hrs_dvd)⟩
          rw [hempty, Finset.sum_empty, norm_zero]; exact hRHS_nn
        · set k' := Nat.lcm k (g₁ * step)
          have hk'_pos : 1 ≤ k' := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by positivity))
          have hf₁_dvd_k' : f₁ ∣ k' :=
            (hf₁_dvd_g₁.trans (dvd_mul_right g₁ step)).trans (Nat.dvd_lcm_right k (g₁ * step))
          set w₀ : ℕ := (w % (f₁ : ℤ)).toNat
          have hw_f₁ : ∀ x : ℕ, (x : ℤ) ≡ w [ZMOD (k' : ℤ)] → x ≡ w₀ [MOD f₁] := fun x hxw => by
            have h1 := hxw.of_dvd (Int.natCast_dvd_natCast.mpr hf₁_dvd_k')
            have h2 : w ≡ (w₀ : ℤ) [ZMOD (f₁ : ℤ)] := by
              rw [Int.toNat_of_nonneg (Int.emod_nonneg w (by omega))]; exact (Int.mod_modEq w (f₁ : ℤ)).symm
            exact Int.natCast_modEq_iff.mp (h1.trans h2)
          have hfilt_rew :
              ((Finset.Icc L R).filter (fun x : ℕ => (x : ℤ) ≡ v [ZMOD (k : ℤ)] ∧ Nat.Coprime x (γ * δ))).filter
                (fun x : ℕ => r ∣ ((a_lin * (x : ℤ) + b_lin) / (step : ℤ)).natAbs) =
              ((Finset.Icc L R).filter (fun x : ℕ => (x : ℤ) ≡ w [ZMOD (k' : ℤ)] ∧ Nat.Coprime x (γ * δ))).filter
                (fun x : ℕ => (g₂ : ℤ) ∣ a_lin * (x : ℤ) + b_lin) := by
            ext x; simp only [Finset.mem_filter]; constructor
            · rintro ⟨⟨hxI, hxk, hxc⟩, hrx⟩
              obtain ⟨q, hq⟩ := Int.natCast_dvd.mpr hrx
              have hrs_dvd : ((r * step : ℕ) : ℤ) ∣ a_lin * (x : ℤ) + b_lin :=
                ⟨q, by rw [← Int.ediv_mul_cancel (hstep_cong x hxk), hq]; push_cast; ring⟩
              have hg₁s_dvd : ((g₁ * step : ℕ) : ℤ) ∣ a_lin * (x : ℤ) + b_lin :=
                (Int.natCast_dvd_natCast.mpr (Nat.mul_dvd_mul ⟨g₂, hg₁g₂.symm⟩ dvd_rfl)).trans hrs_dvd
              have hg₂_dvd : (g₂ : ℤ) ∣ a_lin * (x : ℤ) + b_lin :=
                (Int.natCast_dvd_natCast.mpr (dvd_trans ⟨g₁, by rw [mul_comm]; exact hg₁g₂.symm⟩ (dvd_mul_right r step))).trans hrs_dvd
              exact ⟨⟨hxI, (hw (x : ℤ)).mp ⟨hxk, (hv_g (x : ℤ)).mp hg₁s_dvd⟩, hxc⟩, hg₂_dvd⟩
            · rintro ⟨⟨hxI, hxw, hxc⟩, hg₂_dvd⟩
              obtain ⟨hxk, hxg₁⟩ := (hw (x : ℤ)).mpr hxw
              have hrs_dvd : ((r * step : ℕ) : ℤ) ∣ a_lin * (x : ℤ) + b_lin := by
                rw [show r * step = g₂ * (g₁ * step) by rw [← hg₁g₂]; ring]
                exact Int.natCast_dvd.mpr (hcop_g₂_g₁s.mul_dvd_of_dvd_of_dvd
                  (Int.natCast_dvd.mp hg₂_dvd) (Int.natCast_dvd.mp ((hv_g (x : ℤ)).mpr hxg₁)))
              obtain ⟨q, hq⟩ := hrs_dvd
              have hdiv : (a_lin * (x : ℤ) + b_lin) / (step : ℤ) = (r : ℤ) * q := by
                rw [show a_lin * (x : ℤ) + b_lin = ((r : ℤ) * q) * (step : ℤ) by rw [hq]; push_cast; ring,
                  Int.mul_ediv_cancel _ (by omega)]
              exact ⟨⟨hxI, hxk, hxc⟩, Int.natCast_dvd.mp ⟨q, hdiv⟩⟩
          rw [hfilt_rew]
          by_cases hw₀_cop : Nat.Coprime w₀ f₁
          · set Sf₂ := (Finset.Icc L R).filter (fun x : ℕ => (x : ℤ) ≡ w [ZMOD (k' : ℤ)] ∧ Nat.Coprime x (f₂ * δ))
            have hset_f₂ :
                (Finset.Icc L R).filter (fun x : ℕ => (x : ℤ) ≡ w [ZMOD (k' : ℤ)] ∧ Nat.Coprime x (γ * δ)) = Sf₂ := by
              ext x; simp only [Sf₂, Finset.mem_filter]; constructor
              · rintro ⟨hxI, hxw, hxc⟩
                exact ⟨hxI, hxw, hxc.coprime_dvd_right (hf₁f₂ ▸ Nat.mul_dvd_mul (dvd_mul_left f₂ f₁) dvd_rfl)⟩
              · rintro ⟨hxI, hxw, hxc⟩
                exact ⟨hxI, hxw, by rw [← hf₁f₂, mul_assoc]; exact ((modEq_coprime_iff (hw_f₁ x hxw)).mpr hw₀_cop).mul_right hxc⟩
            rw [hset_f₂]
            set C₁ : ℂ := eC (((α * (invVal (w₀ * f₂) f₁ : ℤ) : ℤ) : ℝ) / (f₁ : ℝ))
            set α' : ℤ := α * (invVal f₁ f₂ : ℤ)
            set q₂ : ℕ := f₂ / g₂
            have hq₂_mul : g₂ * q₂ = f₂ := Nat.mul_div_cancel' hg₂_dvd_f₂
            have hsum_ortho :
                ∑ x ∈ Sf₂.filter (fun x : ℕ => (g₂ : ℤ) ∣ a_lin * (x : ℤ) + b_lin),
                  eC (((α * (invVal x γ : ℤ) : ℤ) : ℝ) / (γ : ℝ)) =
                C₁ * ((g₂ : ℂ)⁻¹ * ∑ u ∈ Finset.range g₂,
                  eC ((((u : ℤ) * b_lin : ℤ) : ℝ) / (g₂ : ℝ)) *
                  ∑ x ∈ Sf₂, eC ((((α' * (invVal x f₂ : ℤ) + ((u : ℤ) * a_lin * (q₂ : ℤ)) * (x : ℤ)) : ℤ) : ℝ) / (f₂ : ℝ))) := by
              rw [Finset.sum_filter]
              have hterm : ∀ x ∈ Sf₂,
                  (if (g₂ : ℤ) ∣ a_lin * (x : ℤ) + b_lin then eC (((α * (invVal x γ : ℤ) : ℤ) : ℝ) / (γ : ℝ)) else 0) =
                  C₁ * ((g₂ : ℂ)⁻¹ * ∑ u ∈ Finset.range g₂,
                    eC ((((u : ℤ) * b_lin : ℤ) : ℝ) / (g₂ : ℝ)) *
                    eC ((((α' * (invVal x f₂ : ℤ) + ((u : ℤ) * a_lin * (q₂ : ℤ)) * (x : ℤ)) : ℤ) : ℝ) / (f₂ : ℝ))) := by
                intro x hx
                have hxw := (Finset.mem_filter.mp hx).2.1
                have hxf₂ : Nat.Coprime x f₂ := (Finset.mem_filter.mp hx).2.2.coprime_dvd_right (dvd_mul_right f₂ δ)
                have hxγ : Nat.Coprime x (f₁ * f₂) :=
                  ((modEq_coprime_iff (hw_f₁ x hxw)).mpr hw₀_cop).mul_right hxf₂
                have hcrt : eC (((α * (invVal x γ : ℤ) : ℤ) : ℝ) / (γ : ℝ)) =
                    C₁ * eC (((α' * (invVal x f₂ : ℤ) : ℤ) : ℝ) / (f₂ : ℝ)) := by
                  have h1 := eC_crt_inv_split hf₁_pos hf₂_pos hcop_f₁f₂ hxγ α
                  rw [hf₁f₂] at h1; rw [h1]; congr 1
                  · dsimp [C₁]; rw [invVal_eq_of_modEq ((hw_f₁ x hxw).mul_right f₂)]
                  · have hm : invVal (x * f₁) f₂ ≡ invVal f₁ f₂ * invVal x f₂ [MOD f₂] := by
                      rw [mul_comm x f₁]; exact invVal_mul_mod hf₂_pos hcop_f₁f₂ hxf₂
                    obtain ⟨z, hz⟩ := Nat.modEq_iff_dvd.mp hm.symm
                    apply eC_eq_of_int_sub (k := α * z)
                    have hf₂0 : (f₂ : ℝ) ≠ 0 := by positivity
                    have hzR : (invVal (x * f₁) f₂ : ℝ) - (invVal f₁ f₂ : ℝ) * (invVal x f₂ : ℝ) =
                        (f₂ : ℝ) * (z : ℝ) := by exact_mod_cast hz
                    dsimp [α']; push_cast; field_simp [hf₂0]
                    linarith only [congrArg (fun t => (α : ℝ) * t) hzR]
                have hind : (if (g₂ : ℤ) ∣ a_lin * (x : ℤ) + b_lin then (1 : ℂ) else 0) =
                    (g₂ : ℂ)⁻¹ * ∑ u ∈ Finset.range g₂,
                      eC ((((a_lin * (x : ℤ) + b_lin) * (u : ℤ) : ℤ) : ℝ) / (g₂ : ℝ)) := by
                  rw [sum_range_eC_div g₂ hg₂_pos]; split_ifs
                  · exact (inv_mul_cancel₀ (by exact_mod_cast (by omega : g₂ ≠ 0) : (g₂ : ℂ) ≠ 0)).symm
                  · simp
                have hmul_ind :
                    (if (g₂ : ℤ) ∣ a_lin * (x : ℤ) + b_lin then eC (((α * (invVal x γ : ℤ) : ℤ) : ℝ) / (γ : ℝ)) else 0) =
                    eC (((α * (invVal x γ : ℤ) : ℤ) : ℝ) / (γ : ℝ)) *
                      (if (g₂ : ℤ) ∣ a_lin * (x : ℤ) + b_lin then (1 : ℂ) else 0) := by split_ifs <;> simp
                rw [hmul_ind, hcrt, hind]
                have hrearr :
                    C₁ * eC (((α' * (invVal x f₂ : ℤ) : ℤ) : ℝ) / (f₂ : ℝ)) *
                      ((g₂ : ℂ)⁻¹ * ∑ u ∈ Finset.range g₂,
                        eC ((((a_lin * (x : ℤ) + b_lin) * (u : ℤ) : ℤ) : ℝ) / (g₂ : ℝ))) =
                    C₁ * ((g₂ : ℂ)⁻¹ * (eC (((α' * (invVal x f₂ : ℤ) : ℤ) : ℝ) / (f₂ : ℝ)) *
                      ∑ u ∈ Finset.range g₂,
                        eC ((((a_lin * (x : ℤ) + b_lin) * (u : ℤ) : ℤ) : ℝ) / (g₂ : ℝ)))) := by ring
                rw [hrearr, Finset.mul_sum]
                apply congrArg (C₁ * ·); apply congrArg ((g₂ : ℂ)⁻¹ * ·)
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [← eC_add, ← eC_add]; congr 1
                have hg₂0 : (g₂ : ℝ) ≠ 0 := by positivity
                have hq₂0 : (q₂ : ℝ) ≠ 0 := by
                  have : 1 ≤ q₂ := Nat.div_pos (Nat.le_of_dvd (by omega) hg₂_dvd_f₂) hg₂_pos; positivity
                have hf₂_eq : (f₂ : ℝ) = (g₂ : ℝ) * (q₂ : ℝ) := by exact_mod_cast hq₂_mul.symm
                simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
                rw [hf₂_eq]; field_simp [hg₂0, hq₂0]; ring
              rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
              apply congrArg (C₁ * ·); apply congrArg ((g₂ : ℂ)⁻¹ * ·)
              exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
            rw [hsum_ortho, norm_mul, norm_eC, one_mul, norm_mul, norm_inv, Complex.norm_natCast]
            have hmono := div_coprime_rhs_mono (R + 1 - L) k k' step g₁ f₁ f₂ γ δ α α'
              hk hstep hstep_dvd hγ hg₁_pos hf₁_pos hf₂_pos hf₁_dvd_g₁ hf₁f₂ hcop_g₁f₂ hcop_f₁f₂ rfl rfl
            dsimp only at hmono
            have hg₂0 : (g₂ : ℝ) ≠ 0 := by positivity
            calc
              _ ≤ (g₂ : ℝ)⁻¹ * ∑ u ∈ Finset.range g₂,
                    ‖eC ((((u : ℤ) * b_lin : ℤ) : ℝ) / (g₂ : ℝ)) *
                      ∑ x ∈ Sf₂, eC ((((α' * (invVal x f₂ : ℤ) + ((u : ℤ) * a_lin * (q₂ : ℤ)) * (x : ℤ)) : ℤ) : ℝ) / (f₂ : ℝ))‖ :=
                  mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
              _ ≤ (g₂ : ℝ)⁻¹ * ∑ _u ∈ Finset.range g₂, RHS_r :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => by
                    rw [norm_mul, norm_eC, one_mul]
                    exact (incomplete_kloosterman_ap_linear L R k' f₂ δ hk'_pos hf₂_pos hδ w α'
                      ((u : ℤ) * a_lin * (q₂ : ℤ))).trans hmono) (by positivity)
              _ = RHS_r := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hg₂0]
          · have hempty :
                ((Finset.Icc L R).filter (fun x : ℕ => (x : ℤ) ≡ w [ZMOD (k' : ℤ)] ∧ Nat.Coprime x (γ * δ))).filter
                  (fun x : ℕ => (g₂ : ℤ) ∣ a_lin * (x : ℤ) + b_lin) = ∅ :=
              Finset.filter_eq_empty_iff.mpr fun x hx _ => hw₀_cop ((modEq_coprime_iff
                (hw_f₁ x (Finset.mem_filter.mp hx).2.1)).mp
                ((Finset.mem_filter.mp hx).2.2.coprime_dvd_right (dvd_trans ⟨f₂, hf₁f₂.symm⟩ (dvd_mul_right γ δ))))
            rw [hempty, Finset.sum_empty, norm_zero]; exact hRHS_nn
    _ = ((Nat.divisors c₀).card : ℝ) * RHS_r := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = _ := by dsimp [RHS_r]; ring

private lemma abel_summation_filter_eC (L R : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (g : ℕ → ℂ) (φ : ℕ → ℝ) (B V : ℝ) (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hpart : ∀ m ∈ Finset.Icc L R, ‖∑ x ∈ (Finset.Icc L m).filter P, g x‖ ≤ B)
    (hvar : ∑ x ∈ Finset.Ico L R, |φ x - φ (x + 1)| ≤ V) :
    ‖∑ x ∈ (Finset.Icc L R).filter P, g x * eC (φ x)‖ ≤ (1 + 2 * Real.pi * V) * B := by
  by_cases hLR : R < L
  · rw [Finset.Icc_eq_empty (by omega), Finset.filter_empty, Finset.sum_empty, norm_zero]
    have hpi : 0 ≤ 2 * Real.pi * V := mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hV
    exact mul_nonneg (by linarith only [hpi]) hB
  · push Not at hLR
    let f : ℕ → ℂ := fun x => if P x then g x else 0
    have hsum : ∑ x ∈ (Finset.Icc L R).filter P, g x * eC (φ x) = ∑ x ∈ Finset.Icc L R, f x * eC (φ x) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ => by dsimp [f]; split_ifs <;> simp
    rw [hsum]
    refine abel_summation_eC hLR f φ hB (fun m hm => ?_) hvar
    simpa only [f, ← Finset.sum_filter] using hpart m hm

theorem incomplete_kloosterman_ap_phase
    (L R k γ δ : ℕ) (hk : 1 ≤ k) (hγ : 1 ≤ γ) (hδ : 1 ≤ δ) (v α : ℤ)
    (φ : ℕ → ℝ) (V : ℝ) (hV : 0 ≤ V)
    (hvar : ∑ x ∈ Finset.Ico L R, |φ x - φ (x + 1)| ≤ V) :
    let h := Nat.gcd k γ
    let h₁ := gcdInfty k γ
    let γ₁ := γ / h₁
    ‖∑ x ∈ (Finset.Icc L R).filter (fun x : ℕ =>
        (x : ℤ) ≡ v [ZMOD (k : ℤ)] ∧ Nat.Coprime x (γ * δ)),
      eC (((α * (invVal x γ : ℤ) : ℤ) : ℝ) / (γ : ℝ)) * eC (φ x)‖ ≤
    (1 + 2 * Real.pi * V) * (((Nat.divisors δ).card : ℝ) *
      (((Nat.divisors γ₁).card : ℝ) * (Nat.gcd α.natAbs γ₁ : ℝ) *
        (((R + 1 - L : ℕ) : ℝ) / ((γ₁ : ℝ) * (k : ℝ))) +
       3 * ((h₁ : ℝ) / (h : ℝ)) * ((Nat.divisors γ₁).card : ℝ) ^ 2 *
        (Real.log (γ₁ : ℝ) + 1) * Real.sqrt (γ₁ : ℝ))) := by
  dsimp only
  have hγ₁_pos : 1 ≤ γ / gcdInfty k γ := Nat.div_pos (Nat.le_of_dvd (by omega) (gcdInfty_dvd k γ)) (gcdInfty_pos hγ)
  have hlog_nn : 0 ≤ Real.log ((γ / gcdInfty k γ : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hγ₁_pos)
  refine abel_summation_filter_eC L R _ _ φ _ V (by positivity) hV (fun m hm => ?_) hvar
  refine (incomplete_kloosterman_ap L m k γ δ hk hγ hδ v α).trans ?_
  have hlen : ((m + 1 - L : ℕ) : ℝ) ≤ ((R + 1 - L : ℕ) : ℝ) := by
    have := (Finset.mem_Icc.mp hm).2; exact_mod_cast (by omega : m + 1 - L ≤ R + 1 - L)
  gcongr

theorem incomplete_kloosterman_ap_div_coprime_phase
    (L R k step γ δ c₀ : ℕ) (hk : 1 ≤ k) (hstep : 1 ≤ step)
    (hstep_dvd : step ∣ k) (hγ : 1 ≤ γ) (hδ : 1 ≤ δ) (hc₀ : 1 ≤ c₀)
    (v α a_lin b_lin : ℤ)
    (hd_cop : Nat.Coprime a_lin.natAbs (c₀ * step))
    (hstep_cong : ∀ m : ℕ, (m : ℤ) ≡ v [ZMOD (k : ℤ)] → (step : ℤ) ∣ a_lin * (m : ℤ) + b_lin)
    (hck_sqf : ∀ p ∈ c₀.primeFactors, p ∣ k → γ.factorization p ≤ 1)
    (φ : ℕ → ℝ) (V : ℝ) (hV : 0 ≤ V)
    (hvar : ∑ x ∈ Finset.Ico L R, |φ x - φ (x + 1)| ≤ V) :
    let h := Nat.gcd k γ
    let h₁ := gcdInfty k γ
    let γ₁ := γ / h₁
    ‖∑ x ∈ (Finset.Icc L R).filter (fun x : ℕ =>
        (x : ℤ) ≡ v [ZMOD (k : ℤ)] ∧ Nat.Coprime x (γ * δ) ∧
        Nat.Coprime ((a_lin * (x : ℤ) + b_lin) / (step : ℤ)).natAbs c₀),
      eC (((α * (invVal x γ : ℤ) : ℤ) : ℝ) / (γ : ℝ)) * eC (φ x)‖ ≤
    (1 + 2 * Real.pi * V) * (((Nat.divisors c₀).card : ℝ) * ((Nat.divisors δ).card : ℝ) *
      ((Nat.divisors γ₁).card : ℝ) *
      Real.sqrt ((Nat.gcd α.natAbs γ₁ : ℝ) * (γ₁ : ℝ)) *
      (((R + 1 - L : ℕ) : ℝ) / ((γ₁ : ℝ) * (k : ℝ)) +
       3 * ((h₁ : ℝ) / (h : ℝ)) * (Real.log (γ₁ : ℝ) + 1))) := by
  dsimp only
  have hγ₁_pos : 1 ≤ γ / gcdInfty k γ := Nat.div_pos (Nat.le_of_dvd (by omega) (gcdInfty_dvd k γ)) (gcdInfty_pos hγ)
  have hlog_nn : 0 ≤ Real.log ((γ / gcdInfty k γ : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hγ₁_pos)
  refine abel_summation_filter_eC L R _ _ φ _ V (by positivity) hV (fun m hm => ?_) hvar
  refine (incomplete_kloosterman_ap_div_coprime L m k step γ δ c₀ hk hstep hstep_dvd hγ hδ hc₀
    v α a_lin b_lin hd_cop hstep_cong hck_sqf).trans ?_
  have hlen : ((m + 1 - L : ℕ) : ℝ) ≤ ((R + 1 - L : ℕ) : ℝ) := by
    have := (Finset.mem_Icc.mp hm).2; exact_mod_cast (by omega : m + 1 - L ≤ R + 1 - L)
  gcongr

end BettinChandee
