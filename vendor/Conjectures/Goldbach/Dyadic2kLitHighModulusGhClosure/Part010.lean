import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part009


/- Source module ABLBarbanDavenportHalberstam

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Finset
open scoped ArithmeticFunction.Moebius Classical

noncomputable section

def ablUnitClassMass {s : ℕ} (I : Finset ℕ) (a : ℕ → ℂ) (u : (ZMod s)ˣ) : ℂ :=
  ∑ n ∈ I, if (n : ZMod s) = (u : ZMod s) then a n else 0

def ablClassMean {s : ℕ} [NeZero s] (f : (ZMod s)ˣ → ℂ) : ℂ :=
  (∑ u : (ZMod s)ˣ, f u) / (s.totient : ℂ)

def ablClassVariance {s : ℕ} [NeZero s] (f : (ZMod s)ˣ → ℂ) : ℝ :=
  ∑ u : (ZMod s)ˣ, ‖f u - ablClassMean f‖ ^ 2

private theorem abl_totient_cast_ne_zero (s : ℕ) [NeZero s] : (s.totient : ℂ) ≠ 0 := by
  exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos s)).ne'

theorem abl_sum_unitClassMass {s : ℕ} [NeZero s] (I : Finset ℕ) (a : ℕ → ℂ)
    (χ : DirichletCharacter ℂ s) :
    (∑ u : (ZMod s)ˣ, ablUnitClassMass I a u * χ (u : ZMod s)) =
      ∑ n ∈ I, a n * χ (n : ZMod s) := by
  classical
  simp only [ablUnitClassMass, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  by_cases hu : IsUnit (n : ZMod s)
  · obtain ⟨u, hu⟩ := hu
    rw [← hu]
    simp [Units.val_inj, ite_mul]
  · have hne (u : (ZMod s)ˣ) : (n : ZMod s) ≠ (u : ZMod s) := by
      intro h
      exact hu (h ▸ u.isUnit)
    simp [hne, MulChar.map_nonunit χ hu]

theorem abl_sum_sub_classMean {s : ℕ} [NeZero s] (f : (ZMod s)ˣ → ℂ) :
    (∑ u : (ZMod s)ˣ, (f u - ablClassMean f)) = 0 := by
  rw [sum_sub_distrib]
  simp only [ablClassMean, sum_const, nsmul_eq_mul, card_univ, ZMod.card_units_eq_totient]
  rw [mul_div_cancel₀ _ (abl_totient_cast_ne_zero s), sub_self]

private theorem abl_unit_nonprincipal_sum {s : ℕ} [NeZero s]
    {χ : DirichletCharacter ℂ s} (hχ : χ ≠ 1) :
    (∑ u : (ZMod s)ˣ, χ (u : ZMod s)) = 0 := by
  classical
  have hex : ∃ u : (ZMod s)ˣ, χ (u : ZMod s) ≠ 1 := by
    by_contra! h
    apply hχ
    apply MulChar.ext
    intro v
    have h1 : (1 : DirichletCharacter ℂ s) (v : ZMod s) = 1 := MulChar.one_apply v.isUnit
    exact (h v).trans h1.symm
  obtain ⟨u, hu⟩ := hex
  have he := Fintype.sum_equiv (Equiv.mulLeft u)
    (fun v : (ZMod s)ˣ => χ ((u * v : (ZMod s)ˣ) : ZMod s))
    (fun v : (ZMod s)ˣ => χ (v : ZMod s)) (fun _ => rfl)
  simp only [Units.val_mul, map_mul, ← mul_sum] at he
  have hzero := show (χ (u : ZMod s) - 1) * (∑ v : (ZMod s)ˣ, χ (v : ZMod s)) = 0 by
    rw [sub_mul, one_mul, he, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero_of_ne hu)

 
 
theorem abl_classVariance_eq_nonprincipal {s : ℕ} [NeZero s]
    (I : Finset ℕ) (a : ℕ → ℂ) :
    (s.totient : ℝ) * ablClassVariance (ablUnitClassMass (s := s) I a) =
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ s)).erase 1,
        ‖∑ n ∈ I, a n * χ (n : ZMod s)‖ ^ 2 := by
  classical
  let f := ablUnitClassMass (s := s) I a
  rw [ablClassVariance, ← abl_unit_character_energy]
  have hp : (∑ u : (ZMod s)ˣ, (f u - ablClassMean f) * (1 : DirichletCharacter ℂ s) (u : ZMod s)) = 0 := by
    simpa only [MulChar.one_apply (Units.isUnit _), mul_one] using abl_sum_sub_classMean f
  rw [← sum_erase_add _ _ (mem_univ (1 : DirichletCharacter ℂ s)), hp, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
  refine sum_congr rfl fun χ hχ => ?_
  have hχ₁ : χ ≠ 1 := (mem_erase.mp hχ).1
  have hsum : (∑ u : (ZMod s)ˣ, (f u - ablClassMean f) * χ (u : ZMod s)) =
      ∑ n ∈ I, a n * χ (n : ZMod s) := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, abl_unit_nonprincipal_sum hχ₁, mul_zero,
      sub_zero, f, abl_sum_unitClassMass]
  rw [hsum]

  
theorem abl_reduced_class_covariance {s : ℕ} [NeZero s] (f g : (ZMod s)ˣ → ℂ) :
    (∑ u : (ZMod s)ˣ, f u * star (g u)) -
       (∑ u : (ZMod s)ˣ, f u) * star (∑ u : (ZMod s)ˣ, g u) / (s.totient : ℂ) =
    ∑ u : (ZMod s)ˣ, (f u - ablClassMean f) * star (g u - ablClassMean g) := by
  have hf : (s.totient : ℂ) * ablClassMean f = ∑ u : (ZMod s)ˣ, f u := by
    rw [ablClassMean, mul_div_cancel₀]
    exact abl_totient_cast_ne_zero s
  have hg : star (ablClassMean g) = star (∑ u : (ZMod s)ˣ, g u) / (s.totient : ℂ) := by
    simp [ablClassMean]
  simp only [star_sub, sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, nsmul_eq_mul, card_univ, ZMod.card_units_eq_totient, ← star_sum]
  rw [hf, hg]
  have hf' : ablClassMean f * star (∑ u : (ZMod s)ˣ, g u) =
      (∑ u : (ZMod s)ˣ, f u) * star (∑ u : (ZMod s)ˣ, g u) / (s.totient : ℂ) := by
    rw [ablClassMean, div_mul_eq_mul_div]
  rw [hf']
  ring

  
theorem abl_norm_sq_reduced_class_covariance_le {s : ℕ} [NeZero s] (f g : (ZMod s)ˣ → ℂ) :
    ‖(∑ u : (ZMod s)ˣ, f u * star (g u)) -
       (∑ u : (ZMod s)ˣ, f u) * star (∑ u : (ZMod s)ˣ, g u) / (s.totient : ℂ)‖ ^ 2 ≤
    ablClassVariance f * ablClassVariance g := by
  rw [abl_reduced_class_covariance, ablClassVariance, ablClassVariance]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa only [norm_mul, norm_star] using sum_mul_sq_le_sq_mul_sq univ
    (fun u : (ZMod s)ˣ => ‖f u - ablClassMean f‖)
    (fun u : (ZMod s)ˣ => ‖g u - ablClassMean g‖)

private theorem abl_sum_moebius_gcd_eq_coprime (x q : ℕ) (hq : q ≠ 0) :
    (∑ d ∈ q.divisors, if d ∣ x then (μ d : ℂ) else 0) = if x.Coprime q then 1 else 0 := by
  have hg := (Nat.gcd_pos_of_pos_right x (Nat.pos_of_ne_zero hq)).ne'
  rw [← sum_filter]
  have hd : q.divisors.filter (fun d => d ∣ x) = (x.gcd q).divisors := by
    ext d
    simp [Nat.mem_divisors, hq, hg, Nat.dvd_gcd_iff, and_comm]
  rw [hd]
  have he := congrArg (fun f : ArithmeticFunction ℤ => f (x.gcd q)) ArithmeticFunction.moebius_mul_coe_zeta
  change ((μ * ArithmeticFunction.zeta : ArithmeticFunction ℤ) (x.gcd q)) = (1 : ArithmeticFunction ℤ) (x.gcd q) at he
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at he
  exact_mod_cast he

 
 
theorem abl_coprimeCharacterMoment_eq_moebius {d j : ℕ} (hj : j ≠ 0)
    (χ : DirichletCharacter ℂ d) (I : Finset ℕ) (a : ℕ → ℂ) :
    coprimeCharacterMoment χ j I a = ∑ t ∈ j.divisors, (μ t : ℂ) *
      ∑ n ∈ I.filter (fun n => t ∣ n), a n * χ (n : ZMod d) := by
  classical
  simp only [coprimeCharacterMoment, sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  have he : (∑ t ∈ j.divisors, (μ t : ℂ) * (if t ∣ n then a n * χ (n : ZMod d) else 0)) =
      (∑ t ∈ j.divisors, if t ∣ n then (μ t : ℂ) else 0) * (a n * χ (n : ZMod d)) := by
    rw [sum_mul]
    refine sum_congr rfl fun t _ => ?_
    split_ifs <;> simp
  rw [he, abl_sum_moebius_gcd_eq_coprime n j hj]
  split_ifs <;> simp

def ablDilatedSupport (X t : ℕ) (I : Finset ℕ) : Finset ℕ :=
  (Ioc 0 (X / t)).filter (fun n => t * n ∈ I)

theorem abl_sum_dvd_eq_dilated {d X t : ℕ} (ht : 0 < t) (χ : DirichletCharacter ℂ d)
    (I : Finset ℕ) (a : ℕ → ℂ) (hI : I ⊆ Ioc 0 X) :
    (∑ x ∈ I.filter (fun x => t ∣ x), a x * χ (x : ZMod d)) =
      χ (t : ZMod d) * ∑ n ∈ ablDilatedSupport X t I, a (t * n) * χ (n : ZMod d) := by
  classical
  rw [mul_sum]
  symm
  refine sum_bij (fun n _ => t * n) ?_ ?_ ?_ ?_
  · intro n hn
    exact mem_filter.mpr ⟨(mem_filter.mp hn).2, dvd_mul_right _ _⟩
  · intro x _ y _ he
    exact Nat.eq_of_mul_eq_mul_left ht he
  · intro x hx
    obtain ⟨hxI, n, rfl⟩ := mem_filter.mp hx
    refine ⟨n, mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, hxI⟩, rfl⟩
    · by_contra! hn
      have hp := (mem_Ioc.mp (hI hxI)).1
      simp [Nat.eq_zero_of_le_zero hn] at hp
    · rw [Nat.le_div_iff_mul_le ht, mul_comm]
      exact (mem_Ioc.mp (hI hxI)).2
  · intro n _
    rw [Nat.cast_mul, map_mul]
    ring

 
 
theorem abl_norm_sq_coprimeCharacterMoment_le {d j X : ℕ} (hj : j ≠ 0) [NeZero d]
    (χ : DirichletCharacter ℂ d) (I : Finset ℕ) (a : ℕ → ℂ) (hI : I ⊆ Ioc 0 X) :
    ‖coprimeCharacterMoment χ j I a‖ ^ 2 ≤ (j.divisors.card : ℝ) *
      ∑ t ∈ j.divisors, ‖∑ n ∈ ablDilatedSupport X t I, a (t * n) * χ (n : ZMod d)‖ ^ 2 := by
  let B (t : ℕ) : ℂ := ∑ n ∈ ablDilatedSupport X t I, a (t * n) * χ (n : ZMod d)
  rw [abl_coprimeCharacterMoment_eq_moebius hj]
  have hs : (∑ t ∈ j.divisors, (μ t : ℂ) * ∑ n ∈ I.filter (fun n => t ∣ n), a n * χ (n : ZMod d)) =
      ∑ t ∈ j.divisors, (μ t : ℂ) * (χ (t : ZMod d) * B t) :=
    sum_congr rfl fun t ht => by rw [abl_sum_dvd_eq_dilated (Nat.pos_of_mem_divisors ht) χ I a hI]
  rw [hs]
  have hTriangle : ‖∑ t ∈ j.divisors, (μ t : ℂ) * (χ (t : ZMod d) * B t)‖ ≤
      ∑ t ∈ j.divisors, ‖B t‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)
    rw [norm_mul, norm_mul, ← mul_assoc]
    have hμ : ‖(μ t : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := t)
    have hχ := DirichletCharacter.norm_le_one χ (t : ZMod d)
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_of_le_one_left (norm_nonneg _) hμ).trans hχ)
  refine (pow_le_pow_left₀ (norm_nonneg _) hTriangle 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq j.divisors (fun _ => (1 : ℝ)) (fun t => ‖B t‖)

  
def ablPrimitiveInducedVarianceTerm (d j : ℕ) (I : Finset ℕ) (a : ℕ → ℂ) : ℝ :=
  if hd : 0 < d then
    letI : NeZero d := ⟨hd.ne'⟩
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
      ‖coprimeCharacterMoment χ j I a‖ ^ 2) / ((d * j).totient : ℝ)
  else 0

theorem abl_primitiveInducedVarianceTerm_le {d j X : ℕ} (hd : 0 < d) (hj : 0 < j)
    (I : Finset ℕ) (a : ℕ → ℂ) (hI : I ⊆ Ioc 0 X) :
    ablPrimitiveInducedVarianceTerm d j I a ≤ (j.divisors.card : ℝ) / (j.totient : ℝ) *
      ∑ t ∈ j.divisors, ablPrimitiveVarianceTerm d (ablDilatedSupport X t I) (fun n => a (t * n)) := by
  let _ : NeZero d := ⟨hd.ne'⟩
  let P : Finset (DirichletCharacter ℂ d) := univ.filter DirichletCharacter.IsPrimitive
  let F (t : ℕ) (χ : DirichletCharacter ℂ d) : ℝ :=
    ‖∑ n ∈ ablDilatedSupport X t I, a (t * n) * χ (n : ZMod d)‖ ^ 2
  have hφd : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hφj : (0 : ℝ) < j.totient := by exact_mod_cast Nat.totient_pos.mpr hj
  have hφ : (d.totient : ℝ) * (j.totient : ℝ) ≤ ((d * j).totient : ℝ) := by
    exact_mod_cast Nat.totient_super_multiplicative d j
  unfold ablPrimitiveInducedVarianceTerm ablPrimitiveVarianceTerm
  simp only [dite_eq_left hd]
  change (∑ χ ∈ P, ‖coprimeCharacterMoment χ j I a‖ ^ 2) / ((d * j).totient : ℝ) ≤
    _ * ∑ t ∈ j.divisors, (∑ χ ∈ P, F t χ) / (d.totient : ℝ)
  calc
    _ ≤ (∑ χ ∈ P, ‖coprimeCharacterMoment χ j I a‖ ^ 2) / ((d.totient : ℝ) * (j.totient : ℝ)) :=
      div_le_div_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _) (mul_pos hφd hφj) hφ
    _ ≤ (∑ χ ∈ P, (j.divisors.card : ℝ) * ∑ t ∈ j.divisors, F t χ) /
        ((d.totient : ℝ) * (j.totient : ℝ)) :=
      div_le_div_of_nonneg_right
        (sum_le_sum fun χ _ => abl_norm_sq_coprimeCharacterMoment_le hj.ne' χ I a hI) (mul_nonneg hφd.le hφj.le)
    _ = _ := by rw [← mul_sum, sum_comm, ← sum_div]; ring

  
theorem abl_sum_primitiveInducedVarianceTerm_le {A B X j : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hj : 0 < j) (S : Finset ℕ)
    (hS : ∀ d ∈ S, A ≤ d ∧ d ≤ B) (I : Finset ℕ) (a : ℕ → ℂ) (hI : I ⊆ Ioc 0 X) :
    (∑ d ∈ S, ablPrimitiveInducedVarianceTerm d j I a) ≤
      (j.divisors.card : ℝ) / (j.totient : ℝ) * ∑ t ∈ j.divisors,
        (2 * ((B : ℝ) ^ 2 + (1 + (2 * Real.pi) ^ 2) * ((X / t : ℕ) + 1 : ℝ)) / (A : ℝ)) *
        ∑ n ∈ ablDilatedSupport X t I, ‖a (t * n)‖ ^ 2 := by
  calc
    _ ≤ ∑ d ∈ S, (j.divisors.card : ℝ) / (j.totient : ℝ) *
      ∑ t ∈ j.divisors, ablPrimitiveVarianceTerm d (ablDilatedSupport X t I) (fun n => a (t * n)) :=
      sum_le_sum fun d hd => abl_primitiveInducedVarianceTerm_le (hA.trans_le (hS d hd).1) hj I a hI
    _ ≤ _ := by
      rw [← mul_sum, sum_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine sum_le_sum fun t _ => abl_sum_primitiveVarianceTerm_le hA hB S hS (by positivity) _ _ ?_
      intro n hn
      have ht := (mem_Ioc.mp (mem_filter.mp hn).1).2
      exact_mod_cast (show n ≤ X / t + 1 by omega)

private theorem abl_changeLevel_moment_of_mul {s d j : ℕ} (he : d * j = s)
    (hd : d ∣ s) (χ : DirichletCharacter ℂ d) (I : Finset ℕ) (a : ℕ → ℂ) :
    (∑ n ∈ I, a n * χ.changeLevel hd (n : ZMod s)) = coprimeCharacterMoment χ j I a := by
  subst s
  exact sum_changeLevel_natCast χ I a

local instance (d : ℕ) : Fintype {χ : DirichletCharacter ℂ d // χ.IsPrimitive} := Fintype.ofFinite _

  
theorem abl_sum_ambientVariance_eq_conductors {s : ℕ} [NeZero s]
    (P : ℕ → Prop) [DecidablePred P] (I : Finset ℕ) (a : ℕ → ℂ) :
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ s)).filter (fun χ => P χ.conductor),
        ‖∑ n ∈ I, a n * χ (n : ZMod s)‖ ^ 2) / (s.totient : ℝ) =
      ∑ d ∈ s.divisors.filter P, ablPrimitiveInducedVarianceTerm d (s / d) I a := by
  let F (χ : DirichletCharacter ℂ s) : ℝ :=
    if P χ.conductor then ‖∑ n ∈ I, a n * χ (n : ZMod s)‖ ^ 2 / (s.totient : ℝ) else 0
  classical
  rw [sum_div, sum_filter]
  change _ = _
  calc
    _ = ∑ χ : DirichletCharacter ℂ s, F χ := by
      refine sum_congr rfl fun χ _ => ?_
      by_cases hc : P χ.conductor <;> simp [F, hc]
    _ = ∑ z : (Σ d : {d : ℕ // d ∈ s.divisors}, {χ : DirichletCharacter ℂ d.1 // χ.IsPrimitive}),
        F (primitiveConductorEquiv s z) :=
      (Fintype.sum_equiv (primitiveConductorEquiv s) _ _ (fun _ => rfl)).symm
    _ = ∑ d ∈ s.divisors.filter P, ablPrimitiveInducedVarianceTerm d (s / d) I a := by
      rw [Fintype.sum_sigma, sum_filter,
        ← sum_attach s.divisors (fun d => if P d then ablPrimitiveInducedVarianceTerm d (s / d) I a else 0)]
      refine sum_congr rfl fun (d : {d : ℕ // d ∈ s.divisors}) _ => ?_
      have hd := Nat.dvd_of_mem_divisors d.property
      have he := Nat.mul_div_cancel' hd
      have hd₀ := Nat.pos_of_mem_divisors d.property
      have hF (z : {χ : DirichletCharacter ℂ d.1 // χ.IsPrimitive}) :
          F (primitiveConductorEquiv s ⟨d, z⟩) = if P d.1 then
            ‖coprimeCharacterMoment z.1 (s / d.1) I a‖ ^ 2 / (s.totient : ℝ) else 0 := by
        dsimp only [F]
        rw [primitiveConductorEquiv_conductor]
        by_cases hP : P d.1
        · rw [ite_eq_left hP, ite_eq_left hP, primitiveConductorEquiv_apply,
            abl_changeLevel_moment_of_mul he hd]
        · simp [hP]
      simp only [hF]
      by_cases hP : P d.1
      · simp only [ite_eq_left hP, ablPrimitiveInducedVarianceTerm, dite_eq_left hd₀, he]
        rw [sum_div]
        exact (sum_subtype (p := DirichletCharacter.IsPrimitive)
          ((univ : Finset (DirichletCharacter ℂ d.1)).filter DirichletCharacter.IsPrimitive)
          (fun χ => by simp) (fun χ => ‖coprimeCharacterMoment χ (s / d.1) I a‖ ^ 2 / (s.totient : ℝ))).symm
      · simp [hP]

  
theorem abl_classVariance_eq_sum_induced {s : ℕ} [NeZero s] (I : Finset ℕ) (a : ℕ → ℂ) :
    ablClassVariance (ablUnitClassMass (s := s) I a) =
      ∑ d ∈ s.divisors.filter (fun d => 1 < d), ablPrimitiveInducedVarianceTerm d (s / d) I a := by
  have hφ : (0 : ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos s)
  rw [← abl_sum_ambientVariance_eq_conductors (fun d => 1 < d), eq_div_iff hφ.ne', mul_comm]
  rw [abl_classVariance_eq_nonprincipal]
  congr 1
  ext χ
  simp only [mem_erase, mem_univ, and_true, mem_filter, true_and, ne_eq,
    DirichletCharacter.eq_one_iff_conductor_eq_one]
  have hp := Nat.pos_of_ne_zero χ.conductor_ne_zero
  omega

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module ABLClassVarianceWeights

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Finset

noncomputable section

theorem abl_classVariance_nonneg {s : ℕ} [NeZero s] (f : (ZMod s)ˣ → ℂ) :
    0 ≤ ablClassVariance f := sum_nonneg fun _ _ => sq_nonneg _

theorem abl_classVariance_le_mass {s : ℕ} [NeZero s] (I : Finset ℕ) (a : ℕ → ℂ) :
    ablClassVariance (ablUnitClassMass (s := s) I a) ≤
      ∑ u : (ZMod s)ˣ, ‖ablUnitClassMass I a u‖ ^ 2 := by
  classical
  have hφ : (0 : ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos s)
  apply le_of_mul_le_mul_left _ hφ
  rw [abl_classVariance_eq_nonprincipal, ← abl_unit_character_energy]
  simp only [abl_sum_unitClassMass]
  exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => sq_nonneg _)

private theorem abl_card_residue_fiber_le {s X : ℕ} (I : Finset ℕ)
    (hI : I ⊆ Ioc 0 X) (u : ZMod s) :
    (I.filter (fun n : ℕ => (n : ZMod s) = u)).card ≤ X / s + 1 := by
  classical
  rw [← card_range (X / s + 1)]
  refine card_le_card_of_injOn (fun n => n / s) ?_ ?_
  · intro n hn
    have h := Nat.div_le_div_right (mem_Ioc.mp (hI (mem_filter.mp hn).1)).2 (c := s)
    exact mem_range.mpr (Nat.lt_succ_of_le h)
  · intro x hx y hy hxy
    have he : (x : ZMod s) = (y : ZMod s) :=
      (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have hr := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
    change x / s = y / s at hxy
    change x % s = y % s at hr
    calc
      x = s * (x / s) + x % s := (Nat.div_add_mod x s).symm
      _ = s * (y / s) + y % s := by rw [hxy, hr]
      _ = y := Nat.div_add_mod y s

  
theorem abl_classVariance_le_trivial {s X : ℕ} [NeZero s] (I : Finset ℕ) (a : ℕ → ℂ)
    (hI : I ⊆ Ioc 0 X) : ablClassVariance (ablUnitClassMass (s := s) I a) ≤
      ((X / s : ℕ) + 1 : ℝ) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  classical
  let J (u : (ZMod s)ˣ) := I.filter (fun n : ℕ => (n : ZMod s) = (u : ZMod s))
  have hf (u : (ZMod s)ˣ) : ablUnitClassMass I a u = ∑ n ∈ J u, a n := (sum_filter ..).symm
  have hpoint (u : (ZMod s)ˣ) : ‖ablUnitClassMass I a u‖ ^ 2 ≤
      ((X / s : ℕ) + 1 : ℝ) * ∑ n ∈ J u, ‖a n‖ ^ 2 := by
    rw [hf]
    have he := sum_mul_sq_le_sq_mul_sq (J u) (fun _ => (1 : ℝ)) (fun n => ‖a n‖)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at he
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (he.trans ?_)
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
    exact_mod_cast abl_card_residue_fiber_le I hI (u : ZMod s)
  calc
    _ ≤ ∑ u : (ZMod s)ˣ, ‖ablUnitClassMass I a u‖ ^ 2 := abl_classVariance_le_mass I a
    _ ≤ ∑ u : (ZMod s)ˣ, ((X / s : ℕ) + 1 : ℝ) * ∑ n ∈ J u, ‖a n‖ ^ 2 :=
      sum_le_sum fun u _ => hpoint u
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simp only [J, sum_filter]
      rw [sum_comm]
      refine sum_le_sum fun n _ => ?_
      by_cases hu : IsUnit (n : ZMod s)
      · obtain ⟨u, hu⟩ := hu
        rw [← hu]
        simp [Units.val_inj, eq_comm (a := u)]
      · have hne (u : (ZMod s)ˣ) : (n : ZMod s) ≠ (u : ZMod s) := by
          intro h
          exact hu (h ▸ u.isUnit)
        simp [hne]

def ablModulusVariance (s : ℕ) (I : Finset ℕ) (a : ℕ → ℂ) : ℝ :=
  if hs : 0 < s then
    let _ : NeZero s := ⟨hs.ne'⟩
    ablClassVariance (ablUnitClassMass (s := s) I a)
  else 0

theorem ablModulusVariance_nonneg (s : ℕ) (I : Finset ℕ) (a : ℕ → ℂ) :
    0 ≤ ablModulusVariance s I a := by
  by_cases hs : 0 < s
  · let _ : NeZero s := ⟨hs.ne'⟩
    simp only [ablModulusVariance, dite_eq_left hs]
    exact abl_classVariance_nonneg _
  · simp [ablModulusVariance, hs]

  
theorem abl_sq_weighted_modulusVariance_le {X : ℕ} (S I : Finset ℕ) (a : ℕ → ℂ)
    (w : ℕ → ℝ) (hS : ∀ s ∈ S, 0 < s) (hI : I ⊆ Ioc 0 X) :
    (∑ s ∈ S, w s * ablModulusVariance s I a) ^ 2 ≤
      (∑ s ∈ S, ablModulusVariance s I a) * (∑ n ∈ I, ‖a n‖ ^ 2) *
        (∑ s ∈ S, w s ^ 2 * ((X / s : ℕ) + 1 : ℝ)) := by
  let V (s : ℕ) := ablModulusVariance s I a
  have hV (s : ℕ) : 0 ≤ V s := ablModulusVariance_nonneg s I a
  have hcs := sum_mul_sq_le_sq_mul_sq S (fun s => Real.sqrt (V s)) (fun s => w s * Real.sqrt (V s))
  simp_rw [mul_comm (Real.sqrt (V _)) (_ * _), mul_assoc, ← sq, Real.sq_sqrt (hV _),
    mul_pow] at hcs
  simp_rw [Real.sq_sqrt (hV _)] at hcs
  refine hcs.trans ?_
  rw [mul_assoc, show (∑ n ∈ I, ‖a n‖ ^ 2) * (∑ s ∈ S, w s ^ 2 * ((X / s : ℕ) + 1 : ℝ)) =
    ∑ s ∈ S, (∑ n ∈ I, ‖a n‖ ^ 2) * (w s ^ 2 * ((X / s : ℕ) + 1 : ℝ)) from mul_sum ..]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => hV _)
  refine sum_le_sum fun s hs => ?_
  have hs₀ := hS s hs
  let _ : NeZero s := ⟨hs₀.ne'⟩
  have hp := abl_classVariance_le_trivial (s := s) I a hI
  have hv : V s = ablClassVariance (ablUnitClassMass (s := s) I a) := by simp [V, ablModulusVariance, hs₀]
  rw [hv]
  exact (mul_le_mul_of_nonneg_left hp (sq_nonneg (w s))).trans_eq (by ring)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module ABLWeightedClassCovariance

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Finset

noncomputable section

def ablClassCovariance {s : ℕ} [NeZero s] (f g : (ZMod s)ˣ → ℂ) : ℂ :=
  (∑ u : (ZMod s)ˣ, f u * star (g u)) -
    (∑ u : (ZMod s)ˣ, f u) * star (∑ u : (ZMod s)ˣ, g u) / (s.totient : ℂ)

def ablModulusCovariance (s : ℕ) (I J : Finset ℕ) (a b : ℕ → ℂ) : ℂ :=
  if hs : 0 < s then
    let _ : NeZero s := ⟨hs.ne'⟩
    ablClassCovariance (ablUnitClassMass (s := s) I a) (ablUnitClassMass J b)
  else 0

private theorem abl_sum_classMass_eq {s : ℕ} [NeZero s] (I : Finset ℕ) (a : ℕ → ℂ) :
    (∑ u : (ZMod s)ˣ, ablUnitClassMass I a u) = ∑ n ∈ I.filter (fun n => n.Coprime s), a n := by
  have he := abl_sum_unitClassMass (s := s) I a (1 : DirichletCharacter ℂ s)
  simp only [MulChar.one_apply (Units.isUnit _), mul_one] at he
  rw [he, sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases hc : n.Coprime s
  · rw [ite_eq_left hc, MulChar.one_apply ((ZMod.isUnit_iff_coprime n s).mpr hc), mul_one]
  · rw [ite_eq_right hc, MulChar.map_nonunit _ (fun h => hc ((ZMod.isUnit_iff_coprime n s).mp h)), mul_zero]

private theorem abl_sum_classMass_mul_eq {s : ℕ} [NeZero s] (I J : Finset ℕ) (a b : ℕ → ℂ) :
    (∑ u : (ZMod s)ˣ, ablUnitClassMass I a u * star (ablUnitClassMass J b u)) =
      ∑ x ∈ I.filter (fun n => n.Coprime s), ∑ y ∈ J.filter (fun n => n.Coprime s),
        if (x : ZMod s) = (y : ZMod s) then a x * star (b y) else 0 := by
  classical
  let F (u : (ZMod s)ˣ) (x y : ℕ) : ℂ :=
    (if (x : ZMod s) = (u : ZMod s) then a x else 0) *
      star (if (y : ZMod s) = (u : ZMod s) then b y else 0)
  let G (x y : ℕ) : ℂ := if (x : ZMod s) = (y : ZMod s) then a x * star (b y) else 0
  have hPair (x y : ℕ) : (∑ u : (ZMod s)ˣ, F u x y) =
      if x.Coprime s then (if y.Coprime s then G x y else 0) else 0 := by
    by_cases hx : x.Coprime s
    · obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime x s).mpr hx
      rw [ite_eq_left hx, sum_eq_single u]
      · dsimp only [F, G]
        rw [ite_eq_left hu.symm]
        by_cases hy : y.Coprime s
        · rw [ite_eq_left hy]
          by_cases he : (x : ZMod s) = (y : ZMod s)
          · rw [ite_eq_left (he.symm.trans hu.symm), ite_eq_left he]
          · rw [ite_eq_right he, ite_eq_right (fun h => he (hu.symm.trans h.symm)), star_zero, mul_zero]
        · rw [ite_eq_right hy]
          have he : (y : ZMod s) ≠ (u : ZMod s) := fun h => hy ((ZMod.isUnit_iff_coprime y s).mp (h ▸ u.isUnit))
          rw [ite_eq_right he, star_zero, mul_zero]
      · intro v _ hv
        have hne : (x : ZMod s) ≠ (v : ZMod s) := fun h => hv (Units.ext (h.symm.trans hu.symm))
        simp only [F, ite_eq_right hne, zero_mul]
      · simp
    · rw [ite_eq_right hx]
      refine sum_eq_zero fun u _ => ?_
      have he : (x : ZMod s) ≠ (u : ZMod s) := fun h => hx ((ZMod.isUnit_iff_coprime x s).mp (h ▸ u.isUnit))
      simp only [F, ite_eq_right he, zero_mul]
  calc
    _ = ∑ u : (ZMod s)ˣ, ∑ x ∈ I, ∑ y ∈ J, F u x y := by
      simp only [ablUnitClassMass, star_sum, sum_mul, mul_sum, F]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ x ∈ I, ∑ y ∈ J, ∑ u : (ZMod s)ˣ, F u x y := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_comm
    _ = _ := by
      simp only [hPair, sum_filter]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x.Coprime s
      · simp only [ite_eq_left hx, G]
      · simp only [ite_eq_right hx, sum_const_zero]

 
 
theorem abl_modulusCovariance_eq_pair_kernel {s : ℕ} (hs : 0 < s)
    (I J : Finset ℕ) (a b : ℕ → ℂ) :
    ablModulusCovariance s I J a b =
      ∑ x ∈ I.filter (fun n => n.Coprime s), ∑ y ∈ J.filter (fun n => n.Coprime s),
        (a x * star (b y)) * ((if (x : ZMod s) = (y : ZMod s) then (1 : ℂ) else 0) - (s.totient : ℂ)⁻¹) := by
  let _ : NeZero s := ⟨hs.ne'⟩
  rw [ablModulusCovariance, dite_eq_left hs, ablClassCovariance,
    abl_sum_classMass_mul_eq, abl_sum_classMass_eq, abl_sum_classMass_eq]
  have he : (∑ x ∈ I.filter (fun n => n.Coprime s), a x) * star
        (∑ y ∈ J.filter (fun n => n.Coprime s), b y) / (s.totient : ℂ) =
      ∑ x ∈ I.filter (fun n => n.Coprime s), ∑ y ∈ J.filter (fun n => n.Coprime s),
        (a x * star (b y)) * (s.totient : ℂ)⁻¹ := by
    rw [star_sum, sum_mul, sum_div]
    simp_rw [mul_sum, sum_div, div_eq_mul_inv]
  rw [he, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split_ifs
  · rw [mul_sub, mul_one]
  · rw [mul_sub, mul_zero]

 
 
theorem abl_sq_weighted_modulusCovariance_le (S I J : Finset ℕ) (a b : ℕ → ℂ)
    (w : ℕ → ℝ) (hw : ∀ s ∈ S, 0 ≤ w s) :
    (∑ s ∈ S, w s * ‖ablModulusCovariance s I J a b‖) ^ 2 ≤
      (∑ s ∈ S, w s * ablModulusVariance s I a) * (∑ s ∈ S, w s * ablModulusVariance s J b) := by
  let A (s : ℕ) := Real.sqrt (w s * ablModulusVariance s I a)
  let B (s : ℕ) := Real.sqrt (w s * ablModulusVariance s J b)
  have hA (s : ℕ) (hs : s ∈ S) : A s ^ 2 = w s * ablModulusVariance s I a :=
    Real.sq_sqrt (mul_nonneg (hw s hs) (ablModulusVariance_nonneg s I a))
  have hB (s : ℕ) (hs : s ∈ S) : B s ^ 2 = w s * ablModulusVariance s J b :=
    Real.sq_sqrt (mul_nonneg (hw s hs) (ablModulusVariance_nonneg s J b))
  have hp (s : ℕ) (hs : s ∈ S) : w s * ‖ablModulusCovariance s I J a b‖ ≤ A s * B s := by
    apply (sq_le_sq₀ (mul_nonneg (hw s hs) (norm_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    rw [mul_pow, mul_pow, hA s hs, hB s hs]
    rw [show w s * ablModulusVariance s I a * (w s * ablModulusVariance s J b) =
        w s ^ 2 * (ablModulusVariance s I a * ablModulusVariance s J b) by ring]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    by_cases hs₀ : 0 < s
    · let _ : NeZero s := ⟨hs₀.ne'⟩
      simp only [ablModulusVariance, ablModulusCovariance, dite_eq_left hs₀, ablClassCovariance]
      exact abl_norm_sq_reduced_class_covariance_le _ _
    · simp [ablModulusVariance, ablModulusCovariance, hs₀]
  have hsum : 0 ≤ ∑ s ∈ S, w s * ‖ablModulusCovariance s I J a b‖ :=
    sum_nonneg fun s hs => mul_nonneg (hw s hs) (norm_nonneg _)
  refine (pow_le_pow_left₀ hsum (sum_le_sum hp) 2).trans
    ((sum_mul_sq_le_sq_mul_sq S A B).trans_eq ?_)
  rw [sum_congr rfl hA, sum_congr rfl hB]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module ABLCovarianceModulusMultiplicity

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Finset

noncomputable section

def ablTripleModulus (t : ℕ × ℕ × ℕ) : ℕ := t.1 * t.2.1 * t.2.2

theorem abl_card_tripleModulus_fiber_le (T : Finset (ℕ × ℕ × ℕ)) {s : ℕ} (hs : 0 < s) :
    (T.filter (fun t => ablTripleModulus t = s)).card ≤ s.divisors.card ^ 2 := by
  have hcard := card_le_card_of_injOn
    (s := T.filter (fun t => ablTripleModulus t = s)) (t := s.divisors ×ˢ s.divisors)
    (fun t => (t.1, t.2.1))
    (by
      intro t ht
      have he : t.1 * t.2.1 * t.2.2 = s := (mem_filter.mp ht).2
      have hd₁ : t.1 ∣ s := he ▸ (dvd_mul_right t.1 t.2.1).trans (dvd_mul_right _ _)
      have hd₂ : t.2.1 ∣ s := he ▸ (dvd_mul_left t.2.1 t.1).trans (dvd_mul_right _ _)
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd₁, hs.ne'⟩, Nat.mem_divisors.mpr ⟨hd₂, hs.ne'⟩⟩)
    (by
      rintro ⟨q, d, e⟩ h ⟨q', d', e'⟩ h' he
      have hq : q = q' := congrArg Prod.fst he
      have hd : d = d' := congrArg Prod.snd he
      subst q'
      subst d'
      have h₁ : q * d * e = s := (mem_filter.mp h).2
      have h₂ : q * d * e' = s := (mem_filter.mp h').2
      have h₀ : 0 < q * d := Nat.pos_of_ne_zero fun hqd => hs.ne' (by simpa [hqd] using h₁.symm)
      have hee := Nat.eq_of_mul_eq_mul_left h₀ (h₁.trans h₂.symm)
      subst e'
      rfl)
  simpa only [card_product, pow_two] using hcard

  
theorem abl_norm_triple_modulusCovariance_le {D K : ℕ} (T : Finset (ℕ × ℕ × ℕ))
    (hT : ∀ t ∈ T, 0 < ablTripleModulus t ∧ ablTripleModulus t ≤ D)
    (c : ℕ × ℕ × ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ t ∈ T, ‖c t‖ ≤ C * ((ablTripleModulus t).divisors.card : ℝ) ^ K)
    (I J : Finset ℕ) (a b : ℕ → ℂ) :
    ‖∑ t ∈ T, c t * ablModulusCovariance (ablTripleModulus t) I J a b‖ ≤
      C * ∑ s ∈ Ioc 0 D, (s.divisors.card : ℝ) ^ (K + 2) * ‖ablModulusCovariance s I J a b‖ := by
  classical
  let W (s : ℕ) : ℝ := ‖ablModulusCovariance s I J a b‖
  let f (t : ℕ × ℕ × ℕ) : ℝ := ‖c t‖ * W (ablTripleModulus t)
  have hmaps : ∀ t ∈ T, ablTripleModulus t ∈ Ioc 0 D := fun t ht => mem_Ioc.mpr (hT t ht)
  calc
    _ ≤ ∑ t ∈ T, f t := by
      simpa only [f, W, norm_mul] using norm_sum_le T (fun t => c t * ablModulusCovariance (ablTripleModulus t) I J a b)
    _ = ∑ s ∈ Ioc 0 D, ∑ t ∈ T.filter (fun t => ablTripleModulus t = s), f t :=
      (sum_fiberwise_of_maps_to hmaps f).symm
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun s hs => ?_
      calc
        _ ≤ ∑ _ ∈ T.filter (fun t => ablTripleModulus t = s), C * (s.divisors.card : ℝ) ^ K * W s := by
          refine sum_le_sum fun t ht => ?_
          obtain ⟨ht, he⟩ := mem_filter.mp ht
          dsimp only [f]
          rw [he]
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          simpa only [he] using hc t ht
        _ = ((T.filter (fun t => ablTripleModulus t = s)).card : ℝ) * (C * (s.divisors.card : ℝ) ^ K * W s) := by
          simp only [sum_const, nsmul_eq_mul]
        _ ≤ ((s.divisors.card : ℝ) ^ 2) * (C * (s.divisors.card : ℝ) ^ K * W s) := by
          apply mul_le_mul_of_nonneg_right _ (by dsimp only [W]; positivity)
          exact_mod_cast abl_card_tripleModulus_fiber_le T (mem_Ioc.mp hs).1
        _ = _ := by rw [pow_add]; ring

 
 
theorem abl_sq_norm_triple_modulusCovariance_le {D K : ℕ} (T : Finset (ℕ × ℕ × ℕ))
    (hT : ∀ t ∈ T, 0 < ablTripleModulus t ∧ ablTripleModulus t ≤ D)
    (c : ℕ × ℕ × ℕ → ℂ) {C B : ℝ} (hC : 0 ≤ C)
    (hc : ∀ t ∈ T, ‖c t‖ ≤ C * ((ablTripleModulus t).divisors.card : ℝ) ^ K)
    (I J : Finset ℕ) (a b : ℕ → ℂ)
    (hVa : (∑ s ∈ Ioc 0 D, (s.divisors.card : ℝ) ^ (K + 2) * ablModulusVariance s I a) ^ 2 ≤ B)
    (hVb : (∑ s ∈ Ioc 0 D, (s.divisors.card : ℝ) ^ (K + 2) * ablModulusVariance s J b) ^ 2 ≤ B) :
    ‖∑ t ∈ T, c t * ablModulusCovariance (ablTripleModulus t) I J a b‖ ^ 2 ≤ C ^ 2 * B := by
  let w (s : ℕ) : ℝ := (s.divisors.card : ℝ) ^ (K + 2)
  let S := Ioc 0 D
  let Va : ℝ := ∑ s ∈ S, w s * ablModulusVariance s I a
  let Vb : ℝ := ∑ s ∈ S, w s * ablModulusVariance s J b
  have hw (s : ℕ) (_ : s ∈ S) : 0 ≤ w s := by dsimp only [w]; positivity
  have ha : 0 ≤ Va := sum_nonneg fun s hs => mul_nonneg (hw s hs) (ablModulusVariance_nonneg _ _ _)
  have hb : 0 ≤ Vb := sum_nonneg fun s hs => mul_nonneg (hw s hs) (ablModulusVariance_nonneg _ _ _)
  have hB : 0 ≤ B := (sq_nonneg Va).trans hVa
  have he : Va * Vb ≤ B := by
    calc
      _ ≤ Real.sqrt B * Real.sqrt B := mul_le_mul ((Real.le_sqrt ha hB).mpr hVa)
        ((Real.le_sqrt hb hB).mpr hVb) hb (Real.sqrt_nonneg _)
      _ = _ := by rw [← pow_two, Real.sq_sqrt hB]
  have hNorm := abl_norm_triple_modulusCovariance_le T hT c hC hc I J a b
  change _ ≤ C * ∑ s ∈ S, w s * ‖ablModulusCovariance s I J a b‖ at hNorm
  refine (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (abl_sq_weighted_modulusCovariance_le S I J a b w hw).trans he

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module ABLDispersionAbsoluteMass

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Finset MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

noncomputable section

private theorem abl_absMass_divisorPower_sum {X : ℕ} (hX : 0 < X) (J : ℕ) :
    (∑ u ∈ Ioc 0 X, (u.divisors.card : ℝ) ^ J) ≤ (X : ℝ) * (1 + Real.log X) ^ (2 ^ J - 1) := by
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  simpa only [fouvryTau_two, Nat.floor_natCast] using sum_fouvryTau_pow_le_real (k := 2) (by decide) J hX'

private theorem abl_absMass_divisorPower_totient_sum {X : ℕ} (hX : 0 < X) (J : ℕ) :
    (∑ q ∈ Ioc 0 X, (q.divisors.card : ℝ) ^ J / (q.totient : ℝ)) ≤ (1 + Real.log X) ^ (2 * 2 ^ J) := by
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  calc
    _ ≤ ∑ q ∈ Ioc 0 X, (fouvryTau (2 ^ J) q : ℝ) / (q.totient : ℝ) := by
      refine sum_le_sum fun q hq => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rw [← fouvryTau_two]
      exact_mod_cast fouvryTau_pow_le 2 J (mem_Ioc.mp hq).1.ne'
    _ ≤ _ := by simpa only [Nat.floor_natCast] using sum_fouvryTau_div_totient_le_real (2 ^ J) hX'

private theorem abl_sum_tripleDivisorWeight_le {n : ℕ} (hn : 0 < n)
    (T : Finset (ℕ × ℕ × ℕ)) (hT : ∀ t ∈ T, ablTripleModulus t ∣ n) (J : ℕ) :
    (∑ t ∈ T, ((ablTripleModulus t).divisors.card : ℝ) ^ J) ≤ (n.divisors.card : ℝ) ^ (J + 3) := by
  have hsub : T ⊆ n.divisors ×ˢ n.divisors ×ˢ n.divisors := by
    intro t ht
    have hq : t.1 ∣ n := (dvd_mul_right t.1 t.2.1).trans ((dvd_mul_right _ _).trans (hT t ht))
    have hd : t.2.1 ∣ n := (dvd_mul_left t.2.1 t.1).trans ((dvd_mul_right _ _).trans (hT t ht))
    have hr : t.2.2 ∣ n := (dvd_mul_left t.2.2 (t.1 * t.2.1)).trans (hT t ht)
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hq, hn.ne'⟩,
      mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩, Nat.mem_divisors.mpr ⟨hr, hn.ne'⟩⟩⟩
  calc
    _ ≤ ∑ _ ∈ T, (n.divisors.card : ℝ) ^ J := by
      refine sum_le_sum fun t ht => pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
      exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hn.ne' (hT t ht))
    _ ≤ (n.divisors.card : ℝ) ^ 3 * (n.divisors.card : ℝ) ^ J := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (card_le_card hsub).trans_eq (by simp [card_product, pow_succ, mul_assoc])
    _ = _ := by rw [pow_add]; ring

private theorem abl_sum_tripleTotientWeight_le {X : ℕ} (hX : 0 < X)
    (T : Finset (ℕ × ℕ × ℕ)) (hT : ∀ t ∈ T, ablTripleModulus t ∈ Ioc 0 X) (J : ℕ) :
    (∑ t ∈ T, ((ablTripleModulus t).divisors.card : ℝ) ^ J / ((ablTripleModulus t).totient : ℝ)) ≤
      (1 + Real.log X) ^ (2 * 2 ^ (J + 2)) := by
  rw [← sum_fiberwise_of_maps_to hT]
  calc
    _ ≤ ∑ q ∈ Ioc 0 X, (q.divisors.card : ℝ) ^ (J + 2) / (q.totient : ℝ) := by
      refine sum_le_sum fun q hq => ?_
      let F := T.filter (fun t => ablTripleModulus t = q)
      have hcard := abl_card_tripleModulus_fiber_le T (mem_Ioc.mp hq).1
      calc
        _ = ∑ _ ∈ F, (q.divisors.card : ℝ) ^ J / (q.totient : ℝ) := by
          refine sum_congr rfl fun t ht => ?_
          rw [(mem_filter.mp ht).2]
        _ ≤ (q.divisors.card : ℝ) ^ 2 * ((q.divisors.card : ℝ) ^ J / (q.totient : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = _ := by rw [pow_add]; ring
    _ ≤ _ := abl_absMass_divisorPower_totient_sum hX _

private theorem abl_sum_over_productPairs_le (P : Finset (ℕ × ℕ)) (I : Finset ℕ)
    (hI : ∀ r ∈ I, 0 < r) (hP : ∀ p ∈ P, p.1 * p.2 ∈ I) (f : ℕ → ℝ)
    (hf : ∀ r ∈ I, 0 ≤ f r) :
    (∑ p ∈ P, f (p.1 * p.2)) ≤ ∑ r ∈ I, (r.divisors.card : ℝ) * f r := by
  rw [← sum_fiberwise_of_maps_to hP]
  refine sum_le_sum fun r hr => ?_
  let F := P.filter (fun p => p.1 * p.2 = r)
  have hr₀ := hI r hr
  have hD (p : ℕ × ℕ) (hp : p ∈ F) : p.2 ∣ r := (mem_filter.mp hp).2 ▸ dvd_mul_left _ _
  have hc : F.card ≤ r.divisors.card := by
    refine card_le_card_of_injOn Prod.snd (fun p hp => Nat.mem_divisors.mpr ⟨hD p hp, hr₀.ne'⟩) ?_
    rintro ⟨m, n⟩ hp ⟨m', n'⟩ hp' hn
    change n = n' at hn
    subst n'
    have he := (mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm
    have hm := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_dvd_of_pos (hD _ hp) hr₀) he
    change m = m' at hm
    subst m'
    rfl
  calc
    _ = ∑ _ ∈ F, f r := by refine sum_congr rfl fun p hp => ?_; rw [(mem_filter.mp hp).2]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hf r hr)

private theorem abl_dvd_shiftArgument_of_modEq {a u q : ℕ} (h : u ≡ a [MOD q]) :
    q ∣ ablShiftedDivisorArgument a u := by
  obtain ⟨k, hk⟩ := dvd_neg.mpr (Nat.modEq_iff_dvd.mp h)
  refine ⟨k.natAbs, ?_⟩
  simpa only [ablShiftedDivisorArgument, neg_sub, Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hk

 
 
theorem abl_dispersion_row_absolute_mass_le {a X J K : ℕ} (hX : 0 < X)
    (P : Finset (ℕ × ℕ)) (T : ℕ × ℕ → Finset (ℕ × ℕ × ℕ))
    (hP : ∀ p ∈ P, p.1 * p.2 ∈ (Ioc 0 X).erase a)
    (hT : ∀ p ∈ P, ∀ t ∈ T p, ablTripleModulus t ∈ Ioc 0 X)
    (c : (ℕ × ℕ) → (ℕ × ℕ × ℕ) → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ p ∈ P, ∀ t ∈ T p,
      ‖c p t‖ ≤ C * ((ablTripleModulus t).divisors.card : ℝ) ^ J * ((p.1 * p.2).divisors.card : ℝ) ^ K)
    (p : ℕ × ℕ) (hp : p ∈ P) :
    let L := 1 + Real.log (X : ℝ)
    let E₃ := 2 * 2 ^ (J + 2)
    let F (u : ℕ) : ℝ := ((ablShiftedDivisorArgument a u).divisors.card : ℝ) ^ (J + 3)
    let G (u : ℕ) : ℝ := (u.divisors.card : ℝ) ^ K
    (∑ t ∈ T p, ‖c p t *
      ((if p.1 * p.2 ≡ a [MOD ablTripleModulus t] then (1 : ℂ) else 0) -
        (if (p.1 * p.2).Coprime (ablTripleModulus t) then ((ablTripleModulus t).totient : ℂ)⁻¹ else 0))‖) ≤
      C * (G (p.1 * p.2) * (F (p.1 * p.2) + L ^ E₃)) := by
  classical
  intro L E₃ F G
  let U := (T p).filter (fun t => p.1 * p.2 ≡ a [MOD ablTripleModulus t])
  have hΔ : 0 < ablShiftedDivisorArgument a (p.1 * p.2) := by
    have hne := (mem_erase.mp (hP p hp)).1
    dsimp only [ablShiftedDivisorArgument]
    omega
  have hAP := abl_sum_tripleDivisorWeight_le hΔ U
    (fun _ ht => abl_dvd_shiftArgument_of_modEq (mem_filter.mp ht).2) J
  have hPr := abl_sum_tripleTotientWeight_le hX (T p) (hT p hp) J
  calc
    _ ≤ ∑ t ∈ T p, (C * G (p.1 * p.2)) *
        ((if t ∈ U then ((ablTripleModulus t).divisors.card : ℝ) ^ J else 0) +
          ((ablTripleModulus t).divisors.card : ℝ) ^ J / ((ablTripleModulus t).totient : ℝ)) := by
      refine sum_le_sum fun t ht => ?_
      rw [norm_mul]
      let i : ℝ := if p.1 * p.2 ≡ a [MOD ablTripleModulus t] then 1 else 0
      let v : ℝ := ((ablTripleModulus t).totient : ℝ)⁻¹
      let d : ℝ := ((ablTripleModulus t).divisors.card : ℝ) ^ J
      have hi : ‖if p.1 * p.2 ≡ a [MOD ablTripleModulus t] then (1 : ℂ) else 0‖ = i := by
        dsimp only [i]
        split_ifs <;> simp
      have hv : ‖if (p.1 * p.2).Coprime (ablTripleModulus t) then ((ablTripleModulus t).totient : ℂ)⁻¹ else 0‖ ≤ v := by
        dsimp only [v]
        split_ifs <;> simp [norm_inv]
      have hcoeff : ‖c p t‖ ≤ C * G (p.1 * p.2) * d := by
        have he : C * G (p.1 * p.2) * d = C * d * G (p.1 * p.2) := by ring
        rw [he]
        exact hc p hp t ht
      have h_iv : 0 ≤ i + v := by dsimp only [i, v]; split_ifs <;> positivity
      refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hi.le hv)) (norm_nonneg _)).trans ?_
      refine (mul_le_mul_of_nonneg_right hcoeff h_iv).trans_eq ?_
      have he : d * i = (if t ∈ U then d else 0) := by
        dsimp only [i]
        by_cases hmod : p.1 * p.2 ≡ a [MOD ablTripleModulus t]
        · rw [ite_eq_left hmod, ite_eq_left (mem_filter.mpr ⟨ht, hmod⟩ : t ∈ U), mul_one]
        · rw [ite_eq_right hmod, ite_eq_right (fun h : t ∈ U => hmod (mem_filter.mp h).2), mul_zero]
      rw [show C * G (p.1 * p.2) * d * (i + v) = (C * G (p.1 * p.2)) * (d * i + d * v) by ring, he]
      rfl
    _ = (C * G (p.1 * p.2)) *
        ((∑ t ∈ U, ((ablTripleModulus t).divisors.card : ℝ) ^ J) +
          ∑ t ∈ T p, ((ablTripleModulus t).divisors.card : ℝ) ^ J / ((ablTripleModulus t).totient : ℝ)) := by
      rw [← mul_sum, sum_add_distrib, ← sum_filter]
      congr 1
      have he : (T p).filter (fun t => t ∈ U) = U := by
        ext t
        exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨(mem_filter.mp h).1, h⟩⟩
      rw [he]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add hAP hPr) (by dsimp only [G]; positivity)).trans_eq (by ring)

 

 
theorem abl_dispersion_absolute_mass_le {a X J K : ℕ} (ha : a ≤ X) (hX : 0 < X)
    (P : Finset (ℕ × ℕ)) (T : ℕ × ℕ → Finset (ℕ × ℕ × ℕ))
    (hP : ∀ p ∈ P, p.1 * p.2 ∈ (Ioc 0 X).erase a)
    (hT : ∀ p ∈ P, ∀ t ∈ T p, ablTripleModulus t ∈ Ioc 0 X)
    (c : (ℕ × ℕ) → (ℕ × ℕ × ℕ) → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ p ∈ P, ∀ t ∈ T p,
      ‖c p t‖ ≤ C * ((ablTripleModulus t).divisors.card : ℝ) ^ J * ((p.1 * p.2).divisors.card : ℝ) ^ K) :
    (∑ p ∈ P, ∑ t ∈ T p, ‖c p t *
      ((if p.1 * p.2 ≡ a [MOD ablTripleModulus t] then (1 : ℂ) else 0) -
        (if (p.1 * p.2).Coprime (ablTripleModulus t) then ((ablTripleModulus t).totient : ℂ)⁻¹ else 0))‖) ≤
      4 * C * (X : ℝ) * (1 + Real.log X) ^
        ((2 ^ (2 * (K + 1)) - 1) + (2 ^ (2 * (J + 3)) - 1) + (2 * 2 ^ (J + 2))) := by
  classical
  let I := (Ioc 0 X).erase a
  let L := 1 + Real.log (X : ℝ)
  let E₁ := 2 ^ (2 * (K + 1)) - 1
  let E₂ := 2 ^ (2 * (J + 3)) - 1
  let E₃ := 2 * 2 ^ (J + 2)
  let F (u : ℕ) : ℝ := ((ablShiftedDivisorArgument a u).divisors.card : ℝ) ^ (J + 3)
  let G (u : ℕ) : ℝ := (u.divisors.card : ℝ) ^ K
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_natCast_nonneg X)
  have hPoint (p : ℕ × ℕ) (hp : p ∈ P) := abl_dispersion_row_absolute_mass_le hX P T hP hT c hC hc p hp
  calc
    _ ≤ C * ∑ p ∈ P, G (p.1 * p.2) * (F (p.1 * p.2) + L ^ E₃) := by rw [mul_sum]; exact sum_le_sum hPoint
    _ ≤ C * ∑ u ∈ I, (u.divisors.card : ℝ) * (G u * (F u + L ^ E₃)) := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact abl_sum_over_productPairs_le P I (fun u hu => (mem_Ioc.mp (mem_erase.mp hu).2).1) hP _
        (fun _ _ => by dsimp only [G, F, L]; positivity)
    _ ≤ _ := by
      let A (u : ℕ) : ℝ := (u.divisors.card : ℝ) ^ (K + 1)
      have hOrd : (∑ u ∈ I, A u ^ 2) ≤ (X : ℝ) * L ^ E₁ := by
        simp only [A, ← pow_mul, Nat.mul_comm (K + 1) 2]
        exact (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)).trans
          (abl_absMass_divisorPower_sum hX _)
      have hShift : (∑ u ∈ I, F u ^ 2) ≤ 2 * ((X : ℝ) * L ^ E₂) := by
        simp only [F, ← pow_mul, Nat.mul_comm (J + 3) 2]
        exact (abl_sum_shifted_divisorPower_le ha _).trans
          (mul_le_mul_of_nonneg_left (abl_absMass_divisorPower_sum hX _) (by norm_num))
      have hAP : (∑ u ∈ I, A u * F u) ≤ 3 * (X : ℝ) * L ^ (E₁ + E₂) := by
        calc
          _ ≤ ∑ u ∈ I, (A u ^ 2 + F u ^ 2) := sum_le_sum fun u _ => by
            nlinarith [sq_nonneg (A u - F u), sq_nonneg (A u), sq_nonneg (F u)]
          _ ≤ (X : ℝ) * L ^ E₁ + 2 * ((X : ℝ) * L ^ E₂) := by rw [sum_add_distrib]; exact add_le_add hOrd hShift
          _ ≤ (X : ℝ) * L ^ (E₁ + E₂) + 2 * ((X : ℝ) * L ^ (E₁ + E₂)) := by
            exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (Nat.le_add_right _ _)) (by positivity))
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hL (Nat.le_add_left _ _)) (by positivity)) (by norm_num))
          _ = _ := by ring
      have hPr : (∑ u ∈ I, A u * L ^ E₃) ≤ (X : ℝ) * L ^ (E₁ + E₃) := by
        rw [← sum_mul]
        have hA : (∑ u ∈ I, A u) ≤ (X : ℝ) * L ^ E₁ := by
          refine (sum_le_sum (g := fun u => A u ^ 2) fun u hu => ?_).trans hOrd
          have hu₀ := (mem_Ioc.mp (mem_erase.mp hu).2).1
          have hOne : 1 ≤ A u := by
            apply one_le_pow₀
            exact_mod_cast (card_pos.mpr ⟨u, Nat.mem_divisors.mpr ⟨dvd_refl u, hu₀.ne'⟩⟩ : 0 < u.divisors.card)
          rw [pow_two]
          exact le_mul_of_one_le_right (zero_le_one.trans hOne) hOne
        exact (mul_le_mul_of_nonneg_right hA (pow_nonneg (zero_le_one.trans hL) _)).trans_eq (by rw [pow_add]; ring)
      have hEq : (∑ u ∈ I, (u.divisors.card : ℝ) * (G u * (F u + L ^ E₃))) =
          (∑ u ∈ I, A u * F u) + ∑ u ∈ I, A u * L ^ E₃ := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun u _ => ?_
        dsimp only [A, G]
        rw [pow_succ]
        ring
      rw [hEq]
      change _ ≤ 4 * C * (X : ℝ) * L ^ (E₁ + E₂ + E₃)
      calc
        _ ≤ C * (3 * (X : ℝ) * L ^ (E₁ + E₂) + (X : ℝ) * L ^ (E₁ + E₃)) :=
          mul_le_mul_of_nonneg_left (add_le_add hAP hPr) hC
        _ ≤ C * (3 * (X : ℝ) * L ^ (E₁ + E₂ + E₃) + (X : ℝ) * L ^ (E₁ + E₂ + E₃)) := by
          apply mul_le_mul_of_nonneg_left _ hC
          exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (Nat.le_add_right _ _)) (by positivity))
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by omega)) (by positivity))
        _ = _ := by ring

set_option maxHeartbeats 750000 in
 

 
theorem abl_dispersion_absolute_mass_sq_le_of_product_set {a X J K : ℕ} (ha : a ≤ X) (hX : 0 < X)
    (I : Finset ℕ) (hI : I ⊆ (Ioc 0 X).erase a)
    (P : Finset (ℕ × ℕ)) (T : ℕ × ℕ → Finset (ℕ × ℕ × ℕ))
    (hP : ∀ p ∈ P, p.1 * p.2 ∈ I)
    (hT : ∀ p ∈ P, ∀ t ∈ T p, ablTripleModulus t ∈ Ioc 0 X)
    (c : (ℕ × ℕ) → (ℕ × ℕ × ℕ) → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ p ∈ P, ∀ t ∈ T p,
      ‖c p t‖ ≤ C * ((ablTripleModulus t).divisors.card : ℝ) ^ J * ((p.1 * p.2).divisors.card : ℝ) ^ K) :
    (∑ p ∈ P, ∑ t ∈ T p, ‖c p t *
      ((if p.1 * p.2 ≡ a [MOD ablTripleModulus t] then (1 : ℂ) else 0) -
        (if (p.1 * p.2).Coprime (ablTripleModulus t) then ((ablTripleModulus t).totient : ℂ)⁻¹ else 0))‖) ^ 2 ≤
      8 * C ^ 2 * (I.card : ℝ) * X * (1 + Real.log X) ^
        ((2 ^ (4 * (K + 1)) - 1) + (2 ^ (4 * (J + 3)) - 1) + 2 * (2 * 2 ^ (J + 2))) := by
  classical
  let B := (Ioc 0 X).erase a
  let L := 1 + Real.log (X : ℝ)
  let U := 2 ^ (4 * (K + 1)) - 1
  let V := 2 ^ (4 * (J + 3)) - 1
  let W := 2 * 2 ^ (J + 2)
  let F (u : ℕ) : ℝ := ((ablShiftedDivisorArgument a u).divisors.card : ℝ) ^ (J + 3)
  let G (u : ℕ) : ℝ := (u.divisors.card : ℝ) ^ K
  let A (u : ℕ) : ℝ := (u.divisors.card : ℝ) ^ (K + 1)
  let w (u : ℕ) : ℝ := A u * (F u + L ^ W)
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_natCast_nonneg X)
  have hAbs : (∑ p ∈ P, ∑ t ∈ T p, ‖c p t *
      ((if p.1 * p.2 ≡ a [MOD ablTripleModulus t] then (1 : ℂ) else 0) -
        (if (p.1 * p.2).Coprime (ablTripleModulus t) then ((ablTripleModulus t).totient : ℂ)⁻¹ else 0))‖) ≤
      C * ∑ u ∈ I, w u := by
    calc
      _ ≤ C * ∑ p ∈ P, G (p.1 * p.2) * (F (p.1 * p.2) + L ^ W) := by
        rw [mul_sum]
        exact sum_le_sum fun p hp => abl_dispersion_row_absolute_mass_le hX P T
          (fun p hp => hI (hP p hp)) hT c hC hc p hp
      _ ≤ C * ∑ u ∈ I, (u.divisors.card : ℝ) * (G u * (F u + L ^ W)) := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact abl_sum_over_productPairs_le P I (fun u hu => (mem_Ioc.mp (mem_erase.mp (hI hu)).2).1) hP _
          (fun _ _ => by dsimp only [G, F, L]; positivity)
      _ = _ := by
        apply congrArg (C * ·)
        refine sum_congr rfl fun u hu => ?_
        dsimp only [w, A, G]
        rw [pow_succ]
        ring
  have hA4 : (∑ u ∈ I, A u ^ 4) ≤ (X : ℝ) * L ^ U := by
    simp only [A, ← pow_mul, Nat.mul_comm (K + 1) 4]
    exact (sum_le_sum_of_subset_of_nonneg (hI.trans (erase_subset _ _)) (fun _ _ _ => by positivity)).trans
      (abl_absMass_divisorPower_sum hX _)
  have hF4 : (∑ u ∈ I, F u ^ 4) ≤ 2 * ((X : ℝ) * L ^ V) := by
    simp only [F, ← pow_mul, Nat.mul_comm (J + 3) 4]
    exact (sum_le_sum_of_subset_of_nonneg hI (fun _ _ _ => by positivity)).trans
      ((abl_sum_shifted_divisorPower_le ha _).trans
        (mul_le_mul_of_nonneg_left (abl_absMass_divisorPower_sum hX _) (by norm_num)))
  have hA2 : (∑ u ∈ I, A u ^ 2) ≤ (X : ℝ) * L ^ U := by
    refine (sum_le_sum (g := fun u => A u ^ 4) fun u hu => ?_).trans hA4
    have hu₀ := (mem_Ioc.mp (mem_erase.mp (hI hu)).2).1
    have hOne : 1 ≤ A u := by
      apply one_le_pow₀
      exact_mod_cast (card_pos.mpr ⟨u, Nat.mem_divisors.mpr ⟨dvd_refl u, hu₀.ne'⟩⟩ : 0 < u.divisors.card)
    exact pow_le_pow_right₀ hOne (by decide)
  have hCross : (∑ u ∈ I, A u ^ 2 * F u ^ 2) ≤ 3 * (X : ℝ) * L ^ (U + V) := by
    calc
      _ ≤ ∑ u ∈ I, (A u ^ 4 + F u ^ 4) := sum_le_sum fun u _ => by
        nlinarith only [sq_nonneg (A u ^ 2 - F u ^ 2), sq_nonneg (A u ^ 2), sq_nonneg (F u ^ 2)]
      _ ≤ (X : ℝ) * L ^ U + 2 * ((X : ℝ) * L ^ V) := by rw [sum_add_distrib]; exact add_le_add hA4 hF4
      _ ≤ (X : ℝ) * L ^ (U + V) + 2 * ((X : ℝ) * L ^ (U + V)) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (Nat.le_add_right _ _)) (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hL (Nat.le_add_left _ _)) (Nat.cast_nonneg _)) (by norm_num))
      _ = _ := by ring
  have hW2 : (∑ u ∈ I, w u ^ 2) ≤ 8 * (X : ℝ) * L ^ (U + V + 2 * W) := by
    calc
      _ ≤ ∑ u ∈ I, (2 * (A u ^ 2 * F u ^ 2) + 2 * (A u ^ 2 * (L ^ W) ^ 2)) := by
        refine sum_le_sum fun u hu => ?_
        dsimp only [w]
        nlinarith only [sq_nonneg (A u * F u - A u * L ^ W)]
      _ = 2 * (∑ u ∈ I, A u ^ 2 * F u ^ 2) + 2 * ((∑ u ∈ I, A u ^ 2) * L ^ (2 * W)) := by
        have hWW : (L ^ W) ^ 2 = L ^ (2 * W) := by rw [← pow_mul,Nat.mul_comm W 2]
        simp only [hWW,sum_add_distrib,← mul_sum,← sum_mul]
      _ ≤ 2 * (3 * (X : ℝ) * L ^ (U + V)) + 2 * (((X : ℝ) * L ^ U) * L ^ (2 * W)) := by gcongr
      _ ≤ 2 * (3 * (X : ℝ) * L ^ (U + V + 2 * W)) + 2 * ((X : ℝ) * L ^ (U + V + 2 * W)) := by
        have hB : L ^ (U + V) ≤ L ^ (U + V + 2 * W) := pow_le_pow_right₀ hL (Nat.le_add_right _ _)
        have hL' : ((X : ℝ) * L ^ U) * L ^ (2 * W) ≤ (X : ℝ) * L ^ (U + V + 2 * W) := by
          rw [mul_assoc, ← pow_add]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by omega)) (Nat.cast_nonneg _)
        gcongr
      _ = _ := by ring
  have hCS : (∑ u ∈ I, w u) ^ 2 ≤ (I.card : ℝ) * ∑ u ∈ I, w u ^ 2 := by
    simpa only [one_mul,pow_one,one_pow,sum_const,nsmul_eq_mul,mul_one] using
      sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) w
  calc
    _ ≤ (C * ∑ u ∈ I, w u) ^ 2 := pow_le_pow_left₀ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) hAbs 2
    _ ≤ C ^ 2 * ((I.card : ℝ) * ∑ u ∈ I, w u ^ 2) := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
    _ ≤ C ^ 2 * ((I.card : ℝ) * (8 * (X : ℝ) * L ^ (U + V + 2 * W))) := by gcongr
    _ = _ := by ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module ABLPrimeAveraging

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Finset

theorem abl_large_prime_divisors_card_le (P : Finset ℕ) {E n : ℕ}
    (hE : 1 < E) (hn : 0 < n) (hP : ∀ p ∈ P, p.Prime ∧ E ≤ p) :
    (((P.filter (fun p => p ∣ n)).card : ℝ)) ≤ Real.log n / Real.log E := by
  let U := P.filter (fun p => p ∣ n)
  have hSub : U ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hp, hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(hP p hp).1, hd, hn.ne'⟩
  have hDiv : (∏ p ∈ U, p) ∣ n :=
    (prod_dvd_prod_of_subset U n.primeFactors (fun p : ℕ => p) hSub).trans (Nat.prod_primeFactors_dvd n)
  have hBound : E ^ U.card ≤ n := by
    refine (show E ^ U.card ≤ ∏ p ∈ U, p from ?_).trans (Nat.le_of_dvd hn hDiv)
    rw [← show (∏ _p ∈ U, E) = E ^ U.card from prod_const E]
    exact prod_le_prod' fun p hp => (hP p (mem_filter.mp hp).1).2
  have hE' : (1 : ℝ) < E := by exact_mod_cast hE
  have hExp : (E : ℝ) ^ U.card ≤ n := by exact_mod_cast hBound
  have hLog := Real.log_le_log (by positivity : 0 < (E : ℝ) ^ U.card) hExp
  rw [Real.log_pow] at hLog
  exact (le_div_iff₀ (Real.log_pos hE')).mpr hLog

 
 
theorem norm_ablPrimeAverage_sub_le {ι : Type*} (I : Finset ι) (P : Finset ℕ) (hNonempty : P.Nonempty)
    {E X : ℕ} (hE : 1 < E) (hP : ∀ p ∈ P, p.Prime ∧ E ≤ p)
    (n : ι → ℕ) (w : ι → ℂ) (hN : ∀ i ∈ I, 0 < n i ∧ n i ≤ X) :
    ‖((P.card : ℂ)⁻¹ * ∑ p ∈ P, ∑ i ∈ I.filter (fun i => ¬ p ∣ n i), w i) - ∑ i ∈ I, w i‖ ≤
      (Real.log X / Real.log E / (P.card : ℝ)) * ∑ i ∈ I, ‖w i‖ := by
  let D (i : ι) := (P.filter (fun p => p ∣ n i)).card
  have hp : 0 < P.card := card_pos.mpr hNonempty
  have hp' : (P.card : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hPconst : (P.card : ℂ)⁻¹ * ∑ p ∈ P, ∑ i ∈ I, w i = ∑ i ∈ I, w i := by
    rw [sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hp', one_mul]
  rw [← hPconst, ← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  have hPoint (p : ℕ) : (∑ i ∈ I.filter (fun i => ¬p ∣ n i), w i) - ∑ i ∈ I, w i =
      -(∑ i ∈ I.filter (fun i => p ∣ n i), w i) := by
    rw [← sum_filter_add_sum_filter_not I (fun i => p ∣ n i) w]
    abel
  simp_rw [hPoint]
  rw [sum_neg_distrib, norm_neg]
  simp_rw [sum_filter]
  rw [sum_comm]
  have hD (i : ι) (hi : i ∈ I) : (D i : ℝ) ≤ Real.log X / Real.log E := by
    have hpE : (1 : ℝ) < E := by exact_mod_cast hE
    exact (abl_large_prime_divisors_card_le P hE (hN i hi).1 hP).trans
      (div_le_div_of_nonneg_right
        (Real.log_le_log (by exact_mod_cast (hN i hi).1) (by exact_mod_cast (hN i hi).2))
        (Real.log_pos hpE).le)
  have hRow (i : ι) : ∑ p ∈ P, (if p ∣ n i then w i else 0) = (D i : ℂ) * w i := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  simp_rw [hRow]
  calc
    _ ≤ (P.card : ℝ)⁻¹ * ∑ i ∈ I, (D i : ℝ) * ‖w i‖ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (norm_sum_le _ _).trans_eq (by simp only [norm_mul, Complex.norm_natCast])
    _ ≤ (P.card : ℝ)⁻¹ * ∑ i ∈ I, (Real.log X / Real.log E) * ‖w i‖ :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hD i hi) (norm_nonneg _))
        (by positivity)
    _ = _ := by rw [← mul_sum]; ring

end Goldbach.Dyadic2k.HighModulus
end

/- Source module ABLPrimeAveragingAsymptotic

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Finset Filter Asymptotics

noncomputable section

def ablAuxiliaryPrimes (E : ℕ) : Finset ℕ := (Ioc E (2 * E)).filter Nat.Prime

private theorem abl_primesLE_card (X : ℕ) : (Nat.primesLE X).card = Nat.primeCounting X := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  rfl

  
theorem abl_eventually_auxiliaryPrimes_card :
    ∀ᶠ E : ℕ in atTop, (E : ℝ) / (4 * Real.log E) ≤ (ablAuxiliaryPrimes E).card := by
  have hden : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact (div_pos (zero_lt_one.trans hx) (Real.log_pos hx)).ne'
  have hpnt := (Asymptotics.isEquivalent_iff_tendsto_one hden).mp Nat.isEquivalent_primeCounting
  have hpnt' := hpnt.eventually (Ioo_mem_nhds (show (9 / 10 : ℝ) < 1 by norm_num)
    (show 1 < (11 / 10 : ℝ) by norm_num))
  obtain ⟨T, hT⟩ := eventually_atTop.mp hpnt'
  obtain ⟨E₀, hE₀⟩ := exists_nat_gt (max T (32 : ℝ))
  filter_upwards [eventually_ge_atTop E₀] with E hE
  have hER : (E₀ : ℝ) ≤ E := by exact_mod_cast hE
  have hET := (le_max_left T (32 : ℝ)).trans (hE₀.le.trans hER)
  have hE32 := (le_max_right T (32 : ℝ)).trans (hE₀.le.trans hER)
  have hE₁ : (1 : ℝ) < E := by linarith
  have hE₀' := zero_lt_one.trans hE₁
  have hlogE := Real.log_pos hE₁
  have hlog2E : 0 < Real.log (2 * (E : ℝ)) := Real.log_pos (by linarith)
  have hET' : T ≤ 2 * (E : ℝ) := hET.trans (by linarith)
  have hL (x : ℝ) (hx : 1 < x) (hTx : T ≤ x) :
      (9 / 10 : ℝ) * (x / Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) :=
    ((lt_div_iff₀ (div_pos (zero_lt_one.trans hx) (Real.log_pos hx))).mp (hT x hTx).1).le
  have hU (x : ℝ) (hx : 1 < x) (hTx : T ≤ x) :
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (11 / 10 : ℝ) * (x / Real.log x) :=
    ((div_lt_iff₀ (div_pos (zero_lt_one.trans hx) (Real.log_pos hx))).mp (hT x hTx).2).le
  have hup : (Nat.primeCounting E : ℝ) ≤ (11 / 10 : ℝ) * ((E : ℝ) / Real.log E) := by
    simpa only [Nat.floor_natCast] using hU E hE₁ hET
  have hlo : (9 / 10 : ℝ) * ((2 * (E : ℝ)) / Real.log (2 * (E : ℝ))) ≤ (Nat.primeCounting (2 * E) : ℝ) := by
    have he : ⌊2 * (E : ℝ)⌋₊ = 2 * E := by exact_mod_cast Nat.floor_natCast (R := ℝ) (2 * E)
    simpa only [he] using hL (2 * (E : ℝ)) (by linarith) hET'
  have hLog : Real.log (2 * (E : ℝ)) ≤ (6 / 5 : ℝ) * Real.log E := by
    have h32 := Real.log_le_log (show 0 < (2 : ℝ) ^ 5 by positivity)
      (show (2 : ℝ) ^ 5 ≤ (E : ℝ) by
        calc
          _ = 32 := by norm_num
          _ ≤ _ := hE32)
    rw [Real.log_pow] at h32
    rw [Real.log_mul (by norm_num) hE₀'.ne']
    norm_num at h32
    linarith only [h32]
  have hlow : (3 / 2 : ℝ) * ((E : ℝ) / Real.log E) ≤ (Nat.primeCounting (2 * E) : ℝ) := by
    refine le_trans ?_ hlo
    calc
      _ = (9 / 10 : ℝ) * ((2 * (E : ℝ)) / ((6 / 5 : ℝ) * Real.log E)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hlog2E hLog) (by norm_num)
  have he : ablAuxiliaryPrimes E = Nat.primesLE (2 * E) \ Nat.primesLE E := by
    ext p
    constructor
    · intro hp
      obtain ⟨hi, hpr⟩ := mem_filter.mp hp
      obtain ⟨hEp, hpE⟩ := mem_Ioc.mp hi
      exact Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hpE, hpr⟩,
        fun h => hEp.not_ge (Nat.mem_primesLE.mp h).1⟩
    · intro hp
      obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hpE, hpr⟩ := Nat.mem_primesLE.mp hp
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_not_ge fun h => hn (Nat.mem_primesLE.mpr ⟨h, hpr⟩), hpE⟩, hpr⟩
  have hsub : Nat.primesLE E ⊆ Nat.primesLE (2 * E) := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (by omega), (Nat.mem_primesLE.mp hp).2⟩
  rw [he, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), abl_primesLE_card, abl_primesLE_card]
  rw [show (E : ℝ) / (4 * Real.log E) = (1 / 4 : ℝ) * ((E : ℝ) / Real.log E) by ring]
  linarith [div_nonneg hE₀'.le hlogE.le]

 
 
theorem abl_eventually_primeAuxiliary_average_bound :
    ∀ᶠ E : ℕ in atTop, ∀ {ι : Type*} (I : Finset ι) (u v : ι → ℕ) (w : ι → ℂ) {X : ℕ},
      (∀ i ∈ I, 0 < u i * v i ∧ u i * v i ≤ X) →
      ‖((ablAuxiliaryPrimes E).card : ℂ)⁻¹ * ∑ e ∈ ablAuxiliaryPrimes E,
        ∑ i ∈ I.filter (fun i => (u i).Coprime e ∧ (v i).Coprime e), w i - ∑ i ∈ I, w i‖ ≤
      (4 * Real.log X / (E : ℝ)) * ∑ i ∈ I, ‖w i‖ := by
  classical
  filter_upwards [abl_eventually_auxiliaryPrimes_card, eventually_ge_atTop (2 : ℕ)] with E hN hE ι I u v w X hX
  let P := ablAuxiliaryPrimes E
  have hE₁ : 1 < E := by omega
  have hlog : 0 < Real.log (E : ℝ) := Real.log_pos (by exact_mod_cast hE₁)
  have hE₀ : (0 : ℝ) < E := by positivity
  have hlogX : 0 ≤ Real.log (X : ℝ) := Real.log_natCast_nonneg _
  have hP : P.Nonempty := card_pos.mp (by
    have hpos := (div_pos hE₀ (mul_pos (by norm_num) hlog)).trans_le hN
    exact_mod_cast hpos)
  have hPr (e : ℕ) (he : e ∈ P) : e.Prime ∧ E ≤ e := ⟨(mem_filter.mp he).2,
    (mem_Ioc.mp (mem_filter.mp he).1).1.le⟩
  have hmask (e : ℕ) (he : e ∈ P) :
      I.filter (fun i => (u i).Coprime e ∧ (v i).Coprime e) = I.filter (fun i => ¬e ∣ u i * v i) := by
    ext i
    simp only [mem_filter]
    rw [← Nat.coprime_mul_iff_left, Nat.coprime_comm, (hPr e he).1.coprime_iff_not_dvd]
  have heq : (∑ e ∈ P, ∑ i ∈ I.filter (fun i => (u i).Coprime e ∧ (v i).Coprime e), w i) =
      ∑ e ∈ P, ∑ i ∈ I.filter (fun i => ¬e ∣ u i * v i), w i := by
    refine sum_congr rfl fun e he => ?_
    rw [hmask e he]
  change ‖(P.card : ℂ)⁻¹ * (∑ e ∈ P, ∑ i ∈ I.filter (fun i => (u i).Coprime e ∧ (v i).Coprime e), w i) - ∑ i ∈ I, w i‖ ≤ _
  rw [heq]
  refine (norm_ablPrimeAverage_sub_le I P hP hE₁ hPr (fun i => u i * v i) w hX).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => norm_nonneg _)
  calc
    _ ≤ Real.log X / Real.log E / ((E : ℝ) / (4 * Real.log E)) :=
      div_le_div_of_nonneg_left (div_nonneg hlogX hlog.le) (by positivity) hN
    _ = _ := by field_simp

 
 
theorem abl_eventually_primeAuxiliary_average_saving {δ C ε : ℝ} (hδ : 0 < δ)
    (hC : 0 ≤ C) (hε : 0 < ε) (G J A : ℕ) :
    ∀ᶠ H : ℝ in atTop, ∀ E X : ℕ, H ^ δ ≤ (E : ℝ) → 0 < X → (X : ℝ) ≤ H ^ G →
    ∀ {ι : Type*} (I : Finset ι) (u v : ι → ℕ) (w : ι → ℂ),
      (∀ i ∈ I, 0 < u i * v i ∧ u i * v i ≤ X) →
      (∑ i ∈ I, ‖w i‖) ≤ C * H * Real.log H ^ J →
      ‖((ablAuxiliaryPrimes E).card : ℂ)⁻¹ * ∑ e ∈ ablAuxiliaryPrimes E,
        ∑ i ∈ I.filter (fun i => (u i).Coprime e ∧ (v i).Coprime e), w i - ∑ i ∈ I, w i‖ ≤
      ε * H / Real.log H ^ A := by
  obtain ⟨E₀, hAvg⟩ := eventually_atTop.mp abl_eventually_primeAuxiliary_average_bound
  let F := 4 * ((G : ℝ) + 1) * (C + 1) / ε
  have hF : 0 < F := by unfold F; positivity
  filter_upwards [(tendsto_rpow_atTop hδ).eventually_ge_atTop (E₀ : ℝ),
    abl_eventually_logPower_mul_le_rpow (J + A + 1) hF hδ, eventually_gt_atTop (1 : ℝ)] with
    H hE₀ hLog hH E X hE hX hXH ι I u v w hN hMass
  have hH₀ := zero_lt_one.trans hH
  have hL := Real.log_pos hH
  have hE' : (0 : ℝ) < E := (Real.rpow_pos_of_pos hH₀ _).trans_le hE
  have hmin : E₀ ≤ E := by exact_mod_cast hE₀.trans hE
  have hlogX := (Real.log_le_log (show (0 : ℝ) < X by exact_mod_cast hX) hXH).trans_eq (Real.log_pow H G)
  refine (hAvg E hmin I u v w hN).trans ?_
  have he : 4 * Real.log (X : ℝ) * (C * H * Real.log H ^ J) * Real.log H ^ A ≤ ε * H * (E : ℝ) := by
    calc
      _ ≤ 4 * (((G : ℝ) + 1) * Real.log H) * ((C + 1) * H * Real.log H ^ J) * Real.log H ^ A := by
        gcongr
        · exact hlogX.trans (mul_le_mul_of_nonneg_right (by linarith) hL.le)
        · linarith
      _ = (ε * H) * (F * Real.log H ^ (J + A + 1)) := by
        dsimp only [F]
        rw [pow_succ, pow_add]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hLog.trans hE) (by positivity)
  have ha : (4 * Real.log (X : ℝ) / (E : ℝ)) * (C * H * Real.log H ^ J) ≤ ε * H / Real.log H ^ A := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hE' (pow_pos hL _)]
    exact he
  exact (mul_le_mul_of_nonneg_left hMass (div_nonneg (by linarith [Real.log_natCast_nonneg X]) hE'.le)).trans ha

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module ABLDispersionPrimeAuxiliaryReplacement

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Finset Filter

noncomputable section

def ablDispersionRowDiscrepancy (a u q : ℕ) : ℂ :=
  (if u ≡ a [MOD q] then 1 else 0) - (if u.Coprime q then (q.totient : ℂ)⁻¹ else 0)

 
 
theorem abl_eventually_dispersion_primeAuxiliary_replacement {δ B C ε : ℝ}
    (hδ : 0 < δ) (hB : 1 ≤ B) (hC : 0 ≤ C) (hε : 0 < ε) (J K V A : ℕ) :
    ∀ᶠ H : ℝ in atTop, ∀ a X E : ℕ, 0 < X → a ≤ X → (X : ℝ) ≤ B * H → H ^ δ ≤ (E : ℝ) →
      ∀ (P : Finset (ℕ × ℕ)) (T : ℕ × ℕ → Finset (ℕ × ℕ × ℕ)),
      (∀ p ∈ P, p.1 * p.2 ∈ (Ioc 0 X).erase a) →
      (∀ p ∈ P, ∀ t ∈ T p, ablTripleModulus t ∈ Ioc 0 X) →
      ∀ (c : (ℕ × ℕ) → (ℕ × ℕ × ℕ) → ℂ),
      (∀ p ∈ P, ∀ t ∈ T p, ‖c p t‖ ≤ (C * Real.log H ^ V) *
        ((ablTripleModulus t).divisors.card : ℝ) ^ J * ((p.1 * p.2).divisors.card : ℝ) ^ K) →
      let W (p : ℕ × ℕ) (t : ℕ × ℕ × ℕ) := c p t * ablDispersionRowDiscrepancy a (p.1 * p.2) (ablTripleModulus t)
      ‖((ablAuxiliaryPrimes E).card : ℂ)⁻¹ * ∑ e ∈ ablAuxiliaryPrimes E,
        ∑ p ∈ P, ∑ t ∈ (T p).filter (fun t => p.2.Coprime e ∧ t.2.2.Coprime e), W p t -
        ∑ p ∈ P, ∑ t ∈ T p, W p t‖ ≤ ε * H / Real.log H ^ A := by
  let J₀ : ℕ := (2 ^ (2 * (K + 1)) - 1) + (2 ^ (2 * (J + 3)) - 1) + (2 * 2 ^ (J + 2))
  let C₀ : ℝ := 4 * C * B * 3 ^ J₀
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  filter_upwards [abl_eventually_primeAuxiliary_average_saving hδ hC₀ hε 4 (V + J₀) A,
    eventually_ge_atTop B, Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop (1 : ℝ)] with
    H hAvg hBH hL aX a X E hX ha hXH hE P T hP hT c hc
  let L := Real.log H
  let W (p : ℕ × ℕ) (t : ℕ × ℕ × ℕ) := c p t * ablDispersionRowDiscrepancy a (p.1 * p.2) (ablTripleModulus t)
  let S := P.sigma T
  let u (t : Σ _ : ℕ × ℕ, ℕ × ℕ × ℕ) := t.1.2
  let v (t : Σ _ : ℕ × ℕ, ℕ × ℕ × ℕ) := t.2.2.2
  let w (t : Σ _ : ℕ × ℕ, ℕ × ℕ × ℕ) := W t.1 t.2
  have hH := zero_lt_one.trans aX
  have hL₀ := zero_lt_one.trans_le hL
  have hX₀ : (0 : ℝ) < X := by exact_mod_cast hX
  have hB₀ := zero_lt_one.trans_le hB
  have hXH₂ : (X : ℝ) ≤ H ^ 2 := by
    rw [pow_two]
    exact hXH.trans (mul_le_mul_of_nonneg_right hBH hH.le)
  have hXH₄ : ((X ^ 2 : ℕ) : ℝ) ≤ H ^ 4 := by
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ hX₀.le hXH₂ _).trans_eq (by rw [← pow_mul])
  have hN (t : Σ _ : ℕ × ℕ, ℕ × ℕ × ℕ) (ht : t ∈ S) : 0 < u t * v t ∧ u t * v t ≤ X ^ 2 := by
    obtain ⟨hp, ht⟩ := mem_sigma.mp ht
    obtain ⟨hp₀, hpX⟩ := mem_Ioc.mp (mem_erase.mp (hP t.1 hp)).2
    obtain ⟨ht₀, htX⟩ := mem_Ioc.mp (hT t.1 hp t.2 ht)
    have hup : u t ∣ t.1.1 * t.1.2 := dvd_mul_left _ _
    have hvp : v t ∣ ablTripleModulus t.2 := dvd_mul_left _ _
    exact ⟨Nat.mul_pos (Nat.pos_of_dvd_of_pos hup hp₀) (Nat.pos_of_dvd_of_pos hvp ht₀), by
      rw [pow_two]
      exact Nat.mul_le_mul ((Nat.le_of_dvd hp₀ hup).trans hpX) ((Nat.le_of_dvd ht₀ hvp).trans htX)⟩
  have hLogX : 1 + Real.log (X : ℝ) ≤ 3 * L := by
    have h := Real.log_le_log hX₀ hXH
    rw [Real.log_mul hB₀.ne' hH.ne'] at h
    change 1 + Real.log (X : ℝ) ≤ 3 * Real.log H
    linarith [Real.log_le_log hB₀ hBH]
  have hMass : (∑ t ∈ S, ‖w t‖) ≤ C₀ * H * L ^ (V + J₀) := by
    have h := abl_dispersion_absolute_mass_le ha hX P T hP hT c (by positivity : 0 ≤ C * Real.log H ^ V) hc
    change (∑ t ∈ P.sigma T, ‖W t.1 t.2‖) ≤ _
    rw [sum_sigma]
    refine h.trans ?_
    change 4 * (C * L ^ V) * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ J₀ ≤ _
    calc
      _ ≤ 4 * (C * L ^ V) * (B * H) * (3 * L) ^ J₀ := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hXH (by positivity))
          (pow_le_pow_left₀ (by linarith [Real.log_natCast_nonneg X]) hLogX _) (by positivity) (by positivity)
      _ = _ := by dsimp only [C₀]; rw [mul_pow, pow_add]; ring
  have he (e : ℕ) : (∑ t ∈ S.filter (fun t => (u t).Coprime e ∧ (v t).Coprime e), w t) =
      ∑ p ∈ P, ∑ t ∈ (T p).filter (fun t => p.2.Coprime e ∧ t.2.2.Coprime e), W p t := by
    simp only [S, u, v, w, sum_filter, sum_sigma]
  have ht := hAvg E (X ^ 2) hE (pow_pos hX _) hXH₄ S u v w hN hMass
  simp only [he, S, w, sum_sigma] at ht
  exact ht

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module ABLQuarterCenteredSmoothTail

-/
section
namespace Goldbach.Dyadic2k.HighModulus

open Finset Filter
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

noncomputable section

set_option maxHeartbeats 650000 in
 
 
theorem abl_eventually_norm_centeredSmoothTail_le
    {η ε C M : ℝ} (hη : 0 < η) (hε : 0 < ε) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (J K V S : ℕ) :
    ∀ᶠ a : ℕ in atTop, ∀ D : ℕ, 0 < D → D ≤ a →
      ∀ (I R : Finset ℕ) (c b : ℕ → ℂ),
      I ⊆ Ioo 0 a → R ⊆ ablHighSmoothModuli (Nat.primesLE (ablRoughPrimeBound (a : ℝ))) D ((a : ℝ) ^ η) →
      (∀ r ∈ R, ‖c r‖ ≤ C * (r.divisors.card : ℝ) ^ J) →
      (∀ n ∈ I, ‖b n‖ ≤ (M * Real.log (a : ℝ) ^ V) * (n.divisors.card : ℝ) ^ K) →
      ‖∑ r ∈ R, c r * ∑ n ∈ I, b n * ablDispersionRowDiscrepancy a n r‖ ≤
        ε * (a : ℝ) / Real.log (a : ℝ) ^ S := by
  let E := 2 ^ K - 1
  let A := S + 1 + (V + E)
  obtain ⟨F,hF,hMain⟩ := abl_eventually_removeHighSmooth_discrepancy hη A J K V
  let C₀ := F * C * (M + 2 + M * (2 : ℝ) ^ E)
  have hc₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop : Tendsto (fun a : ℕ => (a : ℝ)) atTop atTop)
  filter_upwards [hMain,hLog.eventually_ge_atTop (max (1 : ℝ) (C₀ / ε))]
    with a hMain hL aD hD hDa I R c b hI hR hc hb
  let L := Real.log (a : ℝ)
  let X : ℝ := a
  let c₁ (r : ℕ) : ℂ := (‖c r‖ : ℂ)
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hL
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  have hX₀ : 0 < X := by dsimp only [X]; exact_mod_cast hD.trans_le hDa
  have hR₀ (r : ℕ) (hr : r ∈ R) : 0 < r := (mem_Ioc.mp (mem_filter.mp (hR hr)).1).1
  have hTot (r : ℕ) (hr : r ∈ R) : (0 : ℝ) < r.totient := by
    exact_mod_cast Nat.totient_pos.mpr (hR₀ r hr)
  have hAUX : ‖∑ r ∈ R, c₁ r * ((∑ n ∈ (∅ : Finset ℕ).filter (fun n => n ≡ a [MOD r]), (0 : ℂ)) -
      (a : ℂ) / (r.totient : ℂ))‖ ≤ F * C * (0 + 1) * X / L ^ A := by
    apply hMain aD hD hDa ∅ R c₁ (fun _ => 0) hC (show (0 : ℝ) ≤ 0 from le_rfl) (empty_subset _) hR
    · intro r hr
      simpa only [c₁,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)] using hc r hr
    · intro n hn
      simp at hn
  have hCost : ∑ r ∈ R, ‖c r‖ / (r.totient : ℝ) ≤ F * C / L ^ A := by
    have e : (∑ r ∈ R, c₁ r * ((∑ n ∈ (∅ : Finset ℕ).filter (fun n => n ≡ a [MOD r]), (0 : ℂ)) -
        (a : ℂ) / (r.totient : ℂ))) =
        -((X * ∑ r ∈ R, ‖c r‖ / (r.totient : ℝ) : ℝ) : ℂ) := by
      simp only [c₁,filter_empty,sum_empty,zero_sub,mul_neg,sum_neg_distrib,Complex.ofReal_mul,Complex.ofReal_sum,
        Complex.ofReal_div,Complex.ofReal_natCast,X,mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    rw [e,norm_neg,Complex.norm_real,Real.norm_of_nonneg (by positivity),zero_add,mul_one] at hAUX
    apply (le_of_mul_le_mul_left ?_ hX₀)
    refine hAUX.trans_eq ?_
    ring
  let Csum : ℂ := ∑ r ∈ R, c r * ∑ n ∈ I.filter (fun n => n ≡ a [MOD r]), b n
  let Psum : ℂ := ∑ r ∈ R, c r * ((a : ℂ) / (r.totient : ℂ))
  let Bare : ℂ := ∑ r ∈ R, c r * ((∑ n ∈ I.filter (fun n => n.Coprime r), b n) / (r.totient : ℂ))
  have hDiff : ‖Csum - Psum‖ ≤ F * C * (M + 1) * X / L ^ A := by
    simpa only [Csum,Psum,X,L,sum_sub_distrib,mul_sub] using
      hMain aD hD hDa I R c b hC hM hI hR hc hb
  have hP : ‖Psum‖ ≤ X * (F * C / L ^ A) := by
    calc
      _ ≤ ∑ r ∈ R, ‖c r‖ * (X / (r.totient : ℝ)) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
        simp only [norm_mul,norm_div,Complex.norm_natCast,X,le_refl]
      _ = X * ∑ r ∈ R, ‖c r‖ / (r.totient : ℝ) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hCost hX₀.le
  have hB : (∑ n ∈ I, ‖b n‖) ≤ M * (2 : ℝ) ^ E * X * L ^ (V + E) := by
    have hI' : I ⊆ Ioc 0 a := fun n hn => mem_Ioc.mpr ⟨(mem_Ioo.mp (hI hn)).1,(mem_Ioo.mp (hI hn)).2.le⟩
    have ha₁ : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a from hD.trans_le hDa)
    have ht : (∑ n ∈ Ioc 0 a, (n.divisors.card : ℝ) ^ K) ≤ X * (1 + L) ^ E := by
      simpa only [X,L,E,fouvryTau_two,Nat.floor_natCast] using sum_fouvryTau_pow_le_real (k := 2) (by decide) K ha₁
    calc
      _ ≤ ∑ n ∈ I, (M * L ^ V) * (n.divisors.card : ℝ) ^ K := sum_le_sum hb
      _ = (M * L ^ V) * ∑ n ∈ I, (n.divisors.card : ℝ) ^ K := (mul_sum _ _ _).symm
      _ ≤ (M * L ^ V) * (X * (1 + L) ^ E) :=
        mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hI' (by intros; positivity)).trans ht) (by positivity)
      _ ≤ (M * L ^ V) * (X * (2 * L) ^ E) := by gcongr; linarith only [hL₁]
      _ = _ := by rw [mul_pow,pow_add]; ring
  have hBare : ‖Bare‖ ≤ (M * (2 : ℝ) ^ E * X * L ^ (V + E)) * (F * C / L ^ A) := by
    calc
      _ ≤ ∑ r ∈ R, (M * (2 : ℝ) ^ E * X * L ^ (V + E)) * (‖c r‖ / (r.totient : ℝ)) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
        rw [norm_mul,norm_div,Complex.norm_natCast]
        have h := (norm_sum_le (I.filter (fun n => n.Coprime r)) b).trans
          ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => norm_nonneg _)).trans hB)
        exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h (hTot r hr).le) (norm_nonneg _)).trans_eq (by ring)
      _ = _ * (∑ r ∈ R, ‖c r‖ / (r.totient : ℝ)) := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hCost (by positivity)
  have hEq : (∑ r ∈ R, c r * ∑ n ∈ I, b n * ablDispersionRowDiscrepancy a n r) = Csum - Bare := by
    simp only [Csum,Bare,ablDispersionRowDiscrepancy,sum_filter,mul_sub,sum_sub_distrib,mul_ite,ite_mul,mul_one,mul_zero,zero_mul,
      div_eq_mul_inv,sum_mul]
  rw [hEq]
  have hPow : L ^ (S + 1) ≤ L ^ A := pow_le_pow_right₀ hL₁ (Nat.le_add_right _ _)
  have hOne : X / L ^ A ≤ X / L ^ (S + 1) := div_le_div_of_nonneg_left hX₀.le (pow_pos hL₀ _) hPow
  have hDen : L ^ A = L ^ (S + 1) * L ^ (V + E) := by simp only [A,pow_add]
  calc
    _ ≤ (‖Csum - Psum‖ + ‖Psum‖) + ‖Bare‖ := by
      have h : ‖Csum‖ ≤ ‖Csum - Psum‖ + ‖Psum‖ := by
        simpa only [sub_add_cancel] using (norm_add_le (Csum - Psum) Psum)
      exact (norm_sub_le _ _).trans (add_le_add h le_rfl)
    _ ≤ (F * C * (M + 1) * X / L ^ A + X * (F * C / L ^ A)) +
          ((M * (2 : ℝ) ^ E * X * L ^ (V + E)) * (F * C / L ^ A)) := add_le_add (add_le_add hDiff hP) hBare
    _ = F * C * (M + 2) * (X / L ^ A) + F * C * (M * (2 : ℝ) ^ E) * (X / L ^ (S + 1)) := by
      rw [hDen]
      field_simp [(pow_pos hL₀ (V + E)).ne',(pow_pos hL₀ (S + 1)).ne']
      ring
    _ ≤ F * C * (M + 2) * (X / L ^ (S + 1)) + F * C * (M * (2 : ℝ) ^ E) * (X / L ^ (S + 1)) := add_le_add (mul_le_mul_of_nonneg_left hOne (by positivity)) le_rfl
    _ = (C₀ / L) * X / L ^ S := by dsimp only [C₀]; rw [pow_succ]; ring
    _ ≤ _ := by
      have hLC : C₀ / ε ≤ L := (le_max_right _ _).trans hL
      have h := (div_le_iff₀ hL₀).2 (((div_le_iff₀ hε).1 hLC).trans_eq (mul_comm _ _))
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h hX₀.le) (by positivity)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3Beta

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r3SmallBeta (H : ℕ) (β : ℕ → ℝ) (b : ℕ) : ℝ :=
  β b * ablSmallSmoothFactorMass (r3Primes H : Set ℕ) (r3Y H) b

def r3LargeConv (H : ℕ) (α β : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ q ∈ r.divisors, α q * β (r / q) * ablLargeSmoothFactorMass
    (r3Primes H : Set ℕ) (r3Y H) (r / q)

def r3OneTest (J k : ℕ) (piece : ℕ → ℝ) (C : ℝ) : Prop :=
  ∃ x : ℝ, 332/1000 ≤ x ∧ x ≤ 14/25 ∧ ∀ α β : ℕ → ℝ,
    FactorPair J k x α β →
    ∃ (S : Finset (ℕ × ℕ)) (s t : ℕ → ℕ),
      S ⊆ hbPairs (hbD k) ∧
      (∀ p ∈ hbPairs (hbD k), hbT k < p.1*p.2 → p ∈ S) ∧
      (∀ b : ℕ, 0 < b → b = s b * t b) ∧
      ∀ u v : ℕ → ℂ, (∀ a, ‖u a‖ ≤ 1) → (∀ a, ‖v a‖ ≤ 1) →
        ‖hbTest S s t piece α (r3SmallBeta (2^k) β) u v‖ ≤ C

theorem r3_beta_split {H : ℕ} {S : Finset ℕ} (hS : S ⊆ Ioc 0 H)
    (α β piece : ℕ → ℝ) :
    weightedError S (divisorConvolution α β) piece =
      weightedError S (divisorConvolution α (r3SmallBeta H β)) piece +
      weightedError (S.filter fun r => r ∈ ablHighSmoothModuli (r3Primes H) H (r3Y H))
        (r3LargeConv H α β) piece := by
  unfold weightedError
  rw [sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro r hr
  have hs : divisorConvolution α β r =
      divisorConvolution α (r3SmallBeta H β) r + r3LargeConv H α β r := by
    simpa only [divisorConvolution, r3SmallBeta, r3LargeConv, mul_assoc] using
      abl_factorConvolution_split_smooth (r3Primes H : Set ℕ) (r3Y H)
        (mem_Ioc.mp (hS hr)).1 α β
  rw [hs, add_mul]
  split_ifs with h
  · rfl
  · rw [r3LargeConv, abl_largeSmoothWeightedConvolution_eq_zero (hS hr) h α β, zero_mul]

theorem r3_hbKernel_cast (H r n : ℕ) :
    (hbKernel H r n : ℂ) = ablDispersionRowDiscrepancy H n r := by
  simp only [hbKernel, ablDispersionRowDiscrepancy, Complex.ofReal_sub,
    apply_ite Complex.ofReal, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_inv,
    Complex.ofReal_natCast]
  by_cases h : n ≡ H [MOD r]
  · rw [ite_eq_left h, ite_eq_left (show n % r = H % r from h)]
  · rw [ite_eq_right h, ite_eq_right (show ¬n % r = H % r from h)]

theorem r3_beta_tail (J K V A : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (f α β : ℕ → ℝ) (S : Finset ℕ),
      (∀ n ∈ Ico 1 H, |f n| ≤ Real.log (H : ℝ)^V * (n.divisors.card : ℝ)^K) →
      (∀ n : ℕ, |α n| ≤ (n.divisors.card : ℝ)^J ∧ |β n| ≤ (n.divisors.card : ℝ)^J) →
      |weightedError (S.filter fun r => r ∈ ablHighSmoothModuli (r3Primes H) H (r3Y H))
        (r3LargeConv H α β)
        (fun r => ∑ n ∈ (Ico 1 H).filter Odd, f n * hbKernel H r n)| ≤
          (H : ℝ) / Real.log (H : ℝ)^A := by
  filter_upwards [eventually_gt_atTop 0,
    abl_eventually_norm_centeredSmoothTail_le (show (0 : ℝ) < 1/1000000 by norm_num)
      zero_lt_one zero_le_one zero_le_one (J+J+1) K V A] with H hH ht f α β S hf hab
  let I := (Ico 1 H).filter Odd
  let R := S.filter fun r => r ∈ ablHighSmoothModuli (r3Primes H) H (r3Y H)
  have hI : I ⊆ Ioo 0 H := fun n hn => mem_Ioo.mpr (mem_Ico.mp (mem_filter.mp hn).1)
  have hR : R ⊆ ablHighSmoothModuli (r3Primes H) H (r3Y H) :=
    fun r hr => (mem_filter.mp hr).2
  have hc (r : ℕ) (hr : r ∈ R) :
      ‖(r3LargeConv H α β r : ℂ)‖ ≤ 1 * (r.divisors.card : ℝ) ^ (J+J+1) := by
    have hr₀ := (mem_Ioc.mp (mem_filter.mp (hR hr)).1).1
    rw [Complex.norm_real, Real.norm_eq_abs]
    simpa only [r3LargeConv, one_mul] using
      abl_abs_largeSmoothWeightedConvolution_le (P := (r3Primes H : Set ℕ)) (Y := r3Y H)
        (J := J) (K := J) hr₀ α β zero_le_one zero_le_one
        (fun q => by simpa only [one_mul] using (hab q).1)
        (fun q => by simpa only [one_mul] using (hab q).2)
  have hb (n : ℕ) (hn : n ∈ I) :
      ‖(f n : ℂ)‖ ≤ (1 * Real.log (H : ℝ)^V) * (n.divisors.card : ℝ)^K := by
    simpa only [one_mul, Complex.norm_real, Real.norm_eq_abs] using hf n (mem_filter.mp hn).1
  have h := ht H hH le_rfl I R (fun r => (r3LargeConv H α β r : ℂ)) (fun n => (f n : ℂ))
    hI hR hc hb
  simpa only [I, R, weightedError, ← r3_hbKernel_cast, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    Complex.norm_real, Real.norm_eq_abs, one_mul] using h

theorem r3_hbD_le (k : ℕ) : hbD k ≤ 2^k := by
  have hH : (1 : ℝ) ≤ ((2^k : ℕ) : ℝ) := by
    exact_mod_cast (one_le_pow₀ (by decide : (1 : ℕ) ≤ 2))
  exact (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hH
    (show (14/25 : ℝ) ≤ 1 by norm_num))).trans_eq (by rw [Real.rpow_one, Nat.floor_natCast])

theorem r3_one_piece (J K V A : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ (f c : ℕ → ℝ) (C : ℝ),
      (∀ n ∈ Ico 1 (2^k), |f n| ≤ Real.log ((2^k:ℕ):ℝ)^V * (n.divisors.card:ℝ)^K) →
      HasRequiredSplittings J k c → 0 ≤ C →
      r3OneTest J k (fun r => ∑ n ∈ (Ico 1 (2^k)).filter Odd, f n * hbKernel (2^k) r n) C →
      |weightedError (highModuliAbove (49999/100000) k) c
        (fun r => ∑ n ∈ (Ico 1 (2^k)).filter Odd, f n * hbKernel (2^k) r n)| ≤
        hbCost J k C + (1+(k:ℝ))^J * (((2^k:ℕ):ℝ)/Real.log ((2^k:ℕ):ℝ)^A) := by
  have hpow : Tendsto (fun k : ℕ => 2^k : ℕ → ℕ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [hpow.eventually (r3_beta_tail J K V A)] with k hk f c C hf hc hC ht
  obtain ⟨hT,hTD,hsub⟩ := hb_modulus_ranges k
  obtain ⟨x,hx,hx',h⟩ := ht
  obtain ⟨N,b,α,β,hb,hm,hn,hs⟩ := hc x hx hx'
  have hp : 1 ≤ productCutoffModulus (hbT k) 2 (hbD k) := by
    unfold productCutoffModulus
    exact Nat.succ_le_of_lt (by positivity)
  have hh := Real.log_nonneg (show (1 : ℝ) ≤ (productCutoffModulus (hbT k) 2 (hbD k) : ℝ)
    by exact_mod_cast hp)
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ ((2^k:ℕ):ℝ) by
    exact_mod_cast (one_le_pow₀ (by decide : (1 : ℕ) ≤ 2)))
  have hsub' : highModuliAbove (49999/100000) k ⊆ Ioc 0 (2^k) := by
    intro r hr
    obtain ⟨ha, hb'⟩ := mem_Ioc.mp (mem_filter.mp hr).1
    exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt ha, hb'.trans (r3_hbD_le k)⟩
  unfold hbCost
  rw [← mul_add]
  refine abs_weightedError_le_of_factorization (b := b) (α := α) (β := β)
    (fun r hr => hs r (hsub hr)) hb (by positivity) ?_
  intro i
  obtain ⟨S,s,t,hS,hkeep,hst,htest⟩ := h (α i) (β i) ⟨hm i,hn i⟩
  rw [r3_beta_split hsub']
  exact (abs_add_le _ _).trans (add_le_add
    (hb_remove_lower hT hTD S hS hkeep s t hst _ (α i) (r3SmallBeta (2^k) (β i)) hC htest)
    (hk f (α i) (β i) _ hf (hm i)))

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3BetaBudget

-/
section
open Filter
namespace Goldbach.Dyadic2k.HighModulus

theorem r3_beta_budget_explicit (J B : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
                       let L := Real.log (H : ℝ)
                       L^B * (hbCost J k ((H : ℝ)/L^(B+J+3)) +
                         (1+(k:ℝ))^J * ((H : ℝ)/L^(B+J+3))) ≤ ε * scale k := by
  let d := 1 + (Real.log 2)⁻¹
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : 0 < d := by unfold d; positivity
  have ht : Tendsto (fun k : ℕ => ((2^k : ℕ):ℝ)) atTop atTop := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [ht.eventually_gt_atTop 1, hlog.eventually_ge_atTop 1,
    hlog.eventually_ge_atTop (61*d^J/ε)] with k hk hL hsize
  let H : ℕ := 2^k
  let L := Real.log (H : ℝ)
  change 1 ≤ L at hL
  change 61*d^J/ε ≤ L at hsize
  have hl := zero_lt_one.trans_le hL
  have hb : 1 + (k:ℝ) ≤ d * L := by
    have hll : L = (k : ℝ) * Real.log 2 := by
      simp only [L, H, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hi : (Real.log 2)⁻¹ * L = k := by rw [hll]; field_simp
    rw [show d = 1 + (Real.log 2)⁻¹ by rfl, add_mul, one_mul, hi]
    exact add_le_add_left hL _
  have hm := abl_quarter_modulusCutoff_log hk hL (hb_modulus_ranges k).2.1
    (Nat.cast_le.mpr (r3_hbD_le k))
  have hmul : 4 + 2*Real.log (productCutoffModulus (hbT k) 2 (hbD k)) + 1 ≤ 61 * L := by
    change 4 + 2*Real.log (productCutoffModulus (hbT k) 2 (hbD k)) ≤ 60 * L at hm
    linarith only [hm, hL]
  let z := (H:ℝ)/L^(B+J+3)
  change L^B * (hbCost J k z + (1+(k:ℝ))^J * z) ≤ ε * ((H:ℝ)/L)
  unfold hbCost
  rw [← mul_add, ← add_one_mul]
  calc
    _ ≤ L^B * ((1+(k:ℝ))^J * (61 * L * z)) := by
      have hz : 0 ≤ z := by unfold z; positivity
      gcongr
    _ ≤ L^B * ((d*L)^J * (61 * L * z)) := by
      have hz : 0 ≤ z := by unfold z; positivity
      gcongr
    _ = (61*d^J/L) * ((H:ℝ)/L) := by
      unfold z
      rw [pow_add, pow_add, mul_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hl).mpr ((div_le_iff₀ he).mp hsize |>.trans_eq (mul_comm _ _))) (by positivity)

theorem r3_beta_budget (J B : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℕ, ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
                                let L := Real.log (H : ℝ)
                                L^B * (hbCost J k ((H:ℝ)/L^A) +
                                  (1+(k:ℝ))^J * ((H:ℝ)/L^A)) ≤ ε * scale k :=
  ⟨B+J+3, r3_beta_budget_explicit J B he⟩

end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3Closure

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section
variable {α : Type}

def r3GridLoss (J b d : ℕ) := (r3Power J b + 2 + 2)*d
def r3TestLoss (J b d : ℕ) := r3GridLoss J b d + J + 3

def r3Local (b d : ℕ) (X : ℕ → ℕ → R3Tiles α) : Prop :=
  DirichletGRH → ∀ J : ℕ, ∀ᶠ k : ℕ in atTop,
    let H : ℕ := 2^k
    let P := r3Power J b
    let x := X H (P+2)
    ∀ i ∈ r3Keep H P d x, (∃ n ∈ (Ico 1 H).filter Odd, x.wt i n ≠ 0) →
      r3OneTest J k (fun r => hbCentered H r (x.wt i))
        ((H:ℝ)/(Real.log H)^r3TestLoss J b d)

private theorem r3_cost_pos (J k : ℕ) {C : ℝ} (hC : 0 ≤ C) : 0 ≤ hbCost J k C := by
  have hp : 1 ≤ productCutoffModulus (hbT k) 2 (hbD k) := by
    unfold productCutoffModulus
    exact Nat.succ_le_of_lt (by positivity)
  have hh := Real.log_nonneg (show (1:ℝ) ≤ (productCutoffModulus (hbT k) 2 (hbD k) : ℝ)
    by exact_mod_cast hp)
  unfold hbCost; positivity

private theorem r3_sum_pieces {S : Finset ℕ} {H P d : ℕ} {x : R3Tiles α} {c : ℕ → ℝ}
    {C : ℝ} (h : ∀ i ∈ r3Keep H P d x,
      |weightedError S c (fun r => hbCentered H r (x.wt i))| ≤ C) :
    |weightedError S c (r3Sum H (r3Retained H P d x))| ≤ ((r3Keep H P d x).card:ℝ)*C := by
  have he : weightedError S c (r3Sum H (r3Retained H P d x)) =
      ∑ i ∈ r3Keep H P d x, weightedError S c (fun r => hbCentered H r (x.wt i)) := by
    simp only [weightedError,r3Sum_retained,mul_sum]
    rw [sum_comm]
  rw [he]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul]))

theorem r3_reduced_of_local {b d : ℕ} {B : ℕ → ArithmeticFunction ℝ}
    {X : ℕ → ℕ → R3Tiles α} (hd : d ≤ 8)
    (hc : ∀ {H : ℕ}, 1 < H → ∀ W : ℕ, R3Cover H W b d (Real.log H) (B H) (X H W))
    (hcount : ∀ H W : ℕ, (X H W).cells.card ≤ (r3Count H W)^d)
    (ht : r3Local b d X) : r3Reduced b B := by
  classical
  intro hg J ε he
  let P := r3Power J b
  let A := r3TestLoss J b d
  have hp : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp hp
  filter_upwards [ht hg J,r3_one_piece J b 1 A, r3_beta_budget_explicit J (r3GridLoss J b d) he,
    hp.eventually (r3_grid_width P),hp.eventually (r3_walls_card P),hp.eventually_gt_atTop 1,
    hlog.eventually_ge_atTop 3] with k htest hpiece hsum hwidth hw hH hl
  let H := (2:ℕ)^k
  let x := X H (P+2)
  let L := Real.log H
  have hl' : 3 ≤ L := hl
  have hl₀ : 0 < L := by linarith
  have hcov := hc hH (P+2)
  refine ⟨r3Retained H P d x, r3_kept_valid hcov hd hw hwidth,fun c hsplit => ?_⟩
  let C := (H:ℝ)/L^A
  let G := hbCost J k C + (1+(k:ℝ))^J*C
  have hC : 0 ≤ C := by unfold C; positivity
  have hG : 0 ≤ G := add_nonneg (r3_cost_pos J k hC) (by positivity)
  have hbound (i : α) (hi : i ∈ r3Keep H P d x) :
      |weightedError (highModuliAbove (49999/100000) k) c (fun r => hbCentered H r (x.wt i))| ≤ G := by
    by_cases hne : ∃ n ∈ (Ico 1 H).filter Odd, x.wt i n ≠ 0
    · refine hpiece (x.wt i) c C ?_ hsplit hC (htest i hi hne)
      intro n hn
      rw [pow_one]
      exact r3_individual_mass hcov (mem_filter.mp hi).1 hn
    push Not at hne
    have hz (r : ℕ) : hbCentered H r (x.wt i) = 0 :=
      sum_eq_zero fun n hn => by rw [hne n hn,zero_mul]
    simpa only [weightedError,hz,mul_zero,sum_const_zero,abs_zero] using hG
  have hcard : ((r3Keep H P d x).card:ℝ) ≤ L^(r3GridLoss J b d) := by
    have hc₁ : (r3Keep H P d x).card ≤ r3Count H (P+2)^d :=
      (card_filter_le _ _).trans (hcount _ _)
    have hc₂ : ((r3Keep H P d x).card:ℝ) ≤ (r3Count H (P+2):ℝ)^d := by exact_mod_cast hc₁
    exact hc₂.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) (r3_count_le hl' (P+2)) d).trans_eq
      (pow_mul L (P+2+2) d).symm)
  exact (r3_sum_pieces hbound).trans ((mul_le_mul_of_nonneg_right hcard hG).trans hsum)

theorem frozen_of_local_mesh
    (hp : r3Local 1 4 r3TwoTiles) (hq : r3Local 3 8 r3FourTiles) : Frozen :=
  frozen_of_clean_products
    (r3_reduced_of_local (by decide) r3_two_cover r3_two_card hp)
    (r3_reduced_of_local (by decide) r3_four_cover r3_four_card hq)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3GroupBand

-/
section
open Finset Filter ArithmeticFunction

namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {ι : Type*}

def r3SBase (H W : ℕ) (p : ι → ℕ × ℕ) (i : ι) := r3Base H W (p i).1
def r3TBase (H W : ℕ) (p : ι → ℕ × ℕ) (i : ι) := r3Base H W (p i).2

def R3Band (H W d : ℕ) (x : ℝ) (A : ArithmeticFunction ℝ) : Prop :=
  1 ≤ x ∧ ∀ n, A n ≠ 0 → x ≤ n ∧ (n:ℝ) ≤ (1+r3Rho H W)^d*x

theorem r3_mul_ne {A B : ArithmeticFunction ℝ} {n : ℕ} (h : (A*B) n ≠ 0) :
    ∃ a b : ℕ, a*b = n ∧ A a ≠ 0 ∧ B b ≠ 0 := by
  rw [ArithmeticFunction.mul_apply] at h
  obtain ⟨p,hp,ht⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨p.1,p.2,(Nat.mem_divisorsAntidiagonal.mp hp).1,left_ne_zero_of_mul ht,
    right_ne_zero_of_mul ht⟩

theorem R3Band.mul {H W d e : ℕ} {x y : ℝ} {A B : ArithmeticFunction ℝ}
    (ha : R3Band H W d x A) (hb : R3Band H W e y B) : R3Band H W (d+e) (x*y) (A*B) := by
  refine ⟨one_le_mul_of_one_le_of_one_le ha.1 hb.1, fun n hn => ?_⟩
  obtain ⟨a,b,rfl,h₁,h₂⟩ := r3_mul_ne hn
  obtain ⟨h₃,h₄⟩ := ha.2 a h₁
  obtain ⟨h₅,h₆⟩ := hb.2 b h₂
  rw [Nat.cast_mul]
  refine ⟨mul_le_mul h₃ h₅ (zero_le_one.trans hb.1) (by positivity),
    (mul_le_mul h₄ h₆ (by positivity) ((Nat.cast_nonneg _).trans h₄)).trans_eq ?_⟩
  rw [pow_add]
  ring

theorem r3_band_prod {H W : ℕ} {x : ι → ℝ} {A : ι → ArithmeticFunction ℝ} (s : Finset ι)
    (ha : ∀ i ∈ s, R3Band H W 1 (x i) (A i)) :
    R3Band H W s.card (∏ i ∈ s,x i) (∏ i ∈ s,A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, card_empty]
    refine ⟨le_rfl,fun n hn => ?_⟩
    have h : n = 1 := by by_contra h; simp [ArithmeticFunction.one_apply,h] at hn
    simp [h]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, Nat.add_comm, prod_insert hi, prod_insert hi]
    exact (ha i (mem_insert_self _ _)).mul (ih (fun j hj => ha j (mem_insert_of_mem hj)))

variable [DecidableEq ι]

structure R3Grouping (H P : ℕ) (s : Finset ι) (p : ι → ℕ × ℕ) (t : Finset ι) (j : ι) : Prop where
  sub : t ⊆ s
  card : s.card ≤ 4
  member : j ∈ t
  large : (H:ℝ)^(146/1000:ℝ) ≤ r3TBase H (P+2) p j
  fiber : r3Fiber H (P+2) (p j).2 =
    Ioc (r3Left (r3TBase H (P+2) p j)) (r3Right H (P+2) (p j).2)
  bmin : (H:ℝ)^(1/8:ℝ) ≤ r3Left (r3TBase H (P+2) p j)
  ymax : r3Right H (P+2) (p j).2 ≤ 2*r3Left (r3TBase H (P+2) p j)
  ycap : r3Right H (P+2) (p j).2 ≤ H
  ratio : ∀ d : ℕ, d ≤ 8 → (1+r3Rho H (P+2))^d ≤ 3/2
  box : R3DyadicBox H P (r3N₀ t (r3TBase H (P+2) p))
    (r3M₀ s t (r3SBase H (P+2) p) (r3TBase H (P+2) p))
  inside : (1+r3Rho H (P+2))^(2*s.card) * (∏ i ∈ s, r3Size H (P+2) (p i)) < H

theorem r3_grouping (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (s : Finset ι) (p : ι → ℕ × ℕ), s.card ≤ 4 →
    (∀ i ∈ s, r3SBase H (P+2) p i ≤ r3Y H ∧
      r3TBase H (P+2) p i ≤ (H:ℝ)^(561/1000:ℝ)) →
    (H:ℝ)/(Real.log H)^P ≤ 2*(∏ i ∈ s, r3Size H (P+2) (p i)) →
    (1+r3Rho H (P+2))^(2*s.card) * (∏ i ∈ s, r3Size H (P+2) (p i)) < H →
    ∃ t j, R3Grouping H P s p t j := by
  filter_upwards [r3_group (ι := ι) P, r3_dyadic_box P,r3_grid_large_fiber P,r3_grid_ratio P]
    with H hg hd hf hr s p hc hp hl hu
  let S := r3SBase H (P+2) p
  let T := r3TBase H (P+2) p
  have hS (i : ι) (_ : i ∈ s) : 1 ≤ S i := r3_base_ge _ _ _
  have hT (i : ι) (_ : i ∈ s) : 1 ≤ T i := r3_base_ge _ _ _
  have hh : (∏ i ∈ s, S i * T i) ≤ (H:ℝ) := by
    refine le_trans (le_mul_of_one_le_left ?_ (one_le_pow₀
      (le_add_of_nonneg_right (r3_rho_nonneg H (P+2))) (n := 2*s.card))) hu.le
    exact zero_le_one.trans (one_le_prod₀ fun i hi =>
      one_le_mul_of_one_le_of_one_le (hS i hi) (hT i hi))
  obtain ⟨t,ht,h1,h2,h3,j,hj,hj'⟩ := hg s S T hc
    (fun i hi => ⟨hS i hi,(hp i hi).1⟩) (fun i hi => ⟨hT i hi,(hp i hi).2⟩) hl hh
  obtain ⟨h4,h5,h6,h7⟩ := hf _ hj'
  exact ⟨t,j,ht,hc,hj,hj',h4,h5,h6,h7,hr,
    hd _ _ h1 h2 h3 (by rw [r3_group_product ht]; exact hl)
      (by rw [r3_group_product ht]; exact hh),hu⟩

def r3N (H P : ℕ) (p : ι → ℕ × ℕ) (t : Finset ι) :=
  r3Left (r3N₀ t (r3TBase H (P+2) p))

def r3MSize (H P : ℕ) (p : ι → ℕ × ℕ) (s t : Finset ι) :=
  r3Left (r3M₀ s t (r3SBase H (P+2) p) (r3TBase H (P+2) p))

theorem R3Grouping.support {H P : ℕ} {s t : Finset ι} {p : ι → ℕ × ℕ} {j : ι}
    (hg : R3Grouping H P s p t j) {A B : ι → ArithmeticFunction ℝ}
    (ha : ∀ i ∈ s, R3Band H (P+2) 1 (r3SBase H (P+2) p i) (A i))
    (hb : ∀ i ∈ s, R3Band H (P+2) 1 (r3TBase H (P+2) p i) (B i)) :
    let F := ∏ i ∈ t, B i
    let G := (∏ i ∈ s, A i)*(∏ i ∈ s \ t, B i)
    (∀ n, F n ≠ 0 → n ∈ Ioc (r3N H P p t) (2*r3N H P p t)) ∧
    (∀ m, G m ≠ 0 → m ∈ Ioc (r3MSize H P p s t) (2*r3MSize H P p s t)) ∧
    (∀ n m, F n ≠ 0 → G m ≠ 0 → m*n < H) := by
  have hn := r3_band_prod t (fun i hi => hb i (hg.sub hi))
  have hm := (r3_band_prod s ha).mul (r3_band_prod (s \ t)
    (fun i hi => hb i (mem_sdiff.mp hi).1))
  have hc := hg.card
  have ht := card_le_card hg.sub
  have hd : (s \ t).card ≤ s.card := card_le_card sdiff_subset
  refine ⟨fun n h => hg.box.short.band (hg.ratio t.card (by omega))
    (hn.2 _ h).1 (hn.2 _ h).2,fun m h => hg.box.long.band
      (hg.ratio (s.card+(s \ t).card) (by omega)) (hm.2 _ h).1 (hm.2 _ h).2,?_⟩
  intro n m h₁ h₂
  have hn' := (hn.2 _ h₁).2
  have hm' := (hm.2 _ h₂).2
  have hc' : s.card + (s \ t).card + t.card = 2*s.card := by
    rw [Nat.add_assoc,card_sdiff_add_card_eq_card hg.sub,two_mul]
  have hmn : (m:ℝ)*n < H := by
    refine (mul_le_mul hm' hn' (by positivity) ((Nat.cast_nonneg _).trans hm')).trans_lt ?_
    rw [mul_mul_mul_comm, ← pow_add,hc']
    have he := r3_group_product hg.sub (r3SBase H (P+2) p) (r3TBase H (P+2) p)
    unfold r3N₀ r3M₀ at he
    rw [he]
    exact hg.inside
  exact_mod_cast hmn

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3Sep

-/
section
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r3_factor_coprime (H : ℕ) {n : ℕ} (hn : 0 < n) :
    (r3S H n).Coprime (r3T H n) := by
  obtain ⟨_,_,_,_,hs,ht⟩ := r3_factors H hn
  rw [smoothMask_apply] at hs
  rw [roughMask_apply] at ht
  split at hs
  · rename_i h₁
    split at ht
    · rename_i h₂
      exact Nat.coprime_of_dvd (fun p hp hd hd' => h₂.2 p hp hd' (h₁.2 p hp hd))
    · norm_num at ht
  · norm_num at hs

theorem r3_small_mass (H : ℕ) {n : ℕ} (hn : 0 < n) :
    ablSmallSmoothFactorMass (r3Primes H : Set ℕ) (r3Y H) n =
      if (r3S H n:ℝ) ≤ r3Y H then 1 else 0 := by
  obtain ⟨hd,_,_,_,hs,ht⟩ := r3_factors H hn
  unfold ablSmallSmoothFactorMass
  rw [sum_filter,sum_eq_single (r3S H n)]
  · unfold r3T at ht
    rw [hs,ht,one_mul]
  · intro d hd' hne
    have hx : d ∉ r3Factors H n := by rwa [r3_factor_singleton _ hn,mem_singleton]
    simp only [r3Factors,mem_filter,hd',true_and] at hx
    split
    · rw [smoothMask_apply,roughMask_apply] at hx ⊢
      split_ifs <;> simp_all
    · rfl
  · exact fun h => False.elim (h (Nat.mem_divisors.mpr ⟨hd,hn.ne'⟩))

def r3Smooth (H W i : ℕ) (f : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ∈ r3Fiber H W i ∧ (n:ℝ) ≤ r3Y H then
    smoothMask (r3Primes H : Set ℕ) n * f n else 0, by simp⟩

def r3Rough (H W i : ℕ) (f : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ∈ r3Fiber H W i then
    roughMask (r3Primes H : Set ℕ) n * f n else 0, by simp⟩

theorem r3Smooth_eval (H W i : ℕ) (f : ℕ → ℝ) (n : ℕ) :
    r3Smooth H W i f n = if n ∈ r3Fiber H W i ∧ (n:ℝ) ≤ r3Y H then
    smoothMask (r3Primes H : Set ℕ) n * f n else 0 := rfl

theorem r3Rough_eval (H W i : ℕ) (f : ℕ → ℝ) (n : ℕ) :
    r3Rough H W i f n = if n ∈ r3Fiber H W i then
    roughMask (r3Primes H : Set ℕ) n * f n else 0 := rfl

def r3Sep (H W : ℕ) (p : ℕ × ℕ) (f g : ℕ → ℝ) :=
  r3Smooth H W p.1 f * r3Rough H W p.2 g

theorem r3_sep_eval (H W : ℕ) (p : ℕ × ℕ) (f g : ℕ → ℝ)
    {n : ℕ} (hn : n ∈ Ioc 0 H) :
    r3Sep H W p f g n =
      if r3Key H W n = p ∧ (r3S H n:ℝ) ≤ r3Y H then f (r3S H n) * g (r3T H n) else 0 := by
  obtain ⟨h₀,hh⟩ := mem_Ioc.mp hn
  obtain ⟨hd,hs,ht,he,hsm,htm⟩ := r3_factors H h₀
  unfold r3Sep
  rw [ArithmeticFunction.mul_apply,sum_eq_single (r3S H n,r3T H n)]
  · have hs' := mem_Ioc.mpr ⟨hs,(Nat.le_of_dvd h₀ hd).trans hh⟩
    have ht' := mem_Ioc.mpr ⟨ht,(Nat.le_of_dvd h₀ (Nat.div_dvd_of_dvd hd)).trans hh⟩
    simp only [r3Smooth_eval,r3Rough_eval,r3Fiber,mem_filter,hs',ht',true_and,hsm,htm,one_mul,r3Key,
      Prod.mk.injEq,ite_mul,mul_ite,zero_mul,mul_zero]
    rcases p with ⟨i,j⟩
    simp only [Prod.mk.injEq]
    split_ifs <;> tauto
  · rintro ⟨s,t⟩ hp hne
    have hst : s*t = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
    simp only [r3Smooth_eval,r3Rough_eval]
    split_ifs <;> try simp only [zero_mul,mul_zero]
    by_contra hw
    have hm (a : ℝ) (ha : a = 1 ∨ a = 0) (h : a ≠ 0) := ha.resolve_right h
    have h₁ := hm _ (show smoothMask (r3Primes H : Set ℕ) s = 1 ∨
        smoothMask (r3Primes H : Set ℕ) s = 0 by rw [smoothMask_apply]; split <;> simp)
        (left_ne_zero_of_mul (left_ne_zero_of_mul hw))
    have h₂ := hm _ (show roughMask (r3Primes H : Set ℕ) t = 1 ∨
        roughMask (r3Primes H : Set ℕ) t = 0 by rw [roughMask_apply]; split <;> simp)
        (left_ne_zero_of_mul (right_ne_zero_of_mul hw))
    obtain ⟨h₁,h₂⟩ := r3_factor_unique h₁ h₂
    rw [hst] at h₁ h₂
    exact hne (Prod.ext h₁.symm h₂.symm)
  · exact fun h => False.elim (h (Nat.mem_divisorsAntidiagonal.mpr ⟨he,h₀.ne'⟩))

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R3SeparatedSlots

-/
section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r3U (_ : ℕ) : ℝ := 1
def r3Mu (n : ℕ) : ℝ := (μ n : ℤ)
def r3Log (n : ℕ) := Real.log n

theorem r3_slot_eval {H W C : ℕ} (hH : 1 < H) {A : ArithmeticFunction ℝ}
    {F : ℕ → ℕ → ℝ} (ha : ∀ n ∈ Ioc 0 H, n ≤ C → A n = F (r3S H n) (r3T H n))
    {p : ℕ × ℕ} (hp : p ∈ (r3Slot H W C A).cells) {n : ℕ} (hn : n ∈ Ioc 0 H) :
    (r3Slot H W C A).wt p n =
      if r3Key H W n = p ∧ (r3S H n:ℝ) ≤ r3Y H then F (r3S H n) (r3T H n) else 0 := by
  obtain ⟨h₀,hu⟩ := mem_Ioc.mp hn
  change (if n ≤ H ∧ r3Key H W n = p then A n * ablSmallSmoothFactorMass
    (r3Primes H : Set ℕ) (r3Y H) n else 0) = _
  rw [r3_small_mass H h₀]
  by_cases hk : r3Key H W n = p
  · have h := (r3_key_bound hH W hn).2.2.2
    rw [hk] at h
    have h' : n ≤ C := by exact_mod_cast h.trans (mem_filter.mp hp).2
    simp [hk,hu,ha n hn h',mul_ite]
  · simp [hk]

theorem r3_mob_separated {H W : ℕ} (hh : 1 < H)
    {p : ℕ × ℕ} (hp : p ∈ (r3MobTiles H W).cells) {n : ℕ} (hn : n ∈ Ioc 0 H) :
    (r3MobTiles H W).wt p n = r3Sep H W p r3Mu r3Mu n := by
  rw [r3_sep_eval _ _ _ _ _ hn]
  apply r3_slot_eval (C := Nat.sqrt H) (A := r3M H) (F := fun s t => r3Mu s * r3Mu t) hh _ hp hn
  intro m hm h
  have hm₀ := (mem_Ioc.mp hm).1
  have he := (r3_factors H hm₀).2.2.2.1
  have hμ := isMultiplicative_moebius.map_mul_of_coprime (r3_factor_coprime H hm₀)
  rw [he] at hμ
  simp [r3M,truncatedMoebius,h,hμ,r3Mu]

theorem r3_one_separated {H W : ℕ} (hh : 1 < H)
    {p : ℕ × ℕ} (hp : p ∈ (r3OneTiles H W).cells) {n : ℕ} (hn : n ∈ Ioc 0 H) :
    (r3OneTiles H W).wt p n = r3Sep H W p r3U r3U n := by
  rw [r3_sep_eval _ _ _ _ _ hn]
  apply r3_slot_eval (C := r3Cut H) (A := r3Z H) (F := fun s t => r3U s * r3U t) hh _ hp hn
  intro m hm h
  simp [r3Z,r3Short,h,(mem_Ioc.mp hm).1.ne',r3U]

theorem r3_log_separated {H W : ℕ} (hh : 1 < H)
    {p : ℕ × ℕ} (hp : p ∈ (r3LogTiles H W).cells) {n : ℕ} (hn : n ∈ Ioc 0 H) :
    (r3LogTiles H W).wt p n =
      r3Sep H W p r3Log r3U n + r3Sep H W p r3U r3Log n := by
  rw [r3_sep_eval _ _ _ _ _ hn,r3_sep_eval _ _ _ _ _ hn]
  simp only [r3U,mul_one,one_mul,ite_add_ite,add_zero]
  apply r3_slot_eval (C := r3Cut H) (A := r3L H) (F := fun s t => r3Log s + r3Log t) hh _ hp hn
  intro m hm h
  obtain ⟨_,hs,ht,he,_⟩ := r3_factors H (mem_Ioc.mp hm).1
  have hlog := Real.log_mul (show (r3S H m:ℝ) ≠ 0 by positivity)
    (show (r3T H m:ℝ) ≠ 0 by positivity)
  rw [← Nat.cast_mul, he] at hlog
  simpa [r3L,r3Short,h,r3Log] using hlog

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R4Joint

-/
section
open Finset ArithmeticFunction Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r4Dyad (n : ℕ) := 2 ^ Nat.log 2 n
def r4Triple (H q b : ℕ) :=
  r4Dyad q * r4Dyad (r3S H b) * r4Dyad (r3T H b)

def r4Pairs (k : ℕ) :=
  (hbPairs (hbD k)).filter fun p => hbT k < 8*r4Triple (2^k) p.1 p.2

theorem r4_dyad_range {n : ℕ} (hn : 0 < n) :
    1 ≤ r4Dyad n ∧ r4Dyad n ≤ n ∧ n < 2*r4Dyad n := by
  exact ⟨one_le_pow₀ (by decide),Nat.pow_log_le_self _ hn.ne',
    by simpa only [r4Dyad,pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n⟩

theorem r4_all_required (k : ℕ) (p : ℕ × ℕ)
    (hp : p ∈ hbPairs (hbD k)) (ht : hbT k < p.1*p.2) : p ∈ r4Pairs k := by
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hp).1
  obtain ⟨_,hs,hw,he,_⟩ := r3_factors (2^k) (mem_Ioc.mp hb).1
  have h₁ := (r4_dyad_range (mem_Ioc.mp ha).1).2.2
  have h₂ := (r4_dyad_range hs).2.2
  have h₃ := (r4_dyad_range hw).2.2
  refine mem_filter.mpr ⟨hp,ht.trans_le ?_⟩
  calc
    _ = p.1 * (r3S (2^k) p.2 * r3T (2^k) p.2) := by rw [he]
    _ ≤ 2*r4Dyad p.1 * ((2*r4Dyad (r3S (2^k) p.2))*(2*r4Dyad (r3T (2^k) p.2))) :=
      Nat.mul_le_mul h₁.le (Nat.mul_le_mul h₂.le h₃.le)
    _ = _ := by unfold r4Triple; ring

def R4Test (J k : ℕ) (x : ℝ) (F : ArithmeticFunction ℝ) (C : ℝ) : Prop :=
  ∀ α β : ℕ → ℝ, FactorPair J k x α β →
    ∀ u v : ℕ → ℂ, (∀ a, ‖u a‖ ≤ 1) → (∀ a, ‖v a‖ ≤ 1) →
    ‖hbTest (r4Pairs k) (r3S (2^k)) (r3T (2^k))
       (fun r => hbCentered (2^k) r F) α (r3SmallBeta (2^k) β) u v‖ ≤ C

theorem r4_joint {J k : ℕ} {ν C : ℝ} {A B F : ArithmeticFunction ℝ}
    (hν : 333/1000 ≤ ν ∧ ν ≤ 1/2)
    (he : ∀ n ∈ Ioc 0 (2^k), F n = (A + B) n)
    (ha : R4Test J k (hbSplit ν) A (C/2)) (hb : R4Test J k (hbSplit ν) B (C/2)) :
    r3OneTest J k (fun r => hbCentered (2^k) r F) C := by
  obtain ⟨hl,hu,_⟩ := hbSplit_admissible (by linarith [hν.1]) hν.2
  refine ⟨_,hl,hu,fun α β hf => ⟨r4Pairs k,r3S (2^k),r3T (2^k),filter_subset _ _,
    r4_all_required k,fun b h => (r3_factors (2^k) h).2.2.2.1.symm,?_⟩⟩
  intro u v hu hv
  let T (G : ArithmeticFunction ℝ) := hbTest (r4Pairs k) (r3S (2^k)) (r3T (2^k))
    (fun r => hbCentered (2^k) r G) α (r3SmallBeta (2^k) β) u v
  have hsum (r : ℕ) : hbCentered (2^k) r F = hbCentered (2^k) r A + hbCentered (2^k) r B := by
    rw [← r3_centered_add]
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (mem_filter.mp hn).1
    rw [he n (mem_Ioc.mpr ⟨h₁,h₂.le⟩)]
  have hT : T F = T A + T B := by
    simp only [T,hbTest,hsum,mul_add,Complex.ofReal_add,add_mul,sum_add_distrib]
  change ‖T F‖ ≤ C
  rw [hT]
  exact (norm_add_le _ _).trans ((add_le_add (ha α β hf u v hu hv)
    (hb α β hf u v hu hv)).trans_eq (add_halves C))

def R4Kind (f : ℕ → ℝ) : Prop := f = r3U ∨ f = r3Mu ∨ f = r3Log

end
end Goldbach.Dyadic2k.HighModulus
end

