import Conjectures.Goldbach.CentralSieveUpper
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part007
import Conjectures.Goldbach.GrhProgressionError

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/SieveCharacter.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
# Character estimates and the Selberg denominator

Adapted from logtrusoul, Dyadic2kLitP3starUpperSieveGrh (Apache-2.0).
These excerpts use the shared Fourier and character lemmas from
Dyadic2kLitHighModulusGhClosure to avoid duplicate declarations.
-/

/- Proof1 -/
section
section
/-! Character orthogonality for a three-factor box of primes. The identities hold for
arbitrary finite sets, so the interval and primality restrictions can be imposed separately. -/

open scoped BigOperators

namespace Dyadic2k.P3star

noncomputable section

def boxClassMass {d : ℕ} (a : ZMod d) (U V W : Finset ℕ) : ℂ :=
  open Classical in
  ∑ u ∈ U, ∑ v ∈ V, ∑ w ∈ W, if a = (u * v * w : ℕ) then 1 else 0

def boxTwist {d : ℕ} (χ : DirichletCharacter ℂ d) (U : Finset ℕ) : ℂ :=
  ∑ u ∈ U, χ (u : ZMod d)

def threeFactorTerm {d : ℕ} (a : ZMod d) (U V W : Finset ℕ)
    (χ : DirichletCharacter ℂ d) : ℂ :=
  χ a⁻¹ * (boxTwist χ U * (boxTwist χ V * boxTwist χ W))

theorem totient_mul_boxClassMass {d : ℕ} [NeZero d] {a : ZMod d} (ha : IsUnit a)
    (U V W : Finset ℕ) :
    (d.totient : ℂ) * boxClassMass a U V W =
      ∑ χ : DirichletCharacter ℂ d, threeFactorTerm a U V W χ := by
  classical
  calc
    _ = ∑ u ∈ U, ∑ v ∈ V, ∑ w ∈ W, ∑ χ : DirichletCharacter ℂ d,
          χ a⁻¹ * χ ((u * v * w : ℕ) : ZMod d) := by
      simp only [boxClassMass, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro w _
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha]
      by_cases h : a = ((u * v * w : ℕ) : ZMod d) <;> simp [h]
    _ = ∑ χ : DirichletCharacter ℂ d, ∑ u ∈ U, ∑ v ∈ V, ∑ w ∈ W,
          χ a⁻¹ * χ ((u * v * w : ℕ) : ZMod d) := by
      rw [show (∑ u ∈ U, ∑ v ∈ V, ∑ w ∈ W, ∑ χ : DirichletCharacter ℂ d,
        χ a⁻¹ * χ ((u * v * w : ℕ) : ZMod d)) =
          ∑ u ∈ U, ∑ χ : DirichletCharacter ℂ d, ∑ v ∈ V, ∑ w ∈ W,
            χ a⁻¹ * χ ((u * v * w : ℕ) : ZMod d) by
        apply Finset.sum_congr rfl
        intro u _
        calc
          _ = ∑ v ∈ V, ∑ χ : DirichletCharacter ℂ d, ∑ w ∈ W,
                χ a⁻¹ * χ ((u * v * w : ℕ) : ZMod d) := by
              apply Finset.sum_congr rfl
              intro v _
              exact Finset.sum_comm
          _ = _ := Finset.sum_comm]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro χ _
      unfold threeFactorTerm boxTwist
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [← mul_assoc, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      simp only [Nat.cast_mul, map_mul]
      ring

theorem boxTwist_one (d : ℕ) (U : Finset ℕ) :
    boxTwist (1 : DirichletCharacter ℂ d) U =
      open Classical in ((U.filter (fun u : ℕ => IsUnit (u : ZMod d))).card : ℂ) := by
  classical
  calc
    _ = ∑ u ∈ U.filter (fun u : ℕ => IsUnit (u : ZMod d)), (1 : ℂ) := by
      unfold boxTwist
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : IsUnit (u : ZMod d)
      · rw [ite_eq_left hu]
        exact MulChar.one_apply hu
      · rw [ite_eq_right hu]
        exact MulChar.map_nonunit _ hu
    _ = _ := by simp

theorem norm_totient_mul_boxClassMass_sub_principal_le {d : ℕ} [NeZero d]
    {a : ZMod d} (ha : IsUnit a) (U V W : Finset ℕ) {eU eV eW : ℝ}
    (hU₀ : 0 ≤ eU) (hV₀ : 0 ≤ eV) (hW₀ : 0 ≤ eW)
    (hU : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → ‖boxTwist χ U‖ ≤ eU)
    (hV : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → ‖boxTwist χ V‖ ≤ eV)
    (hW : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → ‖boxTwist χ W‖ ≤ eW) :
    ‖(d.totient : ℂ) * boxClassMass a U V W - threeFactorTerm a U V W 1‖ ≤
      (d.totient : ℝ) * (eU * (eV * eW)) := by
  classical
  let chars := (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1
  let term := threeFactorTerm a U V W
  have hsplit : ∑ χ ∈ chars, term χ = (∑ χ, term χ) - term 1 :=
    eq_sub_of_add_eq (Finset.sum_erase_add _ _ (Finset.mem_univ _))
  have hcount : (chars.card : ℝ) ≤ d.totient := by
    have he := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
    rw [Nat.card_eq_fintype_card] at he
    have hc := Finset.card_le_card (Finset.erase_subset 1
      (Finset.univ : Finset (DirichletCharacter ℂ d)))
    rw [Finset.card_univ, he] at hc
    exact_mod_cast hc
  have hterm (χ : DirichletCharacter ℂ d) (hχ : χ ∈ chars) :
      ‖term χ‖ ≤ eU * (eV * eW) := by
    have hn : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
    dsimp only [term, threeFactorTerm]
    simp only [norm_mul]
    have hVW : ‖boxTwist χ V‖ * ‖boxTwist χ W‖ ≤ eV * eW :=
      mul_le_mul (hV χ hn) (hW χ hn) (norm_nonneg _) hV₀
    have hUVW : ‖boxTwist χ U‖ * (‖boxTwist χ V‖ * ‖boxTwist χ W‖) ≤ eU * (eV * eW) :=
      mul_le_mul (hU χ hn) hVW (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hU₀
    simpa only [one_mul] using
      mul_le_mul (DirichletCharacter.norm_le_one χ a⁻¹) hUVW (by positivity) zero_le_one
  rw [totient_mul_boxClassMass ha, ← hsplit]
  calc
    _ ≤ ∑ χ ∈ chars, ‖term χ‖ := norm_sum_le _ _
    _ ≤ ∑ _χ ∈ chars, eU * (eV * eW) := Finset.sum_le_sum hterm
    _ = (chars.card : ℝ) * (eU * (eV * eW)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount (by positivity)

theorem norm_boxClassMass_sub_principal_le {d : ℕ} [NeZero d]
    {a : ZMod d} (ha : IsUnit a) (U V W : Finset ℕ) {eU eV eW : ℝ}
    (hU₀ : 0 ≤ eU) (hV₀ : 0 ≤ eV) (hW₀ : 0 ≤ eW)
    (hU : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → ‖boxTwist χ U‖ ≤ eU)
    (hV : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → ‖boxTwist χ V‖ ≤ eV)
    (hW : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → ‖boxTwist χ W‖ ≤ eW) :
    ‖boxClassMass a U V W - threeFactorTerm a U V W 1 / (d.totient : ℂ)‖ ≤ eU * (eV * eW) := by
  have hd : 0 < d.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hdR : 0 < (d.totient : ℝ) := by exact_mod_cast hd
  have hdC : (d.totient : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h := norm_totient_mul_boxClassMass_sub_principal_le ha U V W hU₀ hV₀ hW₀ hU hV hW
  have hscale : (d.totient : ℝ) * ‖boxClassMass a U V W -
      threeFactorTerm a U V W 1 / (d.totient : ℂ)‖ ≤ (d.totient : ℝ) * (eU * (eV * eW)) := by
    calc
      _ = ‖(d.totient : ℂ) * (boxClassMass a U V W -
            threeFactorTerm a U V W 1 / (d.totient : ℂ))‖ := by
        rw [norm_mul, Complex.norm_natCast]
      _ = _ := by rw [mul_sub, ← mul_div_assoc, mul_div_cancel_left₀ _ hdC]
      _ ≤ _ := h
  by_contra! hfalse
  exact (not_lt_of_ge hscale) (mul_lt_mul_of_pos_left hfalse hdR)

end

end Dyadic2k.P3star
end
section
/-! The GRH distribution estimate on one rectangular three-prime box. -/

namespace Dyadic2k.P3star

theorem grh_threePrimeBox (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) [NeZero d] (a : ZMod d), IsUnit a →
      ∀ (L₁ X₁ L₂ X₂ L₃ X₃ H : ℕ),
        2 ≤ L₁ → L₁ ≤ X₁ → X₁ ≤ H →
        2 ≤ L₂ → L₂ ≤ X₂ → X₂ ≤ H →
        2 ≤ L₃ → L₃ ≤ X₃ → X₃ ≤ H →
        let U := primeInterval L₁ X₁
        let V := primeInterval L₂ X₂
        let W := primeInterval L₃ X₃
        ‖boxClassMass a U V W - threeFactorTerm a U V W 1 / (d.totient : ℂ)‖ ≤
          C * Real.sqrt X₁ * Real.sqrt X₂ * Real.sqrt X₃ *
            Real.log (2 * (d : ℝ) * (H : ℝ)) ^ 6 := by
  obtain ⟨D, hD, htwist⟩ := grh_prime_interval_nonprincipal hGRH
  refine ⟨D ^ 3, by positivity, ?_⟩
  intro d _ a ha L₁ X₁ L₂ X₂ L₃ X₃ H hL₁ hX₁ hH₁ hL₂ hX₂ hH₂ hL₃ hX₃ hH₃
  let L := Real.log (2 * (d : ℝ) * (H : ℝ))
  let e (X : ℕ) := D * Real.sqrt X * L ^ 2
  have envelope (L₀ X : ℕ) (hL₀ : 2 ≤ L₀) (hLX : L₀ ≤ X) (hXH : X ≤ H)
      (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) :
      ‖boxTwist χ (primeInterval L₀ X)‖ ≤ e X := by
    have hXR : (2 : ℝ) ≤ X := by exact_mod_cast hL₀.trans hLX
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
    have ha₁ : (1 : ℝ) ≤ 2 * (d : ℝ) * (X : ℝ) := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ d - 1 by linarith) (show (0 : ℝ) ≤ X by linarith)]
    have harg : 2 * (d : ℝ) * (X : ℝ) ≤ 2 * (d : ℝ) * (H : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hXH) (by positivity)
    have hlog : Real.log (2 * (d : ℝ) * (X : ℝ)) ≤ L :=
      Real.log_le_log (by linarith) harg
    exact (htwist d χ hχ L₀ X hL₀ hLX).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.log_nonneg ha₁) hlog 2) (by positivity))
  have he₀ (t : ℕ) : 0 ≤ e t := by dsimp [e]; positivity
  have h := norm_boxClassMass_sub_principal_le ha (primeInterval L₁ X₁)
    (primeInterval L₂ X₂) (primeInterval L₃ X₃) (he₀ X₁) (he₀ X₂) (he₀ X₃)
    (envelope L₁ X₁ hL₁ hX₁ hH₁) (envelope L₂ X₂ hL₂ hX₂ hH₂)
    (envelope L₃ X₃ hL₃ hX₃ hH₃)
  exact h.trans_eq (by dsimp [e, L]; ring)

end Dyadic2k.P3star
end
section
/-! Rational upper certificate for the odd-prime Euler product in the P3* sieve. -/

open scoped BigOperators
open Filter

namespace Dyadic2k.P3star

noncomputable def twinDefect (n : ℕ) : ℝ :=
  if n.Prime ∧ 2 < n then 1 / ((n : ℝ) - 1) ^ 2 else 0

noncomputable def twinFactor (n : ℕ) : ℝ := 1 - twinDefect n

noncomputable def twinConstant : ℝ := ∏' n : ℕ, twinFactor n

theorem twinFactor_pos (n : ℕ) : 0 < twinFactor n := by
  unfold twinFactor twinDefect
  split_ifs with hn
  · have h₂ : (2 : ℝ) < n := by exact_mod_cast hn.2
    have hgt : (1 : ℝ) < ((n : ℝ) - 1) ^ 2 := by nlinarith
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hgt)
  · simp

theorem twinFactor_le_one (n : ℕ) : twinFactor n ≤ 1 := by
  unfold twinFactor twinDefect
  apply sub_le_self
  split_ifs <;> positivity

theorem twinFactor_multipliable : Multipliable twinFactor := by
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) - 1) ^ 2) := by
    simpa only [Real.rpow_two, sq_abs, sub_eq_add_neg] using
      (Real.summable_one_div_nat_add_rpow (-1) 2).2 (by norm_num)
  have hdef : Summable twinDefect := Summable.of_nonneg_of_le
    (fun n => by unfold twinDefect; split_ifs <;> positivity)
    (fun n => by
      unfold twinDefect
      split_ifs
      · exact le_rfl
      · positivity) hs
  have hneg : Multipliable (fun n => 1 + -twinDefect n) :=
    Real.multipliable_one_add_of_summable hdef.neg
  change Multipliable (fun n => 1 - twinDefect n)
  simpa only [sub_eq_add_neg] using hneg

end Dyadic2k.P3star
end
section
/-!
The arithmetic argument specializes the Selberg denominator convolution in
subfish-zhou/goldbach-lean, MathlibNt/SieveTheory/Selberg/Liu, to target 2.
-/

noncomputable section

open scoped ArithmeticFunction.Moebius
open Filter

namespace Dyadic2k.P3star

def denominatorCoeff : ArithmeticFunction ℝ :=
  ⟨fun n => if Squarefree n ∧ n.Coprime 2 then
      ∏ p ∈ n.primeFactors, ((p : ℝ) - 2)⁻¹ else 0, by simp⟩

def selbergDenominator (R : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 R, denominatorCoeff n

def selbergReciprocal : ArithmeticFunction ℝ :=
  (ArithmeticFunction.zeta : ArithmeticFunction ℝ).pdiv ArithmeticFunction.id

def selbergMoebiusReciprocal : ArithmeticFunction ℝ :=
  (μ : ArithmeticFunction ℝ).pdiv ArithmeticFunction.id

def selbergCorrection : ArithmeticFunction ℝ := selbergMoebiusReciprocal * denominatorCoeff

@[simp] theorem selbergReciprocal_apply (n : ℕ) : selbergReciprocal n = (n : ℝ)⁻¹ := by
  cases n <;> simp [selbergReciprocal, ArithmeticFunction.pdiv_apply, one_div]

@[simp] theorem selbergMoebiusReciprocal_apply (n : ℕ) :
    selbergMoebiusReciprocal n = (μ n : ℝ) / (n : ℝ) := by
  simp [selbergMoebiusReciprocal, ArithmeticFunction.pdiv_apply]

@[simp] theorem denominatorCoeff_one : denominatorCoeff 1 = 1 := by simp [denominatorCoeff]

theorem denominatorCoeff_multiplicative : denominatorCoeff.IsMultiplicative := by
  refine ⟨denominatorCoeff_one, ?_⟩
  intro m n hmn
  by_cases hm : m = 0
  · subst m
    simp [denominatorCoeff]
  by_cases hn : n = 0
  · subst n
    simp [denominatorCoeff]
  have hp : Squarefree (m * n) ∧ (m * n).Coprime 2 ↔
      (Squarefree m ∧ m.Coprime 2) ∧ (Squarefree n ∧ n.Coprime 2) := by
    rw [Nat.squarefree_mul hmn, Nat.coprime_mul_iff_left]
    tauto
  change (if Squarefree (m * n) ∧ (m * n).Coprime 2 then _ else 0) =
    (if Squarefree m ∧ m.Coprime 2 then _ else 0) *
      (if Squarefree n ∧ n.Coprime 2 then _ else 0)
  simp only [hp]
  by_cases hm₂ : Squarefree m ∧ m.Coprime 2 <;> by_cases hn₂ : Squarefree n ∧ n.Coprime 2
  · rw [ite_eq_left ⟨hm₂, hn₂⟩, ite_eq_left hm₂, ite_eq_left hn₂]
    rw [Nat.Coprime.primeFactors_mul hmn, Finset.prod_union hmn.disjoint_primeFactors]
  all_goals simp only [hm₂, hn₂, false_and, and_false, ite_false, zero_mul, mul_zero]

private theorem selbergMoebiusReciprocal_multiplicative : selbergMoebiusReciprocal.IsMultiplicative :=
  ArithmeticFunction.IsMultiplicative.pdiv ArithmeticFunction.isMultiplicative_moebius.intCast
    ArithmeticFunction.isMultiplicative_id.natCast

theorem selbergCorrection_multiplicative : selbergCorrection.IsMultiplicative :=
  selbergMoebiusReciprocal_multiplicative.mul denominatorCoeff_multiplicative

private theorem pdiv_id_convolution (f g : ArithmeticFunction ℝ) :
    f.pdiv ArithmeticFunction.id * g.pdiv ArithmeticFunction.id =
      (f * g).pdiv ArithmeticFunction.id := by
  ext n
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.pdiv_apply]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p hp
  change (f p.1 / (p.1 : ℝ)) * (g p.2 / (p.2 : ℝ)) = f p.1 * g p.2 / (n : ℝ)
  rw [div_mul_div_comm, ← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp hp).1]

private theorem selbergReciprocal_inverse : selbergReciprocal * selbergMoebiusReciprocal = 1 := by
  rw [selbergReciprocal, selbergMoebiusReciprocal, pdiv_id_convolution,
    ArithmeticFunction.coe_zeta_mul_coe_moebius]
  ext n
  cases n with
  | zero => simp
  | succ n => cases n <;> simp [ArithmeticFunction.pdiv_apply, ArithmeticFunction.id_apply]

theorem denominatorCoeff_convolution : denominatorCoeff = selbergCorrection * selbergReciprocal := by
  calc
    denominatorCoeff = (selbergReciprocal * selbergMoebiusReciprocal) * denominatorCoeff := by
      rw [selbergReciprocal_inverse, one_mul]
    _ = _ := by unfold selbergCorrection; ac_rfl

theorem selbergDenominator_eq_filter (R : ℕ) :
    selbergDenominator R = ∑ n ∈ (Finset.Icc 1 R).filter (fun n => Squarefree n ∧ ¬ 2 ∣ n),
      ∏ p ∈ n.primeFactors, 1 / ((p : ℝ) - 2) := by
  rw [selbergDenominator, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  have hn : n.Coprime 2 ↔ ¬ 2 ∣ n := by
    rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
  change (if Squarefree n ∧ n.Coprime 2 then ∏ p ∈ n.primeFactors, ((p : ℝ) - 2)⁻¹ else 0) =
    if Squarefree n ∧ ¬2 ∣ n then ∏ p ∈ n.primeFactors, 1 / ((p : ℝ) - 2) else 0
  simp only [hn, one_div]

theorem selbergDenominator_harmonic (R : ℕ) :
    selbergDenominator R = ∑ d ∈ Finset.Icc 1 R, selbergCorrection d * (harmonic (R / d) : ℝ) := by
  have hI (u : ℕ) : Finset.Ioc 0 u = Finset.Icc 1 u := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [selbergDenominator, ← hI, denominatorCoeff_convolution,
    ArithmeticFunction.sum_Ioc_mul_eq_sum_sum, hI]
  apply Finset.sum_congr rfl
  intro d _
  simp only [hI, selbergReciprocal_apply, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
    Rat.cast_natCast]

private theorem selbergCorrection_prime_power_sum {p : ℕ} (hp : p.Prime) (k : ℕ) :
    selbergCorrection (p ^ k) = ∑ j ∈ Finset.range (k + 1),
      selbergMoebiusReciprocal (p ^ (k - j)) * denominatorCoeff (p ^ j) := by
  calc
    _ = ∑ d ∈ (p ^ k).divisors, selbergMoebiusReciprocal (p ^ k / d) * denominatorCoeff d := by
      unfold selbergCorrection
      rw [ArithmeticFunction.mul_apply]
      exact Nat.sum_divisorsAntidiagonal'
        (fun a b => selbergMoebiusReciprocal a * denominatorCoeff b) (n := p ^ k)
    _ = _ := by
      rw [Nat.sum_divisors_prime_pow hp]
      apply Finset.sum_congr rfl
      intro j hj
      have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hdiv : p ^ k / p ^ j = p ^ (k - j) := by
        apply Nat.div_eq_of_eq_mul_left (pow_pos hp.pos _)
        rw [← pow_add, Nat.sub_add_cancel hjk]
      rw [hdiv]

private theorem denominatorCoeff_prime {p : ℕ} (hp : p.Prime) :
    denominatorCoeff p = ((p : ℝ) - 2)⁻¹ := by
  by_cases h₂ : p = 2
  · subst p
    simp [denominatorCoeff]
  · have hcp : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr (by
      intro h
      exact h₂ (le_antisymm (Nat.le_of_dvd (by decide) h) hp.two_le))
    change (if Squarefree p ∧ p.Coprime 2 then ∏ q ∈ p.primeFactors, ((q : ℝ) - 2)⁻¹ else 0) = _
    rw [ite_eq_left ⟨hp.squarefree, hcp⟩, hp.primeFactors, Finset.prod_singleton]

private theorem denominatorCoeff_prime_power_zero {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    denominatorCoeff (p ^ k) = 0 := by
  have hsf : ¬ Squarefree (p ^ k) := by
    rw [Nat.squarefree_pow_iff hp.ne_one (by omega : k ≠ 0)]
    simp [show k ≠ 1 by omega]
  simp [denominatorCoeff, hsf]

private theorem selbergMoebiusReciprocal_prime {p : ℕ} (hp : p.Prime) :
    selbergMoebiusReciprocal p = -(p : ℝ)⁻¹ := by
  simp [ArithmeticFunction.moebius_apply_prime hp, div_eq_mul_inv]

private theorem selbergMoebiusReciprocal_prime_power_zero {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    selbergMoebiusReciprocal (p ^ k) = 0 := by
  simp [ArithmeticFunction.moebius_apply_prime_pow hp (by omega : k ≠ 0), show k ≠ 1 by omega]

@[simp] theorem selbergCorrection_one : selbergCorrection 1 = 1 := selbergCorrection_multiplicative.1

theorem selbergCorrection_prime {p : ℕ} (hp : p.Prime) :
    selbergCorrection p = ((p : ℝ) - 2)⁻¹ - (p : ℝ)⁻¹ := by
  have h := selbergCorrection_prime_power_sum hp 1
  simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.sub_zero, Nat.sub_self, pow_zero, denominatorCoeff_one] at h
  rw [selbergMoebiusReciprocal_prime hp, denominatorCoeff_prime hp] at h
  simpa [sub_eq_add_neg, add_comm] using h

theorem selbergCorrection_prime_sq {p : ℕ} (hp : p.Prime) :
    selbergCorrection (p ^ 2) = -(p : ℝ)⁻¹ * ((p : ℝ) - 2)⁻¹ := by
  have h := selbergCorrection_prime_power_sum hp 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self, Nat.reduceSub, pow_zero, pow_one, denominatorCoeff_one] at h
  rw [selbergMoebiusReciprocal_prime_power_zero hp (by omega), selbergMoebiusReciprocal_prime hp,
    denominatorCoeff_prime hp, denominatorCoeff_prime_power_zero hp (by omega)] at h
  simpa using h

theorem selbergCorrection_prime_power_zero {p k : ℕ} (hp : p.Prime) (hk : 3 ≤ k) :
    selbergCorrection (p ^ k) = 0 := by
  rw [selbergCorrection_prime_power_sum hp]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j ≤ 1
  · rw [selbergMoebiusReciprocal_prime_power_zero hp (by omega), zero_mul]
  · rw [denominatorCoeff_prime_power_zero hp (by omega), mul_zero]

private theorem selbergCorrection_prime_odd {p : ℕ} (hp : p.Prime) (hp₂ : 2 < p) :
    selbergCorrection p = 2 / ((p : ℝ) * ((p : ℝ) - 2)) := by
  have hpR : (2 : ℝ) < p := by exact_mod_cast hp₂
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
  rw [selbergCorrection_prime hp]
  field_simp [hp0, hp2]
  ring

private theorem selbergCorrection_prime_sq_div {p : ℕ} (hp : p.Prime) :
    selbergCorrection (p ^ 2) = -1 / ((p : ℝ) * ((p : ℝ) - 2)) := by
  rw [selbergCorrection_prime_sq hp]
  simp only [mul_inv, div_eq_mul_inv, neg_mul, one_mul]

private theorem summable_norm_selbergCorrection_prime_power {p : ℕ} (hp : p.Prime) :
    Summable (fun k : ℕ => ‖selbergCorrection (p ^ k)‖) := by
  apply summable_of_ne_finset_zero (s := Finset.range 3)
  intro k hk
  rw [selbergCorrection_prime_power_zero hp (Nat.le_of_not_gt (by simpa using hk)), norm_zero]

private theorem localCorrection_abs {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, |selbergCorrection (p ^ k)|) =
      if p = 2 then 3 / 2 else 1 + 3 / ((p : ℝ) * ((p : ℝ) - 2)) := by
  rw [tsum_eq_sum (s := Finset.range 3)]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      selbergCorrection_one, abs_one]
    by_cases h₂ : p = 2
    · subst p
      rw [selbergCorrection_prime hp, selbergCorrection_prime_sq hp]
      norm_num
    · have hp₂ : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm h₂)
      have hpR : (2 : ℝ) < p := by exact_mod_cast hp₂
      have hden : 0 < (p : ℝ) * ((p : ℝ) - 2) := mul_pos (by linarith) (sub_pos.mpr hpR)
      rw [ite_eq_right h₂, selbergCorrection_prime_odd hp hp₂, selbergCorrection_prime_sq_div hp,
        abs_of_nonneg (div_nonneg (by norm_num) hden.le), abs_div, abs_of_pos hden]
      norm_num only [abs_neg, abs_one]
      ring
  · intro k hk
    rw [selbergCorrection_prime_power_zero hp (Nat.le_of_not_gt (by simpa using hk)), abs_zero]

private theorem localCorrection_signed {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, selbergCorrection (p ^ k)) = if p = 2 then 1 / 2 else (twinFactor p)⁻¹ := by
  rw [tsum_eq_sum (s := Finset.range 3)]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      selbergCorrection_one]
    by_cases h₂ : p = 2
    · subst p
      rw [selbergCorrection_prime hp, selbergCorrection_prime_sq hp]
      norm_num
    · have hp₂ : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm h₂)
      have hpR : (2 : ℝ) < p := by exact_mod_cast hp₂
      rw [ite_eq_right h₂, selbergCorrection_prime_odd hp hp₂, selbergCorrection_prime_sq_div hp,
        twinFactor, twinDefect, ite_eq_left (show p.Prime ∧ 2 < p from ⟨hp, hp₂⟩)]
      have htwinform : 1 - 1 / ((p : ℝ) - 1) ^ 2 =
          ((p : ℝ) * ((p : ℝ) - 2)) / ((p : ℝ) - 1) ^ 2 := by
        field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]
        ring
      rw [htwinform, inv_div]
      field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith]
      ring
  · intro k hk
    exact selbergCorrection_prime_power_zero hp (Nat.le_of_not_gt (by simpa using hk))

private def absCorrectionEulerFactor (p : ℕ) : ℝ :=
  if p.Prime then ∑' k : ℕ, |selbergCorrection (p ^ k)| else 1

private theorem absCorrectionEulerFactor_ge_one (p : ℕ) : 1 ≤ absCorrectionEulerFactor p := by
  by_cases hp : p.Prime
  · rw [absCorrectionEulerFactor, ite_eq_left hp, localCorrection_abs hp]
    by_cases h₂ : p = 2
    · norm_num [h₂]
    · have hp₂ : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm h₂)
      have hpR : (2 : ℝ) < p := by exact_mod_cast hp₂
      rw [ite_eq_right h₂]
      have hden : 0 < (p : ℝ) * ((p : ℝ) - 2) := mul_pos (by linarith) (sub_pos.mpr hpR)
      linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 3) hden.le]
  · simp [absCorrectionEulerFactor, hp]

private theorem absCorrectionEulerFactor_multipliable : Multipliable absCorrectionEulerFactor := by
  have hs : Summable (fun p : ℕ => 12 / ((p : ℝ) - 1) ^ 2) := by
    have h : Summable (fun p : ℕ => 1 / ((p : ℝ) - 1) ^ 2) := by
      simpa only [Real.rpow_two, sq_abs, sub_eq_add_neg] using
        (Real.summable_one_div_nat_add_rpow (-1) 2).2 (by norm_num)
    simpa only [mul_one_div] using h.mul_left 12
  have hdev : Summable (fun p : ℕ => absCorrectionEulerFactor p - 1) := by
    apply Summable.of_nonneg_of_le (fun p => sub_nonneg.mpr (absCorrectionEulerFactor_ge_one p)) _ hs
    intro p
    by_cases hp : p.Prime
    · rw [absCorrectionEulerFactor, ite_eq_left hp, localCorrection_abs hp]
      by_cases h₂ : p = 2
      · subst p
        norm_num
      · have hp₃ : 3 ≤ p := Nat.succ_le_of_lt (lt_of_le_of_ne hp.two_le (Ne.symm h₂))
        have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp₃
        have hden : 0 < (p : ℝ) * ((p : ℝ) - 2) := mul_pos (by linarith) (by linarith)
        rw [ite_eq_right h₂, add_sub_cancel_left,
          div_le_div_iff₀ hden (pow_pos (by linarith) _)]
        nlinarith
    · rw [absCorrectionEulerFactor, ite_eq_right hp, sub_self]
      positivity
  simpa only [add_sub_cancel] using Real.multipliable_one_add_of_summable hdev

theorem selbergCorrection_summable_norm : Summable (fun d : ℕ => ‖selbergCorrection d‖) := by
  let a (d : ℕ) := ‖selbergCorrection d‖
  have ha₁ : a 1 = 1 := by simp [a]
  have hamul {m n : ℕ} (h : m.Coprime n) : a (m * n) = a m * a n := by
    simp only [a, selbergCorrection_multiplicative.map_mul_of_coprime h, norm_mul]
  refine summable_of_sum_range_le (c := ∏' p : ℕ, absCorrectionEulerFactor p)
    (fun _ => norm_nonneg _) fun z => ?_
  have hsmooth := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := a) ha₁ hamul (fun hp => by
      simpa only [a, norm_norm] using summable_norm_selbergCorrection_prime_power hp) z
  have hsind : Summable (z.smoothNumbers.indicator a) := by
    apply summable_subtype_iff_indicator.mp
    change Summable (fun n : z.smoothNumbers => a (n : ℕ))
    exact hsmooth.2.summable
  calc
    ∑ n ∈ Finset.range z, a n = ∑ n ∈ Finset.range z, z.smoothNumbers.indicator a n := by
      apply Finset.sum_congr rfl
      intro n hn
      by_cases hn₀ : n = 0
      · subst n
        simp [Set.indicator, a]
      · rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero hn₀)
          (Finset.mem_range.mp hn))]
    _ ≤ ∑' n : ℕ, z.smoothNumbers.indicator a n := hsind.sum_le_tsum _ (fun n _ => by
      by_cases hn : n ∈ z.smoothNumbers <;> simp [Set.indicator, hn, a])
    _ = ∑' n : z.smoothNumbers, a n := (tsum_subtype _ _).symm
    _ = ∏ p ∈ z.primesBelow, ∑' k : ℕ, a (p ^ k) := hsmooth.2.tsum_eq
    _ = ∏ p ∈ Finset.range z, absCorrectionEulerFactor p := by
      change (∏ p ∈ (Finset.range z).filter Nat.Prime, ∑' k : ℕ, a (p ^ k)) =
        ∏ p ∈ Finset.range z, if p.Prime then ∑' k : ℕ, |selbergCorrection (p ^ k)| else 1
      rw [Finset.prod_filter]
      simp only [a, Real.norm_eq_abs]
    _ ≤ _ := by
      exact ge_of_tendsto absCorrectionEulerFactor_multipliable.hasProd
        (eventually_atTop.mpr ⟨Finset.range z, fun t ht => Finset.prod_le_prod_of_subset_of_one_le₀
          ht (fun p _ => le_trans zero_le_one (absCorrectionEulerFactor_ge_one p))
            (fun p _ _ => absCorrectionEulerFactor_ge_one p)⟩)

theorem selbergCorrection_tsum_mul_twinConstant :
    (∑' d : ℕ, selbergCorrection d) * twinConstant = 1 / 2 := by
  let F := Set.mulIndicator {p : ℕ | p.Prime} (fun p => ∑' k : ℕ, selbergCorrection (p ^ k))
  have hF : HasProd F (∑' d : ℕ, selbergCorrection d) :=
    EulerProduct.eulerProduct_hasProd_mulIndicator selbergCorrection_one
      (fun h => selbergCorrection_multiplicative.map_mul_of_coprime h)
      selbergCorrection_summable_norm (by simp)
  have ht := hF.tendsto_prod_nat.mul twinFactor_multipliable.hasProd.tendsto_prod_nat
  have hlocal (p : ℕ) : F p * twinFactor p = if p = 2 then 1 / 2 else 1 := by
    by_cases hp : p.Prime
    · dsimp only [F]
      rw [Set.mulIndicator_of_mem (show p ∈ {q : ℕ | q.Prime} from hp), localCorrection_signed hp]
      by_cases h₂ : p = 2
      · subst p
        norm_num [twinFactor, twinDefect]
      · simp only [h₂, ite_false, inv_mul_cancel₀ (twinFactor_pos p).ne']
    · have h₂ : p ≠ 2 := fun h => hp (h ▸ Nat.prime_two)
      simp [F, hp, h₂, twinFactor, twinDefect]
  apply tendsto_nhds_unique ht
  apply (tendsto_congr' _).mpr tendsto_const_nhds
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with z hz
  rw [← Finset.prod_mul_distrib]
  simp_rw [hlocal]
  rw [Finset.prod_eq_single 2]
  · simp
  · intro p _ hp
    simp [hp]
  · intro h
    exact (h (Finset.mem_range.mpr hz)).elim

theorem twinConstant_ne_zero : twinConstant ≠ 0 := by
  intro h
  have he := selbergCorrection_tsum_mul_twinConstant
  rw [h, mul_zero] at he
  norm_num at he

theorem twinConstant_pos : 0 < twinConstant := by
  apply lt_of_le_of_ne _ twinConstant_ne_zero.symm
  exact ge_of_tendsto twinFactor_multipliable.hasProd
    (Eventually.of_forall fun s => Finset.prod_nonneg fun p _ => (twinFactor_pos p).le)

theorem selbergCorrection_tsum :
    (∑' d : ℕ, selbergCorrection d) = 1 / (2 * twinConstant) := by
  have h := selbergCorrection_tsum_mul_twinConstant
  rw [eq_div_iff (mul_ne_zero (by norm_num) twinConstant_ne_zero)]
  linarith only [show (∑' d : ℕ, selbergCorrection d) * (2 * twinConstant) =
    2 * ((∑' d : ℕ, selbergCorrection d) * twinConstant) by ring, h]

private theorem log_natCast_tendsto_atTop :
    Tendsto (fun R : ℕ => Real.log (R : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem harmonic_div_log_tendsto_one {d : ℕ} (hd : d ≠ 0) :
    Tendsto (fun R : ℕ => (harmonic (R / d) : ℝ) / Real.log R) atTop (nhds 1) := by
  have hlog := log_natCast_tendsto_atTop
  have hupper : Tendsto (fun R : ℕ => (1 : ℝ) + (Real.log R)⁻¹) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hlog.inv_tendsto_atTop
  have hlower : Tendsto (fun R : ℕ => (1 : ℝ) - Real.log d * (Real.log R)⁻¹) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_nhds.mul hlog.inv_tendsto_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with R hR
    have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
    have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
    have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
    have hlo := log_le_harmonic_floor ((R : ℝ) / d) (div_nonneg hRpos.le hdpos.le)
    rw [Nat.floor_div_eq_div, Real.log_div hRpos.ne' hdpos.ne'] at hlo
    calc
      _ = (Real.log R - Real.log d) / Real.log R := by
        rw [sub_div, div_self hlogR.ne', div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right hlo hlogR.le
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with R hR
    have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
    have hquot : Real.log ((R / d : ℕ) : ℝ) ≤ Real.log (R : ℝ) := by
      by_cases hdiv : R / d = 0
      · simpa [hdiv] using hlogR.le
      · apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hdiv)
        exact_mod_cast Nat.div_le_self R d
    calc
      _ ≤ (1 + Real.log (R : ℝ)) / Real.log R :=
        div_le_div_of_nonneg_right ((harmonic_le_one_add_log _).trans (add_le_add_right hquot 1)) hlogR.le
      _ = _ := by rw [add_div, div_self hlogR.ne', one_div, add_comm]

private theorem harmonic_div_log_bound {R : ℕ} (hR : 1 ≤ Real.log (R : ℝ)) (d : ℕ) :
    ‖(harmonic (R / d) : ℝ) / Real.log R‖ ≤ 2 := by
  have hlogR : 0 < Real.log (R : ℝ) := zero_lt_one.trans_le hR
  have hnonneg : 0 ≤ (harmonic (R / d) : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    positivity
  have hquot : Real.log ((R / d : ℕ) : ℝ) ≤ Real.log (R : ℝ) := by
    by_cases hdiv : R / d = 0
    · simpa [hdiv] using hlogR.le
    · apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hdiv)
      exact_mod_cast Nat.div_le_self R d
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnonneg hlogR.le), div_le_iff₀ hlogR]
  linarith [(harmonic_le_one_add_log (R / d)).trans (add_le_add_right hquot 1)]

theorem selbergDenominator_tendsto :
    Tendsto (fun R : ℕ => selbergDenominator R / Real.log R) atTop
      (nhds (1 / (2 * twinConstant))) := by
  let F (R d : ℕ) := selbergCorrection d * ((harmonic (R / d) : ℝ) / Real.log R)
  have hf (d : ℕ) : Tendsto (F · d) atTop (nhds (selbergCorrection d)) := by
    by_cases hd : d = 0
    · subst d
      simp [F]
    · simpa only [F, mul_one] using tendsto_const_nhds.mul (harmonic_div_log_tendsto_one hd)
  have hbd : ∀ᶠ R : ℕ in atTop, ∀ d, ‖F R d‖ ≤ ‖selbergCorrection d‖ * 2 := by
    filter_upwards [log_natCast_tendsto_atTop.eventually_ge_atTop 1] with R hR d
    simpa only [F, norm_mul] using
      mul_le_mul_of_nonneg_left (harmonic_div_log_bound hR d) (norm_nonneg (selbergCorrection d))
  have h := tendsto_tsum_of_dominated_convergence (selbergCorrection_summable_norm.mul_right 2) hf hbd
  rw [selbergCorrection_tsum] at h
  refine h.congr' (Eventually.of_forall fun R => ?_)
  change (∑' d : ℕ, F R d) = selbergDenominator R / Real.log R
  rw [tsum_eq_sum (s := Finset.Icc 1 R), selbergDenominator_harmonic, Finset.sum_div]
  · apply Finset.sum_congr rfl
    intro d _
    exact (mul_div_assoc _ _ _).symm
  · intro d hd
    by_cases hd₀ : d = 0
    · simp [F, hd₀]
    · have hRd : R < d := by
        rw [Finset.mem_Icc] at hd
        omega
      simp [F, Nat.div_eq_of_lt hRd]

theorem selbergDenominator_reciprocal_tendsto :
    Tendsto (fun R : ℕ => Real.log R / selbergDenominator R) atTop
      (nhds (2 * twinConstant)) := by
  have h₀ : 1 / (2 * twinConstant) ≠ 0 := one_div_ne_zero (mul_ne_zero (by norm_num) twinConstant_ne_zero)
  simpa only [inv_div, div_one] using selbergDenominator_tendsto.inv₀ h₀

end Dyadic2k.P3star
end

section
/-! Uniform residue-class errors for the verified optimal Selberg sieve. -/

open scoped BigOperators

namespace Dyadic2k.P3star

open OAI.Problem337.SelbergOptimal OAI.Problem337.SelbergError
open OAI.Problem337.PrimePairSieve

noncomputable def shiftedPrimeDensity : ArithmeticFunction ℝ :=
  ⟨fun d => 1 / (d.totient : ℝ), by simp⟩

theorem shiftedPrimeDensity_multiplicative : shiftedPrimeDensity.IsMultiplicative := by
  refine ⟨by simp [shiftedPrimeDensity], ?_⟩
  intro m n hmn
  simp [shiftedPrimeDensity, Nat.totient_mul hmn, one_div, mul_comm]

theorem shiftedPrimeDensity_at_prime {p : ℕ} (hp : p.Prime) :
    shiftedPrimeDensity p = 1 / ((p : ℝ) - 1) := by
  simp [shiftedPrimeDensity, Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le]

noncomputable def shiftedPrimeImageSieve (A : Finset ℕ) (f : ℕ → ℕ) (P : ℕ) (hP : Squarefree P)
    (hPodd : ¬ 2 ∣ P) : BoundingSieve :=
  imageSieve A f P hP shiftedPrimeDensity shiftedPrimeDensity_multiplicative
    (fun p hp _ => by
      rw [shiftedPrimeDensity_at_prime hp]
      have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      positivity)
    (fun p hp hpP => by
      rw [shiftedPrimeDensity_at_prime hp]
      have hpNat : 2 < p := lt_of_le_of_ne hp.two_le fun he => hPodd (he ▸ hpP)
      have hpR : (2 : ℝ) < p := by exact_mod_cast hpNat
      exact (div_lt_one (by linarith)).mpr (by linarith))

noncomputable def shiftedPrimeSieve (A : Finset ℕ) (P : ℕ) (hP : Squarefree P)
    (hPodd : ¬ 2 ∣ P) : BoundingSieve := shiftedPrimeImageSieve A id P hP hPodd

theorem shiftedPrimeSieve_selbergTerms (A : Finset ℕ) {P d : ℕ} (hP : Squarefree P)
    (hPodd : ¬ 2 ∣ P) (hd : d ∣ P) :
    (shiftedPrimeSieve A P hP hPodd).selbergTerms d =
      ∏ p ∈ d.primeFactors, 1 / ((p : ℝ) - 2) := by
  let s := shiftedPrimeSieve A P hP hPodd
  have hdp : d ∣ s.prodPrimes := hd
  change s.selbergTerms d = _
  rw [s.selbergTerms_apply, ← s.prod_primeFactors_nu hdp, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp₂ : 2 < p := lt_of_le_of_ne hpprime.two_le (fun he =>
    hPodd (he ▸ (Nat.dvd_of_mem_primeFactors hp).trans hd))
  have hpR : (2 : ℝ) < p := by exact_mod_cast hp₂
  change shiftedPrimeDensity p * (1 - shiftedPrimeDensity p)⁻¹ = _
  rw [shiftedPrimeDensity_at_prime hpprime]
  have h₁ : (p : ℝ) - 1 ≠ 0 := by linarith
  have h₂ : (p : ℝ) - 2 ≠ 0 := by linarith
  have hdiff : 1 - 1 / ((p : ℝ) - 1) = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
    field_simp
    ring
  rw [hdiff, inv_div]
  field_simp

theorem shiftedPrimeSieve_normalizer (A : Finset ℕ) {P : ℕ} (hP : Squarefree P)
    (hPodd : ¬ 2 ∣ P) (R : ℕ) :
    normalizer (shiftedPrimeSieve A P hP hPodd) R =
      ∑ d ∈ P.divisors.filter (fun d => d ≤ R),
        ∏ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) - 2) := by
  unfold normalizer
  change (∑ d ∈ P.divisors, if d ≤ R then
    (shiftedPrimeSieve A P hP hPodd).selbergTerms d else 0) = _
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  rw [shiftedPrimeSieve_selbergTerms A hP hPodd (Nat.dvd_of_mem_divisors hd)]

private theorem abs_optimalWeight_le_one (s : BoundingSieve) {R d : ℕ}
    (hR : 1 ≤ R) (hd : d ∣ s.prodPrimes) : |optimalWeight s R d| ≤ 1 := by
  rw [optimalWeight_formula s R d hd]
  convert abs_normalized_complement_le_one s hR hd using 1
  unfold complementNormalizer
  congr 1
  ring

noncomputable def totientLcmBudget (R : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R, ((Nat.lcm a b).totient : ℝ)⁻¹

/-- Keep the loss of nonunit tuples apart from the uniform distribution error. -/
theorem siftedSum_le_main_add_distribution_error (s : BoundingSieve) {R : ℕ}
    (hR : 1 ≤ R) {E F : ℝ} (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hrem : ∀ d : ℕ, d ∣ s.prodPrimes → d ≤ R ^ 2 →
      |s.rem d| ≤ E + F * (d.totient : ℝ)⁻¹) :
    s.siftedSum ≤ s.totalMass / normalizer s R +
      ((R : ℝ) ^ 2 * E + F * totientLcmBudget R) := by
  let A := s.prodPrimes.divisors
  let B := A.filter (fun d => d ≤ R)
  have hbsub : B ⊆ Finset.Icc 1 R := by
    intro b hb
    obtain ⟨hbA, hbR⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hbA, hbR⟩
  have hb : (B.card : ℝ) ≤ R := by
    have hc := Finset.card_le_card hbsub
    exact_mod_cast (show B.card ≤ R by simpa using hc)
  let f (a b : ℕ) : ℝ := E + F * ((Nat.lcm a b).totient : ℝ)⁻¹
  have hpoint (a : ℕ) (ha : a ∈ A) (b : ℕ) (hba : b ∈ A) :
      |optimalWeight s R a| * |optimalWeight s R b| * |s.rem (Nat.lcm a b)| ≤
        if a ≤ R ∧ b ≤ R then f a b else 0 := by
    by_cases haR : a ≤ R
    · by_cases hbR : b ≤ R
      · rw [ite_eq_left ⟨haR, hbR⟩]
        have had := Nat.dvd_of_mem_divisors ha
        have hbd := Nat.dvd_of_mem_divisors hba
        have hdl := Nat.lcm_dvd had hbd
        have hdlR : Nat.lcm a b ≤ R ^ 2 := by
          rw [pow_two]
          exact (Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_mem_divisors ha)
            (Nat.pos_of_mem_divisors hba)) (Nat.lcm_dvd_mul a b)).trans
              (Nat.mul_le_mul haR hbR)
        have hw : |optimalWeight s R a| * |optimalWeight s R b| ≤ 1 := by
          simpa only [one_mul] using mul_le_mul
            (abs_optimalWeight_le_one s hR had) (abs_optimalWeight_le_one s hR hbd)
            (abs_nonneg _) zero_le_one
        exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans (hrem _ hdl hdlR)
      · simp [hbR, optimalWeight_eq_zero_of_lt s (lt_of_not_ge hbR)]
    · simp [haR, optimalWeight_eq_zero_of_lt s (lt_of_not_ge haR)]
  have hcard : (B.card : ℝ) ^ 2 * E ≤ (R : ℝ) ^ 2 * E :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hb _) hE
  have htotient : (∑ a ∈ B, ∑ b ∈ B, ((Nat.lcm a b).totient : ℝ)⁻¹) ≤
      totientLcmBudget R := by
    calc
      _ ≤ ∑ a ∈ B, ∑ b ∈ Finset.Icc 1 R, ((Nat.lcm a b).totient : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro a _
        exact Finset.sum_le_sum_of_subset_of_nonneg hbsub (fun _ _ _ => by positivity)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hbsub (fun _ _ _ => by positivity)
  have hweight : s.errSum (BoundingSieve.lambdaSquared (optimalWeight s R)) ≤
      (R : ℝ) ^ 2 * E + F * totientLcmBudget R := by
    calc
      _ ≤ ∑ a ∈ A, ∑ b ∈ A,
            |optimalWeight s R a| * |optimalWeight s R b| * |s.rem (Nat.lcm a b)| :=
        errSum_lambdaSquared_le s _
      _ ≤ ∑ a ∈ A, ∑ b ∈ A, if a ≤ R ∧ b ≤ R then f a b else 0 :=
        Finset.sum_le_sum (fun a ha => Finset.sum_le_sum (hpoint a ha))
      _ = ∑ a ∈ B, ∑ b ∈ B, f a b := by
        simp only [B, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro a _
        by_cases haR : a ≤ R <;> simp [haR]
      _ = (B.card : ℝ) ^ 2 * E +
          F * ∑ a ∈ B, ∑ b ∈ B, ((Nat.lcm a b).totient : ℝ)⁻¹ := by
        simp only [f, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ _ := add_le_add hcard (mul_le_mul_of_nonneg_left htotient hF)
  exact (siftedSum_le s hR).trans (add_le_add le_rfl hweight)

theorem siftedSum_le_main_add_uniform_error (s : BoundingSieve) {R : ℕ}
    (hR : 1 ≤ R) {E : ℝ} (hE : 0 ≤ E)
    (hrem : ∀ d : ℕ, d ∣ s.prodPrimes → d ≤ R ^ 2 → |s.rem d| ≤ E) :
    s.siftedSum ≤ s.totalMass / normalizer s R + (R : ℝ) ^ 2 * E := by
  simpa using siftedSum_le_main_add_distribution_error s hR hE (F := 0) le_rfl
    (fun d hd hdR => by simpa using hrem d hd hdR)

end Dyadic2k.P3star
end
end

/- Proof2 -/
section
section
/-! The principal prime count on a box side under the same GRH assumption. -/

open scoped BigOperators
open Filter MeasureTheory

namespace Dyadic2k.P3star

/-- The upper side of the prime number theorem, uniform above one threshold. -/
theorem primeCounting_eventually_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (1 + ε) * (x / Real.log x) := by
  have hden : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact (div_pos (by linarith) (Real.log_pos hx)).ne'
  have h := (Asymptotics.isEquivalent_iff_tendsto_one hden).mp Nat.isEquivalent_primeCounting
  have hnear := h.eventually (eventually_lt_nhds (show (1 : ℝ) < 1 + ε by linarith))
  filter_upwards [hnear, eventually_gt_atTop (1 : ℝ)] with x hupper hx
  apply ((div_lt_iff₀ (div_pos (by linarith : 0 < x) (Real.log_pos hx))).mp hupper).le

private noncomputable def primeIndicator (n : ℕ) : ℝ := if n.Prime then 1 else 0

private theorem primeIndicator_sum (n : ℕ) :
    ∑ p ∈ Finset.Icc 0 n, primeIndicator p = (Nat.primeCounting n : ℝ) := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hI : Finset.Icc 0 n = Finset.range (n + 1) := by
    ext p
    simp only [Finset.mem_Icc, Finset.mem_range, Nat.zero_le, true_and]
    omega
  rw [hI]
  simp [primeIndicator]

/-- The upper estimate for reciprocal prime mass on a real interval obtained by
Abel summation of the prime counting function. -/
theorem primeInterval_reciprocal_le {L U B : ℝ} (hL : 1 < L) (hLU : L ≤ U)
    (hpnt : ∀ x ∈ Set.Icc L U, (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ B * (x / Real.log x)) :
    (∑ p ∈ primeInterval ⌊L⌋₊ ⌊U⌋₊, (p : ℝ)⁻¹) ≤
      B * ((Real.log U)⁻¹ + (Real.log (Real.log U) - Real.log (Real.log L))) := by
  let F (x : ℝ) := x⁻¹
  let P (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊
  have xpos {x : ℝ} (hx : x ∈ Set.Icc L U) : 0 < x := by linarith [hx.1]
  have logpos {x : ℝ} (hx : x ∈ Set.Icc L U) : 0 < Real.log x := Real.log_pos (hL.trans_le hx.1)
  have hderiv (x : ℝ) (hx : x ∈ Set.Icc L U) : HasDerivAt F (-(x ^ 2)⁻¹) x :=
    hasDerivAt_inv (xpos hx).ne'
  have hcont : ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹) (Set.Icc L U) :=
    (continuousOn_id.pow 2).inv₀ fun _ hx => pow_ne_zero _ (xpos hx).ne'
  have hint : IntegrableOn (deriv F) (Set.Icc L U) := by
    refine (hcont.neg.integrableOn_compact isCompact_Icc).congr_fun ?_ measurableSet_Icc
    intro x hx
    exact (hderiv x hx).deriv.symm
  have hsum := sum_mul_eq_sub_sub_integral_mul (f := F) primeIndicator
    (by linarith : 0 ≤ L) hLU (fun x hx => (hderiv x hx).differentiableAt) hint
  simp only [primeIndicator_sum] at hsum
  have hsum' : (∑ p ∈ primeInterval ⌊L⌋₊ ⌊U⌋₊, (p : ℝ)⁻¹) =
      U⁻¹ * P U - L⁻¹ * P L + ∫ t in L..U, (t ^ 2)⁻¹ * P t := by
    have hleft : (∑ k ∈ Finset.Ioc ⌊L⌋₊ ⌊U⌋₊, F k * primeIndicator k) =
        ∑ p ∈ primeInterval ⌊L⌋₊ ⌊U⌋₊, (p : ℝ)⁻¹ := by
      simp [F, primeIndicator, primeInterval, Finset.sum_filter, mul_ite]
    have hright : (∫ t in Set.Ioc L U, deriv F t * P t) =
        -(∫ t in L..U, (t ^ 2)⁻¹ * P t) := by
      rw [intervalIntegral.integral_of_le hLU, ← integral_neg]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      change deriv F x * P x = -((x ^ 2)⁻¹ * P x)
      rw [(hderiv x (Set.Ioc_subset_Icc_self hx)).deriv, neg_mul]
    rw [hleft] at hsum
    change _ = U⁻¹ * P U - L⁻¹ * P L - (∫ t in Set.Ioc L U, deriv F t * P t) at hsum
    rw [hright, sub_neg_eq_add] at hsum
    exact hsum
  have hfun : IntervalIntegrable (fun t => (t ^ 2)⁻¹ * P t) volume L U := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hLU).mpr
    simpa only [primeIndicator_sum] using (integrableOn_mul_sum_Icc (m := 0) primeIndicator
      (by linarith : 0 ≤ L) (hcont.integrableOn_compact isCompact_Icc)).mono_set Set.Ioc_subset_Icc_self
  have hbase : ContinuousOn (fun x : ℝ => (x * Real.log x)⁻¹) (Set.Icc L U) := by
    have hlog : ContinuousOn Real.log (Set.Icc L U) := fun x hx =>
      (Real.continuousAt_log (xpos hx).ne').continuousWithinAt
    exact (continuousOn_id.mul hlog).inv₀ fun _ hx => (mul_pos (xpos hx) (logpos hx)).ne'
  have hbase' : IntervalIntegrable (fun x : ℝ => (x * Real.log x)⁻¹) volume L U :=
    hbase.intervalIntegrable_of_Icc hLU
  have hi : (∫ x in L..U, (x ^ 2)⁻¹ * P x) ≤ B * (Real.log (Real.log U) - Real.log (Real.log L)) := by
    calc
      _ ≤ ∫ x in L..U, B * (x * Real.log x)⁻¹ := by
        apply intervalIntegral.integral_mono_on hLU hfun (hbase'.const_mul B)
        intro x hx
        calc
          _ ≤ (x ^ 2)⁻¹ * (B * (x / Real.log x)) :=
            mul_le_mul_of_nonneg_left (hpnt x hx) (by positivity)
          _ = _ := by field_simp [(xpos hx).ne', (logpos hx).ne']
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => ?_) hbase']
        rw [Set.uIcc_of_le hLU] at hx
        convert (Real.hasDerivAt_log (xpos hx).ne').log (logpos hx).ne' using 1
        rw [mul_inv_rev, mul_comm, div_eq_mul_inv]
  have hU : U ∈ Set.Icc L U := ⟨hLU, le_rfl⟩
  have hend : U⁻¹ * P U ≤ B * (Real.log U)⁻¹ := by
    calc
      _ ≤ U⁻¹ * (B * (U / Real.log U)) := mul_le_mul_of_nonneg_left (hpnt U hU) (inv_nonneg.mpr (xpos hU).le)
      _ = _ := by field_simp [(xpos hU).ne']
  have hstart : 0 ≤ L⁻¹ * P L := by dsimp [P]; positivity
  rw [hsum']
  linarith

end Dyadic2k.P3star
end
end

end
end
