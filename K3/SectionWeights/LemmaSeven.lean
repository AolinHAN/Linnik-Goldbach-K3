import K3.SectionWeights.Exceptions
import K3.SectionWeights.Sieve

/-! # Lemma 7 for every admissible step weight

The class label in a shift product is the residue of the smaller index.
Thus the second orientation corresponds to a negative shift of the
argument carrying a_Φ. The two coprimality conditions imply evenness
of the shift since Q is even. -/

noncomputable section
open Filter Finset
open scoped Classical
namespace K3.SectionWeight

theorem class_upper (grh : Goldbach.GRH) (P : Profile) {Q i : ℕ}
    (hp : 0 < Q) (hi : i < 104) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ℕ, a.Coprime Q →
      (Q.totient:ℝ)*classSum 0 N Q a (weight P i N) ≤ (mean P i + ε)*N := by
  have hQ : (0:ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hp
  have h0 := ap_mass_upper hp (progression grh hi P)
    (upper (progression_of_grh grh) hi P) (half_pos he)
  filter_upwards [h0,ceiling hi P,square_le hi P,
    exceptional_small hi (show 0 < ε/2/Q.totient by positivity)] with N hv ht hd hu
  intro a ha
  have hs := mul_le_mul_of_nonneg_left (exception_mass ht Q a) hQ.le
  have hh := mul_le_mul_of_nonneg_left hu hQ.le
  rw [← mul_assoc,mul_div_cancel₀ _ hQ.ne'] at hh
  have hm : (Q.totient:ℝ) * classSum 0 N Q a (squarePart (weight P i N)) ≤
      (mean P i + ε/2)*N :=
    (mul_le_mul_of_nonneg_left (sum_le_sum fun n _ => hd n) hQ.le).trans (hv a ha)
  linarith only [hh,hs,hm]

theorem shifted_upper (grh : Goldbach.GRH) (P : Profile) {b i l : ℕ}
    (hb : 2 ≤ b) (hi : i < 104) (hl : l < 104) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
    FixedPairUpper N (2*primorialOdd b) (weight P i N) (sifted N l)
        (U l * mean P i + ε) ∧
    FixedPairUpper N (2*primorialOdd b) (sifted N l) (weight P i N)
        (U l * mean P i + ε) := by
  let Q := 2*primorialOdd b
  filter_upwards [both_shifts grh P hb hi hl (half_pos he),ceiling hi P,
    square_le hi P,relative_small hb hi he] with N hv ht hd hu
  constructor
  · intro a r hr
    have hh : shiftProduct N Q a r (squarePart (weight P i N)) (sifted N l) ≤
        shiftProduct N Q a r (ordered P i N) (sifted N l) := by
      unfold shiftProduct classSum
      exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (hd n) (sift_nonneg _ _ _)
    apply (exception_first ht Q a r l).trans
    exact (add_le_add (hh.trans (hv.1 a r hr)) (hu r hr.pos)).trans_eq (by ring)
  · intro a r hr
    have hh : shiftProduct N Q a r (sifted N l) (squarePart (weight P i N)) ≤
        shiftProduct N Q a r (sifted N l) (ordered P i N) := by
      unfold shiftProduct classSum
      exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hd (n+r)) (sift_nonneg _ _ _)
    apply (exception_second ht Q a r l).trans
    exact (add_le_add (hh.trans (hv.2 a r hr)) (hu r hr.pos)).trans_eq (by ring)

theorem parity {N q a h : ℕ} (hp : 0 < h) (hs : (h:ℝ) ≤ (N:ℝ)/(Real.log N)^20)
    (ha : a.Coprime (2*q)) (ha' : (a+h).Coprime (2*q)) : PairRange N (2*q) a h :=
  ⟨hp,(Nat.odd_add.mp (Nat.coprime_two_right.mp (Nat.coprime_mul_iff_right.mp ha').1)).mp
    (Nat.coprime_two_right.mp (Nat.coprime_mul_iff_right.mp ha).1),hs,ha,ha'⟩

/-- (7.4) and (7.5). All 104 possible second cutoffs are allowed, including
the two cases l = i and l = 31 of the paper. -/
theorem lemma_seven (grh : Goldbach.GRH) (P : Profile) {b i l : ℕ}
    (hb : 2 ≤ b) (hi : i < 104) (hl : l < 104) :
    let Q := 2*primorialOdd b
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (∀ a : ℕ, a.Coprime Q →
        (Q.totient:ℝ)*classSum 0 N Q a (weight P i N) ≤ (mean P i + ε)*N) ∧
      FixedPairUpper N Q (weight P i N) (sifted N l) (U l * mean P i + ε) ∧
      FixedPairUpper N Q (sifted N l) (weight P i N) (U l * mean P i + ε) := by
  intro Q ε he
  have hp : 0 < Q := Nat.mul_pos (by decide) (primorialOdd_pos _)
  exact (class_upper grh P hp hi he).and (shifted_upper grh P hb hi hl he)

end K3.SectionWeight
end
