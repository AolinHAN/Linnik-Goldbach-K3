import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SecondCore
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SelSlow
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SecondLine

/- SecondOuter -/
section

/-! Divisor losses from the three exterior variables of the second completion. -/

open Finset Filter WeakChenS1.Geo BB.Spectrum.Sel
noncomputable section
namespace BB.Second

lemma inv_vPart_le {e u : ℕ} (he : 0 < e) (hu : 0 < u) (A : ℕ) :
    (vPart e u A : ℝ)⁻¹ ≤ loss A 1 e * loss A 1 u := by
  have hv := vPart_pos he hu A
  have hgp : A.gcd (e*u) ∣ A.gcd e * A.gcd u := gcd_mul_dvd_mul_gcd A e u
  have hl := Nat.le_of_dvd
    (Nat.mul_pos (Nat.gcd_pos_of_pos_right A he) (Nat.gcd_pos_of_pos_right A hu)) hgp
  have hh : (A.gcd (e*u):ℝ) * (vPart e u A:ℝ) = (e:ℝ)*u := by
    rw [Nat.gcd_comm]
    exact_mod_cast wPart_mul e u A
  unfold loss
  rw [Nat.mul_one, div_mul_div_comm]
  calc
    _ = (A.gcd (e*u):ℝ) / ((e:ℝ)*u) := by
      rw [eq_div_iff (by positivity), ← hh]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hl) (by positivity)

lemma norm_moebius (e : ℕ) : ‖(ArithmeticFunction.moebius e:ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := e)

lemma sum_inv_vPart {A : ℕ} (hA : 0 < A) (C : ℕ) :
    (∑ e ∈ Icc 1 C, ∑ u ∈ Icc 1 C, (vPart e u A:ℝ)⁻¹) ≤
      ((A.divisors.card:ℝ) * (1 + Real.log C))^2 := by
  have hl := loss_sum (Nat.mul_pos hA Nat.one_pos) C
  rw [Nat.mul_one] at hl
  apply le_trans (b := (∑ e ∈ Icc 1 C, loss A 1 e)^2)
  · rw [sq, sum_mul]
    refine sum_le_sum fun e he => ?_
    rw [mul_sum]
    exact sum_le_sum fun u hu => inv_vPart_le (mem_Icc.mp he).1 (mem_Icc.mp hu).1 A
  · exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by unfold loss; positivity) hl _

lemma outer_raw {A a C : ℕ} (hA : 0 < A) {R : ℝ} (hR : 0 ≤ R)
    (X : ℕ → ℕ → ℕ → ℂ)
    (hX : ∀ e ∈ Icc 1 C, ∀ u ∈ Icc 1 C, ∀ J ∈ a.divisors,
      ‖X e u J‖ ≤ R / (vPart e u A : ℝ)) :
    ‖∑ e ∈ Icc 1 C, ∑ u ∈ Icc 1 C,
      (ArithmeticFunction.moebius e:ℂ) * ∑ J ∈ a.divisors, X e u J‖ ≤
      (a.divisors.card:ℝ) * ((A.divisors.card:ℝ) * (1 + Real.log C))^2 * R := by
  apply le_trans (b := (a.divisors.card:ℝ) *
    (∑ e ∈ Icc 1 C, ∑ u ∈ Icc 1 C, (vPart e u A:ℝ)⁻¹) * R)
  · simp only [mul_sum, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun e he =>
      (norm_sum_le _ _).trans (sum_le_sum fun u hu => ?_))
    rw [← mul_sum,norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_moebius e)).trans ?_
    refine (norm_sum_le _ _).trans ((sum_le_sum (hX e he u hu)).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul,div_eq_mul_inv]
    ring
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sum_inv_vPart hA C) (by positivity)) hR

theorem outer_bound (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in Filter.atTop, ∀ {A a Cmax : ℕ}, 0 < A → A ≤ H →
      0 < a → a ≤ H → Cmax ≤ H^10 →
      ∀ {R : ℝ}, 0 ≤ R → ∀ X : ℕ → ℕ → ℕ → ℂ,
      (∀ e ∈ Icc 1 Cmax, ∀ u ∈ Icc 1 Cmax, ∀ J ∈ a.divisors,
        ‖X e u J‖ ≤ R / (vPart e u A : ℝ)) →
      ‖∑ e ∈ Icc 1 Cmax, ∑ u ∈ Icc 1 Cmax,
        (ArithmeticFunction.moebius e:ℂ) * ∑ J ∈ a.divisors, X e u J‖ ≤
          (H:ℝ)^δ * R := by
  filter_upwards [budget_eventually (2*δ) (by positivity)] with
    H h A a C hA hAH _ha haH hC R hR X hX
  apply (outer_raw hA hR X hX).trans
  apply mul_le_mul_of_nonneg_right _ hR
  let Q : ℝ := (H:ℝ)^(2*δ/10:ℝ)
  have hQ : 0 ≤ Q := le_trans (by norm_num) h.const
  have hH : H ≤ 4*(H^10)^2 := by
    have he : H ≤ H^10 := Nat.le_self_pow (by decide) H
    exact he.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (by omega))
  have hl : 1 + Real.log (C:ℝ) ≤ Q := by
    by_cases hc : C = 0
    · rw [hc, Nat.cast_zero, Real.log_zero]
      exact le_trans (by norm_num) h.const
    apply le_trans _ h.log
    have hp : 0 < (C:ℝ) := by positivity
    gcongr
    omega
  calc
    _ ≤ Q * (Q * Q)^2 := by
      have h1 := h.tau a (haH.trans hH)
      have h2 := h.tau A (hAH.trans hH)
      have h3 : 0 ≤ 1 + Real.log (C:ℝ) := by
        linarith [Real.log_natCast_nonneg C]
      gcongr
    _ = Q^5 := by ring
    _ = _ := by
      unfold Q
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
      push_cast
      congr 1
      ring

end BB.Second
end

end

/- SecondBranch -/
section

/-! Conditional reduction to individual arithmetic blocks. -/

open Finset Filter
noncomputable section
namespace BB.Second

def branch (γ a b C L e u J : ℕ) (k : ℤ) (W : ℕ → ℤ → ℤ → ℂ) : ℂ :=
  let r := a / J
  let s := γ*b*J
  ∑ j ∈ Icc (-(↑((a+b)*L:ℕ):ℤ)) ↑((a+b)*L:ℕ) with Nat.Coprime r j.natAbs,
    ∑ y ∈ nz L with Nat.Coprime r (s*y.natAbs),
      line r s b e C j y k (moved W r s b e u J j y k)

lemma after_eq (γ a b C L e u : ℕ) (k : ℤ) (W : ℕ → ℤ → ℤ → ℂ) :
    after γ a b C L e u k W = ∑ J ∈ a.divisors, branch γ a b C L e u J k W := by
  unfold after branch
  refine sum_congr rfl fun J _ => ?_
  dsimp only
  rw [sum_filter]
  refine sum_congr rfl fun j _ => ?_
  split
  · next h =>
    let I : Finset ℤ := Icc (-(L:ℤ)) L
    have hI : nz L = I.filter (fun y => y ≠ 0) := by
      ext y
      simp only [nz, mem_erase, I, mem_filter, and_comm]
    rw [hI,filter_filter,sum_filter]
    simp only [I,and_iff_right h]
  · next h =>
    refine sum_eq_zero fun y _ => ?_
    exact ite_eq_right fun h' => h h'.2.1

def charge (γ a b C L A F M e u J : ℕ) (σ : ℤ)
    (W : ℕ → ℤ → ℕ → ℤ → ℤ → ℂ) : ℂ :=
  (u:ℂ) * ∑ f ∈ Icc 1 (F / vPart e u A), ∑ m ∈ nz (M / u),
    branch γ a b C L e u J (σ * (↑(A / wPart e u A:ℕ):ℤ) * f * m)
      (W (vPart e u A*f) ((u:ℤ)*m))

lemma charge_eq (γ a b C L A F M e u : ℕ) (σ : ℤ)
    (W : ℕ → ℤ → ℕ → ℤ → ℤ → ℂ) :
    (∑ J ∈ a.divisors, charge γ a b C L A F M e u J σ W) =
    (u:ℂ) * ∑ f ∈ Icc 1 (F / vPart e u A), ∑ m ∈ nz (M / u),
      after γ a b C L e u (σ * (↑(A / wPart e u A:ℕ):ℤ) * f * m)
        (W (vPart e u A*f) ((u:ℤ)*m)) := by
  unfold charge
  rw [← mul_sum, exchange3]
  simp_rw [after_eq]

lemma charge_zero (γ a b C L A F M e u J : ℕ) (σ : ℤ)
    (W : ℕ → ℤ → ℕ → ℤ → ℤ → ℂ) (h : F < vPart e u A ∨ M < u) :
    charge γ a b C L A F M e u J σ W = 0 := by
  rcases h with h|h
  · simp [charge, Nat.div_eq_of_lt h]
  · have hz : nz 0 = ∅ := by ext m; simp [mem_nz]
    simp [charge, Nat.div_eq_of_lt h, hz]

theorem before_bound (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ {γ a b C L A F M : ℕ} {σ : ℤ} {R : ℝ},
      0 < γ → 0 < a → 0 < b → 0 < A → |σ| = 1 →
      Nat.Coprime a b → Nat.Coprime a γ → Squarefree a →
      A ≤ H → a ≤ H → C ≤ H^10 → 0 ≤ R →
      ∀ W : ℕ → ℤ → ℕ → ℤ → ℤ → ℂ,
      (∀ f ∈ Icc 1 F, ∀ m ∈ nz M, ∀ c Y Z, W f m c Y Z ≠ 0 →
        c ≤ C ∧ Y ≠ 0 ∧ Y.natAbs ≤ L ∧ Z.natAbs ≤ L) →
      (∀ e ∈ Icc 1 C, ∀ u ∈ Icc 1 C, Nat.Coprime (e*u) (γ*a*b) →
        vPart e u A ≤ F → u ≤ M → ∀ J ∈ a.divisors,
        ‖charge γ a b C L A F M e u J σ W‖ ≤ R / (vPart e u A:ℝ)) →
      ‖∑ f ∈ Icc 1 F, ∑ m ∈ nz M, before γ a b C L (σ*A*f) m (W f m)‖ ≤
        (H:ℝ)^δ * R := by
  filter_upwards [outer_bound δ hδ] with H hp
  intro γ a b C L A F M σ R hg ha hb hA hσ hab hag hsq hAH haH hC hR W hW hX
  let X (e u J : ℕ) := if Nat.Coprime (e*u) (γ*a*b) then
    charge γ a b C L A F M e u J σ W else 0
  have hx : ∀ e ∈ Icc 1 C, ∀ u ∈ Icc 1 C, ∀ J ∈ a.divisors,
      ‖X e u J‖ ≤ R / (vPart e u A:ℝ) := by
    intro e he u hu J hJ
    unfold X
    split
    · next hc =>
      by_cases h : vPart e u A ≤ F ∧ u ≤ M
      · exact hX e he u hu hc h.1 h.2 J hJ
      · rw [charge_zero _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega), norm_zero]
        positivity
    · rw [norm_zero]
      positivity
  rw [transform hg ha hb hA hσ hab hag hsq W hW]
  apply le_trans _ (hp hA hAH ha haH hC hR X hx)
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun e _ => sum_congr rfl fun u _ => ?_
  simp only [X, sum_ite_irrel, sum_const_zero, charge_eq, mul_ite, mul_zero, mul_assoc]

end BB.Second
end

end
