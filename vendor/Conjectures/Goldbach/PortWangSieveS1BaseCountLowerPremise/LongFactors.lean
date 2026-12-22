import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part015
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part017
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part019
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/LongMomentBase.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-! Long-range second moment costs. The square decomposition is adapted from
logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 013–015 (Apache-2.0). -/

noncomputable section
namespace FIGold
open Finset Goldbach.Dyadic2k.HighModulus

def longFactor (H : ℕ) : ℝ :=
  (10:ℝ)^8 * (r3Tau (H^10):ℝ)^8 * (1 + Real.log H)^3

def longCost (H N R e F B : ℕ) : ℝ :=
  longFactor H * ((F:ℝ)*B*R^2*N^2/e + (F:ℝ)*B^2*R^5*N*Real.sqrt N)

end FIGold

end
end

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/LongMomentPiece.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-! The diagonal and the cost of splitting the moduli into classes with cross
coprimality. We use the diagonal count and partition from logtrusoul's
Dyadic2kLitHighModulusGhClosure, Parts 013–015 (Apache-2.0). -/

noncomputable section
namespace FIGold.LongSquared
open Finset Goldbach.Dyadic2k.HighModulus

def rawFactor (H : ℕ) : ℝ :=
  100000 * (r3Tau (H^10):ℝ)^6 * (1 + Real.log H)

theorem log_nonneg {H : ℕ} (hH : 16 ≤ H) : 0 ≤ Real.log H :=
  Real.log_nonneg (by exact_mod_cast (show 1 ≤ H by omega))

theorem pow_bound {H N R : ℕ} (hH : 16 ≤ H) (hNH : N ≤ H) (hRH : R ≤ H) :
    16*N*R^2 ≤ H^10 := by
  calc
    _ ≤ H*H*H^2 := Nat.mul_le_mul (Nat.mul_le_mul hH hNH) (Nat.pow_le_pow_left hRH 2)
    _ = H^4 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

private theorem tau_mono {X Y : ℕ} (h : X ≤ Y) : r3Tau X ≤ r3Tau Y := by
  refine Finset.sup_le fun n hn => ?_
  exact r3Tau_bound (mem_Icc.mp hn).1 ((mem_Icc.mp hn).2.trans h)

private theorem tau_one {H : ℕ} (hH : 16 ≤ H) : 1 ≤ (r3Tau (H^10) : ℝ) := by
  have h : 1 ≤ r3Tau (H^10) := by
    simpa using r3Tau_bound (n := 1) one_pos (Nat.one_le_pow 10 H (by omega))
  exact_mod_cast h

private theorem pair_count {N e : ℕ} (he : 0 < e) (heN : e ≤ N) :
    (((4*N+1)*(3*N/e+1) : ℕ) : ℝ) ≤ 20 * (N:ℝ)^2 / e := by
  have hu : (3*N/e+1)*e ≤ 4*N := by
    rw [Nat.add_mul, Nat.one_mul]
    have := Nat.div_mul_le_self (3*N) e
    omega
  have h : (4*N+1)*(3*N/e+1)*e ≤ 20*N^2 := by
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul (show 4*N+1 ≤ 5*N by omega) hu).trans_eq (by ring)
  apply (le_div_iff₀ (by positivity : (0:ℝ) < e)).mpr
  exact_mod_cast h

theorem diag {H N R e F B : ℕ} (hH : 16 ≤ H) (hR : 0 < R) (hRH : R ≤ H)
    (he : 0 < e) (heN : e ≤ N) (hB : B ≤ H) (W : ℤ) (P : Finset (ℕ × ℕ))
    (hp : ∀ r ∈ P, r.1 ∈ Icc R (2*R) ∧ r.2 ∈ Icc R (2*R))
    (ξ : ℤ → ℕ × ℕ → ℂ)
    (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ h r‖ ≤ 1) :
    ‖r3Diag B W (Icc 1 F) (r3Congruent e (r5PhysU false N R e) (r5MS N)) P ξ
      (fun _ => 1)‖ ≤ rawFactor H * ((F:ℝ)*B*R^2*N^2/e) := by
  have hv : ∀ v ∈ r3Congruent e (r5PhysU false N R e) (r5MS N),
      v.1 ≤ 4*N ∧ v.2 ≤ 3*N ∧ v.2 ≡ v.1 [MOD e] := by
    intro v hv
    obtain ⟨hv',hcon⟩ := mem_filter.mp hv
    obtain ⟨hu,ht⟩ := mem_product.mp hv'
    exact ⟨by simpa [r5WSize] using (mem_Icc.mp (mem_filter.mp hu).1).2,
      (mem_Ioc.mp ht).2, hcon⟩
  have hτ : (r3Tau (B * (2 * R) * (2 * R)) : ℝ)^2 ≤ (r3Tau (H^10) : ℝ)^6 := by
    have h : B * (2 * R) * (2 * R) ≤ H^10 := by
      refine le_trans ?_ (pow_bound hH hB hRH)
      calc
        _ = 4*B*R^2 := by ring
        _ ≤ 16*B*R^2 := by gcongr; decide
    refine le_trans ?_ (pow_le_pow_right₀ (tau_one hH) (by decide : 2 ≤ 6))
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast tau_mono h) _
  refine (r3_diag hR hR B W (Icc 1 F) _ P (Subset.refl _) hp hv ξ (fun _ => 1)
    hξ (W := 1) zero_le_one (by simp)).trans ?_
  have hl : 1 ≤ 1 + Real.log H := le_add_of_nonneg_right (log_nonneg hH)
  calc
    _ ≤ 8 * (F : ℝ) * B * R * R * (r3Tau (H^10) : ℝ)^6 *
        (20 * (N:ℝ)^2 / e) * 1 := by
      have hc := pair_count he heN
      gcongr
    _ = 160 * (r3Tau (H^10) : ℝ)^6 * 1 * ((F:ℝ)*B*R^2*N^2/e) := by ring
    _ ≤ _ := by unfold rawFactor; gcongr; norm_num

private theorem class_bound {H c J : ℕ} (hH : 16 ≤ H) (hc : c ≤ H^10)
    (hJ : J ≤ r3Tau (H^10) * (Nat.log 2 c + 1)) :
    (J:ℝ) ≤ 20 * (r3Tau (H^10):ℝ) * (1 + Real.log H) := by
  have hpow : (2:ℝ) ^ Nat.log 2 c ≤ (H:ℝ)^10 := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.log_mono_right hc)).trans
      (Nat.pow_log_le_self 2 (pow_ne_zero _ (by omega : H ≠ 0)))
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hlog
  have htwo : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have htwo' := mul_le_mul_of_nonneg_left htwo
    (Nat.cast_nonneg (α := ℝ) (Nat.log 2 c))
  calc
    _ ≤ (r3Tau (H^10):ℝ) * (↑(Nat.log 2 c) + 1) := by exact_mod_cast hJ
    _ ≤ (r3Tau (H^10):ℝ) * (20 * (1 + Real.log H)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

private theorem class_cost {H J : ℕ} (hH : 16 ≤ H)
    (hJ : (J:ℝ) ≤ 20 * (r3Tau (H^10):ℝ) * (1 + Real.log H)) :
    (J:ℝ)^2 * rawFactor H ≤ longFactor H := by
  have hl := log_nonneg hH
  unfold rawFactor longFactor
  calc
    _ ≤ (20 * (r3Tau (H^10):ℝ) * (1 + Real.log H))^2 *
        (100000 * (r3Tau (H^10):ℝ)^6 * (1+Real.log H)) := by gcongr
    _ = 40000000 * (r3Tau (H^10):ℝ)^8 * (1+Real.log H)^3 := by ring
    _ ≤ _ := by gcongr; norm_num

/-- A bound on each class suffices for a bound with the full cost. -/
theorem combine {H N R e F B : ℕ} (hH : 16 ≤ H) (hR : 0 < R) (hRH : R ≤ H)
    (W : ℤ) (P : Finset (ℕ × ℕ))
    (hp : ∀ r ∈ P, r.1 ∈ Icc R (2*R) ∧ r.2 ∈ Icc R (2*R) ∧ r.1.Coprime r.2)
    (ξ : ℤ → ℕ × ℕ → ℂ)
    (hbound : ∀ Q ⊆ P, (∀ r ∈ Q, ∀ r' ∈ Q, (r.1*r'.1).Coprime (r.2*r'.2)) →
      r3SecondExponentialSquare B 1 W (Icc 1 F)
        (r3Congruent e (r5PhysU false N R e) (r5MS N)) Q ξ (fun _ => 1) ≤
      rawFactor H * ((F:ℝ)*B*R^2*N^2/e + (F:ℝ)*B^2*R^5*N*Real.sqrt N)) :
    r3SecondExponentialSquare B 1 W (Icc 1 F)
      (r3Congruent e (r5PhysU false N R e) (r5MS N)) P ξ
      (fun v => r5Weight N v.2) ≤ longCost H N R e F B := by
  have hX : 2 * R * (2 * R) ≤ H^10 := by
    refine le_trans ?_ (pow_bound hH (by omega : 1 ≤ H) hRH)
    calc
      _ = 4*R^2 := by ring
      _ ≤ 16*1*R^2 := by gcongr; decide
  have hcard : P.card ≤ H^10 :=
    (r3_card_P hR hR (P := P) (fun r hr => ⟨(hp r hr).1,(hp r hr).2.1⟩)).trans hX
  have hp' : ∀ p ∈ P, 0 < p.1*p.2 ∧ p.1*p.2 ≤ H^10 ∧ p.1.Coprime p.2 := by
    intro r hr
    obtain ⟨hu,hv,hcop⟩ := hp r hr
    obtain ⟨hu₁,hu₂⟩ := mem_Icc.mp hu
    obtain ⟨hv₁,hv₂⟩ := mem_Icc.mp hv
    exact ⟨Nat.mul_pos (hR.trans_le hu₁) (hR.trans_le hv₁),
      (Nat.mul_le_mul hu₂ hv₂).trans hX,hcop⟩
  let V := r3Congruent e (r5PhysU false N R e) (r5MS N)
  obtain ⟨J,hJ,C,hC,_,hx,hs⟩ := r3_square_partition hp' B 1 W (Icc 1 F) V ξ
    (fun _ => 1) (fun _ _ => zero_le_one)
  have hsub (i : Fin J) : C i ⊆ P := by
    intro p h
    rw [← hC]
    exact mem_biUnion.mpr ⟨i,mem_univ _,h⟩
  let z : ℝ := (F:ℝ)*B*R^2*N^2/e + (F:ℝ)*B^2*R^5*N*Real.sqrt N
  calc
    _ ≤ r3SecondExponentialSquare B 1 W (Icc 1 F) V P ξ (fun _ => 1) := by
      unfold r3SecondExponentialSquare
      exact sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
        mul_le_mul_of_nonneg_right (r5DispersionTest_mem_unit _).2 (sq_nonneg _)
    _ ≤ _ := hs
    _ ≤ (J:ℝ) * ∑ _i : Fin J, rawFactor H * z := by
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum fun i _ => hbound (C i) (hsub i) (hx i)) (by positivity)
    _ = ((J:ℝ)^2 * rawFactor H) * z := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (class_cost hH (class_bound hH hcard hJ)) (by unfold z; positivity)

end FIGold.LongSquared

end
end

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/LongExpand.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
# Single inverse phase on the long interval

We use the row expansion and phase merger from logtrusoul's
Dyadic2kLitHighModulusGhClosure, Part013 (Apache-2.0). The row filter
enforces coprimality with both cross factors before the inverses are
combined. The congruence between the two variables is retained.
-/

noncomputable section
namespace FIGold
open Finset Goldbach.Dyadic2k.HighModulus
open scoped ComplexConjugate

theorem long_row {N R e : ℕ} (hN : 0 < N) (H : ℤ) (ξ : ℤ → ℕ × ℕ → ℂ)
    (r : DispersionModulusRow) (h : ℤ × ℤ) (hr : 0 < r.r₂) (hr' : 0 < r.r₂') :
    r3SecondExponentialRowTerm 1 H (r3Congruent e (r5PhysU false N R e) (r5MS N)) ξ (fun _ => 1) r h =
      (ξ h.1 (r.r₁, r.r₂) * conj (ξ h.2 (r.r₁', r.r₂'))) *
        ∑ c ∈ (r5PhysU false N R e).filter
          (fun c => (r.r₁*r.r₁').Coprime (c * r.r₂.lcm r.r₂')),
          ∑ n ∈ (Ioc 0 (3*N)).filter (fun n => n ≡ c [MOD e] ∧ n.Coprime (c * r.r₂.lcm r.r₂')),
            dispersionInversePhase (c * r.r₂.lcm r.r₂')
              (H * r.f * dispersionSignedFrequency r.r₁ r.r₁' r.r₂ r.r₂' h.1 h.2)
              (n * (r.r₁*r.r₁')) := by
  unfold r3SecondExponentialRowTerm
  congr 1
  simp only [r3Congruent, r5MS, sum_filter, sum_product, one_mul, Complex.ofReal_one]
  refine sum_congr rfl fun c hc => ?_
  have hc' : 0 < c := hN.trans_le (by
    simpa only [r5WSize, Bool.false_eq_true, ite_false, mul_one] using
      (mem_Icc.mp (mem_filter.mp hc).1).1)
  have hmask (n : ℕ) : ((r.r₁ * r.r₁') * n).Coprime (c * r.r₂.lcm r.r₂') ↔
      (r.r₁ * r.r₁').Coprime (c * r.r₂.lcm r.r₂') ∧ n.Coprime (c * r.r₂.lcm r.r₂') :=
    Nat.coprime_mul_iff_left
  simp only [hmask]
  by_cases hρ : (r.r₁ * r.r₁').Coprime (c * r.r₂.lcm r.r₂')
  · rw [ite_eq_left hρ]
    refine sum_congr rfl fun n _ => ?_
    by_cases hn : n ≡ c [MOD e] ∧ n.Coprime (c * r.r₂.lcm r.r₂')
    · rw [ite_eq_left hn, ite_eq_left hn.1, ite_eq_left (And.intro hρ hn.2)]
      simp only [dispersionOriginalPhase, DispersionModulusRow.index, Nat.cast_one, mul_one]
      exact dispersionInversePhase_merge hc' hr hr' (hn.2.mul_left hρ) (H * r.f) h.1 h.2
    · rw [ite_eq_right hn]
      by_cases hnc : n ≡ c [MOD e]
      · rw [ite_eq_left hnc, ite_eq_right (fun ht => hn ⟨hnc, ht.2⟩)]
      · rw [ite_eq_right hnc]
  · simp [hρ]

end FIGold

end
end

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/LongWeil.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
# Completion in a fixed residue class

We use logtrusoul's Dyadic2kLitHighModulusGhClosure.Part017,
R5Weil (Apache-2.0). Parametrizing the residue class before completion
turns its additive offset into a translation modulo m. The new multiplier
is a unit, so the gcd in the resulting bound depends only on the original
frequency. Three consecutive intervals suffice even when the original
summation length exceeds m.
-/

noncomputable section
namespace FIGold

open Finset Goldbach.Dyadic2k.HighModulus

private theorem positive_progression {e : ℕ} (he : 0 < e) (c L : ℕ) :
    ∃ a J : ℕ, J ≤ L ∧ ∀ f : ℕ → ℂ,
      (∑ n ∈ (Ioc 0 L).filter (fun n => n ≡ c [MOD e]), f n) =
        ∑ j ∈ range J, f (a + e*j) := by
  let a := if c % e = 0 then e else c % e
  have ha : 0 < a := by unfold a; split <;> omega
  have hac : a ≡ c [MOD e] := by
    unfold a
    split
    · rename_i h
      change e % e = c % e
      rw [h, Nat.mod_self]
    · exact Nat.mod_modEq c e
  let J := if a ≤ L then (L - a) / e + 1 else 0
  have hJ : J ≤ L := by
    have := Nat.div_le_self (L - a) e
    unfold J
    split <;> omega
  have hiff (j : ℕ) : j < J ↔ a + e * j ≤ L := by
    unfold J
    split
    · rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le he, Nat.mul_comm j]
      omega
    · omega
  refine ⟨a, J, hJ, fun f => ?_⟩
  symm
  refine sum_bij (fun j _ => a + e * j) ?_ ?_ ?_ ?_
  · intro j hj
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, (hiff j).mp (mem_range.mp hj)⟩, ?_⟩
    change (a + e * j) % e = c % e
    rw [Nat.add_mul_mod_self_left]
    exact hac
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left he (Nat.add_left_cancel h)
  · intro n hn
    obtain ⟨hn', hnc⟩ := mem_filter.mp hn
    obtain ⟨hn₀, hnL⟩ := mem_Ioc.mp hn'
    have hmod : n % e = c % e := hnc
    have han : a ≤ n := by
      unfold a
      split
      · rename_i h
        exact Nat.le_of_dvd hn₀ (Nat.dvd_iff_mod_eq_zero.mpr (hmod.trans h))
      · rw [← hmod]
        exact Nat.mod_le _ _
    have hd : e ∣ n - a := (Nat.modEq_iff_dvd' han).mp (hac.trans hnc.symm)
    obtain ⟨j, hj⟩ := hd
    exact ⟨j, mem_range.mpr ((hiff j).mpr (by omega)), by omega⟩
  · intro _ _
    rfl

private theorem translated_phase {m e ρ : ℕ} [NeZero m] (hρ : ρ.Coprime m)
    (hec : e.Coprime m) (A : ℤ) (a : ℕ) :
    ∃ t : ℕ, ∀ j : ℕ,
      (if (a + e*j).Coprime m then dispersionInversePhase m A ((a + e*j)*ρ) else 0) =
        r5Inv m (e*ρ) A (t+j) := by
  let t := ((a : ZMod m) * (e : ZMod m)⁻¹).val
  have he := (ZMod.isUnit_iff_coprime e m).mpr hec
  have ht : (e : ZMod m) * t = a := by
    rw [show (t : ZMod m) = (a : ZMod m) * (e : ZMod m)⁻¹ from ZMod.natCast_zmod_val _,
      mul_left_comm, ZMod.mul_inv_of_unit _ he, mul_one]
  refine ⟨t, fun j => ?_⟩
  have hx : (((e*ρ)*(t+j) : ℕ) : ZMod m) = (((a + e*j)*ρ : ℕ) : ZMod m) := by
    push_cast
    rw [mul_right_comm (e : ZMod m), mul_add, ht]
  have hcop : ((e*ρ)*(t+j)).Coprime m ↔ (a + e*j).Coprime m := by
    rw [← ZMod.isUnit_iff_coprime, hx, ZMod.isUnit_iff_coprime,
      Nat.coprime_mul_iff_left, and_iff_left hρ]
  simp only [r5Inv, hcop, dispersionInversePhase_of_neZero, hx]

private theorem translated_sum {m e ρ : ℕ} (hm : 0 < m) (hρ : ρ.Coprime m)
    (he : 0 < e) (hec : e.Coprime m) (A : ℤ) (c L : ℕ) :
    ∃ t J : ℕ, J ≤ L ∧
      (∑ n ∈ (Ioc 0 L).filter (fun n => n ≡ c [MOD e] ∧ n.Coprime m),
        dispersionInversePhase m A (n*ρ)) =
        ∑ v ∈ Ico t (t+J), r5Inv m (e*ρ) A v := by
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨a, J, hJ, hsum⟩ := positive_progression he c L
  obtain ⟨t, ht⟩ := translated_phase hρ hec A a
  refine ⟨t, J, hJ, ?_⟩
  rw [← filter_filter, sum_filter, hsum, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  exact sum_congr rfl fun j _ => ht j

private theorem three_intervals {m t J : ℕ} (hm : 0 < m) (hJ : J ≤ 3 * m)
    (b : ℕ) (A : ℤ) :
    ‖∑ v ∈ Ico t (t+J), r5Inv m b A v‖ ≤ 3 * r5Weil m A := by
  have hshort {i j : ℕ} (hij : j - i ≤ m) :
      ‖∑ v ∈ Ico i j, r5Inv m b A v‖ ≤ r5Weil m A := by
    simpa only [Nat.cast_one, neg_mul_neg, one_mul, r5Weil, Int.natAbs_neg] using
      r5_inv_le hm (Nat.coprime_one_left m) b (-A) hij
  let u := min (t + m) (t + J)
  let v := min (t + 2*m) (t + J)
  have htu : t ≤ u := by unfold u; omega
  have huv : u ≤ v := by unfold u v; omega
  have hvt : v ≤ t + J := min_le_right _ _
  rw [← sum_Ico_consecutive _ (htu.trans huv) hvt, ← sum_Ico_consecutive _ htu huv]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add
    (hshort (by unfold u; omega)) (hshort (by unfold u v; omega))))
    (hshort (by unfold v; omega))).trans ?_
  exact le_of_eq (by ring)

theorem long_weil {m N Hpow ρ e c : ℕ} (hm : 0 < m) (hN : N ≤ m) (hH : m ≤ Hpow)
    (hρ : ρ.Coprime m) (he : 0 < e) (hec : e.Coprime m) (A : ℤ) :
    ‖∑ n ∈ (Finset.Ioc 0 (3*N)).filter (fun n => n ≡ c [MOD e] ∧ n.Coprime m),
        dispersionInversePhase m A (n*ρ)‖ ≤
      9 * (r3Tau Hpow : ℝ) * (1 + Real.log Hpow) *
        Real.sqrt m * Real.sqrt (Nat.gcd A.natAbs m) := by
  obtain ⟨t, J, hJ, ht⟩ := translated_sum hm hρ he hec A c (3*N)
  rw [ht]
  have htau : (m.divisors.card : ℝ) ≤ r3Tau Hpow := by exact_mod_cast r3Tau_bound hm hH
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hH)
  have hl₀ := Real.log_natCast_nonneg m
  have hl₁ := Real.log_natCast_nonneg Hpow
  refine (three_intervals hm (hJ.trans (Nat.mul_le_mul_left 3 hN)) _ _).trans ?_
  unfold r5Weil
  rw [Nat.gcd_comm m A.natAbs]
  calc
    _ ≤ 3 * ((3 * (1 + Real.log Hpow)) *
        ((r3Tau Hpow : ℝ) * Real.sqrt (A.natAbs.gcd m) * Real.sqrt m)) := by
      gcongr
      linarith
    _ = _ := by ring

end FIGold

end
end

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/LongGcd.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
# An average of the gcd factor in the off-diagonal Weil estimate

We use the row coordinates and frequency identity of logtrusoul's
Dyadic2kLitHighModulusGhClosure, Parts 013 and 015 (Apache-2.0).
The interval divisor count below is adapted from Part 013.

A nonzero signed frequency lets us average first over the long coordinate.
The two factors of the remaining modulus are then handled separately,
by clearing the gcd in the signed frequency identity.  The common divisor
of the two second coordinates survives to the first power.  The two
divisors arising from the common variable f are averaged arithmetically.
-/

noncomputable section
namespace FIGold

open Finset Goldbach.Dyadic2k.HighModulus

private theorem long_card_dvd (U d : ℕ) (hd : 0 < d) :
    ((Icc 1 U).filter fun n => d ∣ n).card ≤ U / d := by
  have hc : ((Icc 1 U).filter fun n => d ∣ n).card ≤ (Icc 1 (U / d)).card := by
    apply card_le_card_of_injOn (fun n : ℕ => n / d)
    · intro n hn
      obtain ⟨hn, hdvd⟩ := mem_filter.mp hn
      obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn₁ hdvd) hd, Nat.div_le_div_right hn₂⟩
    · intro n hn m hm hdiv
      exact (Nat.div_mul_cancel (mem_filter.mp hn).2).symm.trans
        ((congrArg (fun j : ℕ => j * d) hdiv).trans (Nat.div_mul_cancel (mem_filter.mp hm).2))
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hc

private theorem long_gcd_average {X n U : ℕ} (hn : 0 < n) (hX : n ≤ X)
    {S : Finset ℕ} (hS : S ⊆ Icc 1 U) :
    (∑ a ∈ S, (n.gcd a : ℝ)) ≤ (U : ℝ) * r3Tau X := by
  suffices h : (∑ a ∈ S, n.gcd a) ≤ U * r3Tau X by exact_mod_cast h
  calc
    (∑ a ∈ S, n.gcd a) ≤ ∑ a ∈ Icc 1 U, n.gcd a := sum_le_sum_of_subset hS
    _ ≤ ∑ a ∈ Icc 1 U, ∑ d ∈ n.divisors, if d ∣ a then d else 0 := by
      refine sum_le_sum fun a _ => ?_
      rw [← sum_filter]
      exact single_le_sum (f := id) (fun _ _ => Nat.zero_le _)
        (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n a, hn.ne'⟩,
          Nat.gcd_dvd_right n a⟩)
    _ = ∑ d ∈ n.divisors, ∑ a ∈ Icc 1 U, if d ∣ a then d else 0 := sum_comm
    _ ≤ ∑ _d ∈ n.divisors, U := by
      refine sum_le_sum fun d hd => ?_
      rw [← sum_filter, sum_const, smul_eq_mul]
      exact (Nat.mul_le_mul_right d (long_card_dvd U d (Nat.pos_of_mem_divisors hd))).trans
        (Nat.div_mul_le_self U d)
    _ ≤ U * r3Tau X := by
      rw [sum_const, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left U (r3Tau_bound hn hX)

private theorem long_signed_average {X n : ℕ} (hn : 0 < n) (hX : n ≤ X) (B : ℕ) :
    (∑ h ∈ r3SignedFrequencies B, (n.gcd h.natAbs : ℝ)) ≤ 2 * (B : ℝ) * r3Tau X := by
  let S := Icc 1 B
  let pos := fun a : ℕ => (a : ℤ)
  let neg := fun a : ℕ => -(a : ℤ)
  have hsplit : r3SignedFrequencies B = S.image pos ∪ S.image neg := by
    ext h
    simp only [r3SignedFrequencies, mem_erase, mem_Icc, mem_union, mem_image, S, pos, neg]
    constructor
    · intro hmem
      by_cases hp : 0 < h
      · exact Or.inl ⟨h.natAbs, by omega, by omega⟩
      · exact Or.inr ⟨h.natAbs, by omega, by omega⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) <;> omega
  have hdisj : Disjoint (S.image pos) (S.image neg) := by
    rw [Finset.disjoint_left]
    intro h hh hh'
    simp only [mem_image, S, mem_Icc, pos, neg] at hh hh'
    obtain ⟨a, ha, eq⟩ := hh
    obtain ⟨b, hb, eq'⟩ := hh'
    omega
  have hp : Set.InjOn pos S := fun a _ b _ h => by simpa [pos] using h
  have hm : Set.InjOn neg S := fun a _ b _ h => by simpa [neg] using h
  rw [hsplit, sum_union hdisj, sum_image hp, sum_image hm]
  simp only [pos, neg, Int.natAbs_neg, Int.natAbs_natCast]
  rw [← two_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (long_gcd_average hn hX (S := S) (U := B) (by exact Subset.rfl))
    (by norm_num)

private theorem long_mul_dvd (n u v : ℕ) :
    n.gcd (u * v) ∣ n.gcd u * n.gcd v := by
  have d := Nat.gcd_dvd_left n (u * v)
  exact (Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (Nat.gcd_dvd_right n (u * v))).trans
    (Nat.mul_dvd_mul (Nat.gcd_dvd_gcd_of_dvd_left u d) (Nat.gcd_dvd_gcd_of_dvd_left v d))

private theorem long_factor_dvd {L e s t u v f g : ℕ} {h h' x : ℤ}
    (hx : x * g = h * (t * v : ℕ) - h' * (s * u : ℕ))
    (hLe : (L * e).Coprime u) (ht : t.Coprime u) :
    u.gcd (L * e * f * x.natAbs) ∣ u.gcd f * (u.gcd h.natAbs * u.gcd v) := by
  have hxu : (↑(u.gcd x.natAbs) : ℤ) ∣ (u : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left u x.natAbs)
  have hxd : (↑(u.gcd x.natAbs) : ℤ) ∣ h * (t * v : ℕ) := by
    have hd : (↑(u.gcd x.natAbs) : ℤ) ∣ x := Int.natCast_dvd.mpr (Nat.gcd_dvd_right u x.natAbs)
    have hdu : (↑(u.gcd x.natAbs) : ℤ) ∣ h' * (s * u : ℕ) := by
      rw [Nat.cast_mul]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hxu _) _
    rw [← dvd_sub_left hdu, ← hx]
    exact dvd_mul_of_dvd_left hd _
  have hdiv := Int.natCast_dvd.mp hxd
  rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm t v, ← mul_assoc] at hdiv
  have hg := Nat.dvd_gcd (Nat.gcd_dvd_left u x.natAbs) hdiv
  rw [ht.gcd_mul_right_cancel_right] at hg
  rw [mul_assoc (L * e), mul_comm (L * e), hLe.gcd_mul_right_cancel_right]
  exact (long_mul_dvd _ _ _).trans
    (Nat.mul_dvd_mul (dvd_refl _) (hg.trans (long_mul_dvd _ _ _)))

private theorem long_sqrt_bound {m b w p q y z : ℕ}
    (hm : m ≤ b * ((p * (y * w)) * (q * (z * w)))) :
    Real.sqrt (m : ℝ) ≤ (b : ℝ) * ((y : ℝ) * z * (((p : ℝ) + q) / 2 * w)) := by
  have hs : (b : ℝ) * ((y : ℝ) * z) ≤ ((b : ℝ) * ((y : ℝ) * z)) ^ 2 := by
    exact_mod_cast Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) (b * (y * z))
  have hpq : (p : ℝ) * q ≤ (((p : ℝ) + q) / 2) ^ 2 := by
    nlinarith [sq_nonneg ((p : ℝ) - q)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    (m : ℝ) ≤ (b : ℝ) * ((p * (y * (w : ℝ))) * (q * (z * (w : ℝ)))) := by exact_mod_cast hm
    _ = ((b : ℝ) * ((y : ℝ) * z)) * ((p : ℝ) * q) * (w : ℝ)^2 := by ring
    _ ≤ ((b : ℝ) * ((y : ℝ) * z))^2 * (((p : ℝ) + q) / 2)^2 * (w : ℝ)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul hs hpq (by positivity) (by positivity)) (by positivity)
    _ = _ := by ring

private def longWeight (u v f : ℕ) : ℝ :=
  ((u.gcd f : ℝ) + v.gcd f) / 2 * (u.gcd v : ℝ)

private theorem long_sqrt_gcd {L e s t u v f g : ℕ} {h h' x : ℤ}
    (hx : x * g = h * (t * v : ℕ) - h' * (s * u : ℕ))
    (hLe : (L * e).Coprime u) (hLe' : (L * e).Coprime v)
    (hCross : (s * t).Coprime (u * v))
    (hu : 0 < u) (hv : 0 < v) (hA : 0 < L * e * f * x.natAbs) (c : ℕ) :
    Real.sqrt ((Nat.gcd (L * e * f * x.natAbs) (c * u.lcm v)) : ℝ) ≤
      (Nat.gcd (L * e * f * x.natAbs) c : ℝ) *
        ((u.gcd h.natAbs : ℝ) * v.gcd h'.natAbs * longWeight u v f) := by
  let a := L * e * f * x.natAbs
  have ht := (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hCross).2).1
  have hs := (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hCross).1).2
  have hd : a.gcd u ∣ u.gcd f * (u.gcd h.natAbs * u.gcd v) := by
    rw [Nat.gcd_comm a u]
    exact long_factor_dvd hx hLe ht
  have hd' : a.gcd v ∣ v.gcd f * (v.gcd h'.natAbs * u.gcd v) := by
    have hx' : -x * g = h' * (s * u : ℕ) - h * (t * v : ℕ) := by
      rw [neg_mul, hx, neg_sub]
    rw [Nat.gcd_comm a v, Nat.gcd_comm u v]
    simpa only [Int.natAbs_neg] using long_factor_dvd (f := f) hx' hLe' hs
  apply long_sqrt_bound
  refine Nat.le_of_dvd ?_ ((long_mul_dvd a c (u.lcm v)).trans
    (Nat.mul_dvd_mul (dvd_refl _) ((Nat.gcd_dvd_gcd_of_dvd_right a (Nat.lcm_dvd_mul u v)).trans
      ((long_mul_dvd a u v).trans (Nat.mul_dvd_mul hd hd')))))
  exact Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hA)
    (Nat.mul_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hu)
      (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hu) (Nat.gcd_pos_of_pos_left _ hu)))
      (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hv)
        (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hv) (Nat.gcd_pos_of_pos_left _ hu))))

private theorem long_abs_frequency {B R D s t u v : ℕ} {h h' : ℤ}
    (hs : s ≤ 2 * R) (ht : t ≤ 2 * R) (hu : 0 < u) (hu' : u ≤ 2 * D) (hv : v ≤ 2 * D)
    (hh : h ∈ r3SignedFrequencies B) (hh' : h' ∈ r3SignedFrequencies B) :
    (dispersionSignedFrequency s t u v h h').natAbs ≤ 8 * B * R * D := by
  have hB : h.natAbs ≤ B := by
    have := mem_Icc.mp (mem_erase.mp hh).2
    omega
  have hB' : h'.natAbs ≤ B := by
    have := mem_Icc.mp (mem_erase.mp hh').2
    omega
  have hg := Nat.gcd_pos_of_pos_left v hu
  calc
    _ ≤ (dispersionSignedFrequency s t u v h h' * (u.gcd v : ℕ)).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_right _ hg
    _ = (h * (t * v : ℕ) - h' * (s * u : ℕ)).natAbs := by
      rw [dispersionSignedFrequency_mul_gcd]
    _ ≤ (h * (t * v : ℕ)).natAbs + (h' * (s * u : ℕ)).natAbs := Int.natAbs_sub_le _ _
    _ ≤ B * (2 * R * (2 * D)) + B * (2 * R * (2 * D)) := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
      exact Nat.add_le_add (Nat.mul_le_mul hB (Nat.mul_le_mul ht hv))
        (Nat.mul_le_mul hB' (Nat.mul_le_mul hs hu'))
    _ = _ := by ring

private theorem long_c_average {N R D L e F B X s t u v f : ℕ} {h h' : ℤ}
    (hL : 0 < L) (he : 0 < e) (hf : f ∈ Icc 1 F)
    (hs : s ≤ 2 * R) (ht : t ≤ 2 * R) (hu : 0 < u) (hv : 0 < v)
    (hu' : u ≤ 2 * D) (hv' : v ≤ 2 * D)
    (hCross : (s * t).Coprime (u * v)) (hLe : (L * e).Coprime u) (hLe' : (L * e).Coprime v)
    (hX : 8 * L * e * F * B * R * D ≤ X)
    (hh : h ∈ r3SignedFrequencies B) (hh' : h' ∈ r3SignedFrequencies B)
    (hfreq : dispersionSignedFrequency s t u v h h' ≠ 0)
    {S : Finset ℕ} (hS : S ⊆ Icc 1 (4 * N)) :
    (∑ c ∈ S, Real.sqrt ((Nat.gcd
      ((L : ℤ) * e * f * dispersionSignedFrequency s t u v h h').natAbs (c * u.lcm v)) : ℝ)) ≤
      4 * (N : ℝ) * r3Tau X * ((u.gcd h.natAbs : ℝ) * v.gcd h'.natAbs * longWeight u v f) := by
  let x := dispersionSignedFrequency s t u v h h'
  let a := L * e * f * x.natAbs
  have ha : 0 < a := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hL he) (mem_Icc.mp hf).1)
    (Int.natAbs_pos.mpr hfreq)
  have haX : a ≤ X := by
    calc
      a ≤ L * e * F * (8 * B * R * D) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (mem_Icc.mp hf).2)
          (long_abs_frequency hs ht hu hu' hv' hh hh')
      _ = 8 * L * e * F * B * R * D := by ring
      _ ≤ X := hX
  simp only [Int.natAbs_mul, Int.natAbs_natCast]
  calc
    _ ≤ ∑ c ∈ S, (a.gcd c : ℝ) *
        ((u.gcd h.natAbs : ℝ) * v.gcd h'.natAbs * longWeight u v f) :=
      sum_le_sum fun c _ => long_sqrt_gcd (dispersionSignedFrequency_mul_gcd h h')
        hLe hLe' hCross hu hv ha c
    _ ≤ _ := by
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by unfold longWeight; positivity)
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using long_gcd_average ha haX hS

private theorem long_signed_pair {u v X B : ℕ} (hu : 0 < u) (hv : 0 < v)
    (huX : u ≤ X) (hvX : v ≤ X) {H : Finset (ℤ × ℤ)}
    (hH : H ⊆ r3SignedFrequencies B ×ˢ r3SignedFrequencies B) :
    (∑ h ∈ H, (u.gcd h.1.natAbs : ℝ) * v.gcd h.2.natAbs) ≤
      (2 * (B : ℝ) * r3Tau X) ^ 2 := by
  refine (sum_le_sum_of_subset_of_nonneg hH (fun _ _ _ => by positivity)).trans ?_
  rw [sum_product, sq]
  simp_rw [← mul_sum]
  rw [← sum_mul]
  exact mul_le_mul (long_signed_average hu huX B) (long_signed_average hv hvX B)
    (by positivity) (by positivity)

private theorem long_f_average {u v F X : ℕ} (hu : 0 < u) (hv : 0 < v)
    (huX : u ≤ X) (hvX : v ≤ X) {A : Finset ℕ} (hA : A ⊆ Icc 1 F) :
    (∑ f ∈ A, longWeight u v f) ≤ (F : ℝ) * r3Tau X * (u.gcd v : ℝ) := by
  have huA := long_gcd_average hu huX hA
  have hvA := long_gcd_average hv hvX hA
  unfold longWeight
  rw [← sum_mul, ← sum_div, sum_add_distrib]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private theorem long_p_average {R D X : ℕ} (hR : 0 < R) (hD : 0 < D) (hDX : 2 * D ≤ X)
    {P : Finset (ℕ × ℕ)} (hP : ∀ r ∈ P, r.1 ∈ Icc R (2 * R) ∧ r.2 ∈ Icc D (2 * D)) :
    (∑ p ∈ P, ∑ q ∈ P, (p.2.gcd q.2 : ℝ)) ≤
      (2 * (R : ℝ) * (2 * (D : ℝ))) ^ 2 * r3Tau X := by
  have hsub : P ⊆ Icc 1 (2 * R) ×ˢ Icc 1 (2 * D) := by
    intro p hp
    obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ := And.imp mem_Icc.mp mem_Icc.mp (hP _ hp)
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hR.trans_le h₁, h₂⟩, mem_Icc.mpr ⟨hD.trans_le h₃, h₄⟩⟩
  have hcard : (P.card : ℝ) ≤ 2 * (R : ℝ) * (2 * (D : ℝ)) := by
    have h := card_le_card hsub
    rw [card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel] at h
    exact_mod_cast h
  have hrow (p : ℕ × ℕ) (hp : p ∈ P) :
      (∑ q ∈ P, (p.2.gcd q.2 : ℝ)) ≤ 2 * (R : ℝ) * (2 * (D : ℝ)) * r3Tau X := by
    obtain ⟨hu, hu'⟩ := mem_Icc.mp (mem_product.mp (hsub hp)).2
    have hsum := long_gcd_average hu (hu'.trans hDX)
      (S := Icc 1 (2 * D)) (U := 2 * D) (by exact Subset.rfl)
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    simp only [sum_product, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    rw [mul_assoc (2 * (R : ℝ))]
    push_cast at hsum ⊢
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  calc
    _ ≤ ∑ _p ∈ P, 2 * (R : ℝ) * (2 * (D : ℝ)) * r3Tau X := sum_le_sum hrow
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, sq, mul_assoc (2 * (R : ℝ) * (2 * (D : ℝ)))]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)

private theorem long_row_average {R D F X : ℕ} (hR : 0 < R) (hD : 0 < D) (hDX : 2 * D ≤ X)
    {A : Finset ℕ} {P : Finset (ℕ × ℕ)} (hA : A ⊆ Icc 1 F)
    (hP : ∀ r ∈ P, r.1 ∈ Icc R (2 * R) ∧ r.2 ∈ Icc D (2 * D)) :
    (∑ r ∈ r3PhysicalModulusRows A P, longWeight r.r₂ r.r₂' r.f) ≤
      (F : ℝ) * r3Tau X * ((2 * (R : ℝ) * (2 * (D : ℝ))) ^ 2 * r3Tau X) := by
  have hinj : Set.InjOn (fun a : ℕ × (ℕ × ℕ) × (ℕ × ℕ) =>
      (⟨a.1, a.2.1.1, a.2.2.1, a.2.1.2, a.2.2.2⟩ : DispersionModulusRow))
      ↑(A ×ˢ (P ×ˢ P)) := by
    rintro ⟨f, ⟨s,u⟩, t,v⟩ _ ⟨f', ⟨s',u'⟩, t',v'⟩ _ h
    simp only [DispersionModulusRow.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
    rfl
  unfold r3PhysicalModulusRows
  rw [sum_image hinj, sum_product, sum_comm, sum_product]
  calc
    _ ≤ ∑ p ∈ P, ∑ q ∈ P, (F : ℝ) * r3Tau X * (p.2.gcd q.2 : ℝ) := by
      refine sum_le_sum fun p hp => sum_le_sum fun q hq => ?_
      obtain ⟨hu, hu'⟩ := mem_Icc.mp (hP p hp).2
      obtain ⟨hv, hv'⟩ := mem_Icc.mp (hP q hq).2
      exact long_f_average (hD.trans_le hu) (hD.trans_le hv) (hu'.trans hDX) (hv'.trans hDX) hA
    _ ≤ _ := by
      simp_rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (long_p_average hR hD hDX hP) (by positivity)

/-- Joint average of the Weil gcd factor over nonzero rows, with no loss in
the first-coordinate range or the length of the signed frequencies. -/
theorem long_gcd {N R D L e F B X : ℕ} (hN : 0 < N) (hR : 0 < R) (hD : 0 < D)
    (hL : 0 < L) (he : 0 < e)
    (A : Finset ℕ) (P : Finset (ℕ × ℕ))
    (hA : A ⊆ Icc 1 F)
    (hP : ∀ r ∈ P, r.1 ∈ Icc R (2 * R) ∧ r.2 ∈ Icc D (2 * D))
    (hCross : ∀ r ∈ P, ∀ r' ∈ P, (r.1 * r'.1).Coprime (r.2 * r'.2))
    (hLe : ∀ r ∈ P, (L * e).Coprime r.2)
    (hDX : 2 * D ≤ X) (hX : 8 * L * e * F * B * R * D ≤ X) :
    (∑ r ∈ r3PhysicalModulusRows A P,
      ∑ h ∈ (r3SignedFrequencies B ×ˢ r3SignedFrequencies B).filter
        (fun h => dispersionSignedFrequency r.r₁ r.r₁' r.r₂ r.r₂' h.1 h.2 ≠ 0),
        ∑ c ∈ (r5PhysU false N R e).filter
          (fun c => (r.r₁ * r.r₁').Coprime (c * r.r₂.lcm r.r₂')),
          Real.sqrt ((Nat.gcd
            ((L : ℤ) * e * r.f * dispersionSignedFrequency r.r₁ r.r₁' r.r₂ r.r₂' h.1 h.2).natAbs
            (c * r.r₂.lcm r.r₂')) : ℝ)) ≤
      256 * (N : ℝ) * F * B ^ 2 * R ^ 2 * D ^ 2 * (r3Tau X : ℝ) ^ 5 := by
  calc
    _ ≤ ∑ r ∈ r3PhysicalModulusRows A P,
          (4 * (N : ℝ) * r3Tau X * (2 * (B : ℝ) * r3Tau X)^2) *
            longWeight r.r₂ r.r₂' r.f := by
      refine sum_le_sum fun r hr => ?_
      obtain ⟨hf, hp, hq⟩ := mem_r3PhysicalModulusRows.mp hr
      obtain ⟨h₁, h₂⟩ := hP _ hp
      obtain ⟨h₁', h₂'⟩ := hP _ hq
      have hu : 0 < r.r₂ := hD.trans_le (mem_Icc.mp h₂).1
      have hv : 0 < r.r₂' := hD.trans_le (mem_Icc.mp h₂').1
      have huX : r.r₂ ≤ X := (mem_Icc.mp h₂).2.trans hDX
      have hvX : r.r₂' ≤ X := (mem_Icc.mp h₂').2.trans hDX
      have hS : (r5PhysU false N R e).filter
          (fun c => (r.r₁ * r.r₁').Coprime (c * r.r₂.lcm r.r₂')) ⊆ Icc 1 (4 * N) := by
        intro c hc
        have hc' := (mem_filter.mp (mem_filter.mp hc).1).1
        simp only [r5WSize, Bool.false_eq_true, ite_false, mul_one, mem_Icc] at hc'
        exact mem_Icc.mpr ⟨hN.trans_le hc'.1, hc'.2⟩
      calc
        _ ≤ ∑ h ∈ (r3SignedFrequencies B ×ˢ r3SignedFrequencies B).filter
              (fun h => dispersionSignedFrequency r.r₁ r.r₁' r.r₂ r.r₂' h.1 h.2 ≠ 0),
              4 * (N : ℝ) * r3Tau X *
                ((r.r₂.gcd h.1.natAbs : ℝ) * r.r₂'.gcd h.2.natAbs *
                  longWeight r.r₂ r.r₂' r.f) := by
          refine sum_le_sum fun h hh => ?_
          obtain ⟨hh, hfreq⟩ := mem_filter.mp hh
          obtain ⟨hh₁, hh₂⟩ := mem_product.mp hh
          exact long_c_average hL he (hA hf) (mem_Icc.mp h₁).2 (mem_Icc.mp h₁').2 hu hv
            (mem_Icc.mp h₂).2 (mem_Icc.mp h₂').2 (hCross _ hp _ hq) (hLe _ hp) (hLe _ hq)
            hX hh₁ hh₂ hfreq hS
        _ ≤ _ := by
          rw [← mul_sum, ← sum_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (long_signed_pair hu hv huX hvX (filter_subset _ _)) (by positivity))
            (by unfold longWeight; positivity)
    _ ≤ (4 * (N : ℝ) * r3Tau X * (2 * (B : ℝ) * r3Tau X)^2) *
        ((F : ℝ) * r3Tau X * ((2 * (R : ℝ) * (2 * (D : ℝ))) ^ 2 * r3Tau X)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (long_row_average hR hD hDX hA hP) (by positivity)
    _ = _ := by ring

end FIGold

end
end

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/LongMoment.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-! The long-range square. The row representation and diagonal count are
from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 013–015 (Apache-2.0).
For nonzero frequency we complete in the second variable with its congruence
retained, then average the resulting gcd over the remaining parameters. -/

noncomputable section
namespace FIGold
open Finset Goldbach.Dyadic2k.HighModulus
open scoped ComplexConjugate
namespace LongSquared

private def weilFactor (H N R : ℕ) : ℝ :=
  9 * (r3Tau (H^10) : ℝ) * (1 + Real.log ↑(H^10 : ℕ)) * (4 * R * Real.sqrt N)

private theorem complete {H N R e c ρ d d' : ℕ}
    (hH : 16 ≤ H) (hN : 0 < N) (hNH : N ≤ H) (hR : 0 < R) (hRH : R ≤ H)
    (he : 0 < e) (hd : d ∈ Icc R (2*R)) (hd' : d' ∈ Icc R (2*R))
    (hed : d.Coprime e) (hed' : d'.Coprime e)
    (hc : c ∈ r5PhysU false N R e) (hρ : ρ.Coprime (c * d.lcm d')) (A : ℤ) :
    ‖∑ n ∈ (Ioc 0 (3*N)).filter (fun n => n ≡ c [MOD e] ∧ n.Coprime (c * d.lcm d')),
        dispersionInversePhase (c * d.lcm d') A (n*ρ)‖ ≤
      weilFactor H N R * Real.sqrt (Nat.gcd A.natAbs (c * d.lcm d')) := by
  obtain ⟨hc',hec⟩ := mem_filter.mp hc
  have hc₁ : c ∈ Icc N (4*N) := by simpa [r5WSize] using hc'
  obtain ⟨hc₂,hc₃⟩ := mem_Icc.mp hc₁
  obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
  obtain ⟨hd₃,hd₄⟩ := mem_Icc.mp hd'
  have h₁ := hR.trans_le hd₁
  have h₂ := hR.trans_le hd₃
  have hmin := hc₂.trans (Nat.le_mul_of_pos_right c (Nat.lcm_pos h₁ h₂))
  have hmax : c * d.lcm d' ≤ 16*N*R^2 := by
    have hu := (Nat.lcm_le_mul h₁ h₂).trans (Nat.mul_le_mul hd₂ hd₄)
    exact (Nat.mul_le_mul hc₃ hu).trans_eq (by ring)
  have hcop : e.Coprime (c * d.lcm d') :=
    hec.mul_right (Nat.Coprime.of_dvd_right (Nat.lcm_dvd (dvd_mul_right d d')
      (dvd_mul_left d' d)) (hed.symm.mul_right hed'.symm))
  have hs : Real.sqrt ↑(c * d.lcm d' : ℕ) ≤ 4 * R * Real.sqrt N := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    refine (Nat.cast_le (α := ℝ) |>.mpr hmax).trans_eq ?_
    push_cast
    ring
  refine (long_weil (c := c) (hN.trans_le hmin) hmin (hmax.trans (pow_bound hH hNH hRH))
    hρ he hcop A).trans ?_
  unfold weilFactor
  have hl := Real.log_natCast_nonneg (H^10)
  gcongr

private theorem row_bound {H N R e F B : ℕ} (hH : 16 ≤ H)
    (hN : 0 < N) (hNH : N ≤ H) (hR : 0 < R) (hRH : R ≤ H) (he : 0 < e)
    (W : ℤ) (P : Finset (ℕ × ℕ))
    (hp : ∀ r ∈ P, r.2 ∈ Icc R (2*R) ∧ r.2.Coprime e)
    (ξ : ℤ → ℕ × ℕ → ℂ)
    (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ h r‖ ≤ 1)
    {r : DispersionModulusRow} (hr : r ∈ r3PhysicalModulusRows (Icc 1 F) P)
    {h : ℤ × ℤ} (hh : h ∈ r3SignedFrequencies B ×ˢ r3SignedFrequencies B) :
    ‖r3SecondExponentialRowTerm 1 W (r3Congruent e (r5PhysU false N R e) (r5MS N)) ξ
      (fun _ => 1) r h‖ ≤
      weilFactor H N R * ∑ c ∈ (r5PhysU false N R e).filter
        (fun c => (r.r₁ * r.r₁').Coprime (c * r.r₂.lcm r.r₂')),
        Real.sqrt ((Nat.gcd
          (W * r.f * dispersionSignedFrequency r.r₁ r.r₁' r.r₂ r.r₂' h.1 h.2).natAbs
          (c * r.r₂.lcm r.r₂')) : ℝ) := by
  obtain ⟨_,ha,hb⟩ := mem_r3PhysicalModulusRows.mp hr
  obtain ⟨h₁,h₂⟩ := mem_product.mp hh
  obtain ⟨hd,hed⟩ := hp _ ha
  obtain ⟨hd',hed'⟩ := hp _ hb
  have hr₁ := hR.trans_le (mem_Icc.mp hd).1
  have hr₂ := hR.trans_le (mem_Icc.mp hd').1
  have hcoef : ‖ξ h.1 (r.r₁, r.r₂) * conj (ξ h.2 (r.r₁', r.r₂'))‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hξ _ h₁ _ ha)).trans (hξ _ h₂ _ hb)
  rw [long_row hN W ξ r h hr₁ hr₂, norm_mul, mul_sum]
  refine (mul_le_of_le_one_left (norm_nonneg _) hcoef).trans ((norm_sum_le _ _).trans ?_)
  refine sum_le_sum fun c hc => ?_
  obtain ⟨hc',hρ⟩ := mem_filter.mp hc
  exact complete hH hN hNH hR hRH he hd hd' hed hed' hc' hρ _

private theorem scale {H N R F B : ℕ} (hH : 16 ≤ H) :
    weilFactor H N R * (256 * (N : ℝ) * F * B ^ 2 * R ^ 2 * R ^ 2 *
      (r3Tau (H^10) : ℝ) ^ 5) ≤ rawFactor H * ((F:ℝ)*B^2*R^5*N*Real.sqrt N) := by
  have hl := log_nonneg hH
  have hlog : 1 + Real.log ↑(H^10 : ℕ) ≤ 10 * (1+Real.log H) := by
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    linarith
  unfold weilFactor rawFactor
  calc
    _ ≤ 9 * (r3Tau (H^10) : ℝ) * (10 * (1+Real.log H)) * (4 * R * Real.sqrt N) *
        (256 * (N : ℝ) * F * B ^ 2 * R ^ 2 * R ^ 2 * (r3Tau (H^10) : ℝ) ^ 5) := by
      gcongr
    _ = 92160 * (r3Tau (H^10):ℝ)^6 * (1 + Real.log H) *
        ((F:ℝ)*B^2*R^5*N*Real.sqrt N) := by ring
    _ ≤ _ := by gcongr; norm_num

private theorem piece {H L N R e F B : ℕ} (hH : 16 ≤ H)
    (hL : 0 < L) (hLH : L ≤ H) (hN : 0 < N) (hNH : N ≤ H)
    (hR : 0 < R) (hRH : R ≤ H) (he : 0 < e) (heN : e ≤ N)
    (hF : F ≤ H) (hB : B ≤ H) (P : Finset (ℕ × ℕ))
    (hp : ∀ r ∈ P, r.1 ∈ Icc R (2*R) ∧ r.2 ∈ Icc R (2*R) ∧
      r.2.Coprime L ∧ r.2.Coprime e)
    (hx : ∀ r ∈ P, ∀ r' ∈ P, (r.1*r'.1).Coprime (r.2*r'.2))
    (ξ : ℤ → ℕ × ℕ → ℂ)
    (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ h r‖ ≤ 1) :
    r3SecondExponentialSquare B 1 ((L:ℤ)*e) (Icc 1 F)
      (r3Congruent e (r5PhysU false N R e) (r5MS N)) P ξ (fun _ => 1) ≤
    rawFactor H * ((F:ℝ)*B*R^2*N^2/e + (F:ℝ)*B^2*R^5*N*Real.sqrt N) := by
  have hP (r) (hr : r ∈ P) : r.1 ∈ Icc R (2*R) ∧ r.2 ∈ Icc R (2*R) :=
    ⟨(hp r hr).1,(hp r hr).2.1⟩
  have hr (r) (hr : r ∈ P) : 0 < r.2 ∧ Nat.Coprime 1 r.2 :=
    ⟨hR.trans_le (mem_Icc.mp (hP r hr).2).1,Nat.coprime_one_left _⟩
  have hLe (r) (hr : r ∈ P) : (L*e).Coprime r.2 :=
    (hp _ hr).2.2.1.symm.mul_left (hp _ hr).2.2.2.symm
  have hDX : 2*R ≤ H^10 := by
    calc
      _ ≤ H*H := Nat.mul_le_mul (by omega) hRH
      _ = H^2 := (sq H).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have hX : 8*L*e*F*B*R*R ≤ H^10 := by
    have heH := heN.trans hNH
    calc
      _ ≤ H*H*H*H*H*H*H := by gcongr; omega
      _ = H^7 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have hg := long_gcd (B := B) hN hR hR hL he (Icc 1 F) P (Subset.refl _) hP hx hLe hDX hX
  let V := r3Congruent e (r5PhysU false N R e) (r5MS N)
  let W := (L:ℤ)*e
  have hsplit : (r3SecondExponentialSquare B 1 W (Icc 1 F) V P ξ (fun _ => 1) : ℂ) =
      r3Diag B W (Icc 1 F) V P ξ (fun _ => 1) +
      ∑ r ∈ r3PhysicalModulusRows (Icc 1 F) P,
        ∑ h ∈ (r3SignedFrequencies B ×ˢ r3SignedFrequencies B).filter
          (fun h => dispersionSignedFrequency r.r₁ r.r₁' r.r₂ r.r₂' h.1 h.2 ≠ 0),
          r3SecondExponentialRowTerm 1 W V ξ (fun _ => 1) r h := by
    rw [r3_second_exponential_square_eq_rows B 1 W _ _ _ ξ _ (fun _ _ => Nat.coprime_one_right _)
      hr hx, r3Diag, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    exact (sum_filter_add_sum_filter_not _
      (fun h : ℤ × ℤ => dispersionSignedFrequency r.r₁ r.r₁' r.r₂ r.r₂' h.1 h.2 = 0)
      (r3SecondExponentialRowTerm 1 W V ξ (fun _ => 1) r)).symm
  have hw : 0 ≤ weilFactor H N R := by
    have := Real.log_natCast_nonneg (H^10)
    unfold weilFactor
    positivity
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hsplit, mul_add]
  refine (norm_add_le _ _).trans (add_le_add (diag hH hR hRH he heN hB W P hP ξ hξ) ?_)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hg hw).trans (scale hH))
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r hr' => ?_)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun h hh => ?_)
  exact row_bound hH hN hNH hR hRH he W P
    (fun r hr => ⟨(hp r hr).2.1, (hp r hr).2.2.2⟩) ξ hξ hr' (mem_filter.mp hh).1

end LongSquared

/-- Long-range moment with the congruence between the two variables kept
throughout. The first cost counts zero signed frequencies, and the second
comes from completion followed by the gcd average. -/
theorem long_moment {H L N R e F B : ℕ} (hH : 16 ≤ H)
    (hL : 0 < L) (hLH : L ≤ H) (hN : 0 < N) (hNH : N ≤ H)
    (hR : 0 < R) (hRH : R ≤ H) (he : 0 < e) (heN : e ≤ N)
    (hF : F ≤ H) (hB : B ≤ H) (P : Finset (ℕ × ℕ))
    (hp : ∀ r ∈ P, r.1 ∈ Icc R (2*R) ∧ r.2 ∈ Icc R (2*R) ∧
      r.1.Coprime r.2 ∧ r.2.Coprime L ∧ r.2.Coprime e)
    (ξ : ℤ → ℕ × ℕ → ℂ)
    (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ h r‖ ≤ 1) :
    r3SecondExponentialSquare B 1 ((L:ℤ)*e) (Icc 1 F)
      (r3Congruent e (r5PhysU false N R e) (r5MS N)) P ξ
      (fun v => r5Weight N v.2) ≤ longCost H N R e F B := by
  refine LongSquared.combine hH hR hRH _ P
    (fun r hr => ⟨(hp r hr).1, (hp r hr).2.1, (hp r hr).2.2.1⟩) ξ ?_
  intro Q hQ hx
  apply LongSquared.piece hH hL hLH hN hNH hR hRH he heN hF hB Q _ hx ξ
  · exact fun h hh r hr => hξ h hh r (hQ hr)
  · intro r hr
    obtain ⟨h₁,h₂,_,h₃,h₄⟩ := hp r (hQ hr)
    exact ⟨h₁,h₂,h₃,h₄⟩

end FIGold

end
end

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/MomentPayAxis.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
# Exponents for the two estimates of the completed square

The scale calculus is adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure,
Part 019 (Apache-2.0, ff8607e35d06ec684a7780f05b7d294d93a72f90).

We use a fourth moment below 0.38, a sixth moment up to the switch at 0.4399,
and a complete Kloosterman sum estimate above it. The diagonal in the last
range keeps the congruence saving from the auxiliary modulus.
-/

noncomputable section
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus
namespace FIGold.Price

def sharp (x : R6Axis) : Prop := x.r ≤ 53/100 - hbSplit x.n

def commonExp (x : R6Axis) (m : ℕ) : ℝ :=
  x.f*m + (r6ι+x.n+x.r+x.n)*((m-1:ℕ):ℝ) + r6ι*((2*m:ℕ):ℝ) + (r6ι+(r6ι+x.n+x.r))

def exactExp (x : R6Axis) (m : ℕ) : ℝ :=
  r6ι+x.n+x.r + ((r6ι+13*r6ι)*((2*m:ℕ):ℝ) + (r6ι+x.r+x.b)*m + 4*r6ι)

def nonzeroExp (x : R6Axis) (m : ℕ) : ℝ :=
  (r6ι+x.r+x.b)*((2*m:ℕ):ℝ) + 13*r6ι

theorem short_exponents {x : R6Axis} (hx : sharp x) (hs : x.n < 4399/10000) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 3 ∧
      commonExp x m + exactExp x m + r6ι ≤ (x.z-1591*r6ι)*m ∧
      commonExp x m + nonzeroExp x m + r6ι ≤ (x.z-1591*r6ι)*m := by
  have hq := x.q1
  have hd := x.d1
  have hn := x.nr.1
  unfold sharp at hx
  rw [hbSplit, ite_eq_left hs] at hq hx
  obtain ⟨_,hw,_,ha,hu⟩ := x.cut.resolve_right (fun h => (not_le.mpr hs) h.1)
  by_cases h : x.n < 38/100
  · refine ⟨2, by decide, by decide, ?_, ?_⟩ <;>
      norm_num [commonExp, exactExp, nonzeroExp, R6Axis.f, R6Axis.b, R6Axis.z] <;>
      unfold r6ι r6η at * <;> linarith
  · refine ⟨3, by decide, by decide, ?_, ?_⟩ <;>
      norm_num [commonExp, exactExp, nonzeroExp, R6Axis.f, R6Axis.b, R6Axis.z] <;>
      unfold r6ι r6η at * <;> linarith

theorem long_exponents {x : R6Axis} (hx : sharp x) (hs : 4399/10000 ≤ x.n) :
    x.f + x.b + 2*x.r + 2*x.n - x.a ≤ x.z-1900*r6ι ∧
    x.f + 2*x.b + 5*x.r + x.n + x.n/2 ≤ x.z-1900*r6ι := by
  have hq := x.q1
  have hd := x.d1
  have hn := x.nr.2
  unfold sharp at hx
  rw [hbSplit, ite_eq_right (not_lt.mpr hs)] at hq hx
  obtain ⟨_,hw,_,ha,hu⟩ := x.cut.resolve_left (fun h => (not_lt.mpr hs) h.1)
  unfold R6Axis.f R6Axis.b R6Axis.z
  unfold r6ι r6η at *
  constructor <;> linarith

theorem tau_slow :
    ∀ᶠ H : ℕ in atTop, R6Up H (r3Tau (H^128)) (13*r6ι) := by
  have ht : Tendsto (fun H : ℕ => H^13) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [ht.eventually (r6_tau_slow 1),eventually_ge_atTop 1] with H h hH
  have hu : R6Up (H^13) (H^128:ℕ) 10 := by
    refine ⟨by positivity, ?_⟩
    rw [show (10:ℝ) = ((10:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    exact_mod_cast (show H^128 ≤ (H^13)^10 by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hH (by decide))
  have hτ := (h _ hu).le
  rw [pow_one,Nat.cast_pow,← Real.rpow_natCast_mul (by positivity : (0:ℝ) ≤ H)] at hτ
  exact ⟨by positivity,by simpa only [Nat.cast_ofNat] using hτ⟩

variable {H M N Q D R F B k J e m : ℕ} {s : Bool} {x : R6Axis} [hh : R6Large H]

theorem n_eq_log (h : R6Fit H M N Q D R s x) : x.n = r6Log H N := by
  have hn : 0 < N := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq h.n)
  apply le_antisymm
  · exact r6_exp_le (h.n.trans (r6_log_eq hn).symm).le
  · exact r6_exp_le ((r6_log_eq hn).trans h.n.symm).le

theorem sharp_fit (h : R6Fit H M N Q D R s x)
    (hr : (R:ℝ) ≤ (H:ℝ)^(53/100 - r4X H N)) : sharp x := by
  unfold sharp
  rw [n_eq_log h]
  exact r6_exp_le (h.r.le.trans hr)

theorem short_denom (h : R6Fit H M N Q D R s x) (hs : x.n < 4399/10000)
    (hb : R6Up H B x.b) : B ≤ R := by
  obtain ⟨_,_,ht,_,_⟩ := x.cut.resolve_right (fun h => (not_le.mpr hs) h.1)
  exact Nat.cast_le.mp ((hb.raise (by linarith [x.b2] : x.b ≤ x.r)).le.trans_eq h.r)

theorem aux_le (h : R6Fit H M N Q D R s x) (he : e ∈ r4Aux H N) : e ≤ N := by
  have hl : x.a+2*r6ι ≤ x.n := by
    have ha := x.a1
    unfold r6ι r6η at *
    linarith [x.nr.1]
  exact Nat.cast_le.mp (((r6_fit_e h he).2.raise hl).le.trans_eq h.n)

theorem log_slow (hl : R6Slow H k J) : R6Up H (1 + Real.log ((H^128:ℕ):ℝ)) (4*r6ι) := by
  have h₁ := (r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times
    (r6_cst (by norm_num : (0:ℝ) ≤ 64) (by norm_num))
  rw [Nat.cast_pow,Real.log_pow, Nat.cast_ofNat,show (128:ℝ) = 2*64 by norm_num]
  exact ((r6_unit H).plus (h₁.times hl.log) (by linarith [r6_ιpos]) le_rfl).raise (by linarith)
def shortCost (H N R F B k m : ℕ) : ℝ :=
  let τ := r3Tau (H^128)
  (F : ℝ)^m * (12 * (N:ℝ) * R * N)^(m-1) * ((k:ℝ)+1)^(2*m) * (3*(4*(N:ℝ)*R)) *
    ((4 * (N:ℝ)*R) * ((3 * (τ:ℝ))^(2*m) * (8 * (R:ℝ) * B)^m *
      (1 + Real.log ((H^128:ℕ):ℝ))) + (4 * (R:ℝ) * B)^(2*m) * (τ:ℝ))

theorem short_cost_bound (hx : sharp x) (h : R6Fit H M N Q D R s x)
    (hl : R6Slow H k J) (hτ : R6Up H (r3Tau (H^128)) (13*r6ι))
    (hf : R6Up H F x.f) (hb : R6Up H B x.b) (hs : x.n < 4399/10000) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 3 ∧
      shortCost H N R F B k m ≤ ((H:ℝ)^(x.z-1591*r6ι))^m := by
  obtain ⟨m,hm,hm',hz,hz'⟩ := short_exponents hx hs
  refine ⟨m,hm,hm',?_⟩
  have hN := r6_from_eq h.n
  have hR := r6_from_eq h.r
  have h₃ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
  have h₄ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  have h₈ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 8) (by norm_num)
  have h₁₂ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 12) (by norm_num)
  have hk := hl.index.of_le (by positivity : 0 ≤ (k:ℝ)+1) (by linarith)
  have h₀ : R6Up H _ (commonExp x m) :=
    (((hf.power m).times ((((h₁₂.times hN).times hR).times hN).power (m-1))).times
      (hk.power (2*m))).times (h₃.times ((h₄.times hN).times hR))
  have h₁ : R6Up H _ (exactExp x m) :=
    ((h₄.times hN).times hR).times ((((h₃.times hτ).power (2*m)).times
      (((h₈.times hR).times hb).power m)).times (log_slow hl))
  have h₂ : R6Up H _ (nonzeroExp x m) :=
    (((h₄.times hR).times hb).power (2*m)).times hτ
  have h' := h₀.times (h₁.plus h₂ (c := (x.z-1591*r6ι)*m-commonExp x m-r6ι)
    (by linarith only [hz]) (by linarith only [hz']))
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (H:ℝ))]
  exact (h'.raise (by linarith)).le

theorem long_cost_bound (hx : sharp x) (h : R6Fit H M N Q D R s x)
    (hl : R6Slow H k J) (he : e ∈ r4Aux H N)
    (hf : R6Up H F x.f) (hb : R6Up H B x.b) (hs : 4399/10000 ≤ x.n) :
    (10:ℝ)^8 * (r3Tau (H^10):ℝ)^8 * (1 + Real.log H)^3 *
      ((F:ℝ)*B*R^2*N^2/e + (F:ℝ)*B^2*R^5*N*Real.sqrt N) ≤ (H:ℝ)^(x.z-1591*r6ι) := by
  obtain ⟨hd,ho⟩ := long_exponents hx hs
  have hN := r6_from_eq h.n
  have hR := r6_from_eq h.r
  have h₁₀ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 10) (by norm_num)
  have hτ := hl.tau (H^10) ⟨by positivity,by norm_num⟩
  have hL := (r6_unit H).plus hl.log r6_ιpos.le le_rfl
  have h₀ := ((h₁₀.power 8).times (hτ.power 8)).times (hL.power 3)
  have h₁ := (((hf.times hb).times (hR.power 2)).times (hN.power 2)).over (r6_fit_e h he).1
  have h₂ := (((hf.times (hb.power 2)).times (hR.power 5)).times hN).times hN.root
  have h' := h₀.times (h₁.plus h₂ (c := x.z-1900*r6ι)
    (by norm_num; linarith only [hd]) (by norm_num; linarith only [ho]))
  exact (h'.raise (by norm_num; linarith only [r6_ιpos])).le

/-- Truncate the first Fourier sum, then pay for both auxiliary index sets. -/
theorem phys_sum_bound {P a j : ℕ} {A A₀ : ℕ → ℝ}
    (hp : R4Physical H P M N A₀ A) (hs : R4Scale H (r4X H N) Q D R)
    (hH : 64 ≤ H) (hg : R6DispRanges H M N Q D R (r6BoxU H))
    (h : R6Fit H M N Q D R (r5DispShort H N) x) (hl : R6Slow H k J)
    (ht : R6Rapid H j (r6BoxU H) (1/(H:ℝ)^2))
    (ha : (Real.log H)^a ≤ (H:ℝ)^r6ι)
    (T : Finset ℕ) (hT : T ⊆ r4Ds H D)
    (Z : ℕ → ℝ) (hz : ∀ e ∈ r4Aux H N, R6Up H (Z e) (x.z-1591*r6ι)) :
    let F := r6DispF N Q D (r4ZeroE H N)
    (∑ d ∈ T, ∑ e ∈ r4Aux H N, 2 *
      r5PhysCost (r5DispShort H N) H M N Q D R d e F j
        (r5DispU H N) (r5DispV J D R) (r6BoxU H) (Z e)) ≤ r4V0 H M N Q D a := by
  intro F
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  have hm := hn.trans_le hp.order
  have hN : N ≤ H := (Nat.le_mul_of_pos_left N hm).trans hp.upper
  have hR : R ≤ H := (Nat.le_mul_of_pos_left R (by decide : 0 < 2)).trans hg.rmax
  have he' := r4_zero_e_pos (by omega : 0 < H) N
  have hqd : Q*D ≤ H := ((Nat.le_mul_of_pos_right _ he').trans hg.qde).trans hN
  have hq := (Nat.le_mul_of_pos_right _ hs.dpos).trans hqd
  have hd := (Nat.le_mul_of_pos_left _ hs.qpos).trans hqd
  have hf := r6_fit_F h hg
  have hF : F ≤ H := Nat.cast_le.mp (by simpa only [Real.rpow_one] using (hf.raise x.f2).le)
  have hD := (r6_from_eq h.d).of_le (Nat.cast_nonneg (α := ℝ) T.card)
    (Nat.cast_le.mpr ((card_le_card hT).trans ((card_filter_le _ _).trans (r6_band_card D))))
  have hE := ((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times h.e').of_le
    (Nat.cast_nonneg (α := ℝ) (r4Aux H N).card) (by exact_mod_cast r5_bad_aux_card H N)
  have hsum := r6_sum_up hD fun d hd' => r6_sum_up hE fun e he =>
    r6_cost_phys hl h hf (hT hd') (hz e he)
  refine le_trans ?_ ((hsum.raise (b := x.v-740*r6ι)
    (by linarith only [r6_ιpos])).le.trans (r6_cost_pay h ha))
  exact sum_le_sum fun d _ => sum_le_sum fun e _ =>
    mul_le_mul_of_nonneg_left (r6_phys_reduced ht hH hm hs.rpos hq hd hR hN hF
      d e _ _ le_rfl) (by norm_num)

end FIGold.Price

end
end

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/MomentPayDefs.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
# The square with the requested Goldbach shift

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Part 015
(Apache-2.0, ff8607e35d06ec684a7780f05b7d294d93a72f90).
-/

noncomputable section
open Finset Goldbach.Dyadic2k.HighModulus
namespace FIGold

def momentP (s : Bool) (H L R e : ℕ) :=
  (r5PhysP s H R e).filter (fun r => Nat.Coprime L r.1 ∧ Nat.Coprime L r.2)

def momentSquare (s : Bool) (H L N R e F B : ℕ) (ξ : ℤ → ℕ × ℕ → ℂ) :=
  r3SecondExponentialSquare B 1 ((L:ℤ)*e) (Icc 1 F)
    (r3Congruent e (r5PhysU s N R e) (r5MS N)) (momentP s H L R e) ξ
    (fun v => r5Weight N v.2)

end FIGold

end
end

section

/- Supporting results from Goldbach-Proofs, Apache-2.0,
FouvryIwaniec1983GoldbachUpperBound34over9/MoveBranch.lean, revision
1ae6af015bac9668a93db12a399c1744c0722838. Regrouped and linked locally. -/
/-!
# Reduction to the square over the reduced moduli

The Mellin and Poisson estimates are taken from logtrusoul's
Dyadic2kLitHighModulusGhClosure, Parts 014-015 (Apache-2.0).
We restrict the paired sum to the support of the two right factors
before Cauchy-Schwarz. Both factors are then coprime to L.
-/

noncomputable section
namespace FIGold
open Goldbach.Dyadic2k.HighModulus Finset
open scoped FourierTransform SchwartzMap

theorem move_pairs_JJ (H L M N R d e : ℕ) (J : Finset ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    (∑ q ∈ J, r5Pairs H N R q d e A ell (r5GoodJJ L M (q*d))) =
      ∑ z ∈ r5JPoints H N R d e J, r5JTerm L M d A ell z := by
  simp only [r5JPoints, sum_filter, sum_product]
  refine sum_congr rfl fun q _ => ?_
  rw [r5Pairs]
  have h (F : ℕ × ℕ → ℂ) : (∑ x ∈ r4ZeroCoords H N R q d e, F x) =
      ∑ x ∈ Ioc N (2*N) ×ˢ r4Rs H R, if x ∈ r4ZeroCoords H N R q d e then F x else 0 := by
    rw [← sum_filter]
    congr 1
    ext x
    simp [r4ZeroCoords]
  simp_rw [h]
  simp only [sum_product, r5GoodJJ, r5JTerm]
  refine sum_congr rfl fun n _ => sum_congr rfl fun r _ => ?_
  split
  · rename_i hx
    refine sum_congr rfl fun b _ => sum_congr rfl fun w _ => ?_
    split_ifs <;> first | rfl | tauto | simp only [mul_zero]
  · rename_i hx
    simp [hx]

variable {H L M N R d e : ℕ} {s : Bool} {J : Finset ℕ}
theorem move_jterm (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (he : 0 < e) {u : R5Pair}
    (hu : u ∈ r5PhysS s H N R d e J) {r : ℕ × ℕ} (hr : r ∈ r5PhysP s H R e) :
    r5JTerm L M d A ell (r5Forget (u,r)) =
      r5PhysA s d A ell u * r5PhysC s d ell r *
        (r5Sharp L d e he (r5MS M) r5DispersionSchwartzTest M (u.outer d e) r -
        if u.n ≡ u.b [MOD u.q*d] then r5Zero d r5DispersionSchwartzTest M (u.outer d e) r else 0)
    := by
  have hw := ((r5_physS_iff _).mp hu).1.2.2.2
  obtain ⟨hr₁,hr₂⟩ := mem_product.mp (mem_filter.mp hr).1
  have h₁ := (mem_filter.mp (mem_filter.mp hr₁).1).2.1.pos
  have h₂ := Nat.mul_pos (r5_w_odd hw).pos (r5_w_odd hr₂).pos
  have h1 : (r.1:ℂ) ≠ 0 := by exact_mod_cast h₁.ne'
  have h2 : ((u.w*r.2:ℕ):ℂ) ≠ 0 := by exact_mod_cast h₂.ne'
  have hv : (if s then star (ell d u.w) else 1) * (if s then 1 else star (ell d r.2)) =
      star (ell d (u.w*r.2)) := by
    cases s
    · simp [r5W] at hw
      simp [hw]
    · simp [r5W] at hr₂
      simp [hr₂]
  simp only [r5JTerm,r5Forget,r4ZeroTerm, r5_JJ_unfold he _ _ h₁ h₂, star_div₀, star_mul,
    star_natCast, r5PhysA, r5PhysC]
  rw [← hv]
  field_simp

def moveResidual (s : Bool) (H L M N R d e : ℕ) (he : 0 < e)
    (J : Finset ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (t : ℤ) :=
  r5JResidual L M d e he (r5Branch d e (r5PhysS s H N R d e J) t)
    (momentP s H L R e) (r5PhysA s d A ell) (r5PhysC s d ell)

private theorem reduce_pairs {u : R5Pair} (hu : u ∈ r5PhysS s H N R d e J)
    (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (hv : RightUnits L ell) (he : 0 < e) :
    (∑ r ∈ r5Mask (u.outer d e) (r5PhysP s H R e), r5JTerm L M d A ell (r5Forget (u,r))) =
      ∑ r ∈ r5Mask (u.outer d e) (momentP s H L R e), r5JTerm L M d A ell (r5Forget (u,r)) := by
  symm
  refine sum_subset (filter_subset_filter _ (filter_subset _ _)) fun r hr hbad => ?_
  have h := (mem_filter.mp hr).1
  rw [move_jterm A ell he hu h]
  have hzero : r5PhysC s d ell r = 0 := by
    by_contra hne
    apply hbad
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨h,hv d r.1 (left_ne_zero_of_mul hne),?_⟩,(mem_filter.mp hr).2⟩
    by_cases hs : s = true
    · have hw := (mem_product.mp (mem_filter.mp h).1).2
      simp [r5W,hs] at hw
      rw [hw]
      exact Nat.coprime_one_right _
    · apply hv d _
      intro hz
      simp [r5PhysC,hs,hz] at hne
  rw [hzero,mul_zero,zero_mul]

theorem move_good_signed (s : Bool) (H L M N R d : ℕ) (he : 0 < e) (J : Finset ℕ)
    (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ)
    (hv : RightUnits L ell) (hc : ∀ q ∈ J, Nat.Coprime L (q*d)) :
    (∑ q ∈ J, r5Pairs H N R q d e A ell (r5GoodJJ L M (q*d))) =
      moveResidual s H L M N R d e he J A ell 1 +
        moveResidual s H L M N R d e he J A ell (-1) := by
  rw [move_pairs_JJ,r5_phys_reindex s,moveResidual,moveResidual,← r5_residual_split,
    r5Good,sum_filter]
  refine sum_congr rfl fun u hu => ?_
  rw [reduce_pairs hu A ell hv he]
  by_cases hm : u.n ≡ u.b [MOD u.q*d]
  · rw [ite_eq_left hm,mul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [move_jterm A ell he hu (mem_filter.mp (mem_filter.mp hr).1).1,ite_eq_left hm,mul_assoc]
  · rw [ite_eq_right hm]
    refine sum_eq_zero fun r hr => ?_
    have hr' := (mem_filter.mp hr).1
    have hz : r5Sharp L d e he (r5MS M) r5DispersionSchwartzTest M (u.outer d e) r = 0 := by
      by_contra h
      exact hm (r5_sharp_guard he _ _ _ u r (hc _ ((r5_physS_iff _).mp hu).1.1)
        (mem_filter.mp hr').2.1 (mem_filter.mp hr').2.2 h).1
    rw [move_jterm A ell he hu (mem_filter.mp hr').1,ite_eq_right hm,hz,sub_zero,mul_zero]

theorem move_branch_subset {Q : ℕ} (hJ : J ⊆ r4Band Q) (t : ℤ) :
    r5Branch d e (r5PhysS s H N R d e J) t ⊆ r5PhysBranch s H N Q R d e t := by
  apply image_mono
  apply filter_subset_filter
  apply filter_subset_filter
  intro u hu
  rw [r5_physS_iff] at hu ⊢
  exact ⟨⟨hJ hu.1.1,hu.1.2⟩,hu.2⟩

variable {Q D F B k : ℕ} {t : ℤ}
  {A : ℕ → ℝ} {ell : ℕ → ℕ → ℂ} {U V δ Z : ℝ}

theorem move_branch_estimate (hL : L ≤ H) (hJ : J ⊆ r4Band Q) (hm : 0 < M) (hn : 0 < N) (hq : 0 < Q) (hr : 0 < R)
    (hd : d ∈ r4Ds H D) (he : e ∈ r4Aux H N) (hs : s = true → e = 1)
    (hf : 2*N ≤ Q*D*r4ZeroE H N*F)
    (hk : 0 < δ) (hb : δ * r5LengthCap M Q D R ≤ B)
    (hu : 0 < U) (hv : 0 < V)
    (ha : ∀ n ∈ Ioc N (2*N), |A n| ≤ U) (hc : ∀ r ∈ r4Rs H R, ‖ell d r‖ ≤ V)
    (hz : ∀ ξ : ℤ → ℕ × ℕ → ℂ,
        (∀ j ∈ r3SignedFrequencies B, ∀ r ∈ momentP s H L R e, ‖ξ j r‖ ≤ 1) →
        momentSquare s H L N R e F B ξ ≤ Z)
    (ht : t = 1 ∨ t = -1) :
    ‖moveResidual s H L M N R d e (r4_aux_pos he) J A ell t‖ ≤
    r5PhysCost s H M N Q D R d e F k U V δ Z := by
  let S := r5Branch d e (r5PhysS s H N R d e J) t
  have hsub : S ⊆ r5PhysBranch s H N Q R d e t := move_branch_subset hJ t
  have h₀' := r5_phys_admissible (s := s) (R := R) hn hd he hf t
  have h (p : R3Outer) (hp : p ∈ S) := h₀' p (hsub hp)
  have hQ : 0 < (Q:ℝ)*r5WSize s R := by exact_mod_cast Nat.mul_pos hq (r5_wsize_pos s hr)
  have hR : 0 < (R:ℝ)*r5WSize (!s) R := by exact_mod_cast Nat.mul_pos hr (r5_wsize_pos (!s) hr)
  have hp (p : R3Outer) (h₁ : p ∈ S) : (Q:ℝ)*r5WSize s R / 2 ≤ (p.q:ℝ)*p.w :=
    (half_le_self hQ.le).trans (by exact_mod_cast (r5_phys_bounds (hsub h₁)).2.2.1)
  have hp' (r : ℕ × ℕ) (h₁ : r ∈ momentP s H L R e) : (R:ℝ)*r5WSize (!s) R ≤ (r.1:ℝ)*r.2 :=
    by exact_mod_cast (r5_physP_bounds (mem_filter.mp h₁).1).1
  have hslot (p : R3Outer) (h₁ : p ∈ S) : e = 1 ∨ p.w = 1 := by
    by_cases hx : s = true
    · exact Or.inl (hs hx)
    · have hw := (h _ h₁).hw
      exact Or.inr (by simpa [r5W,hx] using hw)
  have hvt (p : R3Outer) (h₁ : p ∈ S) : p.n*p.w ∈ r5PhysU s N R e ∧ p.b ∈ r5MS N := by
    obtain ⟨hv',hb',_⟩ := r5_phys_bounds (hsub h₁)
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hb'
    exact ⟨hv',mem_Ioc.mpr ⟨by omega,by omega⟩⟩
  have hx (p : R3Outer) (h₁ : p ∈ S) : p.n*p.w ≤ 4*N*r5WSize s R :=
    (mem_Icc.mp (mem_filter.mp (r5_phys_bounds (hsub h₁)).1).1).2
  have hα : 0 < U^2 * (if s then V else 1) := by split <;> positivity
  have hβ : 0 < V * (if s then 1 else V) := by split <;> positivity
  have h₀ : 0 ≤ r5LengthCap M Q D R := by unfold r5LengthCap; positivity
  refine (r5_paired_CS (Y := (H:ℝ)/((M:ℝ)*N)) (a := r5PhysA s d A ell) (c := r5PhysC s d ell)
    (mem_filter.mp (mem_filter.mp hd).1).2.1.pos (r4_aux_pos he) ht h L B
    r5_test_closed r5_test_norm (by exact_mod_cast hm) hR hQ (by positivity) hp
    (fun p h₁ => by
      have hl := (r5_phys_bounds (hsub h₁)).2.2.2.2.2
      have hh : (L:ℝ) ≤ H := Nat.cast_le.mpr hL
      rw [abs_of_nonneg (by positivity)]
      gcongr) hp' (fun _ h₁ => (r5_physP_bounds (mem_filter.mp h₁).1).2.2.2.1)
    hα hβ (fun _ h₁ => r5_physA_bound hu ha hc (hsub h₁)) (fun _ h₁ => r5_physC_bound hv hc (mem_filter.mp h₁).1)
    hslot _ _ hvt hx (fun v => r5Weight N v.2) (fun _ _ => r5_weight_nonneg _ _)
    (fun _ h₁ => r5_weight_one_Ioc hn (r5_phys_bounds (hsub h₁)).2.1) hz
    (r5MS M) (r5_sample_support hm) k hk h₀ hb (fun _ h₁ _ h₂ => r5_length_cap hd (hsub h₁) (mem_filter.mp h₂).1)).trans ?_
  unfold r5PhysCost
  rw [show U^2 * (if s then V else 1) * (V * (if s then 1 else V)) = U^2 * V^2 by
      split <;> ring]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
  have hcard : (momentP s H L R e).card ≤ (r5PhysP s H R e).card :=
    card_le_card (filter_subset _ _)
  have ht' : 0 ≤ r3TailCost r5DispersionSchwartzTest k 1 (r5LengthCap M Q D R) δ := by
    unfold r3TailCost
    refine mul_nonneg ?_ (tsum_nonneg fun _ => by positivity)
    have := apply_nonneg (SchwartzMap.seminorm ℝ (k+2) 0) (𝓕 r5DispersionSchwartzTest)
    positivity
  unfold r5TruncCost
  gcongr

theorem move_cost_of_branch (s : Bool) (k L M N Q D R : ℕ)
    (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (E : ℕ → ℕ → ℝ) (hv : RightUnits L ell) :
    let H : ℕ := 2^k
    (∀ d ∈ dBand H L D, ∀ e, ∀ (he : e ∈ r4Aux H N), ∀ t : ℤ, t = 1 ∨ t = -1 →
      ‖moveResidual s H L M N R d e (r4_aux_pos he) (qBand L Q) A ell t‖ ≤ E d e) →
    goodCost H L M N Q D R A ell ≤
      ∑ d ∈ dBand H L D, ∑ e ∈ r4Aux H N, 2 * E d e := by
  intro H h
  let f (q d e : ℕ) := r5Pairs H N R q d e A ell (r5GoodJJ L M (q*d))
  have heq (q d : ℕ) : (∑ e ∈ (r4Aux H N).filter (fun e => (q*d).Coprime e), (f q d e).re) =
      ∑ e ∈ r4Aux H N, (f q d e).re := by
    rw [sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases hm : (q*d).Coprime e
    · rw [ite_eq_left hm]
    · rw [ite_eq_right hm]
      unfold f
      rw [r5_pairs_aux_zero hm,Complex.zero_re]
  change (∑ q ∈ qBand L Q, ∑ d ∈ dBand H L D, ∑ e ∈ (r4Aux H N).filter (fun e => (q*d).Coprime e),
    (f q d e).re) ≤ _
  simp_rw [heq]
  rw [sum_comm]
  refine sum_le_sum fun d hd => ?_
  rw [sum_comm]
  refine sum_le_sum fun e he => ?_
  rw [← Complex.re_sum]
  unfold f
  have hcop : ∀ q ∈ qBand L Q, Nat.Coprime L (q*d) := fun q hq =>
    Nat.coprime_mul_iff_right.mpr ⟨(mem_filter.mp hq).2,(mem_filter.mp hd).2⟩
  rw [move_good_signed s H L M N R d (r4_aux_pos he) (qBand L Q) A ell hv hcop,
    Complex.add_re,two_mul]
  exact add_le_add ((Complex.re_le_norm _).trans (h _ hd _ he 1 (Or.inl rfl)))
    ((Complex.re_le_norm _).trans (h _ hd _ he (-1) (Or.inr rfl)))

theorem good_cost_of_square {k L J P M N Q D R F B : ℕ} {A₀ A : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}
    {δ : ℝ} (j : ℕ) (Z : ℕ → ℝ)
    (hp : R4Physical (2^k) P M N A₀ A)
    (hsc : R4Scale (2^k) (r4X (2^k) N) Q D R)
    (hv : R4Lambda J D R (2^k) ell)
    (hc : RightUnits L ell)
    (hl : L ≤ 2^k)
    (hf : 2*N ≤ Q*D*r4ZeroE (2^k) N*F)
    (hk : 0 < δ) (hb : δ * r5LengthCap M Q D R ≤ B) :
    let H : ℕ := 2^k
    let s := r5DispShort H N
    (∀ e ∈ r4Aux H N, ∀ ξ : ℤ → ℕ × ℕ → ℂ,
        (∀ n ∈ r3SignedFrequencies B, ∀ r ∈ momentP s H L R e, ‖ξ n r‖ ≤ 1) →
        momentSquare s H L N R e F B ξ ≤ Z e) →
    goodCost H L M N Q D R A ell ≤
      ∑ d ∈ dBand H L D, ∑ e ∈ r4Aux H N,
        2*r5PhysCost s H M N Q D R d e F j (r5DispU H N) (r5DispV J D R) δ (Z e) := by
  intro H s hz
  refine move_cost_of_branch s k L M N Q D R A ell
    (fun d e => r5PhysCost s H M N Q D R d e F j (r5DispU H N) (r5DispV J D R) δ (Z e)) hc ?_
  intro d hd e he t ht
  have hd' := (mem_filter.mp hd).1
  have hu : 0 < r5DispU H N := by unfold r5DispU; positivity
  have hv' : 0 < r5DispV J D R := by unfold r5DispV; positivity
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  exact move_branch_estimate (H := H) hl (filter_subset _ _) (hn.trans_le hp.order) hn hsc.qpos hsc.rpos hd' he
    (r5_disp_short_aux he) hf hk hb hu hv' (r5_coefA hp) (r5_coefC hv hd') (hz _ he) ht

end FIGold

end
end
