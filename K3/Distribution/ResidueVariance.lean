import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part012

/-! # The fixed congruence in the short variable of Appendix A

The variance after selecting one reduced class modulo D is at most the
unrestricted variance modulo qD, for q coprime to D. A constant on the
whole set of units restricts to a constant on the selected fibre.
-/

noncomputable section
open Finset Goldbach.Dyadic2k.HighModulus
open scoped Classical
namespace K3.Distribution

variable {q D c : ℕ}

theorem variance_min [NeZero q] (f : (ZMod q)ˣ → ℂ) (z : ℂ) :
    ablClassVariance f ≤ ∑ u, ‖f u - z‖ ^ 2 := by
  let d := ablClassMean f - z
  have e : ∑ u, ((f u - ablClassMean f) * (starRingEnd ℂ) d).re = 0 := by
    rw [← Complex.re_sum, ← sum_mul, abl_sum_sub_classMean, zero_mul, Complex.zero_re]
  have h (u : (ZMod q)ˣ) : ‖f u - z‖ ^ 2 = ‖f u - ablClassMean f‖ ^ 2 + ‖d‖ ^ 2 +
      2 * ((f u - ablClassMean f) * (starRingEnd ℂ) d).re := by
    rw [show f u - z = (f u - ablClassMean f) + d by unfold d; ring,
      Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
  simp_rw [h]
  rw [sum_add_distrib, ← mul_sum, e, mul_zero, add_zero, sum_add_distrib]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

private def liftUnit (h : q.Coprime D) (hc : c.Coprime D) (u : (ZMod q)ˣ) : (ZMod (q*D))ˣ :=
  ((Prod.isUnit_iff.mpr (And.intro u.isUnit ((ZMod.isUnit_iff_coprime c D).mpr hc)) :
    IsUnit ((u : ZMod q), (c : ZMod D))).map (ZMod.chineseRemainder h).symm).unit

private theorem crt_lift (h : q.Coprime D) (hc : c.Coprime D) (u : (ZMod q)ˣ) :
    ZMod.chineseRemainder h (liftUnit h hc u : ZMod (q*D)) = ((u : ZMod q), (c : ZMod D)) := by
  rw [liftUnit, IsUnit.unit_spec, RingEquiv.apply_symm_apply]

private theorem lift_injective (h : q.Coprime D) (hc : c.Coprime D) :
    Function.Injective (liftUnit h hc) := by
  intro u v huv
  have he := crt_lift h hc u
  rw [huv, crt_lift] at he
  exact Units.ext (congrArg Prod.fst he.symm)

private theorem eq_lift (h : q.Coprime D) (hc : c.Coprime D) (u : (ZMod q)ˣ) (n : ℕ) :
    (n : ZMod (q*D)) = liftUnit h hc u ↔ (n : ZMod q) = u ∧ n % D = c % D := by
  rw [← (ZMod.chineseRemainder h).injective.eq_iff, map_natCast, crt_lift]
  change ((n:ZMod q), (n:ZMod D)) = ((u : ZMod q), (c:ZMod D)) ↔ _
  rw [Prod.mk.injEq]
  exact and_congr Iff.rfl (ZMod.natCast_eq_natCast_iff n c D)

def select (D c : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ := if n % D = c % D then a n else 0

theorem variance_select (h : q.Coprime D) (hc : c.Coprime D)
    (hq : 0 < q) (hp : 0 < D) (I : Finset ℕ) (a : ℕ → ℂ) :
    hbClassVar q I (select D c a) ≤ hbClassVar (q*D) I a := by
  let : NeZero q := ⟨hq.ne'⟩
  let : NeZero D := ⟨hp.ne'⟩
  let f := ablUnitClassMass (s := q*D) I a
  let g := ablUnitClassMass (s := q) I (select D c a)
  have hg (u : (ZMod q)ˣ) : g u = f (liftUnit h hc u) := by
    refine sum_congr rfl fun n _ => ?_
    simp only [eq_lift, select, ite_and]
  rw [hbClassVar,dite_eq_left hq,hbClassVar,dite_eq_left (Nat.mul_pos hq hp)]
  refine (variance_min g (ablClassMean f)).trans ?_
  simp_rw [hg]
  rw [← sum_image (s:=univ) (f:=fun v => ‖f v - ablClassMean f‖ ^ 2) (lift_injective h hc).injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

/-- The image of a band of moduli under q ↦ qD fits a band of the same
aspect ratio. The only extra length used here is D. -/
theorem restricted_bdh {H N Y r b : ℕ} {a : ℕ → ℂ} (hp : 0 < D) (hc : c.Coprime D)
    (hb : R4BDHAt H N 8 4 b (1/1000000) a)
    (hy : 0 < Y) (hw : (↑(Y*D:ℕ):ℝ) * (H:ℝ)^(1/1000000:ℝ) ≤ N)
    (hr : 0 < r) (hr' : r ≤ H) (S : Finset ℕ)
    (hs : ∀ q ∈ S, Y ≤ q ∧ q ≤ 8*Y ∧ q.Coprime D) :
    ∑ q ∈ S, hbClassVar q (Ioc N (2*N)) (hbMasked r (select D c a)) ≤
      (N:ℝ)^2 / (Real.log H)^b := by
  have he : hbMasked r (select D c a) = select D c (hbMasked r a) := by
    funext n
    simp only [select,hbMasked]
    split_ifs <;> rfl
  rw [he]
  have hi : Function.Injective (fun q : ℕ => q*D) := fun _ _ e => Nat.eq_of_mul_eq_mul_right hp e
  have hband (v) (h : v ∈ S.image (· * D)) : Y*D ≤ v ∧ v ≤ 8*(Y*D) := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    rw [← mul_assoc]
    exact ⟨Nat.mul_le_mul_right D (hs q hq).1,Nat.mul_le_mul_right D (hs q hq).2.1⟩
  have hv := hb _ _ (Nat.mul_pos hy hp) hw hr hr' _ hband
  rw [sum_image hi.injOn] at hv
  refine le_trans (sum_le_sum ?_) hv
  intro q hq
  have hpos := hy.trans_le (hs q hq).1
  have hprod := Nat.mul_pos hpos hp
  have hone : (1:ℝ) ≤ ((q*D).divisors.card:ℝ) := by
    exact_mod_cast card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hprod.ne'⟩
  exact (variance_select (hs q hq).2.2 hc hpos hp _ _).trans
    (le_mul_of_one_le_left (r4_hb_variance_nonneg _ _ _) (one_le_pow₀ hone))

end K3.Distribution
end
