import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SecondCore

/- UnitFiberLift -/
section

/-! Lifting a linear congruence and an additive character through a divisor of the modulus. -/

noncomputable section
namespace BB.Second.Fiber
open Finset

theorem descend_eq {c e q : ℕ} [NeZero c] (hc : c = e * q) (z n : ℤ) :
    (e : ZMod c) * (z : ZMod c) = (n : ZMod c) ↔
      (e : ℤ) ∣ n ∧ (z : ZMod q) = ((n / e : ℤ) : ZMod q) := by
  have he : (e : ℤ) ≠ 0 := by
    have : e ≠ 0 := left_ne_zero_of_mul (hc ▸ NeZero.ne c)
    exact_mod_cast this
  rw [← Int.cast_natCast, ← Int.cast_mul, ZMod.intCast_eq_intCast_iff_dvd_sub,
    ZMod.intCast_eq_intCast_iff_dvd_sub, hc, Nat.cast_mul]
  have aux (h : (e : ℤ) ∣ n) :
      (e : ℤ) * q ∣ n - e * z ↔ (q : ℤ) ∣ n / e - z := by
    rw [← mul_dvd_mul_iff_left (b := (q : ℤ)) he, mul_sub, Int.mul_ediv_cancel' h]
  constructor
  · intro h
    have h' := (dvd_sub_left (dvd_mul_right (e : ℤ) z)).mp
      (dvd_trans (dvd_mul_right _ _) h)
    exact ⟨h', (aux h').mp h⟩
  · rintro ⟨h, h'⟩
    exact (aux h).mpr h'

theorem descend_char {c e q : ℕ} [NeZero c] [NeZero q] (hc : c = e * q) (z : ℤ) :
    ZMod.stdAddChar ((e : ZMod c) * (z : ZMod c)) = ZMod.stdAddChar (z : ZMod q) := by
  rw [← Int.cast_natCast, ← Int.cast_mul, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  have he : e ≠ 0 := left_ne_zero_of_mul (hc ▸ NeZero.ne c)
  have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he
  rw [hc, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  congr 1
  field_simp

private theorem lift_sum {q b u : ℕ} [NeZero q] [NeZero b] [NeZero u]
    (hq : q = u * b) (F : ZMod q → ℂ) :
    ∑ x, F x = ∑ j : ZMod b, ∑ t : ZMod u, F ((j.val : ZMod q) + (b : ZMod q) * (t.val : ZMod q)) := by
  let f : ZMod b × ZMod u → ZMod q := fun p => ↑p.1.val + b * (p.2.val : ZMod q)
  have hf : Function.Bijective f := by
    refine (Fintype.bijective_iff_surjective_and_card f).mpr ⟨?_, ?_⟩
    · intro x
      have hxb : x.val % b < b := Nat.mod_lt _ (NeZero.pos _)
      have hxu : x.val / b < u := (Nat.div_lt_iff_lt_mul (NeZero.pos _)).mpr
        ((ZMod.val_lt x).trans_eq hq)
      refine ⟨(↑(x.val % b), ↑(x.val / b)), ?_⟩
      dsimp [f]
      rw [ZMod.val_natCast_of_lt hxb, ZMod.val_natCast_of_lt hxu, ← Nat.cast_mul,
        ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]
    · rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, hq, mul_comm]
  rw [← Fintype.sum_bijective f hf (fun p => F (f p)) F (fun _ => rfl),
    Fintype.sum_prod_type]

private theorem ortho (u : ℕ) [NeZero u] (m : ℤ) :
    (∑ t : ZMod u, ZMod.stdAddChar ((m : ZMod u) * t)) =
      if (u : ℤ) ∣ m then (u : ℂ) else 0 := by
  simp only [← CharP.intCast_eq_zero_iff (ZMod u)]
  split_ifs with h
  · simp [h, ZMod.card, AddChar.map_zero_eq_one]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar u h)

private theorem cast_unit {b : ℕ} (y : ℤ) (hy : Nat.Coprime y.natAbs b) :
    IsUnit (y : ZMod b) := by
  have h : IsUnit ((|y| : ℤ) : ZMod b) := by
    rw [← Int.natCast_natAbs, Int.cast_natCast]
    exact (ZMod.isUnit_iff_coprime _ _).mpr hy
  rcases le_total 0 y with hp | hm
  · rwa [abs_of_nonneg hp] at h
  · rw [abs_of_nonpos hm, Int.cast_neg] at h
    simpa using h.neg

def full (q D : ℕ) [NeZero q] (n m Y : ℤ) : ℂ :=
  ∑ x : ZMod q, if (D : ZMod q) * Y * x = (n : ZMod q)
    then ZMod.stdAddChar ((m : ZMod q) * x) else 0

private theorem inner_sum {q b u : ℕ} [NeZero q] [NeZero b] [NeZero u]
    (hq : q = u * b) (D : ℕ) (n m y : ℤ) (j : ZMod b) :
    (∑ t : ZMod u,
      if (D : ZMod q) * ((↑u * y : ℤ) : ZMod q) *
          ((j.val : ZMod q) + (b : ZMod q) * (t.val : ZMod q)) = (n : ZMod q)
      then ZMod.stdAddChar ((m : ZMod q) * ((j.val : ZMod q) + (b : ZMod q) * (t.val : ZMod q)))
      else 0) =
    (if (u : ℤ) ∣ m then (u : ℂ) else 0) *
      (if (u : ℤ) ∣ n ∧ (D : ZMod b) * (y : ZMod b) * j = ((n / u : ℤ) : ZMod b)
        then ZMod.stdAddChar ((m : ZMod q) * (j.val : ZMod q)) else 0) := by
  rw [← ortho, sum_mul]
  refine sum_congr rfl fun t _ => ?_
  have lin : (D : ZMod q) * ((↑u * y : ℤ) : ZMod q) *
        ((j.val : ZMod q) + (b : ZMod q) * (t.val : ZMod q)) =
      (u : ZMod q) * (((D : ℤ) * y * (j.val + (b : ℤ) * t.val) : ℤ) : ZMod q) := by
    push_cast
    ring
  have shift : (m : ZMod q) * ((b : ZMod q) * (t.val : ZMod q)) =
      (b : ZMod q) * ((m * t.val : ℤ) : ZMod q) := by
    push_cast
    ring
  rw [lin, mul_add (m : ZMod q), shift, AddChar.map_add_eq_mul, descend_char (hq.trans (mul_comm u b))]
  simp only [descend_eq hq]
  simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, ZMod.natCast_self,
    zero_mul, add_zero, ZMod.natCast_zmod_val, mul_ite, mul_zero]
  rw [mul_comm (ZMod.stdAddChar ((m : ZMod q) * (j.val : ZMod q)))]

private theorem full_reduced {b : ℕ} [NeZero b] {D : ℕ} (hD : D.Coprime b)
    (n m y : ℤ) (hy : y.natAbs.Coprime b) :
    full b D n m y = phase b (n * m) ((D : ℤ) * y) := by
  let d := (D : ZMod b) * (y : ZMod b)
  have hd : IsUnit d := ((ZMod.isUnit_iff_coprime _ _).mpr hD).mul (cast_unit _ hy)
  have hi (j : ZMod b) : d * j = (n : ZMod b) ↔ j = (n : ZMod b) * d⁻¹ := by
    constructor
    · intro h
      rw [← h, mul_comm d j, mul_assoc, ZMod.mul_inv_of_unit _ hd, mul_one]
    · intro h
      rw [h, mul_left_comm, ZMod.mul_inv_of_unit _ hd, mul_one]
  unfold full
  simp only [show (D : ZMod b) * (y : ZMod b) = d from rfl, hi, Fintype.sum_ite_eq']
  rw [phase_eq, Int.cast_mul, Int.cast_mul, Int.cast_natCast]
  dsimp [d]
  congr 1
  ring

theorem full_lift {q b u : ℕ} [NeZero q] [NeZero b] [NeZero u] (hq : q = u * b)
    {D : ℕ} (hD : D.Coprime b) (n m y : ℤ) (hy : y.natAbs.Coprime b) :
    full q D n m (u * y) =
      if (u : ℤ) ∣ m ∧ (u : ℤ) ∣ n
      then (u : ℂ) * phase b (n / u * (m / u)) ((D : ℤ) * y) else 0 := by
  unfold full
  rw [lift_sum hq]
  simp only [inner_sum hq, ← mul_sum]
  by_cases hm : (u : ℤ) ∣ m
  · have red (j : ZMod b) :
        ZMod.stdAddChar ((m : ZMod q) * (j.val : ZMod q)) =
          ZMod.stdAddChar (((m / u : ℤ) : ZMod b) * j) := by
      have h : (m : ZMod q) * (j.val : ZMod q) =
          (u : ZMod q) * ((m / u * j.val : ℤ) : ZMod q) := by
        rw [← Int.cast_natCast u, ← Int.cast_mul, ← mul_assoc, Int.mul_ediv_cancel' hm,
          Int.cast_mul, Int.cast_natCast]
      rw [h, descend_char hq, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    by_cases hn : (u : ℤ) ∣ n
    · simp only [hm, hn, true_and, ite_true, red]
      rw [← full_reduced hD _ _ _ hy]
      rfl
    · simp [hm, hn]
  · simp [hm]

end BB.Second.Fiber
end

end

/- UnitFiberSieve -/
section

/-! Möbius inversion on the unit classes and reduction to a full residue sum. -/

noncomputable section
namespace BB.Second.Fiber
open Finset

private theorem unit_weight {c : ℕ} [NeZero c] (x : ZMod c) :
    (∑ e ∈ c.divisors.filter (· ∣ x.val), (ArithmeticFunction.moebius e : ℂ)) =
      if x.val.Coprime c then 1 else 0 := by
  have he : c.divisors.filter (· ∣ x.val) = (x.val.gcd c).divisors := by
    ext e
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, NeZero.ne c,
      (Nat.gcd_pos_of_pos_right x.val (NeZero.pos c)).ne', ne_eq, not_false_eq_true, true_and,
      and_comm]
  rw [he, ← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
    ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  simp only [Nat.coprime_iff_gcd_eq_one, Int.cast_ite, Int.cast_zero, Int.cast_one]

theorem sift {c : ℕ} [NeZero c] (F : ZMod c → ℂ) :
    ∑ x : (ZMod c)ˣ, F x =
      ∑ e ∈ c.divisors, (ArithmeticFunction.moebius e : ℂ) *
        ∑ x : ZMod c with e ∣ x.val, F x := by
  calc
    _ = ∑ x : ZMod c with x.val.Coprime c, F x := by
      refine sum_bij (fun x _ => (x : ZMod c)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro x _
        refine mem_filter.mpr ⟨mem_univ _, (ZMod.isUnit_iff_coprime _ _).mp ?_⟩
        rw [ZMod.natCast_zmod_val]
        exact x.isUnit
      · exact fun _ _ _ _ h => Units.ext h
      · intro x hx
        obtain ⟨_, h⟩ := mem_filter.mp hx
        exact ⟨ZMod.unitOfCoprime x.val h, mem_univ _, ZMod.natCast_zmod_val x⟩
    _ = ∑ x : ZMod c, (∑ e ∈ c.divisors.filter (· ∣ x.val),
          (ArithmeticFunction.moebius e : ℂ)) * F x := by
      rw [sum_filter]
      simp only [unit_weight, ite_mul, one_mul, zero_mul]
    _ = _ := by
      simp only [sum_filter, sum_mul, mul_sum, mul_ite, ite_mul, zero_mul, mul_zero]
      rw [sum_comm]

private theorem mult_reindex {c e q : ℕ} [NeZero c] [NeZero q]
    (hc : c = e * q) (F : ZMod c → ℂ) :
    (∑ x : ZMod c with e ∣ x.val, F x) =
      ∑ y : ZMod q, F ((e : ZMod c) * (y.val : ZMod c)) := by
  have he : 0 < e := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hc ▸ NeZero.ne c))
  have hval (y : ZMod q) : ((e : ZMod c) * (y.val : ZMod c)).val = e * y.val := by
    rw [← Nat.cast_mul]
    apply ZMod.val_natCast_of_lt
    exact (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt y) he).trans_eq hc.symm
  symm
  refine sum_bij (fun y _ => ((e : ZMod c) * (y.val : ZMod c))) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro y _
    exact mem_filter.mpr ⟨mem_univ _, by rw [hval]; exact dvd_mul_right _ _⟩
  · intro x _ y _ h
    have hxy := congrArg ZMod.val h
    rw [hval, hval] at hxy
    exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left he hxy)
  · intro x hx
    have hlt : x.val / e < q := (Nat.div_lt_iff_lt_mul he).mpr
      ((ZMod.val_lt x).trans_eq (hc.trans (mul_comm _ _)))
    refine ⟨↑(x.val / e), mem_univ _, ?_⟩
    rw [ZMod.val_natCast_of_lt hlt, ← Nat.cast_mul,
      Nat.mul_div_cancel' (mem_filter.mp hx).2, ZMod.natCast_zmod_val]

theorem mult_reduce {c e q : ℕ} [NeZero c] [NeZero q] (hc : c = e * q)
    (D : ℕ) (n m Y : ℤ) :
    (∑ x : ZMod c with e ∣ x.val, if (D : ZMod c) * Y * x = (n : ZMod c)
      then ZMod.stdAddChar ((m : ZMod c) * x) else 0) =
      if (e : ℤ) ∣ n then full q D (n / e) m Y else 0 := by
  have distribute (F : ZMod q → ℂ) :
      (if (e : ℤ) ∣ n then ∑ y, F y else 0) =
       ∑ y, if (e : ℤ) ∣ n then F y else 0 := by
    rw [sum_ite_irrel, sum_const_zero]
  rw [mult_reindex hc, full, distribute]
  refine sum_congr rfl fun y _ => ?_
  have heq : (D : ZMod c) * (Y : ZMod c) * ((e : ZMod c) * y.val) =
      (e : ZMod c) * (((D : ℤ) * Y * y.val : ℤ) : ZMod c) := by
    push_cast
    ring
  have hphase : (m : ZMod c) * ((e : ZMod c) * y.val) =
      (e : ZMod c) * ((m * y.val : ℤ) : ZMod c) := by
    push_cast
    ring
  rw [heq, hphase, descend_char hc]
  simp only [descend_eq hc, ite_and]
  simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]

end BB.Second.Fiber
end

end

/- UnitFiber -/
section

/-! Exact evaluation of the additive character sum on a linear fiber of the unit group. -/

noncomputable section
namespace BB.Second
open Finset

namespace Fiber

private theorem gcd_iff {q : ℕ} [NeZero q] (Y : ℤ) (u : ℕ) :
    (u ∣ q ∧ (u : ℤ) ∣ Y ∧ (Y / u).natAbs.Coprime (q / u)) ↔ u = Y.natAbs.gcd q := by
  constructor
  · rintro ⟨huq, huY, hco⟩
    rw [Int.natAbs_ediv_of_dvd huY, Int.natAbs_natCast, Nat.coprime_iff_gcd_eq_one] at hco
    have h := Nat.gcd_mul_left u (Y.natAbs / u) (q / u)
    rw [Nat.mul_div_cancel' huq, Nat.mul_div_cancel' (Int.natCast_dvd.mp huY), hco, mul_one] at h
    exact h.symm
  · rintro rfl
    have h := Int.natCast_dvd.mpr (Nat.gcd_dvd_left Y.natAbs q)
    refine ⟨Nat.gcd_dvd_right _ _, h, ?_⟩
    rw [Int.natAbs_ediv_of_dvd h, Int.natAbs_natCast]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ (NeZero.pos _))

theorem full_eq {q D : ℕ} [NeZero q] (hD : D.Coprime q)
    (n : ℤ) {m : ℤ} (hm : m ≠ 0) (Y : ℤ) :
    full q D n m Y = ∑ v ∈ m.natAbs.divisors,
      if v ∣ q ∧ (v : ℤ) ∣ n ∧ (v : ℤ) ∣ Y ∧ (Y / v).natAbs.Coprime (q / v) then
        (v : ℂ) * phase (q / v) (n / v * (m / v)) ((D : ℤ) * (Y / v)) else 0 := by
  let u := Y.natAbs.gcd q
  obtain ⟨huq, huY, hco⟩ := (gcd_iff (q := q) Y u).mpr rfl
  have hq := (Nat.mul_div_cancel' huq).symm
  have : NeZero u := ⟨left_ne_zero_of_mul (hq ▸ NeZero.ne q)⟩
  have : NeZero (q / u) := ⟨right_ne_zero_of_mul (show u * (q / u) ≠ 0 by
    rw [← hq]
    exact NeZero.ne q)⟩
  have h := full_lift hq (hD.of_dvd_right (Nat.div_dvd_of_dvd huq)) n m (Y / u) hco
  rw [Int.mul_ediv_cancel' huY] at h
  rw [h]
  have heq (v : ℕ) :
      (v ∣ q ∧ (v : ℤ) ∣ n ∧ (v : ℤ) ∣ Y ∧ (Y / v).natAbs.Coprime (q / v)) ↔
        (v = u ∧ (v : ℤ) ∣ n) := by
    rw [show v = u ↔ _ from (gcd_iff (q := q) Y v).symm]
    tauto
  have hm' : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm
  simp only [heq]
  simp only [ite_and, sum_ite_eq']
  simp only [Nat.mem_divisors, hm', ne_eq, not_false_eq_true,
    and_true, Int.natCast_dvd]

end Fiber

theorem fiber_eq {c D : ℕ} [NeZero c] (hD : Nat.Coprime D c)
    {n m : ℤ} (hn : n ≠ 0) (hm : m ≠ 0) (Y : ℤ) :
    (∑ x : (ZMod c)ˣ, if (D:ZMod c)*Y*(x:ZMod c)=(n:ZMod c)
      then ZMod.stdAddChar ((m:ZMod c)*(x:ZMod c)) else 0) =
    ∑ e ∈ n.natAbs.divisors, ∑ u ∈ m.natAbs.divisors,
      if e*u ∣ c ∧ (↑(e*u:ℕ) : ℤ) ∣ n ∧ (u:ℤ) ∣ Y ∧
          Nat.Coprime (Y / u).natAbs (c / (e*u))
      then (ArithmeticFunction.moebius e:ℂ) * (u:ℂ) *
        phase (c / (e*u)) (n / ↑(e*u:ℕ) * (m / u)) ((D:ℤ)*(Y / u))
      else 0 := by
  rw [Fiber.sift (fun x : ZMod c => if (D : ZMod c) * Y * x = (n : ZMod c)
    then ZMod.stdAddChar ((m : ZMod c) * x) else 0)]
  refine sum_congr_of_eq_on_inter ?_ ?_ ?_
  · intro e he he'
    have hc := Nat.dvd_of_mem_divisors he
    have hne : ¬ (e : ℤ) ∣ n := fun h =>
      he' (Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp h, Int.natAbs_ne_zero.mpr hn⟩)
    have : NeZero (c / e) := ⟨right_ne_zero_of_mul (show e * (c / e) ≠ 0 by
      rw [Nat.mul_div_cancel' hc]
      exact NeZero.ne c)⟩
    rw [Fiber.mult_reduce (Nat.mul_div_cancel' hc).symm, ite_eq_right hne, mul_zero]
  · intro e _ he
    refine sum_eq_zero fun u _ => ?_
    apply ite_eq_right
    intro h
    exact he (Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_right _ u) h.1, NeZero.ne c⟩)
  · intro e he he'
    have hc := Nat.dvd_of_mem_divisors he
    have hen := Nat.dvd_of_mem_divisors he'
    have hd := Int.natCast_dvd.mpr hen
    have : NeZero (c / e) := ⟨right_ne_zero_of_mul (show e * (c / e) ≠ 0 by
      rw [Nat.mul_div_cancel' hc]
      exact NeZero.ne c)⟩
    rw [Fiber.mult_reduce (Nat.mul_div_cancel' hc).symm, ite_eq_left hd,
      Fiber.full_eq (hD.of_dvd_right (Nat.div_dvd_of_dvd hc)) _ hm, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    have hdiv : (u : ℤ) ∣ n / e ↔ ((e * u : ℕ) : ℤ) ∣ n := by
      rw [Int.natCast_dvd, Int.natAbs_ediv_of_dvd hd, Int.natAbs_natCast, Int.natCast_dvd,
        Nat.dvd_div_iff_mul_dvd hen]
    simp only [mul_ite, mul_zero, Nat.dvd_div_iff_mul_dvd hc, hdiv, Nat.div_div_eq_div_mul,
      Int.ediv_ediv_of_nonneg (show 0 ≤ (e : ℤ) by positivity), Nat.cast_mul, mul_assoc]

end BB.Second
end

end
