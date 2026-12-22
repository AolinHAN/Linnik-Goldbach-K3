import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SecondCore

/- DualCRTReciprocal -/
section

/-! Splitting a complete additive character by a Bézout identity also
gives the reciprocal phase with the sign of a possibly negative label. -/

open Goldbach.Dyadic2k.HighModulus
noncomputable section
namespace BB.Second

private theorem dual_std_exp (d : ℕ) [NeZero d] (z : ℤ) :
    ZMod.stdAddChar (z : ZMod d) = crossCuspExp ((z:ℝ) / d) := by
  rw [ZMod.stdAddChar_coe, crossCuspExp, Complex.ofReal_div, Complex.ofReal_intCast,
    Complex.ofReal_natCast, ← mul_div_assoc]

theorem dual_phase_split {r m : ℕ} [NeZero r] [NeZero m] (h : r.Coprime m) (z : ℤ) :
    crossCuspExp ((z:ℝ) / ((r*m:ℕ):ℝ)) = phase r z m * phase m z r := by
  obtain ⟨a,b,he⟩ := h.isCoprime
  have hi : (m : ZMod r)⁻¹ = (b : ZMod r) := by
    apply ZMod.inv_eq_of_mul_eq_one
    have h1 := congrArg (fun x : ℤ => (x : ZMod r)) he
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
      zero_add, Int.cast_one, mul_comm] using h1
  have hj : (r : ZMod m)⁻¹ = (a : ZMod m) := by
    apply ZMod.inv_eq_of_mul_eq_one
    have h1 := congrArg (fun x : ℤ => (x : ZMod m)) he
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
      Int.cast_one, add_zero, mul_comm] using h1
  have hr : 0 < (r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  have hm : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have he' : (a:ℝ)*r + (b:ℝ)*m = 1 := by exact_mod_cast he
  rw [phase_eq, phase_eq, Int.cast_natCast, Int.cast_natCast, hi, hj, ← Int.cast_mul,
    ← Int.cast_mul, dual_std_exp, dual_std_exp, Nat.cast_mul, Int.cast_mul, Int.cast_mul]
  have heq : (z:ℝ) / (r * m) = (z:ℝ)*b/r + (z:ℝ)*a/m := by
    field_simp
    linear_combination - (z:ℝ) * he'
  rw [heq]
  unfold crossCuspExp
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

theorem reciprocal {c s : ℕ} {y : ℤ}
    (hc : 0 < c) (hs : 0 < s) (hy : y ≠ 0) (h : Nat.Coprime c (s*y.natAbs)) (n : ℤ) :
    phase c n (s*y) = crossCuspExp ((n:ℝ)/(c*s*y)) * phase (s*y.natAbs) (-Int.sign y*n) c := by
  let : NeZero c := ⟨hc.ne'⟩
  have hmy : 0 < y.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hy)
  let : NeZero (s*y.natAbs) := ⟨(Nat.mul_pos hs hmy).ne'⟩
  have hi : (((s:ℤ)*y : ℤ) : ZMod c)⁻¹ =
      (y.sign : ZMod c) * (((s*y.natAbs:ℕ):ℤ) : ZMod c)⁻¹ := by
    apply ZMod.inv_eq_of_mul_eq_one
    rw [← mul_assoc, ← Int.cast_mul, show (s:ℤ)*y*y.sign = ((s*y.natAbs:ℕ):ℤ) by
      rw [mul_assoc, mul_comm y, Int.sign_mul_self, Nat.cast_mul], Int.cast_natCast]
    exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr h.symm)
  have he : phase c n (s*y) = phase c (y.sign*n) (s*y.natAbs:ℕ) := by
    rw [phase_eq, phase_eq, hi, Int.cast_mul]
    congr 1
    ring
  have he' : (n:ℝ)/(c*s*y) = ((y.sign*n:ℤ):ℝ) / ((c*(s*y.natAbs):ℕ):ℝ) := by
    have hy' : (y.sign:ℝ) * y = (y.natAbs:ℝ) := by
      rw [← Int.cast_mul, Int.sign_mul_self, Int.cast_natCast]
    push_cast
    field_simp
    linear_combination -(n:ℝ)*hy'
  rw [he, he', dual_phase_split h, mul_assoc, phase_eq (s*y.natAbs), phase_eq (s*y.natAbs),
    ← AddChar.map_add_eq_mul, neg_mul, Int.cast_neg, neg_mul, add_neg_cancel,
    AddChar.map_zero_eq_one, mul_one]

end BB.Second
end

end

/- DualCRTWeight -/
section

/-! The periodic arithmetic weight left over from the second completion. -/

noncomputable section
namespace BB.Second

def dualCRTWeight (r s b e : ℕ) (j y n t : ℤ) : ℂ :=
  if t.natAbs.Coprime (s*y.natAbs) ∧ (r:ℤ) ∣ b*y-j*e*t then
    phase (s*y.natAbs) (-Int.sign y*n) t
  else 0

theorem dual_unit (z : ℤ) (q : ℕ) : IsUnit (z : ZMod q) ↔ z.natAbs.Coprime q := by
  rw [← ZMod.isUnit_iff_coprime]
  rcases le_total 0 z with h | h
  · rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg h]
  · rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonpos h, Int.cast_neg]
    exact ⟨fun h => h.neg, fun h => by simpa using h.neg⟩

theorem dualCRTWeight_periodic (r s b e : ℕ) (j y n : ℤ) :
    Function.Periodic (dualCRTWeight r s b e j y n) ((r * (s*y.natAbs):ℕ):ℤ) := by
  intro t
  by_cases h0 : s*y.natAbs = 0
  · simp only [h0, mul_zero, Nat.cast_zero, add_zero]
  let : NeZero (s*y.natAbs) := ⟨h0⟩
  have hm : ((t + ((r * (s*y.natAbs):ℕ):ℤ) : ℤ) : ZMod (s*y.natAbs)) = t := by
    rw [Int.cast_add, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
  have hr : ((t + ((r * (s*y.natAbs):ℕ):ℤ) : ℤ) : ZMod r) = t := by
    rw [Int.cast_add, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
  unfold dualCRTWeight
  simp only [← dual_unit, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul,
    phase_eq, hm, hr]

end BB.Second
end

end

/- DualCRT -/
section

/-! Complete one progression by pairing its reduced residue modulo the
second modulus with a unit. Multiplication by the first modulus in this
pairing leaves the linear Kloosterman frequency unchanged. -/

open Finset Goldbach.Dyadic2k.HighModulus
noncomputable section
namespace BB.Second

private theorem dual_residues {r m : ℕ} [NeZero r] [NeZero m]
    (h : r.Coprime m) (z : ZMod r) (f : ℕ → ℂ) (g : (ZMod m)ˣ → ℂ)
    (he : ∀ (t : ℕ) (u : (ZMod m)ˣ), (t : ZMod r) = z →
      (t : ZMod m) = (↑(ZMod.unitOfCoprime r h * u) : ZMod m) → f t = g u) :
    (∑ t ∈ range (r*m) with Nat.Coprime t m ∧ ((t : ℕ) : ZMod r) = z, f t) = ∑ u, g u := by
  let R := ZMod.unitOfCoprime r h
  let E := ZMod.chineseRemainder h
  let lift (u : (ZMod m)ˣ) := (E.symm (z, ↑(R*u))).val
  have hl (u : (ZMod m)ˣ) : ((lift u : ℕ) : ZMod r) = z ∧
      ((lift u : ℕ) : ZMod m) = ↑(R*u) := by
    have hh : E (lift u) = (z, ↑(R*u)) := by
      rw [show (lift u : ZMod (r*m)) = E.symm (z, ↑(R*u)) from ZMod.natCast_zmod_val _,
        RingEquiv.apply_symm_apply]
    rw [map_natCast] at hh
    exact ⟨congrArg Prod.fst hh, congrArg Prod.snd hh⟩
  symm
  refine sum_bij (fun u _ => lift u) ?_ ?_ ?_ ?_
  · intro u _
    refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ?_, (hl u).1⟩
    rw [← ZMod.isUnit_iff_coprime, (hl u).2]
    exact (R*u).isUnit
  · intro u _ v _ huv
    apply mul_left_cancel (a := R)
    apply Units.ext
    exact (hl u).2.symm.trans ((congrArg (fun n : ℕ => (n:ZMod m)) huv).trans (hl v).2)
  · intro t ht
    obtain ⟨hlt,hcp,htz⟩ := mem_filter.mp ht
    let T := ZMod.unitOfCoprime t hcp
    let u := R⁻¹*T
    refine ⟨u, mem_univ _, ?_⟩
    have hu : R*u = T := by dsimp only [u]; rw [mul_inv_cancel_left]
    have heq : E (t : ZMod (r*m)) = (z, ↑(R*u)) := by
      rw [map_natCast, hu]
      exact Prod.ext htz (ZMod.coe_unitOfCoprime t hcp).symm
    dsimp only [lift]
    rw [← heq, RingEquiv.symm_apply_apply, ZMod.val_natCast_of_lt (mem_range.mp hlt)]
  · intro u _
    exact (he (lift u) u (hl u).1 (hl u).2).symm

private theorem dual_fraction {r : ℕ} {x y d m : ZMod r} (hd : IsUnit d) (hm : IsUnit m)
    (he : d*x = m*y) : x*m⁻¹ = y*d⁻¹ := by
  apply hd.mul_left_cancel
  rw [← mul_assoc, he, mul_comm m y, mul_assoc, ZMod.mul_inv_of_unit m hm, mul_one,
    ← mul_assoc, mul_comm d y, mul_assoc, ZMod.mul_inv_of_unit d hd, mul_one]

private theorem dual_condition {r b e : ℕ} {j y : ℤ} (hje : r.Coprime (j.natAbs*e))
    (t : ℕ) :
    (r:ℤ) ∣ b*y-j*e*t ↔
      (t:ZMod r) = ((j:ZMod r) * e)⁻¹ * ((b:ZMod r) * y) := by
  have hJ : IsUnit ((j:ZMod r) * e) := by
    rw [← Int.cast_natCast e, ← Int.cast_mul, dual_unit, Int.natAbs_mul, Int.natAbs_natCast]
    exact hje.symm
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  push_cast
  conv_rhs => rw [← hJ.mul_right_inj, ← mul_assoc, ZMod.mul_inv_of_unit _ hJ, one_mul, eq_comm]

private theorem dual_left {r s b d e t : ℕ} {j y : ℤ} [NeZero r]
    (hsd : s = b*d) (hcop : r.Coprime (s*y.natAbs))
    (hje : r.Coprime (j.natAbs*e)) (h : (r:ℤ) ∣ b*y-j*e*t) (k : ℤ) :
    phase r (k*t) (s*y.natAbs:ℕ) = phase r (Int.sign y*k) ((d:ℤ)*j*e) := by
  have hm : IsUnit (((s*y.natAbs:ℕ):ℤ):ZMod r) := by
    rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]
    exact hcop.symm
  have hd : IsUnit (((d:ℤ)*j*e:ℤ):ZMod r) := by
    rw [dual_unit, mul_assoc, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast,
      Int.natAbs_natCast]
    have hc : r.Coprime d := hcop.of_dvd_right
      (dvd_mul_of_dvd_left (hsd ▸ dvd_mul_left d b) _)
    exact (hc.mul_right hje).symm
  have hh : (j:ZMod r)*e*t = (b:ZMod r)*y := by
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    rw [Int.cast_sub, sub_eq_zero] at hh
    push_cast at hh
    exact hh.symm
  rw [phase_eq, phase_eq]
  congr 1
  apply dual_fraction hd hm
  have hy : (y.sign:ZMod r)*y.natAbs = y := by
    rw [← Int.cast_natCast, ← Int.cast_mul, Int.sign_mul_natAbs]
  simp only [hsd, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  calc
    _ = (d:ZMod r) * k * ((j:ZMod r)*e*t) := by ring
    _ = _ := by rw [hh]; linear_combination - (d:ZMod r) * b * k * hy

private theorem dual_right {r m t : ℕ} [NeZero m] (h : r.Coprime m)
    (u : (ZMod m)ˣ) (hu : (t : ZMod m) = (↑(ZMod.unitOfCoprime r h * u) : ZMod m))
    (n k : ℤ) :
    phase m n t * phase m (k*t) r =
      ZMod.stdAddChar ((k:ZMod m) * (u:ZMod m) +
        ((↑(ZMod.unitOfCoprime r h)⁻¹ : ZMod m) * (n:ZMod m)) * (↑u⁻¹ : ZMod m)) := by
  rw [phase_eq, phase_eq, ← AddChar.map_add_eq_mul]
  congr 1
  rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, hu, ← ZMod.coe_unitOfCoprime r h,
    ZMod.inv_coe_unit, ZMod.inv_coe_unit, mul_inv_rev, Units.val_mul, Units.val_mul]
  have hR := (ZMod.unitOfCoprime r h).val_inv
  linear_combination (k:ZMod m) * (u:ZMod m) * hR

theorem dual_crt {r s b d e : ℕ} {j y : ℤ} [NeZero (s*y.natAbs)]
    (hr : 0 < r) (hsd : s = b*d) (hcop : r.Coprime (s*y.natAbs))
    (hje : r.Coprime (j.natAbs*e)) (n k : ℤ) :
    (∑ t ∈ range (r * (s*y.natAbs)), dualCRTWeight r s b e j y n t *
      crossCuspExp ((k:ℝ)*t / ((r*(s*y.natAbs):ℕ):ℝ))) =
      phase r (Int.sign y*k) ((d:ℤ)*j*e) *
        kloostermanSum (s*y.natAbs) k
          ((↑(ZMod.unitOfCoprime r hcop)⁻¹ : ZMod (s*y.natAbs)) *
            ((-Int.sign y*n : ℤ) : ZMod (s*y.natAbs))) := by
  let : NeZero r := ⟨hr.ne'⟩
  unfold dualCRTWeight
  simp only [Int.natAbs_natCast, dual_condition hje, ite_mul, zero_mul]
  rw [← sum_filter, kloostermanSum, mul_sum]
  refine dual_residues hcop _ _ _ ?_
  intro t u ht hu
  have hv := (dual_condition hje (y := y) (b := b) t).mpr ht
  rw [show (k:ℝ)*t = ((k*(t:ℤ):ℤ):ℝ) by rw [Int.cast_mul, Int.cast_natCast], dual_phase_split hcop, dual_left hsd hcop hje hv,
    mul_left_comm, dual_right hcop u hu]

end BB.Second
end

end

/- DualKernel -/
section

/-! The normalized complete kernel after the second Poisson step. -/

open Goldbach.Dyadic2k.HighModulus
noncomputable section
namespace BB.Second

def dualKernel (r s : ℕ) (y n k : ℤ) : ℂ :=
  if h : r.Coprime (s*y.natAbs) ∧ s*y.natAbs ≠ 0 then
    letI : NeZero (s*y.natAbs) := ⟨h.2⟩
    kloostermanSum (s*y.natAbs) k
      ((↑(ZMod.unitOfCoprime r h.1)⁻¹ : ZMod (s*y.natAbs)) *
        ((-Int.sign y*n : ℤ) : ZMod (s*y.natAbs))) /
      (((r*s:ℕ):ℂ)*y.natAbs)
  else 0

def zeroKernel (r s : ℕ) (y n : ℤ) := dualKernel r s y n 0

end BB.Second
end

end
