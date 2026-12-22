import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part013
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part017

section

/-!
Integer reciprocity for the two incomplete inverse phases in the moving
Goldbach rectangle. The moduli and the shift need not be prime.
-/

noncomputable section
namespace WangS1.Phase
open Goldbach.Dyadic2k.HighModulus
open scoped ComplexConjugate

theorem exp_add (x y : ℝ) :
    crossCuspExp (x+y) = crossCuspExp x * crossCuspExp y := by
  simp only [crossCuspExp, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem exp_int (a : ℤ) : crossCuspExp a = 1 := by
  rw [crossCuspExp, Complex.ofReal_intCast, mul_comm, Complex.exp_int_mul_two_pi_mul_I]

theorem exp_norm (x : ℝ) : ‖crossCuspExp x‖ = 1 := by
  rw [crossCuspExp, show 2 * (Real.pi:ℂ) * Complex.I * (x:ℂ) =
    (((2*Real.pi*x:ℝ):ℂ) * Complex.I) by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem exp_neg (x : ℝ) : crossCuspExp (-x) = conj (crossCuspExp x) := by
  unfold crossCuspExp
  rw [← Complex.exp_conj]
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  congr 1
  ring

theorem phase_neg {m : ℕ} (hm : 0 < m) (a : ℤ) (x : ℕ) :
    dispersionInversePhase m (-a) x = conj (dispersionInversePhase m a x) := by
  let : NeZero m := ⟨hm.ne'⟩
  simp only [dispersionInversePhase_eq_crossCuspExp, Int.cast_neg,
    neg_mul, neg_div, exp_neg]

theorem phase_norm {m : ℕ} (hm : 0 < m) (a : ℤ) (x : ℕ) :
    ‖dispersionInversePhase m a x‖ = 1 := by
  let : NeZero m := ⟨hm.ne'⟩
  rw [dispersionInversePhase_eq_crossCuspExp, exp_norm]

def inv (m t : ℕ) : ℤ := if h : m = 0 then 0 else
  let : NeZero m := ⟨h⟩
  (((t : ZMod m)⁻¹).val:ℤ)

theorem inv_eq (m t : ℕ) [NeZero m] : inv m t = (((t : ZMod m)⁻¹).val:ℤ) := by
  simp only [inv, dite_eq_right (NeZero.ne m)]

theorem inv_cast (m t : ℕ) [NeZero m] : ((inv m t):ZMod m) = (t:ZMod m)⁻¹ := by
  rw [inv_eq, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem inv_dvd {m t : ℕ} (hm : 0 < m) (ht : t.Coprime m) :
    (m:ℤ) ∣ (t:ℤ)*inv m t - 1 := by
  let : NeZero m := ⟨hm.ne'⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one, inv_cast,
    ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime t m).mpr ht), sub_self]

theorem bezout {m x : ℕ} (hm : 0 < m) (hx : 0 < x) (hc : x.Coprime m) :
    ∃ k : ℤ, (x:ℤ)*inv m x + (m:ℤ)*inv x m - 1 = (m:ℤ)*x*k := by
  let D := (x:ℤ)*inv m x + (m:ℤ)*inv x m - 1
  have hd : (m:ℤ) ∣ D := by
    rw [show D = (x:ℤ)*inv m x - 1 + (m:ℤ)*inv x m by unfold D; ring]
    exact dvd_add (inv_dvd hm hc) (dvd_mul_right _ _)
  have he : (x:ℤ) ∣ D := by
    rw [show D = (m:ℤ)*inv x m - 1 + (x:ℤ)*inv m x by unfold D; ring]
    exact dvd_add (inv_dvd hx hc.symm) (dvd_mul_right _ _)
  have ht := Int.natCast_dvd.mpr (hc.symm.mul_dvd_of_dvd_of_dvd
    (Int.natCast_dvd.mp hd) (Int.natCast_dvd.mp he))
  rw [Nat.cast_mul] at ht
  exact ht

theorem reciprocity {m x : ℕ} (hm : 0 < m) (hx : 0 < x) (hc : x.Coprime m)
    (a : ℤ) :
    dispersionInversePhase m a x =
      dispersionInversePhase x (-a) m * crossCuspExp ((a:ℝ)/(m*x)) := by
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero x := ⟨hx.ne'⟩
  obtain ⟨k,hk⟩ := bezout hm hx hc
  have hkr : (x:ℝ)*(inv m x : ℝ) + (m:ℝ)*(inv x m:ℝ) - 1 = (m:ℝ)*x*k := by
    exact_mod_cast hk
  have hr : (a:ℝ)*(inv m x:ℝ)/m =
      ((-a:ℤ):ℝ)*(inv x m:ℝ)/x + (a:ℝ)/(m*x) + ((a*k:ℤ):ℝ) := by
    push_cast
    field_simp
    linear_combination (a:ℝ) * hkr
  rw [dispersionInversePhase_eq_crossCuspExp, dispersionInversePhase_eq_crossCuspExp]
  simp only [inv_eq, Int.cast_natCast] at hr
  rw [hr, exp_add, exp_int, mul_one, exp_add]

theorem absorb_inv {m c t : ℕ} (hm : 0 < m) (hc : c.Coprime m) (ht : t.Coprime m)
    (a : ℤ) :
    dispersionInversePhase m a (c*t) =
      dispersionInversePhase m (a*inv m t) c := by
  let : NeZero m := ⟨hm.ne'⟩
  rw [dispersionInversePhase_of_neZero, dispersionInversePhase_of_neZero,
    Int.cast_mul, inv_cast, Nat.cast_mul]
  have hc' := (ZMod.isUnit_iff_coprime c m).mpr hc
  have ht' := (ZMod.isUnit_iff_coprime t m).mpr ht
  have hi : ((c:ZMod m)*t)⁻¹ = (t:ZMod m)⁻¹ * (c:ZMod m)⁻¹ := by
    calc
      _ = ((c:ZMod m)*t)⁻¹ * (((c:ZMod m)*t) * ((t:ZMod m)⁻¹ * (c:ZMod m)⁻¹)) := by
        rw [mul_assoc (c:ZMod m), ← mul_assoc (t:ZMod m),
          ZMod.mul_inv_of_unit _ ht', one_mul, ZMod.mul_inv_of_unit _ hc', mul_one]
      _ = _ := by rw [← mul_assoc, ZMod.inv_mul_of_unit _ (hc'.mul ht'), one_mul]
  rw [hi, mul_assoc]

def freq (n r s t v : ℕ) (h j : ℤ) : ℤ :=
  dispersionSignedFrequency 1 1 r s (h * inv (n*r) t) (j * inv (n*s) v)

/-- Cross restrictions such as t coprime to s are unnecessary here. -/
theorem freq_dvd {n r s t v : ℕ} (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    (ht : t.Coprime (n*r)) (hv : v.Coprime (n*s)) (h j : ℤ) :
    ((n*r.lcm s : ℕ) : ℤ) ∣
      freq n r s t v h j * t * v - dispersionSignedFrequency t v r s h j := by
  have hg : ((r.gcd s : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.gcd_pos_of_pos_left s hr).ne'
  obtain ⟨a,ha⟩ := inv_dvd (Nat.mul_pos hn hr) ht
  obtain ⟨b,hb⟩ := inv_dvd (Nat.mul_pos hn hs) hv
  refine ⟨h * v * a - j * t * b, ?_⟩
  apply mul_right_cancel₀ hg
  have hL : ((n*r.lcm s : ℕ) : ℤ) * ↑(r.gcd s) = (n:ℤ) * r * s := by
    rw [← Nat.cast_mul, mul_assoc, Nat.lcm_mul_gcd]
    push_cast
    ring
  rw [sub_mul, mul_right_comm _ _ (↑(r.gcd s):ℤ), mul_right_comm _ _ (↑(r.gcd s):ℤ),
    freq, dispersionSignedFrequency_mul_gcd, dispersionSignedFrequency_mul_gcd,
    mul_right_comm _ _ (↑(r.gcd s):ℤ), hL]
  push_cast at ha hb ⊢
  linear_combination (h * (v:ℤ) * s) * ha - (j * (t:ℤ) * r) * hb

theorem freq_gcd_dvd {n r s t v : ℕ} (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    (ht : t.Coprime (n*r)) (hv : v.Coprime (n*s)) (A h j : ℤ) :
    (n*r.lcm s).gcd (A * freq n r s t v h j).natAbs ∣
      (n*r.lcm s).gcd (A * dispersionSignedFrequency t v r s h j).natAbs := by
  let D := n*r.lcm s
  let K := freq n r s t v h j
  let z := dispersionSignedFrequency t v r s h j
  let g := D.gcd (A*K).natAbs
  have hg : g ∣ D := Nat.gcd_dvd_left _ _
  have hg' : (g:ℤ) ∣ A*K := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  refine Nat.dvd_gcd hg (Int.natCast_dvd.mp ?_)
  have hz : (g:ℤ) ∣ K*t*v-z := dvd_trans (Int.natCast_dvd_natCast.mpr hg)
    (freq_dvd hn hr hs ht hv h j)
  rw [show A * dispersionSignedFrequency t v r s h j =
    A*K*(t*v:ℤ) - A*(K*t*v-z) by unfold z; ring]
  exact dvd_sub (dvd_mul_of_dvd_left hg' _) (dvd_mul_of_dvd_right hz _)

def drift (A h j : ℤ) (n r s t v : ℕ) : ℝ :=
  ((A*h:ℤ):ℝ)/(t*(n*r)) + ((-A*j:ℤ):ℝ)/(v*(n*s))

theorem pair {c n r s t v : ℕ}
    (hc : 0 < c) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    (ht : 0 < t) (hv : 0 < v) (hcop : c.Coprime (n*r.lcm s))
    (ht' : t.Coprime (n*r)) (hv' : v.Coprime (n*s)) (A h j : ℤ) :
    dispersionInversePhase (c*t) (A*h) (n*r) *
      conj (dispersionInversePhase (c*v) (A*j) (n*s)) =
      dispersionInversePhase (n*r.lcm s) (-A * freq n r s t v h j) c *
        crossCuspExp (drift A h j n r s t v / c) := by
  have hcr := hcop.coprime_dvd_right (Nat.mul_dvd_mul_left n (Nat.dvd_lcm_left r s))
  have hcs := hcop.coprime_dvd_right (Nat.mul_dvd_mul_left n (Nat.dvd_lcm_right r s))
  have hm := dispersionInversePhase_merge (n₂ := c) (r₁ := 1) (r₁' := 1)
    hn hr hs (by simpa) (-A) (h * inv (n*r) t) (j * inv (n*s) v)
  simp only [mul_one, neg_neg, ← mul_assoc] at hm
  have hphase : ((A*h:ℤ):ℝ) / ((↑(c*t:ℕ):ℝ)*↑(n*r:ℕ)) +
      ((-(A*j):ℤ):ℝ) / ((↑(c*v:ℕ):ℝ)*↑(n*s:ℕ)) =
        drift A h j n r s t v / c := by
    unfold drift
    push_cast
    field_simp
  rw [← phase_neg (Nat.mul_pos hc hv),
    reciprocity (Nat.mul_pos hc ht) (Nat.mul_pos hn hr)
      (Nat.coprime_mul_iff_left.mpr ⟨hcr,ht'⟩).symm,
    reciprocity (Nat.mul_pos hc hv) (Nat.mul_pos hn hs)
      (Nat.coprime_mul_iff_left.mpr ⟨hcs,hv'⟩).symm,
    absorb_inv (Nat.mul_pos hn hr) hcr ht', absorb_inv (Nat.mul_pos hn hs) hcs hv',
    neg_neg, ← neg_mul, mul_mul_mul_comm, ← exp_add, hphase, hm]
  rfl

end WangS1.Phase

end
end

section

/-! Completion of the reciprocal phase after a change of summation variable. -/

noncomputable section
namespace WangS1.Phase
open Finset Goldbach.Dyadic2k.HighModulus
open scoped ComplexConjugate

theorem exp_diff (x y : ℝ) :
    ‖crossCuspExp x - crossCuspExp y‖ ≤ 16 * |x-y| := by
  have ha : ‖crossCuspExp x - crossCuspExp y‖ = ‖crossCuspExp (x-y) - 1‖ := by
    rw [show crossCuspExp x - crossCuspExp y =
        (crossCuspExp (x-y)-1)*crossCuspExp y by
      rw [sub_mul, one_mul, ← exp_add, sub_add_cancel], norm_mul, exp_norm, mul_one]
  rw [ha]
  have hb : ‖2 * (Real.pi:ℂ) * Complex.I * ((x-y:ℝ):ℂ)‖ ≤ 8 * |x-y| := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)
  by_cases h : 8*|x-y| ≤ 1
  · exact (Complex.norm_exp_sub_one_le (hb.trans h)).trans
      (by linarith only [hb])
  · have h' := norm_sub_le (crossCuspExp (x-y)) 1
    rw [exp_norm,norm_one] at h'
    linarith

theorem exp_step (z : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖crossCuspExp (z / n) - crossCuspExp (z / (n+1:ℕ))‖ ≤
      16 * |z| * ((n:ℝ)⁻¹ - ((n+1:ℕ):ℝ)⁻¹) := by
  refine (exp_diff _ _).trans ?_
  rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_sub, abs_mul, mul_assoc]
  have h := one_div_le_one_div_of_le (Nat.cast_pos (α := ℝ) |>.mpr hn)
    (Nat.cast_le (α := ℝ) |>.mpr (Nat.le_succ n))
  simp only [one_div] at h
  rw [abs_of_nonneg (sub_nonneg.mpr h)]

theorem weighted_prefix {C D : ℕ} (hC : 0 < C) (hCD : C ≤ D)
    {a : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u, C ≤ u → u ≤ D → ‖∑ i ∈ Ico C u, a i‖ ≤ B)
    (z : ℝ) :
    ‖∑ i ∈ Ico C D, a i * crossCuspExp (z/i)‖ ≤ B * (1 + 16 * |z| / C) := by
  have hmain (u : ℕ) (hu : C ≤ u) (huD : u ≤ D) :
      ‖(∑ i ∈ Ico C u, a i * crossCuspExp (z/i)) -
        (∑ i ∈ Ico C u, a i) * crossCuspExp (z/u)‖ ≤
        B * (16*|z| *((C:ℝ)⁻¹ - (u:ℝ)⁻¹)) := by
    induction u,hu using Nat.le_induction with
    | base => simp
    | succ u hu ih =>
      have hu' : u ≤ D := by omega
      have hp := mul_le_mul (h (u+1) (by omega) huD) (exp_step z (hC.trans_le hu))
        (norm_nonneg _) hB
      rw [← norm_mul, sum_Ico_succ_top hu] at hp
      rw [sum_Ico_succ_top hu, sum_Ico_succ_top hu]
      let F := ∑ i ∈ Ico C u, a i * crossCuspExp (z/i)
      let G := ∑ i ∈ Ico C u, a i
      let E := fun v : ℕ => crossCuspExp (z/v)
      change ‖F + a u * E u - (G + a u) * E (u+1)‖ ≤ _
      rw [show F + a u * E u - (G + a u) * E (u+1) =
        (F - G * E u) + (G + a u) * (E u - E (u+1)) by ring]
      refine (norm_add_le _ _).trans ((add_le_add (ih hu') hp).trans (le_of_eq ?_))
      ring
  let z' := (∑ i ∈ Ico C D, a i) * crossCuspExp (z/D)
  have hz' : ‖z'‖ ≤ B := by
    unfold z'
    rw [norm_mul, exp_norm, mul_one]
    exact h D hCD le_rfl
  have ht := hmain D hCD le_rfl
  refine (norm_le_norm_sub_add _ z').trans ?_
  refine (add_le_add ht hz').trans ?_
  have hn : 0 ≤ B * 16 * |z| * (D:ℝ)⁻¹ := by positivity
  rw [div_eq_mul_inv]
  linarith only [hn]

theorem weil_prefix {m a b : ℕ} (hm : 0 < m) (hb : b-a ≤ m) (D : ℤ) :
    ‖∑ v ∈ Ico a b, r5Inv m 1 D v‖ ≤ r5Weil m D := by
  simpa only [Nat.cast_one, neg_mul_neg, one_mul, r5Weil, Int.natAbs_neg] using
    r5_inv_le hm (Nat.coprime_one_left m) 1 (-D) hb

theorem four_intervals {m a b : ℕ} (hm : 0 < m) (hb : b-a ≤ 4*m) (D : ℤ) :
    ‖∑ v ∈ Ico a b, r5Inv m 1 D v‖ ≤ 4 * r5Weil m D := by
  by_cases h : b ≤ a
  · rw [Ico_eq_empty_of_le h, sum_empty, norm_zero]
    exact mul_nonneg (by norm_num) (r5_weil_nn _ _)
  let x := min (a+m) b
  let y := min (x+m) b
  let z := min (y+m) b
  have hx : a ≤ x := by unfold x; omega
  have hy : x ≤ y := by unfold y x; omega
  have hz : y ≤ z := by unfold z y; omega
  have hb' : z ≤ b := min_le_right _ _
  rw [← sum_Ico_consecutive _ (hx.trans (hy.trans hz)) hb',
    ← sum_Ico_consecutive _ (hx.trans hy) hz, ← sum_Ico_consecutive _ hx hy]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (weil_prefix hm (by unfold x; omega) D)
      (weil_prefix hm (by unfold y; omega) D))) (weil_prefix hm (by unfold z; omega) D)))
    (weil_prefix hm (by unfold z y x; omega) D)).trans ?_
  exact le_of_eq (by ring)

theorem eight_intervals {m a b : ℕ} (hm : 0 < m) (hb : b-a ≤ 8*m) (D : ℤ) :
    ‖∑ v ∈ Ico a b, r5Inv m 1 D v‖ ≤ 8 * r5Weil m D := by
  by_cases h : b ≤ a
  · rw [Ico_eq_empty_of_le h, sum_empty, norm_zero]
    exact mul_nonneg (by norm_num) (r5_weil_nn _ _)
  let x := min (a+4*m) b
  have hx : a ≤ x := by unfold x; omega
  rw [← sum_Ico_consecutive _ hx (min_le_right _ _)]
  exact (norm_add_le _ _).trans ((add_le_add (four_intervals hm (by unfold x; omega) D)
    (four_intervals hm (by unfold x; omega) D)).trans (le_of_eq (by ring)))

theorem complete {m C D : ℕ} (hm : 0 < m) (hC : 0 < C) (hD : D-C ≤ 8*m)
    (a : ℤ) (z : ℝ) :
    ‖∑ c ∈ (Ico C D).filter (fun c => c.Coprime m),
      dispersionInversePhase m a c * crossCuspExp (z/c)‖ ≤
      r5Weil m a * (8 * (1 + 16 * |z| / C)) := by
  rw [sum_filter]
  have hf : (∑ c ∈ Ico C D, if c.Coprime m then
      dispersionInversePhase m a c * crossCuspExp (z/c) else 0) =
      ∑ c ∈ Ico C D, r5Inv m 1 a c * crossCuspExp (z/c) := by
    refine sum_congr rfl fun i _ => ?_
    simp only [r5Inv, one_mul, ite_mul, zero_mul]
  rw [hf]
  by_cases hd : D ≤ C
  · rw [Ico_eq_empty_of_le hd,sum_empty,norm_zero]
    exact mul_nonneg (r5_weil_nn _ _) (by positivity)
  rw [← mul_assoc, mul_comm (r5Weil m a)]
  have h : ∀ u, C ≤ u → u ≤ D → ‖∑ i ∈ Ico C u, r5Inv m 1 a i‖ ≤ 8 * r5Weil m a :=
    fun _ _ hu => eight_intervals hm (by omega) a
  exact weighted_prefix hC (le_of_not_ge hd) (mul_nonneg (by norm_num) (r5_weil_nn _ _)) h z

theorem pair_bound {n r s t v C D : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    (ht : 0 < t) (hv : 0 < v)
    (ht' : t.Coprime (n*r)) (hv' : v.Coprime (n*s))
    (hC : 0 < C) (hD : D-C ≤ 8*(n*r.lcm s)) (A h j : ℤ) :
    ‖∑ c ∈ (Ico C D).filter (fun c => c.Coprime (n*r.lcm s)),
      dispersionInversePhase (c*t) (A*h) (n*r) *
        conj (dispersionInversePhase (c*v) (A*j) (n*s))‖ ≤
      r5Weil (n*r.lcm s) (A * dispersionSignedFrequency t v r s h j) *
        (8 * (1 + 16 * |drift A h j n r s t v| / C)) := by
  have hm := Nat.mul_pos hn (Nat.lcm_pos hr hs)
  have hg : (n*r.lcm s).gcd (-A * freq n r s t v h j).natAbs ≤
      (n*r.lcm s).gcd (A * dispersionSignedFrequency t v r s h j).natAbs := by
    rw [neg_mul, Int.natAbs_neg]
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm)
      (freq_gcd_dvd hn hr hs ht' hv' _ _ _)
  have hw : r5Weil (n*r.lcm s) (-A * freq n r s t v h j) ≤
      r5Weil (n*r.lcm s) (A * dispersionSignedFrequency t v r s h j) := by
    have hl := Real.log_natCast_nonneg (n*r.lcm s)
    unfold r5Weil
    gcongr
  let E := (Ico C D).filter fun c => c.Coprime (n*r.lcm s)
  have hf (c : ℕ) (hc : c ∈ E) :=
    pair (hC.trans_le (mem_Ico.mp (mem_filter.mp hc).1).1)
      hn hr hs ht hv (mem_filter.mp hc).2 ht' hv' A h j
  rw [sum_congr (rfl : E = E) hf]
  exact (complete hm hC hD _ _).trans (mul_le_mul_of_nonneg_right hw (by positivity))

end WangS1.Phase

end
end

section

/-! Divisor counting for the mixed reciprocal sums. The signed frequencies and
the divisor envelope are from Dyadic2kLitHighModulusGhClosure, Part 013. -/

noncomputable section
namespace WangS1.Phase
open Finset Goldbach.Dyadic2k.HighModulus

theorem signed_iff {B : ℕ} {h : ℤ} :
    h ∈ r3SignedFrequencies B ↔ h ≠ 0 ∧ h.natAbs ≤ B := by
  simp only [r3SignedFrequencies, mem_erase, mem_Icc]
  omega

theorem signed_mult {d B : ℕ} (hd : 0 < d) :
    ((r3SignedFrequencies B).filter fun h => d ∣ h.natAbs).card ≤ 2 * (B/d) := by
  rw [← r3_card_freq]
  have hq (h : ℤ) (hh : d ∣ h.natAbs) : h / (d:ℤ) * d = h :=
    Int.ediv_mul_cancel (Int.natCast_dvd.mpr hh)
  refine card_le_card_of_injOn (fun h : ℤ => h / (d:ℤ)) ?_ ?_
  · intro h hh
    obtain ⟨hs,he⟩ := mem_filter.mp hh
    obtain ⟨hx,hB⟩ := signed_iff.mp hs
    refine signed_iff.mpr ⟨fun h0 => hx ((hq h he).symm.trans (by change h / (d:ℤ) = 0 at h0; rw [h0, zero_mul])),
      (Nat.le_div_iff_mul_le hd).mpr ?_⟩
    rw [← hq h he, Int.natAbs_mul, Int.natAbs_natCast] at hB
    exact hB
  · intro h hh j hj he
    exact (hq h (mem_filter.mp hh).2).symm.trans
      ((congrArg (fun x : ℤ => x * d) he).trans (hq j (mem_filter.mp hj).2))

theorem signed_progression {d B : ℕ} (hd : 0 < d) {S : Finset ℤ}
    (hS : S ⊆ r3SignedFrequencies B)
    (hmod : ∀ h ∈ S, ∀ j ∈ S, d ∣ (h-j).natAbs) :
    S.card ≤ 2*(2*B/d) + 1 := by
  obtain hs | ⟨j,hj⟩ := S.eq_empty_or_nonempty
  · simp [hs]
  let k : ℤ := ↑(2*B/d)
  have he : 2*(2*B/d)+1 = (Icc (-k) k).card := by
    rw [Int.card_Icc]
    unfold k
    omega
  rw [he]
  have hq (h : ℤ) (hh : h ∈ S) : (h-j) / (d:ℤ) * d = h-j :=
    Int.ediv_mul_cancel (Int.natCast_dvd.mpr (hmod h hh j hj))
  refine card_le_card_of_injOn (fun h : ℤ => (h-j) / (d:ℤ)) ?_ ?_
  · intro h hh
    have hb : (h-j).natAbs ≤ 2*B := by
      have h₁ := (signed_iff.mp (hS hh)).2
      have h₂ := (signed_iff.mp (hS hj)).2
      omega
    rw [← hq h hh, Int.natAbs_mul, Int.natAbs_natCast] at hb
    have := (Nat.le_div_iff_mul_le hd).mpr hb
    change (h-j)/(d:ℤ) ∈ Icc (-k) k
    apply mem_Icc.mpr
    unfold k
    omega
  · intro h hh i hi heq
    exact sub_left_inj.mp ((hq h hh).symm.trans
      ((congrArg (fun x : ℤ => x * d) heq).trans (hq i hi)))

theorem pos_mult {d B : ℕ} (hd : 0 < d) :
    ((Icc 1 B).filter fun h => d ∣ h).card ≤ B/d := by
  have hs : B/d = (Icc 1 (B/d)).card := by simp
  rw [hs]
  refine card_le_card_of_injOn (fun h : ℕ => h/d) ?_ ?_
  · intro i hi
    obtain ⟨hs,he⟩ := mem_filter.mp hi
    obtain ⟨hp,hb⟩ := mem_Icc.mp hs
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp he) hd, Nat.div_le_div_right hb⟩
  · intro h hh i hi heq
    exact (Nat.div_mul_cancel (mem_filter.mp hh).2).symm.trans
      ((congrArg (fun x : ℕ => x*d) heq).trans (Nat.div_mul_cancel (mem_filter.mp hi).2))

theorem gcd_sum {ι : Type*} {m X Y : ℕ} (hm : 0 < m) (hX : m ≤ X)
    (S : Finset ι) (a : ι → ℕ) (hY : ∀ d ∈ m.divisors, (S.filter fun i => d ∣ a i).card * d ≤ Y) :
    ∑ i ∈ S, m.gcd (a i) ≤ Y * r3Tau X := by
  calc
    _ ≤ ∑ i ∈ S, ∑ d ∈ m.divisors, if d ∣ a i then d else 0 := by
      refine sum_le_sum fun i _ => ?_
      rw [← sum_filter]
      exact single_le_sum (f := id) (fun _ _ => Nat.zero_le _)
        (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left m (a i), hm.ne'⟩,
          Nat.gcd_dvd_right m (a i)⟩)
    _ = ∑ d ∈ m.divisors, ∑ i ∈ S, if d ∣ a i then d else 0 := sum_comm
    _ ≤ ∑ _ ∈ m.divisors, Y := by
      refine sum_le_sum fun d hd => ?_
      rw [← sum_filter, sum_const, smul_eq_mul]
      exact hY d hd
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left Y (r3Tau_bound hm hX)

theorem gcd_avg {m X Y : ℕ} (hm : 0 < m) (hX : m ≤ X)
    {S : Finset ℕ} (hS : S ⊆ Icc 1 Y) :
    ∑ i ∈ S, (m.gcd i : ℝ) ≤ (Y:ℝ) * r3Tau X := by
  have h : ∑ i ∈ Icc 1 Y, m.gcd i ≤ Y * r3Tau X := by
    refine gcd_sum hm hX _ id fun d hd => ?_
    exact (Nat.mul_le_mul_right d (pos_mult (B := Y) (Nat.pos_of_mem_divisors hd))).trans
      (Nat.div_mul_le_self _ _)
  exact_mod_cast (sum_le_sum_of_subset (f := fun i => m.gcd i) hS).trans h

theorem gcd_signed {m X : ℕ} (hm : 0 < m) (hX : m ≤ X) (B : ℕ) :
    ∑ h ∈ r3SignedFrequencies B, (m.gcd h.natAbs : ℝ) ≤ 2 * (B:ℝ) * r3Tau X := by
  suffices h : ∑ h ∈ r3SignedFrequencies B, m.gcd h.natAbs ≤ 2 * B * r3Tau X by
    exact_mod_cast h
  refine gcd_sum hm hX _ Int.natAbs fun d hd => ?_
  refine (Nat.mul_le_mul_right d (signed_mult (B := B) (Nat.pos_of_mem_divisors hd))).trans ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)

def linear (A C : ℕ) (h j : ℤ) := h * A - j * C

theorem dvd_linear_left {A C d : ℕ} {h j : ℤ} (hc : (d.gcd A).Coprime C)
    (hdiv : d ∣ (linear A C h j).natAbs) : d.gcd A ∣ j.natAbs := by
  apply hc.dvd_of_dvd_mul_right
  have hl : ((d.gcd A : ℕ) : ℤ) ∣ linear A C h j :=
    Int.natCast_dvd.mpr (dvd_trans (Nat.gcd_dvd_left _ _) hdiv)
  have hr : ((d.gcd A : ℕ) : ℤ) ∣ h * (A:ℤ) :=
    dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) _
  have := Int.natCast_dvd.mp ((dvd_sub_right hr).mp hl)
  simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this

theorem dvd_linear_diff {A C d : ℕ} (hd : 0 < d) {h i j : ℤ}
    (hh : d ∣ (linear A C h j).natAbs) (hi : d ∣ (linear A C i j).natAbs) :
    (d / d.gcd A) ∣ (h-i).natAbs := by
  have he : linear A C h j - linear A C i j = (h-i)*A := by unfold linear; ring
  have hz := dvd_sub (Int.natCast_dvd.mpr hh) (Int.natCast_dvd.mpr hi)
  rw [he, Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast] at hz
  have hg := Nat.gcd_pos_of_pos_left A hd
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_right hg
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left d A), mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_right d A)]
  exact hz

theorem linear_count {A C d : ℕ} (hd : 0 < d) (hc : (d.gcd A).Coprime C) (B : ℕ) :
    (((r3SignedFrequencies B) ×ˢ (r3SignedFrequencies B)).filter
      fun p => d ∣ (linear A C p.2 p.1).natAbs).card * d ≤ 2 * B * (4*B+d) := by
  let g := d.gcd A
  let m := d / g
  let S := r3SignedFrequencies B
  let K := fun j h => d ∣ (linear A C h j).natAbs
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left d A)) hg
  have hdgm : g*m = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d A)
  have hm' : m ≤ d := Nat.div_le_self _ _
  have hrow (j : ℤ) : (S.filter (K j)).card ≤
      (if g ∣ j.natAbs then 2*(2*B/m)+1 else 0) := by
    by_cases hj : g ∣ j.natAbs
    · rw [ite_eq_left hj]
      exact signed_progression hm (filter_subset _ S) fun _ hh _ hi =>
        dvd_linear_diff hd (mem_filter.mp hh).2 (mem_filter.mp hi).2
    · rw [ite_eq_right hj, filter_eq_empty_iff.mpr (fun h _ he => hj (dvd_linear_left hc he)), card_empty]
  have hrow' : (((S ×ˢ S).filter fun p => K p.1 p.2).card) ≤
      2*(B/g) * (2*(2*B/m)+1) := by
    calc
      _ = ∑ j ∈ S, (S.filter (K j)).card := by
        simp only [card_eq_sum_ones, sum_filter, sum_product]
      _ ≤ ∑ j ∈ S, if g ∣ j.natAbs then 2*(2*B/m)+1 else 0 :=
        sum_le_sum fun j _ => hrow j
      _ ≤ _ := by
        rw [← sum_filter, sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (signed_mult hg)
  refine (Nat.mul_le_mul_right d hrow').trans ?_
  calc
    _ = 2 * ((B/g)*g) * (2 * ((2*B/m)*m) + m) := by
      rw [← hdgm]
      ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
      (Nat.add_le_add (by rw [show 4*B = 2*(2*B) by ring]
                          exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)) hm')

theorem gcd_linear {A C u X : ℕ} (hu : 0 < u) (hX : u ≤ X) (hc : (u.gcd A).Coprime C) (B : ℕ) :
    ∑ j ∈ r3SignedFrequencies B, ∑ h ∈ r3SignedFrequencies B, (u.gcd (linear A C h j).natAbs : ℝ) ≤
      2 * (B:ℝ) * (4*B+u) * r3Tau X := by
  rw [← sum_product']
  suffices h : ∑ p ∈ (r3SignedFrequencies B) ×ˢ (r3SignedFrequencies B),
      u.gcd (linear A C p.2 p.1).natAbs ≤ 2 * B * (4*B+u) * r3Tau X by exact_mod_cast h
  refine gcd_sum hu hX _ (fun p : ℤ × ℤ => (linear A C p.2 p.1).natAbs) fun d hd => ?_
  have hdu := (Nat.mem_divisors.mp hd).1
  exact (linear_count (A := A) (C := C) (Nat.pos_of_mem_divisors hd)
    (hc.coprime_dvd_left (Nat.gcd_dvd_gcd_of_dvd_left A hdu)) B).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_of_dvd hu hdu) _))

end WangS1.Phase

end
end

section

/-! Gcd separation after the common factor u is extracted from both rows. -/
noncomputable section
namespace WangS1.Phase
open Finset Goldbach.Dyadic2k.HighModulus

def reduce (r s : ℕ) := r / r.gcd s

theorem reduce_right (r s : ℕ) : reduce r s * r.gcd s = r :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left r s)

theorem reduce_dvd (r s : ℕ) : reduce r s ∣ r := ⟨r.gcd s,(reduce_right r s).symm⟩

theorem reduce_pos {r : ℕ} (hr : 0 < r) (s : ℕ) : 0 < reduce r s :=
  Nat.pos_of_dvd_of_pos (reduce_dvd r s) hr

theorem reduce_coprime {r : ℕ} (hr : 0 < r) (s : ℕ) :
    (reduce r s).Coprime (reduce s r) := by
  unfold reduce
  rw [Nat.gcd_comm s r]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left s hr)

theorem lcm_eq {r : ℕ} (hr : 0 < r) (s : ℕ) :
    r.lcm s = r.gcd s * (reduce r s * reduce s r) := by
  apply mul_right_cancel₀ (Nat.gcd_pos_of_pos_left s hr).ne'
  rw [Nat.lcm_mul_gcd, show r.gcd s * (reduce r s * reduce s r) * r.gcd s =
    (reduce r s * r.gcd s) * (reduce s r * s.gcd r) by rw [Nat.gcd_comm s]; ring,
    reduce_right, reduce_right]

theorem frequency_eq {r : ℕ} (hr : 0 < r) (s t v : ℕ) (h j : ℤ) :
    dispersionSignedFrequency t v r s h j =
      linear (v * reduce s r) (t * reduce r s) h j := by
  have hg : ((r.gcd s : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_left s hr).ne'
  apply mul_right_cancel₀ hg
  rw [dispersionSignedFrequency_mul_gcd, linear, sub_mul, mul_assoc, mul_assoc j, ← Nat.cast_mul,
    ← Nat.cast_mul, mul_assoc v, mul_assoc t, reduce_right,
    Nat.gcd_comm r s, reduce_right]

theorem gcd_mul {m n a : ℕ} (hm : 0 < m) :
    m.gcd (n*a) ≤ m.gcd n * m.gcd a :=
  Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hm) (Nat.gcd_pos_of_pos_left _ hm))
    (gcd_mul_dvd_mul_gcd m n a)

theorem gcd_mul' {m n a : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (m*n).gcd a ≤ m.gcd a * n.gcd a := by
  rw [Nat.gcd_comm, Nat.gcd_comm m, Nat.gcd_comm n]
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right _ hm) (Nat.gcd_pos_of_pos_right _ hn))
    (gcd_mul_dvd_mul_gcd a m n)

theorem linear_factor {A C a : ℕ} {h j : ℤ} (ha : 0 < a) (hac : a ∣ C) (haA : a.Coprime A) :
    a.gcd (linear A C h j).natAbs ≤ a.gcd h.natAbs := by
  let q := a.gcd (linear A C h j).natAbs
  have hq : q ∣ a := Nat.gcd_dvd_left _ _
  have hA : q.Coprime A := haA.coprime_dvd_left hq
  refine Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ ha) (Nat.dvd_gcd hq (hA.dvd_of_dvd_mul_right ?_))
  have hf : (q:ℤ) ∣ linear A C h j := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hc : (q:ℤ) ∣ j * (C:ℤ) :=
    dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (dvd_trans hq hac)) _
  simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natCast_dvd.mp ((dvd_sub_left hc).mp hf)

def Wt (u r s t v : ℕ) (h j : ℤ) : ℕ :=
  u.gcd (dispersionSignedFrequency t v r s h j).natAbs +
  (reduce r s).gcd h.natAbs * (reduce s r).gcd j.natAbs

theorem gcd_reduced {u r s t v : ℕ} (hu : 0 < u) (hr : 0 < r) (hs : 0 < s)
    (hur : u ∣ r) (hus : u ∣ s) (hc : (r*s).Coprime (t*v)) (h j : ℤ) :
    (r.lcm s).gcd (dispersionSignedFrequency t v r s h j).natAbs * u ≤
      r.gcd s * (Wt u r s t v h j)^2 := by
  let a := reduce r s
  let b := reduce s r
  let K := dispersionSignedFrequency t v r s h j
  have ha : 0 < a := reduce_pos hr _
  have hb : 0 < b := reduce_pos hs _
  have hab : a.Coprime b := reduce_coprime hr _
  have hav : a.Coprime v :=
    ((Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hc).1).2).coprime_dvd_left (reduce_dvd _ _)
  have hbt : b.Coprime t :=
    ((Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hc).2).1).coprime_dvd_left (reduce_dvd _ _)
  have hka : a.gcd K.natAbs ≤ a.gcd h.natAbs := by
    unfold K
    rw [frequency_eq hr]
    exact linear_factor ha (dvd_mul_left _ _) (hav.mul_right hab)
  have hkb : b.gcd K.natAbs ≤ b.gcd j.natAbs := by
    have he : -K = linear (t*a) (v*b) j h := by
      unfold K
      rw [frequency_eq hr, linear, neg_sub]
      rfl
    rw [← Int.natAbs_neg K, he]
    exact linear_factor hb (dvd_mul_left _ _) (hbt.mul_right hab.symm)
  have hg := Nat.gcd_pos_of_pos_left s hr
  let G := r.gcd s
  let d := G / u
  have hdu : d*u = G := Nat.div_mul_cancel (Nat.dvd_gcd hur hus)
  have hd : 0 < d := Nat.div_pos (Nat.le_of_dvd hg (Nat.dvd_gcd hur hus)) hu
  have hkg : G.gcd K.natAbs * u ≤ G * u.gcd K.natAbs := by
    have hi : G.gcd K.natAbs ≤ d * u.gcd K.natAbs := by
      nth_rw 1 [← hdu]
      exact (gcd_mul' hd hu).trans (Nat.mul_le_mul_right _ (Nat.gcd_le_left _ hd))
    exact (Nat.mul_le_mul_right _ hi).trans_eq (by rw [mul_right_comm d, hdu])
  calc
    _ ≤ (G.gcd K.natAbs * (a.gcd h.natAbs * b.gcd j.natAbs)) * u := by
      rw [lcm_eq hr]
      exact Nat.mul_le_mul_right u ((gcd_mul' hg (Nat.mul_pos ha hb)).trans
        (Nat.mul_le_mul_left _ ((gcd_mul' ha hb).trans (Nat.mul_le_mul hka hkb))))
    _ = (G.gcd K.natAbs * u) * (a.gcd h.natAbs * b.gcd j.natAbs) := by ring
    _ ≤ _ := by
      refine (Nat.mul_le_mul_right _ hkg).trans ?_
      rw [mul_assoc, sq]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_left _ _))


theorem gcd_scaled {u r s t v n X : ℕ} (hu : 0 < u) (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    (hur : u ∣ r) (hus : u ∣ s) (hc : (r*s).Coprime (t*v)) (hX : X.Coprime (r*s))
    (f : ℕ) (h j : ℤ) :
    let K := dispersionSignedFrequency t v r s h j
    let A := X*f*K.natAbs
    let l := r.lcm s
    n*l * (n*l).gcd A * u ≤ n*r*s * (A.gcd n * l.gcd f * Wt u r s t v h j)^2 := by
  intro K A l
  have hl : 0 < l := Nat.lcm_pos hr hs
  have hXl : X.Coprime l := hX.coprime_dvd_right (Nat.lcm_dvd_mul r s)
  have hlf : l.gcd A ≤ l.gcd f * l.gcd K.natAbs := by
    unfold A
    rw [mul_assoc X, mul_comm X, hXl.gcd_mul_right_cancel_right]
    exact gcd_mul hl
  have hna : (n*l).gcd A ≤ A.gcd n * (l.gcd f * l.gcd K.natAbs) := by
    rw [Nat.gcd_comm A]
    exact (gcd_mul' hn hl).trans (Nat.mul_le_mul_left _ hlf)
  calc
    _ ≤ n*l * (A.gcd n * (l.gcd f * l.gcd K.natAbs)) * u :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hna)
    _ = n*l * (A.gcd n * l.gcd f) * (l.gcd K.natAbs * u) := by ring
    _ ≤ n*l * (A.gcd n * l.gcd f)^2 * (r.gcd s * (Wt u r s t v h j)^2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _))
        (gcd_reduced hu hr hs hur hus hc h j)
    _ = n * (l * r.gcd s) * (A.gcd n * l.gcd f * Wt u r s t v h j)^2 := by ring
    _ = _ := by unfold l; rw [Nat.lcm_mul_gcd, ← mul_assoc n]

theorem wt_sum {u r s t v X : ℕ} (hu : 0 < u) (hr : 0 < r) (hs : 0 < s)
    (hur : u ∣ r) (hc : (r*s).Coprime (t*v))
    (hrX : r ≤ X) (hsX : s ≤ X) (B : ℕ) :
    ∑ h ∈ r3SignedFrequencies B, ∑ j ∈ r3SignedFrequencies B, (Wt u r s t v h j : ℝ) ≤
      2 * (B:ℝ) * (4*B+u) * r3Tau X + (2*(B:ℝ)*r3Tau X)^2 := by
  let a := reduce r s
  let b := reduce s r
  have ha : 0 < a := reduce_pos hr _
  have hb : 0 < b := reduce_pos hs _
  have hab : a.Coprime b := reduce_coprime hr _
  obtain ⟨ht,hv⟩ := Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hc).1
  have hgv : (u.gcd (v * b)).Coprime (t * a) := by
    refine Nat.Coprime.mul_right ((ht.coprime_dvd_left hur).coprime_dvd_left (Nat.gcd_dvd_left _ _)) ?_
    exact (((hv.coprime_dvd_left (reduce_dvd r s)).mul_right hab).symm).coprime_dvd_left
      (Nat.gcd_dvd_right _ _)
  simp only [Wt, Nat.cast_add, Nat.cast_mul, sum_add_distrib]
  refine add_le_add ?_ ?_
  · simp only [frequency_eq hr]
    rw [sum_comm]
    exact gcd_linear hu ((Nat.le_of_dvd hr hur).trans hrX) hgv B
  · simp only [← mul_sum, ← sum_mul, sq]
    exact mul_le_mul (gcd_signed ha ((Nat.le_of_dvd hr (reduce_dvd _ _)).trans hrX) B)
      (gcd_signed hb ((Nat.le_of_dvd hs (reduce_dvd _ _)).trans hsX) B)
      (by positivity) (by positivity)

end WangS1.Phase

end
end
