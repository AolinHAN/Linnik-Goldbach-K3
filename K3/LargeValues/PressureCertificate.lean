import K3.LargeValues.MaskTables
import K3.Data.PressureData
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Eval

/-! # Integer tests for the transfer operator -/

section
/-! Dyadic angles. The recursion encloses both coordinates of every
direction by integer arithmetic, starting at multiples of π. -/
open scoped Real
namespace K3.Mask.Exact

def U : ℕ := 2^110
def S : ℕ := 2^50
def T : ℕ := 10^10

theorem u_pos : 0 < (U:ℝ) := by norm_num [U]
theorem s_pos : 0 < (S:ℝ) := by norm_num [S]
theorem t_pos : 0 < (T:ℝ) := by norm_num [T]

abbrev Interval := ℤ × ℤ

def Contains (I : Interval) (x : ℝ) := (I.1:ℝ) ≤ U*x ∧ (U:ℝ)*x ≤ I.2

def rad (a : ℤ) := Nat.sqrt (((U:ℤ)+a).toNat * (U/2))

def half (I : Interval) : Interval := (rad I.1, (rad I.2 : ℤ)+1)
def flip (I : Interval) : Interval := (-I.2,-I.1)

def quadrant (n k : ℕ) (I : Interval) : Interval :=
  let m := 2^n
  let a := k%(4*m)
  if a == m || a == 3*m then (0,0)
  else if m < a ∧ a < 3*m then flip (half I) else half I

def angle (k : ℕ) : ℕ → Interval
  | 0 => let v := (U:ℤ)*(-1)^k
         (v,v)
  | n+1 => quadrant n k (angle k n)

theorem flip_ok {I : Interval} {x : ℝ} (h : Contains I x) : Contains (flip I) (-x) := by
  unfold Contains flip
  push_cast
  constructor <;> linarith only [h.1,h.2]

theorem half_ok {I : Interval} {x : ℝ} (hx : 0 ≤ x) (h : Contains I (2*x^2-1)) :
    Contains (half I) x := by
  have hu := u_pos
  have hu' : ((U/2:ℕ):ℝ) = (U:ℝ)/2 := by norm_num [U]
  have hlo : (((U:ℤ)+I.1).toNat:ℝ) ≤ U + U*(2*x^2-1) := by
    by_cases hp : 0 ≤ (U:ℤ)+I.1
    · rw [← Int.cast_natCast,Int.toNat_of_nonneg hp]
      push_cast
      exact add_le_add le_rfl h.1
    · have hz : ((U:ℤ)+I.1).toNat = 0 := by omega
      rw [hz,Nat.cast_zero]
      linarith only [mul_nonneg hu.le (sq_nonneg x)]
  have hhi : (U:ℝ) + U*(2*x^2-1) ≤ ((U:ℤ)+I.2).toNat := by
    apply (add_le_add le_rfl h.2).trans
    exact_mod_cast (show (U:ℤ)+I.2 ≤ ((U:ℤ)+I.2).toNat by omega)
  have hl : (rad I.1:ℝ)^2 ≤ (U*x)^2 := by
    have hv : (rad I.1:ℝ)^2 ≤ ((((U:ℤ)+I.1).toNat * (U/2):ℕ):ℝ) := by
      rw [sq]
      exact_mod_cast Nat.sqrt_le _
    rw [Nat.cast_mul,hu'] at hv
    linarith only [hv,mul_le_mul_of_nonneg_right hlo hu.le]
  have hh : (U*x)^2 ≤ ((rad I.2:ℝ)+1)^2 := by
    have hv : ((((U:ℤ)+I.2).toNat * (U/2):ℕ):ℝ) < ((rad I.2:ℝ)+1)^2 := by
      rw [sq]
      exact_mod_cast Nat.lt_succ_sqrt _
    rw [Nat.cast_mul,hu'] at hv
    linarith only [hv,mul_le_mul_of_nonneg_right hhi hu.le]
  unfold Contains half
  push_cast
  exact ⟨le_of_sq_le_sq hl (by positivity),le_of_sq_le_sq hh (by positivity)⟩

end K3.Mask.Exact
end

section
open scoped Real
namespace K3.Mask.Exact

noncomputable def arg (k m : ℕ) := (k:ℝ)*π/(m*2)

theorem reduce (k : ℕ) {m : ℕ} (hm : 0 < m) :
    Real.cos (arg k m) = Real.cos (arg (k%(4*m)) m) := by
  have hc : arg k m = arg (k%(4*m)) m + ((k/(4*m):ℕ):ℝ)*(2*π) := by
    have hd := congrArg (fun v : ℕ => (v:ℝ)) (Nat.mod_add_div k (4*m))
    push_cast at hd
    unfold arg
    field_simp
    linear_combination -hd
  rw [hc,Real.cos_add_nat_mul_two_pi]

theorem quadrant_ok (n k : ℕ) (I : Interval)
    (h : Contains I (2*Real.cos (arg k (2^n))^2-1)) :
    Contains (quadrant n k I) (Real.cos (arg k (2^n))) := by
  have hm := Nat.two_pow_pos n
  rw [reduce k hm] at h ⊢
  let m := 2^n
  let a := k%(4*m)
  have hm' : 0 < m := hm
  have hf : a < 4*m := Nat.mod_lt _ (by positivity)
  have hπ := Real.pi_pos
  change Contains I (2*Real.cos (arg a m)^2-1) at h
  change Contains (if a == m || a == 3*m then (0,0)
    else if m < a ∧ a < 3*m then flip (half I) else half I) (Real.cos (arg a m))
  have h0 : 0 ≤ arg a m := by unfold arg; positivity
  have h2 : arg a m ≤ 2*π := by
    unfold arg
    rw [div_le_iff₀ (by positivity)]
    have hle : (a:ℝ) ≤ 4*m := by exact_mod_cast hf.le
    linarith only [mul_le_mul_of_nonneg_right hle hπ.le]
  have h1 : π/2 ≤ arg a m ↔ m ≤ a := by
    unfold arg
    rw [le_div_iff₀ (by positivity),show π/2*(m*2) = m*π by ring,
      mul_le_mul_iff_left₀ hπ,Nat.cast_le]
  have h3 : π + π/2 ≤ arg a m ↔ 3*m ≤ a := by
    unfold arg
    rw [le_div_iff₀ (by positivity),show (π+π/2)*(m*2) = 3*m*π by ring,
      mul_le_mul_iff_left₀ hπ]
    norm_cast
  split
  · next ha =>
    have hz : Real.cos (arg a m) = 0 := by
      rw [Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at ha
      rcases ha with ha|ha
      · rw [ha,show arg m m = π/2 by unfold arg;field_simp,Real.cos_pi_div_two]
      · rw [ha,show arg (3*m) m = π/2+π by unfold arg;push_cast;field_simp;ring,
          Real.cos_add_pi,Real.cos_pi_div_two,neg_zero]
    simp [Contains,hz]
  · split
    · next ha =>
      have hneg := Real.cos_nonpos_of_pi_div_two_le_of_le (h1.mpr ha.1.le)
        (lt_of_not_ge (mt h3.mp ha.2.not_ge)).le
      have ht := half_ok (neg_nonneg.mpr hneg) (by rw [neg_sq];exact h : Contains I _)
      simpa only [neg_neg] using flip_ok ht
    · next ha =>
      apply half_ok _ h
      rcases le_or_gt (3*m) a with hb|hb
      · rw [← Real.cos_two_pi_sub]
        apply Real.cos_nonneg_of_mem_Icc
        exact ⟨by linarith,by linarith only [h3.mpr hb]⟩
      · have hc := lt_of_not_ge (mt h1.mp (show ¬m ≤ a by
          simp only [Bool.or_eq_true,beq_iff_eq] at *
          omega))
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith,hc.le⟩

theorem angle_ok (k n : ℕ) :
    Contains (angle k n) (Real.cos (k*π/(2:ℝ)^n)) := by
  induction n with
  | zero =>
    rw [pow_zero,div_one,Real.cos_nat_mul_pi]
    unfold Contains angle
    push_cast
    exact ⟨le_rfl,le_rfl⟩
  | succ n ih =>
    rw [pow_succ,show (2:ℝ)^n = (((2:ℕ)^n:ℕ):ℝ) by push_cast;rfl]
    apply quadrant_ok
    rw [← Real.cos_two_mul,show 2*arg k (2^n) = k*π/(2:ℝ)^n by
      unfold arg;push_cast;ring]
    exact ih

end K3.Mask.Exact
end

section
/-! A shared table for the 128th roots of unity. The half-angle
recursion is checked once, independently of the pressure rows. -/
open scoped Real
namespace K3.Mask.Exact

def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => allBelow f n && f n

theorem all_ok {f : ℕ → Bool} {n : ℕ} (h : allBelow f n = true) {i : ℕ} (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h'|h'
    · exact h'.symm ▸ h.2
    · exact ih h.1 h'

def compress (n bits : ℕ) (f : ℕ → ℕ) :=
  (List.range n).foldr (fun i a => (a <<< bits) + f i) 0

def digit (v bits i : ℕ) := (v >>> (bits*i)) % 2^bits

def cosineData : ℕ := eval% compress 256 113 (fun i =>
  let z := angle (i/2) 6
  (2*(U:ℤ)+(if i%2 = 0 then z.1 else z.2)).toNat)

def cosPart (i : ℕ) : ℤ := (digit cosineData 113 i:ℤ)-2*U

def phase (k : ℕ) : Interval := (cosPart (2*(k%128)),cosPart (2*(k%128)+1))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 12000000 in
theorem phase_table : allBelow (fun k => phase k == angle k 6) 128 = true := by
  decide +kernel

theorem phase_ok (k : ℕ) : Contains (phase k) (Real.cos (k*π/64)) := by
  have h := all_ok phase_table (Nat.mod_lt k (by decide : 0 < 128))
  have he : phase k = angle (k%128) 6 := by
    have ht : phase (k%128) = phase k := by simp [phase]
    exact ht.symm.trans (eq_of_beq h)
  have hv := reduce k (by decide : 0 < 32)
  norm_num [arg] at hv
  rw [he,hv]
  simpa only [show (2:ℝ)^6=64 by norm_num] using angle_ok (k%128) 6

theorem re_ok (j m : ℕ) : Contains (phase (j*m)) ((direction j)^m).re := by
  rw [direction,← Complex.exp_nat_mul,← mul_assoc,← Complex.ofReal_natCast,
    ← Complex.ofReal_mul,Complex.exp_ofReal_mul_I_re,mul_neg,Real.cos_neg,maskAngle]
  push_cast
  rw [show (m:ℝ)*(j*π/64) = ((j*m:ℕ):ℝ)*π/64 by push_cast;ring]
  exact phase_ok _

theorem im_ok (j m : ℕ) : Contains (phase (j*m+32)) ((direction j)^m).im := by
  rw [direction,← Complex.exp_nat_mul,← mul_assoc,← Complex.ofReal_natCast,
    ← Complex.ofReal_mul,Complex.exp_ofReal_mul_I_im,mul_neg,Real.sin_neg,maskAngle,
    ← Real.cos_add_pi_div_two]
  push_cast
  rw [show (m:ℝ)*(j*π/64)+π/2 = ((j*m+32:ℕ):ℝ)*π/64 by push_cast;ring]
  exact phase_ok _

end K3.Mask.Exact
end

section
/-! Both Taylor series have the same denominator. Pairing terms
of difference m removes the phase from the scalar calculation. -/
open Finset
open scoped ComplexConjugate
namespace K3.Mask.Exact

def addN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => addN f n + f n

theorem addN_eq (f : ℕ → ℕ) (n : ℕ) : addN f n = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp [addN]
  | succ n ih => rw [addN,ih,sum_range_succ]

def den := 200^20 * Nat.factorial 20
def expNum (k p : ℕ) := k^p * 200^(20-p) * (Nat.factorial 20 / p.factorial)
def bessel (k m : ℕ) := addN (fun q => expNum k (q+m) * expNum k q) (21-m)
noncomputable def value (k m : ℕ) := (bessel k m:ℝ)/(den:ℝ)^2

theorem den_pos : 0 < (den:ℝ) := by
  unfold den
  have := Nat.factorial_pos 20
  positivity

theorem taylor_coeff (k : ℕ) (c : ℂ) {p : ℕ} (hp : p ≤ 20) :
    expTerm (amp c (k/100)) p = ((expNum k p:ℂ)/den)*c^p := by
  have he : (200:ℂ)^(20-p) * 200^p = 200^20 := by rw [← pow_add,Nat.sub_add_cancel hp]
  have hf : 0 < Nat.factorial 20 := Nat.factorial_pos _
  have he' : (200:ℂ)^(20-p) = 200^20/200^p :=
    (eq_div_iff (by norm_num)).mpr he
  unfold expTerm amp expNum den
  rw [Nat.cast_mul,Nat.cast_div_charZero (Nat.factorial_dvd_factorial hp)]
  push_cast
  rw [he',mul_pow]
  have hf' : (Nat.factorial 20:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hf.ne'
  rw [div_div,show (100:ℂ)*2=200 by norm_num,div_pow]
  field_simp
  ring

theorem coefficient_product (k m q : ℕ) {c : ℂ} (hc : ‖c‖ = 1) (hq : q+m ≤ 20) :
    expTerm (amp c (k/100)) (q+m)*expTerm (conj (amp c (k/100))) q =
      (expNum k (q+m) * (expNum k q:ℂ))/(den:ℂ)^2*c^m := by
  have he : conj (amp c (k/100)) = amp (conj c) (k/100) := by unfold amp; rw [map_mul,Complex.conj_ofReal]
  have hp : c^q * (conj c)^q = 1 := by
    rw [← mul_pow,Complex.mul_conj,Complex.normSq_eq_norm_sq,hc,one_pow,Complex.ofReal_one,one_pow]
  rw [he,taylor_coeff k c hq,taylor_coeff k (conj c) (by omega : q ≤ 20),pow_add]
  linear_combination (expNum k (q+m)*(expNum k q:ℂ)/(den:ℂ)^2*c^m) * hp

theorem diagonal (w : ℂ) (m : ℕ) :
    truncCoeff w m = ∑ q ∈ range (21-m), expTerm w (q+m)*expTerm (conj w) q := by
  rw [truncCoeff,← sum_product',← sum_filter]
  apply sum_bij' (fun p _ => p.2) (fun q _ => (q+m,q))
  · rintro ⟨p,q⟩ hp
    simp only [mem_filter,mem_product,mem_range] at hp ⊢
    omega
  · intro q hq
    simp only [mem_filter,mem_product,mem_range] at hq ⊢
    omega
  · rintro ⟨p,q⟩ hp
    simp only [mem_filter,mem_product,mem_range,Prod.mk.injEq,and_true] at hp ⊢
    omega
  · exact fun _ _ => rfl
  · rintro ⟨p,q⟩ hp
    obtain ⟨_,h⟩ := mem_filter.mp hp
    dsimp at h ⊢
    rw [show p=q+m by omega]

theorem trunc_value (k m : ℕ) {c : ℂ} (hc : ‖c‖ = 1) :
    truncCoeff (amp c (k/100)) m = (value k m:ℂ) * c^m := by
  rw [diagonal,value,bessel,addN_eq]
  push_cast
  rw [sum_div,sum_mul]
  exact sum_congr rfl fun q h => coefficient_product k m q hc (by
    have := mem_range.mp h;omega)

theorem trunc_neg (w : ℂ) (m : ℤ) :
    truncCoeff w (-m) = conj (truncCoeff w m) := by
  rw [truncCoeff,truncCoeff,sum_comm,map_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun q _ => ?_
  have h : (q:ℤ)-p = -m ↔ (p:ℤ)-q = m := by omega
  simp only [h,apply_ite (⇑(starRingEnd ℂ))]
  simp only [expTerm,map_mul,map_div₀,map_pow,Complex.conj_conj,Complex.conj_natCast,
    map_zero,mul_comm]

end K3.Mask.Exact
end

section
/-! Each coordinate is stored with a fixed offset. The checker
uses the interval endpoints directly, with no trusted rounding
operation. -/
open scoped ComplexConjugate
namespace K3.Mask.Exact

abbrev Z := ℤ × ℤ

def encode (z : Z) := ((z.2+2^52).toNat <<< 53) + (z.1+2^52).toNat
def encodeRow (n : ℕ) (f : ℕ → Z) := compress (n+1) 106 (fun i => encode (f i))
def unpack (v n : ℕ) : Z := ((digit v 53 (2*n):ℤ)-2^52,(digit v 53 (2*n+1):ℤ)-2^52)

def cj (z : Z) : Z := (z.1,-z.2)
noncomputable def number (z : Z) : ℂ := ⟨z.1,z.2⟩
noncomputable def scaled (z : Z) : ℂ := number z/(S:ℂ)

def atFreq (v n : ℕ) (j : ℤ) : Z :=
  if j.natAbs ≤ n then
    if 0 ≤ j then unpack v j.natAbs else cj (unpack v j.natAbs)
  else (0,0)

noncomputable def coeff (v n : ℕ) (j : ℤ) := scaled (atFreq v n j)

theorem coeff_off (v n : ℕ) (j : ℤ) (hj : j ∉ symBand n) : coeff v n j = 0 := by
  have h : ¬j.natAbs ≤ n := by simp only [symBand,Finset.mem_Icc] at hj;omega
  rw [coeff,atFreq,ite_eq_right h,scaled,show number (0,0) = 0 by apply Complex.ext <;> simp [number],zero_div]

theorem coeff_nat (v : ℕ) {m n : ℕ} (hm : m ≤ n) :
    coeff v n m = scaled (unpack v m) := by simp [coeff,atFreq,hm]

theorem scaled_cj (z : Z) : scaled (cj z) = conj (scaled z) := by
  rw [scaled,scaled,map_div₀,Complex.conj_natCast]
  congr 1

theorem coeff_neg (v n : ℕ) {j : ℤ} (hj : j ≠ 0) : coeff v n (-j) = conj (coeff v n j) := by
  rcases le_or_gt j.natAbs n with hm|hm
  · rcases lt_or_gt_of_ne hj with h|h
    · simp [coeff,atFreq,hm,h.not_ge,h.le,scaled_cj]
    · simp [coeff,atFreq,hm,h.not_ge,h.le,scaled_cj]
  · have h1 : j ∉ symBand n := by simp only [symBand,Finset.mem_Icc];omega
    have h2 : -j ∉ symBand n := by simp only [symBand,Finset.mem_Icc];omega
    rw [coeff_off _ _ _ h1,coeff_off _ _ _ h2,map_zero]

def coordinateOK (a : ℤ) (v : ℕ) (I : Interval) : Bool :=
  decide ((a-6)*((U:ℤ)*den^2) ≤ I.1*v*S ∧ I.2*v*S ≤ (a+6)*((U:ℤ)*den^2))

theorem coordinate_ok {a : ℤ} {k m : ℕ} {I : Interval} {x : ℝ} (h : Contains I x)
    (hc : coordinateOK a (bessel k m) I = true) :
    -(6/(S:ℝ)) ≤ value k m*x-a/S ∧ value k m*x-a/S ≤ 6/(S:ℝ) := by
  rw [coordinateOK,decide_eq_true_eq] at hc
  have hu := u_pos
  have hs := s_pos
  have hd := den_pos
  have h1 := Int.cast_le (R:=ℝ) |>.mpr hc.1
  have h2 := Int.cast_le (R:=ℝ) |>.mpr hc.2
  push_cast at h1 h2
  have hv : 0 ≤ (bessel k m:ℝ)*S := by positivity
  unfold value
  constructor <;> field_simp <;> apply le_of_mul_le_mul_left _ hu <;>
    linarith only [h1,h2,mul_le_mul_of_nonneg_right h.1 hv,mul_le_mul_of_nonneg_right h.2 hv]

end K3.Mask.Exact
end

section
open scoped ComplexConjugate
namespace K3.Mask.Exact

def coefficientTable (k : ℕ) := compress 21 432 (bessel k)

def numeratorsOK (k B : ℕ) := allBelow (fun m => digit B 432 m == bessel k m) 21

def meshOK (j B V : ℕ) : Bool :=
  allBelow (fun m =>
    let z := unpack V m
    let v := digit B 432 m
    coordinateOK z.1 v (phase (j*m)) && coordinateOK z.2 v (phase (j*m+32))) 21

theorem norm_guard {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : z.re^2 + z.im^2 ≤ r^2) :
    ‖z‖ ≤ r := by
  rw [← sq_le_sq₀ (norm_nonneg _) hr,Complex.sq_norm,Complex.normSq_apply,← sq,← sq]
  exact h

variable {k j B V : ℕ}

theorem mesh_nat (hb : numeratorsOK k B = true) (hc : meshOK j B V = true)
    {m : ℕ} (hm : m ≤ 20) :
    ‖truncCoeff (amp (direction j) (k/100)) m - coeff V 20 m‖ ≤ meshError := by
  have hm' : m < 21 := by omega
  have hz := all_ok hc hm'
  have hn := eq_of_beq (all_ok hb hm')
  dsimp only at hz
  rw [Bool.and_eq_true,hn] at hz
  have h1 := coordinate_ok (re_ok j m) hz.1
  have h2 := coordinate_ok (im_ok j m) hz.2
  have hs : meshError = 9/(S:ℝ) := by norm_num [meshError,S]
  rw [trunc_value _ _ (direction_norm _),coeff_nat V hm,hs]
  apply norm_guard (by have := s_pos; positivity)
  rw [scaled,← Complex.ofReal_natCast]
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,add_zero,Complex.div_ofReal_re,Complex.div_ofReal_im,number]
  apply (add_le_add (sq_le_sq' h1.1 h1.2) (sq_le_sq' h2.1 h2.2)).trans
  norm_num [S]

theorem mesh_bound (hb : numeratorsOK k B = true) (hc : meshOK j B V = true)
    (l : ℤ) (hl : l ∈ symBand 20) :
    ‖truncCoeff (amp (direction j) (k/100)) l - coeff V 20 l‖ ≤ meshError := by
  simp only [symBand,Finset.mem_Icc,Nat.cast_ofNat] at hl
  rcases le_or_gt 0 l with h|h
  · obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact mesh_nat hb hc (by omega)
  · let m := l.natAbs
    have h0 : (m:ℤ) ≠ 0 := by unfold m; omega
    have he : l = -(m:ℤ) := by unfold m; omega
    rw [he,trunc_neg,coeff_neg _ _ h0,← map_sub,Complex.norm_conj]
    exact mesh_nat hb hc (by unfold m;omega)

end K3.Mask.Exact
end

section
/-! Gaussian integers for the even Fourier coefficients. The
convolution has denominator S² and its residual has denominator S³. -/
open Finset
open scoped ComplexConjugate
namespace K3.Mask.Exact

def times (z w : Z) : Z := (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1)
def plus (z w : Z) : Z := (z.1+w.1,z.2+w.2)

def addZ (f : ℕ → Z) : ℕ → Z
  | 0 => (0,0)
  | n+1 => plus (addZ f n) (f n)

def convol (v V : ℕ) (k : ℤ) :=
  addZ (fun i =>
    let j : ℤ := i-10
    times (atFreq v 10 j) (atFreq V 20 (2*k-j))) 21

def difference (v V b : ℕ) (k : ℤ) : Z :=
  let p := convol v V k
  let q := atFreq v 10 k
  (p.1*S-b*q.1,p.2*S-b*q.2)

noncomputable def eig (b : ℕ) := (b:ℝ)/(S:ℝ)^2

theorem number_times (z w : Z) : number (times z w) = number z * number w := by
  apply Complex.ext <;> simp [number,times,Complex.mul_re,Complex.mul_im]

theorem number_add (z w : Z) : number (plus z w) = number z + number w := by
  apply Complex.ext <;> simp [number,plus]

theorem number_sum (f : ℕ → Z) (n : ℕ) :
    number (addZ f n) = ∑ i ∈ range n, number (f i) := by
  induction n with
  | zero => rw [addZ,sum_range_zero];apply Complex.ext <;> simp [number]
  | succ n ih => rw [addZ,number_add,ih,sum_range_succ]

theorem symSum {M : Type*} [AddCommMonoid M] (f : ℤ → M) (n : ℕ) :
    ∑ i ∈ range (2*n+1), f ((i:ℤ)-n) = ∑ j ∈ symBand n, f j := by
  refine sum_bij (fun i _ => (i:ℤ)-n) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    simp only [mem_range,symBand,mem_Icc] at hi ⊢;omega
  · intro i _ j _ h;omega
  · intro j hj
    simp only [symBand,mem_Icc] at hj
    exact ⟨(j+n).toNat,mem_range.mpr (by omega),by omega⟩

theorem convol_eq (v V : ℕ) (k : ℤ) :
    convEven (coeff v 10) (coeff V 20) k = number (convol v V k) / (S:ℂ)^2 := by
  rw [convEven,← symSum,convol,number_sum,sum_div]
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [coeff,coeff,scaled,scaled,number_times]
  ring

theorem difference_eq (v V b : ℕ) (k : ℤ) :
    deltaCoeff (coeff v 10) (coeff V 20) (eig b) k =
    number (difference v V b k) / (S:ℂ)^3 := by
  have he : number (difference v V b k) = number (convol v V k)*S-b*number (atFreq v 10 k) := by
    apply Complex.ext <;> simp [difference,number,Complex.mul_re,Complex.mul_im,mul_comm]
  rw [deltaCoeff,convol_eq,coeff,scaled,eig,he]
  push_cast
  have hs : (S:ℂ) ≠ 0 := by norm_num [S]
  field_simp

end K3.Mask.Exact
end

section
/-! Kronecker substitution for a convolution with signed
coefficients. A common bias is added after multiplication. -/
open Finset
namespace K3.Mask.Exact

theorem retrieve {b n i : ℕ} (hb : 0 < b) (a : ℕ → ℕ) (ha : ∀ j < n, a j < b) (hi : i < n) :
    ((∑ j ∈ range n, a j*b^j) / b^i) % b = a i := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    have he : ∑ j ∈ range (n+1), a j*b^j =
        a 0 + b * ∑ j ∈ range n, a (j+1)*b^j := by
      rw [sum_range_succ',add_comm,pow_zero,mul_one,mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    rw [he]
    cases i with
    | zero => rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (ha 0 (by omega))]
    | succ i =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt (ha 0 (by omega)),zero_add]
      exact ih _ (fun j hj => ha (j+1) (by omega)) (by omega)

def shift (n : ℕ) := (2:ℕ)^(112*n)
def base : ℤ := 2^112
def bias : ℤ := 2^111
def padding := eval% (List.range 61).foldl (fun a i => a + bias*shift i) (0:ℤ)
def read (v : ℤ) (i : ℕ) : ℤ := (digit (v+padding).toNat 112 i:ℤ)-bias

theorem padding_eq : padding = ∑ i ∈ range 61, bias*base^i := by
  have ht : padding = (addN (fun i => 2^111*(2^112)^i) 61:ℤ) := by decide +kernel
  rw [ht,addN_eq,Nat.cast_sum]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,bias,base]

theorem read_eq {f : ℕ → ℤ} (hf : ∀ j < 61, |f j| < bias) {i : ℕ} (hi : i < 61) :
    read (∑ j ∈ range 61, f j*base^j) i = f i := by
  let a := fun j => (f j+bias).toNat
  have h (j : ℕ) (hj : j < 61) : (a j:ℤ) = f j + bias := by
    have hv := (abs_lt.mp (hf j hj)).1
    exact Int.toNat_of_nonneg (by omega)
  have hb (j : ℕ) (hj : j < 61) : a j < 2^112 := by
    have he : base = 2*bias := by decide
    have h1 := (abs_lt.mp (hf j hj)).2
    have h2 : (a j:ℤ) < base := by rw [h j hj,he];omega
    exact_mod_cast (show (a j:ℤ) < 2^112 from h2)
  have het : (∑ j ∈ range 61, f j*base^j) + padding =
      ((∑ j ∈ range 61, a j * (2^112)^j : ℕ):ℤ) := by
    rw [padding_eq,← sum_add_distrib,Nat.cast_sum]
    apply sum_congr rfl
    intro j hj
    rw [← add_mul,Nat.cast_mul,h j (mem_range.mp hj)]
    simp only [base,Nat.cast_pow,Nat.cast_ofNat]
  rw [read,het,Int.toNat_natCast,digit,Nat.shiftRight_eq_div_pow,pow_mul,
    retrieve (by positivity) _ hb hi,h i hi,add_sub_cancel_right]

end K3.Mask.Exact
end

section
/-! A packed polynomial for each coordinate of a Hermitian vector. -/
open Finset
namespace K3.Mask.Exact

def col (b : Bool) (z : Z) : ℤ := if b then z.2 else z.1

def stretch (z : Z) (a : ℕ) : Z := (z.1*a,z.2*a)

def coded (v n : ℕ) := addZ (fun i => stretch (atFreq v n ((i:ℤ)-n)) (shift i)) (2*n+1)

def product (v V : ℕ) := times (coded v 10) (coded V 20)

def fullCoeff (v V : ℕ) (k : ℤ) :=
  addZ (fun i =>
    let j : ℤ := i-10
    times (atFreq v 10 j) (atFreq V 20 (k-j))) 21

def fast (v V : ℕ) (k : ℤ) : Z :=
  let p := product v V
  let i := (2*k+30).toNat
  (read p.1 i,read p.2 i)

theorem col_sum (b : Bool) (f : ℕ → Z) (n : ℕ) :
    col b (addZ f n) = ∑ i ∈ range n, col b (f i) := by
  induction n with
  | zero => simp [col,addZ]
  | succ n ih =>
    rw [addZ,sum_range_succ,← ih]
    cases b <;> rfl

theorem coded_eq (b : Bool) (v n : ℕ) :
    col b (coded v n) = ∑ i ∈ range (2*n+1), col b (atFreq v n ((i:ℤ)-n))*base^i := by
  rw [coded,col_sum]
  apply sum_congr rfl
  intro i _
  cases b <;> simp [col,stretch,shift,pow_mul,base]

theorem times0 (z w : Z) :
    col false (times z w) = col false z * col false w - col true z * col true w := rfl

theorem times1 (z w : Z) :
    col true (times z w) = col false z * col true w + col true z * col false w := rfl

theorem coded_product (b : Bool) (v V : ℕ) :
    col b (product v V) =
      ∑ i ∈ range 21, ∑ j ∈ range 41,
        col b (times (atFreq v 10 ((i:ℤ)-10)) (atFreq V 20 ((j:ℤ)-20))) * base^(i+j) := by
  unfold product
  cases b
  · simp only [times0,coded_eq,show 2*10+1=21 by decide,show 2*20+1=41 by decide,
      Nat.cast_ofNat,sum_mul,mul_sum,← sum_sub_distrib]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [pow_add];ring
  · simp only [times1,coded_eq,show 2*10+1=21 by decide,show 2*20+1=41 by decide,
      Nat.cast_ofNat,sum_mul,mul_sum,← sum_add_distrib]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [pow_add];ring

theorem diagonal_sum (b : Bool) (z : Z) (V : ℕ) {i : ℕ} (hi : i ∈ range 21) :
    (∑ j ∈ range 41, col b (times z (atFreq V 20 ((j:ℤ)-20))) * base^(i+j)) =
      ∑ k ∈ range 61,
        col b (times z (atFreq V 20 ((k:ℤ)-30-(i-10)))) * base^k := by
  let f := fun k : ℕ => col b (times z (atFreq V 20 ((k:ℤ)-30-(i-10)))) * base^k
  have h0 : ∑ j ∈ range 41, f (i+j) = ∑ k ∈ range 61, f k := by
    have hx := mem_range.mp hi
    rw [← sum_image (show Set.InjOn (fun j => i+j) (↑(range 41) : Set ℕ)
      from fun _ _ _ _ h => Nat.add_left_cancel h)]
    apply sum_subset
    · intro k hk
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
      rw [mem_range] at hj ⊢;omega
    · intro k _ hk
      have h : ¬((k:ℤ)-30-(i-10)).natAbs ≤ 20 := by
        intro ht
        exact hk (mem_image.mpr ⟨k-i,mem_range.mpr (by omega),by omega⟩)
      dsimp only [f]
      rw [atFreq,ite_eq_right h]
      simp [times,col]
  apply Eq.trans _ h0
  refine sum_congr rfl fun j _ => ?_
  dsimp only [f]
  rw [show ((i+j:ℕ):ℤ)-30-(i-10) = (j:ℤ)-20 by omega]

theorem unroll (b : Bool) (v V : ℕ) :
    col b (product v V) =
      ∑ i ∈ range 61, col b (fullCoeff v V ((i:ℤ)-30))*base^i := by
  rw [coded_product]
  simp only [fullCoeff,col_sum,sum_mul]
  rw [sum_comm (s:=range 61)]
  exact sum_congr rfl fun _ hi => diagonal_sum b _ V hi

end K3.Mask.Exact
end

section
/-! Every coefficient fits strictly inside its field, so carries
cannot change a neighbouring coefficient. -/
open Finset
namespace K3.Mask.Exact

theorem unpack_bound (v i : ℕ) : |(digit v 53 i:ℤ)-2^52| ≤ 2^52 := by
  have ht : digit v 53 i < 2^53 := Nat.mod_lt _ (by positivity)
  rw [abs_le];omega

theorem coord_bound (v n : ℕ) (j : ℤ) :
    |(atFreq v n j).1| ≤ 2^52 ∧ |(atFreq v n j).2| ≤ 2^52 := by
  unfold atFreq
  split
  · split
    · exact ⟨unpack_bound _ _,unpack_bound _ _⟩
    · rw [cj,abs_neg]
      exact ⟨unpack_bound _ _,unpack_bound _ _⟩
  · norm_num

theorem term_bound (v V : ℕ) (b : Bool) (j k : ℤ) :
    |col b (times (atFreq v 10 j) (atFreq V 20 k))| ≤ (2:ℤ)^105 := by
  obtain ⟨h1,h2⟩ := coord_bound v 10 j
  obtain ⟨h3,h4⟩ := coord_bound V 20 k
  have h (z w : ℤ) (hz : |z| ≤ 2^52) (hw : |w| ≤ 2^52) : |z*w| ≤ 2^104 := by
    rw [abs_mul]
    exact (mul_le_mul hz hw (abs_nonneg _) (by norm_num)).trans (by norm_num)
  cases b
  · rw [times0]
    exact (abs_sub _ _).trans ((add_le_add (h _ _ h1 h3) (h _ _ h2 h4)).trans (by norm_num))
  · rw [times1]
    exact (abs_add_le _ _).trans ((add_le_add (h _ _ h1 h4) (h _ _ h2 h3)).trans (by norm_num))

theorem full_bound (v V : ℕ) (b : Bool) (k : ℤ) : |col b (fullCoeff v V k)| < bias := by
  rw [fullCoeff,col_sum]
  apply lt_of_le_of_lt (abs_sum_le_sum_abs _ _)
  apply lt_of_le_of_lt (sum_le_sum (s:=range 21) (fun i _ => term_bound v V b ((i:ℤ)-10) (k-(i-10))))
  norm_num [sum_const,bias]

theorem recover (b : Bool) (v V : ℕ) {k : ℤ} (hk : k ∈ symBand 15) :
    read (col b (product v V)) (2*k+30).toNat = col b (convol v V k) := by
  simp only [symBand,mem_Icc,Nat.cast_ofNat] at hk
  have h := read_eq (f:=fun i => col b (fullCoeff v V ((i:ℤ)-30))) (fun _ _ => full_bound _ _ _ _)
    (show (2*k+30).toNat < 61 by omega)
  rw [unroll,← show fullCoeff v V (2*k) = convol v V k by rfl]
  rw [show ((2*k+30).toNat:ℤ)-30 = 2*k by omega] at h
  exact h

theorem fast_eq (v V : ℕ) {k : ℤ} (hk : k ∈ symBand 15) : fast v V k = convol v V k :=
  Prod.ext (recover false v V hk) (recover true v V hk)

end K3.Mask.Exact
end

section
/-! The square-root computation only proposes an upper bound.
Squaring the bound is the test used for every norm. -/
open Finset
open scoped ComplexConjugate
namespace K3.Mask.Exact

def normSq (z : Z) := z.1.natAbs^2 + z.2.natAbs^2

def cap (z : Z) := (normSq z).sqrt + 1

def residualZ (v V b : ℕ) (k : ℤ) : Z :=
  let p := fast v V k
  let q := atFreq v 10 k
  (p.1*S-b*q.1,p.2*S-b*q.2)

def caps (v V b : ℕ) :=
  compress 52 160 (fun i => if i < 21 then cap (atFreq v 10 ((i:ℤ)-10))
    else cap (residualZ v V b ((i:ℤ)-36)))

def capOK (v V b r : ℕ) :=
  allBelow (fun i => decide (normSq (atFreq v 10 ((i:ℤ)-10)) ≤ digit r 160 i ^ 2)) 21 &&
  allBelow (fun i => decide (normSq (residualZ v V b ((i:ℤ)-15)) ≤ digit r 160 (i+21) ^ 2)) 31

def missing (r : ℕ) := addN (fun i => if i == 10 then 0 else digit r 160 i) 21

def excess (r : ℕ) := addN (fun i => digit r 160 (i+21)) 31

def free (r : ℕ) := S - missing r

noncomputable def minimum (r : ℕ) := (free r:ℝ)/S

theorem number_norm {z : Z} {r : ℕ} (h : normSq z ≤ r^2) : ‖number z‖ ≤ r := by
  apply norm_guard (by positivity)
  have hr := Int.ofNat_le.mpr h
  simp only [normSq,Nat.cast_add,Nat.cast_pow,Int.natAbs_pow_two] at hr
  dsimp only [number]
  exact_mod_cast hr

theorem minimum_ok {r : ℕ} (hr : 100*missing r ≤ 99*S) :
    0.01 ≤ minimum r ∧ (missing r:ℝ)/S = 1 - minimum r := by
  have h : missing r ≤ S := by omega
  have hs := s_pos
  have h' : 100*(missing r:ℝ) ≤ 99*S := by exact_mod_cast hr
  rw [minimum,free,Nat.cast_sub h]
  constructor
  · rw [le_div_iff₀ hs]
    linarith only [h']
  · field_simp;ring

theorem minimum_bound {v V b r : ℕ} (h : capOK v V b r = true) :
    ∑ j ∈ (symBand 10).erase 0, ‖coeff v 10 j‖ ≤ (missing r:ℝ)/S := by
  rw [capOK,Bool.and_eq_true] at h
  have ht : (symBand 10).erase 0 = (symBand 10).filter (fun j => j ≠ 0) := by
    apply Finset.ext
    intro j
    simp [and_comm]
  rw [ht,sum_filter,← symSum,missing,addN_eq,Nat.cast_sum,sum_div]
  refine sum_le_sum fun i hi => ?_
  by_cases hu : i = 10
  · simp [hu]
  · have hv := of_decide_eq_true (all_ok h.1 (show i < 21 from mem_range.mp hi))
    rw [Nat.cast_ofNat,ite_eq_left (by omega : (i:ℤ)-10 ≠ 0),coeff,scaled,norm_div,Complex.norm_natCast,
      ite_eq_right (by simpa using hu : ¬(i==10)=true)]
    exact div_le_div_of_nonneg_right (number_norm hv) s_pos.le

theorem excess_bound {v V b r : ℕ} (h : capOK v V b r = true) :
    ∑ j ∈ symBand 15, ‖deltaCoeff (coeff v 10) (coeff V 20) (eig b) j‖ ≤
      (excess r:ℝ)/(S:ℝ)^3 := by
  rw [capOK,Bool.and_eq_true] at h
  rw [← symSum,excess,addN_eq,Nat.cast_sum,sum_div]
  refine sum_le_sum fun i hi => ?_
  have hv := of_decide_eq_true (all_ok h.2 (show i < 31 from mem_range.mp hi))
  have ht : (i:ℤ)-15 ∈ symBand 15 := by
    simp only [symBand,mem_Icc,Nat.cast_ofNat]
    have h' := mem_range.mp hi;omega
  rw [residualZ,fast_eq _ _ ht] at hv
  rw [difference_eq,norm_div,norm_pow,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (number_norm hv) (by positivity)

end K3.Mask.Exact
end

section
/-! Exponentiate the tabulated upper bound. A lower Taylor sum
removes the logarithm from the integer comparison. -/
open Finset
namespace K3.Mask.Exact

def eDen := T^24 * Nat.factorial 24
def eTerm (p i : ℕ) := p^i * T^(24-i) * (Nat.factorial 24 / i.factorial)
def eNum (p : ℕ) := addN (eTerm p) 25

noncomputable def pressure (p : ℕ) := (p:ℝ)/T

theorem eDen_pos : 0 < (eDen:ℝ) := by
  unfold eDen
  have ht : 0 < T := by decide
  have := Nat.factorial_pos 24
  positivity

theorem eTerm_eq (p : ℕ) {i : ℕ} (hi : i ≤ 24) :
    (eTerm p i:ℝ)/eDen = pressure p ^ i / i.factorial := by
  have hv : (T:ℝ)^(24-i) * T^i = T^24 := by rw [← pow_add,Nat.sub_add_cancel hi]
  have he : (T:ℝ)^(24-i) = T^24/T^i := (eq_div_iff (pow_ne_zero _ t_pos.ne')).mpr hv
  have h0 := t_pos
  have h1 := Nat.factorial_pos 24
  have h2 := Nat.factorial_pos i
  rw [eTerm,Nat.cast_mul,Nat.cast_div_charZero (Nat.factorial_dvd_factorial hi),eDen,pressure]
  push_cast
  rw [he,div_pow]
  field_simp

theorem exp_lb (p : ℕ) : (eNum p:ℝ)/eDen ≤ Real.exp (pressure p) := by
  have hp : 0 ≤ pressure p := by unfold pressure; positivity
  apply le_trans _ (Real.sum_le_exp_of_nonneg hp 25)
  rw [eNum,addN_eq,Nat.cast_sum,sum_div]
  exact le_of_eq (sum_congr rfl fun _ h => eTerm_eq _ (Nat.le_of_lt_succ (mem_range.mp h)))

def errNum := 8*2^21*S+9*41*Nat.factorial 21
def errDen := Nat.factorial 21*S

theorem errDen_pos : 0 < (errDen:ℝ) := by
  have hs := s_pos
  have := Nat.factorial_pos 21
  rw [errDen,Nat.cast_mul]
  positivity

theorem exact_error : pressureError = (errNum:ℝ)/errDen := by
  norm_num [pressureError,truncError,meshError,errNum,errDen,S,Nat.factorial]

def budget (b p r : ℕ) : Bool :=
  decide ((2*errNum*S^3 + excess r*errDen)*eDen + b*free r*eDen*errDen ≤
    eNum p*S^2*free r*errDen)

theorem budget_ok {b p r : ℕ} (h : budget b p r = true) :
    2*pressureError+(excess r:ℝ)/(S:ℝ)^3 ≤
      (Real.exp (pressure p)-eig b)*minimum r := by
  rw [budget,decide_eq_true_eq] at h
  have hc := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at hc
  have h0 : 0 ≤ minimum r := by unfold minimum; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right (sub_le_sub_right (exp_lb p) (eig b)) h0)
  have he := errDen_pos
  have hd := eDen_pos
  have hs := s_pos
  rw [exact_error,eig,minimum]
  field_simp
  linarith only [hc]

end K3.Mask.Exact
end

section
/-! Soundness of a single pressure record. Neither the origin of
the vector nor the iteration count occurs in this theorem. -/
open scoped ComplexConjugate
namespace K3.Mask.Exact

abbrev Candidate := ℕ × ℕ × ℕ × ℕ

def success (j B p : ℕ) (a : Candidate) : Bool :=
  let (V,v,b,r) := a
  unpack v 0 == ((S:ℤ),0) &&
    meshOK j B V && capOK v V b r && 100*missing r ≤ 99*S && budget b p r

theorem coeff_zero {v : ℕ} (hv : unpack v 0 = ((S:ℤ),0)) : coeff v 10 0 = 1 := by
  have hs : (S:ℂ) ≠ 0 := by norm_num [S]
  rw [coeff,atFreq]
  simp only [Int.natAbs_zero,zero_le,ite_true,hv,scaled]
  have he : number ((S:ℤ),0) = (S:ℂ) := by apply Complex.ext <;> simp [number]
  rw [ite_eq_left le_rfl,he,div_self hs]

theorem success_proof {j k B p : ℕ} {a : Candidate}
    (hk : k ≤ 200) (hb : numeratorsOK k B = true) (ha : success j B p a = true) :
    PressureRow (direction j) (k/100) (pressure p) (minimum a.2.2.2)
      (eig a.2.2.1) (coeff a.2.1 10) (coeff a.1 20) := by
  obtain ⟨V,v,b,r⟩ := a
  simp only [success,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ha
  obtain ⟨⟨⟨⟨hn,hmesh⟩,hr⟩,hm⟩,hcost⟩ := ha
  have h1 := coeff_zero hn
  have h2 := minimum_ok hm
  refine ⟨direction_norm _,?_,coeff_off _ _,coeff_off _ _,?_,h1,h2.1,?_,mesh_bound hb hmesh,?_⟩
  · rw [abs_of_nonneg (by positivity)]
    linarith only [show (k:ℝ) ≤ 200 by exact_mod_cast hk]
  · intro m _
    by_cases h : m = 0
    · simp [h,h1]
    · exact coeff_neg _ _ h
  · exact (minimum_bound hr).trans_eq h2.2
  · exact (add_le_add le_rfl (excess_bound hr)).trans (budget_ok hcost)

end K3.Mask.Exact
end

section
/-! Search for a short test vector. All operations here produce
candidate integers, each checked separately by success. -/
namespace K3.Mask.Exact

def roundCoord (i : ℕ) (n : ℕ) :=
  let d := (U:ℤ)*den^2
  ((phase i).1*n*S + d/2)/d

def rounded (j B : ℕ) : ℕ := encodeRow 20 fun m =>
  let a := digit B 432 m
  (roundCoord (j*m) a,roundCoord (j*m+32) a)

def nextVector (v V : ℕ) :=
  let p := product v V
  let d := read p.1 30
  encodeRow 10 fun i =>
    let k := 2*i+30
    ((read p.1 k*S + d/2)/d,(read p.2 k*S + d/2)/d)

def iterate (V : ℕ) : ℕ → ℕ → ℕ
  | 0, v => v
  | n+1, v =>
    let z := nextVector v V
    if z == v then v else iterate V n z

def search (j B : ℕ) : Candidate :=
  let V := rounded j B
  let v := iterate V 48 (encodeRow 10 (fun i => if i == 0 then ((S:ℤ),0) else (0,0)))
  let b := (convol v V 0).1.toNat
  (V,v,b,caps v V b)

end K3.Mask.Exact
end

section
/-! Five directions share a common set of Taylor numerators. The
13 batches at each positive tilt cover all 65 directions. -/
namespace K3.Mask.Exact

def propose (k l : ℕ) : List Candidate :=
  let B := coefficientTable k
  (List.range 5).map (fun i => search (l+i) B)

def batchTest (k B l : ℕ) (a : List Candidate) :=
  allBelow (fun i => success (l+i) B (entry (l+i) k) (a[i]?.getD (0,0,0,0))) 5

def Batch (k B l u : ℕ) : Prop :=
  ∀ j : ℕ, l ≤ j → j < u → ∃ a, success j B (entry j k) a = true

theorem five {k B l : ℕ} (a : List Candidate) (ht : batchTest k B l a = true) :
    Batch k B l (l+5) := by
  intro j hj hj'
  have he := all_ok ht (show j-l < 5 by omega)
  rw [Nat.add_sub_of_le hj] at he
  exact ⟨_,he⟩

theorem append {k B l m u : ℕ} (h1 : Batch k B l m) (h2 : Batch k B m u) :
    Batch k B l u := by
  intro j hj hj'
  rcases lt_or_ge j m with h|h
  · exact h1 j hj h
  · exact h2 j h hj'

def Accept (k : ℕ) := ∃ B, numeratorsOK k B = true ∧ Batch k B 0 65

def Slopes (l u : ℕ) := ∀ k, l ≤ k → k < u → Accept k

theorem single {k : ℕ} (h : Accept k) : Slopes k (k+1) := by
  intro n hn hn'
  rwa [show n=k by omega]

theorem join {l m u : ℕ} (h : Slopes l m) (h' : Slopes m u) : Slopes l u := by
  intro n hn hn'
  rcases lt_or_ge n m with h1|h1
  · exact h n hn h1
  · exact h' n h1 hn'

end K3.Mask.Exact
end
