import K3.Data.MaskData
import K3.LargeValues.MaskPolynomials
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Logarithmic inequalities and the polynomial test -/

section
/-! A second, independent logarithm check at the precision
needed for the 6,760 inequalities. The series is summed over
a common integer denominator before rounding. -/
open Finset
namespace K3.Mask.Exact

def W : ℕ := 10^14

theorem w_pos : 0 < (W:ℝ) := by norm_num [W]

def logTerm (a b j : ℕ) := a^j * b^(47-j) * (Nat.factorial 47 / j)
def logNum (a b : ℕ) := addN (fun i => logTerm a b (2*i+1)) 24
def logDen (b : ℕ) := b^47 * Nat.factorial 47
def logLo (p q : ℕ) := 2*W*logNum (p-q) (p+q) / logDen (p+q)
def logHi (p q : ℕ) := logLo p q + 2

theorem term_eq (a : ℕ) {b j : ℕ} (hb : 0 < b) (hj : 0 < j) (hj' : j ≤ 47) :
    (logTerm a b j:ℝ) / logDen b = ((a:ℝ)/b)^j/j := by
  have hv : (b:ℝ)^(47-j)*(b:ℝ)^j = b^47 := by rw [← pow_add,Nat.sub_add_cancel hj']
  have he := (eq_div_iff (show (b:ℝ)^j ≠ 0 by positivity)).mpr hv
  have hf := Nat.factorial_pos 47
  rw [logTerm,Nat.cast_mul,Nat.cast_div_charZero (Nat.dvd_factorial hj hj'),logDen]
  simp only [Nat.cast_mul,Nat.cast_pow,he,div_pow]
  field_simp

theorem sum_eq (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (logNum a b:ℝ) / logDen b = ∑ i ∈ range 24, ((a:ℝ)/b)^(2*i+1)/(2*i+1) := by
  rw [logNum,addN_eq,Nat.cast_sum,sum_div]
  refine sum_congr rfl fun i hi => ?_
  have ht := mem_range.mp hi
  rw [term_eq _ hb (by omega) (by omega)]
  push_cast
  rfl

theorem series_tail {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1/2) :
    z^(2*24+1)/(1-z^2) ≤ 1/(2*W) := by
  have hp := pow_le_pow_left₀ hz hz' 2
  apply le_trans (div_le_div₀ (by norm_num : (0:ℝ) ≤ (1/2)^(2*24+1)) (pow_le_pow_left₀ hz hz' _)
    (by norm_num : (0:ℝ) < 1-(1/2)^2) (sub_le_sub_left hp 1))
  norm_num [W]

theorem floor_division (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b < ((a/b:ℕ):ℝ)+1 := by
  rw [le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor
  · exact_mod_cast Nat.div_mul_le_self a b
  · exact_mod_cast (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self (a/b))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem log_bounds {p q : ℕ} (hq : 0 < q) (hl : q ≤ p) (hr : p ≤ 3*q) :
    (logLo p q:ℝ) ≤ W*Real.log ((p:ℝ)/q) ∧ W*Real.log ((p:ℝ)/q) ≤ logHi p q := by
  have hb : 0 < p+q := by omega
  let z := ((p-q:ℕ):ℝ)/(p+q)
  have h0 : 0 ≤ z := by unfold z;positivity
  have h1 : z ≤ 1/2 := by
    unfold z
    rw [Nat.cast_sub hl,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [show (p:ℝ) ≤ 3*q by exact_mod_cast hr]
  have he : (1+z)/(1-z) = (p:ℝ)/q := by
    have hx : 0 < (p:ℝ)+q := by positivity
    have hy : 0 < 1-z := by linarith
    rw [div_eq_div_iff hy.ne' (by positivity)]
    unfold z
    rw [Nat.cast_sub hl]
    field_simp
    ring
  have hh : z < 1 := h1.trans_lt (by norm_num)
  have hs := Real.sum_range_le_log_div h0 hh 24
  have ht := (Real.log_div_le_sum_range_add h0 hh 24).trans
    (add_le_add le_rfl (series_tail h0 h1))
  have hf := Nat.factorial_pos 47
  have hd : 0 < logDen (p+q) := by unfold logDen;positivity
  have hw := w_pos
  have hn := floor_division (2*W*logNum (p-q) (p+q)) hd
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc,sum_eq _ hb] at hn
  have hZ : z = ((p-q:ℕ):ℝ)/((p+q:ℕ):ℝ) := by unfold z;rw [Nat.cast_add]
  rw [he,hZ] at hs ht
  rw [logHi,Nat.cast_add,Nat.cast_ofNat,logLo]
  have hu : 2*(W:ℝ)*(1/(2*W)) = 1 := by field_simp
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hs hw.le,
    mul_le_mul_of_nonneg_left ht hw.le,hn.1,hn.2,hu]

end K3.Mask.Exact
end

section
/-! Bound entropy with three logarithms of positive rational
numbers. Only the reciprocal of the small mass needs rescaling. -/
namespace K3.Mask.Exact

def C0 := 2*T
def topLog (p e : ℕ) := logHi C0 (p*2^e) + e*logHi 2 1

def entropyI (b e : ℕ) : ℤ :=
  -((C0-b:ℕ):ℤ)*logLo C0 (C0-b) + (b:ℤ)*topLog b e +
    ((C0-2*b:ℕ):ℤ)*logHi C0 (C0-2*b) + (b:ℤ)*logHi 2 1

def massOK (v e : ℕ) :=
  let b := twice v
  decide (0 < b ∧ 3*b < C0 ∧ b*2^e ≤ C0 ∧ C0 ≤ 3*(b*2^e))

theorem c0_pos : 0 < C0 := by decide
theorem c0_eq : (C0:ℝ) = 2*T := by rw [C0,Nat.cast_mul,Nat.cast_ofNat]

theorem logTwo :
    (logLo 2 1:ℝ) ≤ W*Real.log 2 ∧ W*Real.log 2 ≤ logHi 2 1 := by
  simpa using (log_bounds (p:=2) (q:=1) (by decide) (by decide) (by decide))

theorem logChange {p : ℕ} {x : ℝ} (_hp : 0 < p) (hx : x = (p:ℝ)/C0) :
    W * Real.log x = -(W * Real.log ((C0:ℝ)/p)) := by
  rw [hx,← inv_div,Real.log_inv,mul_neg]

theorem logTop {p e : ℕ} (hp : 0 < p) (hl : p*2^e ≤ C0) (hr : C0 ≤ 3*(p*2^e)) :
    W * Real.log ((C0:ℝ)/p) ≤ topLog p e := by
  have hc := c0_pos
  have h0 : 0 < p*2^e := by positivity
  have hv := (log_bounds h0 hl hr).2
  have he : Real.log ((C0:ℝ)/p) =
      Real.log ((C0:ℝ)/(p*2^e:ℕ)) + e*Real.log 2 := by
    rw [← Real.log_pow,← Real.log_mul (by positivity) (by positivity),Nat.cast_mul,
      Nat.cast_pow,Nat.cast_ofNat]
    congr 1
    field_simp
  rw [he,topLog,Nat.cast_add,Nat.cast_mul e]
  linarith only [hv,mul_le_mul_of_nonneg_left logTwo.2 (Nat.cast_nonneg e)]

variable {v e : ℕ}

theorem mass_beta : β v = (twice v:ℝ)/C0 := by rw [β,c0_eq]

theorem mass_ok (hm : massOK v e = true) :
    0 < β v ∧ β v < 1/3 := by
  simp only [massOK,decide_eq_true_eq] at hm
  have ht := c0_pos
  rw [mass_beta]
  exact ⟨div_pos (Nat.cast_pos.mpr hm.1) (Nat.cast_pos.mpr ht),
    (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by
      linarith only [show 3*(twice v:ℝ) < C0 by exact_mod_cast hm.2.1])⟩

theorem entropy_ok (hm : massOK v e = true) :
    (C0:ℝ)*W*entropy (β v) ≤ (entropyI (twice v) e:ℝ) := by
  simp only [massOK,decide_eq_true_eq] at hm
  obtain ⟨h1,h2,h3,h4⟩ := hm
  have h5 : 0 < C0-twice v := by omega
  have h6 : 0 < C0-2*twice v := by omega
  have hc := c0_pos
  have hi : (C0:ℝ)*β v = twice v := by rw [mass_beta];field_simp
  have hx : (C0:ℝ)*(1-β v) = (C0-twice v:ℕ) := by
    rw [mul_sub,mul_one,hi,Nat.cast_sub (by omega)]
  have hy : (C0:ℝ)*(1-2*β v) = (C0-2*twice v:ℕ) := by
    rw [mul_sub,mul_one,mul_left_comm,hi,Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat]
  have hl := (log_bounds h5 (p:=C0) (by omega) (by omega)).1
  have hu := (log_bounds h6 (p:=C0) (by omega) (by omega)).2
  have hb := logTop h1 h3 h4
  have h0 : (C0:ℝ) ≠ 0 := by positivity
  have he : (C0:ℝ)*W*entropy (β v) =
      ((C0-twice v:ℕ):ℝ)*(W*Real.log (1-β v)) - (twice v:ℝ)*(W*Real.log (β v)) -
      ((C0-2*twice v:ℕ):ℝ)*(W*Real.log (1-2*β v)) + (twice v:ℝ)*(W*Real.log 2) := by
    unfold entropy
    rw [← hx,← hy]
    linear_combination (W*(Real.log 2-Real.log (β v))) * hi
  rw [he,logChange (x:=1-β v) h5 ((eq_div_iff h0).mpr (by rw [mul_comm,hx])),
    logChange h1 mass_beta,logChange (x:=1-2*β v) h6 ((eq_div_iff h0).mpr (by rw [mul_comm,hy])),entropyI]
  simp only [Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_natCast]
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (C0-twice v)),
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (C0-2*twice v)),
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (twice v)),
    mul_le_mul_of_nonneg_left logTwo.2 (Nat.cast_nonneg (twice v))]

end K3.Mask.Exact
end

section
/-! Cross-multiply both comparisons at the common scale 10⁹. -/
namespace K3.Mask.Exact

def billion (i : ℕ) := tNum i * 1250000

def gapOK (i v e : ℕ) (g l : ℤ) : Bool :=
  let J := (l-g)*W*10^9
  let t := (billion i:ℤ)
  decide ((logHi 2 1:ℤ)*(t+9791)*(100*T) ≤ J ∧
    50*entropyI (twice v) e*10^9-J ≤ (logLo 2 1:ℤ)*(t-9791)*(100*T))

theorem level_id (i : ℕ) :
    meshT i + maskSlack = ((billion i:ℝ)+9791)/10^9 ∧
    meshT i - maskSlack = ((billion i:ℝ)-9791)/10^9 := by
  unfold billion maskSlack meshT
  push_cast
  constructor <;> ring

theorem gap_ok {i v e : ℕ} {g l : ℤ} (hm : massOK v e = true) (h : gapOK i v e g l = true) :
    Real.log 2 * (meshT i + maskSlack) ≤ height l-height g ∧
    entropy (β v) - (height l-height g) ≤ Real.log 2 * (meshT i-maskSlack) := by
  simp only [gapOK,decide_eq_true_eq] at h
  have h1 := Int.cast_le (R:=ℝ) |>.mpr h.1
  have h2 := Int.cast_le (R:=ℝ) |>.mpr h.2
  push_cast at h1 h2
  have hb : 9791 ≤ (billion i:ℝ) := by
    have ht : 9791 ≤ billion i := by unfold billion tNum;omega
    exact_mod_cast ht
  have he := entropy_ok hm
  rw [c0_eq] at he
  have hw := w_pos
  have ht := t_pos
  rw [(level_id i).1,(level_id i).2,height,height]
  constructor
  · field_simp
    apply le_of_mul_le_mul_left _ hw
    have hu := mul_le_mul_of_nonneg_right logTwo.2
      (show (0:ℝ) ≤ (billion i+9791)*(100*T) by positivity)
    linarith only [h1,hu]
  · field_simp
    apply le_of_mul_le_mul_left _ hw
    have hl := mul_le_mul_of_nonneg_right logTwo.1
      (mul_nonneg (sub_nonneg.mpr hb) (show (0:ℝ) ≤ 100*T by positivity))
    linarith only [h2,hl,he]

end K3.Mask.Exact
end

section
/-! Rational comparison with the projection threshold. The trial
abscissa is written in reciprocal coordinates. -/
open scoped Real
namespace K3.Mask.Exact

def threshold (R j : ℕ) : ℤ := (R:ℤ)*(angle 1 7).1 + 24000*(phase j).1
def comparePoint (v R j u : ℕ) := decide (W < u ∧ u ≤ 3*W ∧
  (width v:ℤ)*(u^2+W^2)*(10^6*U) ≤
    2*u*W*(threshold R j*T-centre v*(10^6*U)))

noncomputable def trial (u : ℕ) := (W:ℝ)/u

theorem threshold_lb {i R : ℕ} (h : radius i = (R:ℝ)/1000000) (j : ℕ) :
    (threshold R j:ℝ)/(10^6*U) ≤ directionLevel (radius i) j := by
  have hu := u_pos
  have hx := (angle_ok 1 7).1
  have hy := (phase_ok j).1
  norm_num at hx
  rw [directionLevel,h,maskAngle,threshold,div_le_iff₀ (by positivity)]
  push_cast
  linarith only [hy,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg R)]

theorem compare_point {v R j u i : ℕ} (h : radius i = (R:ℝ)/1000000)
    (hw : 0 < width v) (hc : comparePoint v R j u = true) :
    mid v + halfWidth v < directionLevel (radius i) j ∧
      0 < trial u ∧ trial u ≤ 1 ∧
      mid v + halfWidth v*abscissa (trial u) ≤ directionLevel (radius i) j := by
  rw [comparePoint,decide_eq_true_eq] at hc
  obtain ⟨h1,_,h2⟩ := hc
  have hu : 0 < u := (show 0 < W by decide).trans h1
  have hu' := u_pos
  have hw' := w_pos
  have ht := t_pos
  have hr : 0 < trial u := div_pos hw' (by positivity)
  have hr' : trial u < 1 := (div_lt_one (by positivity)).mpr (Nat.cast_lt.mpr h1)
  have hv : mid v + halfWidth v*abscissa (trial u) ≤ directionLevel (radius i) j := by
    apply le_trans _ (threshold_lb h j)
    have ha := Int.cast_le (R:=ℝ) |>.mpr h2
    push_cast at ha
    unfold mid halfWidth abscissa trial
    rw [inv_div]
    field_simp
    linarith only [ha]
  have h0 : 1 < abscissa (trial u) := by
    simpa [abscissa] using abscissa_strict hr hr' le_rfl
  have hd : 0 < halfWidth v := div_pos (by positivity) ht
  exact ⟨lt_of_lt_of_le (by linarith only [mul_lt_mul_of_pos_left h0 hd]) hv,hr,hr'.le,hv⟩

end K3.Mask.Exact
end

section
/-! The exterior potential is bounded from below at W/u by
an integer comparison. No root operation is needed for this test. -/
open Finset
namespace K3.Mask.Exact

def trialI (v u : ℕ) :=
  sumI (fun j => mode v j*(W:ℤ)^j*(u:ℤ)^(18-j)) 19

def lowerOK (v u : ℕ) (l : ℤ) := decide
  (l*W*(u:ℤ)^18 ≤ 100*((twice v:ℤ)*logLo u W*u^18 + W*trialI v u))

theorem trial_sum (v : ℕ) {u : ℕ} (hu : 0 < u) :
    (∑ j ∈ Icc 1 18, signedCoeffs (A v) 1 j * trial u ^ j) =
      (trialI v u:ℝ)/(T*(u:ℝ)^18) := by
  rw [trialI,sumI_eq,modes19,show mode v 0 = 0 from ite_eq_left rfl,zero_mul,zero_mul,zero_add,
    Int.cast_sum,sum_div]
  refine sum_congr rfl fun j hj => ?_
  have ht := t_pos
  have hp : (u:ℝ)^(18-j)*(u:ℝ)^j = u^18 := by rw [← pow_add,Nat.sub_add_cancel (mem_Icc.mp hj).2]
  rw [signedCoeffs,one_pow,mul_one,A,trial,div_pow,eq_div_iff (by positivity),← hp]
  push_cast
  field_simp

theorem trial_compare {P A B x l t w u : ℝ}
    (hu : 0 < u) (ht : 0 < t) (hw : 0 < w) (ha : 0 ≤ A)
    (h : l*w*u^18 ≤ 100*(A*P*u^18+w*B)) (h' : P ≤ w*x) :
    l/(100*t) ≤ -2*(A/(2*t))*(-x) + B/(t*u^18) := by
  field_simp
  apply le_of_mul_le_mul_left _ hw
  linarith only [h,mul_le_mul_of_nonneg_right h' (show 0 ≤ A*u^18 by positivity)]

theorem lower_ok {v R j u : ℕ} {l : ℤ} (hc : comparePoint v R j u = true)
    (hl : lowerOK v u l = true) : height l ≤ exterior (signedCoeffs (A v) 1) (β v) (trial u) := by
  rw [comparePoint,decide_eq_true_eq] at hc
  have hL : l*W*(u:ℤ)^18 ≤ 100*((twice v:ℤ)*logLo u W*u^18 + W*trialI v u) :=
    of_decide_eq_true hl
  have h1 : 0 < W := by decide
  have hu := h1.trans hc.1
  have hv := (log_bounds h1 hc.1.le hc.2.1).1
  have ht := t_pos
  have hw := w_pos
  have he : Real.log (trial u) = -Real.log ((u:ℝ)/W) := by
    rw [trial,← inv_div,Real.log_inv]
  have ha := Int.cast_le (R:=ℝ) |>.mpr hL
  push_cast at ha
  rw [height,exterior,trial_sum v hu,he,β]
  exact trial_compare (Nat.cast_pos.mpr hu) ht hw (Nat.cast_nonneg _) ha hv

end K3.Mask.Exact
end

section
/-! The Boolean test for one polynomial. All columns of the
certificate are witnesses. The endpoints, both logarithmic gaps
and every interior secant are checked against the pressure table. -/
namespace K3.Mask.Exact

def aux (v i : ℕ) := digit (v >>> 840) 48 i
def node (v : ℕ) := aux v 0
def ceilingI (v : ℕ) : ℤ := (aux v 1:ℤ)-2^47
def floorI (v : ℕ) : ℤ := (aux v 2:ℤ)-2^47
def idx (v i : ℕ) := digit (aux v 3) 9 i

def rowTest (i R j v : ℕ) : Bool :=
  let g := ceilingI v
  let l := floorI v
  let e := idx v 4
  let u := node v
  decide (0 < width v) && massOK v e && comparePoint v R j u &&
    divisionOK v && positiveOK (diff (diff (read (curve v)))) &&
    positiveOK (read (quotient v)) &&
    endOK v j g (-1) (idx v 0) && endOK v j g 1 (idx v 1) &&
    lowerOK v u l && gapOK i v e g l &&
    piecesOK v j g (idx v 2) (idx v 3)

theorem row_ok {i R j v : ℕ} (hs : Slopes 1 201) (hj : j ≤ 64)
    (h : radius i = (R:ℝ)/1000000) (ht : rowTest i R j v = true) :
    PolynomialRow (table hs j hj) (A v) (β v) (mid v) (halfWidth v)
      (directionLevel (radius i) j) (meshT i) (height (ceilingI v))
      (trial (node v)) (height (floorI v)) := by
  simp only [rowTest,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hw,hm⟩,hc⟩,hd⟩,hp⟩,hq⟩,hl⟩,hr⟩,hb⟩,hg⟩,ha⟩ := ht
  have hw' := of_decide_eq_true hw
  have hx := compare_point h hw' hc
  have hf := mass_ok hm
  have hk := gap_ok hm hg
  refine ⟨div_pos (Nat.cast_pos.mpr hw') t_pos,hx.1,hf.1,hf.2,
    convex_ok hp,weight_ok hd hq,partition_ok hs hj hw' ha,?_,?_,hx.2,lower_ok hc hb,hk.1,hk.2⟩
  · simpa only [Int.cast_neg,Int.cast_one] using end_ok hs hj (by norm_num) hl
  · simpa only [Int.cast_one] using end_ok hs hj (by norm_num) hr

end K3.Mask.Exact
end

section
/-! Transfer the finite inequalities to the exact directions and
thresholds of the theorem. -/
namespace K3.Mask.Exact

theorem radial_eq {i : ℕ} (hi : i < 104) :
    radius i = (radial i:ℝ)/1000000 := by
  suffices he : ∀ k : Fin 104, radius k.val = (radial k.val:ℝ)/1000000 from he ⟨i,hi⟩
  have eq (a b : ℕ → ℕ) (h : ∀ k : Fin 104, a k.val = b k.val) :
      ∀ k : Fin 104, (a k.val:ℝ)/1000000 = (b k.val:ℝ)/1000000 := by
    intro k;rw [h]
  unfold radius
  apply eq
  decide +kernel

def cleared (i j : ℕ) := rowTest i (radial i) j (record i j)

def Board (l r : ℕ) : Prop :=
  ∀ j : ℕ, l ≤ j → j < r → cleared (j/65) (j%65) = true

theorem range_ok {l : ℕ}
    (h : allBelow (fun k => cleared ((l+k)/65) ((l+k)%65)) 5 = true) :
    Board l (l+5) := by
  intro i hi hi'
  have ht : cleared ((l+(i-l))/65) ((l+(i-l))%65) = true :=
    all_ok h (show i-l < 5 by omega)
  rwa [Nat.add_sub_of_le hi] at ht

theorem join_board {l m r : ℕ} (h : Board l m) (h' : Board m r) : Board l r := by
  intro n hn hn'
  rcases lt_or_ge n m with h1|h1
  · exact h n hn h1
  · exact h' n h1 hn'

theorem tables (hs : Slopes 1 201) (hb : Board 0 6760) : MaskTables := by
  intro j hj hj'
  obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hj
  have hj0 : j ≤ 64 := by omega
  refine ⟨table hs j hj0,?_⟩
  intro i hi
  have ht := hb (i*65+j) (by omega) (by omega)
  rw [show (i*65+j)/65 = i by omega,show (i*65+j)%65 = j by omega] at ht
  exact ⟨_,_,_,_,_,_,_,row_ok hs hj0 (radial_eq hi) ht⟩

end K3.Mask.Exact
end
