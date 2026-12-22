import K3.LargeValues.PressureCertificate

/-! # Exact basis changes and the secant partition -/

section
/-! Negative tilts come from reflection in the imaginary axis.
A table of nonnegative integers covers every direction. -/
open scoped Real ComplexConjugate
namespace K3.Mask.Exact

def pNum (j k : ℕ) :=
  if k < 200 then entry (64-j) (200-k) else if k = 200 then 0 else entry j (k-200)

theorem opposite {j : ℕ} (hj : j ≤ 64) : direction ↑(64-j) = -conj (direction j) := by
  have he : maskAngle ↑(64-j) = π-maskAngle j := by
    unfold maskAngle
    rw [Int.ofNat_sub hj]
    push_cast; ring
  rw [direction,he,neg_sub,Complex.ofReal_sub,sub_mul,sub_eq_add_neg,Complex.exp_add,
    Complex.exp_neg_pi_mul_I,mul_neg_one,← direction_neg]
  have h : maskAngle (-(j:ℤ)) = -maskAngle j := by unfold maskAngle;push_cast;ring
  rw [direction,h,neg_neg]

theorem positive (h : Slopes 1 201) {j k : ℕ} (hj : j ≤ 64) (hk : 0 < k) (hk' : k ≤ 200) :
    ∃ δ b v V, PressureRow (direction j) (k/100) (pressure (entry j k)) δ b v V := by
  obtain ⟨B,hB,ht⟩ := h k hk (by omega)
  obtain ⟨a,ha⟩ := ht j (by omega) (by omega)
  exact ⟨_,_,_,_,success_proof hk' hB ha⟩

noncomputable def table (h : Slopes 1 201) (j : ℕ) (hj : j ≤ 64) :
    PressureTable (direction j) where
  P k := pressure (pNum j k.val)
  approved := by
    intro k
    have hk := k.isLt
    rw [pNum]
    split
    · next hl =>
      right
      right
      rw [← opposite hj,show -slope k = ((200-k.val:ℕ):ℝ)/100 by
        rw [slope,Nat.cast_sub hl.le];push_cast;ring]
      exact positive h (by omega) (by omega) (by omega)
    · next hl =>
      split
      · next he =>
        exact Or.inl (by simp [slope,he,pressure])
      · next he =>
        right
        left
        rw [show slope k = ((k.val-200:ℕ):ℝ)/100 by
          rw [slope,Nat.cast_sub (by omega : 200 ≤ k.val)];push_cast;rfl]
        exact positive h hj (by omega) (by omega)

end K3.Mask.Exact
end

section
/-! Recover ordinary power coefficients by evaluating the
Chebyshev recurrence once at the packing base. -/
open Finset
namespace K3.Mask.Exact

def sumI (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => sumI f n + f n

theorem sumI_eq (f : ℕ → ℤ) (n : ℕ) : sumI f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumI]
  | succ n ih => rw [sumI,ih,sum_range_succ]

def ordinaryCoeff : ℕ → ℕ → ℤ
  | 0, i => if i = 0 then 1 else 0
  | 1, i => if i = 1 then 1 else 0
  | j+2, i => (if i = 0 then 0 else 2*ordinaryCoeff (j+1) (i-1)) - ordinaryCoeff j i

def atBase : ℕ → ℤ
  | 0 => 1
  | 1 => base
  | j+2 => 2*base*atBase (j+1) - atBase j

theorem ends (j i : ℕ) (h : j < i) : ordinaryCoeff j i = 0 := by
  induction j using Nat.twoStepInduction generalizing i with
  | zero => simp [ordinaryCoeff,h.ne']
  | one => simp [ordinaryCoeff,h.ne']
  | more j h0 h1 =>
    rw [ordinaryCoeff,h0 i (by omega),h1 (i-1) (by omega)]
    simp

theorem coeff_abs (j i : ℕ) : |ordinaryCoeff j i| ≤ (3:ℤ)^j := by
  induction j using Nat.twoStepInduction generalizing i with
  | zero => rw [ordinaryCoeff];split <;> norm_num
  | one => rw [ordinaryCoeff];split <;> norm_num
  | more j h0 h1 =>
    rw [ordinaryCoeff]
    apply (abs_sub _ _).trans
    apply le_trans _ (show 2*3^(j+1)+3^j ≤ (3:ℤ)^(j+2) by
      simp only [pow_succ]
      linarith only [show 0 ≤ (3:ℤ)^j by positivity])
    apply add_le_add _ (h0 i)
    split
    · rw [abs_zero];positivity
    · rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℤ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (h1 _) (by norm_num)

theorem radix_sum {j n : ℕ} (hj : j < n) :
    ∑ i ∈ range n, ordinaryCoeff j i * base^i = atBase j := by
  induction j using Nat.twoStepInduction with
  | zero =>
    simp [ordinaryCoeff,show 0 < n by omega,atBase,ite_mul]
  | one =>
    simp [ordinaryCoeff,show 1 < n by omega,atBase,ite_mul]
  | more j h0 h1 =>
    simp only [ordinaryCoeff,sub_mul,sum_sub_distrib,atBase]
    rw [h0 (by omega),← h1 (by omega)]
    congr 1
    obtain _|m := n
    · omega
    rw [sum_range_succ']
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,ite_true,zero_mul,add_zero]
    rw [sum_range_succ,ends (j+1) m (by omega),zero_mul,add_zero,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

def powerCoeff (a : ℕ → ℤ) (i : ℕ) :=
  ∑ j ∈ range 19, a j * ordinaryCoeff j i

def packedCoeff (a : ℕ → ℤ) := sumI (fun j => a j*atBase j) 19

def bounded (a : ℕ → ℤ) := ∀ j < 19, |a j| ≤ (2:ℤ)^48

theorem packed_eq {a : ℕ → ℤ} (ha : bounded a) {i : ℕ} (hi : i < 61) :
    read (packedCoeff a) i = powerCoeff a i := by
  have he : packedCoeff a = ∑ k ∈ range 61, powerCoeff a k * base^k := by
    simp only [packedCoeff,sumI_eq,powerCoeff,sum_mul]
    rw [sum_comm (s:=range 61)]
    refine sum_congr rfl fun j hj => ?_
    simp only [mul_assoc,← mul_sum]
    rw [radix_sum (show j < 61 by have := mem_range.mp hj;omega)]
  have hb (k : ℕ) (_ : k < 61) : |powerCoeff a k| < bias := by
    apply (abs_sum_le_sum_abs _ _).trans_lt
    have ht (j : ℕ) (hj : j ∈ range 19) : |a j * ordinaryCoeff j k| ≤ 2^48*3^18 := by
      rw [abs_mul]
      have hx := mem_range.mp hj
      exact mul_le_mul (ha _ hx) ((coeff_abs _ _).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))) (abs_nonneg _) (by norm_num)
    exact (sum_le_sum ht).trans_lt (by norm_num [sum_const,bias])
  rw [he,read_eq hb hi]

end K3.Mask.Exact
end

/-! The polynomial represented by a packed integer and its
derivatives. -/
noncomputable section
open Polynomial Finset
namespace K3.Mask.Exact

def realPoly (n : ℕ) (D : ℝ) (p : ℕ → ℤ) :=
  ∑ i ∈ range n, Polynomial.C ((p i:ℝ)/D)*X^i

theorem cheb_power {j n : ℕ} (hj : j < n) :
    chebP j = ∑ i ∈ range n, Polynomial.C (ordinaryCoeff j i:ℝ)*X^i := by
  induction j using Nat.twoStepInduction with
  | zero => simp [chebP,ordinaryCoeff,show 0 < n by omega,ite_mul,apply_ite]
  | one => simp [chebP,ordinaryCoeff,show 1 < n by omega,ite_mul,apply_ite]
  | more j h0 h1 =>
    simp only [chebP,ordinaryCoeff,Int.cast_sub,map_sub,sub_mul,sum_sub_distrib]
    rw [h0 (by omega),h1 (by omega)]
    congr 1
    obtain _|m := n
    · omega
    conv_rhs => rw [sum_range_succ']
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,ite_true,Int.cast_zero,map_zero,
      zero_mul,add_zero]
    rw [sum_range_succ,ends (j+1) m (by omega),Int.cast_zero,map_zero,zero_mul,add_zero,mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    rw [Int.cast_mul,Int.cast_ofNat,map_mul];ring

theorem realPoly_eq {a : ℕ → ℤ} (ha : bounded a) (D : ℝ) :
    realPoly 19 D (read (packedCoeff a)) =
      ∑ j ∈ range 19, Polynomial.C ((a j:ℝ)/D)*chebP j := by
  have he : ∀ j ∈ range 19, Polynomial.C ((a j:ℝ)/D)*chebP j =
      Polynomial.C ((a j:ℝ)/D) * ∑ i ∈ range 19, Polynomial.C (ordinaryCoeff j i:ℝ)*X^i :=
    fun _ h => by rw [cheb_power (mem_range.mp h)]
  rw [sum_congr rfl he]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [packed_eq ha (show i < 61 by have := mem_range.mp hi;omega),powerCoeff,Int.cast_sum,
    sum_div,map_sum,sum_mul]
  refine sum_congr rfl fun _ _ => ?_
  rw [Int.cast_mul,mul_div_right_comm,map_mul,mul_assoc]

theorem realPoly_agree {a b : ℕ → ℤ} {n : ℕ} (D : ℝ) (h : ∀ i < n, a i = b i) :
    realPoly n D a = realPoly n D b :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

def diff (p : ℕ → ℤ) (i : ℕ) : ℤ := (i+1)*p (i+1)

theorem realPoly_diff (p : ℕ → ℤ) (n : ℕ) (D : ℝ) :
    (realPoly (n+1) D p).derivative = realPoly n D (diff p) := by
  rw [realPoly,sum_range_succ',pow_zero,mul_one,map_add,derivative_C,add_zero,derivative_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [derivative_C_mul,derivative_X_pow,Nat.add_sub_cancel,diff]
  push_cast
  rw [mul_div_assoc,map_mul]
  ring

end K3.Mask.Exact
end

section
/-! Data for a single witness. Only the first 18 Chebyshev modes
are used. The two edge equalities will check the normalization
of the constant term and the odd modes. -/
open Finset Polynomial
namespace K3.Mask.Exact

def signed (v i : ℕ) : ℤ := (digit v 40 i:ℤ)-2^39
def twice (v : ℕ) := digit v 40 0
def centre (v : ℕ) := signed v 19
def width (v : ℕ) := digit v 40 20
def mode (v j : ℕ) : ℤ := if j = 0 then 0 else signed v j
def massMode (v j : ℕ) : ℤ := if j = 0 then twice v else -(j:ℤ)*mode v j

def curve (v : ℕ) := packedCoeff (mode v)
def massCurve (v : ℕ) := packedCoeff (massMode v)

noncomputable def A (v j : ℕ) := (mode v j:ℝ)/T
noncomputable def β (v : ℕ) := (twice v:ℝ)/(2*T)
noncomputable def mid (v : ℕ) := (centre v:ℝ)/T
noncomputable def halfWidth (v : ℕ) := (width v:ℝ)/T

theorem signed_small (v j : ℕ) : |signed v j| ≤ (2:ℤ)^39 := by
  have h : digit v 40 j < 2^40 := Nat.mod_lt _ (by positivity)
  rw [signed,abs_le];omega

theorem mode_small (v j : ℕ) : |mode v j| ≤ (2:ℤ)^39 := by
  rw [mode];split
  · norm_num
  · exact signed_small v j

theorem mode_bound (v : ℕ) : bounded (mode v) :=
  fun j _ => (mode_small v j).trans (by norm_num)

theorem mass_bound (v : ℕ) : bounded (massMode v) := by
  intro j hj
  rw [massMode]
  split
  · have hm : twice v < 2^40 := Nat.mod_lt _ (by positivity)
    rw [abs_le];omega
  · rw [abs_mul,abs_neg,abs_of_nonneg (Int.natCast_nonneg _)]
    apply (mul_le_mul_of_nonneg_left (mode_small v j) (Int.natCast_nonneg j)).trans
    omega

theorem modes19 {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i ∈ range 19, f i = f 0 + ∑ i ∈ Icc 1 18, f i := by
  have he : (range 19).erase 0 = Icc 1 18 := by
    apply Finset.ext
    intro i
    simp only [mem_erase,mem_range,mem_Icc];omega
  rw [← he,add_sum_erase _ _ (by simp)]

theorem curve_eq (v : ℕ) :
    insideP (A v) = realPoly 19 T (read (curve v)) := by
  rw [curve,realPoly_eq (mode_bound v),modes19]
  simp only [show mode v 0 = 0 from ite_eq_left rfl,Int.cast_zero,zero_div,map_zero,zero_mul,zero_add]
  rfl

theorem mass_eq (v : ℕ) :
    weightP (A v) (β v) = realPoly 19 (2*T) (read (massCurve v)) := by
  rw [massCurve,realPoly_eq (mass_bound v),modes19,weightP,β]
  simp only [massMode,ite_true,Int.cast_natCast,chebP,mul_one]
  apply congrArg (Polynomial.C ((twice v:ℝ)/(2*T)) + ·)
  refine sum_congr rfl fun i hi => ?_
  have h : i ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hi).1
  rw [ite_eq_right h,Int.cast_mul,Int.cast_neg,Int.cast_natCast,A]
  apply congrArg (fun x : ℝ => Polynomial.C x * chebP i)
  ring

end K3.Mask.Exact
end

section
/-! Verify division by 1-X² by multiplying back. -/
open Finset Polynomial
namespace K3.Mask.Exact

def quotient (v : ℕ) := massCurve v / (1-base^2)

def back (q : ℕ → ℤ) (i : ℕ) :=
  (if i < 17 then q i else 0) - (if 2 ≤ i then q (i-2) else 0)

def divisionOK (v : ℕ) := allBelow (fun i =>
  read (massCurve v) i == back (read (quotient v)) i) 19

noncomputable section

theorem multiply_back (q : ℕ → ℤ) (D : ℝ) :
    realPoly 19 D (back q) = (1-X^2)*realPoly 17 D q := by
  let f := fun i => Polynomial.C ((q i:ℝ)/D)*X^i
  have h (i : ℕ) :
      Polynomial.C ((back q i:ℝ)/D)*X^i =
        (if i < 17 then f i else 0) - (if 2 ≤ i then X^2*f (i-2) else 0) := by
    unfold back f
    rw [Int.cast_sub,sub_div,map_sub,sub_mul]
    congr 1
    · split <;> simp
    · split
      · next hi =>
        rw [show (X:ℝ[X])^i = X^2*X^(i-2) by rw [← pow_add,Nat.add_sub_of_le hi]]
        ring
      · simp
  have hlo : (range 19).filter (· < 17) = range 17 := by
    apply Finset.ext
    intro i
    simp only [mem_filter,mem_range]
    omega
  rw [realPoly,sum_congr rfl (fun i _ => h i),sum_sub_distrib,← sum_filter,← sum_filter,
    hlo,sub_mul,one_mul]
  congr 1
  rw [realPoly,mul_sum]
  refine sum_bij' (fun i _ => i-2) (fun i _ => i+2) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter,mem_range] at hi ⊢;omega
  · intro i hi
    simp only [mem_filter,mem_range] at hi ⊢;omega
  · intro i hi
    simp only [mem_filter,mem_range] at hi;omega
  · intro i _;omega
  · exact fun _ _ => rfl

theorem quotient_eq {v : ℕ} (hv : divisionOK v = true) :
    weightP (A v) (β v) = (1-X^2)*realPoly 17 (2*T) (read (quotient v)) := by
  rw [mass_eq,← multiply_back]
  exact realPoly_agree _ (fun _ h => eq_of_beq (all_ok hv h))

end
end K3.Mask.Exact
end

section
/-! Bernstein coefficients on [0,1] and [-1,0]. In the
unnormalized basis, the contribution from x^i to column k is
the single binomial coefficient (16-i choose k-i). -/
open Finset Polynomial
namespace K3.Mask.Exact

def piece (p : ℕ → ℤ) (s : ℤ) (i k : ℕ) :=
  if i ≤ k then p i * s^i * (Nat.choose (16-i) (k-i):ℤ) else 0

def bern (p : ℕ → ℤ) (s : ℤ) (k : ℕ) := ∑ i ∈ range 17, piece p s i k

theorem unit_binomial {R : Type*} [CommSemiring R] (u v : R) {i : ℕ} (hi : i ≤ 16) :
    u^i*(u+v)^(16-i) =
      ∑ k ∈ range 17, if i ≤ k then
        ((Nat.choose (16-i) (k-i)):R)*u^k*v^(16-k) else 0 := by
  rw [add_pow,mul_sum,← sum_filter]
  refine sum_bij' (fun j _ => i+j) (fun k _ => k-i) ?_ ?_ ?_ ?_ ?_
  · intro j hj;simp only [mem_range,mem_filter] at hj ⊢;omega
  · intro k hk;simp only [mem_range,mem_filter] at hk ⊢;omega
  · intro j _;omega
  · intro k hk;simp only [mem_filter] at hk;omega
  · intro j _
    rw [Nat.add_sub_cancel_left,← Nat.sub_sub,pow_add]
    ring

theorem basis_eq (p : ℕ → ℤ) {u v : ℝ[X]} (h : u+v=1) {s : ℤ}
    (hu : Polynomial.C (s:ℝ)*u = X) (D : ℝ) :
    realPoly 17 D p =
      ∑ k ∈ range 17, Polynomial.C ((bern p s k:ℝ)/D)*u^k*v^(16-k) := by
  unfold bern
  simp only [Int.cast_sum,sum_div,map_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have ht := unit_binomial u v (show i ≤ 16 by have := mem_range.mp hi; omega)
  rw [h,one_pow,mul_one] at ht
  conv_lhs => rw [← hu,mul_pow,ht,mul_sum,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold piece
  split
  · rw [Int.cast_mul,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
      mul_div_right_comm,mul_div_right_comm,map_mul,map_mul,map_pow,Polynomial.C_eq_natCast]
    ring
  · simp

theorem halves {p : ℕ → ℤ} {D : ℝ} (hd : 0 < D)
    (hl : ∀ k < 17, 0 ≤ bern p (-1) k) (hr : ∀ k < 17, 0 ≤ bern p 1 k) :
    Bernstein (realPoly 17 D p) (-1) 1 := by
  apply Bernstein.divide 0
  · refine Bernstein.leaf 16 (fun j => (bern p (-1) (16-j):ℝ)/D) ?_ ?_
    · intro j _
      exact div_nonneg (show (0:ℝ) ≤ bern p (-1) (16-j) by exact_mod_cast hl (16-j) (by omega)) hd.le
    · have hb := basis_eq p (u:=-X) (v:=X+1) (s:=-1) (by ring) (by simp) D
      rw [hb,← sum_range_reflect]
      refine sum_congr rfl fun j hj => ?_
      have ht := mem_range.mp hj
      rw [show 17-1=16 by decide,show 16-(16-j)=j by omega]
      simp only [map_zero,map_neg,map_one,zero_sub,sub_neg_eq_add]
      ring
  · refine Bernstein.leaf 16 (fun j => (bern p 1 j:ℝ)/D) ?_ ?_
    · exact fun i hi => div_nonneg (show (0:ℝ) ≤ bern p 1 i by exact_mod_cast hr i (by omega)) hd.le
    · simpa only [map_zero,map_one,sub_zero] using
        (basis_eq p (u:=X) (v:=1-X) (s:=1) (by ring) (by simp) D)

end K3.Mask.Exact
end

section
/-! Both half-interval tests use the same signed-digit packing
as the convolution. The degree is at most sixteen. -/
open Finset
namespace K3.Mask.Exact

def bernCode (p : ℕ → ℤ) (s : ℤ) :=
  sumI (fun i => p i*s^i*base^i*(base+1)^(16-i)) 17

def signOK (p : ℕ → ℤ) (s : ℤ) : Bool :=
  allBelow (fun i => decide (0 < read (bernCode p s) i)) 17

def positiveOK (p : ℕ → ℤ) :=
  allBelow (fun i => decide ((p i).natAbs ≤ 2^84)) 17 && signOK p (-1) && signOK p 1

theorem code_eq (p : ℕ → ℤ) (s : ℤ) :
    bernCode p s = ∑ k ∈ range 61, bern p s k * base^k := by
  have he : ∑ k ∈ range 17, bern p s k * base^k = ∑ k ∈ range 61, bern p s k * base^k := by
    refine sum_subset (range_mono (by decide)) fun k _ hk => ?_
    have hb : bern p s k = 0 := by
      apply sum_eq_zero
      intro i hi
      have ht := mem_range.mp hi
      rw [mem_range] at hk
      rw [piece,Nat.choose_eq_zero_of_lt (by omega : 16-i < k-i)]
      simp
    rw [hb,zero_mul]
  rw [← he,bernCode,sumI_eq]
  simp only [bern,sum_mul]
  rw [sum_comm (s:=range 17) (t:=range 17)]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_assoc (p i*s^i),unit_binomial base 1 (show i ≤ 16 by have := mem_range.mp hi;omega),mul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold piece
  split <;> simp [mul_assoc]

theorem no_carry {p : ℕ → ℤ} {s : ℤ} (hs : |s| = 1)
    (hp : ∀ i < 17, |p i| ≤ 2^84) (k : ℕ) : |bern p s k| < bias := by
  have ht (i : ℕ) (hi : i ∈ range 17) : |piece p s i k| ≤ 2^84*2^16 := by
    rw [piece]
    split
    · rw [abs_mul,abs_mul,abs_pow,hs,one_pow,mul_one,abs_of_nonneg (Int.natCast_nonneg _)]
      have h : (16-i).choose (k-i) ≤ 2^16 :=
        (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
      exact mul_le_mul (hp _ (mem_range.mp hi)) (by exact_mod_cast h)
        (Int.natCast_nonneg _) (by norm_num)
    · norm_num
  exact (abs_sum_le_sum_abs _ _).trans_lt
    ((sum_le_sum ht).trans_lt (by norm_num [sum_const,bias]))

theorem sign_ok {p : ℕ → ℤ} {s : ℤ} (hs : |s| = 1)
    (hp : ∀ i < 17, |p i| ≤ 2^84) (h : signOK p s = true) {k : ℕ} (hk : k < 17) :
    0 ≤ bern p s k := by
  have ht := of_decide_eq_true (all_ok h hk)
  rw [code_eq,read_eq (fun i _ => no_carry hs hp i) (show k < 61 by omega)] at ht
  exact ht.le

theorem positive_check {p : ℕ → ℤ} {D : ℝ} (hd : 0 < D) (h : positiveOK p = true) :
    Bernstein (realPoly 17 D p) (-1) 1 := by
  rw [positiveOK,Bool.and_eq_true,Bool.and_eq_true] at h
  have hp (i : ℕ) (hi : i < 17) : |p i| ≤ 2^84 := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast of_decide_eq_true (all_ok h.1.1 hi)
  exact halves hd (fun _ hi => sign_ok (by norm_num) hp h.1.2 hi)
    (fun _ hi => sign_ok (by norm_num) hp h.2 hi)

theorem convex_ok {v : ℕ} (h : positiveOK (diff (diff (read (curve v)))) = true) :
    Bernstein (insideP (A v)).derivative.derivative (-1) 1 := by
  rw [curve_eq,realPoly_diff _ 18,realPoly_diff _ 17]
  exact positive_check t_pos h

theorem weight_ok {v : ℕ} (hd : divisionOK v = true)
    (h : positiveOK (read (quotient v)) = true) : WeightTest (A v) (β v) :=
  ⟨_,quotient_eq hd,positive_check (by have := t_pos;positivity) h⟩

end K3.Mask.Exact
end

section
/-! Tail sums at either end of the interval. The integer tests
include the two endpoint equalities which define the mass. -/
open Finset
namespace K3.Mask.Exact

def tailI (v : ℕ) (s : ℤ) (l : ℕ) :=
  sumI (fun i => if l < i then (i:ℤ)*mode v i*s^i else 0) 19

def slopeI (v : ℕ) (s : ℤ) := sumI (tailI v s) 18

def edgeOK (v : ℕ) (s : ℤ) : Bool :=
  let f := fun l => min (tailI v s l) 0
  decide (tailI v s 0 = (twice v:ℤ) ∧ 0 ≤ tailI v s 0 + sumI f 18 ∧
    0 ≤ slopeI v s + 2 * sumI (fun l => f l * l) 18)

theorem tail_eq (v : ℕ) (s : ℤ) (l : ℕ) :
    edgeTail (signedCoeffs (A v) s) l = (tailI v s l:ℝ)/T := by
  rw [tailI,sumI_eq,modes19,ite_eq_right (Nat.not_lt_zero _),zero_add,Int.cast_sum,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [signedCoeffs,A]
  split
  · push_cast
    ring
  · simp

theorem slope_eq (v : ℕ) (s : ℤ) :
    edgeD (signedCoeffs (A v) s) = (slopeI v s:ℝ)/T := by
  simp only [slopeI,sumI_eq,Int.cast_sum,sum_div,edgeD,tail_eq]

theorem neg_tail (v : ℕ) (s : ℤ) (l : ℕ) :
    min (edgeTail (signedCoeffs (A v) s) l) 0 = (min (tailI v s l) 0:ℤ)/ (T:ℝ) := by
  rw [tail_eq,Int.cast_min,Int.cast_zero,← min_div_div_right t_pos.le,zero_div]

theorem edge_ok {v : ℕ} {s : ℤ} (h : edgeOK v s = true) :
    EdgeTest (signedCoeffs (A v) s) (β v) := by
  simp only [edgeOK,decide_eq_true_eq] at h
  obtain ⟨h1,h2,h3⟩ := h
  have ht := t_pos
  constructor
  · rw [tail_eq,h1,Int.cast_natCast,β]
    ring
  · have he : (∑ l ∈ range 18, min (edgeTail (signedCoeffs (A v) s) l) 0) ≤
        ∑ l ∈ (range 18).erase 0, min (edgeTail (signedCoeffs (A v) s) l) 0 := by
      rw [sum_erase_eq_sub (by simp : 0 ∈ range 18)]
      linarith only [min_le_right (edgeTail (signedCoeffs (A v) s) 0) (0:ℝ)]
    apply le_trans _ (add_le_add le_rfl he)
    rw [tail_eq]
    simp only [neg_tail,← sum_div,← add_div]
    apply div_nonneg _ ht.le
    rw [sumI_eq] at h2
    exact_mod_cast h2
  · rw [slope_eq]
    simp only [neg_tail,div_mul_eq_mul_div,← sum_div,← mul_div_assoc,← add_div]
    apply div_nonneg _ ht.le
    rw [sumI_eq] at h3
    exact_mod_cast h3

end K3.Mask.Exact
end

section
open Finset
namespace K3.Mask.Exact

def valI (v : ℕ) (s : ℤ) := sumI (fun i => mode v i*s^i) 19
def tiltNum (k : ℕ) := (k:ℤ)-200
def offset (j k : ℕ) (x : ℤ) := tiltNum k*x - 100*pNum j k
noncomputable def height (g : ℤ) := (g:ℝ)/(100*T)

def endOK (v j : ℕ) (g s : ℤ) (k : ℕ) :=
  edgeOK v s && decide (k < 401 ∧ 100*slopeI v s ≤ tiltNum k*s*width v ∧
    100*valI v s ≤ g + offset j k (centre v + s*width v))

theorem endpoint_cheb {s : ℤ} (hs : |s| = 1) (i : ℕ) : cheb i s = (s:ℝ)^i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp [cheb]
  | more i h0 h1 =>
    have he : (s:ℝ)^2 = 1 := by
      exact_mod_cast (show s^2=1 by rw [← sq_abs,hs,one_pow])
    rw [cheb,h0,h1]
    linear_combination (s:ℝ)^i * he

theorem endpoint_inside (v : ℕ) {s : ℤ} (hs : |s|=1) :
    inside (A v) s = (valI v s:ℝ)/T := by
  rw [valI,sumI_eq,modes19,show mode v 0 = 0 from ite_eq_left rfl,zero_mul,zero_add,
    Int.cast_sum,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [endpoint_cheb hs,A,Int.cast_mul,Int.cast_pow,div_mul_eq_mul_div]

variable {j v k : ℕ} {g s : ℤ}

theorem line_value (hs : Slopes 1 201) (hj : j ≤ 64) (hk : k < 401)
    {y : ℝ} {x : ℤ} (he : mid v+halfWidth v*y = x/(T:ℝ)) :
    segmentLine (table hs j hj).data ⟨k,hk⟩ (mid v) (halfWidth v) (height g) y =
      ((g:ℝ)+offset j k x)/(100*T) := by
  rw [segmentLine,he,tilt]
  change height g + (slope ⟨k,hk⟩ * _ - pressure (pNum j k)) = _
  unfold height slope pressure offset tiltNum
  push_cast
  ring

theorem end_ok (hs : Slopes 1 201) (hj : j ≤ 64) (h : |s| = 1) (ho : endOK v j g s k = true) :
    EndTest (table hs j hj).data (A v) (β v) (mid v) (halfWidth v) (height g) s := by
  simp only [endOK,Bool.and_eq_true,decide_eq_true_eq] at ho
  obtain ⟨he,hk,h1,h2⟩ := ho
  refine ⟨edge_ok he,⟨k,hk⟩,?_,?_⟩
  · rw [slope_eq]
    change (slopeI v s:ℝ)/T ≤ ((k:ℝ)-200)/100 * s * ((width v:ℝ)/T)
    have ht := t_pos
    have hi := Int.cast_le (R:=ℝ) |>.mpr h1
    unfold tiltNum at hi
    push_cast at hi
    field_simp
    linarith only [hi]
  · have ht := t_pos
    have hx : mid v + halfWidth v*s = ((centre v+s*width v:ℤ):ℝ)/T := by
      unfold mid halfWidth
      push_cast;ring
    rw [line_value hs hj hk hx,endpoint_inside v h]
    have hi := Int.cast_le (R:=ℝ) |>.mpr h2
    push_cast at hi
    field_simp
    linarith only [hi]

end K3.Mask.Exact
end

section
/-! Integer values at the transitions between successive affine
functions. Horner evaluation is homogeneous of degree eighteen
in the numerator and denominator of the abscissa. -/
open Finset Polynomial
namespace K3.Mask.Exact

def horner (q : ℕ → ℤ) (t : ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => t*horner q t n + q (18-n)

def homogeneous (v i : ℕ) := read (curve v) i * (width v : ℤ)^(18-i)
def atX (v : ℕ) (x : ℤ) := horner (homogeneous v) (x-centre v) 19

def meets (v j : ℕ) (g x : ℤ) (k : ℕ) :=
  100*atX v x ≤ (g + offset j k x)*(width v:ℤ)^18

instance (v j : ℕ) (g x : ℤ) (k : ℕ) : Decidable (meets v j g x k) := by
  unfold meets;infer_instance

theorem horner_sum (q : ℕ → ℤ) (t : ℤ) (n : ℕ) :
    horner q t n = ∑ i ∈ range n, q (18-i)*t^(n-1-i) := by
  induction n with
  | zero => simp [horner]
  | succ n ih =>
    rw [horner,ih,mul_sum,sum_range_succ,Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have ht := mem_range.mp hi
    rw [show n-i=n-1-i+1 by omega,pow_succ]
    ring

theorem horner_eq (q : ℕ → ℤ) (t : ℤ) :
    horner q t 19 = ∑ i ∈ range 19, q i*t^i := by
  rw [horner_sum,← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have ht := mem_range.mp hi
  rw [show 19-1=18 by decide,show 18-(18-i)=i by omega]

noncomputable def scaledX (v : ℕ) (x : ℤ) := ((x:ℝ)-centre v)/width v

theorem atX_eq {v : ℕ} (hw : 0 < width v) (x : ℤ) :
    inside (A v) (scaledX v x) = (atX v x:ℝ)/(T*(width v:ℝ)^18) := by
  rw [← eval_inside,curve_eq,realPoly,eval_finsetSum,atX,horner_eq,Int.cast_sum,sum_div]
  refine sum_congr rfl fun i hi => ?_
  rw [eval_mul,eval_C,eval_pow,eval_X,scaledX,homogeneous]
  have he : (width v:ℝ)^(18-i)*(width v:ℝ)^i = (width v:ℝ)^18 := by
    rw [← pow_add,Nat.sub_add_cancel (show i ≤ 18 by have := mem_range.mp hi;omega)]
  have ht := t_pos
  push_cast
  rw [div_pow,eq_div_iff (by positivity)]
  conv_lhs => rw [← he]
  field_simp

theorem scaled_line {v : ℕ} (hw : 0 < width v) (x : ℤ) :
    mid v + halfWidth v*scaledX v x = x/(T:ℝ) := by
  unfold mid halfWidth scaledX
  have ht := t_pos
  field_simp
  ring

theorem hit_line {j v k : ℕ} {g x : ℤ} (hs : Slopes 1 201) (hj : j ≤ 64)
    (hw : 0 < width v) (hk : k < 401) (hm : meets v j g x k) :
    inside (A v) (scaledX v x) ≤
      segmentLine (table hs j hj).data ⟨k,hk⟩ (mid v) (halfWidth v) (height g) (scaledX v x) := by
  rw [line_value hs hj hk (scaled_line hw x),atX_eq hw]
  unfold meets at hm
  have hi := Int.cast_le (R:=ℝ) |>.mpr hm
  push_cast at hi
  have ht := t_pos
  field_simp
  linarith only [hi]

end K3.Mask.Exact
end

section
/-! At a transition it suffices to check one of the two
neighbouring lines, since the two agree there. -/
namespace K3.Mask.Exact

def left (v : ℕ) := centre v - width v
def right (v : ℕ) := centre v + width v
def knot (j k : ℕ) : ℤ := 100*((pNum j (k+1):ℤ)-pNum j k)

theorem knot_eq (j k : ℕ) : offset j (k+1) (knot j k) = offset j k (knot j k) := by
  unfold offset knot tiltNum
  push_cast
  ring

def knotOK (v j : ℕ) (g : ℤ) (k : ℕ) : Bool :=
  let x := knot j k
  decide (left v ≤ x ∧ x ≤ right v ∧ meets v j g x k)

def piecesOK (v j : ℕ) (g : ℤ) (l n : ℕ) :=
  decide (l+n < 401 ∧ meets v j g (left v) l ∧ meets v j g (right v) (l+n)) &&
    allBelow (fun i => knotOK v j g (l+i)) n

def cutPoint (v j l n : ℕ) : ℕ → ℤ
  | 0 => left v
  | i+1 => if i < n then knot j (l+i) else right v

variable {v j l n : ℕ} {g x : ℤ}

theorem plus_one (hw : 0 < width v) : scaledX v (right v) = 1 := by
  rw [scaledX,right]
  push_cast
  rw [add_sub_cancel_left,div_self (by positivity)]

theorem minus_one (hw : 0 < width v) : scaledX v (left v) = -1 := by
  rw [scaledX,left]
  push_cast
  rw [sub_right_comm,sub_self,zero_sub,neg_div,div_self (by positivity)]

theorem scaled_mem (hw : 0 < width v) (hx : left v ≤ x ∧ x ≤ right v) :
    scaledX v x ∈ Set.Icc (-1:ℝ) 1 := by
  have hl := Int.cast_le (R:=ℝ) |>.mpr hx.1
  have hr := Int.cast_le (R:=ℝ) |>.mpr hx.2
  unfold left at hl
  unfold right at hr
  push_cast at hl hr
  rw [scaledX,Set.mem_Icc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith only [hl,hr]

theorem partition_ok (hs : Slopes 1 201) (hj : j ≤ 64) (hw : 0 < width v)
    (ho : piecesOK v j g l n = true) :
    PartitionTest (table hs j hj).data (A v) (mid v) (halfWidth v) (height g) := by
  rw [piecesOK,Bool.and_eq_true,decide_eq_true_eq] at ho
  obtain ⟨⟨hk,hl,hr⟩,hi⟩ := ho
  have ht (i : ℕ) (h : i < n) :
      left v ≤ knot j (l+i) ∧ knot j (l+i) ≤ right v ∧ meets v j g (knot j (l+i)) (l+i) := by
    have he := all_ok hi h
    exact of_decide_eq_true he
  refine ⟨n+1,fun i => scaledX v (cutPoint v j l n i),by omega,minus_one hw,
    by dsimp only;rw [cutPoint,ite_eq_right (lt_irrefl _),plus_one hw],?_,?_⟩
  · dsimp only
    rintro (_|i) _
    · rw [cutPoint,minus_one hw];norm_num
    rw [cutPoint]
    split
    · next h => exact scaled_mem hw ⟨(ht i h).1,(ht i h).2.1⟩
    · rw [plus_one hw];norm_num
  · intro i h
    have hki : l+i < 401 := by omega
    refine ⟨⟨l+i,hki⟩,hit_line hs hj hw hki ?_,hit_line hs hj hw hki ?_⟩
    · cases i with
      | zero => exact hl
      | succ i =>
        have he := (ht i (by omega)).2.2
        rw [cutPoint,ite_eq_left (show i<n by omega),Nat.add_succ,meets,knot_eq]
        exact he
    · rw [cutPoint]
      split
      · next h' => exact (ht i h').2.2
      · rw [show i=n by omega]
        exact hr

end K3.Mask.Exact
end
