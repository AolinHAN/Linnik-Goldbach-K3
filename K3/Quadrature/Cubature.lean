import K3.Quadrature.Density

/-! # Packed arithmetic for the section cubature -/

section
/-! The field width is 160 bits. All encodings use mathematical
natural numbers, with no word-size assumption. -/
open Finset
namespace K3.Gram.Grid

def pack (n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i * radix^i
def packZ (n : ℕ) (f : ℕ → ℤ) := ∑ i ∈ range n, f i * (radix:ℤ)^i
def ones (n : ℕ) := (radix^n-1)/(radix-1)

theorem radix_pos : 0 < radix := by decide

theorem field_eq (v i : ℕ) : field v i = v / radix^i % radix := by
  rw [field,Nat.shiftRight_eq_div_pow,pow_mul,radix]

theorem pack_fields (n v : ℕ) : pack n (field v) = v % radix^n := by
  induction n with
  | zero => simp [pack,Nat.mod_one]
  | succ n ih =>
    unfold pack at ih ⊢
    rw [sum_range_succ,ih,field_eq v n,Nat.mod_pow_succ,mul_comm (v / radix^n % radix)]

theorem field_pack {n i : ℕ} {f : ℕ → ℕ} (h : ∀ k < n, f k < radix) (hi : i < n) :
    field (pack n f) i = f i := by
  rw [field_eq]
  exact Mask.Exact.retrieve radix_pos f h hi

theorem pack_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ k < n, f k < radix) : pack n f < radix^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have he := ih (fun i hi => h i (by omega))
    have ht := Nat.mul_le_mul_right (radix^n) (show f n+1 ≤ radix from h n (by omega))
    unfold pack at he ⊢
    rw [sum_range_succ,pow_succ',add_mul,one_mul] at *
    omega

theorem eq_pack {n v : ℕ} {f : ℕ → ℕ} (h : v < radix^n)
    (he : ∀ i < n, field v i = f i) : v = pack n f := by
  calc
    _ = pack n (field v) := by rw [pack_fields,Nat.mod_eq_of_lt h]
    _ = _ := sum_congr rfl fun i hi => by rw [he i (mem_range.mp hi)]

theorem ones_eq (n : ℕ) : ones n = ∑ i ∈ range n, radix^i :=
  (Nat.geomSum_eq (by decide : 2 ≤ radix) n).symm

theorem pack_const (n c : ℕ) : pack n (fun _ => c) = c * ones n := by
  rw [ones_eq,mul_sum];rfl

theorem field_const {n c i : ℕ} (hc : c < radix) (hi : i < n) : field (c * ones n) i = c := by
  rw [← pack_const]
  exact field_pack (fun _ _ => hc) hi

theorem shift_and (x y n : ℕ) : (x &&& y) >>> n = x >>> n &&& y >>> n := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and,Nat.testBit_shiftRight]

theorem field_and (x y i : ℕ) : field (x &&& y) i = field x i &&& field y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [field,radix,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_and]
  simp [Bool.and_left_comm,Bool.and_assoc]

theorem field_shift {i k b : ℕ} (h : k+b ≤ 160) (v : ℕ) :
    field (v >>> k) i % 2^b = (field v i >>> k) % 2^b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [field,radix,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases hj : j < b
  · simp [hj,show j < 160 by omega,show k+j < 160 by omega,add_left_comm]
  · simp [hj]

theorem window_eq {n k b v : ℕ} (hb : k+b ≤ 160) :
    (v >>> k &&& (2^b-1)*ones n) = pack n (fun i => (field v i >>> k) % 2^b) := by
  have h : 2^b-1 < radix := by
    have hh : 2^b ≤ radix := Nat.pow_le_pow_right (by decide) (by omega : b ≤ 160)
    have h0 : 0 < 2^b := by positivity
    omega
  apply eq_pack ((Nat.and_le_right).trans_lt (show (2^b-1)*ones n < radix^n by
    rw [← pack_const];exact pack_lt fun _ _ => h))
  intro i hi
  rw [field_and,field_const h hi,Nat.and_two_pow_sub_one_eq_mod,field_shift hb]

end K3.Gram.Grid
end

section
/-! Entrywise multiplication of two packed nonnegative vectors.
One plane of bits from the second vector selects the corresponding
fields of the first. -/
open Finset
namespace K3.Gram.Grid

def plane (m y k : ℕ) := ((y >>> k) &&& m)*(2^80-1)
def low (x k : ℕ) := x / 2^k % 2

def multiply (m x y : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => multiply m x y k + ((x &&& plane m y k) <<< k)

theorem plane_eq {n y k : ℕ} (hk : k < 160) :
    plane (ones n) y k = pack n (fun i => low (field y i) k*(2^80-1)) := by
  have h := window_eq (v:=y) (n:=n) (show k+1 ≤ 160 by omega)
  rw [pow_one,show 2-1=1 by decide,one_mul] at h
  rw [plane,h,pack,sum_mul,pack]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [low]
  rw [Nat.shiftRight_eq_div_pow,mul_right_comm]

theorem plane_bound (y i k : ℕ) : low (field y i) k * (2^80-1) < radix := by
  rcases Nat.mod_two_eq_zero_or_one (field y i / 2^k) with h|h <;>
    rw [low,h] <;> decide

theorem pick_bit {x y k n : ℕ} (hk : k < 160) (hx : ∀ i < n, field x i < 2^80) :
    x &&& plane (ones n) y k = pack n (fun i => field x i * low (field y i) k) := by
  rw [plane_eq hk]
  apply eq_pack (Nat.and_le_right.trans_lt (pack_lt fun i _ => plane_bound y i k))
  intro i hi
  rw [field_and,field_pack (fun i _ => plane_bound y i k) hi]
  rcases Nat.mod_two_eq_zero_or_one (field y i / 2^k) with h|h
  · rw [low,h,zero_mul,Nat.and_zero,mul_zero]
  · rw [low,h,one_mul,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (hx i hi),mul_one]

theorem multiply_eq {x n : ℕ} (hx : ∀ i < n, field x i < 2^80) (y : ℕ)
    {b : ℕ} (hb : b ≤ 160) :
    multiply (ones n) x y b = pack n (fun i => field x i * (field y i % 2^b)) := by
  induction b with
  | zero => simp [multiply,pack,Nat.mod_one]
  | succ k ih =>
    rw [multiply,ih (by omega),pick_bit hb hx,Nat.shiftLeft_eq]
    unfold pack
    rw [sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    dsimp only
    rw [Nat.mod_pow_succ]
    unfold low
    ring

def blend (x y : ℕ) := multiply (ones 800) x y 22

theorem blend_eq {x y : ℕ} (hx : ∀ i < 800, field x i < 2^80)
    (hy : ∀ i < 800, field y i < 2^22) :
    blend x y = pack 800 (fun i => field x i * field y i) := by
  rw [blend,multiply_eq hx _ (by decide)]
  exact sum_congr rfl fun i hi => by
    dsimp only
    rw [Nat.mod_eq_of_lt (hy _ (mem_range.mp hi))]

end K3.Gram.Grid
end

section
/-! A three-fold convolution at a single index. The two
independent indices cost at most 800² in the no-carry test. -/
open Finset
namespace K3.Gram.Grid

abbrev Vector := ℕ → ℕ

def triple (f g h : Vector) (n : ℕ) :=
  ∑ i ∈ range 800, ∑ j ∈ range 800,
    if i+j ≤ n ∧ n-(i+j) < 800 then f i*g j*h (n-(i+j)) else 0

theorem triple_eq (f g h : Vector) (n : ℕ) :
    triple f g h n =
      ∑ i ∈ range 800, ∑ j ∈ range 800, ∑ k ∈ range 800,
        if i+j+k=n then f i*g j*h k else 0 := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hv : i+j ≤ n ∧ n-(i+j) < 800
  · rw [ite_eq_left hv,sum_eq_single (n-(i+j)),ite_eq_left (by omega)]
    · intro k _ hk;exact ite_eq_right (by omega)
    · exact fun hh => False.elim (hh (mem_range.mpr hv.2))
  · rw [ite_eq_right hv]
    exact (sum_eq_zero (fun k hk => ite_eq_right (by have := mem_range.mp hk;omega))).symm

theorem triple_pack (f g h : Vector) :
    pack 800 f * pack 800 g * pack 800 h = pack 2400 (triple f g h) := by
  unfold pack
  conv_lhs => rw [sum_mul,sum_mul]
  simp only [triple_eq,Finset.sum_mul]
  rw [sum_comm (s:=range 2400)]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_assoc,sum_mul,mul_sum,sum_comm (s:=range 2400)]
  refine sum_congr rfl fun j hj => ?_
  rw [← mul_assoc,mul_sum,sum_comm (s:=range 2400)]
  refine sum_congr rfl fun k hk => ?_
  have ht : i+j+k ∈ range 2400 := by simp only [mem_range] at *;omega
  rw [sum_eq_single_of_mem (i+j+k) ht,ite_eq_left rfl]
  · ring
  · intro l _ hne
    rw [ite_eq_right (Ne.symm hne),zero_mul]

def Bounded (f : Vector) (b : ℕ) := ∀ i < 800, f i ≤ 2^b

theorem triple_bound {f g h : Vector} {b c d : ℕ}
    (hf : Bounded f b) (hg : Bounded g c) (hh : Bounded h d) (ht : b+c+d ≤ 135) (n : ℕ) :
    triple f g h n < radix := by
  have he (i : ℕ) (hi : i ∈ range 800) (j : ℕ) (hj : j ∈ range 800) :
      (if i+j ≤ n ∧ n-(i+j) < 800 then f i*g j*h (n-(i+j)) else 0) ≤ 2^135 := by
    split
    · next hv =>
      apply (Nat.mul_le_mul (Nat.mul_le_mul (hf i (mem_range.mp hi)) (hg j (mem_range.mp hj)))
        (hh _ hv.2)).trans
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) ht
    · exact Nat.zero_le _
  exact (sum_le_sum fun i hi => sum_le_sum (he i hi)).trans_lt
    (by simp only [sum_const,nsmul_eq_mul,card_range];decide)

theorem convolution {f g h : Vector} {b c d : ℕ}
    (hf : Bounded f b) (hg : Bounded g c) (hh : Bounded h d) (ht : b+c+d ≤ 135)
    {n : ℕ} (hn : n < 800) :
    field (pack 800 f * pack 800 g * pack 800 h) n = triple f g h n := by
  rw [triple_pack]
  exact field_pack (fun _ _ => triple_bound hf hg hh ht _) (by omega)

end K3.Gram.Grid
end

section
/-! Round the six powers at a given rational node once. The same
integers can then be used on all 800 cells. -/
namespace K3.Gram.Grid

abbrev Node := ℕ × ℕ
def Valid (r : Node) := 0 < r.2 ∧ r.1 ≤ r.2
noncomputable def location (r : Node) := (r.1:ℝ)/r.2
def centre (r : Node) := 2*(r.1:ℤ)-r.2
def powerI (r : Node) (k : ℕ) := ((2:ℤ)^40 * centre r^k) / (r.2:ℤ)^k

variable {r : Node}

theorem Valid.mem (h : Valid r) : location r ∈ Set.Icc (0:ℝ) 1 := by
  have hr := h.1
  exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (by positivity)).mpr (Nat.cast_le.mpr h.2)⟩

theorem centred_abs {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : |2*x-1| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith only [hx.1,hx.2]

theorem centre_eq (h : Valid r) :
    2*location r - 1 = (centre r:ℝ)/r.2 := by
  have hp := h.1
  rw [location,centre]
  push_cast
  field_simp

theorem power_zero (r : Node) : powerI r 0 = 2^40 := by simp [powerI]

theorem power_le (h : Valid r) (k : ℕ) : |powerI r k| ≤ 2^40 := by
  have ht : |centre r| ≤ (r.2:ℤ) := by
    have hh := h.2
    rw [abs_le,centre]
    omega
  have hp := h.1
  have hb : 0 < (r.2:ℤ)^k := by positivity
  have hv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht k)
    (show (0:ℤ) ≤ 2^40 by norm_num)
  rw [← abs_pow,← abs_of_nonneg (by norm_num : (0:ℤ) ≤ 2^40),← abs_mul] at hv
  rw [powerI,abs_le]
  constructor
  · rw [Int.le_ediv_iff_mul_le hb,neg_mul]
    simpa using (abs_le.mp hv).1
  · exact Int.ediv_le_of_le_mul hb (by simpa using (abs_le.mp hv).2)

theorem power_error (h : Valid r) (k : ℕ) :
    |(powerI r k:ℝ) - 2^40 * (2*location r-1)^k| ≤ 1 := by
  have hp := h.1
  have hb : 0 < (r.2:ℤ)^k := by positivity
  have h1 := Int.cast_le (R:=ℝ) |>.mpr (Int.ediv_mul_le (2^40 * centre r^k) hb.ne')
  have h2 := Int.cast_lt (R:=ℝ) |>.mpr (Int.lt_ediv_add_one_mul_self (2^40 * centre r^k) hb)
  rw [centre_eq h,div_pow,← mul_div_assoc,abs_le]
  simp only [Int.cast_mul,Int.cast_add,Int.cast_one] at h1 h2
  change ((powerI r k:ℝ)) * (((r.2:ℤ)^k:ℤ):ℝ) ≤ _ at h1
  change _ < ((powerI r k:ℝ)+1)*(((r.2:ℤ)^k:ℤ):ℝ) at h2
  push_cast at h1 h2
  constructor <;> field_simp <;> linarith only [h1,h2]

end K3.Gram.Grid
end

section
/-! Uniform bounds for the model coefficients in the centred
coordinate. The zeroth mode also dominates the other five in
absolute sum. -/
open Finset
namespace K3.Gram.Grid

def norm1 (c : Coeff) := addI (fun k => |c k|) 6
def evaluateI (s : ℤ) (c : Coeff) (r : Node) :=
  s*addI (fun k => c k*powerI r k) 6

noncomputable def bound (p : ℕ) := 800/(p:ℝ)

variable {p i : ℕ} {s : ℤ} {v : Chart} {r : Node}

theorem bound_range (hp : 60 ≤ p) (hp' : p ≤ 266) :
    3 ≤ bound p ∧ bound p ≤ 14 := by
  have h0 : 0 < p := by omega
  rw [bound,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith only [show (60:ℝ) ≤ p by exact_mod_cast hp,
    show (p:ℝ) ≤ 266 by exact_mod_cast hp']

theorem Verified.coeff_le (h : Verified p s v) (hi : i < 800) {k : ℕ} (hk : k < 6) :
    |(coeff v i k:ℝ)/B| ≤ bound p / (120:ℝ)^k := by
  have hb := h.min
  have hp : 0 < p := by omega
  have ht := Int.cast_le (R:=ℝ) |>.mpr (h.small i hi k hk)
  push_cast at ht
  have hc := b_pos
  have he : (120:ℝ) ≤ 2*p := by linarith only [show (60:ℝ) ≤ p by exact_mod_cast hb]
  rw [abs_div,abs_of_pos hc,bound]
  field_simp
  linarith only [ht,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) he k)
    (show 0 ≤ |(coeff v i k:ℝ)| * p by positivity)]

theorem Verified.norm_le (h : Verified p s v) (hi : i < 800) :
    (norm1 (coeff v i):ℝ)/B ≤ 21/20*bound p := by
  have h0 := (h.coeff_le hi (k:=0) (by decide))
  rw [pow_zero,div_one] at h0
  have he (k) (hk : k ∈ range 5) :
      |(coeff v i (k+1):ℝ)/B| ≤ bound p / 120 := by
    apply (h.coeff_le hi (by have := mem_range.mp hk;omega)).trans
    exact div_le_div_of_nonneg_left (by unfold bound; positivity) (by norm_num)
      (le_self_pow₀ (by norm_num) (by omega))
  rw [norm1,addI_eq,Int.cast_sum,sum_div,sum_range_succ']
  have h1 := sum_le_sum he
  simp only [Int.cast_abs,abs_div,abs_of_pos b_pos] at h0 h1 ⊢
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_ofNat] at h1
  have h2 : 0 ≤ bound p := by unfold bound;positivity
  linarith only [h0,h1,h2]

theorem Verified.fifteen (h : Verified p s v) (hi : i < 800) :
    norm1 (coeff v i) ≤ (15:ℤ)*2^56 := by
  have he := (div_le_iff₀ b_pos).mp (h.norm_le hi)
  have hb := (bound_range h.min h.max).2
  norm_num [B] at he
  exact_mod_cast (show (norm1 (coeff v i):ℝ) ≤ 15*2^56 by linarith only [he,hb])

theorem sample_nonneg {c : Coeff} (hs : |s| = 1)
    (h : addI (fun k => |c (k+1)|) 5 ≤ s*c 0) (hr : Valid r) : 0 ≤ evaluateI s c r := by
  rw [evaluateI,addI_eq,sum_range_succ' _ 5,mul_add,power_zero,← mul_assoc]
  have he (k : ℕ) (_ : k ∈ range 5) :
      |s*(c (k+1)*powerI r (k+1))| ≤ |c (k+1)| * 2^40 := by
    rw [abs_mul,hs,one_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (power_le hr _) (abs_nonneg _)
  rw [addI_eq] at h
  have h1 := sum_le_sum he
  rw [← sum_mul] at h1
  have h2 := (abs_le.mp ((abs_sum_le_sum_abs _ _).trans
    (h1.trans (mul_le_mul_of_nonneg_right h (by norm_num : (0:ℤ) ≤ 2^40))))).1
  rw [← mul_sum] at h2
  linarith only [h2]

theorem sample_le {c : Coeff} (hs : |s|=1)
    (h : norm1 c ≤ 15*2^56) (hr : Valid r) :
    evaluateI s c r ≤ 15*2^96 := by
  rw [evaluateI,addI_eq]
  apply (le_abs_self _).trans
  rw [abs_mul,hs,one_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  have ht (k : ℕ) (_ : k ∈ range 6) : |c k * powerI r k| ≤ |c k| * 2^40 := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (power_le hr k) (abs_nonneg _)
  apply (sum_le_sum ht).trans
  rw [← sum_mul]
  rw [norm1,addI_eq] at h
  exact (mul_le_mul_of_nonneg_right h (by norm_num : (0:ℤ) ≤ 2^40)).trans (by norm_num)

end K3.Gram.Grid
end

section
/-! A rounded node value is nonnegative, with the common sign
of the class restored only when interpreting the sample. -/
open Finset
namespace K3.Gram.Grid

def FP : ℕ := 2^26
def sample (s : ℤ) (c : Coeff) (r : Node) :=
  (evaluateI s c r + 2^69).toNat >>> 70

noncomputable def sampleReal (s : ℤ) (c : Coeff) (r : Node) :=
  (s:ℝ)*sample s c r/FP

variable {p i : ℕ} {s : ℤ} {v : Chart} {r : Node}

theorem Verified.eval_bounds (h : Verified p s v) (hi : i < 800) (hr : Valid r) :
    0 ≤ evaluateI s (coeff v i) r ∧ evaluateI s (coeff v i) r ≤ 15*2^96 :=
  ⟨sample_nonneg h.sign (h.positive _ hi) hr,sample_le h.sign (h.fifteen hi) hr⟩

theorem Verified.sample_lt (h : Verified p s v) (hi : i < 800) (hr : Valid r) :
    sample s (coeff v i) r < 2^30 := by
  have hx := h.eval_bounds hi hr
  rw [sample,Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (by positivity)]
  omega

theorem conversion (s : ℤ) {c : Coeff} (hs : |s| = 1)
    (hn : norm1 c ≤ 15*2^56) (hr : Valid r) :
    |(s:ℝ)*evaluateI s c r - (2:ℝ)^96*polynomial c (location r)| ≤ 15*2^56 := by
  have h0 : (s:ℝ)^2 = 1 := by exact_mod_cast (show s^2=1 by rw [← sq_abs,hs,one_pow])
  have he : (s:ℝ)*evaluateI s c r - (2:ℝ)^96*polynomial c (location r) =
      ∑ k ∈ range 6, (c k:ℝ)*((powerI r k:ℝ)-2^40*(2*location r-1)^k) := by
    rw [evaluateI,Int.cast_mul,← mul_assoc,← sq,h0,one_mul,addI_eq,Int.cast_sum,polynomial,
      mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [Int.cast_mul,B,Nat.cast_pow,Nat.cast_ofNat]
    ring
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  have hv (k : ℕ) (_ : k ∈ range 6) :
      |(c k:ℝ)*((powerI r k:ℝ)-2^40*(2*location r-1)^k)| ≤ |(c k:ℝ)| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (power_error hr k)
  apply (sum_le_sum hv).trans
  rw [norm1,addI_eq] at hn
  exact_mod_cast hn

theorem round_error {c : Coeff} (h : 0 ≤ evaluateI s c r) :
    |((sample s c r:ℝ)*2^70-evaluateI s c r)| ≤ 2^69 := by
  have ha : ((sample s c r:ℤ)*2^70-evaluateI s c r) ≤ 2^69 ∧
      -(2^69) ≤ (sample s c r:ℤ)*2^70-evaluateI s c r := by
    let u := (evaluateI s c r + 2^69).toNat
    rw [sample,Nat.shiftRight_eq_div_pow]
    change ((u/2^70:ℕ):ℤ)*2^70-evaluateI s c r ≤ _ ∧ _ ≤ ((u/2^70:ℕ):ℤ)*2^70-evaluateI s c r
    have h1 := Nat.div_mul_le_self u (2^70)
    have h2 := (Nat.div_lt_iff_lt_mul (show 0 < 2^70 by decide)).mp (Nat.lt_succ_self (u/2^70))
    unfold u at *
    omega
  rw [abs_le]
  exact_mod_cast ha.symm

theorem Verified.sample_error (h : Verified p s v) (hi : i < 800) (hr : Valid r) :
    |sampleReal s (coeff v i) r - polynomial (coeff v i) (location r)| ≤ 1/(2:ℝ)^26 := by
  have hz := round_error (h.eval_bounds hi hr).1
  have he := conversion s h.sign (h.fifteen hi) hr
  have hs : |(s:ℝ)| = 1 := by exact_mod_cast h.sign
  have hm := mul_le_mul_of_nonneg_left hz (abs_nonneg (s:ℝ))
  rw [← abs_mul,hs,one_mul] at hm
  rw [sampleReal,FP,Nat.cast_pow,Nat.cast_ofNat,abs_le]
  constructor <;> linarith only [(abs_le.mp hm).1,(abs_le.mp hm).2,
    (abs_le.mp he).1,(abs_le.mp he).2]

end K3.Gram.Grid
end

section
/-! Multiplication of a packed column by a small scalar acts
simultaneously on every cell. The signed columns are combined
before a common bias is added for rounding. -/
open Finset
namespace K3.Gram.Grid

def signedWord (v : Chart) (k : ℕ) : ℤ :=
  ((word v k % radix^800:ℕ):ℤ) - 2^62*ones 800

def signal (s : ℤ) (v : Chart) (r : Node) :=
  s*addI (fun k => signedWord v k*powerI r k) 6 +
    2^69*(ones 800:ℤ)

def samples (s : ℤ) (v : Chart) (r : Node) :=
  ((signal s v r).toNat >>> 70) &&& (2^30-1)*ones 800

theorem cast_pack (n : ℕ) (f : ℕ → ℕ) :
    (pack n f:ℤ) = packZ n (fun i => f i) := by
  simp only [pack,packZ,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]

theorem signedWord_eq (v : Chart) (k : ℕ) :
    signedWord v k = packZ 800 (fun i => coeff v i k) := by
  simp only [signedWord,← pack_fields 800 (word v k),cast_pack,ones_eq,Nat.cast_sum,
    Nat.cast_pow,mul_sum,packZ,coeff,sub_mul,sum_sub_distrib]

theorem signal_eq (s : ℤ) (v : Chart) (r : Node) :
    signal s v r = packZ 800 (fun i => evaluateI s (coeff v i) r + 2^69) := by
  simp only [signal,evaluateI,signedWord_eq,ones_eq,packZ,Nat.cast_sum,Nat.cast_pow,addI_eq,
    add_mul,sum_add_distrib]
  apply congrArg₂ (· + ·)
  · simp only [sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · rw [mul_sum]

variable {p : ℕ} {s : ℤ} {v : Chart} {r : Node}

theorem Verified.packed_samples (h : Verified p s v) (hr : Valid r) :
    samples s v r = pack 800 (fun i => sample s (coeff v i) r) := by
  let f := fun i => evaluateI s (coeff v i) r + (2:ℤ)^69
  have ht (i : ℕ) (hi : i < 800) : 0 ≤ f i ∧ (f i).toNat < radix := by
    have hx := h.eval_bounds hi hr
    unfold f radix
    omega
  have he : (signal s v r).toNat = pack 800 (fun i => (f i).toNat) := by
    have hz : signal s v r = (pack 800 (fun i => (f i).toNat):ℤ) := by
      rw [signal_eq,cast_pack]
      refine sum_congr rfl fun i hi => ?_
      dsimp only
      rw [Int.toNat_of_nonneg (ht i (mem_range.mp hi)).1]
    rw [hz,Int.toNat_natCast]
  rw [samples,he,window_eq (by decide : 70+30 ≤ 160)]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  dsimp only
  rw [field_pack (f:=fun j => (f j).toNat) (fun j hj => (ht j hj).2) hi',
    Nat.mod_eq_of_lt (show (f i).toNat >>> 70 < 2^30 from h.sample_lt hi' hr)]
  rfl

end K3.Gram.Grid
end

section
/-! A vertex uses four binary digits. Each barycentric numerator
uses three. Node weights are signed integers with a common
denominator for each dimension. -/
namespace K3.Gram.Grid

def vertices (n : ℕ) : List ℕ :=
  match n with
  | 1 => [18]
  | 2 => [292,854]
  | 3 => [4680,38572,22892,14698,13718,31710]
  | _ => []

def vertex (n a i j : ℕ) := ((vertices n)[a]?.getD 0 >>> (4*i+j)) % 2

def carry (n a : ℕ) :=
  if n=1 then 1 else if n=2 then a+1 else if a=0 then 1 else if a=5 then 3 else 2

def axisX (a : ℕ) := if 3 ≤ a then 1 else 0
def axisY (a : ℕ) := if a=2 ∨ 4 ≤ a then 1 else 0

abbrev Rule := ℤ × ℕ × ℕ

def rule (n : ℕ) : List Rule :=
  match n with
  | 1 => [(81,6,41),(81,6,27),(81,6,13),(-64,4,25),(-64,4,11),(5,2,9)]
  | 2 => [(2401,7,329),(2401,7,217),(2401,7,105),(2401,7,203),(2401,7,91),
      (2401,7,77),(-3125,5,201),(-3125,5,89),(-3125,5,75),(729,3,73)]
  | 3 => [(128,8,2633),(128,8,1737),(128,8,841),(128,8,1625),(128,8,729),
      (128,8,617),(128,8,1611),(128,8,715),(128,8,603),(128,8,589),
      (-243,6,1609),(-243,6,713),(-243,6,601),(-243,6,587),(112,4,585)]
  | _ => []

def denominator (n : ℕ) := if n=1 then 120 else if n=2 then 5760 else if n=3 then 420 else 1
def length (n : ℕ) := (rule n).length
def node (n k : ℕ) := (rule n)[k]?.getD (0,1,0)
def weight (n k : ℕ) := (node n k).1
def denom (n k : ℕ) := (node n k).2.1
def numerator (n k i : ℕ) := ((node n k).2.2 >>> (3*i)) % 8

def place (n a k j : ℕ) : Node :=
  (Mask.Exact.addN (fun i => numerator n k i * vertex n a i j) (n+1), denom n k)

end K3.Gram.Grid
end

section
/-! Integer sums for all six nontrivial types of sections. On
the three-dimensional section, fix the common-subset coordinate.
The other three indices then enter a single convolution. -/
namespace K3.Gram.Grid

def drop (x p : ℕ) := x >>> (160*p)
def take (x n : ℕ) := x &&& (2^(160*n)-1)

def firstRow (i : ℕ) := Mask.Exact.compress 800 160 (cNum i)
def reverseRow (i : ℕ) := Mask.Exact.compress 800 160 (fun k => cNum i (799-k))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 30000000 in
private noncomputable def rawRows : List (ℕ × ℕ) :=
  eval% (List.range 104).map (fun i => (firstRow i, reverseRow i))

noncomputable def scoreData (i : ℕ) := rawRows[i]?.getD (0,0)

def indexSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => indexSum f n + f n

def lastN (p n a : ℕ) := 800 - ((n+1)*p+carry n a)
def validN (p n a : ℕ) := (n+1)*p+carry n a ≤ 800

instance (p n a : ℕ) : Decidable (validN p n a) := by unfold validN;infer_instance

def span (i p a : ℕ) :=
  min (lastN p 3 a + 1) (hNum i-(2*p + max (axisX a) (axisY a)))

def innerTerm (p a R A X Y Z b : ℕ) :=
  let n := lastN p 3 a - b
  let x := blend X (drop R (2*p+b+axisX a))
  let y := blend Y (drop R (2*p+b+axisY a))
  field A b * field (x*y*take Z (n+1)) n

def fourSum (i p a R A X Y Z : ℕ) :=
  if validN p 3 a then
    indexSum (innerTerm p a R A X Y Z) (span i p a)
  else 0

abbrev Values := Node → ℕ

def signed (mass : Bool) : ℤ := if mass then 2 else -2

def cellScore (i p n a : ℕ) (R : ℕ × ℕ) (mass : Bool) (P M : Values)
    (x y z w : Node) : ℤ :=
  let c := drop R.1 p
  let b := drop R.2 p
  let h := lastN p n a
  let r := cNum i 0
  if validN p n a then
    match n with
    | 1 => ↑(field (blend (M x) c * blend (M y) c) h) +
        signed mass * ↑(r * field (blend (M x) c * P y) h) +
        ↑(field (blend (blend (P x) c) c * P y) h)
    | 2 => ↑(field (blend (M x) c * blend (M y) c * P z) h) +
        signed mass * ↑(field (blend (P x) c * M y * blend (P z) b) h)
    | 3 => ↑(fourSum i p a R.1 (P x) (M y) (M z) (P w))
    | _ => 0
  else 0

def contribution (i p n a k : ℕ) (R : ℕ × ℕ) (P M : Values) :=
  let q := place n a k
  cellScore i p n a R false P M (q 0) (q 1) (q 2) (q 3)

def valueI (i p n : ℕ) (R : ℕ × ℕ) (P M : Values) :=
  addI (fun a => addI (fun k => weight n k * contribution i p n a k R P M)
    (length n)) (vertices n).length

def massI (i p n : ℕ) (R : ℕ × ℕ) :=
  let u := fun _ : Node => ones (800-p)
  addI (fun a => cellScore i p n a R true u u (0,1) (0,1) (0,1) (0,1)) (vertices n).length

def numbers (v : Chart) (p : ℕ) (s : ℤ) (r : Node) := drop (samples s v r) p

def firstI (i p : ℕ) (P : Values) :=
  (cNum i 0)^2 * field (P (1,1)) (799-p)

end K3.Gram.Grid
end

section
/-! Exact total, including both sides of the error interval.
The second threshold enters the upper bound with a negative
coefficient. All denominators are positive integers. -/
namespace K3.Gram.Grid

def CF : ℕ := 2^22
def common : ℕ := 6*40320*FP^4*CF^3*800^3
def divisor (p : ℕ) := common*p^3
def factorV (n p : ℕ) :=
  common / (CF^2*FP^(n+1)*denominator n*800^n*n.factorial) * p^3

def factorE (n p : ℕ) :=
  common / (CF^3*n.factorial) * p^(3-n) * (n+1)

def primePart (i p : ℕ) :=
  ((CF:ℤ)-2*cNum i 0)*(↑(common/CF):ℤ)*p^3

def subtotal (i p n : ℕ) (R : ℕ × ℕ) (P M : Values) :=
  if n=0 then (firstI i p P:ℤ) else valueI i p n R P M

def absolute (i p n : ℕ) (R : ℕ × ℕ) :=
  if n=0 then (cNum i 0:ℤ)^2 else massI i p n R

def centreSum (i p : ℕ) (R : ℕ × ℕ) (P M : Values) :=
  primePart i p + addI (fun n => subtotal i p n R P M * factorV n p) 4

def errorSum (i p : ℕ) (R : ℕ × ℕ) :=
  addI (fun n => absolute i p n R * factorE n p) 4

def fromCharts (i p : ℕ) (R : ℕ × ℕ) (v w : Chart) :=
  centreSum i p R (numbers v p 1) (numbers w p (-1))

noncomputable def midNum (i j : ℕ) := fromCharts i (cutoff j) (scoreData i) (charts j).1 (charts j).2
noncomputable def errNum (i j : ℕ) := errorSum i (cutoff j) (scoreData i)
noncomputable def upNum (i j : ℕ) := midNum i j + errNum i j
noncomputable def downNum (i j : ℕ) := midNum i j - errNum i j

noncomputable def diagonalCheck (i : ℕ) :=
  decide (upNum i i * 10^10 ≤ (dNum i:ℤ)*divisor (cutoff i))

noncomputable def mixedCheck (i : ℕ) :=
  let A := upNum i i
  let d := divisor (cutoff i)
  let e := divisor (cutoff 31)
  let w := (fNum i:ℤ)
  if fNum i = 100 then decide (A*10^10 ≤ (gNum i:ℤ)*d) else
    decide ((100*A*e-(100-w)*downNum i 31*d)*10^10 ≤ w*gNum i*d*e)

noncomputable def passed (i : ℕ) := diagonalCheck i && mixedCheck i

def Approved (m n : ℕ) := ∀ i, m ≤ i → i < n → passed i = true

theorem at_index {i : ℕ} (h : passed i = true) : Approved i (i+1) := by
  intro j hj hj';rwa [show j=i by omega]

theorem combine_bounds {i j k : ℕ} (h : Approved i j) (g : Approved j k) : Approved i k := by
  intro l hi hk
  rcases lt_or_ge l j with hl|hl
  · exact h l hi hl
  · exact g l hl hk

end K3.Gram.Grid
end

section
/-! Subdivide the high-dimensional sum for kernel evaluation.
The proposed subtotals are independently recomputed in groups
of four. A field of 200 bits suffices for an unsigned subtotal. -/
namespace K3.Gram.Grid

def unitRow (p : ℕ) := ones (800-p)

def high (i p : ℕ) (R : ℕ) (P M : Values) (a k : ℕ) : ℕ :=
  if k=15 then
    fourSum i p a R (unitRow p) (unitRow p) (unitRow p) (unitRow p)
  else
    let q := place 3 a k
    fourSum i p a R (P (q 0)) (M (q 1)) (M (q 2)) (P (q 3))

def proposeHigh (i j : ℕ) :=
  let p := cutoff j
  let v := proposed p 1
  let w := proposed p (-1)
  let R := firstRow i
  Mask.Exact.compress 96 200 fun n =>
    high i p R (numbers v p 1) (numbers w p (-1)) (n/16) (n%16)

noncomputable def trueHigh (i j a k : ℕ) :=
  let p := cutoff j
  high i p (scoreData i).1 (numbers (charts j).1 p 1)
    (numbers (charts j).2 p (-1)) a k

def lookup (c a k : ℕ) := Mask.Exact.digit c 200 (16*a+k)

def Checked (i j c l u : ℕ) :=
  ∀ n : ℕ, l ≤ n → n < u → lookup c (n/16) (n%16) = trueHigh i j (n/16) (n%16)

def Subtotals (i j c : ℕ) := Checked i j c 0 96

noncomputable def chunk (i j c l : ℕ) :=
  Mask.Exact.allBelow (fun r =>
    let n := l+r
    lookup c (n/16) (n%16) == trueHigh i j (n/16) (n%16)) 4

theorem chunk_ok {i j c l : ℕ} (h : chunk i j c l = true) : Checked i j c l (l+4) := by
  intro n hn hn'
  have he := Mask.Exact.all_ok h (show n-l < 4 by omega)
  simp only [Nat.add_sub_of_le hn,beq_iff_eq] at he
  exact he

theorem checked_union {i j c l m n : ℕ} (h : Checked i j c l m)
    (g : Checked i j c m n) : Checked i j c l n := by
  intro k hk hk'
  rcases lt_or_ge k m with ht|ht
  · exact h k hk ht
  · exact g k ht hk'

theorem Subtotals.entry {i j c : ℕ} (h : Subtotals i j c) {a k : ℕ}
    (ha : a < 6) (hk : k < 16) : lookup c a k = trueHigh i j a k := by
  have he := h (16*a+k) (by omega) (by omega)
  rwa [show (16*a+k)/16=a by omega,show (16*a+k)%16=k by omega] at he

end K3.Gram.Grid
end

section
/-! Only the four-coordinate sums require splitting. All
arithmetic is recombined before making either comparison. -/
open Finset
namespace K3.Gram.Grid

def highV (c : ℕ) :=
  addI (fun a => addI (fun k => weight 3 k * lookup c a k) 15) 6

def highE (c : ℕ) := addI (fun a => (lookup c a 15:ℤ)) 6

noncomputable def midCached (i j c : ℕ) :=
  let p := cutoff j
  let R := scoreData i
  let P := numbers (charts j).1 p 1
  let M := numbers (charts j).2 p (-1)
  primePart i p + (addI (fun n => subtotal i p n R P M * factorV n p) 3 +
    highV c * factorV 3 p)

noncomputable def errCached (i j c : ℕ) :=
  let p := cutoff j
  addI (fun n => absolute i p n (scoreData i) * factorE n p) 3 +
    highE c * factorE 3 p

noncomputable def upper (i j c : ℕ) := midCached i j c + errCached i j c
noncomputable def lower (i j c : ℕ) := midCached i j c - errCached i j c

variable {i j c : ℕ}

theorem addI_congr {f g : ℕ → ℤ} {n : ℕ} (h : ∀ k < n, f k = g k) :
    addI f n = addI g n := by
  rw [addI_eq,addI_eq]
  exact sum_congr rfl (fun _ hk => h _ (mem_range.mp hk))

theorem Subtotals.value (h : Subtotals i j c) :
    highV c = valueI i (cutoff j) 3 (scoreData i) (numbers (charts j).1 (cutoff j) 1)
      (numbers (charts j).2 (cutoff j) (-1)) := by
  refine addI_congr (n:=6) fun a ha => addI_congr (n:=15) fun k hk => ?_
  rw [h.entry ha (by omega)]
  dsimp only [trueHigh,high]
  rw [ite_eq_right (show k ≠ 15 by omega)]
  unfold contribution cellScore
  split
  · rfl
  · next hv => rw [fourSum,ite_eq_right hv,Nat.cast_zero]

theorem Subtotals.mass (h : Subtotals i j c) :
    highE c = massI i (cutoff j) 3 (scoreData i) := by
  refine addI_congr (n:=6) fun a ha => ?_
  rw [h.entry ha (by decide : 15 < 16)]
  dsimp only [trueHigh,high]
  simp only [ite_true]
  unfold cellScore
  split
  · rfl
  · next hv => rw [fourSum,ite_eq_right hv,Nat.cast_zero]

theorem Subtotals.values (h : Subtotals i j c) :
    upper i j c = upNum i j ∧ lower i j c = downNum i j := by
  have hv : midCached i j c = midNum i j := by
    dsimp only [midCached]
    rw [h.value]
    rfl
  have he : errCached i j c = errNum i j := by
    dsimp only [errCached]
    rw [h.mass]
    rfl
  rw [upper,lower,hv,he]
  exact ⟨rfl,rfl⟩

end K3.Gram.Grid
end

section
namespace K3.Gram.Grid

noncomputable def cached (i c z : ℕ) :=
  let A := upper i i c
  let d := divisor (cutoff i)
  let e := divisor (cutoff 31)
  let w := (fNum i:ℤ)
  decide (A*10^10 ≤ (dNum i:ℤ)*d) &&
    if fNum i = 100 then decide (A*10^10 ≤ (gNum i:ℤ)*d) else
      decide ((100*A*e-(100-w)*lower i 31 z*d)*10^10 ≤ w*gNum i*d*e)

theorem own {i c : ℕ} (h : Subtotals i i c) (hw : fNum i = 100)
    (ht : cached i c 0 = true) : passed i = true := by
  simp only [cached,h.values.1,hw,ite_true] at ht
  simpa only [passed,diagonalCheck,mixedCheck,hw,ite_true] using ht

theorem mixed {i c z : ℕ} (h : Subtotals i i c) (g : Subtotals i 31 z)
    (ht : cached i c z = true) : passed i = true := by
  simp only [cached,h.values.1,g.values.2] at ht
  exact ht

end K3.Gram.Grid
end
