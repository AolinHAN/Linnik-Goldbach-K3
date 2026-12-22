import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Geometry
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part018
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.LongFactors
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MeanSquare

section

/-! Splitting a divisor convolution into two supported factors in the
physical rectangle. The split is made before the product cutoff is removed. -/

noncomputable section
namespace WangS1.Phase
open Finset Goldbach.Dyadic2k.HighModulus FIGold

def slice (L R W : ℕ) (a : ℕ → ℝ) :=
  (Icc W (2*W)).filter fun w : ℕ => w < 2*R ∧ Odd w ∧ L.Coprime w ∧ a w ≠ 0

theorem slice_dvd {L R W m w : ℕ} {a : ℕ → ℝ} (ha : InBox W a)
    (hm : m < 2*R) (ho : Odd m) (hc : L.Coprime m) (hw : w ∣ m) (hne : a w ≠ 0) :
    w ∈ slice L R W a := by
  have hpos : 0 < m := ho.pos
  have how : Odd w := by
    obtain ⟨k,rfl⟩ := hw
    exact (Nat.odd_mul.mp ho).1
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(ha _ hne).1,(ha _ hne).2.le⟩,
    (Nat.le_of_dvd hpos hw).trans_lt hm,how,hc.coprime_dvd_right hw,hne⟩

theorem conv_slice {L R W T m : ℕ} {a b : ℕ → ℝ}
    (ha : InBox W a) (hb : InBox T b)
    (hm : m < 2*R) (ho : Odd m) (hc : divisorConvolution a b m ≠ 0 → L.Coprime m) :
    divisorConvolution a b m =
      ∑ p ∈ (slice L R W a ×ˢ slice L R T b).filter (fun p => p.1*p.2=m), a p.1 * b p.2 := by
  have hpos : 0 < m := ho.pos
  by_cases hcop : L.Coprime m
  swap
  · rw [show divisorConvolution a b m = 0 from Classical.byContradiction (mt hc hcop)]
    symm
    refine sum_eq_zero fun p hp => ?_
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    exact (hcop (he ▸ ((mem_filter.mp h₁).2.2.2.1.mul_right (mem_filter.mp h₂).2.2.2.1))).elim
  let S := (slice L R W a ×ˢ slice L R T b).filter (fun p => p.1*p.2=m)
  have hd (p : ℕ × ℕ) (hp : p ∈ S) : p.1 ∈ m.divisors :=
    Nat.mem_divisors.mpr ⟨⟨p.2,(mem_filter.mp hp).2.symm⟩,hpos.ne'⟩
  have hq (p : ℕ × ℕ) (hp : p ∈ S) : m / p.1 = p.2 := by
    have hv := Nat.pos_of_mem_divisors (hd p hp)
    rw [← (mem_filter.mp hp).2, Nat.mul_div_cancel_left _ hv]
  have hi : Set.InjOn Prod.fst (S : Set (ℕ × ℕ)) := by
    intro p hp q hq' he
    exact Prod.ext he ((hq p hp).symm.trans ((congrArg (fun v => m/v) he).trans (hq q hq')))
  calc
    divisorConvolution a b m = ∑ w ∈ S.image Prod.fst, a w * b (m/w) := by
      symm
      refine sum_subset (fun w hw => ?_) fun w hw hbad => ?_
      · obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
        exact hd p hp
      by_contra hne
      have he := (Nat.mem_divisors.mp hw).1
      have hv := Nat.mul_div_cancel' he
      have h' : m/w ∣ m := ⟨w,by rw [mul_comm,hv]⟩
      apply hbad
      refine mem_image.mpr ⟨(w,m/w),mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,hv⟩,rfl⟩
      · exact slice_dvd ha hm ho hcop he (left_ne_zero_of_mul hne)
      · exact slice_dvd hb hm ho hcop h' (right_ne_zero_of_mul hne)
    _ = _ := by
      rw [sum_image hi]
      exact sum_congr rfl fun p hp => by rw [hq p hp]

theorem rough_product {H w t : ℕ} (hw : PrimeSupport H w) (ht : PrimeSupport H t) :
    roughMask (r3Primes H : Set ℕ) (w*t) = 1 := by
  have h₁ := hw.2
  have h₂ := ht.2
  simp only [roughMask_apply, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at h₁ h₂ ⊢
  exact ⟨(Nat.mul_pos hw.1 ht.1).ne', fun p hp h =>
    (hp.dvd_mul.mp h).elim (h₁.2 p hp) (h₂.2 p hp)⟩

structure Block where
  H : ℕ
  L : ℕ
  M : ℕ
  N : ℕ
  Q : ℕ
  D : ℕ
  R : ℕ
  W : ℕ
  T : ℕ
  d : ℕ
  e : ℕ
  A : ℕ → ℝ
  ell : ℕ → ℕ → ℂ
  a : ℕ → ℝ
  b : ℕ → ℝ
  he : 0 < e
  hd : d = 1
  boxA : InBox W a
  boxB : InBox T b
  suppA : ∀ w, a w ≠ 0 → PrimeSupport H w
  suppB : ∀ t, b t ≠ 0 → PrimeSupport H t
  units : RightUnits L ell
  coefficient : ∀ r ∈ r4Rs H R, ell d r = (divisorConvolution a b r : ℂ)

namespace Block

def ws (x : Block) := slice x.L x.R x.W x.a
def ts (x : Block) := slice x.L x.R x.T x.b
def js (x : Block) := qBand x.L x.Q

variable {x : Block} {r w t : ℕ}

theorem split (hr : r ∈ r4Rs x.H x.R) :
    x.ell x.d r = ∑ p ∈ (x.ws ×ˢ x.ts).filter (fun p => p.1*p.2=r),
      (x.a p.1:ℂ)*x.b p.2 := by
  have hu : divisorConvolution x.a x.b r ≠ 0 → x.L.Coprime r := by
    intro h
    exact x.units x.d r (by rw [x.coefficient _ hr]; exact_mod_cast h)
  have h := mem_filter.mp (mem_filter.mp hr).1
  rw [x.coefficient _ hr, conv_slice x.boxA x.boxB (mem_Ico.mp h.1).2 h.2.1 hu,
    Complex.ofReal_sum]
  exact sum_congr rfl fun _ _ => Complex.ofReal_mul _ _

theorem wt_band (hr : r ∈ r4Rs x.H x.R) (hw : w ∈ x.ws) (ht : t ∈ x.ts) :
    w*t ∈ r4Rs x.H x.R ↔ x.R ≤ w*t ∧ w*t < 2*x.R := by
  have he := r5_band_eq (show (r4Band x.R).Nonempty from ⟨r,(mem_filter.mp hr).1⟩)
  have h := rough_product (x.suppA _ (mem_filter.mp hw).2.2.2.2) (x.suppB _ (mem_filter.mp ht).2.2.2.2)
  have ho := Nat.odd_mul.mpr ⟨(mem_filter.mp hw).2.2.1,(mem_filter.mp ht).2.2.1⟩
  simp only [r4Rs, he, mem_filter, mem_Ico, h, ho, and_true]

end Block
end WangS1.Phase

end
end

section

/-! Exact reindexing of the two physical rows. The sets follow the
admissibility conditions of Part 015 in Dyadic2kLitHighModulusGhClosure.
Only the second modulus is split, into independent variables w and t. -/
noncomputable section
namespace WangS1.Phase.Block
open Finset Goldbach.Dyadic2k.HighModulus FIGold

abbrev Point := R5Pair × (ℕ × ℕ)
abbrev Listed := R5JPoint × (ℕ × ℕ)

def left (x : Block) : Finset R5Pair :=
  ((x.js ×ˢ Ioc x.N (2*x.N) ×ˢ Ioc x.N (2*x.N) ×ˢ x.ws).image
    (fun z => R5Pair.mk z.1 z.2.1 z.2.2.1 z.2.2.2)).filter fun u =>
    (u.q*x.d).Coprime x.e ∧ u.n.Coprime x.e ∧ u.b.Coprime x.e ∧ u.w.Coprime x.e ∧
    u.n.Coprime (u.q*x.d) ∧ u.b.Coprime (u.q*x.d) ∧
    u.n % x.e = u.b % x.e ∧ u.n.Coprime u.b ∧ u.b.Coprime u.w

def right (x : Block) : Finset (ℕ × ℕ) :=
  (r4Rs x.H x.R ×ˢ x.ts).filter fun r =>
    r.1.Coprime x.e ∧ r.2.Coprime x.e ∧ r.1.Coprime r.2 ∧ x.ell x.d r.1 ≠ 0

def dom (x : Block) : Finset Point :=
  (x.left ×ˢ x.right).filter fun z => (z.1.n*z.1.w).Coprime z.2.1 ∧ z.1.b.Coprime z.2.2

def raw (x : Block) := r5JPoints x.H x.N x.R x.d x.e x.js

def listed (x : Block) : Finset Listed :=
  (x.raw ×ˢ (x.ws ×ˢ x.ts)).filter fun z =>
    x.ell x.d z.1.2.1.2 ≠ 0 ∧ z.2.1*z.2.2=z.1.2.2.2

def cut (x : Block) := x.dom.filter fun z =>
  x.R ≤ z.1.w*z.2.2 ∧ z.1.w*z.2.2 < 2*x.R

def encode (z : Point) : Listed := (r5Forget z,z.1.w,z.2.2)
def decode (z : Listed) : Point := (⟨z.1.1,z.1.2.1.1,z.1.2.2.1,z.2.1⟩,z.1.2.1.2,z.2.2)

variable {x : Block} {u : R5Pair} {r : ℕ × ℕ}

theorem left_iff :
    u ∈ x.left ↔
    (u.q ∈ x.js ∧ u.n ∈ Ioc x.N (2*x.N) ∧ u.b ∈ Ioc x.N (2*x.N) ∧ u.w ∈ x.ws) ∧
    (u.q*x.d).Coprime x.e ∧ u.n.Coprime x.e ∧ u.b.Coprime x.e ∧ u.w.Coprime x.e ∧
    u.n.Coprime (u.q*x.d) ∧ u.b.Coprime (u.q*x.d) ∧
    u.n % x.e = u.b % x.e ∧ u.n.Coprime u.b ∧ u.b.Coprime u.w := by
  cases u
  simp [left]

theorem right_iff :
    r ∈ x.right ↔ (r.1 ∈ r4Rs x.H x.R ∧ r.2 ∈ x.ts) ∧
    r.1.Coprime x.e ∧ r.2.Coprime x.e ∧ r.1.Coprime r.2 ∧ x.ell x.d r.1 ≠ 0 := by
  simp only [right,mem_filter,mem_product]

theorem dom_iff :
    (u,r) ∈ x.dom ↔ u ∈ x.left ∧ r ∈ r5Mask (u.outer x.d x.e) x.right := by
  rw [dom,mem_filter,mem_product,r5Mask,mem_filter]
  exact and_assoc

theorem enc_cut (z : Point) : encode z ∈ x.listed ↔ z ∈ x.cut := by
  rcases z with ⟨⟨q,n,b,w⟩,r,t⟩
  by_cases hr : r ∈ r4Rs x.H x.R
  swap
  · simp [listed,encode,r5Forget,raw,r5JPoints,cut,dom,right_iff,hr]
  by_cases hw : w ∈ x.ws
  swap
  · simp [listed,encode,r5Forget,raw,r5JPoints,cut,dom,left_iff,hw]
  by_cases ht : t ∈ x.ts
  swap
  · simp [listed,encode,r5Forget,raw,r5JPoints,cut,dom,right_iff,ht]
  have hband := wt_band hr hw ht
  simp only [listed,encode,r5Forget,raw,r5JPoints,cut,dom,left_iff,right_iff,
    r4ZeroCoords,r5IsGood,mem_product,mem_filter,hband,Nat.coprime_mul_iff_left,
    Nat.coprime_mul_iff_right,Nat.coprime_comm (m := r) (n := w)]
  tauto

theorem decode_encode (z : Point) : decode (encode z) = z := by
  rcases z with ⟨⟨q,n,b,w⟩,r,t⟩
  rfl

theorem encode_decode {z : Listed} (hz : z ∈ x.listed) : encode (decode z) = z := by
  rcases z with ⟨⟨q,⟨n,r⟩,⟨b,v⟩⟩,w,t⟩
  have h : w*t = v := (mem_filter.mp hz).2.2
  subst v
  rfl

def base (x : Block) (z : R5JPoint) : ℂ :=
  r4ZeroTerm x.ell (fun n => (x.A n:ℂ)) x.d z.2.1 *
    star ((x.A z.2.2.1:ℂ) / (z.2.2.2:ℂ)) * r5JJ x.L x.M (z.1*x.d) z.2.1 z.2.2

def value (x : Block) (z : Listed) :=
  x.base z.1 * star (x.a z.2.1:ℂ) * star (x.b z.2.2:ℂ)

def item (x : Block) (z : Point) := x.value (encode z)

theorem base_expand {z : R5JPoint} (hz : z ∈ x.raw) :
    r5JTerm x.L x.M x.d x.A x.ell z =
      ∑ wt ∈ x.ws ×ˢ x.ts,
        if x.ell x.d z.2.1.2 ≠ 0 ∧ wt.1*wt.2=z.2.2.2 then x.value (z,wt) else 0 := by
  have hr := (mem_product.mp (mem_product.mp (mem_filter.mp hz).1).2).2
  have hs := (mem_product.mp hr).2
  by_cases h : x.ell x.d z.2.1.2 = 0
  · simp [r5JTerm,r4ZeroTerm,h]
  have hc : r5JTerm x.L x.M x.d x.A x.ell z = x.base z * star (x.ell x.d z.2.2.2) := by
    simp only [r5JTerm,base,r4ZeroTerm,star_div₀,star_mul]
    ring
  rw [hc,split hs,star_sum,mul_sum,sum_filter]
  refine sum_congr rfl fun wt _ => ?_
  simp only [h,ne_eq,not_false_eq_true,true_and,value,star_mul]
  ring_nf

theorem reindex (x : Block) :
    (∑ q ∈ x.js, r5Pairs x.H x.N x.R q x.d x.e x.A x.ell (r5GoodJJ x.L x.M (q*x.d))) =
    ∑ z ∈ x.dom, x.item z *
      (if x.R ≤ z.1.w*z.2.2 ∧ z.1.w*z.2.2 < 2*x.R then 1 else 0) := by
  rw [move_pairs_JJ]
  calc
    _ = ∑ z ∈ x.listed, x.value z := by
      rw [listed, sum_filter, sum_product]
      exact sum_congr rfl fun _ hz => base_expand hz
    _ = ∑ z ∈ x.cut, x.item z := by
      apply sum_bij' (fun z _ => decode z) (fun z _ => encode z)
      · exact fun z hz => (enc_cut _).mp (by rwa [encode_decode hz])
      · exact fun z hz => (enc_cut _).mpr hz
      · exact fun z hz => encode_decode hz
      · exact fun z _ => decode_encode z
      · intro z hz
        rw [item,encode_decode hz]
    _ = _ := by simp [cut,sum_filter,mul_ite]

end WangS1.Phase.Block

end
end

section

/-! The Fourier factors of the product cutoff are carried through the
positive and negative frequency branches. Adapted from FIGold.MoveBranch
and Dyadic2kLitHighModulusGhClosure Parts 014 and 015, Apache-2.0. -/
noncomputable section
namespace WangS1.Phase.Block
open Finset Goldbach.Dyadic2k.HighModulus FIGold

def outer (x : Block) (g : ℕ → ℂ) (u : R5Pair) : ℂ :=
  (x.A u.n:ℂ) * star (x.A u.b:ℂ) * star (x.a u.w:ℂ) * g u.w

def inner (x : Block) (b : ℕ → ℂ) (r : ℕ × ℕ) : ℂ :=
  x.ell x.d r.1 * star (x.b r.2:ℂ) * b r.2

def branch (x : Block) (t : ℤ) := r5Branch x.d x.e x.left t

def residual (x : Block) (g b : ℕ → ℂ) (t : ℤ) :=
  r5JResidual x.L x.M x.d x.e x.he (x.branch t) x.right (x.outer g) (x.inner b)

variable {x : Block} {u : R5Pair} {r : ℕ × ℕ}

theorem item_eq (hu : u ∈ x.left) (hr : r ∈ x.right) (g b : ℕ → ℂ) :
    x.item (u,r) * g u.w * b r.2 =
    x.outer g u * x.inner b r *
      (r5Sharp x.L x.d x.e x.he (r5MS x.M) r5DispersionSchwartzTest x.M (u.outer x.d x.e) r -
        if u.n ≡ u.b [MOD u.q*x.d] then
          r5Zero x.d r5DispersionSchwartzTest x.M (u.outer x.d x.e) r else 0) := by
  have hw := (left_iff.mp hu).1.2.2.2
  obtain ⟨hr₁,hr₂⟩ := (right_iff.mp hr).1
  have h₁ := (mem_filter.mp (mem_filter.mp hr₁).1).2.1.pos
  have h₂ := Nat.mul_pos (mem_filter.mp hw).2.2.1.pos (mem_filter.mp hr₂).2.2.1.pos
  have h1 : (r.1:ℂ) ≠ 0 := by exact_mod_cast h₁.ne'
  have h2 : ((u.w*r.2:ℕ):ℂ) ≠ 0 := by exact_mod_cast h₂.ne'
  simp only [item,value,encode,base,r5Forget,r4ZeroTerm,r5_JJ_unfold x.he _ _ h₁ h₂,
    star_div₀,star_natCast,outer,inner]
  field_simp

theorem sum_dom (x : Block) (f : Point → ℂ) :
    (∑ z ∈ x.dom, f z) =
      ∑ u ∈ x.left, ∑ r ∈ r5Mask (u.outer x.d x.e) x.right, f (u,r) := by
  rw [dom,sum_filter,sum_product]
  refine sum_congr rfl fun u _ => ?_
  rw [r5Mask,sum_filter]
  rfl

theorem signed (x : Block) (g b : ℕ → ℂ) :
    (∑ z ∈ x.dom, x.item z * g z.1.w * b z.2.2) =
    x.residual g b 1 + x.residual g b (-1) := by
  rw [sum_dom,residual,residual,branch,branch,← r5_residual_split, r5Good,sum_filter]
  refine sum_congr rfl fun u hu => ?_
  by_cases hm : u.n ≡ u.b [MOD u.q*x.d]
  · rw [ite_eq_left hm,mul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [item_eq hu (mem_filter.mp hr).1, ite_eq_left hm, mul_assoc (x.outer g u)]
  · rw [ite_eq_right hm]
    refine sum_eq_zero fun r hr => ?_
    have hr := (mem_filter.mp hr).1
    have hq := (mem_filter.mp (left_iff.mp hu).1.1).2
    have hd : x.L.Coprime (u.q*x.d) := by rw [x.hd,mul_one]; exact hq
    have h₁ := x.units _ _ (right_iff.mp hr).2.2.2.2
    have h₂ := (mem_filter.mp (right_iff.mp hr).1.2).2.2.2.1
    have hz : r5Sharp x.L x.d x.e x.he (r5MS x.M) r5DispersionSchwartzTest x.M
        (u.outer x.d x.e) r = 0 := by
      by_contra h
      exact hm (r5_sharp_guard x.he _ _ _ u r hd h₁ h₂ h).1
    simp only [item_eq hu hr,ite_eq_right hm,hz,sub_zero,mul_zero]

end WangS1.Phase.Block

end
end

section

/-!
The admissible outer sum and the paired estimate are adapted from
logtrusoul, Dyadic2kLitHighModulusGhClosure Parts 014 and 015, Apache-2.0.
Here p.w and e may both exceed one. The congruent output is enlarged to
the whole rectangle before the second exponential square is estimated.
-/
noncomputable section
namespace WangS1.Phase
open Finset MeasureTheory Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap

section Outer
variable {d e : ℕ} {t : ℤ} {A Q I W : Finset ℕ} {S : Finset R3Outer}

theorem outer_CS {X : ℕ} (hd : 0 < d) (he : 0 < e) (ht : t = 1 ∨ t = -1)
    (h : ∀ p ∈ S, R3Admissible d e t A Q I W p)
    (U T : Finset ℕ) (hv : ∀ p ∈ S, p.n*p.w ∈ U ∧ p.b ∈ T)
    (hx : ∀ p ∈ S, p.n*p.w ≤ X) (Ψ : ℕ × ℕ → ℝ)
    (hΨ : ∀ v ∈ U ×ˢ T, 0 ≤ Ψ v) (hm : ∀ p ∈ S, 1 ≤ Ψ p.v)
    (B : ℕ) (H : ℤ) (P : Finset (ℕ × ℕ)) (ξ : ℤ → ℕ × ℕ → ℂ)
    (u₀ : R3Outer → ℂ) (hu₀ : ∀ p ∈ S, ‖u₀ p‖ ≤ 1) :
    ‖∑ p ∈ S, u₀ p * r3Inner B (H*e*t) P ξ p.out‖^2 ≤
      ((A.card:ℝ) * Q.card * I.card * W.card) * ((r3Tau X:ℝ) *
        r3SecondExponentialSquare B 1 (H*e) A (U ×ˢ T) P
          (fun h r => ξ (t*h) r) Ψ) := by
  have htv (p : R3Outer) (hp : p ∈ S) : p.v ∈ U ×ˢ T :=
    mem_product.mpr (hv _ hp)
  have ht' : t ≠ 0 := by rcases ht with rfl|rfl <;> decide
  let f := r3Inner B (H*e) P (fun h r => ξ (t*h) r)
  have hEn := r3_outer_enlarge hd he ht' h _ htv hx Ψ hΨ hm f
  simp only [f, r3_inner_square] at hEn
  have hsum : ‖∑ p ∈ S, u₀ p * r3Inner B (H*e*t) P ξ p.out‖ ≤
      ∑ p ∈ S, ‖f p.out‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
    rw [norm_mul, r3_inner_sign B (H*e) P ξ p.out ht]
    exact mul_le_of_le_one_left (norm_nonneg _) (hu₀ p hp)
  have hcs : (∑ p ∈ S, ‖f p.out‖)^2 ≤ (S.card:ℝ) * ∑ p ∈ S, ‖f p.out‖^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun p => ‖f p.out‖)
  exact ((pow_le_pow_left₀ (norm_nonneg _) hsum 2).trans hcs).trans
    (mul_le_mul (by exact_mod_cast r3_outer_count h) hEn
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))


end Outer

variable {d e X : ℕ} {S : Finset R3Outer} {P : Finset (ℕ × ℕ)} {t : ℤ}
  {M R Q Y Z : ℝ} {G : 𝓢(ℝ, ℂ)} {A J I W : Finset ℕ}
  {a : R5Pair → ℂ} {c : ℕ × ℕ → ℂ}

set_option maxHeartbeats 600000 in
theorem nonzero_CS (hd : 0 < d) (he : 0 < e) (ht : t = 1 ∨ t = -1)
    (h : ∀ p ∈ S, R3Admissible d e t A J I W p) (H B : ℕ)
    (hg : ∀ x ∉ Set.Icc (1/2:ℝ) (5/2), G x = 0) (hG : ∀ x, ‖G x‖ ≤ 1)
    (hM : 0 < M) (hR : 0 < R) (hQ : 0 < Q) (hy : 0 ≤ Y)
    (hq : ∀ p ∈ S, Q/2 ≤ (p.q:ℝ)*p.w) (hY : ∀ p ∈ S, |(H:ℝ)/(M*p.n)| ≤ Y)
    (hr : ∀ r ∈ P, R ≤ (r.1:ℝ)*r.2)
    (ha : ∀ p ∈ S, ‖a p.original‖ ≤ 1) (hc : ∀ r ∈ P, ‖c r‖ ≤ 1)
    (U T : Finset ℕ) (hv : ∀ p ∈ S, p.n*p.w ∈ U ∧ p.b ∈ T)
    (hx : ∀ p ∈ S, p.n*p.w ≤ X) (Ψ : ℕ × ℕ → ℝ)
    (hΨ : ∀ v ∈ U ×ˢ T, 0 ≤ Ψ v) (hm : ∀ p ∈ S, 1 ≤ Ψ p.v)
    (hZ : ∀ ξ : ℤ → ℕ × ℕ → ℂ, (∀ j ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ j r‖ ≤ 1) →
      r3SecondExponentialSquare B 1 ((H:ℤ)*e) A (U ×ˢ T) P ξ Ψ ≤ Z) :
    ‖r5Nonzero H d e t S P a c G M B‖ ≤
      M/((d:ℝ)*R) * (2*((5+2*Y)/Q)) *
        Real.sqrt (((A.card:ℝ) * J.card * I.card * W.card) * ((r3Tau X:ℝ) * Z)) := by
  have hrp (r : ℕ × ℕ) (hr' : r ∈ P) : 0 < r.1 ∧ 0 < r.2 := by
    have hp : 0 < r.1*r.2 := by exact_mod_cast hR.trans_le (hr r hr')
    exact ⟨Nat.pos_of_ne_zero (fun hz => by simp [hz] at hp),
      Nat.pos_of_ne_zero (fun hz => by simp [hz] at hp)⟩
  rw [r5_nonzero_integral hd H e t hg hM hR hQ (fun p hp => (h _ hp).posn) hq hY hrp a c B,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), mul_assoc (M/((d:ℝ)*R))]
  refine mul_le_mul_of_nonneg_left ?_ (show 0 ≤ M/((d:ℝ)*R) by positivity)
  let L := (5+2*Y)/Q
  let C := ((A.card:ℝ) * J.card * I.card * W.card) * ((r3Tau X:ℝ) * Z)
  have hpt (x : ℝ) (_ : x ∈ Set.Icc (-L) L) :
      ‖∑ p ∈ S, (a p.original * r5Amp H G M x p) *
        r3Inner B ((H:ℤ)*e*t) P (r5Xi d M R c x) p.out‖ ≤ Real.sqrt C := by
    have hh (p : R3Outer) (hp : p ∈ S) : ‖a p.original * r5Amp H G M x p‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ha _ hp)).trans (hG _)
    have hξ : ∀ j ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖r5Xi d M R c x j r‖ ≤ 1 :=
      fun j _ r hr' => r5_xi_norm d M hR x j r (hr r hr') (hc r hr')
    have hs := (outer_CS hd he ht h U T hv hx Ψ hΨ hm B H P _ _ hh).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hZ _ (r3_signed_weight ht hξ)) (by positivity)) (by positivity))
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hs
  have hi := norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top (μ := volume)) hpt
  refine hi.trans_eq ?_
  have hL : 0 ≤ L := by unfold L; positivity
  rw [Real.volume_real_Icc_of_le (neg_le_self hL)]
  unfold L C
  ring


set_option maxHeartbeats 550000 in
theorem paired_CS (hd : 0 < d) (he : 0 < e) (ht : t = 1 ∨ t = -1)
    (h : ∀ p ∈ S, R3Admissible d e t A J I W p) (H B : ℕ)
    (hg : ∀ x ∉ Set.Icc (1/2:ℝ) (5/2), G x = 0) (hG : ∀ x, ‖G x‖ ≤ 1)
    (hM : 0 < M) (hR : 0 < R) (hQ : 0 < Q) (hy : 0 ≤ Y)
    (hq : ∀ p ∈ S, Q/2 ≤ (p.q:ℝ)*p.w) (hY : ∀ p ∈ S, |(H:ℝ)/(M*p.n)| ≤ Y)
    (hr : ∀ r ∈ P, R ≤ (r.1:ℝ)*r.2) (hcop : ∀ r ∈ P, r.1.Coprime r.2)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha : ∀ p ∈ S, ‖a p.original‖ ≤ α) (hc : ∀ r ∈ P, ‖c r‖ ≤ β)
    (U T : Finset ℕ) (hv : ∀ p ∈ S, p.n*p.w ∈ U ∧ p.b ∈ T)
    (hx : ∀ p ∈ S, p.n*p.w ≤ X) (Ψ : ℕ × ℕ → ℝ)
    (hΨ : ∀ v ∈ U ×ˢ T, 0 ≤ Ψ v) (hm : ∀ p ∈ S, 1 ≤ Ψ p.v)
    (hZ : ∀ ξ : ℤ → ℕ × ℕ → ℂ, (∀ j ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ j r‖ ≤ 1) →
      r3SecondExponentialSquare B 1 ((H:ℤ)*e) A (U ×ˢ T) P ξ Ψ ≤ Z)
    (V : Finset ℕ) (hg' : ∀ m : ℤ, G ((m:ℝ)/M) ≠ 0 → ∃ b ∈ V, m = b)
    (k : ℕ) {L D : ℝ} (hD : 0 < D) (hl : 0 ≤ L) (hb : D * L ≤ B)
    (hL : ∀ p ∈ S, ∀ r ∈ P, r5Length d M p r ≤ L) :
    ‖r5Paired S P a c (r5Sharp H d e he V G M) - r5Paired S P a c (r5Zero d G M)‖ ≤
    (α*β) * (r5CSCost X d M R Q Y Z A J I W + r5TruncCost G k L D A J I W P) := by
  have hq' (p : R3Outer) (hp : p ∈ S) : 0 < p.q := by
    exact_mod_cast pos_of_mul_pos_left ((half_pos hQ).trans_le (hq _ hp)) (by positivity)
  have hr' (r : ℕ × ℕ) (hrp : r ∈ P) : 0 < r.1 ∧ 0 < r.2 ∧ r.1.Coprime r.2 := by
    have hp : 0 < r.1*r.2 := by exact_mod_cast hR.trans_le (hr r hrp)
    exact ⟨Nat.pos_of_ne_zero (fun hz => by simp [hz] at hp),
      Nat.pos_of_ne_zero (fun hz => by simp [hz] at hp),hcop _ hrp⟩
  have ha' (p : R3Outer) (hp : p ∈ S) : ‖a p.original / α‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα, div_le_one hα]
    exact ha _ hp
  have hc' (r : ℕ × ℕ) (hrp : r ∈ P) : ‖c r / β‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ, div_le_one hβ]
    exact hc _ hrp
  have hcs : ‖r5Nonzero H d e t S P a c G M B‖ ≤ α*β*r5CSCost X d M R Q Y Z A J I W := by
    rw [r5_nonzero_scale H B hα hβ, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hα, abs_of_pos hβ]
    exact mul_le_mul_of_nonneg_left (nonzero_CS (a := fun u => a u / α)
      (c := fun r => c r / β) hd he ht h H B hg hG hM hR hQ hy hq hY hr ha' hc'
      U T hv hx Ψ hΨ hm hZ) (by positivity)
  have htr := r5_paired_trunc (H := H) h hd he hq' hr' G hM V hg' B k hD hl hb hL
    hα.le hβ.le ha hc
  generalize r5Paired S P a c (r5Sharp H d e he V G M) = E,
    r5Paired S P a c (r5Zero d G M) = E₀, r5Nonzero H d e t S P a c G M B = F at *
  rw [show E-E₀ = F + (E-(E₀+F)) by abel]
  refine (norm_add_le _ _).trans ((add_le_add hcs htr).trans_eq ?_)
  unfold r5TruncCost
  ring


end WangS1.Phase

end
end
