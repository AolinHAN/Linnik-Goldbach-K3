import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part015
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Reciprocity
import Mathlib.NumberTheory.Harmonic.Bounds

section

noncomputable section
namespace WangS1.Phase
open Finset Goldbach.Dyadic2k.HighModulus

def squareCost (H L N R T e F B : ℕ) (U M₀ : ℝ) :=
  (10:ℝ)^8 * (r3Tau (H^128):ℝ)^8 * (1+Real.log ((H^128:ℕ):ℝ))^4 *
    ((F:ℝ)*N^2*R^2*B*U + (1 + (L:ℝ)*e*F*B/(N^2*R^2))*M₀*Real.sqrt N*N*F*
      ((R:ℝ)*T)^2*B*(B+U))

def physCost (H M N Q D R W T d F k : ℕ) (U V δ Z : ℝ) :=
  120 * Real.log H * (U^2 * V^3 * (
    r5CSCost (4*N*W) d M ((R:ℝ)*T) ((Q:ℝ)*W) ((H:ℝ)/((M:ℝ)*N)) Z
      (Icc 1 F) (r4Band Q) (Ioc N (2*N)) (Icc W (2*W)) +
    r5TruncCost r5DispersionSchwartzTest k (r5LengthCap M Q D R) δ
      (Icc 1 F) (r4Band Q) (Ioc N (2*N)) (Icc W (2*W))
      (Icc R (2*R) ×ˢ Icc T (2*T))))

end WangS1.Phase

end
end

section

/-! A finite envelope for the pair sums in a dyadic rectangle. -/

noncomputable section
namespace WangS1.Phase
open Finset Goldbach.Dyadic2k.HighModulus
open scoped ComplexConjugate

structure Scene where
  A : ℕ
  N : ℕ
  R : ℕ
  T : ℕ
  W : ℕ
  F : ℕ
  B : ℕ
  Z : ℕ
  U : ℝ
  M : ℝ
  a0 : 0 < A
  n0 : 0 < N
  r0 : 0 < R
  t0 : 0 < T
  w0 : 0 < W
  m0 : 0 ≤ M
  u0 : 1 ≤ U
  cover : R ≤ 4*W*T
  inside : W*T ≤ 2*R
  z₁ : 2*N*(2*R*(2*R)) ≤ Z
  z₂ : 4*R*T ≤ Z
  z₃ : 4*B*R*T ≤ Z
  z₄ : A*F*(8*B*R*T) ≤ Z

namespace Scene

def row (x : Scene) (p : ℕ × ℕ) : Prop :=
  x.R ≤ p.1 ∧ p.1 ≤ 2*x.R ∧ x.T ≤ p.2 ∧ p.2 ≤ 2*x.T ∧
    x.A.Coprime p.1 ∧ p.1.Coprime p.2

def tagged (x : Scene) (u : ℕ) (p : ℕ × ℕ) : Prop :=
  x.row p ∧ u ∣ p.1 ∧ (p.1:ℝ)*(2*x.R) ≤ x.M^2 * u

def Ns (x : Scene) := Ioc x.N (2*x.N)
def Cs (x : Scene) := Ico (x.N*x.W) (4*(x.N*x.W)+1)
def Fs (x : Scene) := Icc 1 x.F
def Bs (x : Scene) := r3SignedFrequencies x.B

def tau (x : Scene) : ℝ := r3Tau x.Z

def scale (x : Scene) : ℝ :=
  (3+2*Real.log x.Z) * x.tau * Real.sqrt (2*x.N) * x.M

def weightBound (x : Scene) : ℝ :=
  2 * (x.B:ℝ) * (4*x.B+x.U) * x.tau + (2*(x.B:ℝ)*x.tau)^2

def mean (x : Scene) : ℝ := x.scale * (2*x.N*x.tau) * (x.F*x.tau) * x.weightBound

variable {x : Scene} {u n f : ℕ} {p q : ℕ × ℕ}

theorem tau_nn (x : Scene) : 0 ≤ x.tau := Nat.cast_nonneg _
theorem scale_nn (x : Scene) : 0 ≤ x.scale := by
  have := Real.log_natCast_nonneg x.Z
  have := x.tau_nn
  have := x.m0
  unfold scale
  positivity

theorem weightBound_nn (x : Scene) : 0 ≤ x.weightBound := by
  have := x.tau_nn
  have hu : 0 ≤ x.U := le_trans zero_le_one x.u0
  unfold weightBound
  positivity

theorem mean_nn (x : Scene) : 0 ≤ x.mean := by
  have := x.scale_nn
  have := x.tau_nn
  have := x.weightBound_nn
  unfold mean
  positivity

theorem posN (hn : n ∈ x.Ns) : 0 < n := x.n0.trans (mem_Ioc.mp hn).1
theorem upperN (hn : n ∈ x.Ns) : n ≤ 2*x.N := (mem_Ioc.mp hn).2
theorem posR (hp : x.row p) : 0 < p.1 := x.r0.trans_le hp.1
theorem posT (hp : x.row p) : 0 < p.2 := x.t0.trans_le hp.2.2.1

theorem RZ (x : Scene) : 2*x.R ≤ x.Z := by
  have := x.t0
  exact (show 2*x.R ≤ 4*x.R*x.T from (show 2*x.R ≤ 4*x.R by omega).trans
    (Nat.le_mul_of_pos_right _ x.t0)).trans x.z₂

theorem lcmZ (hp : x.row p) (hq : x.row q) : p.1.lcm q.1 ≤ x.Z :=
  (Nat.le_of_dvd (Nat.mul_pos (posR hp) (posR hq)) (Nat.lcm_dvd_mul _ _)).trans
    ((Nat.mul_le_mul hp.2.1 hq.2.1).trans
      ((Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) x.n0)).trans x.z₁))

theorem modZ (hn : n ∈ x.Ns) (hp : x.row p) (hq : x.row q) : n*(p.1.lcm q.1) ≤ x.Z :=
  (Nat.mul_le_mul (upperN hn) ((Nat.le_of_dvd (Nat.mul_pos (posR hp) (posR hq))
    (Nat.lcm_dvd_mul _ _)).trans (Nat.mul_le_mul hp.2.1 hq.2.1))).trans x.z₁

def K (p q : ℕ × ℕ) (h j : ℤ) : ℤ := dispersionSignedFrequency p.2 q.2 p.1 q.1 h j

theorem triple_bound {h : ℤ} (hh : h ∈ x.Bs) (hp : x.row p) (hq : x.row q) :
    (h * (p.1*q.2:ℕ)).natAbs ≤ 4*x.B*x.R*x.T := by
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact (Nat.mul_le_mul (signed_iff.mp hh).2 (Nat.mul_le_mul hp.2.1 hq.2.2.2.1)).trans_eq (by ring)

theorem Kbound {h j : ℤ} (hh : h ∈ x.Bs) (hj : j ∈ x.Bs) (hp : x.row p) (hq : x.row q) :
    (K p q h j).natAbs ≤ 8*x.B*x.R*x.T := by
  have hg := Nat.gcd_pos_of_pos_left q.1 (posR hp)
  refine (Nat.le_mul_of_pos_right _ hg).trans ?_
  unfold K
  rw [← Int.natAbs_natCast (p.1.gcd q.1), ← Int.natAbs_mul, dispersionSignedFrequency_mul_gcd,
    mul_comm q.2 q.1, mul_comm p.2 p.1]
  exact (Int.natAbs_sub_le _ _).trans
    ((Nat.add_le_add (triple_bound hh hq hq) (triple_bound hj hp hp)).trans_eq (by ring))

theorem sqrt_scaled {h j : ℤ} (hu : 0 < u) (hn : n ∈ x.Ns)
    (hp : x.tagged u p) (hq : x.tagged u q)
    (hc : (p.1*q.1).Coprime (p.2*q.2)) (f : ℕ) :
    let k := K p q h j
    let a := x.A*f*k.natAbs
    let l := p.1.lcm q.1
    Real.sqrt ((n*l).gcd a) * Real.sqrt (n*l:ℕ) ≤
      Real.sqrt (2*x.N) * x.M * (a.gcd n * (l.gcd f:ℝ) * Wt u p.1 q.1 p.2 q.2 h j) := by
  intro k a l
  have hsc : n*l * (n*l).gcd a * u ≤
      n*p.1*q.1 * (a.gcd n * l.gcd f * Wt u p.1 q.1 p.2 q.2 h j)^2 :=
    gcd_scaled hu (posR hp.1) (posR hq.1) (posN hn) hp.2.1 hq.2.1 hc
      (hp.1.2.2.2.2.1.mul_right hq.1.2.2.2.2.1) f h j
  let Y := (a.gcd n : ℝ)*l.gcd f*Wt u p.1 q.1 p.2 q.2 h j
  have hsc' : ((n*l:ℕ):ℝ) * (n*l).gcd a * u ≤ n*(p.1:ℝ)*q.1 * Y^2 := by
    unfold Y
    exact_mod_cast hsc
  have hN : (n:ℝ) ≤ 2*x.N := by exact_mod_cast upperN hn
  have hR : (p.1:ℝ)*q.1 ≤ x.M^2 * u :=
    (mul_le_mul_of_nonneg_left (show (q.1:ℝ) ≤ 2*x.R by exact_mod_cast hq.1.2.1)
      (Nat.cast_nonneg _)).trans hp.2.2
  have hm := x.m0
  rw [← Real.sqrt_mul (by positivity), mul_comm (↑((n*l).gcd a):ℝ)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < u by positivity)
  refine hsc'.trans ?_
  rw [mul_assoc (n:ℝ), mul_pow (Real.sqrt _ * x.M) _ _, mul_pow (Real.sqrt _) x.M, Real.sq_sqrt (by positivity)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hN hR (by positivity) (by positivity))
    (sq_nonneg Y)).trans_eq (by unfold Y; ring)

end Scene
end WangS1.Phase

end
end

section

/-! A diagonal pair is determined by a factorization of the signed product
j * r * t, after fixing one row p = (r,t) and one frequency j. -/
noncomputable section
namespace WangS1.Phase.Scene
open Finset Goldbach.Dyadic2k.HighModulus
variable {x : Scene} {p q : ℕ × ℕ} {h j : ℤ} {P : Finset (ℕ × ℕ)}

theorem K_zero (he : K p q h j = 0) :
    h * (q.2*q.1:ℕ) = j * (p.2*p.1:ℕ) := by
  have h0 : K p q h j * ↑(p.1.gcd q.1) = 0 := by rw [he, zero_mul]
  unfold K at h0
  rw [dispersionSignedFrequency_mul_gcd] at h0
  exact sub_eq_zero.mp h0

theorem diag_count (hj : j ∈ x.Bs) (hp : x.row p) (hP : ∀ q ∈ P, x.row q) :
    ((P ×ˢ x.Bs).filter fun z => K p z.1 z.2 j = 0).card ≤ (r3Tau x.Z)^2 := by
  let m := (j * (p.2*p.1:ℕ)).natAbs
  have hm : 0 < m := Int.natAbs_pos.mpr (mul_ne_zero (signed_iff.mp hj).1
    (by exact_mod_cast (Nat.mul_pos (posT hp) (posR hp)).ne'))
  have hmZ : m ≤ x.Z := by
    unfold m
    rw [mul_comm p.2 p.1]
    exact (triple_bound hj hp hp).trans x.z₃
  have hcard : (m.divisors ×ˢ m.divisors).card ≤ (r3Tau x.Z)^2 := by
    rw [card_product, sq]
    exact Nat.mul_le_mul (r3Tau_bound hm hmZ) (r3Tau_bound hm hmZ)
  refine le_trans (card_le_card_of_injOn (fun z : (ℕ × ℕ) × ℤ => z.1) ?_ ?_) hcard
  · rintro ⟨q,h⟩ hz
    have he := K_zero (mem_filter.mp hz).2
    have hd : q.2*q.1 ∣ m := by
      unfold m
      rw [← he, Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_left _ _
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_left _ _) hd,hm.ne'⟩,
      Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_right _ _) hd,hm.ne'⟩⟩
  · rintro ⟨q,h⟩ hz ⟨r,i⟩ hy he
    change q = r at he
    subst r
    have hq := hP q (mem_product.mp (mem_filter.mp hz).1).1
    have hn : (↑(q.2*q.1:ℕ) : ℤ) ≠ 0 := by exact_mod_cast (Nat.mul_pos (posT hq) (posR hq)).ne'
    have heq : h = i := mul_right_cancel₀ hn
      ((K_zero (mem_filter.mp hz).2).trans (K_zero (mem_filter.mp hy).2).symm)
    exact Prod.ext rfl heq

def diagonal (x : Scene) (p q : ℕ × ℕ) (h j : ℤ) :=
  if K p q h j = 0 then 4*(x.N:ℝ)*x.W else 0

def diag (x : Scene) :=
  2*(x.B:ℝ)*x.tau^2 * (4*x.N*x.W) * x.N * x.F

theorem diag_nn (x : Scene) : 0 ≤ x.diag := by unfold diag; positivity
theorem diagonal_nn (x : Scene) (p q : ℕ × ℕ) (h j : ℤ) :
    0 ≤ x.diagonal p q h j := by unfold diagonal; split <;> positivity

theorem diag_j (hj : j ∈ x.Bs) (hp : x.row p) (hP : ∀ q ∈ P, x.row q) :
    ∑ q ∈ P, ∑ h ∈ x.Bs, x.diagonal p q h j ≤
      x.tau^2 * (4*x.N*x.W) := by
  unfold diagonal
  rw [← sum_product', ← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  unfold tau
  exact_mod_cast diag_count hj hp hP

theorem diag_row (hp : x.row p) (hP : ∀ q ∈ P, x.row q) :
    ∑ q ∈ P, ∑ h ∈ x.Bs, ∑ j ∈ x.Bs, ∑ _ ∈ x.Fs, ∑ _ ∈ x.Ns, x.diagonal p q h j ≤ x.diag := by
  have hcardN : x.Ns.card = x.N := by simp [Ns, two_mul]
  have hcardF : x.Fs.card = x.F := by simp [Fs]
  have hcardB : x.Bs.card = 2*x.B := r3_card_freq _
  have hsum : ∑ q ∈ P, ∑ h ∈ x.Bs, ∑ j ∈ x.Bs, x.diagonal p q h j ≤
      2*(x.B:ℝ) * (x.tau^2 * (4*x.N*x.W)) := by
    calc
      _ = ∑ j ∈ x.Bs, ∑ q ∈ P, ∑ h ∈ x.Bs, x.diagonal p q h j := by
        rw [sum_comm (s := x.Bs) (t := P)]
        exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ _ ∈ x.Bs, x.tau^2 * (4*x.N*x.W) :=
        sum_le_sum fun _ hj => diag_j hj hp hP
      _ = _ := by rw [sum_const,hcardB,nsmul_eq_mul]; push_cast; ring
  simp only [sum_const, hcardF, hcardN, nsmul_eq_mul, ← mul_sum]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg x.N))
    (Nat.cast_nonneg x.F)).trans_eq (by unfold diag; ring)

end WangS1.Phase.Scene

end
end

section

noncomputable section
namespace WangS1.Phase.Scene
open Finset Goldbach.Dyadic2k.HighModulus
open scoped ComplexConjugate

variable {x : Scene} {u n f : ℕ} {p q : ℕ × ℕ} {h j : ℤ}

def off (x : Scene) (p q : ℕ × ℕ) (h j : ℤ) (f n : ℕ) : ℝ :=
  if K p q h j = 0 then 0 else
    r5Weil (n*p.1.lcm q.1) (((x.A*f:ℕ):ℤ) * K p q h j)

theorem off_nn (x : Scene) (p q : ℕ × ℕ) (h j : ℤ) (f n : ℕ) :
    0 ≤ x.off p q h j f n := by
  unfold off
  split
  · exact le_rfl
  · exact r5_weil_nn _ _

theorem off_term (hu : 0 < u) (hn : n ∈ x.Ns)
    (hp : x.tagged u p) (hq : x.tagged u q)
    (hc : (p.1*q.1).Coprime (p.2*q.2)) (h j : ℤ) (f : ℕ) :
    let a := x.A*f*(K p q h j).natAbs
    let l := p.1.lcm q.1
    x.off p q h j f n ≤ x.scale *
      (a.gcd n * (l.gcd f:ℝ) * Wt u p.1 q.1 p.2 q.2 h j) := by
  intro a l
  have h0 := x.scale_nn
  unfold off
  split
  · positivity
  have hm : 0 < n*l := Nat.mul_pos (posN hn) (Nat.lcm_pos (posR hp.1) (posR hq.1))
  have hmZ := modZ hn hp.1 hq.1
  have hlog : Real.log (n*l:ℕ) ≤ Real.log x.Z :=
    Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hmZ)
  have ht : ((n*l).divisors.card:ℝ) ≤ x.tau := Nat.cast_le.mpr (r3Tau_bound hm hmZ)
  have hnZ := Real.log_natCast_nonneg x.Z
  have hnm := Real.log_natCast_nonneg (n*l)
  have hnn := x.tau_nn
  have hs := sqrt_scaled (h := h) (j := j) hu hn hp hq hc f
  rw [r5Weil, Int.natAbs_mul, Int.natAbs_natCast, mul_assoc _ (Real.sqrt _)]
  refine (mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog (by norm_num)))
    (mul_le_mul ht hs (by positivity) hnn) (by positivity) (by positivity)).trans_eq ?_
  unfold scale a l
  ring

theorem off_n (hu : 0 < u) (hf : f ∈ x.Fs) (hh : h ∈ x.Bs) (hj : j ∈ x.Bs)
    (hp : x.tagged u p) (hq : x.tagged u q)
    (hc : (p.1*q.1).Coprime (p.2*q.2)) :
    ∑ n ∈ x.Ns, x.off p q h j f n ≤
      x.scale * (2*x.N*x.tau) * ((p.1.lcm q.1).gcd f : ℝ) * Wt u p.1 q.1 p.2 q.2 h j := by
  have h0 := x.scale_nn
  have ht := x.tau_nn
  by_cases he : K p q h j = 0
  · simp only [off, ite_eq_left he, sum_const_zero]
    positivity
  let a := x.A*f*(K p q h j).natAbs
  have ha : 0 < a :=
    Nat.mul_pos (Nat.mul_pos x.a0 (mem_Icc.mp hf).1) (Int.natAbs_pos.mpr he)
  have ha' : a ≤ x.Z :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (mem_Icc.mp hf).2)
      (Kbound hh hj hp.1 hq.1)).trans x.z₄
  have hn : x.Ns ⊆ Icc 1 (2*x.N) := fun n hn => mem_Icc.mpr ⟨posN hn, upperN hn⟩
  have hs := gcd_avg ha ha' hn
  push_cast at hs
  refine (sum_le_sum fun n hn => off_term hu hn hp hq hc h j f).trans ?_
  rw [← mul_sum, ← sum_mul, ← sum_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) h0).trans_eq
      (by unfold tau; ring)

theorem off_f (hu : 0 < u) (hh : h ∈ x.Bs) (hj : j ∈ x.Bs)
    (hp : x.tagged u p) (hq : x.tagged u q)
    (hc : (p.1*q.1).Coprime (p.2*q.2)) :
    ∑ f ∈ x.Fs, ∑ n ∈ x.Ns, x.off p q h j f n ≤
      x.scale * (2*x.N*x.tau) * (x.F*x.tau) * Wt u p.1 q.1 p.2 q.2 h j := by
  have h0 := x.scale_nn
  have ht := x.tau_nn
  have hs := gcd_avg (Nat.lcm_pos (posR hp.1) (posR hq.1)) (lcmZ hp.1 hq.1)
    (show x.Fs ⊆ Icc 1 x.F from Subset.rfl)
  refine (sum_le_sum fun f hf => off_n hu hf hh hj hp hq hc).trans ?_
  rw [← sum_mul, ← mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)

theorem off_bound (hu : 0 < u) (hu' : (u:ℝ) ≤ x.U)
    (hp : x.tagged u p) (hq : x.tagged u q)
    (hc : (p.1*q.1).Coprime (p.2*q.2)) :
    ∑ h ∈ x.Bs, ∑ j ∈ x.Bs, ∑ f ∈ x.Fs, ∑ n ∈ x.Ns, x.off p q h j f n ≤ x.mean := by
  have h0 := x.scale_nn
  have ht := x.tau_nn
  have hs := wt_sum hu (posR hp.1) (posR hq.1) hp.2.1 hc
    (hp.1.2.1.trans x.RZ) (hq.1.2.1.trans x.RZ) x.B
  refine (sum_le_sum fun h hh => sum_le_sum fun j hj => off_f hu hh hj hp hq hc).trans ?_
  simp only [← mul_sum, mean]
  refine mul_le_mul_of_nonneg_left (hs.trans ?_) (by positivity)
  unfold weightBound tau
  gcongr

end WangS1.Phase.Scene

end
end

section

noncomputable section
namespace WangS1.Phase.Scene
open Finset Goldbach.Dyadic2k.HighModulus
open scoped ComplexConjugate

variable {x : Scene} {u n f : ℕ} {p q : ℕ × ℕ} {h j : ℤ}

def bump (x : Scene) : ℝ := 8*(1 + 128*x.A*x.F*x.B / ((x.N:ℝ)^2*x.R^2))

theorem bump_nn (x : Scene) : 0 ≤ x.bump := by unfold bump; positivity

theorem drift_piece (hn : n ∈ x.Ns) (hf : f ∈ x.Fs) (hh : h ∈ x.Bs) (hp : x.row p) :
    |((((x.A*f:ℕ):ℤ)*h:ℤ):ℝ) / (p.2*(n*(p.1:ℝ)))| / ((x.N*x.W:ℕ):ℝ) ≤
    4*x.A*x.F*x.B / ((x.N:ℝ)^2*x.R^2) := by
  rw [abs_div, abs_of_nonneg (show (0:ℝ) ≤ p.2*(n*(p.1:ℝ)) by positivity),
    div_div]
  have hN := x.n0
  have hT := x.t0
  have hW := x.w0
  have hR := x.r0
  have hn' := posN hn
  have hp' := posR hp
  have ht' := posT hp
  have hh' : |(h:ℝ)| ≤ x.B := by exact_mod_cast (show |h| ≤ (x.B:ℤ) by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (signed_iff.mp hh).2)
  have hf' : (f:ℝ) ≤ x.F := Nat.cast_le.mpr (mem_Icc.mp hf).2
  have hT' : (x.T:ℝ) ≤ p.2 := Nat.cast_le.mpr hp.2.2.1
  have hN' : (x.N:ℝ) ≤ n := Nat.cast_le.mpr (mem_Ioc.mp hn).1.le
  have hR' : (x.R:ℝ) ≤ p.1 := Nat.cast_le.mpr hp.1
  have hc : (x.R:ℝ) ≤ 4*x.W*x.T := by exact_mod_cast x.cover
  push_cast
  rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ x.A*f by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ ((x.A:ℝ)*x.F*x.B) * (x.N^2 * ((x.R:ℝ)*(4*x.W*x.T))) := by rw [sq (x.R:ℝ)]; gcongr
    _ = 4*(x.A:ℝ)*x.F*x.B * (x.T*(x.N*x.R) * (x.N*x.W)) := by ring
    _ ≤ _ := by gcongr

theorem drift_small (hn : n ∈ x.Ns) (hf : f ∈ x.Fs) (hh : h ∈ x.Bs) (hj : j ∈ x.Bs)
    (hp : x.row p) (hq : x.row q) :
    8 * (1 + 16 * |drift (x.A*f:ℕ) h j n p.1 q.1 p.2 q.2| / ↑(x.N*x.W:ℕ)) ≤ x.bump := by
  let a := ((((x.A*f:ℕ):ℤ)*h:ℤ):ℝ) / (p.2*(n*(p.1:ℝ)))
  let b := ((((x.A*f:ℕ):ℤ)*j:ℤ):ℝ) / (q.2*(n*(q.1:ℝ)))
  have he : drift (x.A*f:ℕ) h j n p.1 q.1 p.2 q.2 = a - b := by
    unfold drift a b
    rw [neg_mul, Int.cast_neg, neg_div, sub_eq_add_neg]
  have hb := div_le_div_of_nonneg_right (abs_sub a b)
    (Nat.cast_nonneg (α := ℝ) (x.N*x.W))
  rw [add_div] at hb
  have hs := hb.trans (add_le_add (drift_piece hn hf hh hp) (drift_piece hn hf hj hq))
  rw [he, mul_div_assoc, bump]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by norm_num)
  exact (mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ 16 by norm_num)).trans_eq (by ring)

theorem Cpos (x : Scene) : 0 < x.N*x.W := Nat.mul_pos x.n0 x.w0

theorem Csize (hn : n ∈ x.Ns) (hp : x.row p) (hq : x.row q) :
    4*(x.N*x.W)+1 - x.N*x.W ≤ 8 * (n * p.1.lcm q.1) := by
  have hw : x.W ≤ 2 * (p.1.lcm q.1) :=
    ((Nat.le_mul_of_pos_right _ x.t0).trans x.inside).trans
      (Nat.mul_le_mul_left _ (hp.1.trans
        (Nat.le_of_dvd (Nat.lcm_pos (posR hp) (posR hq)) (Nat.dvd_lcm_left _ _))))
  have hl := Nat.mul_le_mul (mem_Ioc.mp hn).1.le hw
  rw [mul_left_comm n] at hl
  have := x.Cpos
  omega

def wave (x : Scene) (p : ℕ × ℕ) (h : ℤ) (f n c : ℕ) :=
  dispersionInversePhase (c*p.2) (((x.A*f:ℕ):ℤ)*h) (n*p.1)

theorem wave_norm (hp : x.row p) (h : ℤ) (f n : ℕ) {c : ℕ} (hc : c ∈ x.Cs) :
    ‖x.wave p h f n c‖ = 1 :=
  phase_norm (Nat.mul_pos (x.Cpos.trans_le (mem_Ico.mp hc).1) (posT hp)) _ _

theorem wave_pair (hn : n ∈ x.Ns) (hf : f ∈ x.Fs) (hh : h ∈ x.Bs) (hj : j ∈ x.Bs)
    (hp : x.row p) (hq : x.row q) (ht : n.Coprime p.2) (hv : n.Coprime q.2) :
    ‖∑ c ∈ x.Cs.filter (fun c => c.Coprime (n*p.1.lcm q.1)),
      x.wave p h f n c * conj (x.wave q j f n c)‖ ≤
      x.diagonal p q h j + x.bump * x.off p q h j f n := by
  by_cases he : K p q h j = 0
  · rw [diagonal, ite_eq_left he, off, ite_eq_left he, mul_zero, add_zero]
    have hcard : x.Cs.card ≤ 4*x.N*x.W := by
      rw [Cs, Nat.card_Ico, mul_assoc]
      have := x.Cpos
      omega
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (g := fun _ => (1:ℝ)) fun c hc => ?_).trans ?_
    · rw [norm_mul, RCLike.norm_conj, wave_norm hp h f n (mem_filter.mp hc).1,
        wave_norm hq j f n (mem_filter.mp hc).1, one_mul]
    · rw [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (card_filter_le _ _).trans hcard
  · rw [diagonal, ite_eq_right he, zero_add, off, ite_eq_right he, mul_comm x.bump]
    exact (pair_bound (posN hn) (posR hp) (posR hq) (posT hp) (posT hq)
      (ht.symm.mul_right hp.2.2.2.2.2.symm) (hv.symm.mul_right hq.2.2.2.2.2.symm)
      x.Cpos (Csize hn hp hq) (x.A*f:ℕ) h j).trans
        (mul_le_mul_of_nonneg_left (drift_small hn hf hh hj hp hq) (r5_weil_nn _ _))

end WangS1.Phase.Scene

end
end

section

/-! Expansion in the outer interval with an exact coprimality filter. -/
noncomputable section
namespace WangS1.Phase.Scene
open Finset Goldbach.Dyadic2k.HighModulus
open scoped ComplexConjugate

variable {x : Scene} {u n f : ℕ} {p q : ℕ × ℕ} {h j : ℤ} {P : Finset (ℕ × ℕ)}
  {ξ : ℤ → ℕ × ℕ → ℂ}

def scalar (x : Scene) (ξ : ℤ → ℕ × ℕ → ℂ) (p : ℕ × ℕ) (h : ℤ) (f n c : ℕ) :=
  if c.Coprime p.1 ∧ n.Coprime p.2 then ξ h p * x.wave p h f n c else 0

def corr (x : Scene) (ξ : ℤ → ℕ × ℕ → ℂ) (p q : ℕ × ℕ) (h j : ℤ) (f n : ℕ) :=
  ∑ c ∈ x.Cs.filter (fun c => c.Coprime n),
    x.scalar ξ p h f n c * conj (x.scalar ξ q j f n c)

def envelope (x : Scene) (p q : ℕ × ℕ) (h j : ℤ) (f n : ℕ) :=
  x.diagonal p q h j + x.bump * x.off p q h j f n

theorem envelope_nn (x : Scene) (p q : ℕ × ℕ) (h j : ℤ) (f n : ℕ) :
    0 ≤ x.envelope p q h j f n := by
  exact add_nonneg (x.diagonal_nn _ _ _ _) (mul_nonneg x.bump_nn (x.off_nn _ _ _ _ _ _))

theorem corr_bound (hn : n ∈ x.Ns) (hf : f ∈ x.Fs) (hh : h ∈ x.Bs) (hj : j ∈ x.Bs)
    (hp : x.row p) (hq : x.row q) (hξ : ‖ξ h p‖ ≤ 1) (hη : ‖ξ j q‖ ≤ 1) :
    ‖x.corr ξ p q h j f n‖ ≤ x.envelope p q h j f n := by
  by_cases ht : n.Coprime p.2
  swap
  · simpa [corr, scalar, ht] using x.envelope_nn p q h j f n
  by_cases hv : n.Coprime q.2
  swap
  · simpa [corr, scalar, hv] using x.envelope_nn p q h j f n
  have he : x.corr ξ p q h j f n =
      ξ h p * conj (ξ j q) * ∑ c ∈ x.Cs.filter (fun c => c.Coprime (n*p.1.lcm q.1)),
        x.wave p h f n c * conj (x.wave q j f n c) := by
    rw [corr, mul_sum, sum_filter, sum_filter]
    refine sum_congr rfl fun c _ => ?_
    have hc : c.Coprime (p.1.lcm q.1) ↔ c.Coprime p.1 ∧ c.Coprime q.1 :=
      ⟨fun h => ⟨h.coprime_dvd_right (Nat.dvd_lcm_left _ _),
        h.coprime_dvd_right (Nat.dvd_lcm_right _ _)⟩,
        fun h => (h.1.mul_right h.2).coprime_dvd_right (Nat.lcm_dvd_mul _ _)⟩
    have hcomb : c.Coprime (n*p.1.lcm q.1) ↔ c.Coprime n ∧ c.Coprime p.1 ∧ c.Coprime q.1 :=
      Nat.coprime_mul_iff_right.trans (and_congr_right' hc)
    by_cases ha : c.Coprime n
    · rw [ite_eq_left ha]
      by_cases hb : c.Coprime p.1
      · rw [scalar, ite_eq_left (And.intro hb ht)]
        by_cases hd : c.Coprime q.1
        · rw [scalar, ite_eq_left (And.intro hd hv), ite_eq_left (hcomb.mpr ⟨ha,hb,hd⟩), map_mul]
          ring
        · rw [scalar, ite_eq_right (fun H => hd H.1), ite_eq_right (fun H => hd (hcomb.mp H).2.2),
            map_zero,mul_zero]
      · rw [scalar, ite_eq_right (fun H => hb H.1), ite_eq_right (fun H => hb (hcomb.mp H).2.1), zero_mul]
    · rw [ite_eq_right ha, ite_eq_right (fun H => ha (hcomb.mp H).1)]
  rw [he, norm_mul, norm_mul, RCLike.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) hξ).trans hη)).trans (wave_pair hn hf hh hj hp hq ht hv)

def square (x : Scene) (P : Finset (ℕ × ℕ)) (ξ : ℤ → ℕ × ℕ → ℂ) :=
  r3SecondExponentialSquare x.B 1 x.A x.Fs (x.Cs ×ˢ x.Ns) P ξ (fun _ => 1)

theorem square_expand (x : Scene) (P : Finset (ℕ × ℕ)) (ξ : ℤ → ℕ × ℕ → ℂ) :
    x.square P ξ = ∑ f ∈ x.Fs, ∑ n ∈ x.Ns, ∑ c ∈ x.Cs.filter (fun c => c.Coprime n),
      ‖∑ p ∈ P, ∑ h ∈ x.Bs, x.scalar ξ p h f n c‖^2 := by
  unfold square r3SecondExponentialSquare
  refine sum_congr rfl fun f _ => ?_
  rw [sum_filter, sum_product, sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun c _ => ?_
  simp only [sum_filter, one_mul, Nat.cast_one, mul_one, scalar, wave, Bs, Nat.cast_mul,
    sum_ite_irrel, sum_const_zero]

theorem expand_one (x : Scene) (P : Finset (ℕ × ℕ)) (ξ : ℤ → ℕ × ℕ → ℂ) (f n c : ℕ) :
    ((‖∑ p ∈ P, ∑ h ∈ x.Bs, x.scalar ξ p h f n c‖^2 : ℝ) : ℂ) =
      ∑ p ∈ P, ∑ q ∈ P, ∑ h ∈ x.Bs, ∑ j ∈ x.Bs,
        x.scalar ξ p h f n c * conj (x.scalar ξ q j f n c) := by
  rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [map_sum, sum_mul]
  exact sum_congr rfl fun h _ => mul_sum _ _ _

theorem move_four {α β γ δ ε ι : Type*} [AddCommMonoid ι] (U : Finset α) (V : Finset β)
    (P : Finset γ) (Q : Finset δ) (T : Finset ε) (g : α → β → γ → δ → ε → ι) :
    (∑ u ∈ U, ∑ v ∈ V, ∑ p ∈ P, ∑ q ∈ Q, ∑ t ∈ T, g u v p q t) =
      ∑ v ∈ V, ∑ p ∈ P, ∑ q ∈ Q, ∑ t ∈ T, ∑ u ∈ U, g u v p q t := by
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem expand_cs (x : Scene) (P : Finset (ℕ × ℕ)) (ξ : ℤ → ℕ × ℕ → ℂ) (f n : ℕ) :
    ((∑ c ∈ x.Cs.filter (fun c => c.Coprime n),
      ‖∑ p ∈ P, ∑ h ∈ x.Bs, x.scalar ξ p h f n c‖^2 : ℝ) : ℂ) =
      ∑ p ∈ P, ∑ q ∈ P, ∑ h ∈ x.Bs, ∑ j ∈ x.Bs, x.corr ξ p q h j f n := by
  simp only [Complex.ofReal_sum, expand_one, corr]
  exact move_four _ _ _ _ _ _

theorem expand_total (x : Scene) (P : Finset (ℕ × ℕ)) (ξ : ℤ → ℕ × ℕ → ℂ) :
    (x.square P ξ:ℂ) =
      ∑ p ∈ P, ∑ q ∈ P, ∑ h ∈ x.Bs, ∑ j ∈ x.Bs, ∑ f ∈ x.Fs, ∑ n ∈ x.Ns,
        x.corr ξ p q h j f n := by
  rw [square_expand,Complex.ofReal_sum]
  simp_rw [Complex.ofReal_sum (s := x.Ns), expand_cs]
  refine Eq.trans (sum_congr rfl fun f _ => move_four x.Ns P P x.Bs x.Bs
    (fun n p q h j => x.corr ξ p q h j f n)) ?_
  exact move_four _ _ _ _ _ _


theorem total_envelope (hP : ∀ p ∈ P, x.row p)
    (hξ : ∀ h ∈ x.Bs, ∀ p ∈ P, ‖ξ h p‖ ≤ 1) :
    x.square P ξ ≤ ∑ p ∈ P, ∑ q ∈ P, ∑ h ∈ x.Bs, ∑ j ∈ x.Bs,
      ∑ f ∈ x.Fs, ∑ n ∈ x.Ns, x.envelope p q h j f n := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real, expand_total]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun h hh => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun f hf => ?_)
  exact (norm_sum_le _ _).trans (sum_le_sum fun n hn => corr_bound hn hf hh hj
    (hP _ hp) (hP _ hq) (hξ _ hh _ hp) (hξ _ hj _ hq))

theorem tagged_square (hu : 0 < u) (hu' : (u:ℝ) ≤ x.U)
    (hP : ∀ p ∈ P, x.tagged u p)
    (hC : ∀ p ∈ P, ∀ q ∈ P, (p.1*q.1).Coprime (p.2*q.2))
    (hξ : ∀ h ∈ x.Bs, ∀ p ∈ P, ‖ξ h p‖ ≤ 1) :
    x.square P ξ ≤ P.card * (x.diag + P.card * (x.bump * x.mean)) := by
  have hr := fun p hp => (hP p hp).1
  refine (total_envelope hr hξ).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp => ?_
  simp only [envelope, sum_add_distrib]
  refine add_le_add (diag_row (hr _ hp) hr) ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun q hq => ?_
  simp only [← mul_sum]
  exact mul_le_mul_of_nonneg_left (off_bound hu hu' (hP _ hp) (hP _ hq) (hC _ hp _ hq)) x.bump_nn

theorem tagged_count (hu : 0 < u) (hP : ∀ p ∈ P, x.tagged u p) :
    u*P.card ≤ 4*x.R*x.T := by
  let S := ((Icc 1 (2*x.R)).filter fun r => u ∣ r)
  have h : P ⊆ S ×ˢ Icc 1 (2*x.T) := by
    intro p hp
    have hh := hP p hp
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨posR hh.1, hh.1.2.1⟩,hh.2.1⟩,
      mem_Icc.mpr ⟨posT hh.1,hh.1.2.2.2.1⟩⟩
  refine (Nat.mul_le_mul_left _ (card_le_card h)).trans ?_
  rw [card_product, Nat.card_Icc, Nat.add_sub_cancel, ← mul_assoc, mul_comm u]
  exact (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right u (pos_mult hu)).trans
    (Nat.div_mul_le_self _ _))).trans_eq (by ring)

end WangS1.Phase.Scene

end
end

section

/-! Weighted Cauchy across the chosen divisors and a cross-coprime partition. -/

noncomputable section
namespace WangS1.Phase.Scene
open Finset Goldbach.Dyadic2k.HighModulus

variable {x : Scene} {u : ℕ} {p q : ℕ × ℕ} {P : Finset (ℕ × ℕ)}
  {ξ : ℤ → ℕ × ℕ → ℂ}

def taggedCost (x : Scene) : ℝ :=
  4*x.R*x.T * x.U * x.diag + (4*(x.R:ℝ)*x.T)^2 * (x.bump * x.mean)

theorem taggedCost_nn (x : Scene) : 0 ≤ x.taggedCost := by
  have hd := x.diag_nn
  have hb := x.bump_nn
  have hm := x.mean_nn
  have hu : 0 ≤ x.U := le_trans zero_le_one x.u0
  unfold taggedCost
  positivity

theorem tag_bound (hu : 0 < u) (hu' : (u:ℝ) ≤ x.U)
    (hP : ∀ p ∈ P, x.tagged u p)
    (hC : ∀ p ∈ P, ∀ q ∈ P, (p.1*q.1).Coprime (p.2*q.2))
    (hξ : ∀ h ∈ x.Bs, ∀ p ∈ P, ‖ξ h p‖ ≤ 1) :
    (u:ℝ) * x.square P ξ ≤ (u:ℝ)⁻¹ * x.taggedCost := by
  have hc : (u:ℝ)*P.card ≤ 4*x.R*x.T := by exact_mod_cast tagged_count hu hP
  have hd := x.diag_nn
  have hb := x.bump_nn
  have hm := x.mean_nn
  have hu₀ : 0 ≤ x.U := le_trans zero_le_one x.u0
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (u:ℝ) * (P.card * (x.diag + P.card * (x.bump * x.mean))) * u := by
      gcongr
      exact tagged_square hu hu' hP hC hξ
    _ = ((u:ℝ) * P.card) * u * x.diag + ((u:ℝ) * P.card)^2 * (x.bump*x.mean) := by ring
    _ ≤ _ := by unfold taggedCost; gcongr

theorem weighted_cauchy (S : Finset ℕ) (hs : ∀ u ∈ S, 0 < u) (v : ℕ → ℂ) :
    ‖∑ u ∈ S, v u‖^2 ≤ (∑ u ∈ S, (u:ℝ)⁻¹) * ∑ u ∈ S, (u:ℝ)*‖v u‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun _ _ => by positivity) (fun _ _ => by positivity) ?_
  intro u hu
  have h : (0:ℝ) < u := Nat.cast_pos.mpr (hs u hu)
  rw [← mul_assoc,inv_mul_cancel₀ h.ne',one_mul]

theorem sum_bound {ι : Type*} (S : Finset ℕ) (I : Finset ι)
    (g : ι → ℝ) (w : ℕ → ι → ℝ)
    (h : ∀ i ∈ I, g i ≤ (∑ u ∈ S, (u:ℝ)⁻¹) * ∑ u ∈ S, (u:ℝ)*w u i) :
    ∑ i ∈ I, g i ≤ (∑ u ∈ S, (u:ℝ)⁻¹) * ∑ u ∈ S, (u:ℝ)*∑ i ∈ I, w u i := by
  refine (sum_le_sum h).trans_eq ?_
  rw [← mul_sum, sum_comm]
  congr 1
  exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm

theorem weighted_split {S : Finset ℕ} (hs : ∀ u ∈ S, 0 < u)
    {d : ℕ × ℕ → ℕ} (hd : ∀ p ∈ P, d p ∈ S) :
    x.square P ξ ≤ (∑ u ∈ S, (u:ℝ)⁻¹) *
      ∑ u ∈ S, (u:ℝ)*x.square (P.filter fun p => d p = u) ξ := by
  simp_rw [square_expand]
  refine sum_bound S x.Fs _ _ fun f _ => ?_
  refine sum_bound S x.Ns _ _ fun n _ => ?_
  refine sum_bound S _ _ _ fun c _ => ?_
  rw [← sum_fiberwise_of_maps_to hd (fun p => ∑ h ∈ x.Bs, x.scalar ξ p h f n c)]
  exact weighted_cauchy S hs _

def supported (x : Scene) (p : ℕ × ℕ) :=
  ∃ u : ℕ, 0 < u ∧ (u:ℝ) ≤ x.U ∧ x.tagged u p

def logZ (x : Scene) : ℝ := 1+Real.log x.Z

theorem logZ_nn (x : Scene) : 0 ≤ x.logZ := add_nonneg zero_le_one (Real.log_natCast_nonneg _)

theorem split_bound (hP : ∀ p ∈ P, x.supported p)
    (hC : ∀ p ∈ P, ∀ q ∈ P, (p.1*q.1).Coprime (p.2*q.2))
    (hξ : ∀ h ∈ x.Bs, ∀ p ∈ P, ‖ξ h p‖ ≤ 1) :
    x.square P ξ ≤ x.logZ^2 * x.taggedCost := by
  let S := (Icc 1 x.Z).filter fun u : ℕ => (u:ℝ) ≤ x.U
  have hs (u : ℕ) (hu : u ∈ S) : 0 < u := (mem_Icc.mp (mem_filter.mp hu).1).1
  have hh (p : ℕ × ℕ) (hp : p ∈ P) : ∃ u ∈ S, x.tagged u p := by
    obtain ⟨u,hu,hu',hpu⟩ := hP _ hp
    have huz := (Nat.le_of_dvd (posR hpu.1) hpu.2.1).trans (hpu.1.2.1.trans x.RZ)
    exact ⟨u,mem_filter.mpr ⟨mem_Icc.mpr ⟨hu,huz⟩,hu'⟩,hpu⟩
  choose! d hd hd' using hh
  have hi : ∑ u ∈ S, (u:ℝ)⁻¹ ≤ x.logZ := by
    have he := harmonic_le_one_add_log x.Z
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at he
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans he
  have hnn : 0 ≤ ∑ u ∈ S, (u:ℝ)⁻¹ := by positivity
  refine (weighted_split hs hd).trans ?_
  have hv (u : ℕ) (hu : u ∈ S) :
      (u:ℝ) * x.square (P.filter fun p => d p = u) ξ ≤ (u:ℝ)⁻¹ * x.taggedCost := by
    refine tag_bound (hs _ hu) (mem_filter.mp hu).2 ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      exact he ▸ hd' _ hp
    · exact fun p hp q hq => hC _ (mem_filter.mp hp).1 _ (mem_filter.mp hq).1
    · exact fun h hh p hp => hξ _ hh _ (mem_filter.mp hp).1
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hv) hnn).trans ?_
  rw [← sum_mul, ← mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn hi _) x.taggedCost_nn


theorem zpos (x : Scene) : 0 < x.Z := (Nat.mul_pos (by decide) x.r0).trans_le x.RZ

theorem tau_one (x : Scene) : 1 ≤ x.tau :=
  (r3_tau_one (show 0 < x.Z from x.zpos)).trans (Nat.cast_le.mpr (r3Tau_bound x.zpos le_rfl))

theorem card_Z (hP : ∀ p ∈ P, x.row p) : P.card ≤ x.Z := by
  have hs : P ⊆ Icc 1 (2*x.R) ×ˢ Icc 1 (2*x.T) := by
    intro p hp
    have hh := hP p hp
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨posR hh,hh.2.1⟩,
      mem_Icc.mpr ⟨posT hh,hh.2.2.2.1⟩⟩
  refine (card_le_card hs).trans ?_
  simp only [card_product,Nat.card_Icc,Nat.add_sub_cancel]
  exact le_trans (le_of_eq (by ring)) x.z₂

theorem color_count {m J : ℕ} (hm : m ≤ x.Z)
    (hJ : J ≤ r3Tau x.Z * (Nat.log 2 m + 1)) :
    (J:ℝ)^2 ≤ 2*x.tau^3*x.logZ := by
  let a := Nat.log 2 m
  have hpow : 2^a ≤ x.Z := by
    by_cases h0 : m = 0
    · simpa [a,h0] using (show 1 ≤ x.Z from x.zpos)
    exact (Nat.pow_log_le_self _ h0).trans hm
  have hτ : ((a+1:ℕ):ℝ) ≤ x.tau := by
    have ht := r3Tau_bound (by positivity : 0 < 2^a) hpow
    rw [Nat.divisors_prime_pow Nat.prime_two, card_map, card_range] at ht
    exact Nat.cast_le.mpr ht
  have hlog : ((a+1:ℕ):ℝ) ≤ 2*x.logZ := by
    have ht := Real.log_le_log (by positivity : (0:ℝ) < ↑(2^a:ℕ)) (Nat.cast_le.mpr hpow)
    push_cast at ht ⊢
    rw [Real.log_pow] at ht
    have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    unfold logZ
    nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) a)]
  have ht : (J:ℝ) ≤ x.tau * ((a+1:ℕ):ℝ) := by unfold tau; exact_mod_cast hJ
  have hnn := x.tau_nn
  rw [sq]
  exact (mul_le_mul (ht.trans (mul_le_mul_of_nonneg_left hτ hnn))
    (ht.trans (mul_le_mul_of_nonneg_left hlog hnn)) (by positivity) (by positivity)).trans_eq (by ring)

def gross (x : Scene) := 2*x.tau^3*x.logZ^3*x.taggedCost

theorem square_le_gross (hP : ∀ p ∈ P, x.supported p)
    (hξ : ∀ h ∈ x.Bs, ∀ p ∈ P, ‖ξ h p‖ ≤ 1) :
    x.square P ξ ≤ x.gross := by
  have hr (p : ℕ × ℕ) (hp : p ∈ P) : x.row p := by
    obtain ⟨_,_,_,h⟩ := hP p hp
    exact h.1
  have hw (p : ℕ × ℕ) (hp : p ∈ P) : 0 < p.1*p.2 ∧ p.1*p.2 ≤ x.Z ∧ p.1.Coprime p.2 := by
    have h := hr _ hp
    exact ⟨Nat.mul_pos (posR h) (posT h),
      (Nat.mul_le_mul h.2.1 h.2.2.2.1).trans (le_trans (le_of_eq (by ring)) x.z₂),h.2.2.2.2.2⟩
  obtain ⟨J,hJ,C,hC,_,hc,hs⟩ := r3_square_partition hw x.B 1 x.A x.Fs
    (x.Cs ×ˢ x.Ns) ξ (fun _ => 1) (fun _ _ => zero_le_one)
  have ht (i : Fin J) : C i ⊆ P := by
    intro p hp
    rw [← hC]
    exact mem_biUnion.mpr ⟨i,mem_univ _, hp⟩
  have hs' : x.square P ξ ≤ (J:ℝ)*∑ i, x.square (C i) ξ := hs
  have hh (i : Fin J) : x.square (C i) ξ ≤ x.logZ^2 * x.taggedCost :=
    split_bound (fun _ hp => hP _ (ht _ hp)) (hc i) (fun _ hh _ hp => hξ _ hh _ (ht _ hp))
  refine hs'.trans ((mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hh i)
    (Nat.cast_nonneg _)).trans ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc,←sq]
  have h := x.taggedCost_nn
  exact (mul_le_mul_of_nonneg_right (color_count (card_Z hr) hJ) (by positivity)).trans_eq
    (by unfold gross; ring)

end WangS1.Phase.Scene

end
end

section

noncomputable section
namespace WangS1.Phase.Scene
open Finset Goldbach.Dyadic2k.HighModulus

def slack (x : Scene) :=
  (10:ℝ)^8 * x.tau^8 * x.logZ^4

def mainTerm (x : Scene) :=
  (x.F:ℝ)*x.N^2*x.R^2*x.B*x.U

def rest (x : Scene) :=
  (1 + (x.A:ℝ)*x.F*x.B / (x.N^2*x.R^2))

def otherTerm (x : Scene) :=
  x.rest*x.M*Real.sqrt x.N*x.N*x.F*((x.R:ℝ)*x.T)^2*x.B*(x.B+x.U)

theorem log_one (x : Scene) : 1 ≤ x.logZ := le_add_of_nonneg_right (Real.log_natCast_nonneg _)

theorem bump_le (x : Scene) : x.bump ≤ 1024*x.rest := by
  unfold bump rest
  apply le_trans (b := 8*(1+128*((x.A:ℝ)*x.F*x.B/(x.N^2*x.R^2))))
  · exact le_of_eq (by ring)
  · linarith

theorem scale_le (x : Scene) :
    x.scale ≤ 6*x.logZ*x.tau*Real.sqrt x.N*x.M := by
  have hn := Real.log_natCast_nonneg x.Z
  have ht := x.tau_nn
  have hm := x.m0
  have hs : Real.sqrt (2*x.N) ≤ 2*Real.sqrt x.N := by
    rw [Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
      (Real.sqrt_nonneg _)
  unfold scale logZ
  calc
    _ ≤ 3*(1+Real.log x.Z)*x.tau * (2*Real.sqrt x.N)*x.M := by gcongr; linarith
    _ = _ := by ring

theorem weight_le (x : Scene) :
    x.weightBound ≤ 12*(x.B:ℝ)*(x.B+x.U)*x.tau^2 := by
  have hu : 0 ≤ x.U := le_trans zero_le_one x.u0
  have ht := x.tau_nn
  have hτ : x.tau ≤ x.tau^2 := by nlinarith [x.tau_one]
  calc
    _ ≤ 2*(x.B:ℝ)*(4*(x.B+x.U))*x.tau^2 + (2*(x.B:ℝ)*x.tau)^2 := by
      unfold weightBound
      gcongr
      linarith
    _ ≤ _ := by nlinarith [show 0 ≤ (x.B:ℝ)*x.U*x.tau^2 by positivity]

theorem mean_le (x : Scene) :
    x.mean ≤ 144*x.logZ*x.tau^5*x.M*Real.sqrt x.N*x.N*x.F*x.B*(x.B+x.U) := by
  have hu : 0 ≤ x.U := le_trans zero_le_one x.u0
  have ht := x.tau_nn
  have hl := x.logZ_nn
  have hm := x.m0
  have hw := x.weightBound_nn
  calc
    _ ≤ (6*x.logZ*x.tau*Real.sqrt x.N*x.M) * (2*x.N*x.tau) * (x.F*x.tau) *
        (12*(x.B:ℝ)*(x.B+x.U)*x.tau^2) := by
      unfold mean
      gcongr
      · exact x.scale_le
      · exact x.weight_le
    _ = _ := by ring

theorem diag_le (x : Scene) :
    2*x.tau^3*x.logZ^3 * (4*x.R*x.T*x.U*x.diag) ≤ x.slack*x.mainTerm := by
  have hu : 0 ≤ x.U := le_trans zero_le_one x.u0
  have ht := x.tau_nn
  have hl := x.logZ_nn
  have hw : (x.W:ℝ)*x.T ≤ 2*x.R := by exact_mod_cast x.inside
  calc
    _ = 64*x.tau^5*x.logZ^3 * ((x.F:ℝ)*x.N^2*x.R*(x.W*x.T)*x.B*x.U) := by
      unfold diag
      ring
    _ ≤ 50000000*x.tau^8*x.logZ^4 * ((x.F:ℝ)*x.N^2*x.R*(2*x.R)*x.B*x.U) := by
      gcongr
      all_goals first | exact x.tau_one | exact x.log_one | norm_num
    _ = _ := by unfold slack mainTerm; ring

theorem other_le (x : Scene) :
    2*x.tau^3*x.logZ^3 * ((4*(x.R:ℝ)*x.T)^2*(x.bump*x.mean)) ≤ x.slack*x.otherTerm := by
  have ht := x.tau_nn
  have hl := x.logZ_nn
  have hm := x.m0
  have hmean := x.mean_nn
  have hr : 0 ≤ x.rest := by unfold rest; positivity
  have hu : 0 ≤ x.U := le_trans zero_le_one x.u0
  calc
    _ ≤ 2*x.tau^3*x.logZ^3 * ((4*(x.R:ℝ)*x.T)^2 * (1024*x.rest*
      (144*x.logZ*x.tau^5*x.M*Real.sqrt x.N*x.N*x.F*x.B*(x.B+x.U)))) := by
        gcongr
        · exact x.bump_le
        · exact x.mean_le
    _ = 4718592*x.tau^8*x.logZ^4*x.otherTerm := by unfold otherTerm; ring
    _ ≤ _ := by
      have ho : 0 ≤ x.otherTerm := by unfold otherTerm; positivity
      unfold slack
      gcongr
      norm_num

theorem gross_le (x : Scene) : x.gross ≤ x.slack * (x.mainTerm + x.otherTerm) := by
  rw [gross, taggedCost, mul_add, mul_add]
  exact add_le_add x.diag_le x.other_le

theorem square_cost {H L N R T W e F B : ℕ} {U Y : ℝ} {P : Finset (ℕ × ℕ)}
    (hH : 64 ≤ H) (hL : 0 < L) (hLH : L ≤ H) (he : 0 < e) (heH : e ≤ H)
    (hN : 0 < N) (hNH : N ≤ H) (hR : 0 < R) (hRH : R ≤ H)
    (hT : 0 < T) (hW : 0 < W) (hF : F ≤ H) (hB : B ≤ H)
    (hU : 1 ≤ U) (hY : 0 ≤ Y) (hRT : R ≤ 4*W*T) (hTW : W*T ≤ 2*R)
    (hP : ∀ p ∈ P, R ≤ p.1 ∧ p.1 ≤ 2*R ∧ T ≤ p.2 ∧ p.2 ≤ 2*T ∧
      (L*e).Coprime p.1 ∧ p.1.Coprime p.2 ∧
      ∃ u : ℕ, 0 < u ∧ (u:ℝ) ≤ U ∧ u ∣ p.1 ∧ (p.1:ℝ) ≤ Y*u)
    (ξ : ℤ → ℕ × ℕ → ℂ)
    (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ p ∈ P, ‖ξ h p‖ ≤ 1) :
    r3SecondExponentialSquare B 1 ((L:ℤ)*e) (Icc 1 F)
      (Ico (N*W) (4*(N*W)+1) ×ˢ Ioc N (2*N)) P ξ (fun _ => 1) ≤
      squareCost H L N R T e F B U (Real.sqrt (2*R*Y)) := by
  have hT' : T ≤ 2*H := (Nat.le_mul_of_pos_left _ hW).trans (hTW.trans (Nat.mul_le_mul_left _ hRH))
  have hz (a : ℕ) (ha : a ≤ 127) : 16*H^a ≤ H^128 := by
    refine (Nat.mul_le_mul (show 16 ≤ H by omega) (Nat.pow_le_pow_right (by omega) ha)).trans_eq ?_
    exact (pow_succ' H 127).symm
  have h1 : 2*N*(2*R*(2*R)) ≤ H^128 := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hNH)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hRH) (Nat.mul_le_mul_left 2 hRH))
    exact h.trans ((show 2*H*(2*H*(2*H)) ≤ 16*H^3 by nlinarith only [Nat.zero_le (H^3)]).trans (hz _ (by decide)))
  have h2 : 4*R*T ≤ H^128 := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hRH) hT').trans ?_
    exact (show 4*H*(2*H) ≤ 16*H^2 by nlinarith).trans (hz _ (by decide))
  have h3 : 4*B*R*T ≤ H^128 := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hB) hRH) hT').trans ?_
    exact (show 4*H*H*(2*H) ≤ 16*H^3 by nlinarith only [Nat.zero_le (H^3)]).trans (hz _ (by decide))
  have h4 : L*e*F*(8*B*R*T) ≤ H^128 := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hLH heH) hF)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 8 hB) hRH) hT')).trans ?_
    exact (le_of_eq (by ring)).trans (hz 6 (by decide))
  let x : Scene := ⟨L*e,N,R,T,W,F,B,H^128,U,Real.sqrt (2*R*Y),Nat.mul_pos hL he,hN,hR,hT,hW,
    Real.sqrt_nonneg _,hU,hRT,hTW,h1,h2,h3,h4⟩
  have hp (p : ℕ × ℕ) (hp : p ∈ P) : x.supported p := by
    obtain ⟨hr,hr',ht,ht',ha,hc,u,hu,hu',hd,hy⟩ := hP p hp
    refine ⟨u,hu,hu',⟨hr,hr',ht,ht',ha,hc⟩,hd,?_⟩
    change (p.1:ℝ)*(2*R) ≤ Real.sqrt (2*R*Y)^2*u
    rw [Real.sq_sqrt (by positivity)]
    exact (mul_le_mul_of_nonneg_right hy (by positivity)).trans_eq (by ring)
  have hs := (square_le_gross hp hξ).trans x.gross_le
  simpa only [x,square,Fs,Cs,Ns,slack,tau,logZ,mainTerm,otherTerm,rest,squareCost,Nat.cast_mul] using hs

end WangS1.Phase.Scene

end
end
