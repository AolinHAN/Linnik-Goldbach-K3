import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Distribution.Moments
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Distribution.Shape
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Boxes.Statement

section

/-!
Exponents for the untagged, two-coordinate physical square. The
frequency parameter includes the auxiliary modulus in the rectangular
range. Past the transition the congruence is retained instead.
-/

noncomputable section
namespace WeakChenS1.Geo
open Goldbach.Dyadic2k.HighModulus WangS1

def freq (x : R6Axis565) (a : ℝ) := x.f + x.a - a + 3*r6ι

def costExp (x : R6Axis565) (w : ℝ) := 2*x.n+4*x.r-x.d-x.a-w

def modeExp (x : R6Axis565) (a t : ℝ) := r6η+a+x.r+t+10*r6ι

structure Profile (x : R6Axis565) (w t a : ℝ) : Prop where
  w₀ : 0 ≤ w
  t₀ : 0 ≤ t
  wt : w+t ≤ x.r+r6ι
  prod : x.r ≤ w+t+r6ι
  plan : ∃ p : Plan565 x.n, w ≤ p.w ∧ t ≤ p.t
  slot : (x.n < 448/1000 ∧ a = 0) ∨ (448/1000 ≤ x.n ∧ a = x.a)

structure Room (x : R6Axis565) (w t a : ℝ) : Prop where
  product : x.r+t ≤ 237/1000
  small : w ≤ 237/1000
  aux₀ : 0 ≤ a
  aux : a ≤ 4*r6η
  freq : Geo.freq x a ≤ 1/3
  band : x.b ≤ x.r+t
  second : (x.r+t)/2 + x.b + Geo.freq x a/2 + a/2 + x.d + x.a - a ≤ 248/1000
  diag : Geo.freq x a+x.b+x.r+t+2*x.n+w-a ≤ costExp x w - 1900*r6ι
  zero : Geo.freq x a+2*x.b+2*x.r+2*t+x.n-a ≤ costExp x w - 1/100
  scale : 1+r6η+a+Geo.freq x a+x.b ≤ 2*x.n+2*x.r+16*r6η
  height : Geo.freq x a+x.b+w+2*t ≤ 9/10
  cost : 1/2 ≤ costExp x w

variable {x : R6Axis565} {w t a : ℝ}

set_option maxHeartbeats 4000000 in
theorem Profile.room (h : Profile x w t a) : Room x w t a := by
  obtain ⟨hw,ht,hwt,hprod,⟨p,hWp,hTp⟩,hslot⟩ := h
  have hsum := p.split
  have hn := x.nr
  have hq := x.q1
  have hr := x.r1
  have hd := x.d1
  have hq₀ := x.q0
  have hr₀ := x.r0
  have hd₀ := x.d0
  have hhi := x.high
  rcases hn with ⟨hn₀,hn₁⟩
  rcases x.cut with ⟨hx,_,_,ha,hu⟩|⟨hx,_,_,ha,hu⟩
  · rw [hbSplit,ite_eq_left hx] at hq hr
    rw [span565,level565,hbSplit,ite_eq_left hx] at hsum
    rcases hslot with ⟨_,rfl⟩|⟨hbad,_⟩
    · rcases p.costs.2 with ⟨hp,hpw⟩|⟨hp,hp',hpw,hpw'⟩|⟨hp,hpw⟩
      · rw [span565,level565,hbSplit,ite_eq_left hx] at hpw
        constructor <;> simp only [freq,costExp,R6Axis565.f,R6Axis565.b,r6η,r6ι] at * <;> linarith
      · constructor <;> simp only [freq,costExp,R6Axis565.f,R6Axis565.b,r6η,r6ι] at * <;> linarith
      · linarith
    · linarith
  · rw [hbSplit,ite_eq_right (not_lt.mpr hx)] at hq hr
    rw [span565,level565,hbSplit,ite_eq_right (not_lt.mpr hx)] at hsum
    rcases p.costs.2 with ⟨hp,hpw⟩|⟨hp,hp',hpw,hpw'⟩|⟨hp,hpw⟩
    · linarith
    · rcases hslot with ⟨_,rfl⟩|⟨hbad,_⟩
      · constructor <;> simp only [freq,costExp,R6Axis565.f,R6Axis565.b,r6η,r6ι] at * <;> linarith
      · linarith
    · rcases hslot with ⟨hbad,_⟩|⟨_,rfl⟩
      · linarith
      · constructor <;> simp only [freq,costExp,R6Axis565.f,R6Axis565.b,r6η,r6ι] at * <;> linarith

end WeakChenS1.Geo
end

/-!
Numerical ranges needed for completing a dyadic box. All scale
comparisons use the positive real power convention of the R6 estimates.
-/

noncomputable section
namespace WeakChenS1.Geo
open Finset Filter Goldbach.Dyadic2k.HighModulus

structure Sizes (H N R W T e F B : ℕ) (x : R6Axis565) (w t a : ℝ)
    : Prop extends Profile x w t a where
  n : (H:ℝ)^x.n = N
  r : (H:ℝ)^x.r = R
  w : (H:ℝ)^w = W
  t : (H:ℝ)^t = T
  el : (H:ℝ)^a ≤ e
  e' : R6Up H e (a+2*r6ι)
  F : R6Up H F (freq x a)
  B : R6Up H B x.b

structure RangeAt (H N R W T e F B C : ℕ) : Prop where
  emax : (e:ℝ) ≤ (H:ℝ)^(1/100000:ℝ)
  level : (((4*R^2)*(e*(4*T^2)):ℕ):ℝ) ≤ (H:ℝ)^(49/100:ℝ)
  height : 4*F*B*(4*W)*(4*T^2) ≤ H
  M : r6DispM N e C T ((H:ℝ)^r6η) ≤ H
  cmax : C ≤ H^3
  scale : 2048 * (H:ℝ) * (H:ℝ)^r6η * e * F * B * (4*W) /
       (N*C*(R:ℝ)^2) ≤ (H:ℝ)^(1/10000:ℝ)
  dual : 2 * (H:ℝ)^r6η ≤ (H:ℝ)^(1/100000:ℝ)

variable {H N R W T e F B C : ℕ} {x : R6Axis565} {w t a : ℝ} [hh : R6Large H]

theorem Sizes.center (h : Sizes H N R W T e F B x w t a)
    (hc : C ∈ r5Centers (N*W)) :
    0 < C ∧ (H:ℝ)^(x.n+w-r6ι) ≤ C ∧ R6Up H C (x.n+w+r6ι) := by
  have h₀ : (H:ℝ)^(x.n+w) = ↑(N*W:ℕ) := by rw [Real.rpow_add r6_pos,h.n,h.w,Nat.cast_mul]
  have hl : 20 ≤ N*W := by
    exact Nat.cast_le (α := ℝ) |>.mp (by
      rw [← h₀]
      norm_num
      exact ((by norm_num : (20:ℝ) ≤ 64).trans hh.small).trans
        (r6_mono (by unfold r6ι; linarith [h.w₀,x.nr.1])))
  obtain ⟨hc₀,hc₁,hc₂⟩ := r5_centers_range hl hc
  refine ⟨hc₀,?_,Nat.cast_nonneg _,?_⟩
  · rw [Real.rpow_sub r6_pos,h₀,div_le_iff₀ (Real.rpow_pos_of_pos r6_pos _)]
    have hb : N*W ≤ C*64 := by omega
    exact (Nat.cast_le (α := ℝ) |>.mpr hb).trans (by push_cast; gcongr; exact hh.small)
  · rw [Real.rpow_add r6_pos,h₀]
    have hb : C ≤ N*W*64 := by omega
    exact (Nat.cast_le (α := ℝ) |>.mpr hb).trans (by rw [Nat.cast_mul,Nat.cast_ofNat];gcongr;exact hh.small)

theorem Sizes.mode (h : Sizes H N R W T e F B x w t a)
    (hc : C ∈ r5Centers (N*W)) :
    R6Up H (r6DispM N e C T ((H:ℝ)^r6η)) (modeExp x a t) := by
  have c := (h.center hc).2.2
  have s := (r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).times ((r6_from_eq h.t).power 2)
  have d := (r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times c
  have hv := (r6_exact H r6η).times ((h.e'.times (s.times d)).over h.n.le)
  unfold r6DispM r6DispY
  push_cast
  apply (hv.of_le (Nat.cast_nonneg _) (Nat.floor_le hv.nn)).raise
  unfold modeExp
  push_cast
  linarith only [h.wt,r6_ιpos]

theorem Sizes.height (h : Sizes H N R W T e F B x w t a) :
    4*F*B*(4*W)*(4*T^2) ≤ H := by
  have q := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  have hv := (((q.times h.F).times h.B).times (q.times (r6_from_eq h.w))).times
      (q.times ((r6_from_eq h.t).power 2))
  have h₁ := (hv.raise (b := 1) (by push_cast; unfold r6ι; linarith [h.toProfile.room.height])).le
  rw [Real.rpow_one] at h₁
  exact_mod_cast h₁

theorem Sizes.ranges (h : Sizes H N R W T e F B x w t a)
    (hc : C ∈ r5Centers (N*W)) : RangeAt H N R W T e F B C := by
  have hr := h.toProfile.room
  obtain ⟨_,hcl,hcu⟩ := h.center hc
  have q := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  refine ⟨(h.e'.raise (by have := hr.aux; unfold r6ι r6η at *; linarith)).le,?_,
      h.height,?_,?_,?_,?_⟩
  · push_cast
    have hv := (q.times ((r6_from_eq h.r).power 2)).times
      (h.e'.times (q.times ((r6_from_eq h.t).power 2)))
    exact (hv.raise (by push_cast;have := hr.aux;unfold r6ι r6η at *;linarith [hr.product])).le
  · have hv := (h.mode hc).raise (b := 1) (by
      have := hr.aux; unfold modeExp r6ι r6η at *; linarith [hr.product])
    exact Nat.cast_le (α := ℝ) |>.mp (by simpa using hv.le)
  · have hv := hcu.raise (b := 3) (by unfold r6ι;linarith [hr.small,x.nr.2])
    exact_mod_cast (show (C:ℝ) ≤ (H:ℝ)^3 by simpa using hv.le)
  · have hn : R6Up H H 1 := by simpa using r6_exact H 1
    have hs := (r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 64) (by norm_num)).times
      (r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 32) (by norm_num))
    rw [show (64:ℝ)*32 = 2048 by norm_num] at hs
    have hden := r6_lower_mul (r6_lower_mul h.n.le hcl) (r6_lower_mul h.r.le h.r.le)
    rw [← sq] at hden
    have hv := ((((((hs.times hn).times (r6_exact H r6η)).times h.e').times h.F).times h.B).times
      (q.times (r6_from_eq h.w))).over hden
    exact (hv.raise (by have := hr.scale; unfold r6η r6ι at *; linarith)).le
  · have hs := (r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times (r6_exact H r6η)
    exact (hs.raise (by norm_num [r6η,r6ι])).le

end WeakChenS1.Geo
end

/-!
The level, height, and two test-function scales of a completed box.
The constants are chosen independently of the row and the frequency block.
-/

noncomputable section
namespace WeakChenS1.Geo
open Finset Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal

variable {H L N R W T e F B C ρ σ z : ℕ} {U V : ℝ} {τ : ℤ}

theorem RangeAt.level_le (h : RangeAt H N R W T e F B C)
    (hρ : ρ ≤ 4*R^2) (hσ : σ ≤ 4*T^2) (hz : z ≤ e) :
    ((ρ*(z*σ):ℕ):ℝ) ≤ (H:ℝ)^(49/100:ℝ) :=
  le_trans (Nat.cast_le.mpr (Nat.mul_le_mul hρ (Nat.mul_le_mul hz hσ))) h.level

theorem RangeAt.dual_le (h : RangeAt H N R W T e F B C)
    (he : 0 < e) (hc : 0 < C) (hN : 0 < N) (hσ : 0 < σ) (hz : 0 < z)
    (hτ : τ = 1 ∨ τ = -1) (hu : 0 ≤ U) (hu' : U ≤ r6DispY N e C ((H:ℝ)^r6η) σ) :
    |dualScale τ e (z*σ) ((C:ℝ)/z) N U| ≤ (H:ℝ)^(1/100000:ℝ) := by
  have ht : |(τ:ℝ)| = 1 := by rcases hτ with rfl|rfl <;> norm_num
  unfold dualScale
  rw [abs_div,abs_mul,abs_mul,ht,one_mul,abs_of_nonneg hu,
    abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (by positivity)]
  refine le_trans ?_ h.dual
  unfold r6DispY at hu'
  push_cast at hu' ⊢
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu' (Nat.cast_nonneg N))
    (by positivity)).trans_eq ?_
  field_simp

theorem RangeAt.x_le (h : RangeAt H N R W T e F B C)
    (hL : L ≤ H) (hc : 0 < C) (hN : 0 < N) (hR : 0 < R)
    (hρ : R^2 ≤ ρ) (hσ : 0 < σ) (hz : 0 < z)
    (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hu' : U ≤ r6DispY N e C ((H:ℝ)^r6η) σ)
    (hv' : V ≤ ((4*F*B*(4*W)*σ:ℕ):ℝ)) :
    xScale ρ (z*σ) 0 ((C:ℝ)/z) U ((L:ℝ)*V) ≤ (H:ℝ)^(1/20000:ℝ) := by
  have hρ₁ : 0 < ρ := (pow_pos hR _).trans_le hρ
  apply le_of_sq_le_sq _ (by positivity)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    show (1/20000:ℝ) * ((2:ℕ):ℝ) = 1/10000 by norm_num]
  refine le_trans ?_ h.scale
  unfold xScale
  rw [pow_zero,one_mul,div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  have hπ : (4*Real.pi)^2 ≤ (256:ℝ) :=
    (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left Real.pi_lt_four.le (by norm_num : (0:ℝ) ≤ 4)) 2).trans
      (by norm_num)
  have hnum := mul_le_mul hπ
    (mul_le_mul hu' (mul_le_mul (Nat.cast_le (α := ℝ) |>.mpr hL) hv' hv (by positivity))
      (by positivity) (by unfold r6DispY;positivity)) (by positivity) (by norm_num)
  refine (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans ?_
  unfold r6DispY
  push_cast
  rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    _ = 2048 * (H:ℝ) * (H:ℝ)^r6η * e * F * B * (4*W) /
       (N*C*(ρ:ℝ)) := by field_simp; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hρ) (by positivity)

end WeakChenS1.Geo
end

/-!
Row-wise removal of the coprimality mask and reassembly of the rectangular
frequency blocks. The dyadic identities and mask removal follow Part015
of Dyadic2kLitHighModulusGhClosure (Apache-2.0).
-/

noncomputable section
namespace WeakChenS1.Geo
open Finset Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal

structure Rows (L R T e : ℕ) (P : Finset (ℕ × ℕ)) : Prop where
  coords : ∀ r ∈ P, r.1 ∈ Icc R (2*R) ∧ r.2 ∈ Icc T (2*T)
  arith : ∀ r ∈ P, Odd r.1 ∧ Odd r.2 ∧ r.1.Coprime e ∧ r.2.Coprime e ∧
    L.Coprime r.1 ∧ L.Coprime r.2 ∧ r.1.Coprime r.2

structure Row (L R T e ρ σ : ℕ) : Prop where
  rho : ρ ∈ Icc (R^2) (4*R^2)
  sigma : σ ∈ Icc T (4*T^2)
  rhoOdd : Odd ρ
  sigmaOdd : Odd σ
  prime : ρ.Coprime (e*σ)
  target : L.Coprime (ρ*σ)

structure Window (H L N R W T e F B C : ℕ) : Prop extends RangeAt H N R W T e F B C where
  complete : CompleteAt H
  delta : 0 < (H:ℝ)^r6η
  low : H ≤ 2*L
  high : L ≤ H
  npos : 0 < N
  rpos : 0 < R
  tpos : 0 < T
  cpos : 0 < C
  odd : Odd e
  aux : e = 1 ∨ e.Prime
  size : R ≤ 4*W*T

variable {H L N R W T e F B C ρ σ k : ℕ} {s τ : ℤ} {A : Finset ℕ}
  {P : Finset (ℕ × ℕ)} {U V : ℝ}

theorem Rows.restrict {P' : Finset (ℕ × ℕ)} (h : Rows L R T e P) (hp : P' ⊆ P) :
    Rows L R T e P' :=
  ⟨fun r hr => h.coords r (hp hr),fun r hr => h.arith r (hp hr)⟩

theorem Window.row (h : Window H L N R W T e F B C) (hp : Rows L R T e P)
    (hx : ∀ r ∈ P, ∀ r' ∈ P, (r.1*r'.1).Coprime (r.2*r'.2))
    (ha : A ⊆ Icc 1 F) {p : ℕ × ℕ} (hr₀ : p ∈ r3Rows (r3J B A P s)) :
    Row L R T e p.1 p.2 := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hr₀
  obtain ⟨_,_,h₁,h₂,hc⟩ := r3_support h.rpos h.tpos h.size B A P s ha hp.coords hx j hj
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
  obtain ⟨r, hr, hir⟩ := mem_biUnion.mp hi
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hir
  obtain ⟨q, _, rfl⟩ := mem_image.mp hu
  obtain ⟨_,hr₁,hr₂⟩ := mem_r3PhysicalModulusRows.mp hr
  obtain ⟨ho₁,ho₂,he₁,_,hl₁,hl₂,_⟩ := hp.arith _ hr₁
  obtain ⟨ho₁',ho₂',he₁',_,hl₁',hl₂',_⟩ := hp.arith _ hr₂
  have hd : r.r₂.lcm r.r₂' ∣ r.r₂ * r.r₂' := Nat.lcm_dvd
    (dvd_mul_right _ _) (dvd_mul_left _ _)
  exact ⟨h₁,h₂,ho₁.mul ho₁',(ho₂.mul ho₂').of_dvd_nat hd,(he₁.mul_left he₁').mul_right hc,
    (hl₁.mul_right hl₁').mul_right ((hl₂.mul_right hl₂').coprime_dvd_right hd)⟩

def geoFactor (H C : ℕ) : ℝ := (H:ℝ)^(-(249/1000:ℝ)) * C

def modeCap (H N e C T : ℕ) := r6DispM N e C T ((H:ℝ)^r6η)

def rowCost (H N R T e C : ℕ) (Z Y : ℝ) :=
  geoFactor H C * (4*(R:ℝ)*T*Z + Real.sqrt (modeCap H N e C T) * Real.sqrt Y)

theorem rowCost_nn (H N R T e C : ℕ) {Z : ℝ} (hz : 0 ≤ Z) (Y : ℝ) :
    0 ≤ rowCost H N R T e C Z Y := by unfold rowCost geoFactor; positivity

theorem unmask {S D : Finset ℕ} {a b : ℕ → ℂ} {Z : ℝ} (he : e = 1 ∨ e.Prime)
    (hz : 0 ≤ Z) (h : ∀ z : ℕ, z = 1 ∨ z = e →
      Real.sqrt ρ * ‖r6CompleteBox L ρ σ e N C z s τ S D a b‖ ≤ Z) :
    Real.sqrt ρ * ‖r3GeoBox ρ σ s τ L (r5CSlot C e) S D (r5GeoTest e σ C N τ) a b‖ ≤ 2*Z := by
  have h₁ := h 1 (Or.inl rfl)
  rw [r6_complete_one] at h₁
  rcases he with rfl|hp
  · have hu : r5CSlot C 1 = Icc C (2*C) := by simp [r5CSlot]
    rw [hu]
    exact h₁.trans (by linarith)
  · rw [r5CSlot,r5GeoTest,r3_box_prime_physical hp]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.sqrt_nonneg _)).trans ?_
    rw [mul_add,two_mul Z]
    exact add_le_add h₁ (h e (Or.inr rfl))

theorem Window.box [NeZero e] (h : Window H L N R W T e F B C)
    (hr : Row L R T e ρ σ) (hs : s = 1 ∨ s = -1) (ht : τ = 1 ∨ τ = -1)
    (S D : Finset ℕ) (hS : freqBox S U) (hD : freqBox D V)
    (hm : ∀ m ∈ S, m ≤ ⌊r6DispY N e C ((H:ℝ)^r6η) σ⌋₊)
    (hn : ∀ n ∈ D, n ≤ 4*F*B*(4*W)*σ)
    (b : ℕ → ℂ) {Z : ℝ} (hz : 0 ≤ Z) (hb : ∀ n ∈ D, ‖b n‖ ≤ Z) :
    Real.sqrt ρ * ‖r3GeoBox ρ σ s τ L (r5CSlot C e) S D (r5GeoTest e σ C N τ)
      (r3DispLeft e σ τ) b‖ ≤ 2 * rowCost H N R T e C Z (coeffSq D b) := by
  have hcost := rowCost_nn H N R T e C hz (coeffSq D b)
  rcases S.eq_empty_or_nonempty with rfl|⟨m,hmm⟩
  · simpa only [r3GeoBox,sum_empty,norm_zero,mul_zero] using
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hcost)
  rcases D.eq_empty_or_nonempty with rfl|⟨n,hnn⟩
  · simpa only [r3GeoBox,sum_empty,sum_const_zero,norm_zero,mul_zero] using
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hcost)
  have hu := (hS.2 m hmm).1.le
  have hv := (hD.2 n hnn).1.le.trans (Nat.cast_le.mpr (hn _ hnn))
  have hu₀ : 0 ≤ U := le_trans (by norm_num) hS.1
  have hv₀ : 0 ≤ V := le_trans (by norm_num) hD.1
  have hH := (mem_Icc.mp hr.sigma).2
  have hm₁ := hm m hmm
  have hum : U ≤ modeCap H N e C T := hu.trans (Nat.cast_le.mpr (hm₁.trans
    (Nat.floor_mono (r6_Y_mono N e C h.delta hH))))
  have hu' := hu.trans ((Nat.cast_le.mpr hm₁).trans (Nat.floor_le (by unfold r6DispY;positivity)))
  have hs' : |s| = 1 := by rcases hs with rfl|rfl <;> simp
  have ht' : |τ| = 1 := by rcases ht with rfl|rfl <;> simp
  apply unmask h.aux hcost
  intro z hzcase
  have hz₀ : 0 < z := by rcases hzcase with rfl|rfl;exact one_pos;exact h.odd.pos
  have hze : z ≤ e := by rcases hzcase with rfl|rfl;exact h.odd.pos;exact le_rfl
  have hcop : ρ.Coprime (z*σ) := by
    rcases hzcase with rfl|rfl
    · simpa using (Nat.coprime_mul_iff_right.mp hr.prime).2
    · exact hr.prime
  have hσ := hr.sigmaOdd.pos
  refine (h.complete L ρ σ e N C z s τ U V h.low h.high hr.rhoOdd hr.sigmaOdd h.odd hcop
    hr.target hzcase h.emax (h.level_le (mem_Icc.mp hr.rho).2 hH hze)
    h.npos h.cpos h.cmax hs' ht' (hum.trans (Nat.cast_le.mpr h.M))
    (hv.trans (Nat.cast_le.mpr ((Nat.mul_le_mul_left _ hH).trans h.height)))
    (h.x_le h.high h.cpos h.npos h.rpos (mem_Icc.mp hr.rho).1 hσ hz₀ hu₀ hv₀ hu' hv)
    (h.dual_le h.odd.pos h.cpos h.npos hσ hz₀ ht hu₀ hu') S D hS hD
    (r3DispLeft e σ τ) b Z hz (fun m _ => (r3_left_norm e σ τ m).le) hb).trans ?_
  have hq : Real.sqrt ((ρ*σ:ℕ):ℝ) ≤ 4*R*T := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have hi := Nat.cast_le (α := ℝ) |>.mpr (Nat.mul_le_mul (mem_Icc.mp hr.rho).2 hH)
    push_cast at hi
    push_cast
    exact hi.trans_eq (by ring)
  unfold rowCost geoFactor
  gcongr

end WeakChenS1.Geo
end

/-!
Reassembling the mixed sup and ℓ² bounds. This proof adapts
r3_truncated_le from Dyadic2kLitHighModulusGhClosure.Part015 to
the moving target L (Goldbach-Proofs, Apache-2.0).
-/

noncomputable section
namespace WeakChenS1.Geo
open Finset Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal

variable {H L N R W T e F B C ρ σ k : ℕ} {s τ : ℤ} {A : Finset ℕ}
  {P : Finset (ℕ × ℕ)}

theorem Window.dyads [NeZero e] (h : Window H L N R W T e F B C) (hk : H = 2^k)
    (hr : Row L R T e ρ σ) (hs : s = 1 ∨ s = -1) (ht : τ = 1 ∨ τ = -1)
    (D : Finset ℕ) (hn : ∀ n ∈ D, 0 < n ∧ n ≤ 4*F*B*(4*W)*σ)
    (b : ℕ → ℂ) {Z : ℝ} (hz : 0 ≤ Z) (hb : ∀ n ∈ D, ‖b n‖ ≤ Z) :
    let S := Icc 1 ⌊r6DispY N e C ((H:ℝ)^r6η) σ⌋₊
    Real.sqrt ρ * ‖r3GeoBox ρ σ s τ L (r5CSlot C e) S D (r5GeoTest e σ C N τ)
      (r3DispLeft e σ τ) b‖ ≤
      ((k:ℝ)+1)^2 * (2 * rowCost H N R T e C Z (coeffSq D b)) := by
  intro S
  have hm (m : ℕ) (h₁ : m ∈ S) : m ≤ 2^k :=
    (mem_Icc.mp h₁).2.trans ((Nat.floor_mono (r6_Y_mono N e C h.delta
      (mem_Icc.mp hr.sigma).2)).trans (h.M.trans_eq hk))
  have hv (n : ℕ) (h₁ : n ∈ D) : n ≤ 2^k :=
    (hn n h₁).2.trans ((Nat.mul_le_mul_left _ (mem_Icc.mp hr.sigma).2).trans (h.height.trans_eq hk))
  rw [r3_geo_dyads ρ σ s τ L _ S D _ _ _ hm hv]
  let X := 2 * rowCost H N R T e C Z (coeffSq D b)
  calc
    _ ≤ ∑ _u ∈ range (k+1), ∑ _v ∈ range (k+1), X := by
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.sqrt_nonneg _)).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun u _ => ?_
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.sqrt_nonneg _)).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun v _ => ?_
      have hs' := r3_bucket_box (S := S) (fun _ h' => (mem_Icc.mp h').1) u
      have hd' := r3_bucket_box (S := D) (fun m h' => (hn m h').1) v
      refine (h.box hr hs ht _ _ hs' hd' (fun _ h' => (mem_Icc.mp (mem_filter.mp h').1).2)
        (fun m h' => (hn m (mem_filter.mp h').1).2) b hz (fun m h' => hb m (mem_filter.mp h').1)).trans ?_
      have hx : coeffSq (r3Bucket D v) b ≤ coeffSq D b :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      unfold X rowCost geoFactor
      gcongr
    _ = _ := by simp only [sum_const,nsmul_eq_mul,card_range,X,Nat.cast_add,Nat.cast_one];ring

def rowFactor (H N e C k : ℕ) : ℝ :=
  ((N:ℝ)/e) * (4*((k:ℝ)+1)^2 * geoFactor H C)

def truncCost (H N R W T e F B C k : ℕ) : ℝ :=
  rowFactor H N e C k *
    (4*(R:ℝ)*T * WangS1.peakCost B F R T (4*W) +
      Real.sqrt (modeCap H N e C T) * (4*(R:ℝ)*T * Real.sqrt (r3Energy B F R T (4*W))))

theorem norm_factor (e N ρ : ℕ) :
    ‖r3Norm e ρ N‖ = ((N:ℝ)/e) * Real.sqrt ρ := by
  simp only [r3Norm,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_natCast,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  ring

set_option maxHeartbeats 1200000 in
theorem Window.truncated [NeZero e] (h : Window H L N R W T e F B C) (hk : H = 2^k)
    (hs : s = 1 ∨ s = -1) (hp : Rows L R T e P)
    (hx : ∀ r ∈ P, ∀ r' ∈ P, (r.1*r'.1).Coprime (r.2*r'.2))
    (ha : A ⊆ Icc 1 F) (ξ : ℤ → ℕ × ℕ → ℂ)
    (hξ : ∀ j ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ j r‖ ≤ 1) :
    ‖r3Truncated e (L:ℤ) s (r5CSlot C e) (fun c => r5CW ((c:ℝ)/C))
      r5DispersionSchwartzTest N B A P ξ (r6DispY N e C ((H:ℝ)^r6η))‖ ≤
        truncCost H N R W T e F B C k := by
  let J := r3J B A P s
  let β := r3β B A P s ξ
  let Y := r6DispY N e C ((H:ℝ)^r6η)
  have hs₀ : s ≠ 0 := by rcases hs with rfl|rfl <;> decide
  obtain ⟨peak,hpeak,hbound,hpay⟩ := WangS1.peak h.rpos h.tpos h.size B A P hs₀ ha hp.coords hx ξ hξ
  have hsup := r3_support h.rpos h.tpos h.size B A P s ha hp.coords hx
  have hc : (r3Rows J).card ≤ (4*R*T)^2 := by
    apply r3_card_rows
    intro p hr
    have hd := h.row hp hx ha hr
    exact ⟨mem_Icc.mpr ⟨(pow_pos h.rpos 2).trans_le (mem_Icc.mp hd.rho).1,
      (mem_Icc.mp hd.rho).2⟩,mem_Icc.mpr
      ⟨h.tpos.trans_le (mem_Icc.mp hd.sigma).1,(mem_Icc.mp hd.sigma).2⟩⟩
  have hcs := r3_row_CS J β hc (r3_energy h.rpos h.tpos h.size B A P hs₀ ha hp.coords hx ξ hξ)
  have hu (c : ℕ) (hc : c ∈ r5CSlot C e) : 0 < c :=
    h.cpos.trans_le (mem_Icc.mp (mem_filter.mp hc).1).1
  rw [r3Truncated,r3_row_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ r3Rows J, rowFactor H N e C k *
        (4*(R:ℝ)*T * peak p + Real.sqrt (modeCap H N e C T) *
          Real.sqrt (coeffSq (r3Heights J p) (r3DispRight β p))) := by
      refine sum_le_sum fun p hr => ?_
      have hd := h.row hp hx ha hr
      let D := r3Heights J p
      let S := Icc 1 ⌊Y p.2⌋₊
      let b := r3DispRight β p
      let X (t : ℤ) := r3GeoBox p.1 p.2 s t L (r5CSlot C e) S D
        (r5GeoTest e p.2 C N t) (r3DispLeft e p.2 t) b
      have hn (n : ℕ) (hv : n ∈ D) : 0 < n ∧ n ≤ 4*F*B*(4*W)*p.2 := by
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
        obtain ⟨hj,eq⟩ := mem_filter.mp hj
        have hi := hsup j hj
        exact ⟨hi.1,hi.2.1.trans_eq (by rw [eq])⟩
      have hbox (t : ℤ) (ht : t = 1 ∨ t = -1) :
          Real.sqrt p.1 * ‖X t‖ ≤ ((k:ℝ)+1)^2 *
            (2*rowCost H N R T e C (peak p) (coeffSq D b)) :=
        h.dyads hk hd hs ht D hn b (hpeak _ hr) (hbound _ hr)
      rw [r3_truncated_row hd.rhoOdd.pos hd.sigmaOdd.pos s L (r5CSlot C e) D hu
        (fun c => r5CW ((c:ℝ)/C)) r5DispersionSchwartzTest N Y β,norm_mul,norm_factor,mul_assoc]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (norm_add_le (X 1) (X (-1))) (Real.sqrt_nonneg _)) (by positivity)).trans ?_
      rw [mul_add]
      refine (mul_le_mul_of_nonneg_left (add_le_add (hbox 1 (Or.inl rfl))
        (hbox (-1) (Or.inr rfl))) (by positivity)).trans_eq ?_
      unfold rowFactor rowCost D b
      ring
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum]
      push_cast at hcs
      unfold truncCost
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hpay (by positivity))
        (mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)))
        (by unfold rowFactor geoFactor; positivity)

end WeakChenS1.Geo
end

/-!
The Poisson diagonal, zero frequency, rapidly decaying tail, and
nonzero modes for a single smoothed center. This is the decomposition
of Part015.r3_full_square_le and Part019.r6_geo_reduced, with arbitrary
even target and two separate lengths (Goldbach-Proofs, Apache-2.0).
-/

noncomputable section
namespace WeakChenS1.Geo
open Finset Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap

structure Caps (H R T e F B : ℕ) : Prop where
  large : 64 ≤ H
  r : R ≤ H
  t : T ≤ H
  e : e ≤ H^2
  f : F ≤ H
  b : B ≤ H

def zeroCost (L N R W T e F B : ℕ) : ℝ :=
  64 * (F:ℝ) * B^2 * R^2 * T^2 *
    ((2 * (N*‖𝓕 (r5DispersionSchwartzTest : ℝ → ℂ) 0‖) / e) *
      r3Tau (L * r3Height B F R T (4*W)))

def offCost (H L N R W T e F B C k : ℕ) : ℝ :=
  zeroCost L N R W T e F B + (1/(H:ℝ)^2 + truncCost H N R W T e F B C k)

def diagCost (N R T e F B C : ℕ) : ℝ :=
  8 * (F:ℝ) * B * R * T * (r3Tau (B*(2*R)*(2*T)):ℝ)^2 *
    (((2*C+1) * ((3*N)/e + 1) : ℕ) : ℝ)

def centerCost (H L N R W T e F B C k : ℕ) : ℝ :=
  diagCost N R T e F B C + 2*offCost H L N R W T e F B C k

variable {H L N R W T e F B C k j : ℕ} {P : Finset (ℕ × ℕ)}

theorem Window.tail [NeZero e] (h : Window H L N R W T e F B C)
    (cap : Caps H R T e F B)
    (ht : R6Rapid H j ((H:ℝ)^r6η) (1/(H:ℝ)^2))
    (hp : Rows L R T e P)
    (hx : ∀ r ∈ P, ∀ r' ∈ P, (r.1*r'.1).Coprime (r.2*r'.2))
    (ξ : ℤ → ℕ × ℕ → ℂ) (hξ : ∀ i ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ i r‖ ≤ 1)
    {s : ℤ} (hs : s = 1 ∨ s = -1) :
    let I := r5CSlot C e
    let a := fun c : ℕ => r5CW ((c:ℝ)/C)
    let G := r5DispersionSchwartzTest
    ‖r3Combined e L s I a G N B (Icc 1 F) P ξ r3Nonzero -
      r3Truncated e L s I a G N B (Icc 1 F) P ξ (r6DispY N e C ((H:ℝ)^r6η))‖ ≤
        1/(H:ℝ)^2 := by
  intro I a G
  have ha (c : ℕ) (_ : c ∈ I) : |a c| ≤ 1 :=
    (abs_of_nonneg (r5_CW_unit _).1).le.trans (r5_CW_unit _).2
  have hw := r6_second_poly cap.large cap.r cap.t cap.f cap.b h.cmax e
  obtain ⟨hx',hl⟩ := r6_second_lengths cap.large h.npos cap.t cap.e h.cmax
  let X := 4*T^2*(2*C)
  have hf := ht (64*(F:ℝ)*B^2*R^2*T^2*I.card) X (((e*X:ℕ):ℝ)/N)
    (by positivity) (by exact_mod_cast hw) (Nat.cast_nonneg _) (by exact_mod_cast hx')
    (by positivity) hl
  refine (r3_total_tail h.rpos h.tpos h.size h.cpos L hs I (filter_subset _ _) a zero_le_one
    ha G (by exact_mod_cast h.npos : (0:ℝ) < N) B (Icc 1 F) P (Subset.refl _)
    hp.coords hx ξ hξ j h.delta (r6DispY N e C ((H:ℝ)^r6η)) (fun _ _ => le_rfl)).trans ?_
  rw [one_mul,← mul_assoc]
  exact hf

theorem Window.off [NeZero e] (h : Window H L N R W T e F B C) (hk : H = 2^k)
    (cap : Caps H R T e F B)
    (ht : R6Rapid H j ((H:ℝ)^r6η) (1/(H:ℝ)^2))
    (hp : Rows L R T e P)
    (hx : ∀ r ∈ P, ∀ r' ∈ P, (r.1*r'.1).Coprime (r.2*r'.2))
    (ξ : ℤ → ℕ × ℕ → ℂ) (hξ : ∀ i ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ i r‖ ≤ 1)
    {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ‖r3Off B ((L:ℤ)*e) (Icc 1 F) (r3Congruent e (r5CSlot C e) (r5MS N)) P ξ
      (fun v => r5CW ((v.1:ℝ)/C)*r5Weight N v.2) s‖ ≤ offCost H L N R W T e F B C k := by
  let I := r5CSlot C e
  let a := fun c : ℕ => r5CW ((c:ℝ)/C)
  let G := r5DispersionSchwartzTest
  have ha (c : ℕ) (_ : c ∈ I) : |a c| ≤ 1 :=
    (abs_of_nonneg (r5_CW_unit _).1).le.trans (r5_CW_unit _).2
  have hN : (0:ℝ) < N := by exact_mod_cast h.npos
  have hL : (L:ℤ) ≠ 0 := by
    have : 0 < L := by have := h.low;have := cap.large;omega
    exact_mod_cast this.ne'
  rw [r3_off_split (L:ℤ) s I (r5MS N) a (r5Weight N) G hN
    (fun _ hc => ⟨h.cpos.trans_le (mem_Icc.mp (mem_filter.mp hc).1).1,(mem_filter.mp hc).2⟩)
    (r5_sample_support h.npos) (fun _ _ => rfl) B (Icc 1 F) P ξ
    (fun r hr => ⟨h.tpos.trans_le (mem_Icc.mp (hp.coords r hr).2).1,
      (hp.arith r hr).2.2.2.1.symm⟩)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [zeroCost,one_mul,Int.natAbs_natCast] using
      r3_zero_total h.rpos h.tpos h.size h.cpos hL hs I (filter_subset _ _) a zero_le_one
        ha G hN B (Icc 1 F) P (Subset.refl _) hp.coords hx ξ hξ
  · exact (norm_le_norm_sub_add _ _).trans (add_le_add (h.tail cap ht hp hx ξ hξ hs)
      (h.truncated hk hs hp hx (Subset.refl _) ξ hξ))

theorem Window.smooth (h : Window H L N R W T e F B C) (hk : H = 2^k)
    (cap : Caps H R T e F B)
    (ht : R6Rapid H j ((H:ℝ)^r6η) (1/(H:ℝ)^2))
    (hp : Rows L R T e P)
    (hx : ∀ r ∈ P, ∀ r' ∈ P, (r.1*r'.1).Coprime (r.2*r'.2))
    (ξ : ℤ → ℕ × ℕ → ℂ) (hξ : ∀ i ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ i r‖ ≤ 1) :
    r5SmoothSquare L N e F B C P ξ ≤ centerCost H L N R W T e F B C k := by
  let : NeZero e := ⟨h.odd.pos.ne'⟩
  let V := r3Congruent e (r5CSlot C e) (r5MS N)
  let Ψ := fun v : ℕ × ℕ => r5CW ((v.1:ℝ)/C)*r5Weight N v.2
  have hv (v : ℕ × ℕ) (hv : v ∈ V) :
      v.1 ≤ 2*C ∧ v.2 ≤ 3*N ∧ v.2 ≡ v.1 [MOD e] := by
    obtain ⟨u,hm⟩ := mem_filter.mp hv
    obtain ⟨h₁,h₂⟩ := mem_product.mp u
    exact ⟨(mem_Icc.mp (mem_filter.mp h₁).1).2,(mem_Ioc.mp h₂).2,hm⟩
  have hΨ (v : ℕ × ℕ) (_ : v ∈ V) : |Ψ v| ≤ 1 := by
    unfold Ψ
    rw [abs_of_nonneg (mul_nonneg (r5_CW_unit _).1 (r5_weight_nonneg _ _))]
    exact (mul_le_of_le_one_right (r5_CW_unit _).1 (r5DispersionTest_mem_unit _).2).trans
      (r5_CW_unit _).2
  have hd := r3_diag h.rpos h.tpos B ((L:ℤ)*e) (Icc 1 F) V P (Subset.refl _) hp.coords hv
    ξ Ψ hξ zero_le_one hΨ
  rw [mul_one] at hd
  refine (le_abs_self _).trans ?_
  unfold r5SmoothSquare centerCost
  rw [← Real.norm_eq_abs,← Complex.norm_real,r3_sq_eq B ((L:ℤ)*e) (Icc 1 F) V P ξ Ψ
    (fun v hv => h.cpos.trans_le (mem_Icc.mp
      (mem_filter.mp (mem_product.mp (mem_filter.mp hv).1).1).1).1)
    (fun r hr => h.tpos.trans_le (mem_Icc.mp (hp.coords r hr).2).1) hx,
    two_mul (offCost H L N R W T e F B C k),← add_assoc]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hd
    (h.off hk cap ht hp hx ξ hξ (Or.inl rfl)))) (h.off hk cap ht hp hx ξ hξ (Or.inr rfl)))

end WeakChenS1.Geo
end

/-!
Payment for one dyadic center. The zero and diagonal estimates adapt
Part019.r6_cost_off and r6_cost_geo (Goldbach-Proofs, Apache-2.0).
The two terms in the geometric estimate use distinct norms.
-/

noncomputable section
namespace WeakChenS1.Geo
open Finset Goldbach.Dyadic2k.HighModulus

variable {H L N R W T e F B C k J : ℕ} {x : R6Axis565} {w t a : ℝ} [hh : R6Large H]

theorem Sizes.caps (h : Sizes H N R W T e F B x w t a)
    (hH : 64 ≤ H) : Caps H R T e F B := by
  have hr := h.toProfile.room
  have hp := hr.product
  have h₀ := x.r0
  have ht := h.t₀
  have h₁ : ∀ {n : ℕ} {b : ℝ}, R6Up H n b → b ≤ 1 → n ≤ H := by
    intro n b hn hb
    exact Nat.cast_le (α := ℝ) |>.mp (by simpa using (hn.raise hb).le)
  refine ⟨hH,h₁ (r6_from_eq h.r) (by linarith),h₁ (r6_from_eq h.t) (by linarith),
    ?_,h₁ h.F (by linarith [hr.freq]),h₁ h.B (by linarith [hr.band])⟩
  have hv := h.e'.raise (b := 2) (by have := hr.aux;unfold r6η r6ι at *;linarith)
  exact_mod_cast (show (e:ℝ) ≤ (H:ℝ)^2 by simpa using hv.le)

theorem Sizes.real_height (h : Sizes H N R W T e F B x w t a) :
    R6Up H (r3Height B F R T (4*W)) 3 := by
  have q := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  have hr := h.toProfile.room.product
  have h₁ := (q.times ((r6_from_eq h.r).power 2)).plus
    (q.times ((r6_from_eq h.t).power 2)) (c := 1)
    (by norm_num [r6ι];linarith [h.t₀]) (by norm_num [r6ι];linarith [x.r0])
  have h₂ : R6Up H ↑(4*F*B*(4*W)*(4*T^2):ℕ) 1 :=
    ⟨by positivity,by rw [Real.rpow_one];exact_mod_cast h.height⟩
  unfold r3Height
  rw [Nat.cast_add]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at h₂ ⊢
  exact (h₁.plus h₂ le_rfl (by linarith [r6_ιpos])).raise (by norm_num [r6ι])

theorem Sizes.trunc (h : Sizes H N R W T e F B x w t a)
    (hl : R6Slow H k J) (hc : C ∈ r5Centers (N*W)) :
    R6Up H (truncCost H N R W T e F B C k) (costExp x w-1800*r6ι) := by
  have hr := h.toProfile.room
  obtain ⟨hm,hs⟩ := WangS1.peak_cost_bound hl h.r h.t
    (by linarith [hr.product,h.t₀]) (by linarith [hr.product,x.r0]) h.B h.F hr.band
    (h.real_height.raise (by norm_num))
  have hik := hl.index.of_le (by positivity : (0:ℝ) ≤ k+1)
    (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hq := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  have hg := (r6_exact H (-(249/1000:ℝ))).times (h.center hc).2.2
  have hfac := ((r6_from_eq h.n).over h.el).times ((hq.times (hik.power 2)).times hg)
  have c := (hq.times (r6_from_eq h.r)).times (r6_from_eq h.t)
  have h₁ := hfac.times (c.times hm)
  have h₂ := hfac.times ((h.mode hc).root.times (c.times hs))
  have ha := hr.aux₀
  have hd := x.d1
  have hxa := x.cut
  have hx : x.a ≤ 4*r6η := by
    rcases hxa with ⟨_,_,_,he,_⟩|⟨_,_,_,he,_⟩
    · rw [he]; norm_num [r6η]
    · rw [he]
  unfold truncCost rowFactor geoFactor modeCap
  rw [mul_add]
  refine (h₁.plus h₂ (c := costExp x w-1810*r6ι) ?_ ?_).raise (by linarith [r6_ιpos])
  · have := hr.product
    have hv := h.wt
    norm_num [costExp,r6η,r6ι] at hd hx hv ⊢
    linarith
  · have := hr.second
    have hv := h.wt
    norm_num [costExp,modeExp,r6η,r6ι] at hv ⊢
    linarith

theorem Sizes.zero (h : Sizes H N R W T e F B x w t a)
    (hl : R6Slow H k J) (hL : L ≤ H) :
    R6Up H (zeroCost L N R W T e F B) (costExp x w-1800*r6ι) := by
  have hv : R6Up H L 1 := ⟨by positivity,by rw [Real.rpow_one]; exact_mod_cast hL⟩
  have hτ := hl.tau (L*r3Height B F R T (4*W))
    (by rw [Nat.cast_mul];exact (hv.times h.real_height).raise (by norm_num))
  have hc := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 64) le_rfl
  have hn := r6_from_eq h.n
  have h₂ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have h₁ := ((((hc.times h.F).times (h.B.power 2)).times ((r6_from_eq h.r).power 2)).times
    ((r6_from_eq h.t).power 2)).times (((h₂.times (hn.times hl.integral)).over h.el).times hτ)
  exact h₁.raise (by norm_num [r6ι];linarith only [h.toProfile.room.zero])

theorem Sizes.diag (h : Sizes H N R W T e F B x w t a)
    (hl : R6Slow H k J) (hc : C ∈ r5Centers (N*W)) :
    R6Up H (diagCost N R T e F B C) (costExp x w-1800*r6ι) := by
  have hr := h.toProfile.room
  have hR := r6_from_eq h.r
  have hT := r6_from_eq h.t
  have hN := r6_from_eq h.n
  have h₂ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have hx := (h.B.times (h₂.times hR)).times (h₂.times hT)
  have hτ := hl.tau (B * (2*R) * (2*T))
    (by push_cast; exact hx.raise (by unfold r6ι;linarith [hr.band,hr.product]))
  have h₁ := (h₂.times (h.center hc).2.2).plus (r6_unit H) le_rfl
    (by linarith [h.w₀,x.nr.1,r6_ιpos])
  have h₃ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
  have h₄ := ((h₃.times hN).over h.el).of_le (Nat.cast_nonneg (α := ℝ) ((3*N)/e))
    (by refine Nat.cast_div_le.trans ?_;push_cast;exact le_rfl)
  have h₅ := h₄.plus (r6_unit H) le_rfl
    (by have := hr.aux;unfold r6η at this;linarith [x.nr.1,r6_ιpos])
  have h₆ := h₁.times h₅
  have h₇ : R6Up H (((2*C+1)*((3*N)/e+1):ℕ):ℝ) (x.n+w+x.n-a+5*r6ι) := by
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
    exact h₆.raise (by linarith)
  have h₈ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 8) (by norm_num)
  have h₉ := (((((h₈.times h.F).times h.B).times hR).times hT).times (hτ.power 2)).times h₇
  exact h₉.raise (by norm_num;linarith only [hr.diag,r6_ιpos])

theorem Sizes.center_cost (h : Sizes H N R W T e F B x w t a)
    (hl : R6Slow H k J) (hL : L ≤ H) (hc : C ∈ r5Centers (N*W)) :
    R6Up H (centerCost H L N R W T e F B C k) (costExp x w-1700*r6ι) := by
  have h₀ : R6Up H (1/(H:ℝ)^2) (0-2) :=
    (r6_unit H).over (by norm_num : (H:ℝ)^(2:ℝ) ≤ (H:ℝ)^2)
  have h₁ := h₀.plus (h.trunc hl hc) (by unfold r6ι;linarith [h.toProfile.room.cost]) le_rfl
  have h₂ := (h.zero hl hL).plus h₁ (by linarith [r6_ιpos]) le_rfl
  have h₃ := (r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times h₂
  exact ((h.diag hl hc).plus h₃ (by linarith [r6_ιpos]) le_rfl).raise (by linarith [r6_ιpos])

end WeakChenS1.Geo
end

/-!
Smooth majorization, partition into cross-coprime rows, and the mixed
physical square. Adapted from Parts 015 and 019 of
Dyadic2kLitHighModulusGhClosure (Goldbach-Proofs, Apache-2.0).
-/

noncomputable section
namespace WeakChenS1.Geo
open Finset Goldbach.Dyadic2k.HighModulus

def slot (N W e : ℕ) := (Icc (N*W) (4*(N*W))).filter fun c => e.Coprime c

def physical (L N W e F B : ℕ) (P : Finset (ℕ × ℕ)) (ξ : ℤ → ℕ × ℕ → ℂ) :=
  r3SecondExponentialSquare B 1 ((L:ℤ)*e) (Icc 1 F)
    (r3Congruent e (slot N W e) (Ioc N (2*N))) P ξ (fun _ => 1)

def colorCost (R T : ℕ) (P : Finset (ℕ × ℕ)) :=
  (((r3Tau (4*R*T) * (Nat.log 2 P.card+1):ℕ):ℝ))^2

variable {H L N R W T e F B C k j J : ℕ} {P : Finset (ℕ × ℕ)}
  {x : R6Axis565} {w t a : ℝ}

theorem cover (hn : 0 < N) (hX : 20 ≤ N*W) (L e F B : ℕ)
    (ξ : ℤ → ℕ × ℕ → ℂ) :
    physical L N W e F B P ξ ≤
      ∑ C ∈ r5Centers (N*W), r5SmoothSquare L N e F B C P ξ := by
  unfold physical r5SmoothSquare
  simp_rw [← r3_inner_square]
  apply r5_sum_cover
  · exact fun C x => mul_nonneg (mul_nonneg (r5_CW_unit _).1 (r5_weight_nonneg _ _)) (sq_nonneg _)
  intro u hu
  obtain ⟨hf,hp⟩ := mem_product.mp hu
  obtain ⟨hv,hcop⟩ := mem_filter.mp hp
  obtain ⟨hv,hmode⟩ := mem_filter.mp hv
  obtain ⟨hc,hb⟩ := mem_product.mp hv
  obtain ⟨hr,he⟩ := mem_filter.mp hc
  obtain ⟨C,hC,h₁,h₂⟩ := r5_centers_cover hX hr
  have hb' : u.2.2 ∈ r5MS N := by
    obtain ⟨hl,hh⟩ := mem_Ioc.mp hb
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  refine ⟨C,hC,mem_product.mpr ⟨hf,mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_filter.mpr ⟨h₁,he⟩,hb'⟩,hmode⟩,hcop⟩⟩,?_⟩
  rw [h₂,one_mul (r5Weight _ _)]
  exact mul_le_mul_of_nonneg_right (r5_weight_one_Ioc hn hb) (sq_nonneg _)

theorem color_bound (hr : 0 < R) (ht : 0 < T) (hp : Rows L R T e P)
    (ξ : ℤ → ℕ × ℕ → ℂ) {Z : ℝ} (hz : 0 ≤ Z)
    (h : ∀ U ⊆ P, (∀ r ∈ U, ∀ r' ∈ U, (r.1*r'.1).Coprime (r.2*r'.2)) →
      r5SmoothSquare L N e F B C U ξ ≤ Z) :
    r5SmoothSquare L N e F B C P ξ ≤ colorCost R T P * Z := by
  have hi (p : ℕ × ℕ) (hp' : p ∈ P) :
      0 < p.1*p.2 ∧ p.1*p.2 ≤ 4*R*T ∧ p.1.Coprime p.2 := by
    obtain ⟨hu,hv⟩ := hp.coords _ hp'
    obtain ⟨hl,h₁⟩ := mem_Icc.mp hu
    obtain ⟨hl',h₂⟩ := mem_Icc.mp hv
    exact ⟨(Nat.mul_pos hr ht).trans_le (Nat.mul_le_mul hl hl'),
      (Nat.mul_le_mul h₁ h₂).trans_eq (by ring),(hp.arith _ hp').2.2.2.2.2.2⟩
  let g (v : ℕ × ℕ) := r5CW ((v.1:ℝ)/C)*r5Weight N v.2
  obtain ⟨J,hJ,U,hU,_,hx,hs⟩ := r3_square_partition hi B 1 ((L:ℤ)*e) (Icc 1 F)
    (r3Congruent e (r5CSlot C e) (r5MS N)) ξ g
    (fun _ _ => mul_nonneg (r5_CW_unit _).1 (r5_weight_nonneg _ _))
  have hu (i : Fin J) : U i ⊆ P := by
    intro z hp
    rw [← hU]
    exact mem_biUnion.mpr ⟨i,mem_univ i,hp⟩
  refine hs.trans ((mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) fun i _ => h _ (hu i) (hx i)) (Nat.cast_nonneg J)).trans ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hJ) 2) hz

variable [hh : R6Large H]

theorem Sizes.color (h : Sizes H N R W T e F B x w t a) (hk : H = 2^k)
    (hl : R6Slow H k J) (hp : Rows L R T e P) :
    R6Up H (colorCost R T P) (4*r6ι) := by
  have hR := r6_from_eq h.r
  have hT := r6_from_eq h.t
  have h₄ := ((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).times hR).times hT
  have h₄' : R6Up H (4*R*T:ℕ) 2 := by
    push_cast
    exact h₄.raise (by unfold r6ι;linarith [h.toProfile.room.product])
  have hτ := hl.tau (4*R*T) (h₄'.raise (by norm_num))
  have hr : 0 < R := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq h.r)
  have ht : 0 < T := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq h.t)
  have hm : P.card ≤ 2^(2*k) := by
    refine (r3_card_P hr ht hp.coords).trans ?_
    rw [mul_comm 2 k,pow_mul,← hk,show 2*R*(2*T)=4*R*T by ring]
    exact_mod_cast (show ((4*R*T:ℕ):ℝ) ≤ (H:ℝ)^2 by simpa using h₄'.le)
  have hi := Nat.log_mono_right (b := 2) hm
  rw [Nat.log_pow (by decide)] at hi
  have hi' := hl.index.of_le (Nat.cast_nonneg (α := ℝ) (Nat.log 2 P.card+1))
    (by exact_mod_cast Nat.add_le_add_right hi 1)
  unfold colorCost
  rw [Nat.cast_mul]
  exact ((hτ.times hi').power 2).raise (by norm_num;linarith)

theorem Sizes.square (h : Sizes H N R W T e F B x w t a) (hk : H = 2^k)
    (hl : R6Slow H k J) (hH : 64 ≤ H) (hg : CompleteAt H)
    (ht : R6Rapid H j ((H:ℝ)^r6η) (1/(H:ℝ)^2))
    (hL : H ≤ 2*L) (hL' : L ≤ H) (he : Odd e) (he' : e = 1 ∨ e.Prime)
    (hsize : R ≤ 4*W*T) (hp : Rows L R T e P)
    (ξ : ℤ → ℕ × ℕ → ℂ) (hξ : ∀ i ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ i r‖ ≤ 1) :
    physical L N W e F B P ξ ≤ (H:ℝ)^(costExp x w-1591*r6ι) := by
  have hr : 0 < R := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq h.r)
  have ht' : 0 < T := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq h.t)
  have hn : 0 < N := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq h.n)
  have hX : 20 ≤ N*W := by
    have hnw := r6_lower_mul h.n.le h.w.le
    have hl₀ := (show (20:ℝ) ≤ 64 by norm_num).trans (hh.small.trans
      ((r6_mono (by unfold r6ι; linarith [h.w₀,x.nr.1])).trans hnw))
    exact_mod_cast hl₀
  have hz := h.color hk hl hp
  refine (cover hn hX L e F B ξ).trans ?_
  calc
    _ ≤ ∑ C ∈ r5Centers (N*W), colorCost R T P * centerCost H L N R W T e F B C k := by
      refine sum_le_sum fun C hc => ?_
      have hw : Window H L N R W T e F B C :=
        ⟨h.ranges hc,hg,Real.rpow_pos_of_pos r6_pos _,hL,hL',hn,hr,ht',(h.center hc).1,he,he',hsize⟩
      exact color_bound hr ht' hp ξ (h.center_cost hl hL' hc).nn (fun _ hu hx =>
        hw.smooth hk (h.caps hH) ht (hp.restrict hu) hx ξ (fun i hi r hr => hξ i hi r (hu hr)))
    _ ≤ _ := by
      have hu := r6_sum_up (r6_centers (H := H) (N*W))
        (fun C hc => hz.times (h.center_cost hl hL' hc))
      exact (hu.raise (by linarith only [r6_ιpos])).le

end WeakChenS1.Geo
end

end
