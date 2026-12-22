import Conjectures.Goldbach.RoughSemiprimeJointTenth.OuterAverages
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Boxes.Estimate
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Spectrum.Transform

/-!
Adapted from Conjectures.Goldbach.RoughSemiprimeJointTenth.SpectralMoment
in goldbach-proofs, commit 535756d182695a46dcc52db63def774131db933d,
Apache-2.0. The two cuts of the residual weight need not have the
same second factor. The panel uses the integer quotient of their
lengths and retains the original outer cutoff.
-/
open JointTenth

section
open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real Filter
open scoped Classical
noncomputable section
namespace Wang2.Rates

/-! Logarithmic lengths associated to the two factorizations. All
rounding losses below are in units of one billionth. -/

structure Axis where
  n : ℝ
  q : ℝ
  r : ℝ
  w : ℝ
  t : ℝ
  a : ℝ
  d : ℝ
  nlo : 24/1000 ≤ n
  nhi : n ≤ 4175/10000
  qlo : 0 ≤ q
  qhi : q + 10*r6η ≤ n
  rlo : 0 ≤ r
  total : n + r ≤ 58236/100000
  wlo : 0 ≤ w
  tlo : 0 ≤ t
  alo : 0 ≤ a
  dlo : 0 ≤ d
  wt : r - r6ι ≤ w+t ∧ w+t ≤ r+r6ι
  ad : r - r6ι ≤ a+d ∧ a+d ≤ r+r6ι
  diag : 2*(n+r)-1+4*r6η ≤ d+t
  dual : (d+t)/2 + (2*(n+r)-1) ≤ 24893/100000
  cap : d+t ≤ 228/1000
  ordered : t ≤ d

namespace Axis

def f (x : Axis) := x.n-x.q
def b (x : Axis) := 2*(x.n+x.r)-1
def g (x : Axis) := x.d+x.t
def l (x : Axis) := x.n+x.a
def y (x : Axis) := x.n+x.w
def z (x : Axis) := x.l+x.y+2*x.g-1450*r6ι
def v (x : Axis) := 1+x.f

variable (x : Axis)

lemma fpos : 10*r6η ≤ x.f := by unfold f; linarith only [x.qhi]
lemma fsmall : x.f ≤ 429/1000 := by unfold f; linarith only [x.nhi,x.qlo]
lemma bsmall : x.b ≤ 165/1000 := by unfold b;linarith only [x.total]
lemma gpos : x.b + 4*r6η ≤ x.g := x.diag
lemma gsmall : x.g ≤ 228/1000 := by
  exact x.cap
lemma rsmall : x.r ≤ 559/1000 := by linarith only [x.nlo,x.total]
lemma wsmall : x.w ≤ 56/100 := by
  have h := x.wt.2;unfold r6ι at h;linarith only [x.tlo,h,x.rsmall]
lemma asmall : x.a ≤ 56/100 := by
  have h := x.ad.2;unfold r6ι at h;linarith only [x.dlo,h,x.rsmall]
lemma lsmall : x.l ≤ 6/10 := by
  have h := x.ad.2;unfold l;unfold r6ι at h;linarith only [x.dlo,h,x.total]
lemma ysmall : x.y ≤ 6/10 := by
  have h := x.wt.2;unfold y;unfold r6ι at h;linarith only [x.tlo,h,x.total]
lemma tsmall : x.t ≤ 1/4 := by linarith only [x.cap,x.dlo]
lemma dsmall : x.d ≤ 228/1000 := by linarith only [x.cap,x.tlo]

end Axis

structure Fit (x : Axis) (H M N Q R W T A D : ℕ) : Prop where
  n : (H:ℝ)^x.n = N
  q : (H:ℝ)^x.q = Q
  r : (H:ℝ)^x.r = R
  w : (H:ℝ)^x.w = W
  t : (H:ℝ)^x.t = T
  a : (H:ℝ)^x.a = A
  d : (H:ℝ)^x.d = D
  ml : (H:ℝ)^(1-x.n-r6ι) ≤ M
  mu : R6Up H M (1-x.n)
  amin : R ≤ 4*W*T
  amax : A*D ≤ 2*R

end Wang2.Rates

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real Filter
open scoped Classical
noncomputable section
namespace Wang2.Rates

variable {x : Axis} {H M N Q R W T A D F B X L k J : ℕ} [hh : R6Large H]

include hh in
lemma pos_eq {a : ℝ} {n : ℕ} (h : (H:ℝ)^a = n) : 0 < n := by
  exact_mod_cast (Real.rpow_pos_of_pos r6_pos a).trans_eq h

include hh in
lemma lower_div {a b y z : ℝ} (hy : (H:ℝ)^a ≤ y) (hz : R6Up H z b) (hp : 0 < z) :
    (H:ℝ)^(a-b) ≤ y/z := by
  rw [Real.rpow_sub r6_pos]
  exact (div_le_div_of_nonneg_right hy (by positivity)).trans
    (div_le_div_of_nonneg_left ((by positivity : 0 ≤ (H:ℝ)^a).trans hy) hp hz.le)

include hh in
lemma le_nat {a : ℝ} {n : ℕ} (h : R6Up H n a) (ha : a ≤ 1) : n ≤ H := by
  exact_mod_cast (h.raise ha).le.trans_eq (Real.rpow_one _)

include hh in
lemma bigC {c : ℝ} (hc : 0 ≤ c) (h : c ≤ 1073741824) : R6Up H c (5*r6ι) :=
  (((r6_cst (H := H) (show (0:ℝ) ≤ 64 by norm_num) le_rfl).power 5).of_le hc
    (h.trans_eq (by norm_num))).raise (by norm_num;linarith)

structure Cuts (H F B : ℕ) (x : Axis) : Prop where
  f : R6Up H F (x.f+2*r6ι)
  b : R6Up H B (x.b-x.f+1010*r6ι)

include hh in
lemma Fit.qle (h : Fit x H M N Q R W T A D) : Q ≤ N := by
  have hz := x.qhi
  unfold r6η at hz
  exact_mod_cast (h.q.ge.trans ((r6_mono (show x.q ≤ x.n by linarith)).trans h.n.le))

include hh in
lemma Fit.cuts (h : Fit x H M N Q R W T A D) :
    Cuts H (r6DispF N Q 1 1) (Exchange.Factor.boundB H M Q 1 R) x := by
  have hq := pos_eq h.q
  have hm : 0 < M := by
    exact_mod_cast (Real.rpow_pos_of_pos r6_pos _).trans_le h.ml
  have hf := r6_f_upper hq one_pos one_pos (by simpa using h.qle : Q*1*1 ≤ N)
  simp only [Nat.cast_one,mul_one] at hf
  have hc (c : ℝ) (hp : 0 ≤ c) (ht : c ≤ 64) := r6_cst (H:=H) hp ht
  refine ⟨?_,?_⟩
  · have hv := ((hc 3 (by norm_num) (by norm_num)).times (r6_from_eq h.n)).over h.q.le
    exact (hv.of_le (by positivity) hf).raise (by unfold Axis.f;linarith only [r6_ιpos])
  · have hv := (r6_exact H r6η).times
      (((((hc 32 (by norm_num) (by norm_num)).times (r6_from_eq h.q)).times
        (r6_from_eq h.r)).times (r6_from_eq h.r)).over h.ml)
    unfold Exchange.Factor.boundB r5LengthCap
    rw [Nat.cast_one,mul_one]
    exact (hv.of_le (Nat.cast_nonneg _) (Nat.floor_le hv.nn)).raise
      (by unfold Axis.b Axis.f r6ι r6η;linarith)

include hh in
lemma Cuts.active (c : Cuts H F B x) (hb : 0 < B) : x.f ≤ x.b+2*r6η := by
  have hl : (H:ℝ)^(0:ℝ) ≤ B := by rw [Real.rpow_zero];exact_mod_cast hb
  have hr := r6_exp_le (hl.trans c.b.le)
  unfold r6ι at hr;unfold r6η;linarith only [hr]

include hh in
lemma Fit.ceil (h : Fit x H M N Q R W T A D) :
    r6DispB M Q 1 R (r6BoxU H) ≤ H := by
  have hf := x.fpos
  have hl : (Exchange.Factor.boundB H M Q 1 R : ℝ) ≤ (H:ℝ)^(1/2:ℝ) :=
    (h.cuts.b.raise (by unfold r6η at hf;unfold r6ι;linarith only [x.bsmall,hf])).le
  have h₂ := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have hv : 2*(H:ℝ)^(1/2:ℝ) ≤ H :=
    ((h₂.times (r6_exact H (1/2))).raise (b:=1) (by norm_num [r6ι])).le.trans_eq
      (Real.rpow_one _)
  have ho : 1 ≤ (H:ℝ)^(1/2:ℝ) := Real.one_le_rpow hh.large.le (by norm_num)
  unfold r6DispB
  refine Nat.ceil_le.mpr ?_
  unfold Exchange.Factor.boundB at hl
  linarith only [hv,ho,hl,Nat.lt_floor_add_one (r6BoxU H * r5LengthCap M Q 1 R)]

end Wang2.Rates

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real Filter
open scoped Classical
noncomputable section
namespace Wang2.Rates

variable {x : Axis} {H M N Q R W T A D F B X L k J : ℕ} [hh : R6Large H]

structure Position (N A X : ℕ) : Prop where
  lo : N*A ≤ X
  hi : X ≤ 2*(N*A)

lemma prod_eq {a b : ℝ} {U V : ℕ} (h : (H:ℝ)^a = U) (h' : (H:ℝ)^b = V) :
    (H:ℝ)^(a+b) = ((U*V:ℕ):ℝ) := by rw [Real.rpow_add r6_pos,h,h',Nat.cast_mul]

lemma Fit.upperX (h : Fit x H M N Q R W T A D) (p : Position N A X) :
    R6Up H X (x.l+r6ι) := by
  have hx := (r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times
    (r6_from_eq (prod_eq h.n h.a))
  exact (hx.of_le (Nat.cast_nonneg _) (by exact_mod_cast p.hi)).raise (by unfold Axis.l;linarith)

include hh in
lemma Fit.lowerX (h : Fit x H M N Q R W T A D) (p : Position N A X) :
    (H:ℝ)^x.l ≤ X := (prod_eq h.n h.a).le.trans (Nat.cast_le.mpr p.lo)

end Wang2.Rates

end
end

section
/-!
Adapted from WeakChenLi2026S1SieveLower/Boxes/Square.lean,
Goldbach-Proofs commit d4e785c37e7733e64e175f86b07156eb324f7f0f,
Apache-2.0. The row with the tag uses the original outer cutoff V.
Its centre can differ from the product of the nominal lengths.
-/

open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold WeakChenS1.Geo
open scoped Classical
noncomputable section
namespace Wang2.Panel

structure Dims where
  n : ℝ
  r : ℝ
  b : ℝ
  f : ℝ
  nr : 1/4 ≤ n ∧ n ≤ 6/10
  r0 : 0 ≤ r

def costExp (x : Dims) (w : ℝ) := 2*x.n+4*x.r-w
def modeExp (x : Dims) (a t : ℝ) := r6η+a+x.r+t+20*r6ι

structure Slack (x : Dims) (w t a : ℝ) : Prop where
  w₀ : 0 ≤ w
  t₀ : 0 ≤ t
  wt : w+t ≤ x.r+r6ι
  prod : x.r ≤ w+t+r6ι
  product : x.r+t ≤ 237/1000
  small : w ≤ 237/1000
  aux₀ : 0 ≤ a
  aux : a ≤ 4*r6η
  freq : x.f ≤ 1/3
  band : x.b ≤ x.r+t
  second : (x.r+t)/2 + x.b + x.f/2 + a/2 ≤ 24894/100000
  diag_ok : x.f+x.b+x.r+t+2*x.n+w-a ≤ costExp x w - 1900*r6ι
  zero_ok : x.f+2*x.b+2*x.r+2*t+x.n-a ≤ costExp x w - 1/100
  scale : 1+r6η+a+x.f+x.b ≤ 2*x.n+2*x.r+16*r6η
  height_ok : x.f+x.b+w+2*t ≤ 9/10
  cost : 1/2 ≤ costExp x w

structure Sizes (H N R W T e F B V : ℕ) (x : Dims) (w t a : ℝ)
    : Prop extends Slack x w t a where
  low : (H:ℝ)^(x.n+w-3*r6ι) ≤ V
  high : R6Up H V (x.n+w+3*r6ι)
  n : (H:ℝ)^x.n = N
  r : (H:ℝ)^x.r = R
  w : (H:ℝ)^w = W
  t : (H:ℝ)^t = T
  el : (H:ℝ)^a ≤ e
  e' : R6Up H e (a+2*r6ι)
  F : R6Up H F x.f
  B : R6Up H B x.b

variable {H L N R W T e F B C V k j J : ℕ} {x : Dims} {w t a : ℝ} [hh : R6Large H]
variable {P : Finset (ℕ × ℕ)}

theorem Sizes.wide (h : Sizes H N R W T e F B V x w t a) : 20 ≤ V := by
  exact_mod_cast (show (20:ℝ) ≤ 64 by norm_num).trans
    (hh.small.trans ((r6_mono (by unfold r6ι;linarith [h.w₀,x.nr.1])).trans h.low))

theorem Sizes.center (h : Sizes H N R W T e F B V x w t a)
    (hc : C ∈ r5Centers V) :
    0 < C ∧ (H:ℝ)^(x.n+w-4*r6ι) ≤ C ∧ R6Up H C (x.n+w+4*r6ι) := by
  obtain ⟨hc₀,hc₁,hc₂⟩ := r5_centers_range h.wide hc
  have hs := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 64) le_rfl
  refine ⟨hc₀,?_,?_⟩
  · refine (r6_mono (show _ ≤ x.n+w-3*r6ι-r6ι by linarith)).trans
      ((Rates.lower_div h.low hs (by norm_num)).trans ?_)
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<64)]
    exact_mod_cast (show V ≤ C*64 by omega)
  · have hv := (h.high.times hs).of_le (Nat.cast_nonneg C)
      (by exact_mod_cast (show C ≤ V*64 by omega))
    exact hv.raise (by linarith)

theorem Sizes.mode (h : Sizes H N R W T e F B V x w t a)
    (hc : C ∈ r5Centers V) :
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

theorem Sizes.height (h : Sizes H N R W T e F B V x w t a) :
    4*F*B*(4*W)*(4*T^2) ≤ H := by
  have q := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  have hv := (((q.times h.F).times h.B).times (q.times (r6_from_eq h.w))).times
      (q.times ((r6_from_eq h.t).power 2))
  have h₁ := (hv.raise (b := 1) (by push_cast; unfold r6ι; linarith [h.toSlack.height_ok])).le
  rw [Real.rpow_one] at h₁
  exact_mod_cast h₁

theorem Sizes.ranges (h : Sizes H N R W T e F B V x w t a)
    (hc : C ∈ r5Centers V) : RangeAt H N R W T e F B C := by
  have hr := h.toSlack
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

end Wang2.Panel

end
end

section
/-!
Adapted from WeakChenLi2026S1SieveLower/Boxes/Square.lean,
Goldbach-Proofs commit d4e785c37e7733e64e175f86b07156eb324f7f0f,
Apache-2.0. The row with the tag uses the original outer cutoff V.
Its centre can differ from the product of the nominal lengths.
-/

open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold WeakChenS1.Geo
open scoped Classical
noncomputable section
namespace Wang2.Panel

variable {H L N R W T e F B C V k j J : ℕ} {x : Dims} {w t a : ℝ} [hh : R6Large H]
variable {P : Finset (ℕ × ℕ)}

theorem Sizes.caps (h : Sizes H N R W T e F B V x w t a)
    (hH : 64 ≤ H) : Caps H R T e F B := by
  have hr := h.toSlack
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

theorem Sizes.real_height (h : Sizes H N R W T e F B V x w t a) :
    R6Up H (r3Height B F R T (4*W)) 3 := by
  have q := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  have hr := h.toSlack.product
  have h₁ := (q.times ((r6_from_eq h.r).power 2)).plus
    (q.times ((r6_from_eq h.t).power 2)) (c := 1)
    (by norm_num [r6ι];linarith [h.t₀]) (by norm_num [r6ι];linarith [x.r0])
  have h₂ : R6Up H ↑(4*F*B*(4*W)*(4*T^2):ℕ) 1 :=
    ⟨by positivity,by rw [Real.rpow_one];exact_mod_cast h.height⟩
  unfold r3Height
  rw [Nat.cast_add]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at h₂ ⊢
  exact (h₁.plus h₂ le_rfl (by linarith [r6_ιpos])).raise (by norm_num [r6ι])

theorem Sizes.trunc (h : Sizes H N R W T e F B V x w t a)
    (hl : R6Slow H k J) (hc : C ∈ r5Centers V) :
    R6Up H (truncCost H N R W T e F B C k) (costExp x w-1800*r6ι) := by
  have hr := h.toSlack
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
  unfold truncCost rowFactor geoFactor modeCap
  rw [mul_add]
  refine (h₁.plus h₂ (c := costExp x w-1810*r6ι) ?_ ?_).raise (by linarith [r6_ιpos])
  · have := hr.product
    have hv := h.wt
    norm_num [costExp,r6η,r6ι] at hv ⊢
    linarith
  · have := hr.second
    have hv := h.wt
    norm_num [costExp,modeExp,r6η,r6ι] at hv ⊢
    linarith

theorem Sizes.zero (h : Sizes H N R W T e F B V x w t a)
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
  exact h₁.raise (by norm_num [r6ι];linarith only [h.toSlack.zero_ok])

theorem Sizes.diag (h : Sizes H N R W T e F B V x w t a)
    (hl : R6Slow H k J) (hc : C ∈ r5Centers V) :
    R6Up H (diagCost N R T e F B C) (costExp x w-1800*r6ι) := by
  have hr := h.toSlack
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
  have h₇ : R6Up H (((2*C+1)*((3*N)/e+1):ℕ):ℝ) (x.n+w+x.n-a+9*r6ι) := by
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
    exact h₆.raise (by linarith [r6_ιpos])
  have h₈ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 8) (by norm_num)
  have h₉ := (((((h₈.times h.F).times h.B).times hR).times hT).times (hτ.power 2)).times h₇
  exact h₉.raise (by norm_num;linarith only [hr.diag_ok,r6_ιpos])

theorem Sizes.center_cost (h : Sizes H N R W T e F B V x w t a)
    (hl : R6Slow H k J) (hL : L ≤ H) (hc : C ∈ r5Centers V) :
    R6Up H (centerCost H L N R W T e F B C k) (costExp x w-1700*r6ι) := by
  have h₀ : R6Up H (1/(H:ℝ)^2) (0-2) :=
    (r6_unit H).over (by norm_num : (H:ℝ)^(2:ℝ) ≤ (H:ℝ)^2)
  have h₁ := h₀.plus (h.trunc hl hc) (by unfold r6ι;linarith [h.toSlack.cost]) le_rfl
  have h₂ := (h.zero hl hL).plus h₁ (by linarith [r6_ιpos]) le_rfl
  have h₃ := (r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times h₂
  exact ((h.diag hl hc).plus h₃ (by linarith [r6_ιpos]) le_rfl).raise (by linarith [r6_ιpos])

end Wang2.Panel

end
end

section
/-!
Adapted from WeakChenLi2026S1SieveLower/Boxes/Square.lean,
Goldbach-Proofs commit d4e785c37e7733e64e175f86b07156eb324f7f0f,
Apache-2.0. The row with the tag uses the original outer cutoff V.
Its centre can differ from the product of the nominal lengths.
-/

open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold WeakChenS1.Geo
open scoped Classical
noncomputable section
namespace Wang2.Panel

def vslot (V e : ℕ) := (Icc (V) (4*(V))).filter fun c => e.Coprime c

def scopeSquare (L N V e F B : ℕ) (P : Finset (ℕ × ℕ)) (ξ : ℤ → ℕ × ℕ → ℂ) :=
  r3SecondExponentialSquare B 1 ((L:ℤ)*e) (Icc 1 F)
    (r3Congruent e (vslot V e) (Ioc N (2*N))) P ξ (fun _ => 1)

variable {H L N R W T e F B C V k j J : ℕ} {P : Finset (ℕ × ℕ)}
  {x : Dims} {w t a : ℝ}

theorem cover (hn : 0 < N) (hX : 20 ≤ V) (L e F B : ℕ)
    (ξ : ℤ → ℕ × ℕ → ℂ) :
    scopeSquare L N V e F B P ξ ≤
      ∑ C ∈ r5Centers V, r5SmoothSquare L N e F B C P ξ := by
  unfold scopeSquare r5SmoothSquare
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
variable [hh : R6Large H]

theorem Sizes.color (h : Sizes H N R W T e F B V x w t a) (hk : H = 2^k)
    (hl : R6Slow H k J) (hp : Rows L R T e P) :
    R6Up H (colorCost R T P) (4*r6ι) := by
  have hR := r6_from_eq h.r
  have hT := r6_from_eq h.t
  have h₄ := ((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).times hR).times hT
  have h₄' : R6Up H (4*R*T:ℕ) 2 := by
    push_cast
    exact h₄.raise (by unfold r6ι;linarith [h.toSlack.product])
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

theorem Sizes.square (h : Sizes H N R W T e F B V x w t a) (hk : H = 2^k)
    (hl : R6Slow H k J) (hH : 64 ≤ H) (hg : CompleteAt H)
    (ht : R6Rapid H j ((H:ℝ)^r6η) (1/(H:ℝ)^2))
    (hL : H ≤ 2*L) (hL' : L ≤ H) (he : Odd e) (he' : e = 1 ∨ e.Prime)
    (hsize : R ≤ 4*W*T) (hp : Rows L R T e P)
    (ξ : ℤ → ℕ × ℕ → ℂ) (hξ : ∀ i ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ i r‖ ≤ 1) :
    scopeSquare L N V e F B P ξ ≤ (H:ℝ)^(costExp x w-1591*r6ι) := by
  have hr : 0 < R := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq h.r)
  have ht' : 0 < T := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq h.t)
  have hn : 0 < N := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq h.n)
  have hX := h.wide
  have hz := h.color hk hl hp
  refine (cover hn hX L e F B ξ).trans ?_
  calc
    _ ≤ ∑ C ∈ r5Centers V, colorCost R T P * centerCost H L N R W T e F B C k := by
      refine sum_le_sum fun C hc => ?_
      have hw : Window H L N R W T e F B C :=
        ⟨h.ranges hc,hg,Real.rpow_pos_of_pos r6_pos _,hL,hL',hn,hr,ht',(h.center hc).1,he,he',hsize⟩
      exact color_bound hr ht' hp ξ (h.center_cost hl hL' hc).nn (fun _ hu hx =>
        hw.smooth hk (h.caps hH) ht (hp.restrict hu) hx ξ (fun i hi r hr => hξ i hi r (hu hr)))
    _ ≤ _ := by
      have hu := r6_sum_up (r6_centers (H := H) V)
        (fun C hc => hz.times (h.center_cost hl hL' hc))
      exact (hu.raise (by linarith only [r6_ιpos])).le

end Wang2.Panel

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real Filter
open scoped Classical
noncomputable section
namespace Wang2.Rates

open Panel
variable {x : Axis} {H M N Q R W T A D F B X L k J : ℕ} [hh : R6Large H]

structure PointAt (x : Axis) (n : ℝ) : Prop where
  active : x.f ≤ x.b + 2*r6η
  lo : x.l ≤ n
  hi : n ≤ x.l+r6ι

variable {n : ℝ}

lemma PointAt.lower (p : PointAt x n) : 1/4 ≤ n := by
  have ht := p.lo
  have ha := x.ad.1
  have hq := x.qhi
  unfold Axis.l at ht
  unfold r6ι at ha;unfold r6η at hq
  have hc := p.active
  unfold Axis.b Axis.f r6η at hc
  linarith only [ht,ha,hq,hc,x.dsmall]

lemma PointAt.upper (p : PointAt x n) : n ≤ 6/10 := by
  have ht := p.hi
  have ha := x.ad.2
  unfold Axis.l r6ι at ht
  unfold r6ι at ha
  linarith only [ht,ha,x.dlo,x.total]

def PointAt.dims (p : PointAt x n) : Dims :=
  ⟨n,x.d,x.b-x.f+1010*r6ι,x.f+2*r6ι,⟨p.lower,p.upper⟩,x.dlo⟩

/-- The integer quotient of the two second-coordinate lengths
rounds only down. This absorbs the one-sided rounding of X. -/
structure PanelWidth (x : Axis) (w : ℝ) : Prop where
  nn : 0 ≤ w
  upper : w+x.t ≤ x.d
  lower : x.d ≤ w+x.t+r6ι

variable {w : ℝ}

lemma PointAt.slack (p : PointAt x n) (hw : PanelWidth x w) : Slack p.dims w x.t 0 := by
  have hs := x.gpos
  have hf := x.fpos
  have h₁ := x.ad.1
  have h₂ := p.lo
  have h₃ := x.bsmall
  have h₄ : x.f ≤ 17/100 := by
    have h := p.active; unfold r6η at h;linarith only [h,x.bsmall]
  have hw' := hw.lower
  unfold Axis.g Axis.b at hs
  unfold Axis.l at h₂
  unfold Axis.b at h₃
  unfold r6ι at h₁ hw'
  unfold r6η at hs hf
  constructor <;> (try simp only [dims,costExp,Axis.b,r6η,r6ι]) <;>
    linarith only [hs,hf,x.dual,h₁,h₂,h₃,h₄,p.lower,x.dlo,x.tlo,x.cap,hw.nn,hw.upper,hw']

lemma PointAt.cost (p : PointAt x n) (hw : PanelWidth x w) :
    costExp p.dims w - 1591*r6ι ≤ x.z := by
  have h₁ := p.hi
  have h₂ := x.ad.2
  have h₃ := x.wt.1
  simp only [costExp,PointAt.dims,Axis.z,Axis.l,Axis.y,Axis.g] at h₁ ⊢
  linarith only [h₁,h₂,h₃,hw.lower,r6_ιpos]

lemma PointAt.width (p : PointAt x n) (hw : PanelWidth x w) :
    n+w-3*r6ι ≤ x.n + x.w ∧ x.n+x.w ≤ n+w+3*r6ι := by
  have h₁ := p.lo
  have h₂ := p.hi
  unfold Axis.l at h₁ h₂
  constructor <;>
    linarith only [h₁,h₂,x.ad.1,x.ad.2,x.wt.1,x.wt.2,hw.lower,hw.upper,r6_ιpos]

lemma Fit.div_width (h : Fit x H M N Q R W T A D) :
    0 < D/T ∧ D ≤ 4*(D/T)*T ∧ PanelWidth x (r6Log H (D/T)) := by
  have ht := pos_eq h.t
  have htd : T ≤ D := by
    exact_mod_cast h.t.ge.trans ((r6_mono x.ordered).trans h.d.le)
  have hw := Nat.div_pos htd ht
  have hlow : D ≤ 4*(D/T)*T := by
    have h₁ := Nat.mod_add_div D T
    have h₂ := Nat.mod_lt D ht
    have h₃ := Nat.le_mul_of_pos_right T hw
    rw [mul_assoc, Nat.mul_comm (D/T) T]
    omega
  have he := prod_eq (r6_log_eq (H:=H) hw) h.t
  refine ⟨hw,hlow,r6_log_nn hw,?_,?_⟩
  · apply r6_exp_le (H:=H)
    rw [he,h.d]
    exact_mod_cast Nat.div_mul_le_self D T
  · have hu := (r6_from_eq he).times
      (r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num))
    refine r6_exp_le (H:=H) (h.d.le.trans (le_trans ?_ hu.le))
    exact_mod_cast (show D ≤ D/T*T*4 by nlinarith only [hlow])

lemma Fit.match_exponent (h : Fit x H M N Q R W T A D) (p : Position N A X) (hc : x.f ≤ x.b+2*r6η) :
    0 < X ∧ PointAt x (r6Log H X) := by
  have hX : 0 < X := (Nat.mul_pos (pos_eq h.n) (pos_eq h.a)).trans_le p.lo
  have he := r6_log_eq (H:=H) hX
  exact ⟨hX,hc,r6_exp_le ((h.lowerX p).trans he.ge),r6_exp_le (he.le.trans (h.upperX p).le)⟩

lemma Fit.make_sizes (h : Fit x H M N Q R W T A D) (c : Cuts H F B x)
    (p : Position N A X) (hc : x.f ≤ x.b+2*r6η) :
    Sizes H X D (D/T) T 1 F B (N*W) (h.match_exponent p hc).2.dims
      (r6Log H (D/T)) x.t 0 := by
  obtain ⟨hx,hp⟩ := h.match_exponent p hc
  obtain ⟨hw,_,hu⟩ := h.div_width
  have he := prod_eq h.n h.w
  refine ⟨hp.slack hu,(r6_mono (hp.width hu).1).trans he.le,
    (r6_from_eq he).raise (hp.width hu).2,
    r6_log_eq hx,h.d,r6_log_eq hw,h.t,by simp,?_,c.f,c.b⟩
  rw [Nat.cast_one]
  exact (r6_unit _).raise (by linarith [r6_ιpos])

end Wang2.Rates

end
end

section
/-! Estimate the original moving-residue joint moment, including the
Fourier truncation and both product cutoffs. The last cutoff argument
uses the identity in PortWangSieveS4S5S6SingleMarkUpperPremises/
MixedMoment.lean, f4c721348ad9eaa771f94ca31ca511989fca50c4,
Apache-2.0. -/

open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real
open scoped Classical ComplexConjugate FourierTransform SchwartzMap
noncomputable section
namespace Wang2.Price
open JointTenth.Exchange JointTenth.Exchange.Factor

variable {x : Block} {y : Factor x} {A D F J B k : ℕ} {Z U Y : ℝ} {t : ℤ}

def tail (H N R J : ℕ) :=
  ((r5DispU H N)^2 * (r5DispV J 1 R)^3) * (1/(H:ℝ)^2)

def combined (H M N Q R W T A D J F : ℕ) (Z : ℝ) :=
  fullPrice H M N Q R W T A D J F Z + tail H N R J

theorem truncation [R6Large x.H] (v : x.Valid J F B (r6BoxU x.H) U Y) (hq : x.Q ≤ x.H)
    (hk : R6Rapid x.H k (r6BoxU x.H) (1/(x.H:ℝ)^2))
    (t : ℤ) {g b : ℕ → ℂ} (hg : ∀ m, ‖g m‖ ≤ 1) (hb : ∀ m, ‖b m‖ ≤ 1) :
    ‖x.residual g b t‖ ≤ ‖raw x (countB x) t g b‖ + tail x.H x.N x.R J := by
  have hd : 0 < x.d := by rw [x.hd]; exact one_pos
  have hD : x.D = 1 := Nat.le_antisymm
    (((mem_Ico.mp (mem_filter.mp (mem_filter.mp v.dband).1).1).1).trans_eq x.hd) v.Dpos
  have hm := v.Mpos
  have ha := Block.admissible v.Npos v.dband v.aux v.cut t
  have hp : ∀ p ∈ x.branch t, 0 < p.q := fun p h => (mem_filter.mp (ha p h).hq).2.1.pos
  have hr (r : Completion.Pair) (h : r ∈ x.right) : 0 < r.1 ∧ 0 < r.2 ∧ r.1.Coprime r.2 := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp (x.right_sub h)
    exact ⟨v.Rpos.trans_le (mem_Icc.mp h₁).1,v.Tpos.trans_le (mem_Icc.mp h₂).1,
      (Block.right_bounds h).2.2.2⟩
  have h₁ : 0 < r5DispU x.H x.N := by unfold r5DispU; positivity
  have h₂ : 0 < r5DispV J x.D x.R := by unfold r5DispV; positivity
  have h₀ : 0 ≤ r5LengthCap x.M x.Q x.D x.R := by unfold r5LengthCap; positivity
  have h := floor_paired (H := x.L) (a := x.outer g) (c := x.inner b)
    ha hd x.he hp hr r5DispersionSchwartzTest (M := x.M) (by positivity)
    (r5MS x.M) (r5_sample_support hm) (r6BoxU x.H * r5LengthCap x.M x.Q x.D x.R) k v.dpos h₀ le_rfl
    (fun _ hp _ hr => Block.cap v.Dpos v.wmax hp hr)
    (by positivity : 0 ≤ r5DispU x.H x.N ^ 2 * r5DispV J x.D x.R)
    (sq_nonneg (r5DispV J x.D x.R)) (fun _ h => v.outer_bound hg h)
    (fun _ h => v.inner_bound hb h)
  have ht := WangS1.Pay565.tail hk v.large hm hq (D:=x.D) (by have := v.large; omega)
    ((Nat.le_mul_of_pos_left x.R (show 0 < 2 by decide)).trans v.Rle) v.Nle v.Fmax
    ((Nat.le_mul_of_pos_right x.W v.Tpos).trans (v.wmax.trans v.Rle))
    ((Nat.le_mul_of_pos_left x.T v.Wpos).trans (v.wmax.trans v.Rle))
  rw [← sub_sub] at h
  refine (norm_le_norm_sub_add _ (raw x (countB x) t g b)).trans ?_
  rw [add_comm ‖raw _ _ _ _ _‖]
  refine add_le_add_left (h.trans ?_) _
  unfold tail
  rw [← hD]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity))
  unfold r5TruncCost
  have hnn : 0 ≤ r3TailCost r5DispersionSchwartzTest k 1
      (r5LengthCap x.M x.Q x.D x.R) (r6BoxU x.H) := by
    have := v.dpos
    have := apply_nonneg (SchwartzMap.seminorm ℝ (k+2) 0) (𝓕 r5DispersionSchwartzTest)
    unfold r3TailCost
    exact mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
  have hcard := card_le_card x.right_sub
  apply le_trans (b := (((Icc 1 F).card:ℝ)*(r4Band x.Q).card*(Ioc x.N (2*x.N)).card*(Icc x.W (2*x.W)).card) * ((r5DispU x.H x.N ^ 2 * r5DispV J x.D x.R) * (((Icc x.R (2*x.R) ×ˢ Icc x.T (2*x.T)).card:ℝ) *
    ((r5DispV J x.D x.R)^2 * r3TailCost r5DispersionSchwartzTest k 1
      (r5LengthCap x.M x.Q x.D x.R) (r6BoxU x.H)))))
  · gcongr; exact v.Dpos
  · exact le_of_eq (by ring)

theorem Split.residual [R6Large x.H] (w : y.Split A D J) (v : x.Valid J F B (r6BoxU x.H) U Y)
    (hb : (r4Band x.R).Nonempty) (hu : ShortUnits x.L x.A)
    (ha : A ≤ x.H) (ht : t = 1 ∨ t = -1) (hlog : 1 ≤ Real.log x.H)
    (hZ : 0 ≤ Z) (h₁ : Fits x D F (countB x) (x.N*A) Z)
    (h₂ : Fits x D F (countB x) (2*(x.N*A)) Z) (hq : x.Q ≤ x.H)
    (hk : R6Rapid x.H k (r6BoxU x.H) (1/(x.H:ℝ)^2))
    {g b : ℕ → ℂ} (hg : ∀ m, ‖g m‖ ≤ 1) (hb' : ∀ m, ‖b m‖ ≤ 1) :
    ‖x.residual g b t‖ ≤ combined x.H x.M x.N x.Q x.R x.W x.T A D J F Z :=
  (truncation v hq hk t hg hb').trans
    (add_le_add_left (w.raw_bound v hb hu ha ht hlog hZ h₁ h₂ hg hb') _)

end Wang2.Price

end
end

section
/-! Estimate the original moving-residue joint moment, including the
Fourier truncation and both product cutoffs. The last cutoff argument
uses the identity in PortWangSieveS4S5S6SingleMarkUpperPremises/
MixedMoment.lean, f4c721348ad9eaa771f94ca31ca511989fca50c4,
Apache-2.0. -/

open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real
open scoped Classical ComplexConjugate FourierTransform SchwartzMap
noncomputable section
namespace Wang2.Price
open JointTenth.Exchange JointTenth.Exchange.Factor

variable {x : Block} {y : Factor x} {A D F J B k : ℕ} {Z U Y : ℝ} {t : ℤ}
open Block
theorem Split.good [R6Large x.H] (w : y.Split A D J) (v : x.Valid J F B (r6BoxU x.H) U Y)
    (hb : (r4Band x.R).Nonempty) (hu : ShortUnits x.L x.A)
    (ha : A ≤ x.H) (hlog : 1 ≤ Real.log x.H)
    (hZ : 0 ≤ Z) (h₁ : Fits x D F (countB x) (x.N*A) Z)
    (h₂ : Fits x D F (countB x) (2*(x.N*A)) Z) (hq : x.Q ≤ x.H)
    (hk : R6Rapid x.H k (r6BoxU x.H) (1/(x.H:ℝ)^2)) :
    ‖∑ q ∈ x.js, r5Pairs x.H x.N x.R q x.d x.e x.A x.ell (r5GoodJJ x.L x.M (q*x.d))‖ ≤
    120 * Real.log x.H * (2 * combined x.H x.M x.N x.Q x.R x.W x.T A D J F Z) := by
  have hmaster (g b : ℕ → ℂ) (hg : ∀ m, ‖g m‖ ≤ 1) (hb' : ∀ m, ‖b m‖ ≤ 1) :
      ‖∑ z ∈ x.dom, x.item z * g z.1.w * b z.2.2‖ ≤ 2 * combined x.H x.M x.N x.Q x.R x.W x.T A D J F Z := by
    rw [Block.signed,two_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (Split.residual w v hb hu ha (Or.inl rfl) hlog hZ h₁ h₂ hq hk hg hb')
      (Split.residual w v hb hu ha (Or.inr rfl) hlog hZ h₁ h₂ hq hk hg hb'))
  have hC := (norm_nonneg _).trans (hmaster 1 1 (by simp) (by simp))
  have hH : 1 < (x.H:ℝ) := by exact_mod_cast (show 1 < x.H by have := v.large; omega)
  have hs (z : Point) (hz : z ∈ x.dom) :
      0 < z.1.w ∧ z.1.w ≤ x.H ∧ 0 < z.2.2 ∧ z.2.2 ≤ x.H := by
    obtain ⟨hl,hr⟩ := mem_product.mp (mem_filter.mp hz).1
    have hw := (mem_filter.mp (left_iff.mp hl).1.2.2.2).2
    have ht := (mem_filter.mp (right_iff.mp hr).1.2).2
    exact ⟨hw.2.1.pos,hw.1.le.trans v.Rle,ht.2.1.pos,ht.1.le.trans v.Rle⟩
  rw [Block.reindex]
  refine (remove_band x.dom (fun z => z.1.w) (fun z => z.2.2) x.item v.Rpos v.Rle
    hH hlog le_rfl hs hC hmaster).trans_eq ?_
  ring
end Wang2.Price

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real Filter
open scoped Classical
noncomputable section
namespace Wang2.Rates

variable {x : Axis} {H M N Q R W T A D F B X L k J : ℕ} [hh : R6Large H]
variable {C : ℝ}

open JointTenth.Exchange.Factor Wang2.Price
open WeakChenS1.Geo

lemma block_fits {u : Block} [R6Large u.H] {j : ℕ}
    (h : Fit x u.H u.M u.N u.Q u.R u.W u.T A D) (c : Cuts u.H F B x)
    (p : Position u.N A X) (he : u.e = 1) (hk : u.H = 2^k)
    (hl : u.H ≤ 2*u.L) (hu : u.L ≤ u.H) (hH : 64 ≤ u.H) (slow : R6Slow u.H k J)
    (hg : CompleteAt u.H) (hi : R6Rapid u.H j (r6BoxU u.H) (1/(u.H:ℝ)^2)) :
    Fits u D F B X ((u.H:ℝ)^x.z) := by
  refine ⟨he,?_⟩
  intro P hp ξ hξ
  by_cases hz : B = 0
  · subst B
    have : r3SignedFrequencies 0 = ∅ := by simp [r3SignedFrequencies]
    unfold Exchange.uncutSquare r3SecondExponentialSquare
    simp only [this,sum_empty,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero,sum_const_zero]
    positivity
  have hc := c.active (Nat.pos_of_ne_zero hz)
  have hs := h.make_sizes c p hc
  obtain ⟨_,hd,hw⟩ := h.div_width
  have hb := hs.square hk slow hH hg hi hl hu (by decide) (Or.inl rfl) hd hp ξ hξ
  rw [Panel.scopeSquare,show r3Congruent 1 (Panel.vslot (u.N*u.W) 1) (Ioc X (2*X)) =
      Icc (u.N*u.W) (4*(u.N*u.W)) ×ˢ Ioc X (2*X) by
        ext z;simp [r3Congruent,Panel.vslot,Nat.ModEq,Nat.mod_one]] at hb
  exact hb.trans (r6_mono ((h.match_exponent p hc).2.cost hw))

lemma Fit.cs (h : Fit x H M N Q R W T A D) (c : Cuts H F B x)
    (slow : R6Slow H k J) :
    R6Up H (envelope H M N Q W T A D F ((H:ℝ)^x.z)) (x.v-700*r6ι) := by
  have hH : R6Up H H 1 := ⟨by positivity,by simp⟩
  have h₂ := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have h₄ := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  have hτ := slow.tau (4*H^2) (by
    push_cast;exact (h₄.times (hH.power 2)).raise (by norm_num [r6ι]))
  have h₅ := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 5) (by norm_num)
  have ht := ((hτ.power 2).times (h₂.times (r6_exact H x.z)))
  have h₀ := ((c.f.times (r6_from_eq h.q)).times (r6_from_eq h.n)).times
    (h₂.times (r6_from_eq h.w))
  have h₁ := ((h₀.times (h₂.times (r6_from_eq h.a))).times ht).root
  have hY := (hH.over (r6_lower_mul h.ml h.n.le)).raise (b:=r6ι) (by linarith)
  have h₆ := h₅.plus (h₂.times hY) (by linarith only [r6_ιpos]) le_rfl
  have h₇ := h₂.times (h₆.over (r6_lower_mul (r6_lower_mul h.q.le h.w.le) h.a.le))
  have h₈ := h.mu.over (prod_eq h.d h.t).le
  exact ((h₈.times h₇).times h₁).raise (by
    unfold Axis.z Axis.v Axis.l Axis.y Axis.g Axis.f
    norm_num
    linarith only [r6_ιpos])

lemma Fit.uv (h : Fit x H M N Q R W T A D) (slow : R6Slow H k J) :
    R6Up H (r5DispU H N) (9*r6ι) ∧ R6Up H (r5DispV J 1 R) (3*r6ι) := by
  have h₂ := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have hn := slow.tau (2*N) (by
    push_cast;exact (h₂.times (r6_from_eq h.n)).raise (by unfold r6ι;linarith only [x.nhi]))
  have hd := slow.tauJ (2*1) (by
    push_cast;exact h₂.raise (by norm_num [r6ι]))
  have hr := slow.tauJ (2*R) (by
    push_cast;exact (h₂.times (r6_from_eq h.r)).raise (by unfold r6ι;linarith only [x.rsmall]))
  exact ⟨((r6_unit H).plus ((slow.log.times hn).power 4)
    (by norm_num;linarith only [r6_ιpos]) le_rfl).raise (by norm_num;linarith),
    ((r6_unit H).plus (hd.times hr) (by linarith only [r6_ιpos]) le_rfl).raise (by linarith)⟩

lemma Fit.pay (h : Fit x H M N Q R W T A D) (c : Cuts H F B x)
    (slow : R6Slow H k J) :
    120 * Real.log H * (2 * combined H M N Q R W T A D J F ((H:ℝ)^x.z)) ≤
      (H:ℝ)^(x.v-600*r6ι) := by
  have h₂ := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have h₀ := (bigC (H:=H) (by norm_num : (0:ℝ) ≤ 120) (by norm_num)).times slow.log
  obtain ⟨hu,hv⟩ := h.uv slow
  have hx := h₀.times ((((hu.power 2).times (hv.power 2)).times (hv.power 2)).times (h.cs c slow))
  have ht := ((hu.power 2).times (hv.power 3)).times
    ((r6_unit H).over (by norm_num : (H:ℝ)^(2:ℝ) ≤ (H:ℝ)^2))
  have he := hx.plus ht le_rfl (by
    have hf := x.fpos; unfold r6η at hf
    norm_num [Axis.v,r6ι];linarith only [hf])
  exact ((h₀.times (h₂.times he)).raise (b:=x.v-600*r6ι)
    (by norm_num;linarith only [r6_ιpos])).le

end Wang2.Rates

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real Filter
open scoped Classical
noncomputable section
namespace Wang2.Rates

/-! Two representations of the same coefficient. No support
condition is imposed on the unrestricted product of the two factors
other than their individual size restrictions. -/

structure Shape (H J R W T : ℕ) (ell : ℕ → ℕ → ℂ) where
  a : ℕ → ℝ
  b : ℕ → ℝ
  c : ∀ n, |a n| ≤ (n.divisors.card:ℝ)^J
  d : ∀ n, |b n| ≤ (n.divisors.card:ℝ)^J
  s : ∀ n, a n ≠ 0 → PrimeSupport H n
  t : ∀ n, b n ≠ 0 → PrimeSupport H n
  w : InBox W a
  v : InBox T b
  conv : ∀ r ∈ r4Rs H R, ell 1 r = (divisorConvolution a b r:ℂ)

variable {x : Axis} {H M N Q R W T A D F B X L k J : ℕ} [hh : R6Large H]
variable {ell : ℕ → ℕ → ℂ} {α : ℕ → ℝ}

def block (L M N Q : ℕ) (α : ℕ → ℝ) (u : RightUnits L ell) (s : Shape H J R W T ell) :
    Block :=
  ⟨H,L,M,N,Q,1,R,W,T,1,1,α,ell,s.a,s.b,one_pos,rfl,s.w,s.v,s.s,s.t,u,s.conv⟩

def first (M N Q : ℕ) (α : ℕ → ℝ) (u : RightUnits L ell) (s : Shape H J R W T ell)
    (y : Shape H J R A D ell) : Exchange.Factor (block L M N Q α u s) where
  U := slice L R A y.a
  V := slice L R D y.b
  a i := y.a i
  b i := y.b i
  tags i hi := by
    obtain ⟨_,_,ho,hc,hn⟩ := mem_filter.mp hi
    exact ⟨y.s i hn,ho,hc,Nat.coprime_one_right i⟩
  cols i hi := by
    obtain ⟨_,_,ho,hc,hn⟩ := mem_filter.mp hi
    exact ⟨y.t i hn,ho,hc,Nat.coprime_one_right i⟩
  law _ hr _ := Block.split (x:=block L M N Q α u y) hr

omit hh in
lemma first_split (u : RightUnits L ell) (s : Shape H J R W T ell)
    (y : Shape H J R A D ell) (hr : 2*R ≤ H) (ha : 0 < A) (hd : 0 < D) :
    (first M N Q α u s y).Split A D J := by
  refine ⟨ha,hd,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨hm,hlt,_⟩ := mem_filter.mp hi
    exact ⟨(mem_Icc.mp hm).1,(mem_Icc.mp hm).2,hlt.le.trans hr⟩
  · intro i hi
    obtain ⟨hm,hlt,_⟩ := mem_filter.mp hi
    exact ⟨(mem_Icc.mp hm).1,(mem_Icc.mp hm).2,hlt.le.trans hr⟩
  · intro i hi
    change ‖(y.a i:ℂ)‖ ≤ r5DispV J 1 R
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact slice_bound one_pos y.c i hi
  · intro i hi
    change ‖(y.b i:ℂ)‖ ≤ r5DispV J 1 R
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact slice_bound one_pos y.d i hi

include hh in
lemma Fit.smallE (h : Fit x H M N Q R W T A D) :
    Real.log N / Real.log H < 4399/10000 := by
  have hn : r6Log H N = x.n := by
    exact le_antisymm (r6_exp_le ((r6_log_eq (pos_eq h.n)).le.trans h.n.ge))
      (r6_exp_le (h.n.le.trans (r6_log_eq (pos_eq h.n)).ge))
  change r6Log H N < _
  rw [hn];linarith only [x.nhi]

include hh in
lemma Fit.rmax (h : Fit x H M N Q R W T A D) : 2*R ≤ H := by
  have hc := (r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times (r6_from_eq h.r)
  exact le_nat (n:=2*R) (by push_cast;exact hc : R6Up H _ (r6ι+x.r))
    (by unfold r6ι;linarith only [x.rsmall])

include hh in
lemma Fit.nmax (h : Fit x H M N Q R W T A D) : N ≤ H :=
  le_nat (r6_from_eq h.n) (by linarith only [x.nhi])

include hh in
lemma Fit.mpos (h : Fit x H M N Q R W T A D) : 0 < M := by
  exact_mod_cast (Real.rpow_pos_of_pos r6_pos _).trans_le h.ml

omit hh in
lemma short_bound (hw : ∀ n : ℕ, |α n| ≤ (Real.log H*(n.divisors.card:ℝ))^4)
    (n : ℕ) (hn : n ∈ Ioc N (2*N)) : |α n| ≤ r5DispU H N := by
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
  have ht := r3Tau_bound (Nat.zero_lt_of_lt h₁) h₂
  unfold r5DispU
  have hl := Real.log_natCast_nonneg H
  refine (hw n).trans (le_add_of_nonneg_of_le zero_le_one ?_)
  gcongr

lemma Fit.valid (h : Fit x H M N Q R W T A D) (lp : 0 < L) (hl : L ≤ H) (lg : 64 ≤ H)
    (u : RightUnits L ell) (s : Shape H J R W T ell)
    (hd : 1 ∈ r4Ds H 1) (hw : W*T ≤ 2*R) (hv : R4Lambda J 1 R H ell)
    (hc : ∀ n : ℕ, |α n| ≤ (Real.log H*(n.divisors.card:ℝ))^4) :
    (block L M N Q α u s).Valid J (r6DispF N Q 1 1) (r6DispB M Q 1 R (r6BoxU H))
      (r6BoxU H) 1 (4*(W:ℝ)*T) := by
  have hF := le_nat h.cuts.f (by unfold r6ι;linarith only [x.fsmall])
  have hB := h.ceil
  have hδ : 0 < r6BoxU H := Real.rpow_pos_of_pos r6_pos _
  have ha : 1 ∈ r4Aux H N := by simp [r4Aux,h.smallE]
  have he : r4ZeroE H N = 1 := ite_eq_left h.smallE
  refine ⟨lg,lp,hl,h.mpos,pos_eq h.n,h.nmax,pos_eq h.q,one_pos,pos_eq h.r,h.rmax,
    pos_eq h.w,pos_eq h.t,hF,hB,ha,by exact (show 1 ≤ H by omega),hd,hw,h.amin,
    ?_,hδ,Nat.le_ceil _,le_rfl,by positivity,?_,short_bound hc,r5_coefC hv hd,
    slice_bound one_pos s.c,slice_bound one_pos s.d⟩
  · change 2*N ≤ Q*1*r4ZeroE H N*r6DispF N Q 1 1
    rw [he];exact r6_f_lower (pos_eq h.q) one_pos one_pos N
  · intro w t h₁ h₂
    refine ⟨1,one_pos,by simp,one_dvd _,?_⟩
    rw [Nat.cast_one,mul_one]
    exact_mod_cast (Nat.mul_le_mul (s.w w h₁).2.le (s.v t h₂).2.le).trans_eq
      (show 2*W*(2*T) = 4*W*T by ring)

end Wang2.Rates

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real Filter
open scoped Classical
noncomputable section
namespace Wang2.Rates

/-! Uniform bound for the good part of the moving-residue
variance. The form and normalization on the two sides are those
of MoveCosts.lean from FouvryIwaniec1983GoldbachUpperBound34over9. -/

variable {x : Axis} {H M N Q R W T A D F B X L k J : ℕ} [hh : R6Large H]
variable {ell : ℕ → ℕ → ℂ} {α : ℕ → ℝ} {a i : ℕ} {C : ℝ}

lemma Fit.fee (h : Fit x H M N Q R W T A D)
    (ha : (Real.log H)^a ≤ (H:ℝ)^r6ι) : (H:ℝ)^(x.v-600*r6ι) ≤ r4V0 H M N Q 1 a := by
  have hL : R6Up H ((Real.log H)^a) r6ι := ⟨pow_nonneg (Real.log_pos hh.large).le _,ha⟩
  have hv := (r6_exact H (x.v-600*r6ι)).times ((r6_from_eq h.q).times hL)
  have hN := r6_lower_mul h.n.le h.n.le
  have hQ := pos_eq h.q
  have hL' := Real.log_pos hh.large
  rw [r4V0,Nat.cast_one,mul_one,le_div_iff₀ (by positivity),sq]
  exact hv.le.trans ((r6_mono (by unfold Axis.v Axis.f;linarith only [r6_ιpos])).trans
    (r6_lower_mul h.ml hN))

lemma Fit.against (h : Fit x H M N Q R W T A D) (lp : 0 < L) (hl : L ≤ H)
    (lg : 64 ≤ H) (log : 1 ≤ Real.log H) (u : RightUnits L ell)
    (s : Shape H J R W T ell) (y : Shape H J R A D ell)
    (hw : W*T ≤ 2*R) (hv : R4Lambda J 1 R H ell)
    (hc : ∀ n : ℕ, |α n| ≤ (Real.log H*(n.divisors.card:ℝ))^4)
    (hu : ShortUnits L α) (slow : R6Slow H k J)
    (hk : H = 2^k) (hL : H ≤ 2*L) (hg : WeakChenS1.Geo.CompleteAt H)
    (hi : R6Rapid H i (r6BoxU H) (1/(H:ℝ)^2))
    (ha : (Real.log H)^a ≤ (H:ℝ)^r6ι) :
    goodCost H L M N Q 1 R α ell ≤ r4V0 H M N Q 1 a := by
  have hnn : 0 ≤ r4V0 H M N Q 1 a := by have := Real.log_natCast_nonneg H;unfold r4V0;positivity
  refine (sum_reduction (A:=α) (ell:=ell) (H:=H) (L:=L) (M:=M)
    (N:=N) (Q:=Q) (R:=R) (D:=1) (fun _ _ => r4V0 H M N Q 1 a) ?_).trans ?_
  swap
  · have haux : r4Aux H N = {1} := ite_eq_left h.smallE
    have hd : dBand H L 1 ⊆ {1} := by
      intro d hd
      have hd' := mem_Ico.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
      rw [mem_singleton];omega
    simp only [haux,sum_singleton]
    exact (sum_le_sum_of_subset_of_nonneg (f:=fun _ => r4V0 H M N Q 1 a) hd (fun _ _ _ => hnn)).trans_eq
      (by simp)
  intro d hd e he
  have hd' := (mem_filter.mp hd).1
  have had := mem_Ico.mp (mem_filter.mp (mem_filter.mp hd').1).1
  have h₁ : d = 1 := by omega
  have h₂ : e = 1 := by simpa [r4Aux,h.smallE] using he
  subst d e
  by_cases hb : (r4Band R).Nonempty
  swap
  · have hz : ∀ r ∈ r4Rs H R, ell 1 r = 0 := fun r hr => (hb ⟨r,(mem_filter.mp hr).1⟩).elim
    rw [sum_eq_zero (fun _ _ => zero_pairs hz),norm_zero]
    exact hnn
  have h₀ := h.valid lp hl lg u s hd' hw hv hc
  have hw' := first_split (M:=M) (N:=N) (Q:=Q) (α:=α) u s y h.rmax (pos_eq h.a) (pos_eq h.d)
  have ha' := le_nat (r6_from_eq h.a) (by linarith only [x.asmall])
  have hhh : R6Large (block L M N Q α u s).H := hh
  have he₁ := block_fits (u:=block L M N Q α u s) h h.cuts
    (show Position N A (N*A) from ⟨le_rfl,by omega⟩) rfl hk hL hl lg slow hg hi
  have he₂ := block_fits (u:=block L M N Q α u s) h h.cuts
    (show Position N A (2*(N*A)) from ⟨by omega,le_rfl⟩) rfl hk hL hl lg slow hg hi
  exact (Price.Split.good hw' h₀ hb hu ha' log (by positivity) he₁ he₂ (h.qle.trans h.nmax) hi).trans
    ((h.pay h.cuts slow).trans (h.fee ha))

def Contract (H J M N Q R : ℕ) (ell : ℕ → ℕ → ℂ) : Prop :=
  ∃ (x : Axis) (W T A D : ℕ),
    Fit x H M N Q R W T A D ∧ W*T ≤ 2*R ∧
      Nonempty (Shape H J R W T ell) ∧ Nonempty (Shape H J R A D ell)

theorem good_pay (J a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2:ℕ)^k
      ∀ (L M N Q R : ℕ) (α : ℕ → ℝ) (ell : ℕ → ℕ → ℂ),
      H ≤ 2*L → L ≤ H → RightUnits L ell → R4Lambda J 1 R H ell →
      (∀ n : ℕ, |α n| ≤ (Real.log H*(n.divisors.card:ℝ))^4) →
      ShortUnits L α → Contract H J M N Q R ell →
      goodCost H L M N Q 1 R α ell ≤ r4V0 H M N Q 1 a := by
  have hgeo := WeakChenS1.Geo.complete_of_single WeakChenS1.Geo.single_input
  obtain ⟨j,hj⟩ := r6_rapid 2 (show (0:ℝ) < 1/1000000 by norm_num)
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [ht.eventually r6_large,ht.eventually hj,r6_slow J,
    hu.eventually (abl_eventually_logPower_mul_le_rpow a (C := 1) one_pos r6_ιpos),
    (Real.tendsto_log_atTop.comp hu).eventually_ge_atTop 1,ht.eventually_ge_atTop 64,
    ht.eventually hgeo]
    with k h₀ h₁ h₂ h₃ h₄ h₅ h₆ H L M N Q R α ell hL hl u hv hc hU hct
  have : R6Large H := h₀
  obtain ⟨x,W,T,A,D,h,hw,⟨s⟩,⟨y⟩⟩ := hct
  have lp : 0 < L := by change 64 ≤ H at h₅;omega
  exact h.against lp hl h₅ h₄ u s y hw hv hc hU h₂ rfl hL h₆
    h₁ (by simpa only [Function.comp_apply,one_mul] using h₃)

end Wang2.Rates

end
end
