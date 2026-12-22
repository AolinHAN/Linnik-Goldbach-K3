import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.MovingResidue
import Conjectures.Goldbach.RoughSemiprimeJointTenth.RosserAllocation

/-!
Adapted from Conjectures.Goldbach.RoughSemiprimeJointTenth.WeightedDistribution,
goldbach-proofs 535756d182695a46dcc52db63def774131db933d, Apache-2.0.
The two cuts of a three-factor residual convolution share the final
factor. Its minimum support point bounds that of the last two factors.
-/

section
open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real Filter
open scoped Classical
noncomputable section
namespace Wang2.Pack
open Variance Rates

/-! Only upper bounds on the individual weights are needed. A
nonzero term witnesses all four lower bounds at the same modulus. -/

structure Size (H N Q R W T A D : ℕ) : Prop where
  n : 24/1000 ≤ r6Log H N ∧ r6Log H N ≤ 4175/10000
  p : 0 < N
  q : 0 < Q
  r : 0 < R
  w : 0 < W
  t : 0 < T
  a : 0 < A
  d : 0 < D
  qmax : R6Up H Q (r6Log H N - 12*r6η)
  rmax : R6Up H R (58235/100000-r6Log H N)
  aw : R6Up H ((A*W:ℕ):ℝ) (1-2*r6Log H N-10*r6η)
  dual : (r6Log H D + r6Log H T)/2 + (2*(r6Log H N+r6Log H R)-1) ≤ 24893/100000
  bound : r6Log H D + r6Log H T ≤ 228/1000
  ordered : r6Log H T ≤ r6Log H D
  wt : R ≤ 4*W*T ∧ W*T ≤ 2*R
  ad : R ≤ 4*A*D ∧ A*D ≤ 2*R

variable {H M N Q R W T A D P : ℕ} [hh : R6Large H]

include hh in
lemma product_range {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : c ≤ 4*a*b ∧ a*b ≤ 2*c) :
    r6Log H c-r6ι ≤ r6Log H a+r6Log H b ∧
    r6Log H a+r6Log H b ≤ r6Log H c+r6ι := by
  have h4 := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  have h2 := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have hx := ((h4.times (r6_up ha)).times (r6_up hb)).of_le (Nat.cast_nonneg c)
    (by exact_mod_cast h.1)
  have hy := (h2.times (r6_up hc)).of_le (Nat.cast_nonneg (a*b)) (by exact_mod_cast h.2)
  have hx' := r6_exp_le ((r6_log_eq hc).le.trans hx.le)
  have hy' := r6_exp_le ((prod_eq (r6_log_eq ha) (r6_log_eq hb)).le.trans hy.le)
  constructor <;> linarith

include hh in
lemma Size.qhi (h : Size H N Q R W T A D) : r6Log H Q+10*r6η ≤ r6Log H N := by
  have he := r6_exp_le ((r6_log_eq h.q).le.trans h.qmax.le)
  unfold r6η at he ⊢;linarith only [he]

include hh in
lemma Size.total (h : Size H N Q R W T A D) : r6Log H N+r6Log H R ≤ 58235/100000 := by
  have he := r6_exp_le ((r6_log_eq h.r).le.trans h.rmax.le)
  linarith only [he]

include hh in
lemma Size.diag (h : Size H N Q R W T A D) :
    2*(r6Log H N+r6Log H R)-1+4*r6η ≤ r6Log H D+r6Log H T := by
  have he := r6_exp_le ((prod_eq (r6_log_eq h.a) (r6_log_eq h.w)).le.trans h.aw.le)
  have h₁ := (product_range (H:=H) h.a h.d h.r h.ad).1
  have h₂ := (product_range (H:=H) h.w h.t h.r h.wt).1
  unfold r6ι at h₁ h₂;unfold r6η at he ⊢;linarith only [he,h₁,h₂]

def Size.axis (h : Size H N Q R W T A D) : Axis :=
  ⟨r6Log H N,r6Log H Q,r6Log H R,r6Log H W,r6Log H T,r6Log H A,r6Log H D,
    h.n.1,by linarith only [h.n.2],r6_log_nn h.q,h.qhi,r6_log_nn h.r,
    by linarith only [h.total],r6_log_nn h.w,r6_log_nn h.t,r6_log_nn h.a,r6_log_nn h.d,
    product_range h.w h.t h.r h.wt,product_range h.a h.d h.r h.ad,h.diag,h.dual,h.bound,h.ordered⟩

variable {b c : ℕ → ℝ}

lemma Size.fit (h : Size H N Q R W T A D) (hp : Physical H P M N b c)
    (hP : 4*(Real.log H)^P ≤ (H:ℝ)^r6ι) :
    Fit h.axis H M N Q R W T A D := by
  have hn := h.p
  have hN := r6_log_eq (H:=H) hn
  refine ⟨hN,r6_log_eq h.q,r6_log_eq h.r,r6_log_eq h.w,r6_log_eq h.t,
    r6_log_eq h.a,r6_log_eq h.d,?_,?_,h.wt.1,h.ad.2⟩
  · change (H:ℝ)^(1-r6Log H N-r6ι) ≤ M
    rw [Real.rpow_sub r6_pos,Real.rpow_sub r6_pos,Real.rpow_one,hN]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos r6_pos _)).mpr
    apply (div_le_iff₀ (by positivity : 0 < (N:ℝ))).mpr
    exact hp.lower.trans (by
      rw [show 4*(M:ℝ)*N*(Real.log H)^P = M*(4*(Real.log H)^P)*N by ring]
      gcongr)
  · refine ⟨by positivity,?_⟩
    change (M:ℝ) ≤ (H:ℝ)^(1-r6Log H N)
    rw [Real.rpow_sub r6_pos,Real.rpow_one,hN,le_div_iff₀ (by positivity : 0 < (N:ℝ))]
    exact_mod_cast hp.upper

include hh in
lemma Size.scale (h : Size H N Q R W T A D) : Scale H N Q 1 R := by
  have he : Real.log N / Real.log H < 4399/10000 := by
    change r6Log H N < _;linarith only [h.n.2]
  have he' : r4ZeroE H N = 1 := ite_eq_left he
  have h₂ := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  refine ⟨h.q,one_pos,h.r,rfl,?_,?_,he,?_⟩
  · exact_mod_cast ((h₂.times h.rmax).raise (b:=1)
      (by unfold r6ι;linarith only [h.n.1])).le.trans_eq (Real.rpow_one _)
  · exact_mod_cast ((h₂.times h.qmax).raise (b:=r6Log H N)
      (by unfold r6ι r6η;linarith)).le.trans_eq (r6_log_eq h.p)
  · rw [he',mul_one,mul_one]
    exact ((h.qmax.times (r6_exact H (1/1000000))).raise (b:=r6Log H N)
      (by unfold r6η;linarith)).le.trans_eq (r6_log_eq h.p)

include hh in
lemma Size.mixed (h : Size H N Q R W T A D) (hp : Physical H P M N b c)
    (hP : 4*(Real.log H)^P ≤ (H:ℝ)^r6ι) : Mixed H M Q 1 R := by
  have he := (h.fit hp hP).ml
  have h₈ := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 8) (by norm_num)
  have hx := (r6_exact H (2*r6η)).times ((h₈.times h.qmax).times h.rmax)
  unfold Mixed
  rw [mul_one,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact (hx.raise (b:=1-r6Log H N-r6ι)
    (by unfold r6η r6ι;linarith only [h.n.2])).le.trans he

end Wang2.Pack

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real Filter
open scoped Classical
noncomputable section
namespace Wang2.Pack
open Variance Rates

/-! A coefficient in a short multiplicative interval. The product
of two such intervals has ratio at most 25/16 and therefore lies
in an interval with endpoint ratio two. -/

abbrev Weight := ArithmeticFunction ℝ
def Small (J : ℕ) (f : Weight) := ∀ n, |f n| ≤ (n.divisors.card:ℝ)^J
def Unit (L : ℕ) (f : Weight) := ∀ n, f n ≠ 0 → L.Coprime n
def Rough (H : ℕ) (f : Weight) := ∀ n, f n ≠ 0 → PrimeSupport H n
def Thin (f : Weight) := ∀ m n, f m ≠ 0 → f n ≠ 0 → 4*m ≤ 5*n
def Capped (H : ℕ) (u : ℝ) (f : Weight) := ∀ n, f n ≠ 0 → R6Up H n u
def Active (f : Weight) := ∃ n, f n ≠ 0

structure Atom (H L J : ℕ) (u : ℝ) (f : Weight) : Prop where
  small : Small J f
  unit : Unit L f
  cap : Capped H u f
  rough : Rough H f
  thin : Thin f

variable {f g a b c : Weight} {H J K L n m : ℕ} {u v : ℝ}

lemma pos (h : f n ≠ 0) : 0 < n := Nat.pos_of_ne_zero fun e => h (by simp [e])

lemma mul_item (h : (f*g) n ≠ 0) : ∃ x y, x*y = n ∧ f x ≠ 0 ∧ g y ≠ 0 := by
  rw [ArithmeticFunction.mul_apply] at h
  obtain ⟨z,hz,hn⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨z.1,z.2,(Nat.mem_divisorsAntidiagonal.mp hz).1,
    left_ne_zero_of_mul hn,right_ne_zero_of_mul hn⟩

lemma Small.increase (h : Small J f) (le : J ≤ K) : Small K f := by
  intro n
  by_cases hn : f n = 0
  · rw [hn,abs_zero];positivity
  exact (h _).trans (WangS1.Trilinear.up_tau le (pos hn))

lemma mul_eval (f g : Weight) (n : ℕ) :
    (f*g) n = divisorConvolution f g n := by
  rw [mul_comm f g, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun d e => g d * f e)]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma Small.times (h : Small J f) (h' : Small J g) : Small (J+J+1) (f*g) := by
  intro n
  rw [mul_eval]
  exact WangS1.Trilinear.conv_size (W:=f) (T:=g) le_rfl (fun i => ⟨h i,h' i⟩)

lemma Unit.times (h : Unit L f) (h' : Unit L g) : Unit L (f*g) := by
  intro n hn
  obtain ⟨x,y,rfl,hx,hy⟩ := mul_item hn
  exact (h _ hx).mul_right (h' _ hy)

lemma Rough.times (h : Rough H f) (h' : Rough H g) : Rough H (f*g) := by
  intro n hn
  obtain ⟨x,y,rfl,hx,hy⟩ := mul_item hn
  exact ⟨Nat.mul_pos (pos hx) (pos hy),rough_product (h _ hx) (h' _ hy)⟩

lemma Capped.times [R6Large H] (h : Capped H u f) (h' : Capped H v g) :
    Capped H (u+v) (f*g) := by
  intro n hn
  obtain ⟨x,y,rfl,hx,hy⟩ := mul_item hn
  rw [Nat.cast_mul]
  exact (h _ hx).times (h' _ hy)

def Tight (f : Weight) := ∀ m n, f m ≠ 0 → f n ≠ 0 → m < 2*n

lemma Thin.tight (h : Thin f) : Tight f := by
  intro m n hm hn
  have := h _ _ hm hn
  have := pos hn
  omega

lemma Thin.times (h : Thin f) (h' : Thin g) : Tight (f*g) := by
  intro m n hm hn
  have hn' := pos hn
  obtain ⟨x,y,rfl,hx,hy⟩ := mul_item hm
  obtain ⟨s,t,rfl,hs,ht⟩ := mul_item hn
  have he := Nat.mul_le_mul (h _ _ hx hs) (h' _ _ hy ht)
  linarith only [he,hn']

lemma Tight.box (h : Tight f) (ha : Active f) :
    ∃ n, 0 < n ∧ f n ≠ 0 ∧ InBox n f := by
  have he : ∃ n, f n ≠ 0 := ha
  have h₀ := Nat.find_spec he
  exact ⟨Nat.find he,pos h₀,h₀,fun _ hx => ⟨Nat.find_min' he hx,h _ _ hx h₀⟩⟩

def Index (J : ℕ) := (J+J+1)+(J+J+1)+1

lemma Atom.triple {w : ℝ} (h : Atom H L J u a) (h' : Atom H L J v b) (h'' : Atom H L J w c) :
    Small (Index J) (a*b*c) ∧ Unit L (a*b*c) ∧ Rough H (a*b*c) :=
  ⟨(h.small.times h'.small).times (h''.small.increase (by omega)),
    (h.unit.times h'.unit).times h''.unit,(h.rough.times h'.rough).times h''.rough⟩

lemma mul_lengths {A B R : ℕ} (h : InBox A f) (h' : InBox B g)
    (hn : n ∈ r4Rs H R) (hm : (f*g) n ≠ 0) : R ≤ 4*A*B ∧ A*B ≤ 2*R := by
  obtain ⟨x,y,rfl,hx,hy⟩ := mul_item hm
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp (mem_filter.mp (mem_filter.mp hn).1).1
  exact ⟨h₁.trans ((Nat.mul_le_mul (h _ hx).2.le (h' _ hy).2.le).trans_eq (by ring)),
    (Nat.mul_le_mul (h _ hx).1 (h' _ hy).1).trans h₂.le⟩

def right (f : Weight) (_ r : ℕ) : ℂ := f r
def left (f : Weight) (q _ : ℕ) : ℂ := f q

lemma Small.rightBound (h : Small J f) (R H : ℕ) : R4Lambda J 1 R H (right f) := by
  intro d hd r _
  have hd' := (mem_filter.mp (mem_filter.mp hd).1).2.1.pos
  have hc : 1 ≤ d.divisors.card := card_pos.mpr ⟨d,Nat.mem_divisors.mpr ⟨dvd_refl d,hd'.ne'⟩⟩
  rw [right,Complex.norm_real,Real.norm_eq_abs]
  exact (h r).trans (le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (by exact_mod_cast hc)))

lemma Small.leftBound (h : Small J f) (Q H : ℕ) : R4Gamma J Q 1 H (left f) := by
  intro q _ _ _
  rw [left,Complex.norm_real,Real.norm_eq_abs]
  exact h q

lemma Unit.rightUnits (h : Unit L f) : RightUnits L (right f) := by
  intro d r hr
  exact h r (fun he => hr (by simp [right,he]))

end Wang2.Pack

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real Filter
open scoped Classical
noncomputable section
namespace Wang2.Pack
open Variance Rates

/-! Pairing a modulus coefficient with the discrepancy, and summing
the individual factor intervals without boundary errors. -/

def assess (H : ℕ) (f : Weight) (p : ℕ → ℝ) := ∑ d ∈ Icc 1 H, f d * p d
def part (H L Q R : ℕ) (f g : Weight) (p : ℕ → ℝ) :=
  ∑ i ∈ qBand L Q, ∑ j ∈ r4Rs H R, f i * g j * p (i*j)
def scales (k : ℕ) := (range (k+1)).image fun i => (2:ℕ)^i

variable {H L Q R k J : ℕ} {f g : Weight} {p : ℕ → ℝ}

lemma assess_rows (h : ∀ i j, f i ≠ 0 → g j ≠ 0 → i*j ≤ H) :
    assess H (f*g) p = ∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H, f i*g j*p (i*j) := by
  let S := Icc 1 H ×ˢ Icc 1 H
  let T := S.filter fun x => x.1*x.2 ≤ H
  let F (x : ℕ × ℕ) := f x.1*g x.2*p (x.1*x.2)
  have hf : ∀ x ∈ T, x.1*x.2 ∈ Icc 1 H := by
    intro x hx
    obtain ⟨hx,ho⟩ := mem_filter.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    exact mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp ha).1 (mem_Icc.mp hb).1,ho⟩
  have ht : ∑ x ∈ T, F x = ∑ x ∈ S, F x := by
    refine sum_subset (filter_subset _ _) fun x hx hn => ?_
    by_cases hz : f x.1 = 0
    · simp [F,hz]
    by_cases hv : g x.2 = 0
    · simp [F,hv]
    exact (hn (mem_filter.mpr ⟨hx,h x.1 x.2 hz hv⟩)).elim
  rw [← sum_product (f:=F)]
  change _ = ∑ x ∈ S, F x
  rw [← ht,← sum_fiberwise_of_maps_to hf]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hd
  have he : T.filter (fun x => x.1*x.2=d) = d.divisorsAntidiagonal := by
    ext x
    rw [mem_filter,Nat.mem_divisorsAntidiagonal]
    refine ⟨fun h => ⟨h.2,Nat.ne_of_gt h₁⟩,fun h => ⟨?_,h.1⟩⟩
    have h₃ : x.1*x.2 ≤ H := h.1.trans_le h₂
    have h₄ : 0 < x.1*x.2 := h₁.trans_eq h.1.symm
    have hb := Nat.pos_of_mul_pos_left h₄
    have ha := Nat.pos_of_mul_pos_right h₄
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr
      ⟨ha,(Nat.le_mul_of_pos_right _ hb).trans h₃⟩,mem_Icc.mpr
      ⟨hb,(Nat.le_mul_of_pos_left _ ha).trans h₃⟩⟩,h₃⟩
  rw [he,ArithmeticFunction.mul_apply,sum_mul]
  exact sum_congr rfl fun x hx => by unfold F;rw [(Nat.mem_divisorsAntidiagonal.mp hx).1]

lemma d_eq [hh : R6Large H] : dBand H L 1 = {1} := by
  ext i
  rw [mem_singleton]
  constructor
  · intro h
    have := mem_Ico.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1
    omega
  rintro rfl
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨r4_mem_band (by decide) (by simp [r4Dyad]),?_,?_⟩,
    Nat.coprime_one_right L⟩
  · rw [Nat.cast_one]
    exact Real.one_le_rpow hh.large.le (by norm_num)
  · rw [smoothMask_apply]
    exact ite_eq_left ⟨one_ne_zero,fun p hp hd => (hp.ne_one (Nat.eq_one_of_dvd_one hd)).elim⟩

lemma part_eq [R6Large H] :
    (part H L Q R f g p:ℂ) = moveForm H L Q 1 R (left f) (right g) p := by
  simp only [part,moveForm,d_eq,sum_singleton,one_mul,left,right,Complex.ofReal_sum,
    Complex.ofReal_mul]

lemma scales_mem {n : ℕ} (hn : n ≤ 2^k) : r4Dyad n ∈ scales k := by
  have ht := Nat.log_mono_right (b:=2) hn
  rw [Nat.log_pow (by decide)] at ht
  exact mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le ht),rfl⟩

lemma dyads (t : ℕ → ℝ) (S : Finset ℕ) (B : ℕ → Finset ℕ)
    (hs : S ⊆ Icc 1 (2^k)) (hb : ∀ Q n, n ∈ B Q → r4Dyad n = Q)
    (ht : ∀ n, t n ≠ 0 → n ∈ S ∧ n ∈ B (r4Dyad n)) :
    ∑ n ∈ S, t n = ∑ Q ∈ scales k, ∑ n ∈ B Q, t n := by
  rw [← sum_fiberwise_of_maps_to (fun i hi => scales_mem (mem_Icc.mp (hs hi)).2) t]
  refine sum_congr rfl fun q hq => ?_
  rw [← sum_filter_ne_zero,← sum_filter_ne_zero (s:=B q)]
  congr 1
  ext i
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1.2 ▸ (ht i h.2).2,h.2⟩,
    fun h => ⟨⟨(ht i h.2).1,hb q i h.1⟩,h.2⟩⟩

end Wang2.Pack

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real Filter
open scoped Classical
noncomputable section
namespace Wang2.Pack
open Variance Rates

/-! One factor is kept in the common modulus. Three further factors
supply two cuts by associativity of Dirichlet convolution. -/

structure Limits (ν q u v w : ℝ) : Prop where
  small : q ≤ ν-12*r6η
  span : u+v+w ≤ 58235/100000-ν
  near : u+v/2 ≤ 499995/1000000-ν
  dual : (v+w+w)/2 + (2*(ν+(u+v+w))-1) ≤ 24893/100000
  bound : v+w+w ≤ 228/1000

structure Packet (H L J : ℕ) (ν : ℝ) (f a b c : Weight) : Prop where
  sizes : ∃ q u v w : ℝ, Limits ν q u v w ∧
    Small J f ∧ Unit L f ∧ Capped H q f ∧
    Atom H L J u a ∧ Atom H L J v b ∧ Atom H L J w c

variable {f a b c : Weight} {H J L M N P Q R : ℕ}
    {ν q u v w : ℝ} {α β : ℕ → ℝ}

lemma Packet.bounds (h : Packet H L J ν f a b c) :
    Small (Index J) f ∧ Unit L f ∧ Small (Index J) (a*b*c) ∧
    Unit L (a*b*c) ∧ Rough H (a*b*c) := by
  obtain ⟨_,_,_,_,_,hs,hu,_,ha,hb,hc⟩ := h.sizes
  exact ⟨hs.increase (by unfold Index;omega),hu,ha.triple hb hc⟩

lemma Packet.cap [R6Large H] (h : Packet H L J ν f a b c) :
    Capped H (ν-12*r6η) f ∧ Capped H (58235/100000-ν) (a*b*c) := by
  obtain ⟨_,_,_,_,z,_,_,hf,ha,hb,hc⟩ := h.sizes
  exact ⟨fun _ he => (hf _ he).raise z.small,
    fun _ he => (((ha.cap.times hb.cap).times hc.cap) _ he).raise z.span⟩

lemma Packet.size [R6Large H] (h : Packet H L J (r6Log H N) f a b c)
    (hn : 24/1000 ≤ r6Log H N ∧ r6Log H N ≤ 4175/10000) (hp : 0 < N)
    {i j : ℕ} (hi : i ∈ qBand L Q) (hq : f i ≠ 0) (hj : j ∈ r4Rs H R) (hr : (a*b*c) j ≠ 0) :
    ∃ W T A D : ℕ, Size H N Q R W T A D ∧ InBox W ⇑(a*b : Weight) ∧ InBox T c ∧
      InBox A a ∧ InBox D ⇑(b*c : Weight) := by
  obtain ⟨q,u,v,w,z,_,_,_,ha,hb,hc⟩ := h.sizes
  have hi' := mem_Ico.mp (mem_filter.mp (mem_filter.mp hi).1).1
  have hj' := mem_Ico.mp (mem_filter.mp (mem_filter.mp hj).1).1
  have hpq : 0 < Q := by have := hi'.2;omega
  have hpr : 0 < R := by have := hj'.2;omega
  obtain ⟨l,r,_,hl,ht⟩ := mul_item hr
  have hr' : (a*(b*c)) j ≠ 0 := by rw [← mul_assoc]; exact hr
  obtain ⟨e,d,_,he,hd⟩ := mul_item hr'
  obtain ⟨W,hW,h₁,hw⟩ := (ha.thin.times hb.thin).box ⟨l,hl⟩
  obtain ⟨T,hT,h₂,ht'⟩ := hc.thin.tight.box ⟨r,ht⟩
  obtain ⟨A,hA,h₃,ha'⟩ := ha.thin.tight.box ⟨e,he⟩
  obtain ⟨D,hD,h₄,hd'⟩ := (hb.thin.times hc.thin).box ⟨d,hd⟩
  have hD' := r6_exp_le ((r6_log_eq hD).le.trans ((hb.cap.times hc.cap) _ h₄).le)
  have hT' := r6_exp_le ((r6_log_eq hT).le.trans (hc.cap _ h₂).le)
  have hR' : r6Log H R ≤ u+v+w := by
    apply r6_exp_le (H:=H)
    exact (r6_log_eq hpr).le.trans ((Nat.cast_le.mpr hj'.1).trans
      (((ha.cap.times hb.cap).times hc.cap) _ hr).le)
  refine ⟨W,T,A,D,⟨hn,hp,hpq,hpr,hW,hT,hA,hD,
    (h.cap.1 _ hq).of_le (by positivity) (Nat.cast_le.mpr hi'.1),
    (h.cap.2 _ hr).of_le (by positivity) (Nat.cast_le.mpr hj'.1),?_,?_,?_,?_,
    mul_lengths hw ht' hj hr,mul_lengths ha' hd' hj hr'⟩,hw,ht',ha',hd'⟩
  · rw [Nat.cast_mul]
    exact ((ha.cap _ h₃).times ((ha.cap.times hb.cap) _ h₁)).raise
      (by unfold r6η;linarith only [z.near])
  · linarith only [z.dual,hD',hT',hR']
  · linarith only [z.bound,hD',hT']
  · obtain ⟨m,n,hmn,hm,hn⟩ := mul_item h₄
    have hTD : T ≤ D := (ht' n hn).1.trans
      ((Nat.le_mul_of_pos_left n (pos hm)).trans_eq hmn)
    exact r6_exp_le ((r6_log_eq hT).le.trans ((Nat.cast_le.mpr hTD).trans (r6_log_eq hD).ge))

lemma Packet.contract [hh : R6Large H] (h : Packet H L J (r6Log H N) f a b c)
    (hn : 24/1000 ≤ r6Log H N ∧ r6Log H N ≤ 4175/10000)
    (hp : Physical H P M N β α) (hP : 4*(Real.log H)^P ≤ (H:ℝ)^r6ι)
    {i j : ℕ} (hi : i ∈ qBand L Q) (hq : f i ≠ 0) (hj : j ∈ r4Rs H R) (hr : (a*b*c) j ≠ 0) :
    Scale H N Q 1 R ∧ Mixed H M Q 1 R ∧ Contract H (Index J) M N Q R (right (a*b*c)) := by
  obtain ⟨_,_,_,_,_,_,_,_,ha,hb,hc⟩ := h.sizes
  obtain ⟨W,T,A,D,s,hw,ht,ha',hd⟩ :=
    h.size hn (by have := hp.short; omega) hi hq hj hr
  have hl : J+J+1 ≤ Index J := by unfold Index;omega
  have hk : J ≤ Index J := by unfold Index;omega
  refine ⟨s.scale,s.mixed hp hP,s.axis,W,T,A,D,s.fit hp hP,s.wt.2,
    ⟨⟨⇑(a*b : Weight),c,(ha.small.times hb.small).increase hl,hc.small.increase hk,
      ha.rough.times hb.rough,hc.rough,hw,ht,?_⟩⟩,
    ⟨⟨a,⇑(b*c : Weight),ha.small.increase hk,(hb.small.times hc.small).increase hl,
      ha.rough,hb.rough.times hc.rough,ha',hd,?_⟩⟩⟩
  · intro r _;rw [right,mul_eval]
  · intro r _;rw [right,mul_assoc,mul_eval]

end Wang2.Pack

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real Filter
open scoped Classical
noncomputable section
namespace Wang2.Pack
open Variance Rates

variable {f g a b c : Weight} {H J L M N P Q R k : ℕ} {ν : ℝ} {p : ℕ → ℝ}

lemma Unit.odd (h : Unit L f) (he : Even L) (i : ℕ) (hi : f i ≠ 0) : Odd i :=
  Nat.coprime_two_right.mp (Nat.Coprime.of_dvd_right (even_iff_two_dvd.mp he) (h _ hi).symm)

lemma Packet.total [R6Large H] (h : Packet H L J ν f a b c)
    (i j : ℕ) (hi : f i ≠ 0) (hj : (a*b*c) j ≠ 0) : i*j ≤ H := by
  have ht := (h.cap.1 _ hi).times (h.cap.2 _ hj)
  rw [← Nat.cast_mul] at ht
  exact le_nat ht (by unfold r6η;linarith)

lemma sum_scales (he : Even L) (hf : Unit L f) (hg : Unit L g) (hr : Rough (2^k) g)
    (h : ∀ i j, f i ≠ 0 → g j ≠ 0 → i*j ≤ 2^k) :
    assess (2^k) (f*g) p = ∑ Q ∈ scales k, ∑ R ∈ scales k, part (2^k) L Q R f g p := by
  rw [assess_rows h]
  have ht (i : ℕ) (hi : (∑ j ∈ Icc 1 (2^k), f i*g j*p (i*j)) ≠ 0) :
      i ∈ Icc 1 (2^k) ∧ i ∈ qBand L (r4Dyad i) := by
    obtain ⟨j,hj,hz⟩ := exists_ne_zero_of_sum_ne_zero hi
    have hv := left_ne_zero_of_mul hz
    have ha := left_ne_zero_of_mul hv
    have hb := right_ne_zero_of_mul hv
    exact ⟨mem_Icc.mpr ⟨pos ha,(Nat.le_mul_of_pos_right _ (pos hb)).trans (h _ _ ha hb)⟩,
      mem_filter.mpr ⟨r4_mem_band (hf.odd he i ha) rfl,hf _ ha⟩⟩
  rw [dyads (fun i => ∑ j ∈ Icc 1 (2^k), f i*g j*p (i*j)) _ (qBand L)
    (Subset.refl _) (fun _ _ hu => (mem_filter.mp (mem_filter.mp hu).1).2.2) ht]
  refine sum_congr rfl fun Q _ => ?_
  unfold part
  rw [sum_comm (s:=scales k)]
  refine sum_congr rfl fun i _ => dyads _ _ (r4Rs (2^k)) (Subset.refl _)
    (fun _ _ hu => (mem_filter.mp (mem_filter.mp hu).1).2.2) ?_
  intro j hz
  have hv := left_ne_zero_of_mul hz
  have ha := left_ne_zero_of_mul hv
  have hb := right_ne_zero_of_mul hv
  exact ⟨mem_Icc.mpr ⟨pos hb,(Nat.le_mul_of_pos_left _ (pos ha)).trans (h _ _ ha hb)⟩,
    mem_filter.mpr ⟨r4_mem_band (hg.odd he j hb) rfl,(hr _ hb).2⟩⟩

lemma Packet.sum [R6Large (2^k)] (he : Even L) (h : Packet (2^k) L J ν f a b c) :
    assess (2^k) (f*(a*b*c)) p =
      ∑ Q ∈ scales k, ∑ R ∈ scales k, part (2^k) L Q R f (a*b*c) p :=
  sum_scales he h.bounds.2.1 h.bounds.2.2.2.1 h.bounds.2.2.2.2 h.total

lemma norm_part (H L Q R : ℕ) [R6Large H] (f g : Weight) (p : ℕ → ℝ) :
    |part H L Q R f g p| = ‖moveForm H L Q 1 R (left f) (right g) p‖ := by
  rw [← part_eq,Complex.norm_real,Real.norm_eq_abs]

lemma witnesses (h : part H L Q R f g p ≠ 0) :
    ∃ i ∈ qBand L Q, ∃ j ∈ r4Rs H R, f i ≠ 0 ∧ g j ≠ 0 := by
  obtain ⟨i,hi,hf⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨j,hj,hg⟩ := exists_ne_zero_of_sum_ne_zero hf
  have he := left_ne_zero_of_mul hg
  exact ⟨i,hi,j,hj,left_ne_zero_of_mul he,right_ne_zero_of_mul he⟩

lemma sum_charge {C : ℝ} (hc : 0 ≤ C) (F : ℕ → ℕ → ℝ)
    (h : ∀ Q R, |F Q R| ≤ C) :
    |∑ Q ∈ scales k, ∑ R ∈ scales k, F Q R| ≤ ((k:ℝ)+1)^2*C := by
  have ht : ((scales k).card : ℝ) ≤ (k:ℝ)+1 := by
    exact_mod_cast (show (scales k).card ≤ k+1 from card_image_le.trans_eq (card_range _))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun Q _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun R _ => h Q R)).trans ?_)
  rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,← mul_assoc,← sq]
  gcongr

end Wang2.Pack

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real Filter
open scoped Classical
noncomputable section
namespace Wang2.Pack
open Variance Rates

variable {H P M N L : ℕ} {A B : Weight}

lemma physical_eq (he : Even L) (hL : H ≤ 2*L)
    (hp : Physical H P M N B A) (hi : Inside L B A) (hu : ShortUnits L A) :
    (fun d => hbCentered L d (B*A)) = r4Rect L M N B A := by
  have hm : 2*M ≤ L := by
    have := (Nat.mul_le_mul_left M hp.short).trans (hp.upper.trans hL)
    omega
  have hn : 2*N ≤ L := (Nat.mul_le_mul_left 2 hp.order).trans hm
  funext d
  exact r4_rect_eq hm hn hp.right hp.left (Unit.odd (f:=A) hu he) hi d

def price (J a : ℕ) := work (Index J) (a+4)+1
def middle (H N : ℕ) : Prop := 24/1000 ≤ r6Log H N ∧ r6Log H N ≤ 4175/10000

theorem packet_estimate (J P a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
      ∀ L : ℕ, Even L → H ≤ 2*L → L ≤ H →
      ∀ (M N : ℕ) (B A : Weight), Physical H P M N B A → Inside L B A →
      ShortUnits L A → Budget (Index J) (price J a) H N A → middle H N →
      ∀ f b c d : Weight, Packet H L J (r6Log H N) f b c d →
      |assess H (f*(b*c*d)) (fun i => hbCentered L i (B*A))| ≤ (H:ℝ)/(Real.log H)^a := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [ht.eventually r6_large,distributed (Index J) P (a+4),r4_log_budget a,
    hu.eventually (abl_eventually_logPower_mul_le_rpow P (C := 4) (by norm_num) r6_ιpos)]
    with k hh hdist hlog hP H L he hlo hup M N B A hp hi hu' ha hN f b c d pkt
  have : R6Large H := hh
  have hl : 0 < Real.log H := Real.log_pos this.large
  rw [physical_eq he hlo hp hi hu',pkt.sum he]
  let C := (H:ℝ)/(Real.log H)^(a+4)
  have hc : 0 ≤ C := by unfold C; positivity
  refine (sum_charge hc _ ?_).trans ((mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by simp : (1:ℝ) ≤ (k:ℝ)+1) (by decide : 2 ≤ 3)) hc).trans
      (hlog.trans (half_le_self (by positivity))))
  intro Q R
  by_cases hz : part (2^k) L Q R f (b*c*d) (r4Rect L M N B A) = 0
  · simpa only [hz,abs_zero] using hc
  obtain ⟨i,hi',j,hj,hq,hr⟩ := witnesses hz
  obtain ⟨hsc,hm,hct⟩ := pkt.contract hN hp hP hi' hq hj hr
  rw [norm_part]
  exact hdist L he hlo hup M N B A hp hi hu' ha Q 1 R hsc hm
    (left f) (right (b*c*d)) (pkt.bounds.1.leftBound Q H)
    (pkt.bounds.2.2.1.rightBound R H) pkt.bounds.2.2.2.1.rightUnits hct

end Wang2.Pack

end
end
