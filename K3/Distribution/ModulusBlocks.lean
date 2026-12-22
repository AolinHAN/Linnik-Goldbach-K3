import K3.PrimePairs.FactoredWeights

/-! # Dyadic subdivision of the three modulus factors

Only boxes meeting the large-modulus range will require a bilinear
estimate. The last factor may be restricted to squarefree integers
before subdivision, by the support property in `Trial`. -/

noncomputable section
open Finset K3.Rosser
open scoped Classical
namespace K3.Pair.Factors

def high (N : ℕ) (f : Test) : Test :=
  fun d => if switchLevel N ≤ (d:ℝ) then f d else 0

def trilinear (X Y Z : Bag) (a b c f : Test) : ℂ :=
  ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, a x * b y * c z * f (x*y*z)

def Piece (N L : ℕ) (W D : ℝ) (B : ℕ) (X : Bag) :=
  Within L W (power N D) X ∧ X ⊆ Ico B (2*B)

def Meets (N : ℕ) (X Y Z : Bag) :=
  ∃ x ∈ X, ∃ y ∈ Y, ∃ z ∈ Z, switchLevel N ≤ (↑(x*y*z:ℕ):ℝ)

def Uniform (X : Bag) (a : Test) := ∀ x ∈ X, ‖a x‖ ≤ 1

def BoxEstimate (N L : ℕ) (W t C : ℝ) (f : Test) :=
  ∀ J R S, Scale t J R S → ∀ (i j k : ℕ) (X Y Z : Bag),
    Piece N L 0 J (2^i) X → Piece N L W R (2^j) Y → Piece N L W S (2^k) Z →
    (∀ n ∈ Z, Squarefree n) → Meets N X Y Z →
    ∀ a b c, Uniform X a → Uniform Y b → Uniform Z c →
      ‖trilinear X Y Z a b c (high N f)‖ ≤ C

variable {N L B : ℕ} {W D t C : ℝ} {X Y Z : Bag} {a b c f : Test}

theorem Within.bound (h : Within L W (power N D) X) (hn : 0 < N) (hd : D ≤ 1) :
    X ⊆ Icc 1 N := fun n h' => mem_Icc.mpr ⟨(h n h').1,
  Nat.cast_le (α:=ℝ) |>.mp ((h n h').2.2.2.trans ((power_mono hn hd).trans_eq (power_one N)))⟩

theorem Within.restrict (h : Within L W D X) (s : Y ⊆ X) :
    Within L W D Y := fun n hn => h n (s hn)

def segment (X : Bag) (i : ℕ) := X.filter (fun n => Nat.log 2 n = i)

theorem segment_sub (X : Bag) (i : ℕ) : segment X i ⊆ X := filter_subset _ _

theorem Within.segment (h : Within L W (power N D) X) (i : ℕ) :
    Piece N L W D (2^i) (Factors.segment X i) := by
  refine ⟨h.restrict (segment_sub X i),?_⟩
  intro n hm
  obtain ⟨hx,rfl⟩ := mem_filter.mp hm
  exact mem_Ico.mpr ⟨Nat.pow_log_le_self _ (h _ hx).1.ne',
    by rw [← pow_succ'];exact Nat.lt_pow_succ_log_self (by decide) n⟩

def ranks (N : ℕ) := range (Nat.log 2 N+1)

theorem sum_segments (h : X ⊆ Icc 1 N) (u : Test) :
    ∑ x ∈ X, u x = ∑ i ∈ ranks N, ∑ x ∈ segment X i, u x :=
  (sum_fiberwise_of_maps_to (g:=Nat.log 2) (t:=ranks N) (fun _ hx =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp (h hx)).2))) u).symm

theorem subdivide (hx : X ⊆ Icc 1 N) (hy : Y ⊆ Icc 1 N) (hz : Z ⊆ Icc 1 N)
    (a b c f : Test) :
    trilinear X Y Z a b c f =
    ∑ i ∈ ranks N, ∑ j ∈ ranks N, ∑ k ∈ ranks N,
      trilinear (segment X i) (segment Y j) (segment Z k) a b c f := by
  unfold trilinear
  rw [sum_segments hx]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [sum_segments hy, sum_segments hz]
  rw [sum_comm (s:=segment X i)]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [sum_comm (s:=segment Y j) (t:=ranks N)]
  rw [sum_comm (s:=segment X i)]

theorem trilinear_empty (h : ¬Meets N X Y Z) (a b c f : Test) :
    trilinear X Y Z a b c (high N f) = 0 := by
  refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => sum_eq_zero fun z hz => ?_
  rw [high,ite_eq_right (fun e => h ⟨x,hx,y,hy,z,hz,e⟩),mul_zero]

end K3.Pair.Factors
end

noncomputable section
open Finset K3.Rosser
open scoped Classical
namespace K3.Pair.Factors

variable {N L : ℕ} {W D t C : ℝ} {X Y Z : Bag} {a b c f : Test}

theorem restrict_last {s : Form} (hs : Control L W D C s) (h : Depends s Squarefree) :
    ∃ Z c, Within L W D Z ∧ (∀ z ∈ Z, ‖c z‖ ≤ C) ∧
      (∀ z ∈ Z, Squarefree z) ∧ s = series Z c := by
  obtain ⟨Z,c,hz,hc,rfl⟩ := hs
  refine ⟨Z.filter Squarefree,c,hz.restrict (filter_subset _ _),
    fun _ hr => hc _ (mem_filter.mp hr).1,fun _ hr => (mem_filter.mp hr).2,?_⟩
  funext g
  rw [h g (fun z => if Squarefree z then g z else 0) (fun z he => (ite_eq_left he).symm)]
  simp [series,sum_filter,mul_ite]

theorem uniform_scale (hd : 0 < D) (ha : ∀ x ∈ X, ‖a x‖ ≤ D) :
    Uniform X (fun x => a x / D) := by
  intro x hx
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  exact (div_le_one hd).mpr (ha x hx)

theorem normalize (hd : 0 < D) (ha : ∀ x ∈ X, ‖a x‖ ≤ D) (hb : ∀ x ∈ Y, ‖b x‖ ≤ D)
    (hc : ∀ x ∈ Z, ‖c x‖ ≤ D)
    (h : ∀ a b c, Uniform X a → Uniform Y b → Uniform Z c → ‖trilinear X Y Z a b c f‖ ≤ C) :
    ‖trilinear X Y Z a b c f‖ ≤ D^3*C := by
  have he : trilinear X Y Z a b c f = (D:ℂ)^3 * trilinear X Y Z
      (fun x => a x / D) (fun y => b y / D) (fun z => c z / D) f := by
    simp only [trilinear,mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    have hn : (D:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
  rw [he,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  exact mul_le_mul_of_nonneg_left
    (h _ _ _ (uniform_scale hd ha) (uniform_scale hd hb) (uniform_scale hd hc)) (by positivity)

theorem rank_cost (hn : 0 < N) (hl : 1 ≤ logn N) (hc : 0 ≤ C) {g : Test}
    (h : ∀ i, ‖g i‖ ≤ C) : ‖∑ i ∈ ranks N, g i‖ ≤ 3 * logn N * C := by
  apply (norm_sum_le_of_le _ (n:=fun _ => C) fun i _ => h i).trans
  rw [sum_const,nsmul_eq_mul,ranks,card_range,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (natlog_bound le_rfl hn hl) hc

theorem BoxEstimate.tested (h : BoxEstimate N L W t C f)
    (hn : 0 < N) (hl : 1 ≤ logn N) (hc : 0 ≤ C) :
    Tested N L W (cap N 12 * C) t (high N f) := by
  intro J R S hs q r s hq hr hS hd
  obtain ⟨X,a,hx,ha,rfl⟩ := hq
  obtain ⟨Y,b,hy,hb,rfl⟩ := hr
  obtain ⟨Z,c,hz,hu,hf,rfl⟩ := restrict_last hS hd
  have hl' := zero_lt_one.trans_le hl
  have hp := zero_lt_one.trans_le (cap_le hl 3)
  have he : three (series X a) (series Y b) (series Z c) (high N f) =
      trilinear X Y Z a b c (high N f) := by
    simp only [three,series,trilinear,mul_sum,mul_assoc]
  rw [he,subdivide (hx.bound hn (by linarith only [hs.size,hs.middle,hs.right]))
    (hy.bound hn (by linarith only [hs.size,hs.left,hs.right]))
    (hz.bound hn (by linarith only [hs.size,hs.left,hs.middle])),
    show cap N 12*C = 3*logn N*(3*logn N*(3*logn N*((cap N 3)^3*C))) by unfold cap;ring]
  refine rank_cost hn hl (by positivity) fun i => rank_cost hn hl (by positivity) fun j =>
    rank_cost hn hl (by positivity) fun k => ?_
  by_cases hm : Meets N (segment X i) (segment Y j) (segment Z k)
  · exact normalize hp (fun x h => ha x (segment_sub X i h))
      (fun y h => hb y (segment_sub Y j h)) (fun z h => hu z (segment_sub Z k h))
      (h J R S hs i j k _ _ _ (hx.segment i) (hy.segment j) (hz.segment k)
        (fun z h => hf z (segment_sub Z k h)) hm)
  rw [trilinear_empty hm,norm_zero]
  positivity

end K3.Pair.Factors
end
