import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Coordinates
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MeanSquare
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Geometry
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part019

section

/-! The mixed outer interval and inner support after the product cutoff.
Based on the physical conditions of Dyadic2kLitHighModulusGhClosure Part 015
and FIGold.MoveBranch, with separate dyadic coordinates W and T. -/
noncomputable section
namespace WangS1.Phase.Block
open Finset Goldbach.Dyadic2k.HighModulus FIGold
open scoped FourierTransform SchwartzMap

variable {x : Block} {u : R5Pair} {r : ℕ × ℕ} {p : R3Outer} {t : ℤ}
  {J F B : ℕ} {g b : ℕ → ℂ}

theorem original (hp : p ∈ x.branch t) : p.original ∈ x.left := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
  exact (mem_filter.mp (mem_filter.mp hu).1).1

theorem admissible (hn : 1 ≤ x.N) (hd : x.d ∈ r4Ds x.H x.D) (he : x.e ∈ r4Aux x.H x.N)
    (hf : 2*x.N ≤ x.Q*x.D*r4ZeroE x.H x.N*F) (t : ℤ) :
    ∀ p ∈ x.branch t, R3Admissible x.d x.e t (Icc 1 F) (r4Band x.Q)
        (Ioc x.N (2*x.N)) (Icc x.W (2*x.W)) p := by
  have hd' := (mem_filter.mp (mem_filter.mp hd).1).2.1.pos
  refine r5_branch_admissible (N := 2*x.N) hd' x.he ?_ ?_ t
  · intro u hu
    obtain ⟨⟨hq,hn',hb,hw⟩,haux,_,_,_,_,_,hmod,hc,hcw⟩ := left_iff.mp hu
    exact ⟨(mem_filter.mp hq).1,hn',(mem_filter.mp hw).1,
      (mem_filter.mp (mem_filter.mp hq).1).2.1.pos,hn.trans_lt (mem_Ioc.mp hn').1,
      (mem_filter.mp hw).2.2.1.pos,(mem_Ioc.mp hn').2,(mem_Ioc.mp hb).2,hc,hcw.symm,haux,hmod⟩
  · intro u hu
    have hq := (mem_filter.mp (left_iff.mp hu).1.1).1
    have hl := (mem_Ico.mp (mem_filter.mp hq).1).1
    have hl' := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
    exact hf.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hl hl')
      (r4_zero_aux_mem he).1))

theorem bounds (hp : p ∈ x.branch t) :
    p.n*p.w ∈ Ico (x.N*x.W) (4*(x.N*x.W)+1) ∧ p.b ∈ Ioc x.N (2*x.N) ∧
      x.Q*x.W ≤ p.q*p.w ∧ p.q ≤ 2*x.Q ∧ p.w ≤ 2*x.W ∧ x.N < p.n := by
  obtain ⟨hq,hn,hb,hw⟩ := (left_iff.mp (original hp)).1
  have hq' := mem_Ico.mp (mem_filter.mp (mem_filter.mp hq).1).1
  have hn' := mem_Ioc.mp hn
  have hw' := mem_Icc.mp (mem_filter.mp hw).1
  have hl : p.n*p.w ≤ 4*(x.N*x.W) := (Nat.mul_le_mul hn'.2 hw'.2).trans_eq (by ring)
  exact ⟨mem_Ico.mpr ⟨Nat.mul_le_mul hn'.1.le hw'.1,Nat.lt_succ_of_le hl⟩,
    hb,Nat.mul_le_mul hq'.1 hw'.1,hq'.2.le,hw'.2,hn'.1⟩

theorem right_sub (x : Block) :
    x.right ⊆ Icc x.R (2*x.R) ×ˢ Icc x.T (2*x.T) := by
  intro r hr
  obtain ⟨hr₁,hr₂⟩ := (right_iff.mp hr).1
  exact mem_product.mpr ⟨mem_Icc.mpr (r4_zero_r_range hr₁).2,(mem_filter.mp hr₂).1⟩

theorem right_bounds (hr : r ∈ x.right) :
    x.R*x.T ≤ r.1*r.2 ∧ r.1 ≤ 2*x.R ∧ r.2 ≤ 2*x.T ∧ r.1.Coprime r.2 := by
  obtain ⟨ha,hb⟩ := mem_product.mp (x.right_sub hr)
  exact ⟨Nat.mul_le_mul (mem_Icc.mp ha).1 (mem_Icc.mp hb).1,
    (mem_Icc.mp ha).2,(mem_Icc.mp hb).2,(right_iff.mp hr).2.2.2.1⟩

theorem cap (hd : 0 < x.D) (hw : x.W*x.T ≤ 2*x.R) (hp : p ∈ x.branch t) (hr : r ∈ x.right) :
    r5Length x.d x.M p r ≤ r5LengthCap x.M x.Q x.D x.R := by
  obtain ⟨_,_,_,hq,hw',_⟩ := bounds hp
  obtain ⟨_,h₁,h₂,_⟩ := right_bounds hr
  have h : p.q*x.d*r.1*(p.w*r.2) ≤ 32*x.Q*x.D*x.R*x.R := by
    have hdx : x.d ≤ x.D := x.hd.trans_le hd
    refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq hdx) h₁)
      (Nat.mul_le_mul hw' h₂)).trans ?_
    calc
      _ = 16*x.Q*x.D*x.R*(x.W*x.T) := by ring
      _ ≤ 16*x.Q*x.D*x.R*(2*x.R) := Nat.mul_le_mul_left _ hw
      _ = _ := by ring
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg x.M)

structure Valid (x : Block) (J F B : ℕ) (δ U Y : ℝ) : Prop where
  large : 64 ≤ x.H
  Lpos : 0 < x.L
  Lle : x.L ≤ x.H
  Mpos : 0 < x.M
  Npos : 0 < x.N
  Nle : x.N ≤ x.H
  Qpos : 0 < x.Q
  Dpos : 0 < x.D
  Rpos : 0 < x.R
  Rle : 2*x.R ≤ x.H
  Wpos : 0 < x.W
  Tpos : 0 < x.T
  Fmax : F ≤ x.H
  Bmax : B ≤ x.H
  aux : x.e ∈ r4Aux x.H x.N
  auxmax : x.e ≤ x.H
  dband : x.d ∈ r4Ds x.H x.D
  wmax : x.W*x.T ≤ 2*x.R
  wmin : x.R ≤ 4*x.W*x.T
  cut : 2*x.N ≤ x.Q*x.D*r4ZeroE x.H x.N*F
  dpos : 0 < δ
  length : δ * r5LengthCap x.M x.Q x.D x.R ≤ B
  unit : 1 ≤ U
  y : 0 ≤ Y
  parts : ∀ w t, x.a w ≠ 0 → x.b t ≠ 0 →
      ∃ u : ℕ, 0 < u ∧ (u:ℝ) ≤ U ∧ u ∣ w*t ∧ ((w*t : ℕ):ℝ) ≤ Y*u
  coefA : ∀ n ∈ Ioc x.N (2*x.N), |x.A n| ≤ r5DispU x.H x.N
  coefC : ∀ r ∈ r4Rs x.H x.R, ‖x.ell x.d r‖ ≤ r5DispV J x.D x.R
  coefW : ∀ w ∈ x.ws, |x.a w| ≤ r5DispV J x.D x.R
  coefT : ∀ t ∈ x.ts, |x.b t| ≤ r5DispV J x.D x.R

namespace Valid
variable {δ U Y : ℝ} (v : Valid x J F B δ U Y)
include v

theorem outer_bound (hg : ∀ w, ‖g w‖ ≤ 1) (hp : p ∈ x.branch t) :
    ‖x.outer g p.original‖ ≤ r5DispU x.H x.N ^ 2 * r5DispV J x.D x.R := by
  obtain ⟨_,hn,hb,hw⟩ := (left_iff.mp (original hp)).1
  have hu : 0 < r5DispU x.H x.N := by unfold r5DispU; positivity
  rw [outer,norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (hg _)).trans ?_
  simp only [norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul ((mul_le_mul (v.coefA _ hn) (v.coefA _ hb) (abs_nonneg _) hu.le).trans_eq
    (sq _).symm) (v.coefW _ hw) (abs_nonneg _) (sq_nonneg _)

theorem inner_bound (hb : ∀ t, ‖b t‖ ≤ 1) (hr : r ∈ x.right) :
    ‖x.inner b r‖ ≤ r5DispV J x.D x.R ^ 2 := by
  obtain ⟨hr₁,hr₂⟩ := (right_iff.mp hr).1
  have hv : 0 < r5DispV J x.D x.R := by unfold r5DispV; positivity
  rw [inner,norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (hb _)).trans ?_
  rw [norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,sq]
  exact mul_le_mul (v.coefC _ hr₁) (v.coefT _ hr₂) (abs_nonneg _) hv.le

theorem tagged (hr : r ∈ x.right) :
    x.R ≤ r.1 ∧ r.1 ≤ 2*x.R ∧ x.T ≤ r.2 ∧ r.2 ≤ 2*x.T ∧
      (x.L*x.e).Coprime r.1 ∧ r.1.Coprime r.2 ∧
      ∃ u : ℕ, 0 < u ∧ (u:ℝ) ≤ U ∧ u ∣ r.1 ∧ (r.1:ℝ) ≤ Y*u := by
  obtain ⟨⟨hr₁,hr₂⟩,he,_,hc,hne⟩ := right_iff.mp hr
  obtain ⟨ha,hb⟩ := mem_product.mp (x.right_sub hr)
  refine ⟨(mem_Icc.mp ha).1,(mem_Icc.mp ha).2,(mem_Icc.mp hb).1,(mem_Icc.mp hb).2,
    (x.units _ _ hne).mul_left he.symm,hc,?_⟩
  rw [split hr₁] at hne
  obtain ⟨wt,hwt,_⟩ := exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨hwt,hw⟩ := mem_filter.mp hwt
  obtain ⟨hs,ht⟩ := mem_product.mp hwt
  rw [← hw]
  exact v.parts _ _ (mem_filter.mp hs).2.2.2.2 (mem_filter.mp ht).2.2.2.2

theorem second (ξ : ℤ → ℕ × ℕ → ℂ)
    (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ x.right, ‖ξ h r‖ ≤ 1) :
    r3SecondExponentialSquare B 1 ((x.L:ℤ)*x.e) (Icc 1 F)
      (Ico (x.N*x.W) (4*(x.N*x.W)+1) ×ˢ Ioc x.N (2*x.N)) x.right ξ (fun _ => 1) ≤
      squareCost x.H x.L x.N x.R x.T x.e F B U (Real.sqrt (2*x.R*Y)) :=
  Scene.square_cost v.large v.Lpos v.Lle x.he v.auxmax v.Npos v.Nle v.Rpos
    ((Nat.le_mul_of_pos_left _ (show 0 < 2 by decide)).trans v.Rle) v.Tpos v.Wpos
    v.Fmax v.Bmax v.unit v.y v.wmin v.wmax (fun _ => v.tagged) ξ hξ
end Valid
end WangS1.Phase.Block

end
end

section

/-! Physical cost for one dyadic rectangle and one auxiliary modulus.
The untruncated estimate uses the rectangular version of paired_CS. -/

noncomputable section
namespace WangS1.Phase.Block
open Finset Goldbach.Dyadic2k.HighModulus FIGold
open scoped FourierTransform SchwartzMap

def Z (x : Block) (F B : ℕ) (U Y : ℝ) :=
  squareCost x.H x.L x.N x.R x.T x.e F B U (Real.sqrt (2*x.R*Y))

def uncut (x : Block) (J F B k : ℕ) (δ U Y : ℝ) :=
  (r5DispU x.H x.N)^2 * (r5DispV J x.D x.R)^3 * (
    r5CSCost (4*x.N*x.W) x.d x.M ((x.R:ℝ)*x.T) ((x.Q:ℝ)*x.W) ((x.H:ℝ)/((x.M:ℝ)*x.N))
      (x.Z F B U Y) (Icc 1 F) (r4Band x.Q) (Ioc x.N (2*x.N)) (Icc x.W (2*x.W)) +
    r5TruncCost r5DispersionSchwartzTest k (r5LengthCap x.M x.Q x.D x.R) δ
      (Icc 1 F) (r4Band x.Q) (Ioc x.N (2*x.N)) (Icc x.W (2*x.W))
      (Icc x.R (2*x.R) ×ˢ Icc x.T (2*x.T)))

namespace Valid

variable {x : Block} {J F B : ℕ} {δ U Y : ℝ} {g b : ℕ → ℂ}
  (v : Valid x J F B δ U Y)
include v

theorem estimate (k : ℕ) (hg : ∀ m, ‖g m‖ ≤ 1) (hb : ∀ m, ‖b m‖ ≤ 1)
    {t : ℤ} (ht : t = 1 ∨ t = -1) :
    ‖x.residual g b t‖ ≤ x.uncut J F B k δ U Y := by
  have hQ : 0 < (x.Q:ℝ)*x.W := by exact_mod_cast Nat.mul_pos v.Qpos v.Wpos
  have hR : 0 < (x.R:ℝ)*x.T := by exact_mod_cast Nat.mul_pos v.Rpos v.Tpos
  have hp (p : R3Outer) (h₁ : p ∈ x.branch t) : (x.Q:ℝ)*x.W / 2 ≤ (p.q:ℝ)*p.w :=
    (half_le_self hQ.le).trans (by exact_mod_cast (bounds h₁).2.2.1)
  have hp' (r : ℕ × ℕ) (h₁ : r ∈ x.right) : (x.R:ℝ)*x.T ≤ (r.1:ℝ)*r.2 :=
    by exact_mod_cast (right_bounds h₁).1
  have hvt (p : R3Outer) (h₁ : p ∈ x.branch t) :
      p.n*p.w ∈ Ico (x.N*x.W) (4*(x.N*x.W)+1) ∧ p.b ∈ Ioc x.N (2*x.N) :=
    ⟨(bounds h₁).1,(bounds h₁).2.1⟩
  have hx (p : R3Outer) (h₁ : p ∈ x.branch t) : p.n*p.w ≤ 4*x.N*x.W := by
    rw [mul_assoc]
    exact Nat.le_of_lt_succ (mem_Ico.mp (bounds h₁).1).2
  have hu : 0 < r5DispU x.H x.N := by unfold r5DispU; positivity
  have hv : 0 < r5DispV J x.D x.R := by unfold r5DispV; positivity
  have hα : 0 < (r5DispU x.H x.N)^2 * r5DispV J x.D x.R := by positivity
  have hβ : 0 < (r5DispV J x.D x.R)^2 := by positivity
  have h₀ : 0 ≤ r5LengthCap x.M x.Q x.D x.R := by unfold r5LengthCap; positivity
  have hd : 0 < x.d := by rw [x.hd]; exact one_pos
  have hM := v.Mpos
  have hN := v.Npos
  refine (paired_CS (Y := (x.H:ℝ)/((x.M:ℝ)*x.N)) (a := x.outer g) (c := x.inner b)
    hd x.he ht (admissible v.Npos v.dband v.aux v.cut t) x.L B
    r5_test_closed r5_test_norm (by exact_mod_cast hM) hR hQ (by positivity) hp
    (fun p h₁ => by
      have hl := (bounds h₁).2.2.2.2.2
      have hh : (x.L:ℝ) ≤ x.H := Nat.cast_le.mpr v.Lle
      rw [abs_of_nonneg (by positivity)]
      gcongr) hp' (fun _ h₁ => (right_bounds h₁).2.2.2)
    hα hβ (fun _ h₁ => v.outer_bound hg h₁) (fun _ h₁ => v.inner_bound hb h₁)
    _ _ hvt hx (fun _ => 1) (fun _ _ => zero_le_one)
    (fun _ _ => le_rfl) v.second (r5MS x.M) (r5_sample_support hM) k v.dpos h₀ v.length
    (fun _ hp _ hr => cap v.Dpos v.wmax hp hr)).trans ?_
  unfold uncut Z
  rw [show (r5DispU x.H x.N)^2 * r5DispV J x.D x.R * (r5DispV J x.D x.R)^2 =
      (r5DispU x.H x.N)^2 * (r5DispV J x.D x.R)^3 by ring]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
  have hcard := card_le_card x.right_sub
  have ht' : 0 ≤ r3TailCost r5DispersionSchwartzTest k 1
      (r5LengthCap x.M x.Q x.D x.R) δ := by
    have hδ := v.dpos
    unfold r3TailCost
    refine mul_nonneg ?_ (tsum_nonneg fun _ => by positivity)
    have := apply_nonneg (SchwartzMap.seminorm ℝ (k+2) 0) (𝓕 r5DispersionSchwartzTest)
    positivity
  unfold r5TruncCost
  gcongr

theorem good (k : ℕ) (hlog : 1 ≤ Real.log x.H) :
    ‖∑ q ∈ x.js, r5Pairs x.H x.N x.R q x.d x.e x.A x.ell (r5GoodJJ x.L x.M (q*x.d))‖ ≤
    2*physCost x.H x.M x.N x.Q x.D x.R x.W x.T x.d F k (r5DispU x.H x.N)
      (r5DispV J x.D x.R) δ (x.Z F B U Y) := by
  have hmaster (g b : ℕ → ℂ) (hg : ∀ m, ‖g m‖ ≤ 1) (hb : ∀ m, ‖b m‖ ≤ 1) :
      ‖∑ z ∈ x.dom, x.item z * g z.1.w * b z.2.2‖ ≤ 2 * x.uncut J F B k δ U Y := by
    rw [signed,two_mul]
    exact (norm_add_le _ _).trans
      (add_le_add (v.estimate k hg hb (Or.inl rfl)) (v.estimate k hg hb (Or.inr rfl)))
  have hC := (norm_nonneg _).trans (hmaster 1 1 (by simp) (by simp))
  have hH : 1 < (x.H:ℝ) := by exact_mod_cast (show 1 < x.H by have := v.large; omega)
  have hs (z : Point) (hz : z ∈ x.dom) :
      0 < z.1.w ∧ z.1.w ≤ x.H ∧ 0 < z.2.2 ∧ z.2.2 ≤ x.H := by
    obtain ⟨hl,hr⟩ := mem_product.mp (mem_filter.mp hz).1
    have hw := (mem_filter.mp (left_iff.mp hl).1.2.2.2).2
    have ht := (mem_filter.mp (right_iff.mp hr).1.2).2
    exact ⟨hw.2.1.pos,hw.1.le.trans v.Rle,ht.2.1.pos,ht.1.le.trans v.Rle⟩
  rw [reindex]
  refine (remove_band x.dom (fun z => z.1.w) (fun z => z.2.2) x.item v.Rpos v.Rle
    hH hlog le_rfl hs hC hmaster).trans_eq ?_
  unfold uncut physCost
  ring

end Valid
end WangS1.Phase.Block

end
end

section

/-! The mixed physical estimate for arbitrary moving residues.
The rearrangement of the signed costs uses the definitions of FIGold.MoveBranch. -/
noncomputable section
namespace WangS1.Phase
open Finset Goldbach.Dyadic2k.HighModulus FIGold
open scoped FourierTransform SchwartzMap

theorem cost_nn {H M N Q D R W T d F k : ℕ} {U V δ : ℝ}
    (hv : 0 ≤ V) (hδ : 0 < δ) (Z : ℝ) :
    0 ≤ physCost H M N Q D R W T d F k U V δ Z := by
  have ht : 0 ≤ r3TailCost r5DispersionSchwartzTest k 1 (r5LengthCap M Q D R) δ := by
    have hl : 0 ≤ r5LengthCap M Q D R := by unfold r5LengthCap; positivity
    unfold r3TailCost
    refine mul_nonneg ?_ (tsum_nonneg fun _ => by positivity)
    have := apply_nonneg (SchwartzMap.seminorm ℝ (k+2) 0) (𝓕 r5DispersionSchwartzTest)
    positivity
  have := Real.log_natCast_nonneg H
  unfold physCost r5CSCost r5TruncCost
  positivity

theorem slice_bound {J D R L W : ℕ} {a : ℕ → ℝ}
    (hd : 0 < D) (ha : ∀ n, |a n| ≤ (n.divisors.card : ℝ)^J) :
    ∀ w ∈ slice L R W a, |a w| ≤ r5DispV J D R := by
  intro w hw
  have hs := (mem_filter.mp hw).2
  have ht := r3Tau_bound hs.2.1.pos hs.1.le
  have hd' : 1 ≤ (r3Tau (2*D):ℝ) :=
    (r3_tau_one hd).trans (Nat.cast_le.mpr (r3Tau_bound hd (by omega)))
  unfold r5DispV
  refine (ha _).trans (le_add_of_nonneg_of_le zero_le_one ?_)
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr ht) _).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hd'))

theorem zero_pairs {H L M N R d e q : ℕ} {A : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}
    (hz : ∀ r ∈ r4Rs H R, ell d r = 0) :
    r5Pairs H N R q d e A ell (r5GoodJJ L M (q*d)) = 0 := by
  unfold r5Pairs
  refine sum_eq_zero fun x hx => ?_
  have h := hz x.2 (mem_product.mp (mem_filter.mp hx).1).2
  simp only [r4ZeroTerm,h,mul_zero,zero_div,zero_mul,ite_self,sum_const_zero]

theorem sum_reduction {H L M N Q D R : ℕ} {A : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}
    (E : ℕ → ℕ → ℝ)
    (h : ∀ d ∈ dBand H L D, ∀ e ∈ r4Aux H N,
      ‖∑ q ∈ qBand L Q, r5Pairs H N R q d e A ell (r5GoodJJ L M (q*d))‖ ≤ E d e) :
    goodCost H L M N Q D R A ell ≤
      ∑ d ∈ dBand H L D, ∑ e ∈ r4Aux H N, E d e := by
  let f (q d e : ℕ) := r5Pairs H N R q d e A ell (r5GoodJJ L M (q*d))
  have heq (q d : ℕ) : (∑ e ∈ (r4Aux H N).filter (fun e => (q*d).Coprime e), (f q d e).re) =
      ∑ e ∈ r4Aux H N, (f q d e).re := by
    rw [sum_filter]
    refine sum_congr rfl fun e he => ?_
    by_cases hm : (q*d).Coprime e
    · rw [ite_eq_left hm]
    · rw [ite_eq_right hm]
      unfold f
      rw [r5_pairs_aux_zero hm,Complex.zero_re]
  change (∑ q ∈ qBand L Q, ∑ d ∈ dBand H L D, ∑ e ∈ (r4Aux H N).filter (fun e => (q*d).Coprime e),
    (f q d e).re) ≤ _
  simp_rw [heq]
  rw [sum_comm]
  refine sum_le_sum fun d hd => ?_
  rw [sum_comm]
  refine sum_le_sum fun e he => ?_
  rw [← Complex.re_sum]
  exact (Complex.re_le_norm _).trans (h d hd e he)

theorem part_bound {H n : ℕ} {u v : ℝ} (hp : HasPart H u v n) :
    ∃ j : ℕ, 0 < j ∧ (j:ℝ) ≤ (H:ℝ)^u ∧ j ∣ n ∧ (n:ℝ) ≤ (H:ℝ)^v * j := by
  obtain ⟨j,hj,hu,hv⟩ := hp
  have hd := (Nat.mem_divisors.mp hj).1
  refine ⟨j,Nat.pos_of_mem_divisors hj,hu,hd,?_⟩
  exact le_trans (le_of_eq (by exact_mod_cast (Nat.div_mul_cancel hd).symm))
    (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg j))

theorem mixed_good {H L M N Q D R W T J P : ℕ} {ν : ℝ} {A₀ A a b : ℕ → ℝ}
    {ell : ℕ → ℕ → ℂ} {δ : ℝ} (k : ℕ) (p : Plan ν)
    (hH : 64 ≤ H) (hL : 0 < L) (hLH : L ≤ H)
    (hp : R4Physical H P M N A₀ A) (hs : R4Scale H (r4X H N) Q D R)
    (hv : R4Lambda J D R H ell) (hc : RightUnits L ell)
    (hg : R6DispRanges H M N Q D R δ) (hδ : 0 < δ)
    (hw : 0 < W) (ht : 0 < T) (hw' : W*T ≤ 2*R) (ht' : R ≤ 4*W*T)
    (hab : ∀ n, |a n| ≤ (n.divisors.card : ℝ)^J ∧ |b n| ≤ (n.divisors.card : ℝ)^J)
    (ha : ∀ n, a n ≠ 0 → PrimeSupport H n ∧ (n : ℝ) ≤ (H : ℝ)^p.w)
    (hb : ∀ n, b n ≠ 0 → PrimeSupport H n ∧ (n : ℝ) ≤ (H : ℝ)^p.t)
    (hu : ∀ w t, a w ≠ 0 → b t ≠ 0 → HasPart H p.u (span ν - p.u) (w*t))
    (hwa : InBox W a) (htb : InBox T b)
    (hℓ : ∀ d ∈ r4Ds H D, ∀ r ∈ r4Rs H R,
      ell d r = if d = 1 then (divisorConvolution a b r : ℂ) else 0) :
    let F := r6DispF N Q D (r4ZeroE H N)
    let B := r6DispB M Q D R δ
    let U := (H:ℝ)^p.u
    let M₀ := Real.sqrt (2*(R:ℝ)*(H:ℝ)^(span ν-p.u))
    goodCost H L M N Q D R A ell ≤
      ∑ d ∈ dBand H L D, ∑ e ∈ r4Aux H N,
        2*physCost H M N Q D R W T d F k (r5DispU H N) (r5DispV J D R) δ
          (squareCost H L N R T e F B U M₀) := by
  intro F B U M₀
  let Z (e : ℕ) := squareCost H L N R T e F B U M₀
  let E (d e : ℕ) := 2*physCost H M N Q D R W T d F k (r5DispU H N)
      (r5DispV J D R) δ (Z e)
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  have hm := hn.trans_le hp.order
  have hN : N ≤ H := (Nat.le_mul_of_pos_left N hm).trans hp.upper
  have he₀ := r4_zero_e_pos (show 0 < H by omega) N
  obtain ⟨hf,hb'⟩ := r6_cut_pos hn hm hs.qpos hs.dpos hs.rpos he₀ hδ
  obtain ⟨hF,hB⟩ := r6_cuts_upper hs.rpos hf hb' hg.height
  have hlog : 1 ≤ Real.log H := by
    have h4 : (2:ℝ)^2 ≤ H := by norm_num; exact_mod_cast (show 4 ≤ H by omega)
    have h := Real.log_le_log (by norm_num) h4
    rw [Real.log_pow] at h
    have := Real.one_sub_inv_le_log_of_pos (show 0 < (2:ℝ) by norm_num)
    norm_num at h
    linarith
  refine sum_reduction E fun d hd e he => ?_
  have hd' := (mem_filter.mp hd).1
  by_cases h1 : d = 1
  swap
  · have hz (r : ℕ) (hr : r ∈ r4Rs H R) : ell d r = 0 := by rw [hℓ _ hd' _ hr, ite_eq_right h1]
    rw [sum_eq_zero (fun _ _ => zero_pairs hz),norm_zero]
    exact mul_nonneg (by norm_num) (cost_nn (by unfold r5DispV; positivity) hδ _)
  have he' : e ≤ H := by
    have hdz : r4ZeroE H N ≤ N :=
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos hs.qpos hs.dpos)).trans hg.qde
    have h2 : 2 ≤ M := (show 2 ≤ 4 by decide).trans (hp.short.trans hp.order)
    exact (r4_zero_aux_mem he).2.trans ((Nat.mul_le_mul h2 hdz).trans hp.upper)
  let x : Block := ⟨H,L,M,N,Q,D,R,W,T,d,e,A,ell,a,b,r4_aux_pos he,h1,hwa,htb,
    fun n hn => (ha n hn).1,fun n hn => (hb n hn).1,hc,
    fun r hr => by rw [hℓ _ hd' _ hr,ite_eq_left h1]⟩
  have hU : 1 ≤ U := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ H by omega)) p.u₀
  have valid : x.Valid J F B δ U ((H:ℝ)^(span ν-p.u)) :=
    ⟨hH,hL,hLH,hm,hn,hN,hs.qpos,hs.dpos,hs.rpos,hg.rmax,hw,ht,hF,hB,he,he',hd',
      hw',ht',hg.f_lower,hδ,hg.first,hU,by positivity,
      fun w t hw ht => part_bound (hu w t hw ht),r5_coefA hp,r5_coefC hv hd',
      slice_bound hs.dpos (fun n => (hab n).1),slice_bound hs.dpos (fun n => (hab n).2)⟩
  exact valid.good k hlog

end WangS1.Phase

end
end
