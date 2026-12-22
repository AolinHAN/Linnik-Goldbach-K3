import K3.LargeValues.Potential
import K3.LargeValues.Pressure
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # From a polynomial witness to a spectral cover -/

/-! A test on finitely many subintervals. It suffices to put a single
affine upper bound at the two ends of each subinterval. No uniqueness
of the maximizing slope is required. -/
noncomputable section
namespace K3.Mask

def segmentLine {c : ℂ} (D : PressureData c) (j : Fin 401) (a d G y : ℝ) :=
  G + tilt D j (a+d*y)

def PartitionTest {c : ℂ} (D : PressureData c) (A : ℕ → ℝ) (a d G : ℝ) :=
  ∃ (m : ℕ) (p : ℕ → ℝ), 0 < m ∧ p 0 = -1 ∧ p m = 1 ∧
    (∀ k ≤ m, p k ∈ Set.Icc (-1:ℝ) 1) ∧
    ∀ k < m, ∃ j : Fin 401,
      inside A (p k) ≤ segmentLine D j a d G (p k) ∧
      inside A (p (k+1)) ≤ segmentLine D j a d G (p (k+1))

theorem bracket (p : ℕ → ℝ) {m : ℕ} (hm : 0 < m) {x : ℝ} (hl : p 0 ≤ x)
    (hr : x ≤ p m) : ∃ k < m, p k ≤ x ∧ x ≤ p (k+1) := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨0,by decide,hl,hr⟩
  | succ m hm ih =>
    by_cases h : x ≤ p m
    · obtain ⟨k,hk,h1,h2⟩ := ih h
      exact ⟨k,hk.trans (Nat.lt_succ_self _),h1,h2⟩
    · exact ⟨m,Nat.lt_succ_self _,le_of_not_ge h,hr⟩

theorem secant {c : ℂ} {D : PressureData c} {A : ℕ → ℝ} {a d G : ℝ} {j : Fin 401}
    (hv : ConvexOn ℝ (Set.Icc (-1:ℝ) 1) (inside A)) {p q x : ℝ}
    (hp : p ∈ Set.Icc (-1:ℝ) 1) (hq : q ∈ Set.Icc (-1:ℝ) 1)
    (hl : p ≤ x) (hr : x ≤ q)
    (h1 : inside A p ≤ segmentLine D j a d G p)
    (h2 : inside A q ≤ segmentLine D j a d G q) :
    inside A x ≤ segmentLine D j a d G x := by
  by_cases he : p=q
  · rw [show x=p by linarith only [he,hl,hr]]
    exact h1
  let r := (x-p)/(q-p)
  have h0 := sub_pos.mpr (lt_of_le_of_ne (hl.trans hr) he)
  have h3 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hl) h0.le
  have h4 : 0 ≤ 1-r := sub_nonneg.mpr ((div_le_one h0).mpr (sub_le_sub_right hr p))
  have hx : (1-r)*p+r*q=x := by unfold r;field_simp;ring
  have ht := hv.2 hp hq h4 h3 (by ring)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,hx] at ht
  apply (ht.trans (add_le_add (mul_le_mul_of_nonneg_left h1 h4)
    (mul_le_mul_of_nonneg_left h2 h3))).trans_eq
  unfold segmentLine tilt
  linear_combination (D.s j*d)*hx

theorem inside_upper {c : ℂ} {D : PressureData c} {A : ℕ → ℝ} {a d G : ℝ}
    (hv : ConvexOn ℝ (Set.Icc (-1:ℝ) 1) (inside A)) (ht : PartitionTest D A a d G)
    {y : ℝ} (hy : y ∈ Set.Icc (-1:ℝ) 1) :
    ∃ j : Fin 401, inside A y ≤ G + tilt D j (a+d*y) := by
  obtain ⟨m,p,hm,h0,h1,hp,hb⟩ := ht
  obtain ⟨k,hk,hl,hr⟩ := bracket p hm (x:=y)
    (by rw [h0];exact hy.1) (by rw [h1];exact hy.2)
  obtain ⟨j,h2,h3⟩ := hb k hk
  exact ⟨j,secant hv (hp k hk.le) (hp (k+1) hk) hl hr h2 h3⟩

end K3.Mask
end

/-! Rounding the multiplicities of finitely many real zeros.
Errors in the upper bound for log |p| need a lower bound on the
majorizing expression, not on the logarithm being majorized. -/
noncomputable section
open Finset
open scoped Classical
namespace K3.Mask

theorem list_of_roots {ι : Type*} (s : Finset ι) (y : ι → ℝ) (k : ι → ℕ)
    {h : ℝ} (hy : ∀ i ∈ s, y i < h) :
    ∃ u : List ℝ, u.length = ∑ i ∈ s, k i ∧ (∀ z ∈ u, z < h) ∧
      ∀ x : ℝ, rootProduct u h x = ∏ i ∈ s, ((x-y i)/(h-y i))^k i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp⟩
  | @insert i s hi ih =>
    obtain ⟨u,hu,h1,h2⟩ := ih (fun j hj => hy j (mem_insert_of_mem hj))
    refine ⟨List.replicate (k i) (y i) ++ u,?_,?_,?_⟩
    · rw [List.length_append,List.length_replicate,sum_insert hi,hu]
    · intro z hz
      rcases List.mem_append.mp hz with hv|hv
      · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hv
        exact hy i (mem_insert_self _ _)
      · exact h1 _ hv
    · intro x
      rw [rootProduct_append,h2,prod_insert hi,rootProduct,List.map_replicate,List.prod_replicate]

theorem root_exponential {ι : Type*} (s : Finset ι) (y : ι → ℝ) (k : ι → ℕ)
    {x h : ℝ} {F : ι → ℝ} (hf : ∀ i ∈ s, |(x-y i)/(h-y i)| ≤ Real.exp (F i)) :
    (∏ i ∈ s, ((x-y i)/(h-y i))^k i)^2 ≤
      Real.exp (2*∑ i ∈ s, (k i:ℝ)*F i) := by
  rw [two_mul,Real.exp_add,← sq]
  rw [← sq_abs,Finset.abs_prod,Real.exp_sum]
  apply pow_le_pow_left₀ (prod_nonneg fun _ _ => abs_nonneg _)
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => ?_
  rw [abs_pow,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (hf i hi) _

theorem floor_loss {x y A : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ A) (hy : -A ≤ y) :
    (⌊x⌋₊:ℝ)*y ≤ x*y + A := by
  have hu := mul_nonneg (sub_nonneg.mpr (Nat.floor_le hx)) (show 0 ≤ y+A by linarith)
  have hv := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one x).le ha
  linarith only [hu,hv]

theorem rounding_loss {ι : Type*} (s : Finset ι) (n : ℕ) {b F : ι → ℝ}
    {A : ℝ} (hb : ∀ i ∈ s, 0 ≤ b i) (ha : 0 ≤ A) (hf : ∀ i ∈ s, -A ≤ F i) :
    2*(∑ i ∈ s, (⌊(n:ℝ)*b i⌋₊:ℝ)*F i) ≤
      n*(2*∑ i ∈ s, b i*F i)+2*s.card*A := by
  have he := sum_le_sum (s:=s) (fun i hi => floor_loss
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (hb i hi)) ha (hf i hi))
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_assoc,← mul_sum] at he
  linarith only [he]

theorem length_rounded {ι : Type*} (s : Finset ι) (n : ℕ) {b : ι → ℝ}
    (hb : ∀ i ∈ s, 0 ≤ b i) :
    ((↑(∑ i ∈ s, ⌊(n:ℝ)*b i⌋₊):ℝ)) ≤ n*∑ i ∈ s, b i := by
  rw [Nat.cast_sum,mul_sum]
  exact sum_le_sum fun i hi => Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hb i hi))

end K3.Mask
end

/-! A discrete substitute for the limiting logarithmic potential.
The grid is fixed after the tolerance is chosen. Its masses are
rounded down independently for each degree parameter n. -/
noncomputable section
open Filter Finset
namespace K3.Mask

theorem approximate_roots {A : ℕ → ℝ} {β a d h : ℝ} {w : ℂ}
    (hd : 0 < d) (hh : a+d < h) (hw : Coordinate a d h w) (hw' : ‖w‖ < 1)
    (ha : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ amplitude A β z) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ u : List ℝ, (u.length:ℝ) ≤ n*β ∧
      (∀ y ∈ u, y < h) ∧
      ∀ x : ℝ, ∀ t : ℂ, Coordinate a d x t →
        rootProduct u h x ^2 ≤
          Real.exp (n*(potential A β t - potential A β w + ε)) := by
  obtain ⟨r,K,hr,hr',hrw,hk,hε⟩ := choose_truncation A β hw' (half_pos he)
  let M := 18+K+1
  have hM : 18+K < M := Nat.lt_succ_self _
  let _ : NeZero M := ⟨by omega⟩
  let U := 4*(K:ℝ)-Real.log ‖w‖
  have hu : 0 ≤ U := sub_nonneg.mpr ((Real.log_nonpos (norm_nonneg w) hw'.le).trans
    (by positivity))
  let y : ZMod M → ℝ := fun v => node a d (unitPoint v)
  let b : ZMod M → ℝ := massAt A β
  have hy (v) (_ : v ∈ univ) : y v < h := node_lt hd hh (unitPoint_norm v)
  have hb (v) (_ : v ∈ univ) : 0 ≤ b v :=
    div_nonneg (ha _ (unitPoint_norm v)) (Nat.cast_nonneg _)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (2*M*U/(ε/2)))] with n hn
  let k := fun v => ⌊(n:ℝ)*b v⌋₊
  obtain ⟨u,hl,h1,h2⟩ := list_of_roots univ y k hy
  refine ⟨u,?_,h1,?_⟩
  · rw [hl,← mass_total A β (M:=M) (by omega)]
    exact length_rounded univ n hb
  intro x t ht
  let F := fun v : ZMod M => regularLog K r w t (unitPoint v)
  have h3 (v) (_ : v ∈ univ) : |(x-y v)/(h-y v)| ≤ Real.exp (F v) :=
    ratio_upper K hd hh hw ht hr hr' hrw (unitPoint_norm v)
  have h4 (v) (_ : v ∈ univ) : -U ≤ F v := by
    rw [show -U = Real.log ‖w‖ - 4*K by unfold U;ring]
    exact regular_lower K hr hr' hrw ht.bound (unitPoint_norm v)
  have h5 := rounding_loss univ n hb hu h4
  rw [card_univ,ZMod.card] at h5
  have h6 : 2*(∑ v : ZMod M, b v * F v) ≤
      potential A β t - potential A β w + ε/2 :=
    grid_upper A β ht.bound w hk hM hε
  have h7 := mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg (α:=ℝ) n)
  rw [div_le_iff₀ (half_pos he)] at hn
  rw [h2]
  apply (root_exponential univ y k h3).trans
  apply Real.exp_le_exp.mpr
  apply h5.trans
  linarith only [hn,h7]

end K3.Mask
end

/-! The cyclic windows of §5. A window of length n starts just after
s. The portion lying near 1 is listed first, so that the two blocks
are in increasing order of their exponents. -/
noncomputable section
open Finset
namespace K3

def cyclic (L n s : ℕ) : TwoBlocks :=
  ⟨1,n-min n (L-s),1+s,min n (L-s)⟩

theorem cyclic_size (L n s : ℕ) : (cyclic L n s).size = n := by
  unfold TwoBlocks.size cyclic
  dsimp only
  omega

theorem cyclic_ordered {L n : ℕ} (h : n ≤ L) (s : ℕ) : (cyclic L n s).Ordered := by
  simp only [cyclic,TwoBlocks.Ordered];omega

theorem cyclic_within {L n : ℕ} (h : n ≤ L) (s : ℕ) : (cyclic L n s).Within L := by
  intro j hj
  simp only [cyclic,TwoBlocks.Indices] at hj
  rcases hj with ⟨u,hu,he⟩|⟨u,hu,he⟩ <;> omega

def wrap (L k : ℕ) := if k < L then k else k-L

theorem wrap_sum {L s : ℕ} (hs : s ≤ L) (f : ℕ → ℝ) :
    (∑ j ∈ range L, f (wrap L (s+j))) = ∑ j ∈ range L, f j := by
  have h0 : L-s+s=L := Nat.sub_add_cancel hs
  have h1 : s+(L-s)=L := Nat.add_sub_of_le hs
  have hu (g : ℕ → ℝ) (a b : ℕ) (h : a+b=L) :
      ∑ j ∈ range L, g j = (∑ j ∈ range a, g j) + ∑ j ∈ range b, g (a+j) := by
    rw [← sum_range_add,h]
  rw [hu (fun j => f (wrap L (s+j))) _ _ h0,hu f _ _ h1,add_comm]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    rw [wrap,ite_eq_right (by omega),show s+(L-s+j)-L=j by omega]
  · refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [wrap,ite_eq_left (by omega)]

theorem cyclic_value {L n s : ℕ} (hs : s < L) (c : ℂ) (x : Torus) :
    (cyclic L n s).value c x =
      ∑ j ∈ range n, projection c (1+wrap L (s+j)) x := by
  let m := min n (L-s)
  have he : m+(n-m)=n := Nat.add_sub_of_le (min_le_left _ _)
  have hf : ∀ g : ℕ → ℝ, ∑ j ∈ range n, g j =
      (∑ j ∈ range m, g j) + ∑ j ∈ range (n-m), g (m+j) := fun g => by
    rw [← sum_range_add,he]
  rw [hf (fun j => projection c (1+wrap L (s+j)) x),TwoBlocks.value,add_comm]
  simp only [cyclic,blockProjection]
  change (∑ j ∈ range m, projection c (1+s+j) x) +
      (∑ j ∈ range (n-m), projection c (1+j) x) = _
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    have ht := (mem_range.mp hj).trans_le (min_le_right n (L-s))
    rw [wrap,ite_eq_left (by omega),add_assoc]
  · refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    have hm : m=L-s := by unfold m at *;omega
    rw [wrap,ite_eq_right (by omega),show s+(m+j)-L=j by omega]

theorem all_windows {L n : ℕ} (hn : n ≤ L) (c : ℂ) (x : Torus) :
    ∑ s ∈ range L, (cyclic L n s).value c x = (n:ℝ)*blockProjection c 1 L x := by
  rw [sum_congr rfl (fun s hs => cyclic_value (n:=n) (mem_range.mp hs) c x),sum_comm]
  have h (j : ℕ) (hj : j ∈ range n) :
      (∑ s ∈ range L, projection c (1+wrap L (s+j)) x) = blockProjection c 1 L x := by
    simp_rw [add_comm _ j]
    exact wrap_sum ((mem_range.mp hj).le.trans hn) (fun i => projection c (1+i) x)
  rw [sum_congr rfl h,sum_const,card_range,nsmul_eq_mul]

theorem window_large {L n : ℕ} (hn : n ≤ L) (hp : 0 < n) {c : ℂ} {x : Torus} {h : ℝ}
    (hx : (L:ℝ)*h < blockProjection c 1 L x) :
    ∃ s ∈ range L, h < (cyclic L n s).mean c x := by
  by_contra! ht
  have hu (s : ℕ) (hs : s ∈ range L) : (cyclic L n s).value c x ≤ (n:ℝ)*h := by
    have he := ht s hs
    rw [TwoBlocks.mean,cyclic_size,inv_mul_le_iff₀ (by positivity : (0:ℝ)<n)] at he
    exact he
  have hh := sum_le_sum hu
  rw [all_windows hn,sum_const,card_range,nsmul_eq_mul,mul_left_comm (L:ℝ)] at hh
  exact (mul_lt_mul_of_pos_left hx (by positivity : (0:ℝ) < n)).not_ge hh

end K3
end

/-! Nearest direction on the regular 128-gon. Index 64 is the
negative real axis. Thus the representatives range from -63 to 64. -/
noncomputable section
open Finset
open scoped Real
namespace K3

def directions : Finset ℤ := Icc (-63) 64

def maskAngle (j : ℤ) : ℝ := j*π/64

def direction (j : ℤ) : ℂ := Complex.exp ((↑(-maskAngle j):ℂ)*Complex.I)

def directionLevel (r : ℝ) (j : ℤ) : ℝ := r*Real.cos (π/128)+0.024*Real.cos (maskAngle j)

theorem directions_card : directions.card = 128 := by norm_num [directions,Int.card_Icc]

theorem direction_norm (j : ℤ) : ‖direction j‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem direction_re (j : ℤ) : (direction j).re = Real.cos (maskAngle j) := by
  rw [direction,Complex.exp_ofReal_mul_I_re,Real.cos_neg]

theorem directed_re (j : ℤ) (z : ℂ) :
    (direction j*z).re = ‖z‖*Real.cos (z.arg-maskAngle j) := by
  have he : direction j*z =
      (↑‖z‖:ℂ) * Complex.exp ((↑(z.arg-maskAngle j):ℂ)*Complex.I) := by
    conv_lhs => rhs;rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [direction,mul_left_comm,← Complex.exp_add]
    congr 2
    push_cast;ring
  rw [he,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]

theorem endpoint_direction : direction (-64) = direction 64 := by
  have ep : maskAngle 64 = π := by unfold maskAngle;push_cast;ring
  have em : maskAngle (-64) = -π := by unfold maskAngle;push_cast;ring
  rw [direction,direction,em,ep,neg_neg,Complex.ofReal_neg,neg_mul,
    Complex.exp_pi_mul_I,Complex.exp_neg_pi_mul_I]

theorem nearest_direction (z : ℂ) :
    ∃ j ∈ directions, ‖z‖*Real.cos (π/128) ≤ (direction j*z).re := by
  let u := z.arg * 64/π
  let j := round u
  have hp := Real.pi_pos
  have h1 : -64 ≤ u := (le_div_iff₀ hp).mpr (by linarith only [Complex.neg_pi_lt_arg z])
  have h2 : u ≤ 64 := (div_le_iff₀ hp).mpr (by linarith only [Complex.arg_le_pi z])
  have hj : |u-j| ≤ 1/2 := abs_sub_round _
  have hu := abs_le.mp hj
  have ha : (-65:ℤ) < j := by exact_mod_cast (show (-65:ℝ) < j by linarith only [h1,hu.2])
  have hb : j < 65 := by exact_mod_cast (show (j:ℝ) < 65 by linarith only [h2,hu.1])
  have he : z.arg-maskAngle j = (u-j)*(π/64) := by
    unfold u maskAngle
    field_simp
  have hd : |z.arg-maskAngle j| ≤ π/128 := by
    rw [he,abs_mul,abs_of_pos (by positivity : 0 < π/64)]
    exact (mul_le_mul_of_nonneg_right hj (by positivity)).trans_eq (by ring)
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith : π/128 ≤ π) hd
  rw [Real.cos_abs] at hc
  have h : ‖z‖*Real.cos (π/128) ≤ (direction j*z).re := by
    rw [directed_re]; exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)
  by_cases h₀ : j = -64
  · rw [h₀,endpoint_direction] at h
    exact ⟨64,mem_Icc.mpr (by omega),h⟩
  · exact ⟨j,mem_Icc.mpr (by omega),h⟩

theorem projected_full (N L : ℕ) (hl : 0 < L) (x : Torus) (c : ℂ) :
    (L:ℝ)*(c*z N L x).re = blockProjection c 1 L x := by
  have he : (L:ℂ)*(c*z N L x) = ∑ j ∈ range L, c * lac (1+j) x := by
    rw [atBlock_z,atBlock_eq,← mul_sum,mul_left_comm,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hl.ne')]
  rw [← Complex.re_ofReal_mul,Complex.ofReal_natCast,he,Complex.re_sum]
  rfl

theorem direction_window {N L n : ℕ} (hn : n ≤ L) (hp : 0 < n)
    {r : ℝ} {x : Torus} (hv : r < multiplier N L x) :
    ∃ j ∈ directions, ∃ s ∈ range L, directionLevel r j < (cyclic L n s).mean (direction j) x := by
  obtain ⟨j,hj,hd⟩ := nearest_direction (z N L x-0.024)
  have hc : 0 < Real.cos (π/128) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith only [Real.pi_pos],by linarith only [Real.pi_pos]⟩
  have he := (mul_lt_mul_of_pos_right hv hc).trans_le hd
  rw [mul_sub,Complex.sub_re,Complex.mul_re (direction j) 0.024,direction_re] at he
  norm_num at he
  have hl := hp.trans_le hn
  refine ⟨j,hj,window_large hn hp ?_⟩
  rw [← projected_full N L hl]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  rw [directionLevel,Complex.mul_re]
  linarith only [he]

end K3
end

/-! Choice of the length of a cyclic window. The upper and lower
bounds on log Z are uniform in Z, including the truncated last scale. -/
noncomputable section
open Filter
namespace K3

theorem mask_degree : ∀ᶠ N : ℕ in atTop, 2*length N*2^length N ≤ N := by
  have h : 1/Real.log 2 < 2 := by
    rw [div_lt_iff₀ (by linarith only [Real.log_two_gt_d9])]
    linarith only [Real.log_two_gt_d9]
  filter_upwards [max_power,logn_top.eventually (eventually_ge_atTop 4),
    length_ratio.eventually (gt_mem_nhds h)] with N hp hl hr
  have hn : 0 < logn N := by linarith
  have hm : (length N:ℝ) < 2*logn N := (div_lt_iff₀ hn).mp hr
  have hx : (4:ℝ)^19 ≤ (logn N)^19 := pow_le_pow_left₀ (by norm_num) hl _
  have hy : 2*(length N:ℝ) ≤ logn N^20 := by
    rw [show 20 = 19+1 from rfl,pow_succ]
    exact (show 2*(length N:ℝ) ≤ 4*logn N by linarith).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hx]) hn.le)
  have he : (2:ℝ)*length N*((2^length N:ℕ):ℝ) ≤ N := by
    apply (mul_le_mul hy hp (Nat.cast_nonneg _) (pow_nonneg hn.le _)).trans_eq
    exact mul_div_cancel₀ _ (by positivity : (logn N)^20 ≠ 0)
  exact_mod_cast he

theorem log_block {i Z N : ℕ} (hn : 0 < N) (hz : BlockRange N i Z) :
    0 < Z ∧ gamma*logn N ≤ logn Z ∧ logn Z ≤ (meshT i+kSmall)*logn N := by
  have hp := (power_pos hn gamma).trans_le hz.1
  have he := Real.log_le_log (power_pos hn gamma) hz.1
  have hu := Real.log_le_log hp hz.2
  rw [power,Real.log_rpow (by positivity)] at he hu
  exact ⟨Nat.cast_pos.mp hp,he,hu⟩

structure MaskScale (i Z n : ℕ) : Prop where
  pos : 0 < n
  lower : n*Real.log 2*meshT i ≤ logn Z
  upper : logn Z ≤ n*Real.log 2*(meshT i+2*kSmall)

theorem mask_scale {i : ℕ} (hi : i < 104) (M : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ Z, BlockRange N i Z →
      ∃ n, M ≤ n ∧ n ≤ length N ∧ MaskScale i Z n := by
  let t := meshT i
  let c := Real.log 2
  let K := max M 1000000
  have hc : 0 < c := Real.log_pos (by norm_num)
  have ht : 0 < t := (show (0:ℝ)<0.075 by norm_num).trans_le (t_range hi).1
  have hg := gamma_pos
  have hb := kSmall_pos
  have hr : c*(t+kSmall) < c*(t+2*kSmall) :=
    mul_lt_mul_of_pos_left (by linarith) hc
  have hu := (inverse_ratio.mul_const (t+kSmall)).eventually (gt_mem_nhds hr)
  filter_upwards [hu,length_top.eventually (eventually_ge_atTop (K:ℝ)),
    logn_top.eventually (eventually_ge_atTop (K*(c*t)/gamma)),length_pos,
    eventually_gt_atTop 0] with N h1 h2 h3 hL hN
  intro Z hZ
  obtain ⟨_,hz,hw⟩ := log_block hN hZ
  let w := logn Z/(c*t)
  let n := min (length N) ⌊w⌋₊
  have h4 : (K:ℝ) ≤ w := (le_div_iff₀ (mul_pos hc ht)).mpr
    (((div_le_iff₀ hg).mp h3).trans (by rwa [mul_comm]))
  have h5 : K ≤ n := le_min (Nat.cast_le.mp h2) (Nat.le_floor h4)
  have hn : 1000000 ≤ n := (le_max_right _ _).trans h5
  have h6 : (n:ℝ) ≤ w := (Nat.cast_le.mpr (min_le_right (length N) ⌊w⌋₊)).trans
    (Nat.floor_le ((Nat.cast_nonneg _).trans h4))
  have he : n*c*t ≤ logn Z := by
    rw [mul_assoc];exact (le_div_iff₀ (mul_pos hc ht)).mp h6
  refine ⟨n,(le_max_left _ _).trans h5,min_le_left _ _,⟨by omega,he,?_⟩⟩
  change logn Z ≤ n*c*(t+2*kSmall)
  rcases le_total (length N) ⌊w⌋₊ with h|h
  · have h₁ : logn N/(length N:ℝ) * (t+kSmall) ≤ c*(t+2*kSmall) := le_of_lt h1
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < (length N:ℝ))] at h₁
    rw [show n = length N from min_eq_left h]
    apply hw.trans
    change (t+kSmall)*logn N ≤ _
    linarith only [h₁]
  · have hf : w < (n:ℝ)+1 := by rw [show n = ⌊w⌋₊ from min_eq_right h];exact Nat.lt_floor_add_one _
    have hv := (div_lt_iff₀ (mul_pos hc ht)).mp hf
    have h7 : (1000000:ℝ) ≤ n := by exact_mod_cast hn
    have h8 : t ≤ n*(2*kSmall) := by
      unfold kSmall t;linarith only [h7,(t_range hi).2]
    linarith only [hv,mul_le_mul_of_nonneg_left h8 hc.le]

end K3
end

/-! All polynomial losses, including the 128 directions and the L
cyclic windows, are absorbed simultaneously. -/
noncomputable section
open Filter
namespace K3

def maskOverhead (L : ℕ) : ℝ := 128 * L * (100*((L:ℝ)+1)^2*(401*200^2))

theorem window_overhead :
    ∀ᶠ N : ℕ in atTop, maskOverhead (length N) ≤ power N (gamma*kSmall) := by
  have h : 1/Real.log 2 < 2 := by
    rw [div_lt_iff₀ (by linarith only [Real.log_two_gt_d9])]
    linarith only [Real.log_two_gt_d9]
  let C : ℝ := 128*2*(100*3^2*(401*200^2))
  filter_upwards [length_ratio.eventually (gt_mem_nhds h),
    logn_top.eventually (eventually_ge_atTop 1),
    absorb_log 3 C (mul_pos gamma_pos kSmall_pos)] with N hr hl he
  have hp := zero_lt_one.trans_le hl
  have hm : (length N:ℝ) < 2*logn N := (div_lt_iff₀ hp).mp hr
  have h1 : (length N:ℝ)+1 ≤ 3*logn N := by linarith only [hm,hl]
  apply le_trans _ he
  calc
    _ ≤ 128*(2*logn N)*(100*(3*logn N)^2*(401*200^2)) := by
      unfold maskOverhead
      gcongr
    _ = _ := by unfold C;ring

theorem log_capacity {i Z n : ℕ} (hi : i < 104) (h : MaskScale i Z n) :
    logn Z ≤ n*Real.log 2 := by
  have ht : meshT i + 2*kSmall ≤ 1 := by
    unfold kSmall;linarith only [(t_range hi).2]
  exact h.upper.trans (mul_le_of_le_one_right
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))) ht)

theorem overhead_exp {N i Z n : ℕ} (hn : 0 < N) (hi : i < 104) (hz : BlockRange N i Z)
    (h : MaskScale i Z n) (hw : maskOverhead (length N) ≤ power N (gamma*kSmall)) :
    maskOverhead (length N) ≤ Real.exp (n*Real.log 2*kSmall) := by
  have he := mul_le_mul_of_nonneg_right
    ((log_block hn hz).2.1.trans (log_capacity hi h)) kSmall_pos.le
  apply hw.trans
  rw [← Real.log_le_log_iff (power_pos hn _) (Real.exp_pos _),Real.log_exp,
    power,Real.log_rpow (by positivity)]
  unfold logn at he
  linarith only [he]

theorem mask_gain {i Z n L : ℕ} (hi : i < 104) (hz : 0 < Z)
    (h : MaskScale i Z n) (hw : maskOverhead L ≤ Real.exp (n*Real.log 2*kSmall)) :
    (Z:ℝ) * (maskOverhead L * Real.exp (-(n:ℝ)*Real.log 2*(meshT i+8*kSmall))) ≤
      power Z (-kSmall) ∧
    maskOverhead L * Real.exp (n*Real.log 2*(meshT i-8*kSmall)) ≤ power Z (1-kSmall) := by
  have hp : 0 < (Z:ℝ) := by positivity
  have hl : 0 ≤ n*Real.log 2*kSmall :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))) kSmall_pos.le
  have hu := mul_le_mul_of_nonneg_right (log_capacity hi h) kSmall_pos.le
  constructor
  · apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le) hp.le).trans
    rw [← Real.exp_add,← Real.log_le_log_iff (by positivity) (power_pos hz _),
      Real.log_mul hp.ne' (Real.exp_pos _).ne',Real.log_exp,power,
      Real.log_rpow hp]
    change logn Z + _ ≤ -kSmall*logn Z
    linarith only [h.upper,hu,hl]
  · apply (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le).trans
    rw [← Real.exp_add,← Real.log_le_log_iff (Real.exp_pos _) (power_pos hz _),
      Real.log_exp,power,Real.log_rpow hp]
    change _ ≤ (1-kSmall)*logn Z
    linarith only [h.lower,hu,hl]

end K3
end

/-! Each summand of the majorant for a fixed direction and cyclic
window. The constants are the same for every pair. -/
noncomputable section
open Filter MeasureTheory Finset
namespace K3

def singleCost (L : ℕ) : ℝ := 100*((L:ℝ)+1)^2*(401*200^2)
def decayRate (i n : ℕ) : ℝ := -(n:ℝ)*Real.log 2*(meshT i+8*kSmall)
def growthRate (i n : ℕ) : ℝ := n*Real.log 2*(meshT i-8*kSmall)

structure Component (N i n : ℕ) (j : ℤ) (s : ℕ) (H : Torus → ℝ) : Prop where
  cont : Continuous H
  positive : ∀ x, 0 ≤ H x
  major : ∀ x, directionLevel (radius i) j < (cyclic (length N) n s).mean (direction j) x →
    1 ≤ H x
  band : BandLimited H N
  integral : (∫ x, H x ∂haar) ≤ singleCost (length N)*Real.exp (decayRate i n)
  mass : coeffMass H N ≤ singleCost (length N)*Real.exp (growthRate i n)

theorem loss_integral {i n : ℕ} {J : ℝ}
    (h : Real.log 2 * (meshT i+8*kSmall) ≤ J) (L : ℕ) :
    polynomialLoss n J ≤ singleCost L * Real.exp (decayRate i n) := by
  have hm : 1 ≤ 100*((L:ℝ)+1)^2 := by
    nlinarith only [Nat.cast_nonneg (α:=ℝ) L,sq_nonneg (L:ℝ)]
  have hu := mul_le_mul_of_nonpos_left h (neg_nonpos.mpr (Nat.cast_nonneg (α:=ℝ) n))
  exact mul_le_mul (le_mul_of_one_le_left (by norm_num) hm)
    (Real.exp_le_exp.mpr (by unfold decayRate;linarith only [hu])) (Real.exp_pos _).le
    (by unfold singleCost;positivity)

theorem loss_mass {i n L k : ℕ} {J β : ℝ}
    (h : entropy β-J ≤ Real.log 2 * (meshT i-8*kSmall)) (hk : k ≤ L) :
    100*((k:ℝ)+1)^2*Real.exp (n*entropy β) * polynomialLoss n J ≤
    singleCost L * Real.exp (growthRate i n) := by
  have he : 100*((k:ℝ)+1)^2*Real.exp (n*entropy β) * polynomialLoss n J =
      singleCost k * Real.exp ((n:ℝ)*(entropy β-J)) := by
    rw [singleCost,polynomialLoss,mul_sub,sub_eq_add_neg,Real.exp_add,neg_mul];ring
  rw [he]
  apply mul_le_mul _ _ (Real.exp_pos _).le (by unfold singleCost;positivity)
  · unfold singleCost;gcongr
  · rw [Real.exp_le_exp,growthRate,mul_assoc]
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

def ComponentAt (i n : ℕ) (j : ℤ) :=
  ∀ N, n ≤ length N → 2*length N*2^length N ≤ N → ∀ s, ∃ H, Component N i n j s H

theorem component_of_scalar {i : ℕ} {j : ℤ}
    (h : ScalarPolynomials (direction j) (directionLevel (radius i) j) (meshT i)) :
    ∀ᶠ n in atTop, ComponentAt i n j := by
  obtain ⟨D,β,J,hb,hb',h1,h2,hp⟩ := h
  filter_upwards [hp,eventually_gt_atTop 0] with n hu hn
  obtain ⟨u,hk,hl,hv⟩ := hu
  intro N hN hdeg s
  let B := cyclic (length N) n s
  let c := direction j
  let z := directionLevel (radius i) j
  have hr : B.Within (length N) := cyclic_within hN _
  have he : B.size = n := cyclic_size _ _ _
  have ht : u.length ≤ length N := by
    have ht' : (u.length:ℝ) ≤ n := hk.trans
      (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith only [hb']))
    exact (Nat.cast_le.mp ht').trans hN
  have hm : (∫ x, B.majorant c z u x ∂haar) ≤ polynomialLoss n J := by
    rw [← he]
    exact polynomial_mean (direction_norm j) (cyclic_ordered hN _)
      (he.symm ▸ hn) (D:=D) (by rw [he];exact hv)
  refine ⟨B.majorant c z u, B.majorant_cont _ _ _,fun _ => sq_nonneg _,?_,?_,
    hm.trans (loss_integral h1 _),?_⟩
  · intro x hx
    exact one_le_pow₀ (rootProduct_ge_one hl hx.le)
  · exact TwoBlocks.majorant_band hr _ _ _ (le_trans (by gcongr) hdeg)
  · have hg := TwoBlocks.majorant_mass hr c z u N hb hb' (by rw [he];exact hk)
    rw [he] at hg
    exact hg.trans ((mul_le_mul_of_nonneg_left hm (by positivity)).trans (loss_mass h2 ht))

end K3
end

/-! Passage from scalar polynomials to a single polynomial on the
circle. This also proves the desired uniformity at the two endpoints
of the range of Z. -/
noncomputable section
open Filter Finset MeasureTheory
open scoped Classical
namespace K3

def gridDirections (L : ℕ) := directions ×ˢ range L

theorem grid_sum_const (L : ℕ) (a : ℝ) :
    ∑ _ ∈ gridDirections L, singleCost L * a = maskOverhead L * a := by
  rw [sum_const,gridDirections,card_product,directions_card,card_range,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat,maskOverhead,singleCost]
  ring

set_option maxRecDepth 4096 in
theorem combine_components {N i n : ℕ} (hp : 0 < n) (hl : n ≤ length N)
    (hd : 2*length N*2^length N ≤ N) (h : ∀ j ∈ directions, ComponentAt i n j) :
    ∃ H, Covers N i H ∧
      ‖hCoeff H 0‖ ≤ maskOverhead (length N)*Real.exp (decayRate i n) ∧
      coeffMass H N ≤ maskOverhead (length N)*Real.exp (growthRate i n) := by
  let L := length N
  let S := directions ×ˢ range L
  have hv (w : ℤ × ℕ) (hw : w ∈ S) : ∃ H, Component N i n w.1 w.2 H := by
    have hm : w.1 ∈ directions ∧ w.2 ∈ range L := by
      exact (Finset.mem_product (s:=directions) (t:=range L)).mp hw
    exact h w.1 hm.1 N hl hd w.2
  let G := fun w : ℤ × ℕ => if hw : w ∈ S then (hv w hw).choose else fun _ => 0
  have hg (w : ℤ × ℕ) (hw : w ∈ S) : Component N i n w.1 w.2 (G w) := by
    dsimp only [G]
    rw [dite_eq_left hw]
    exact (hv w hw).choose_spec
  let H := fun x => ∑ w ∈ S, G w x
  have hc : ∀ w ∈ S, Continuous (G w) := fun w hw => (hg w hw).cont
  have hn : ∀ x, 0 ≤ H x := fun x => sum_nonneg fun w hw => (hg w hw).positive x
  refine ⟨H,⟨continuous_finsetSum S hc,hn,?_,band_sum S hc (fun w hw => (hg w hw).band)⟩,?_,?_⟩
  · intro x hx
    obtain ⟨j,hj,s,hs,hm⟩ := direction_window (N:=N) (r:=radius i) (x:=x) hl hp hx
    have hw : (j,s) ∈ S := mem_product.mpr ⟨hj,hs⟩
    exact ((hg (j,s) hw).major x hm).trans
      (single_le_sum (f:=fun w => G w x) (fun w ht => (hg w ht).positive _) hw)
  · rw [coeff_zero hn]
    unfold H
    rw [integral_finsetSum S (f:=G) (fun w hw => circle_int (hc w hw))]
    exact (sum_le_sum (s:=S) (fun w hw => (hg w hw).integral)).trans_eq
      (grid_sum_const _ _)
  · exact (coeffMass_sum S hc N).trans
      ((sum_le_sum (s:=S) (fun w hw => (hg w hw).mass)).trans_eq (grid_sum_const _ _))

def DirectionalPolynomials (i : ℕ) :=
  ∀ j ∈ directions, ScalarPolynomials (direction j) (directionLevel (radius i) j) (meshT i)

theorem cover_from_scalars {i : ℕ} (hi : i < 104) (hs : DirectionalPolynomials i) :
    SpectralCover i := by
  have hh : ∀ᶠ n in atTop, ∀ j ∈ directions, ComponentAt i n j :=
    (Filter.eventually_all_finset directions).mpr fun j hj => component_of_scalar (hs j hj)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hh
  refine ⟨1,one_pos,?_⟩
  filter_upwards [mask_scale hi M,mask_degree,window_overhead,eventually_gt_atTop 0]
    with N h1 hd ho hn
  intro Z hz
  obtain ⟨n,hm,hl,hr⟩ := h1 Z hz
  obtain ⟨H,hH,h₂,h₃⟩ := combine_components hr.pos hl hd (hM n hm)
  have hg := mask_gain hi (log_block hn hz).1 hr (overhead_exp hn hi hz hr ho)
  rw [one_mul,one_mul]
  exact ⟨H,hH,(mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)).trans hg.1,
    h₃.trans hg.2⟩

end K3
end

/-! A sufficient criterion for each of the 104 × 128 directions.
There are no asymptotic estimates in this criterion. The rate
and positivity inequalities are still obligations. -/
noncomputable section
open Filter
namespace K3

def maskSlack : ℝ := 9791/1000000000

def MaskCriterion (c : ℂ) (h t : ℝ) : Prop :=
  ∃ (D : PressureData c) (A : ℕ → ℝ) (β a d J : ℝ) (w : ℂ),
    0 < d ∧ a+d < h ∧ 0 < β ∧ β < 1/3 ∧
    Mask.Coordinate a d h w ∧ ‖w‖ < 1 ∧
    (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ Mask.amplitude A β z) ∧
    Real.log 2 * (t+maskSlack) ≤ J ∧ entropy β-J ≤ Real.log 2 * (t-maskSlack) ∧
    ∀ x : ℝ, |x| ≤ 1 → ∃ (v : ℂ) (j : Fin 401), Mask.Coordinate a d x v ∧
      Mask.potential A β v - Mask.potential A β w ≤ tilt D j x - J

theorem scalars_from_mask {c : ℂ} {h t : ℝ} (hc : MaskCriterion c h t) :
    ScalarPolynomials c h t := by
  obtain ⟨D,A,β,a,d,J,w,hd,hh,hb,hb',hw,hw',ha,h1,h2,h3⟩ := hc
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let ε := Real.log 2 * kSmall
  have he : 0 < ε := mul_pos hl kSmall_pos
  have hu : 9*kSmall ≤ maskSlack := by norm_num [kSmall,maskSlack]
  have ht := mul_le_mul_of_nonneg_left hu hl.le
  refine ⟨D,β,J-ε,hb,hb',?_,?_,?_⟩
  · unfold ε;linarith only [h1,ht]
  · unfold ε;linarith only [h2,ht]
  · filter_upwards [Mask.approximate_roots hd hh hw hw' ha he] with n hn
    obtain ⟨u,hk,hz,hg⟩ := hn
    refine ⟨u,hk,hz,fun x hx => ?_⟩
    obtain ⟨v,j,hv,hs⟩ := h3 x hx
    exact ⟨j,(hg x v hv).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by linarith only [hs]) (Nat.cast_nonneg _)))⟩

def Masks (i : ℕ) :=
  ∀ j ∈ directions, MaskCriterion (direction j) (directionLevel (radius i) j) (meshT i)

theorem cover_from_masks {i : ℕ} (hi : i < 104) (h : Masks i) : SpectralCover i :=
  cover_from_scalars hi (fun j hj => scalars_from_mask (h j hj))

end K3
end

/-! Appendix D. The finite chord tests, the two exterior lines, and
a lower bound at one rational point give the global envelope. -/
noncomputable section
namespace K3.Mask

def EndTest {c : ℂ} (D : PressureData c) (A : ℕ → ℝ) (β a d G σ : ℝ) : Prop :=
  EdgeTest (signedCoeffs A σ) β ∧
  ∃ j : Fin 401, edgeD (signedCoeffs A σ) ≤ D.s j*σ*d ∧
    inside A σ ≤ segmentLine D j a d G σ

theorem outside_upper {c : ℂ} {D : PressureData c} {A : ℕ → ℝ} {β a d G σ x : ℝ}
    (hd : 0 < d) (hσ : |σ| = 1) (ht : EndTest D A β a d G σ)
    (hx : 1 < σ*((x-a)/d)) :
    ∃ (v : ℂ) (j : Fin 401), Coordinate a d x v ∧
      potential A β v ≤ G + tilt D j x := by
  obtain ⟨he,j,hs,hv⟩ := ht
  obtain ⟨u,hu,h1,h2⟩ := outer_param hx
  have hm : abscissa u * σ * d = x-a := by
    rw [h2,mul_right_comm σ ((x-a)/d) σ,← sq,← sq_abs,hσ,one_pow,one_mul,
      div_mul_cancel₀ _ hd.ne']
  have h3 : a+σ*d*abscissa u = x := by linarith only [hm]
  have h4 := outer_coord hu h1.le hσ a d
  rw [h3] at h4
  refine ⟨(↑(σ*u):ℂ),j,h4,?_⟩
  rw [outer_value A β hu hσ]
  apply (tangent he hu h1.le).trans
  rw [endpoint_value A β hσ]
  have hn : 0 ≤ abscissa u-1 := sub_nonneg.mpr (by rw [h2];exact hx.le)
  apply (add_le_add hv (mul_le_mul_of_nonneg_right hs hn)).trans_eq
  rw [segmentLine,tilt,tilt]
  linear_combination (D.s j) * h3

theorem envelope {c : ℂ} {D : PressureData c} {A : ℕ → ℝ} {β a d G : ℝ} (hd : 0 < d)
    (hv : ConvexOn ℝ (Set.Icc (-1:ℝ) 1) (inside A)) (hp : PartitionTest D A a d G)
    (hl : EndTest D A β a d G (-1)) (hr : EndTest D A β a d G 1) (x : ℝ) :
    ∃ (v : ℂ) (j : Fin 401), Coordinate a d x v ∧
      potential A β v ≤ G + tilt D j x := by
  let y := (x-a)/d
  by_cases hy : y ∈ Set.Icc (-1:ℝ) 1
  · obtain ⟨j,hj⟩ := inside_upper hv hp hy
    obtain ⟨z,hz,h1,h2⟩ := interior_coordinate (a:=a) (d:=d) hy
    have he : a+d*y = x := by unfold y;rw [mul_div_cancel₀ _ hd.ne'];ring
    rw [he] at h2 hj
    exact ⟨z,j,h2,by rw [potential_inside _ _ hz,h1];exact hj⟩
  rw [Set.mem_Icc] at hy
  unfold y at hy
  rcases lt_or_ge ((x-a)/d) (-1:ℝ) with h|h
  · exact outside_upper hd (by norm_num) hl (by linarith)
  · exact outside_upper hd (by norm_num) hr (by rw [one_mul];exact lt_of_not_ge (fun h' => hy ⟨h,h'⟩))

/-- The trial point r is the reciprocal of the rounded value u used in
the numerical evaluation. L is a lower bound for the exterior value.
The gap in the theorem is L-G. -/
structure ShapeTest {c : ℂ} (D : PressureData c) (A : ℕ → ℝ) (β a d h t G r L : ℝ) : Prop where
  width : 0 < d
  above : a+d < h
  mass : 0 < β
  small : β < 1/3
  convex : ConvexOn ℝ (Set.Icc (-1:ℝ) 1) (inside A)
  positive : ∀ y ∈ Set.Icc (-1:ℝ) 1, 0 ≤ weightPoly A β y
  pieces : PartitionTest D A a d G
  left : EndTest D A β a d G (-1)
  right : EndTest D A β a d G 1
  trial : 0 < r ∧ r ≤ 1 ∧ a+d*abscissa r ≤ h
  lower : L ≤ exterior (signedCoeffs A 1) β r
  gap : Real.log 2 * (t+maskSlack) ≤ L-G
  entropy_gap : entropy β - (L-G) ≤ Real.log 2 * (t-maskSlack)

theorem ShapeTest.criterion {c : ℂ} {D : PressureData c} {A : ℕ → ℝ}
    {β a d h t G r L : ℝ} (hs : ShapeTest D A β a d h t G r L) : MaskCriterion c h t := by
  obtain ⟨w,hw,hw',ht⟩ := right_value hs.width hs.above
    hs.trial.1 hs.trial.2.1 hs.trial.2.2 hs.right.1
  refine ⟨D,A,β,a,d,L-G,w,hs.width,hs.above,hs.mass,hs.small,hw,hw',
    amplitude_pos hs.positive,hs.gap,hs.entropy_gap,fun x _ => ?_⟩
  obtain ⟨v,j,hv,hj⟩ := envelope hs.width hs.convex hs.pieces hs.left hs.right x
  exact ⟨v,j,hv,by linarith only [hs.lower,ht,hj]⟩

end K3.Mask
end

/-! Appendix D. Nonnegative Bernstein coefficients after subdivision
give two finite certificates on [-1,1]. The binomial coefficient
and length of each subinterval are included in its coefficient b. -/
noncomputable section
open Finset Polynomial
namespace K3.Mask

def chebP : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n+2 => Polynomial.C 2 * X * chebP (n+1) - chebP n

def insideP (A : ℕ → ℝ) :=
  ∑ j ∈ Icc (1:ℕ) 18, Polynomial.C (A j) * chebP j

def weightP (A : ℕ → ℝ) (β : ℝ) :=
  Polynomial.C β + ∑ j ∈ Icc (1:ℕ) 18, Polynomial.C (-(j:ℝ)*A j/2) * chebP j

theorem eval_cheb (j : ℕ) (x : ℝ) : (chebP j).eval x = cheb j x := by
  induction j using Nat.twoStepInduction with
  | zero => simp [chebP,cheb]
  | one => simp [chebP,cheb]
  | more n h1 h2 => rw [chebP,cheb,eval_sub,eval_mul,eval_mul,eval_C,eval_X,h1,h2]

theorem eval_inside (A : ℕ → ℝ) (x : ℝ) : (insideP A).eval x = inside A x := by
  simp only [insideP,eval_finsetSum,eval_mul,eval_C,eval_cheb,inside]

theorem eval_weight (A : ℕ → ℝ) (β x : ℝ) : (weightP A β).eval x = weightPoly A β x := by
  simp only [weightP,eval_add,eval_finsetSum,eval_mul,eval_C,eval_cheb,weightPoly]

inductive Bernstein : ℝ[X] → ℝ → ℝ → Prop where
  | leaf {p : ℝ[X]} {l r : ℝ} (n : ℕ) (b : ℕ → ℝ)
      (hb : ∀ j ≤ n, 0 ≤ b j)
      (eq : p = ∑ j ∈ range (n+1), Polynomial.C (b j)*(X-Polynomial.C l)^j*(Polynomial.C r-X)^(n-j)) :
      Bernstein p l r
  | divide {p : ℝ[X]} {l r : ℝ} (m : ℝ)
      (left : Bernstein p l m) (right : Bernstein p m r) : Bernstein p l r

theorem Bernstein.nonneg {p : ℝ[X]} {l r : ℝ} (h : Bernstein p l r) {x : ℝ}
    (hx : x ∈ Set.Icc l r) : 0 ≤ p.eval x := by
  induction h with
  | @leaf l r n b hb eq =>
    rw [eq,eval_finsetSum]
    apply sum_nonneg
    intro j hj
    rw [eval_mul,eval_mul,eval_C,eval_pow,eval_pow,eval_sub,eval_sub,eval_C,eval_C,eval_X]
    exact mul_nonneg (mul_nonneg (hb j (Nat.le_of_lt_succ (mem_range.mp hj)))
      (pow_nonneg (sub_nonneg.mpr hx.1) _)) (pow_nonneg (sub_nonneg.mpr hx.2) _)
  | divide m _ _ ih₁ ih₂ =>
    rcases le_total x m with hx'|hx'
    · exact ih₁ ⟨hx.1,hx'⟩
    · exact ih₂ ⟨hx',hx.2⟩

theorem poly_convex {p : ℝ[X]} (h : Bernstein p.derivative.derivative (-1) 1) :
    ConvexOn ℝ (Set.Icc (-1:ℝ) 1) (fun x => p.eval x) := by
  have he : deriv (fun x => p.eval x) = fun x => p.derivative.eval x :=
    funext fun x => (p.hasDerivAt x).deriv
  apply convexOn_of_deriv2_nonneg' (convex_Icc _ _) p.differentiable.differentiableOn
  · rw [he]
    exact p.derivative.differentiable.differentiableOn
  · intro x hx
    rw [Function.iterate_succ_apply,Function.iterate_one,he,(p.derivative.hasDerivAt x).deriv]
    exact h.nonneg hx

theorem interior_convex {A : ℕ → ℝ} (h : Bernstein (insideP A).derivative.derivative (-1) 1) :
    ConvexOn ℝ (Set.Icc (-1:ℝ) 1) (inside A) := by
  simpa only [eval_inside] using poly_convex h

def WeightTest (A : ℕ → ℝ) (β : ℝ) : Prop :=
  ∃ g : ℝ[X], weightP A β = (1-(X:ℝ[X])^2)*g ∧ Bernstein g (-1) 1

theorem weight_positive {A : ℕ → ℝ} {β : ℝ} (h : WeightTest A β) {x : ℝ}
    (hx : x ∈ Set.Icc (-1:ℝ) 1) : 0 ≤ weightPoly A β x := by
  obtain ⟨g,hg,ht⟩ := h
  rw [← eval_weight,hg,eval_mul,eval_sub,eval_one,eval_pow,eval_X]
  exact mul_nonneg (by nlinarith only [hx.1,hx.2]) (ht.nonneg hx)

end K3.Mask
end

/-! Conjugation reduces the direction checks from 128 to 65.
It also gives the negative tilts from the nonnegative ones by
reflection in the imaginary axis. -/
noncomputable section
open scoped ComplexConjugate
namespace K3

theorem direction_neg (j : ℤ) : direction (-j) = conj (direction j) := by
  rw [direction,direction,← Complex.exp_conj,map_mul,Complex.conj_ofReal,
    Complex.conj_I,maskAngle,maskAngle]
  push_cast
  congr 1
  ring

theorem directionLevel_neg (r : ℝ) (j : ℤ) : directionLevel r (-j) = directionLevel r j := by
  rw [directionLevel,directionLevel,show maskAngle (-j) = -maskAngle j by
    unfold maskAngle;push_cast;ring,Real.cos_neg]

theorem antipode_inv : -antipode = antipode := by
  have he : antipode+antipode=0 := by simpa only [two_smul] using two_antipode
  exact neg_eq_of_add_eq_zero_left he

theorem projection_reflect (c : ℂ) (j : ℕ) (x : Torus) :
    projection (conj c) j x = projection c j (-x) := by
  have he : lac j (-x) = conj (lac j x) := by
    rw [show lac j (-x) = wave (-(↑(2^j:ℕ):ℤ)) x by
      simp only [lac,wave,fourier_apply,smul_neg,neg_smul]]
    exact fourier_neg
  rw [projection,projection,he,← Complex.conj_re (c*_),map_mul,starRingEnd_self_apply]

theorem PressureTest.reflect {c : ℂ} {s P C : ℝ} {f : Torus → ℝ} (h : PressureTest c s P C f) :
    PressureTest (conj c) s P C (fun x => f (-x)) := by
  refine ⟨h.cont.comp continuous_neg,fun _ => h.lower _,fun _ => h.upper _,?_⟩
  intro x
  simp only [projection_reflect,neg_add,antipode_inv,← smul_neg]
  exact h.step (-x)

theorem PressureTest.sign {c : ℂ} {s P C : ℝ} {f : Torus → ℝ} (h : PressureTest c s P C f) :
    PressureTest (-c) (-s) P C f := by
  refine ⟨h.cont,h.lower,h.upper,fun x => ?_⟩
  simp only [projection,neg_mul,Complex.neg_re,neg_neg,mul_neg]
  simpa only [projection] using h.step x

def PressureData.reflect {c : ℂ} (D : PressureData c) : PressureData (conj c) where
  s := D.s
  P := D.P
  test := by
    intro j
    obtain ⟨f,hf⟩ := D.test j
    exact ⟨_,hf.reflect⟩

theorem MaskCriterion.reflect {c : ℂ} {h t : ℝ} (hs : MaskCriterion c h t) :
    MaskCriterion (conj c) h t := by
  obtain ⟨D,A,β,a,d,J,w,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := hs
  exact ⟨D.reflect,A,β,a,d,J,w,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩

def HalfMasks (i : ℕ) :=
  ∀ j : ℤ, 0 ≤ j → j ≤ 64 →
    MaskCriterion (direction j) (directionLevel (radius i) j) (meshT i)

theorem half_to_full {i : ℕ} (h : HalfMasks i) : Masks i := by
  intro j hj
  have hr := Finset.mem_Icc.mp hj
  rcases le_or_gt 0 j with hp|hp
  · exact h j hp hr.2
  · have h1 := (h (-j) (by omega) (by omega)).reflect
    rw [directionLevel_neg,← direction_neg,neg_neg] at h1
    exact h1

end K3
end
