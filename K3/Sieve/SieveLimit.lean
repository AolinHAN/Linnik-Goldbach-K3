import K3.PrimePairs.FirstThreeTerms
import K3.Sieve.PrimeMeasure
import AnalyticNumberTheory.PrimeDistribution.Chebyshev

/-! # Convergence of the ordinary Rosser sums -/

/-! Largest-prime recursion and the exact boundary at D^(1/3). -/
noncomputable section
open Finset Filter K3.Rosser
open scoped Classical Topology
namespace K3.Pair.Limit

variable {x y : ℝ} {p : ℕ}

theorem log_min (hp : p ∈ points x) : Real.log 3 ≤ Real.log p :=
  Real.log_le_log (by norm_num) (by exact_mod_cast (show 3 ≤ p from (mem.mp hp).1))

theorem log_pos (hp : p ∈ points x) : 0 < Real.log p :=
  (Real.log_pos (by norm_num : (1:ℝ) < 3)).trans_le (log_min hp)

theorem subpoints (hp : p ∈ points x) :
    (points x).filter (· < p) = points (Real.log p) := by
  have hp' := (mem.mp hp).2.1.pos
  ext q
  rw [mem_filter,mem,mem]
  constructor
  · rintro ⟨⟨h1,h2,_⟩,h3⟩
    exact ⟨h1,h2,Real.log_lt_log (by have := h2.pos; positivity) (by exact_mod_cast h3)⟩
  · rintro ⟨h1,h2,h3⟩
    have hq := h2.pos
    exact ⟨⟨h1,h2,h3.trans (mem.mp hp).2.2⟩,Nat.cast_lt.mp
      ((Real.log_lt_log_iff (by positivity) (by positivity)).mp h3)⟩

theorem error_expand {s : Finset ℕ} (b : Bool) (D : ℝ)
    (hs : ∀ p ∈ s, 0 < p ∧ incoming b D p) :
    error b D s primeRate = ∑ p ∈ s, primeRate p *
      error (!b) (D/p) (s.filter (· < p)) primeRate := by
  induction s using Finset.induction_on_max with
  | empty => simp [error_empty]
  | @insert p s hp ih =>
    obtain ⟨hp',hi⟩ := hs p (mem_insert_self ..)
    rw [error_insert b D primeRate hp' hp,ite_eq_left hi,ih (fun t ht => hs t (mem_insert_of_mem ht)),
      sum_insert (above_not_mem hp),add_comm,filter_insert,ite_eq_right (lt_irrefl p),
      filter_true_of_mem hp]
    congr 1
    refine sum_congr rfl fun q hq => ?_
    rw [filter_insert,ite_eq_right (hp q hq).not_gt]

theorem enters (hp : 0 < p) (y : ℝ) :
    incoming true (Real.exp y) p ↔ Real.log p < y/3 := by
  have ht : (0:ℝ) < p := by positivity
  rw [incoming,or_iff_right (by decide : ¬ true = false),
    ← Real.log_lt_iff_lt_exp (by positivity : (0:ℝ) < (p:ℝ)^3),Real.log_pow]
  push_cast
  constructor <;> intro <;> linarith

theorem prune (D : ℝ) {s : Finset ℕ} (hs : ∀ p ∈ s, 0 < p) :
    total true D s primeRate = total true D (s.filter (incoming true D)) primeRate := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | @insert p s hp ih =>
    by_cases ht : incoming true D p
    · have he : (insert p s).filter (incoming true D) = insert p s := by
        apply filter_true_of_mem
        intro t h
        rcases mem_insert.mp h with rfl|h
        · exact ht
        have hv : (t:ℝ) ≤ p := by exact_mod_cast (hp _ h).le
        exact Or.inr ((pow_le_pow_left₀ (Nat.cast_nonneg _) hv _).trans_lt
          (ht.resolve_left (by decide)))
      rw [he]
    · rw [total_insert true D primeRate (hs p (mem_insert_self ..)) hp,ite_eq_right ht,
        mul_zero,sub_zero,filter_insert,ite_eq_right ht]
      exact ih (fun _ h => hs _ (mem_insert_of_mem h))

theorem upper_fixed (h : y/3 ≤ x) :
    total true (Real.exp y) (points x) primeRate =
    total true (Real.exp y) (points (y/3)) primeRate := by
  have hp (p : ℕ) (hp : p ∈ points x) := (mem.mp hp).2.1.pos
  rw [prune _ hp]
  congr 1
  ext p
  rw [mem_filter]
  constructor
  · rintro ⟨hm,ht⟩
    exact mem.mpr ⟨(mem.mp hm).1,(mem.mp hm).2.1,(enters (hp _ hm) _).mp ht⟩
  · intro ht
    have hv := points_mono h ht
    exact ⟨hv,(enters (hp _ hv) _).mpr (mem.mp ht).2.2⟩

def actual (C : ℝ) (b : Bool) (y x : ℝ) :=
  y * error b (Real.exp y) (points x) primeRate / C

def W (x : ℝ) := densityProduct (points x) primeRate

def transport (y x : ℝ) (F : ℝ → ℝ → ℝ) :=
  ∑ p ∈ points x, primeRate p * (y/(y-Real.log p)) * F (y-Real.log p) (Real.log p)

theorem recurse {b : Bool} (C : ℝ) (hy : 0 < y) (h : x/y ≤ core b) :
    actual C b y x = transport y x (actual C (!b)) := by
  have ht (p : ℕ) (hp : p ∈ points x) : 0 < p ∧ incoming b (Real.exp y) p := by
    have hv := (mem.mp hp).2.1.pos
    refine ⟨hv,?_⟩
    cases b
    · exact Or.inl rfl
    · have hm := (div_le_iff₀ hy).mp h
      rw [enters hv]
      linarith only [(mem.mp hp).2.2,show x ≤ (1/3)*y from hm]
  simp only [actual,transport]
  rw [error_expand b _ ht,mul_sum,sum_div]
  apply sum_congr rfl
  intro p hp
  have hi := (mem.mp hp).2.1.pos
  have hd : 0 < y-Real.log p := by
    have h1 := (div_le_iff₀ hy).mp (h.trans (core_half b))
    linarith only [h1,(mem.mp hp).2.2,hy]
  rw [subpoints hp,Real.exp_sub,Real.exp_log (by positivity : (0:ℝ)<p)]
  rw [div_eq_mul_inv (a:=y) (b:=y-Real.log p)]
  field_simp

end K3.Pair.Limit
end

/-! At a bounded prime cutoff all the branches are eventually admitted.
On bounded level intervals a finite sum gives an initial uniform bound. -/
noncomputable section
open Finset Filter K3.Rosser
open scoped Classical Topology
namespace K3.Pair.Limit

def allCost (s : Finset ℕ) := ∑ p ∈ s, 3 * Real.log p

theorem allCost_mono : Monotone allCost :=
  fun _ _ hs => sum_le_sum_of_subset_of_nonneg hs
    (fun p _ _ => mul_nonneg (by norm_num) (Real.log_natCast_nonneg p))

theorem exact_sift {s : Finset ℕ} {y : ℝ}
    (hs : ∀ p ∈ s, 0 < p) (hy : allCost s < y) (b : Bool) :
    error b (Real.exp y) s primeRate = 0 := by
  induction s using Finset.induction_on_max generalizing b y with
  | empty => rw [error_empty]
  | @insert p s hp ih =>
    have ht := hs p (mem_insert_self ..)
    have hv (q : ℕ) (hq : q ∈ s) := hs _ (mem_insert_of_mem hq)
    have he : 0 ≤ allCost s := sum_nonneg (fun _ _ => mul_nonneg (by norm_num)
      (Real.log_natCast_nonneg _))
    rw [show allCost (insert p s) = 3 * Real.log p + allCost s from sum_insert (above_not_mem hp)] at hy
    have hl := Real.log_natCast_nonneg p
    have hi : incoming b (Real.exp y) p := by
      cases b
      · exact Or.inl rfl
      exact (enters ht _).mpr (by linarith)
    have hw : Real.exp y / p = Real.exp (y-Real.log p) := by
      rw [Real.exp_sub,Real.exp_log (by positivity : (0:ℝ)<p)]
    rw [error_insert b _ _ ht hp,ite_eq_left hi,hw,
        ih (y:=y) hv (by linarith),ih (y:=y-Real.log p) hv (by linarith),mul_zero,add_zero]

theorem actual_vanish {x y X : ℝ} (C : ℝ) (b : Bool)
    (hx : x ≤ X) (hy : allCost (points X) < y) :
    actual C b y x = 0 := by
  rw [actual,exact_sift (fun _ hp => (mem.mp hp).2.1.pos)
    ((allCost_mono (points_mono hx)).trans_lt hy),mul_zero,zero_div]

def expense (s : Finset ℕ) := ∑ d ∈ s.powerset, |∏ p ∈ d, -primeRate p|

theorem expense_mono : Monotone expense :=
  fun _ _ hs => sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr hs) (fun _ _ _ => abs_nonneg _)

theorem expense_nonneg (s : Finset ℕ) : 0 ≤ expense s :=
  sum_nonneg (fun _ _ => abs_nonneg _)

theorem total_bound (s : Finset ℕ) (b : Bool) (D : ℝ) :
    |total b D s primeRate| ≤ expense s :=
  (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _))

theorem W_le (x : ℝ) : |W x| ≤ expense (points x) := by
  let s := points x
  have hp (p : ℕ) (hp : p ∈ s) : 0 < p ∧ 0 ≤ primeRate p ∧ primeRate p ≤ 1 :=
    ⟨(mem.mp hp).2.1.pos,(primeRate_bounds (mem.mp hp).1).1,
      (primeRate_bounds (mem.mp hp).1).2.le⟩
  have h0 : 0 ≤ W x := Rosser.density_nonneg fun _ h => (hp _ h).2.2
  rw [abs_of_nonneg h0]
  exact (both_bounds hp 1).2.trans ((le_abs_self _).trans (total_bound s true 1))

theorem actual_abs {x y X C : ℝ} (hC : 0 < C) (hy : 0 < y)
    (hY : y ≤ X) (hx : x ≤ y) (b : Bool) :
    |actual C b y x| ≤ X*(2*expense (points X))/C := by
  have ht := abs_sub (total b (Real.exp y) (points x) primeRate) (W x)
  have hv := ht.trans (add_le_add (total_bound ..) (W_le x))
  have hw := expense_mono (points_mono (hx.trans hY))
  have he : |error b (Real.exp y) (points x) primeRate| ≤ 2*expense (points X) := by
    have hv' := hv.trans (add_le_add hw hw)
    rw [← two_mul] at hv'
    cases b
    · rw [error,ite_eq_right (by decide : ¬false=true),abs_sub_comm]
      exact hv'
    exact hv'
  rw [actual,abs_div,abs_mul,abs_of_pos hy,abs_of_pos hC]
  exact div_le_div_of_nonneg_right (mul_le_mul hY he (abs_nonneg _) (hy.le.trans hY)) hC.le

end K3.Pair.Limit
end

/-! Applying the prime quadrature to the two normalized kernels. -/
noncomputable section
open Filter Finset MeasureTheory K3.Rosser
open scoped Topology
namespace K3.Pair.Limit

variable {x y C : ℝ} {b : Bool}

structure Range (b : Bool) (y x : ℝ) : Prop where
  level : 0 < y
  cutoff : 0 < x
  small : x/y ≤ core b

theorem Range.param (h : Range b y x) : x/y ∈ Set.Icc 0 (core b) :=
  ⟨(div_pos h.cutoff h.level).le,h.small⟩

theorem Range.half (h : Range b y x) : x ≤ y/2 := by
  have := (div_le_iff₀ h.level).mp (h.small.trans (core_half b))
  linarith

theorem Range.node (h : Range b y x) {p : ℕ} (hp : p ∈ points x) :
    Real.log p / x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(div_pos (log_pos hp) h.cutoff).le,(div_le_one h.cutoff).mpr (mem.mp hp).2.2.le⟩

theorem Range.shifted (h : Range b y x) {p : ℕ} (hp : p ∈ points x) :
    y/2 ≤ y-Real.log p ∧ y-Real.log p ≤ y-Real.log 3 :=
  ⟨by linarith only [h.half,(mem.mp hp).2.2], sub_le_sub_left (log_min hp) y⟩

theorem Range.fraction (h : Range b y x) {p : ℕ} (hp : p ∈ points x) :
    child (x/y) (Real.log p / x) = Real.log p / (y-Real.log p) := by
  have h1 := h.level
  have h2 := h.cutoff
  have h3 := (half_pos h1).trans_le (h.shifted hp).1
  unfold child
  field_simp

theorem Range.child_bound (h : Range b y x) {p : ℕ} (hp : p ∈ points x) :
    Real.log p / (y-Real.log p) ≤ domain (!b) := by
  rw [← h.fraction hp]
  exact (child_mem h.param (h.node hp)).2

theorem transport_kernel (R : Bool → ℝ → ℝ) (h : Range b y x) :
    transport y x (fun Y X => (X/Y)^3 * R (!b) (X/Y)) =
      gauge b (x/y) * mean x (fun t => kernel R b (x/y,t)) := by
  rw [transport,mean,nodes,one_mul,sum_div,mul_sum]
  apply sum_congr rfl
  intro p hp
  let r := Real.log p
  have he := kernel_fact R h.param (h.node hp)
  rw [h.fraction hp] at he
  have h1 := h.level
  have h2 := h.cutoff
  have h3 : 0 < y-r := (half_pos h1).trans_le (h.shifted hp).1
  calc
    _ = primeRate p * ((r/(y-r))^3*R (!b) (r/(y-r)) / (1-(x/y)*(r/x))) := by
      change primeRate p * (y/(y-r)) * ((r/(y-r))^3 * R (!b) (r/(y-r))) = _
      rw [show 1-x/y*(r/x) = (y-r)/y by field_simp]
      field_simp
    _ = _ := by
      unfold r
      rw [← he,wt]
      ring

theorem price_transfer (b : Bool) :
    ∀ᶠ x : ℝ in atTop, ∀ y, Range b y x →
      transport y x (fun Y X => gauge (!b) (X/Y)) ≤ 0.99 * gauge b (x/y) := by
  filter_upwards [discrete_contraction b] with x hx
  intro y h
  unfold gauge
  rw [transport_kernel factor h]
  exact (mul_le_mul_of_nonneg_left (hx _ h.param)
    (gauge_pos b (div_pos h.cutoff h.level)).le).trans_eq (mul_comm ..)

theorem ideal_transfer (b : Bool) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ y, Range b y x →
      |transport y x (fun Y X => ideal (!b) (X/Y)) - ideal b (x/y)| ≤ δ * gauge b (x/y) := by
  filter_upwards [quadrature (kernel_cont shape_cont b) hd] with x hx
  intro y h
  have hu := div_pos h.cutoff h.level
  change |transport y x (fun Y X => (X/Y)^3 * shape (!b) (X/Y)) - _| ≤ _
  rw [transport_kernel shape h,← ideal_integral hu h.small,← mul_sub,abs_mul,
    abs_of_pos (gauge_pos b hu),mul_comm δ]
  exact mul_le_mul_of_nonneg_left (hx _ h.param) (gauge_pos b hu).le

end K3.Pair.Limit
end

/-! A uniform initial bound and the eventual estimate on bounded cutoffs.
Neither statement requires an asymptotic for a sifted set. -/
noncomputable section
open Filter Finset
open scoped Topology
namespace K3.Pair.Limit

def Fits (C M : ℝ) (b : Bool) (y x : ℝ) : Prop :=
  |actual C b y x - ideal b (x/y)| ≤ M * gauge b (x/y)

def Row (C M y : ℝ) : Prop :=
  ∀ (b : Bool) (x : ℝ), 0 < x → x/y ≤ domain b → Fits C M b y x

variable {u x y X C M D : ℝ} {b : Bool}

theorem Row.mono (h : Row C M y) (hy : 0 < y) (hl : M ≤ D) : Row C D y :=
  fun b x hx hr => (h b x hx hr).trans (mul_le_mul_of_nonneg_right hl
    (gauge_pos b (div_pos hx hy)).le)

theorem gauge_cube (h : u ∈ Set.Icc 0 (domain b)) : u^3 ≤ gauge b u := by
  rcases le_total u (core b) with hu|hu
  · rw [gauge,factor_core hu]
    refine le_mul_of_one_le_right (pow_nonneg h.1 _) ?_
    cases b <;> norm_num [coeff]
  cases b
  · rw [gauge,factor_core h.2]
    exact le_mul_of_one_le_right (pow_nonneg h.1 _) (by norm_num [coeff])
  rw [gauge_one hu]
  exact pow_le_one₀ h.1 (h.2.trans (domain_one _))

theorem ideal_le (h : u ∈ Set.Icc 0 (domain b)) (hm : |shape b u| ≤ M) :
    |ideal b u| ≤ M*gauge b u := by
  rw [ideal,abs_mul,abs_of_nonneg (pow_nonneg h.1 3),mul_comm M]
  exact mul_le_mul (gauge_cube h) hm (abs_nonneg _) (le_trans (pow_nonneg h.1 _) (gauge_cube h))

theorem shape_bounded : ∃ M : ℝ, 0 ≤ M ∧
    ∀ (b : Bool) (u : ℝ), u ∈ Set.Icc 0 (domain b) → |shape b u| ≤ M := by
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn (shape_cont false)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (shape_cont true)
  refine ⟨|A|+|B|,by positivity,?_⟩
  intro b u h
  rw [← Real.norm_eq_abs]
  cases b
  · exact (hA _ h).trans (by linarith only [le_abs_self A,abs_nonneg B])
  exact (hB _ h).trans (by linarith only [le_abs_self B,abs_nonneg A])

theorem bounded_levels (hC : 0 < C) (hX : 0 < X) :
    ∃ M : ℝ, 0 < M ∧ ∀ y, 0 < y → y ≤ X → Row C M y := by
  obtain ⟨A,ha,hA⟩ := shape_bounded
  let a := (Real.log 3 / X)^3
  let L := X*(2*expense (points X))/C
  have h0 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have ha0 : 0 < a := by unfold a;positivity
  have hl : 0 ≤ L := by
    have := expense_nonneg (points X)
    unfold L
    positivity
  refine ⟨L/a+A+1,by positivity,?_⟩
  intro y hy hy' b x hx hr
  have hu := div_pos hx hy
  have ht : x ≤ y := (div_le_one hy).mp (hr.trans (domain_one _))
  have hg := gauge_pos b hu
  have hv := ideal_le ⟨hu.le,hr⟩ (hA b _ ⟨hu.le,hr⟩)
  have hw : |actual C b y x| ≤ L/a * gauge b (x/y) := by
    rcases le_total x (Real.log 3) with h|h
    · rw [actual,points_empty h,Rosser.error_empty,mul_zero,zero_div,abs_zero]
      exact mul_nonneg (div_nonneg hl ha0.le) hg.le
    · have hb : a ≤ gauge b (x/y) := by
        have hh := div_le_div₀ hx.le h hy hy'
        exact (pow_le_pow_left₀ (div_nonneg h0.le hX.le) hh 3).trans (gauge_cube ⟨hu.le,hr⟩)
      exact (actual_abs hC hy hy' ht b).trans
        ((div_mul_cancel₀ L ha0.ne').symm.le.trans (mul_le_mul_of_nonneg_left hb (div_nonneg hl ha0.le)))
  apply (abs_sub _ _).trans
  linarith only [hv,hw,hg]

theorem small_cutoff (C X : ℝ) (b : Bool) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ y : ℝ in atTop, ∀ x : ℝ, 0 < x → x ≤ X → x/y ≤ domain b → Fits C δ b y x := by
  have hc := shape_cont b 0 (show (0:ℝ) ∈ Set.Icc 0 (domain b) from
    ⟨le_rfl,(core_pos b).le.trans (core_dom b)⟩)
  obtain ⟨d,hp,h⟩ := Metric.continuousWithinAt_iff.mp hc δ hd
  filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop (allCost (points X)),
    eventually_gt_atTop (X/d)] with y hy h1 h2
  intro x hx hx' hr
  have h0 := div_pos hx hy
  have hl : x/y < d := (div_lt_iff₀ hy).mpr
    (hx'.trans_lt ((div_lt_iff₀ hp).mp h2 |>.trans_eq (mul_comm ..)))
  have hv := h (show x/y ∈ Set.Icc 0 (domain b) from ⟨h0.le,hr⟩)
    (show dist (x/y) 0 < d by rwa [Real.dist_eq,sub_zero,abs_of_pos h0])
  rw [Fits,actual_vanish C b hx' h1,zero_sub,abs_neg]
  rw [shape_zero,Real.dist_eq,sub_zero] at hv
  exact ideal_le ⟨h0.le,hr⟩ hv.le

end K3.Pair.Limit
end

/-! One step in the induction on the logarithmic level. The smaller
level lies between y/2 and y-log 3. -/
noncomputable section
open Filter Finset K3.Rosser
open scoped Topology
namespace K3.Pair.Limit

def Earlier (C M y : ℝ) := ∀ v, y/2 ≤ v → v ≤ y-Real.log 3 → Row C M v

variable {x y C M δ : ℝ} {b : Bool}

theorem transport_bound (h : Range b y x) (hr : Earlier C M y) :
    |actual C b y x - transport y x (fun Y X => ideal (!b) (X/Y))| ≤
      M * transport y x (fun Y X => gauge (!b) (X/Y)) := by
  rw [recurse C h.level h.small,transport,transport,transport,← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro p hp
  have hv := hr (y-Real.log p) (h.shifted hp).1 (h.shifted hp).2 (!b)
    (Real.log p) (log_pos hp) (h.child_bound hp)
  have ht := (half_pos h.level).trans_le (h.shifted hp).1
  have hc := mul_nonneg (primeRate_bounds (mem.mp hp).1).1 (div_pos h.level ht).le
  rw [← mul_sub,abs_mul,abs_of_nonneg hc,mul_left_comm M]
  exact mul_le_mul_of_nonneg_left hv hc

theorem large_step {δ : ℝ} (hδ : 0 < δ) (b : Bool) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, Range b y x → ∀ C M, 0 ≤ M → Earlier C M y →
      Fits C (δ+0.99*M) b y x := by
  filter_upwards [price_transfer b,ideal_transfer b hδ] with x hp hi
  intro y h C M hm hr
  have ht := (transport_bound h hr).trans (mul_le_mul_of_nonneg_left (hp y h) hm)
  apply (abs_sub_le _ _ _).trans
  apply (add_le_add ht (hi _ h)).trans
  exact le_of_eq (by ring)

theorem core_step (C : ℝ) {δ : ℝ} (hd : 0 < δ) (b : Bool) :
    ∀ᶠ y : ℝ in atTop, ∀ M, 0 ≤ M → Earlier C M y → ∀ x, Range b y x →
      Fits C (δ+0.99*M) b y x := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp (large_step hd b)
  filter_upwards [small_cutoff C X b hd] with y hy
  intro M hm hr x h
  rcases le_total x X with hx|hx
  · exact (hy x h.cutoff hx (h.small.trans (core_dom _))).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (gauge_pos b (div_pos h.cutoff h.level)).le)
  exact hX x hx y h C M hm hr

def normProduct (C x : ℝ) := x * W x / C

def Normalized (C : ℝ) := Tendsto (normProduct C) atTop (𝓝 eulerFactor)

theorem ideal_upper {u : ℝ} (h : 1/3 ≤ u) (h' : u ≤ 1) :
    ideal true u = 2-u⁻¹*eulerFactor := by
  have h0 : 0 < u := by linarith
  have h1 : 1 ≤ u⁻¹ := by rw [← one_div,le_div_iff₀ h0];linarith
  have h2 : u⁻¹ ≤ 3 := by rw [← one_div,div_le_iff₀ h0];linarith
  rw [ideal_formula,gap,ite_eq_left rfl,LinearProfile.gapF,mul_sub,canonical.firstF _ h1 h2]

theorem upper_difference (hy : 0 < y) (h : 1/3 ≤ x/y) (h' : x/y ≤ 1) (C : ℝ) :
    actual C true y x - ideal true (x/y) =
      (actual C true y (y/3) - ideal true (1/3)) +
        3*(normProduct C (y/3)-eulerFactor) - (x/y)⁻¹*(normProduct C x-eulerFactor) := by
  have hv : y/3 ≤ x := by linarith only [(le_div_iff₀ hy).mp h]
  have hx : 0 < x := by linarith
  rw [ideal_upper h h',ideal_upper (le_refl _) (by norm_num)]
  simp only [actual,error,ite_true,upper_fixed hv,normProduct,W,inv_div]
  ring_nf
  field_simp

end K3.Pair.Limit

namespace K3.Pair.Limit

variable {C δ : ℝ}

theorem end_step (hC : Normalized C) (hd : 0 < δ) :
    ∀ᶠ y : ℝ in atTop, ∀ M, Fits C M true y (y/3) → ∀ x : ℝ,
      1/3 ≤ x/y → x/y ≤ 1 → Fits C (M+δ) true y x := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hC) (δ/6) (by positivity))
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (3*X)] with y hy hY
  intro M hm x h h'
  have h₁ : X ≤ y/3 := by linarith
  have h₂ : X ≤ x := by linarith [(le_div_iff₀ hy).mp h]
  have hu : 0 < x/y := by linarith
  have ht := hX _ h₁
  have hv := hX _ h₂
  rw [Real.dist_eq] at ht hv
  have hi : (x/y)⁻¹ ≤ 3 := by rw [← one_div,div_le_iff₀ hu];linarith
  have ha := mul_le_mul_of_nonneg_left (abs_lt.mp hv).1.le (inv_nonneg.mpr hu.le)
  have hb := mul_le_mul_of_nonneg_left (abs_lt.mp hv).2.le (inv_nonneg.mpr hu.le)
  have hc := mul_le_mul_of_nonneg_right hi hd.le
  have he : y/3/y=1/3 := by field_simp
  rw [Fits,he,gauge_one le_rfl,mul_one,abs_le] at hm
  rw [Fits,upper_difference hy h h',gauge_one h,mul_one,abs_le]
  constructor <;> linarith only [hm.1,hm.2,(abs_lt.mp ht).1,(abs_lt.mp ht).2,ha,hb,hc]

theorem row_step (hC : Normalized C) (hd : 0 < δ) :
    ∀ᶠ y : ℝ in atTop, ∀ M, 0 ≤ M → Earlier C M y → Row C (δ+0.99*M) y := by
  filter_upwards [eventually_gt_atTop 0,core_step C hd false,
    core_step C (half_pos hd) true,end_step hC (half_pos hd)] with y hy h1 h2 h3
  intro M hm hr b x hx hup
  cases b
  · exact h1 M hm hr x ⟨hy,hx,hup⟩
  rcases le_total (x/y) (1/3) with h|h
  · exact (h2 M hm hr x ⟨hy,hx,h⟩).trans
      (mul_le_mul_of_nonneg_right (by linarith) (gauge_pos true (div_pos hx hy)).le)
  have hq : Range true y (y/3) := ⟨hy,by positivity,by
    rw [show y/3/y=1/3 by field_simp];exact le_rfl⟩
  rw [show δ+0.99*M = δ/2+0.99*M+δ/2 by ring]
  exact h3 _ (h2 M hm hr _ hq) x h hup

theorem initial (hc : 0 < C) (hC : Normalized C) :
    ∃ M, 0 < M ∧ ∀ y, 0 < y → Row C M y := by
  obtain ⟨Y,hY⟩ := eventually_atTop.mp
    ((eventually_gt_atTop (0:ℝ)).and (row_step hC (by norm_num : (0:ℝ)<1)))
  obtain ⟨A,hA,hb⟩ := bounded_levels hc (hY Y le_rfl).1
  let M := max A (100:ℝ)
  have hm : 100 ≤ M := le_max_right ..
  have hl : 1+0.99*M ≤ M := by linarith
  have hz : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have aux (n : ℕ) (y : ℝ) (hy : 0 < y) (hn : y ≤ n * Real.log 3) : Row C M y := by
    induction n generalizing y with
    | zero => simp at hn; linarith
    | succ n ih =>
      rcases le_total y Y with he|he
      · exact (hb _ hy he).mono hy (le_max_left ..)
      apply Row.mono _ hy hl
      apply (hY y he).2 M (by linarith)
      intro v hv hv'
      apply ih v ((half_pos hy).trans_le hv)
      push_cast at hn
      linarith
  refine ⟨M,by linarith,fun y hy => ?_⟩
  exact aux ⌈y/Real.log 3⌉₊ y hy ((div_le_iff₀ hz).mp (Nat.le_ceil _))

theorem convergence (hc : 0 < C) (hC : Normalized C) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, Row C ε y := by
  obtain ⟨M,hM,hb⟩ := initial hc hC
  have hv (n : ℕ) : ∀ᶠ y : ℝ in atTop, Row C (M*0.995^n) y := by
    induction n with
    | zero =>
      simp only [pow_zero,mul_one]
      exact (eventually_gt_atTop (0:ℝ)).mono hb
    | succ n ih =>
      let m := M*0.995^n
      have hm : 0 < m := by unfold m;positivity
      obtain ⟨Y,hY⟩ := eventually_atTop.mp ih
      filter_upwards [eventually_ge_atTop (2*Y),row_step hC
        (by positivity : 0 < 0.005*m)] with y hy hs
      have ht : Earlier C m y := fun v h _ => hY v (by linarith)
      rw [show M*0.995^(n+1)=0.005*m+0.99*m by unfold m;ring]
      exact hs _ hm.le ht
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 0.995)
    (by norm_num : (0.995:ℝ) < 1)).const_mul M
  rw [mul_zero] at ht
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const he).exists
  filter_upwards [hv n,eventually_gt_atTop 0] with y h hy
  exact h.mono hy hn.le

end K3.Pair.Limit
end

/-! Conversion from the normalized discrepancies to the ordinary
upper and lower sums. The estimate is uniform even for unbounded
sieve parameters in their indicated domains. -/
noncomputable section
open Filter K3.Rosser
open scoped Topology
namespace K3.Pair.Limit

variable {x y u C ε : ℝ} {b : Bool}

theorem gauge_le (hu : u ∈ Set.Icc 0 (domain b)) : u * gauge b u ≤ 27 := by
  have h1 := hu.2.trans (domain_one _)
  have h2 : factor b u ≤ 27 := by
    cases b
    · norm_num [factor]
    exact div_le_self (by norm_num : (0:ℝ) ≤ 27)
      (one_le_pow₀ (le_max_left 1 (3*u)) : (1:ℝ) ≤ max 1 (3*u) ^ 3)
  rw [gauge,← mul_assoc,← pow_succ']
  exact (mul_le_of_le_one_left (factor_pos _ _).le (pow_le_one₀ hu.1 h1)).trans h2

theorem discrepancy_bound (hx : 0 < x) (hy : 0 < y) (hr : x/y ≤ domain b)
    (he : 0 < ε) (hw : |normProduct C x - eulerFactor| ≤ ε) (h : Fits C ε b y x) :
    |x * total b (Real.exp y) (points x) primeRate / C - profile b (y/x)| ≤ 28*ε := by
  have hu := div_pos hx hy
  have hh := mul_le_mul_of_nonneg_left h hu.le
  have ht : |(x/y)*(actual C b y x - ideal b (x/y))| ≤ 27*ε := by
    rw [abs_mul,abs_of_pos hu]
    apply hh.trans
    rw [mul_left_comm,mul_comm ε]
    exact mul_le_mul_of_nonneg_right (gauge_le ⟨hu.le,hr⟩) he.le
  have hv : (x/y)*ideal b (x/y) = gap b (y/x) := by
    rw [ideal_formula,← mul_assoc,mul_inv_cancel₀ hu.ne',one_mul,inv_div]
  have ha : (x/y)*actual C b y x = x * error b (Real.exp y) (points x) primeRate / C := by
    rw [actual]
    field_simp
  rw [mul_sub,hv,ha,abs_le] at ht
  rw [normProduct,W,abs_le] at hw
  rw [abs_le]
  cases b <;>
    simp only [gap,canonical,LinearProfile.gapF,LinearProfile.gapf,error,
      Bool.false_eq_true,ite_false,ite_true,mul_sub,sub_div] at ht <;>
    constructor <;> linarith only [ht.1,ht.2,hw.1,hw.2]

theorem limit (hc : 0 < C) (hC : Normalized C) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ (b : Bool) (y : ℝ), x ≤ y → x/y ≤ domain b →
      |x * total b (Real.exp y) (points x) primeRate / C - profile b (y/x)| ≤ ε := by
  have hd : 0 < ε/28 := by positivity
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (convergence hc hC hd)
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop Y,
    (Metric.tendsto_nhds.mp hC) _ hd] with x hx hv hw
  intro b y hy hr
  rw [Real.dist_eq] at hw
  exact (discrepancy_bound hx (hx.trans_le hy) hr hd hw.le
    (hY _ (hv.trans hy) b x hx hr)).trans_eq (by ring)

end K3.Pair.Limit
end

/-! Mertens' product with the same strict endpoint as the Rosser weights. -/
noncomputable section
open Filter Finset
open scoped Topology
namespace K3.Pair.Limit

def full (n : ℕ) := ∏ p ∈ n.primesLE, (1 - (p:ℝ)⁻¹)

theorem full_identity {n : ℕ} (hn : 2 ≤ n) :
    2*full n*kappa (primorialOdd n) = 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h : Nat.primesLE 2 = {2} := by decide
    norm_num [full,h,kappa,primorialOdd]
  | succ n hn ih =>
    rw [primorial_next _ hn, full,Nat.primesLE_succ]
    by_cases hp : (n+1).Prime
    · have ht : n+1 ∉ n.primesLE := by simp [Nat.mem_primesLE]
      rw [ite_eq_left hp,ite_eq_left hp,prod_insert ht,kappa_mul (new_coprime n hp),kappa_prime hp]
      have he : (1-((↑(n+1:ℕ):ℝ))⁻¹) * ((↑(n+1:ℕ):ℝ)/((↑(n+1:ℕ):ℝ)-1)) = 1 := by
        have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
        rw [Nat.cast_succ,add_sub_cancel_right]
        field_simp
        ring
      unfold full at ih
      rw [← mul_assoc, mul_assoc (2:ℝ)]
      linear_combination
        ((1-(↑(n+1:ℕ):ℝ)⁻¹) * ((↑(n+1:ℕ):ℝ)/((↑(n+1:ℕ):ℝ)-1))) * ih + he
    · rw [ite_eq_right hp,ite_eq_right hp,mul_one]
      exact ih

theorem index_top : Tendsto index atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (n:ℝ))] with x hx
  have h := Nat.lt_ceil.mpr hx
  unfold index
  omega

theorem log_ratio : Tendsto (fun x : ℝ => x/Real.log (index x)) atTop (𝓝 1) := by
  have ht : Tendsto (fun x : ℝ => Real.log (index x)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp index_top)
  have h1 := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop ht
  have h2 := h1.const_add 1
  rw [add_zero] at h2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
  · filter_upwards [ht.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with x hx h
    exact (one_le_div hx).mpr (index_log h).1.le
  · filter_upwards [ht.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with x hx h
    rw [div_le_iff₀ hx,add_mul,one_mul,div_mul_cancel₀ _ hx.ne']
    exact (index_log h).2

theorem full_limit : Tendsto (fun x => x * full (index x)) atTop (𝓝 eulerFactor) := by
  have h := AnalyticNumberTheory.PrimeDistribution.mertens_third_theorem_tendsto.comp
    (tendsto_natCast_atTop_atTop.comp index_top)
  simp only [Function.comp_def,Nat.floor_natCast] at h
  have ht := log_ratio.mul h
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [index_top.eventually (eventually_gt_atTop 1)] with x hx
  have h : 0 < Real.log (index x) := Real.log_pos (by exact_mod_cast hx)
  rw [← mul_assoc,div_mul_cancel₀ _ h.ne']
  rfl

end K3.Pair.Limit
end

/-! The prime product and logarithmic parameters in the two applications.
The lower inequality starts at s = 2. -/
noncomputable section
open Filter Finset K3.Rosser
open scoped Topology
namespace K3.Pair.Limit

theorem points_eq (x : ℝ) : points x = primes 1 (index x) := by
  ext p
  rw [points,mem_erase,Nat.mem_primesLE,full_mem]
  constructor
  · rintro ⟨h,h1,h2⟩
    have := h2.two_le
    exact ⟨⟨by omega,h1⟩,h2⟩
  · rintro ⟨⟨h,h1⟩,h2⟩
    exact ⟨h.ne',h1,h2⟩

theorem W_product {x : ℝ} (hx : 2 ≤ index x) :
    W x = full (index x) * (2*basePart 2 (index x)) := by
  rw [W,points_eq,← V_small hx]
  change V 1 (index x) = _
  have h := full_identity hx
  linear_combination -V 1 (index x)*h

theorem normalized : Normalized twinBase := by
  have hh := ((base_limit (show 2 ≤ 2 from le_rfl)).comp index_top).const_mul 2
  have ht := (full_limit.mul hh).div_const twinBase
  rw [show 2*(∏' p, K3.baseline 2 p) = twinBase from rfl, mul_div_cancel_right₀ _ twin_pos.ne'] at ht
  apply ht.congr'
  filter_upwards [index_top.eventually (eventually_ge_atTop 2)] with x hx
  simp only [Function.comp_apply,normProduct,W_product hx]
  ring

theorem main_sum {u : ℝ} {N : ℕ}
    (hN : 0 < N) :
    points (u*logn N) = factors N 1 u := by
  rw [points_eq,factors,cut,index,logn,mul_comm,← Real.rpow_def_of_pos (by positivity : (0:ℝ)<N)]

theorem profile_decreasing {s t : ℝ} (hs : 1 ≤ s) (h : s ≤ t) :
    profile true t ≤ profile true s := by
  rw [profile_eq _ hs,profile_eq _ (hs.trans h)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact AnalyticNumberTheory.SieveMethods.strictAntiOn_linearSieveUpper.antitoneOn hs (hs.trans h) h

end K3.Pair.Limit

namespace K3.Pair
open Limit

theorem ordinary_sieve : Main canonical := by
  intro u s t ε hu hs _ he
  have hx : Tendsto (fun N => u*logn N) atTop atTop := logn_top.const_mul_atTop hu
  filter_upwards [hx.eventually (limit twin_pos normalized he),hx.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with N hN hn hn'
  intro D hD _
  let x := u*logn N
  let y := Real.log D
  have hD' := (power_pos hn' _).trans_le hD
  have h1 : s*x ≤ y := by
    have hv := Real.log_le_log (power_pos hn' _) hD
    unfold power at hv
    rw [Real.log_rpow (by positivity)] at hv
    unfold x logn y
    linarith only [hv]
  have h2 : x ≤ y := (le_mul_of_one_le_left hn.le hs.le).trans h1
  have hy : 0 < y := hn.trans_le h2
  have h3 : s ≤ y/x := (le_div_iff₀ hn).mpr h1
  have hh (b : Bool) (hb : x/y ≤ domain b) :
      |x * total b D (factors N 1 u) primeRate / twinBase - profile b (y/x)| ≤ ε := by
    have hz := hN b y h2 hb
    rw [main_sum hn',Real.exp_log hD'] at hz
    exact hz
  constructor
  · intro h
    have h4 : x/y ≤ domain false := (div_le_iff₀ hy).mpr (by
      change x ≤ 1/2*y
      linarith only [mul_le_mul_of_nonneg_right h hn.le,h1])
    apply (le_div_iff₀ twin_pos).mp
    have hv : canonical.f s ≤ profile false (y/x) := profile_increasing h3
    change canonical.f s - ε ≤ x * _ / _
    linarith only [hv,(abs_le.mp (hh false h4)).1]
  · have h4 : x/y ≤ domain true := (div_le_one hy).mpr h2
    apply (div_le_iff₀ twin_pos).mp
    change x * _ / _ ≤ profile true s + ε
    linarith only [profile_decreasing hs.le h3,(abs_le.mp (hh true h4)).2]

end K3.Pair
end
