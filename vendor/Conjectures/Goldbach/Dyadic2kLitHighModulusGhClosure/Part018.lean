import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part017


/- Source module R5Expansion

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r5_expand_block (k M N R q d e : ℕ) (hq : Odd q) (hd : Odd d) (he : 0 < e)
    (hc : (q*d).Coprime e) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    let H := (2:ℕ)^k
    let F := r5Pairs H N R q d e A ell
    r5SmoothBlock H M N R q d e A ell - r5Integral * M *
      ((r4ZeroPair (q*d) e (Ioc N (2*N)) (r4ZeroU H R ell (fun n => (A n:ℂ)) q d e)).re /
        ((q:ℝ)*d)) =
    (F (r5GoodJJ H M (q*d))).re + (F (r5BadJJ H M (q*d))).re +
      2 * (F (fun x _ => r5Mixed H M (q*d) x)).re +
      (F (fun _ _ => (r5PPerr M (q*d):ℂ))).re := by
  let H := (2:ℕ)^k
  let F := r5Pairs H N R q d e A ell
  let G := r5Mixed H M (q*d)
  have hEq : F (r5Gram H M (q*d)) - F (r5Mean M (q*d)) =
      F (r5GoodJJ H M (q*d)) + F (r5BadJJ H M (q*d)) +
      F (fun x _ => G x) + star (F (fun x _ => G x)) +
      F (fun _ _ => (r5PPerr M (q*d):ℂ)) := by
    dsimp only [F,G]
    rw [r5_pairs_sub,← r5_pairs_adj]
    simp only [r5_identity (Nat.mul_pos hq.pos hd.pos),r5_pairs_add]
  unfold F at hEq
  rw [← r5_gram k M N R q d e hq hd he A ell,← r5_mean H M N R q d e hc] at hEq
  have ha := congrArg Complex.re hEq
  rw [← Complex.ofReal_natCast M,← Complex.ofReal_natCast q,← Complex.ofReal_natCast d,
    ← Complex.ofReal_mul,← Complex.ofReal_mul] at ha
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.add_re,Complex.star_def,
    Complex.conj_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.div_ofReal_re] at ha
  dsimp only [G,H] at ha
  dsimp only [F,G]
  linarith only [ha]

theorem r5_expansion (k M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    let H := (2:ℕ)^k
    r5Remainder H M N Q D R A ell =
      r5GoodCost H M N Q D R A ell + r5BadCost H M N Q D R A ell +
      2 * r5MixedCost H M N Q D R A ell + r5PPcost H M N Q D R A ell := by
  simp only [r5Remainder,r5Smooth,r5GoodCost,r5BadCost,r5MixedCost,r5PPcost,
    r4ZeroMain,r5Sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun q hq => sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
  exact r5_expand_block k M N R q d e (mem_filter.mp hq).2.1
    (mem_filter.mp (mem_filter.mp hd).1).2.1 (r4_aux_pos (mem_filter.mp he).1)
    (mem_filter.mp he).2 A ell

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5Combine

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r5_bound_of_four (hj : R5Bound r5GoodCost) (hb : R5Bound r5BadCost)
    (hm : R5Bound r5MixedCost) (hp : R5Bound r5PPcost) : R5Bound r5Remainder := by
  intro J P a
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [hj J P (a+1),hb J P (a+1),hm J P (a+1),hp J P (a+1),
    hlog.eventually_ge_atTop 5] with k h₁ h₂ h₃ h₄ hl
  dsimp only
  intro M N B A hw Q D R hs ell he
  have hl' : 5 ≤ Real.log ((2^k:ℕ):ℝ) := hl
  have ht' := r5_pay M N Q D a hl' (by linarith)
  rw [r5_expansion]
  linarith only [h₁ M N B A hw Q D R hs ell he,h₂ M N B A hw Q D R hs ell he,
    h₃ M N B A hw Q D R hs ell he,h₄ M N B A hw Q D R hs ell he,ht']

theorem frozen_of_four (hj : R5Bound r5GoodCost) (hb : R5Bound r5BadCost)
    (hm : R5Bound r5MixedCost) (hp : R5Bound r5PPcost) : Frozen :=
  frozen_of_smoothed_remainder (r5_bound_of_four hj hb hm hp)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5PPSample

-/
section
open MeasureTheory Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r5_monotone_sample {f : ℝ → ℝ} (hf : Monotone f)
    (hu : ∀ x, f x ∈ Set.Icc 0 1) (n : ℕ) :
    (∑ i ∈ range n, f ↑(i+1)) - (∫ x in (0:ℝ)..n, f x) ∈ Set.Icc 0 1 := by
  have h := hf.monotoneOn (s := Set.Icc (0:ℝ) (0+n))
  have h₁ := h.sum_le_integral
  have h₂ := h.integral_le_sum
  simp only [zero_add] at h₁ h₂
  have h₃ := (sum_range_succ' (fun i : ℕ => f i) n).symm.trans
    (sum_range_succ (fun i : ℕ => f i) n)
  simp only [Nat.cast_zero] at h₃
  exact ⟨sub_nonneg.mpr h₂,by linarith [(hu 0).1,(hu n).2]⟩

theorem r5_sample {g : ℝ → ℝ} (hg : Monotone g) (hc : Continuous g) (n : ℕ) :
    |(∑ i ∈ range n, r5DispersionTest (g ↑(i+1))) -
      (∫ x in (0:ℝ)..n, r5DispersionTest (g x))| ≤ 1 := by
  let f₁ (x : ℝ) := Real.smoothTransition (2*g x - 1)
  let f₂ (x : ℝ) := 1 - Real.smoothTransition (5 - 2*g x)
  have hm₁ : Monotone f₁ := fun _ _ h =>
    Real.smoothTransition.monotone (by linarith [hg h])
  have hm₂ : Monotone f₂ := fun _ _ h =>
    sub_le_sub_left (Real.smoothTransition.monotone (by linarith [hg h])) _
  have hu₁ : ∀ x, f₁ x ∈ Set.Icc 0 1 := fun _ =>
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have hu₂ : ∀ x, f₂ x ∈ Set.Icc 0 1 := fun _ =>
    ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  have hc₁ : Continuous f₁ := Real.smoothTransition.continuous.comp (by fun_prop)
  have hc₂ : Continuous f₂ := continuous_const.sub
    (Real.smoothTransition.continuous.comp (by fun_prop))
  have he (x : ℝ) : r5DispersionTest (g x) = f₁ x - f₂ x := by
    unfold r5DispersionTest f₁ f₂
    by_cases h : 1 ≤ g x
    · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2*g x-1)]
      ring
    · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 5-2*g x)]
      ring
  simp_rw [he]
  rw [sum_sub_distrib,intervalIntegral.integral_sub (hc₁.intervalIntegrable _ _)
    (hc₂.intervalIntegrable _ _)]
  obtain ⟨h₁,h₂⟩ := r5_monotone_sample hm₁ hu₁ n
  obtain ⟨h₃,h₄⟩ := r5_monotone_sample hm₂ hu₂ n
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem r5_test_lattice {M d a : ℕ} (hM : 0 < M) (ha : 0 < a) (had : a ≤ d) :
    |(∑ i ∈ range (3*M+1), r5Weight M (i*d + a)) -
      (M:ℝ)*r5Integral/d| ≤ 1 := by
  let g (x : ℝ) := (x + ((a:ℝ)/d - 1)) / ((M:ℝ)/d)
  have hd : 0 < d := ha.trans_le had
  have hg : Monotone g := fun _ _ h =>
    div_le_div_of_nonneg_right (add_le_add_left h _) (by positivity)
  have hc : Continuous g := by unfold g; fun_prop
  have hs : ∀ x : ℝ, x ∉ Set.Ioc 0 ((3*M+1:ℕ):ℝ) → r5DispersionTest (g x) = 0 := by
    intro x hx
    by_contra! hn
    obtain ⟨h₁,h₂⟩ := r5DispersionTest_support hn
    have hp : 0 < (M:ℝ)/d := by positivity
    have h₃ := (le_div_iff₀ hp).mp h₁
    have h₄ := (div_le_iff₀ hp).mp h₂
    have h₅ := (div_le_one (by positivity : 0 < (d:ℝ))).mpr (show (a:ℝ) ≤ d by exact_mod_cast had)
    have h₆ : (M:ℝ)/d ≤ (M:ℝ) :=
      div_le_self (by positivity) (by exact_mod_cast hd)
    have h₇ : 0 < (a:ℝ)/d := by positivity
    apply hx
    constructor
    · linarith
    · push_cast
      linarith
  have hi : (∫ x in (0:ℝ)..((3*M+1:ℕ):ℝ), r5DispersionTest (g x)) = (M:ℝ)*r5Integral/d := by
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg _),setIntegral_eq_integral_of_forall_compl_eq_zero hs]
    unfold g
    rw [integral_add_right_eq_self (fun x : ℝ => r5DispersionTest (x / ((M:ℝ)/d))),
      Measure.integral_comp_div,abs_of_pos (by positivity),smul_eq_mul,r5Integral]
    ring
  have he (i : ℕ) : r5Weight M (i*d+a) = r5DispersionTest (g ↑(i+1)) := by
    unfold r5Weight g
    congr 1
    push_cast
    field_simp
    <;> ring
  simp_rw [he,← hi]
  exact r5_sample hg hc _

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5PPProgression

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r5_weight_support {M m : ℕ} (hM : 0 < M) (hne : r5Weight M m ≠ 0) :
    m ∈ r5MS M := by
  obtain ⟨h₁,h₂⟩ := r5DispersionTest_support hne
  have hp : (0:ℝ) < M := by positivity
  have ha : (0:ℝ) < m := by linarith [(le_div_iff₀ hp).mp h₁]
  have hb : (m:ℝ) ≤ 3*M := by linarith [(div_le_iff₀ hp).mp h₂]
  exact mem_Ioc.mpr ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩

theorem r5_lattice_nat {M d a : ℕ} (hM : 0 < M) (ha : 0 < a) (had : a ≤ d) :
    (∑ i ∈ range (3*M+1), r5Weight M (i*d + a)) =
    (∑ m ∈ r5MS M, if m % d = a % d then r5Weight M m else 0) := by
  have hd := ha.trans_le had
  rw [← sum_filter]
  refine sum_bij_ne_zero (fun i _ _ => i*d+a) ?_ ?_ ?_ ?_
  · intro i hi hne
    exact mem_filter.mpr ⟨r5_weight_support hM hne,by simp [Nat.add_mod]⟩
  · intro i hi hi₀ j hj hj₀ he
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_right_cancel he)
  · intro m hm hne
    obtain ⟨hm,he⟩ := mem_filter.mp hm
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hm
    have h : ∃ i, i*d+a = m := by
      rcases had.eq_or_lt with h|h
      · subst a
        rw [Nat.mod_self] at he
        obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero he
        cases k with
        | zero => simp at h₁
        | succ j => exact ⟨j,by ring⟩
      · rw [Nat.mod_eq_of_lt h] at he
        exact ⟨m/d,by rw [Nat.mul_comm,← he,Nat.div_add_mod]⟩
    obtain ⟨i,hi⟩ := h
    have hle := Nat.le_mul_of_pos_right i hd
    exact ⟨i,mem_range.mpr (by omega),by rw [hi]; exact hne,hi⟩
  · intros; rfl

theorem r5_ap_count {M d : ℕ} (hM : 0 < M) (hd : 0 < d) (a : ℕ) :
    |(∑ m ∈ r5MS M, if m % d = a % d then r5Weight M m else 0) -
      (M:ℝ)*r5Integral/d| ≤ 1 := by
  obtain ⟨b,hb,hle,he⟩ : ∃ b : ℕ, 0 < b ∧ b ≤ d ∧ b % d = a % d := by
    have hm := Nat.mod_lt a hd
    by_cases h : a % d = 0
    · exact ⟨d,hd,le_rfl,by simp [h]⟩
    · exact ⟨a % d,Nat.pos_of_ne_zero h,hm.le,Nat.mod_eq_of_lt hm⟩
  rw [← he,← r5_lattice_nat hM hb hle]
  exact r5_test_lattice hM hb hle

theorem r5_mult_count {M d : ℕ} (hM : 0 < M) (hd : 0 < d) :
    |(∑ m ∈ r5MS M, if d ∣ m then r5Weight M m else 0) -
      (M:ℝ)*r5Integral/d| ≤ 1 := by
  have h := r5_ap_count hM hd 0
  rw [Nat.zero_mod] at h
  refine le_trans (le_of_eq ?_) h
  congr 2
  refine sum_congr rfl fun m _ => ?_
  split_ifs <;> simp_all [Nat.dvd_iff_mod_eq_zero]

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5PP

-/
section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r5_pp_density {l : ℕ} (hl : 0 < l) (X : ℝ) :
    (∑ d ∈ l.divisors, (μ d:ℝ) * (X/d)) = X*l.totient/l := by
  have h : (∑ d ∈ l.divisorsAntidiagonal, (μ d.1:ℝ) * (d.2:ℝ)) = (l.totient:ℝ) :=
    (sum_eq_iff_sum_mul_moebius_eq (f := fun n => (n.totient:ℝ)) (g := fun n => (n:ℝ))).mp
      (fun n _ => by exact_mod_cast Nat.sum_totient n) l hl
  rw [Nat.sum_divisorsAntidiagonal (fun d i => (μ d:ℝ) * (i:ℝ))] at h
  rw [← h,mul_sum,sum_div]
  refine sum_congr rfl fun d hd => ?_
  have hd₀ := Nat.pos_of_mem_divisors hd
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) (by positivity : (d:ℝ) ≠ 0)]
  field_simp

theorem r5_pp_inversion {l : ℕ} (hl : 0 < l) (I : Finset ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ I, if m.Coprime l then f m else 0) =
    (∑ d ∈ l.divisors, (μ d:ℝ) * ∑ m ∈ I, if d ∣ m then f m else 0) := by
  simp_rw [mul_sum]
  rw [sum_comm (s := l.divisors)]
  refine sum_congr rfl fun m _ => ?_
  have hg : m.gcd l ≠ 0 := (Nat.gcd_pos_of_pos_right _ hl).ne'
  have hd : l.divisors.filter (fun d => d ∣ m) = (m.gcd l).divisors := by
    ext d
    simp [Nat.mem_divisors,hl.ne',hg,Nat.dvd_gcd_iff,and_comm]
  have h := congrArg (fun f : ArithmeticFunction ℤ => f (m.gcd l)) moebius_mul_coe_zeta
  change ((μ * ArithmeticFunction.zeta : ArithmeticFunction ℤ) (m.gcd l)) =
    (1 : ArithmeticFunction ℤ) (m.gcd l) at h
  rw [coe_mul_zeta_apply,ArithmeticFunction.one_apply] at h
  have hm : (∑ d ∈ (m.gcd l).divisors, (μ d:ℝ)) = if m.Coprime l then 1 else 0 := by
    exact_mod_cast h
  simp only [mul_ite,mul_zero,← sum_filter,hd,← sum_mul,hm,ite_mul,one_mul,zero_mul]

theorem r5_pp_count {M l : ℕ} (hM : 0 < M) (hl : 0 < l) :
    |(∑ m ∈ r5MS M, if m.Coprime l then r5Weight M m else 0) -
      (M:ℝ)*r5Integral*l.totient/l| ≤ (l.divisors.card:ℝ) := by
  rw [r5_pp_inversion hl,← r5_pp_density hl,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _ ∈ l.divisors, (1:ℝ)) ?_ (by simp)
  refine sum_le_sum fun d hd => ?_
  rw [← mul_sub,abs_mul]
  exact mul_le_one₀ (by exact_mod_cast abs_moebius_le_one (n := d))
    (abs_nonneg _) (r5_mult_count hM (Nat.pos_of_mem_divisors hd))

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5PPMass

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r5PPFiber (H N R q d e u : ℕ) :=
  (r4ZeroCoords H N R q d e).filter (fun x => x.1 % e = u)

theorem r5_pairs_fibers {e : ℕ} (he : 0 < e) (H N R q d : ℕ) (A : ℕ → ℝ)
    (ell : ℕ → ℕ → ℂ) (F : ℕ × ℕ → ℕ × ℕ → ℂ) :
    r5Pairs H N R q d e A ell F =
    ∑ u ∈ range e, ∑ x ∈ r5PPFiber H N R q d e u, ∑ y ∈ r5PPFiber H N R q d e u,
      r4ZeroTerm ell (fun n => (A n:ℂ)) d x *
      star (r4ZeroTerm ell (fun n => (A n:ℂ)) d y) * F x y := by
  have h : ∀ x ∈ r4ZeroCoords H N R q d e, x.1 % e ∈ range e :=
    fun x _ => mem_range.mpr (Nat.mod_lt _ he)
  rw [r5Pairs,← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun u _ => sum_congr rfl fun x hx => ?_
  rw [r5PPFiber,sum_filter]
  simp only [(mem_filter.mp hx).2,eq_comm (a := u)]

theorem r5_pp_fiber_mass (H N R q d e u : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    (∑ x ∈ r5PPFiber H N R q d e u, ‖r4ZeroTerm ell (fun n => (A n:ℂ)) d x‖) ≤
      r5RowMass N A e u * (∑ r ∈ r4Rs H R, ‖ell d r / (r:ℂ)‖) := by
  let V := ((Ioc N (2*N)).filter fun n => n % e=u) ×ˢ r4Rs H R
  have hs : r5PPFiber H N R q d e u ⊆ V := by
    intro x hx
    obtain ⟨hx,hu⟩ := mem_filter.mp hx
    obtain ⟨hn,hr⟩ := mem_product.mp (mem_filter.mp hx).1
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hn,hu⟩,hr⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => norm_nonneg _)).trans_eq ?_
  rw [r5RowMass,← sum_filter,sum_mul]
  simp only [V,sum_product,r4ZeroTerm,mul_div_assoc,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_sum]

theorem r5_pairs_le {e : ℕ} (he : 0 < e) (H N R q d : ℕ) (A : ℕ → ℝ)
    (ell : ℕ → ℕ → ℂ) (F : ℕ × ℕ → ℕ × ℕ → ℂ)
    {C : ℝ} (hC : 0 ≤ C) (hF : ∀ x ∈ r4ZeroCoords H N R q d e,
      ∀ y ∈ r4ZeroCoords H N R q d e, ‖F x y‖ ≤ C) :
    ‖r5Pairs H N R q d e A ell F‖ ≤
      C * (∑ r ∈ r4Rs H R, ‖ell d r / (r:ℂ)‖)^2 *
        (∑ u ∈ range e, r5RowMass N A e u ^ 2) := by
  rw [r5_pairs_fibers he,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun u _ => ?_)
  let V := r5PPFiber H N R q d e u
  let W := r4ZeroTerm ell (fun n => (A n:ℂ)) d
  refine le_trans (b := (∑ x ∈ V, ‖W x‖)^2*C) ?_ ?_
  · rw [sq,sum_mul_sum,sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun x hx => ?_)
    rw [sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun y hy => ?_)
    simp only [norm_mul,norm_star]
    exact mul_le_mul_of_nonneg_left (hF x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
      (by positivity)
  · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _)
      (r5_pp_fiber_mass H N R q d e u A ell) 2) hC).trans_eq ?_
    ring

theorem r5_lambda_l1_sq {J D R H d : ℕ} {ell : ℕ → ℕ → ℂ} (hℓ : R4Lambda J D R H ell)
    (hr : 0 < R) (hrH : 2*R ≤ H) (hd : d ∈ r4Ds H D) (hl : 2 ≤ Real.log H) :
    (∑ r ∈ r4Rs H R, ‖ell d r / (r:ℂ)‖)^2 ≤
      (Real.log H)^(2+2*r4ZeroLoss J)*(d.divisors.card:ℝ)^(2*J) := by
  have hc : (r4Rs H R).card ≤ 2*R := by
    simpa only [Nat.card_Ioc,Nat.sub_zero] using card_le_card (r4_zero_r_sub H R)
  have h := sum_mul_sq_le_sq_mul_sq (r4Rs H R) (fun _ => (1:ℝ)) (fun r => ‖ell d r / (r:ℂ)‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  have hl₀ := Real.log_natCast_nonneg H
  refine h.trans ((mul_le_mul (by exact_mod_cast hc : ((r4Rs H R).card:ℝ) ≤ 2*R)
    (r4_lambda_mass hℓ hr hrH hd) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_)
  calc
    _ = 4 * (1+Real.log H)^r4ZeroLoss J * (d.divisors.card:ℝ)^(2*J) := by field_simp; ring
    _ ≤ _ := by
      rw [pow_add (Real.log H),pow_mul (Real.log H)]
      have h₁ : 1+Real.log H ≤ (Real.log H)^2 := by nlinarith
      have h₂ : 4 ≤ (Real.log H)^2 := by nlinarith
      gcongr

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5PPMoment

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r5_pp_mod {H Q D : ℕ} (J : ℕ) (hq : 0 < Q) (hd : 0 < D)
    (hH : 4*(Q*D) ≤ H) (hl : 2 ≤ Real.log H) :
    (∑ q ∈ r4Band Q, ∑ d ∈ r4Ds H D,
      ((q*d).divisors.card:ℝ)^(2*J+3) / ((Q:ℝ)*D)^2) ≤
    (Real.log H)^(1+r4EnergyPow (J+2))/((Q:ℝ)*D) := by
  let T := r4Band Q ×ˢ r4Ds H D
  let Y := Q*D
  have hy : 0 < Y := Nat.mul_pos hq hd
  have hm : ∀ p ∈ T, p.1*p.2 ∈ Ioc 0 (2*(2*Y)) := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (mem_filter.mp ha).1
    obtain ⟨h₃,h₄⟩ := mem_Ico.mp (mem_filter.mp (mem_filter.mp hb).1).1
    exact mem_Ioc.mpr ⟨hy.trans_le (Nat.mul_le_mul h₁ h₃),
      (Nat.mul_le_mul h₂.le h₄.le).trans_eq (by unfold Y; ring)⟩
  have hL : 1 ≤ Real.log H := by linarith
  have ht := r4_L2 (j := J+2) (X := 2*Y) (H := H) (by positivity)
    (by unfold Y; omega) (Subset.refl _) hl (fun b => (b.divisors.card:ℝ)^(J+2))
    (fun _ _ => pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) hL) _)
    (fun _ _ => by positivity)
  have h (b : ℕ) (hb : b ∈ Ioc 0 (2*(2*Y))) :
      (∑ p ∈ T.filter (fun p => p.1*p.2 = b), ((p.1*p.2).divisors.card:ℝ)^(2*J+3)) ≤
        ((b.divisors.card:ℝ)^(J+2))^2 := by
    let V := T.filter (fun p => p.1*p.2 = b)
    have he : (∑ p ∈ V, ((p.1*p.2).divisors.card:ℝ)^(2*J+3)) =
        ∑ _ ∈ V, (b.divisors.card:ℝ)^(2*J+3) :=
      sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
    have hc : (V.card:ℝ) ≤ (b.divisors.card:ℝ) :=
      by exact_mod_cast r5_mod_fiber_card T (mem_Ioc.mp hb).1
    rw [he,sum_const,nsmul_eq_mul,← pow_mul,show (J+2)*2 = 2*J+3+1 by omega,pow_succ _ (2*J+3)]
    exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (mul_comm _ _)
  rw [← sum_product',← sum_div,← sum_fiberwise_of_maps_to hm]
  refine (div_le_div_of_nonneg_right ((sum_le_sum h).trans ht) (sq_nonneg _)).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,show (Q:ℝ)*D = (Y:ℝ) by unfold Y; norm_cast]
  have hl₀ := Real.log_natCast_nonneg H
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)) (by positivity)) (sq_nonneg _)).trans_eq ?_
  rw [pow_add (Real.log H),pow_one]
  field_simp

theorem r5_pp_recip {Y q d : ℕ} (J : ℕ) (hy : 0 < Y) (hqd : Y ≤ q*d) :
    ((q*d).divisors.card:ℝ) / ((q*d).totient:ℝ)^2 * (d.divisors.card:ℝ)^(2*J) ≤
      ((q*d).divisors.card:ℝ)^(2*J+3) / (Y:ℝ)^2 := by
  have hpos := hy.trans_le hqd
  have hd : (d.divisors.card:ℝ) ≤ ((q*d).divisors.card:ℝ) :=
    by exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hpos.ne' (dvd_mul_left _ _))
  have hφ : ((q*d).totient:ℝ)⁻¹ ≤ ((q*d).divisors.card:ℝ) / (Y:ℝ) :=
    (reciprocal_totient_le_divisor_card_div hpos).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hqd))
  rw [div_eq_mul_inv,← inv_pow]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hφ 2) (by positivity))
    (pow_le_pow_left₀ (by positivity) hd _) (by positivity) (by positivity)).trans_eq ?_
  rw [pow_add _ (2*J) 3]
  ring

theorem r5_pp_err {M l : ℕ} (hM : 0 < M) (hl : 0 < l) :
    ‖(r5PPerr M l:ℂ)‖ ≤ (l.divisors.card:ℝ) / (l.totient:ℝ)^2 := by
  rw [Complex.norm_real,Real.norm_eq_abs,r5PPerr,abs_div,abs_of_nonneg (sq_nonneg (l.totient:ℝ))]
  exact div_le_div_of_nonneg_right (r5_pp_count hM hl) (sq_nonneg _)

theorem r5_pp_point {J H M N Q D R q d e : ℕ} {A : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}
    (hℓ : R4Lambda J D R H ell) (hr : 0 < R) (hrH : 2*R ≤ H)
    (hl : 2 ≤ Real.log H) (hM : 0 < M) (hY : 0 < Q*D)
    (hq : q ∈ r4Band Q) (hd : d ∈ r4Ds H D) (he : e ∈ r4Aux H N) :
    (r5Pairs H N R q d e A ell (fun _ _ => (r5PPerr M (q*d):ℂ))).re ≤
      ((q*d).divisors.card:ℝ)^(2*J+3) / ((Q:ℝ)*D)^2 *
        ((Real.log H)^(2+2*r4ZeroLoss J)*(∑ u ∈ range e, r5RowMass N A e u ^ 2)) := by
  have hqd := Nat.mul_le_mul (mem_Ico.mp (mem_filter.mp hq).1).1
    (mem_Ico.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
  refine (Complex.re_le_norm _).trans ((r5_pairs_le (r4_aux_pos he) _ _ _ _ _ _ _
    (fun _ _ => (r5PPerr M (q*d):ℂ)) (by positivity)
    (fun _ _ _ _ => r5_pp_err hM (hY.trans_le hqd))).trans ?_)
  have hL := Real.log_natCast_nonneg H
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (r5_lambda_l1_sq hℓ hr hrH hd hl) (by positivity))
    (sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
  have hu := r5_pp_recip J hY hqd
  rw [Nat.cast_mul] at hu
  rw [mul_left_comm _ ((Real.log H)^(2+2*r4ZeroLoss J)),mul_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu
    (sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)).trans_eq ?_
  ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5PPBound

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r5PPPow (J : ℕ) := (1+r4EnergyPow (J+2)) + (2+2*r4ZeroLoss J) + 530

theorem r5_pp_total {J H P M N Q D R : ℕ} {B A : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}
    (hp : R4Physical H P M N B A) (hs : R4Scale H (r4X H N) Q D R)
    (hℓ : R4Lambda J D R H ell) (hH : 0 < H) (hl : 2 ≤ Real.log H)
    (hrH : 2*R ≤ H) (hEN : 2*r4ZeroE H N ≤ N) (hqd : 4*(Q*D) ≤ H) :
    r5PPcost H M N Q D R A ell ≤ (N:ℝ)^2/((Q:ℝ)*D)*(Real.log H)^r5PPPow J := by
  let f (q d : ℕ) := ((q*d).divisors.card:ℝ)^(2*J+3) / ((Q:ℝ)*D)^2
  let g (e : ℕ) := ∑ u ∈ range e, r5RowMass N A e u ^ 2
  let c := (Real.log H)^(2+2*r4ZeroLoss J)
  have hM : 0 < M := by have := hp.short; have := hp.order; omega
  have hY := Nat.mul_pos hs.qpos hs.dpos
  have h₀ := Real.log_natCast_nonneg H
  have hc : 0 ≤ c := by unfold c; positivity
  have hf (q d : ℕ) : 0 ≤ f q d := by unfold f; positivity
  have hg (e : ℕ) : 0 ≤ g e := sum_nonneg (fun _ _ => sq_nonneg _)
  refine le_trans (b := (∑ q ∈ r4Band Q, ∑ d ∈ r4Ds H D, f q d) *
    (c * ∑ e ∈ r4Aux H N, g e)) ?_ ?_
  · rw [r5PPcost,r5Sum,sum_mul]
    refine sum_le_sum fun q hq => ?_
    rw [sum_mul]
    refine sum_le_sum fun d hd => ?_
    rw [mul_sum (a := c),mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun e => f q d * (c * g e))
      (filter_subset (fun e => (q*d).Coprime e) (r4Aux H N))
      (fun e _ _ => mul_nonneg (hf q d) (mul_nonneg hc (hg e))))
    exact sum_le_sum fun e he => r5_pp_point hℓ hs.rpos hrH hl hM hY hq hd (mem_filter.mp he).1
  · refine (mul_le_mul (r5_pp_mod J hs.qpos hs.dpos hqd hl)
      (mul_le_mul_of_nonneg_left (r5_aux_row_energy hp hH hl hEN) hc)
      (mul_nonneg hc (sum_nonneg fun _ _ => hg _)) (by positivity)).trans_eq ?_
    unfold c r5PPPow
    rw [pow_add (Real.log H) ((1+r4EnergyPow (J+2))+(2+2*r4ZeroLoss J)) 530,
      pow_add (Real.log H) (1+r4EnergyPow (J+2)) (2+2*r4ZeroLoss J)]
    ring

theorem r5_pp_bound : R5Bound r5PPcost := by
  intro J P a
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [ht.eventually r5_energy_ranges,ht.eventually r4_zero_scales,
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 2,ht.eventually_gt_atTop 0,
    hn.eventually (abl_eventually_logPower_mul_le_rpow (r5PPPow J+a)
      (C := 1) (η := 1/1000000) (by norm_num) (by norm_num))] with k h₁ h₂ h₃ h₄ h₅
  intro H
  change 0 < H at h₄
  change 2 ≤ Real.log H at h₃
  change 1 * (Real.log H)^(r5PPPow J+a) ≤ (H:ℝ)^(1/1000000:ℝ) at h₅
  intro M N B A hp Q D R hs ell hℓ
  obtain ⟨hEN,hqd⟩ := h₁ P M N Q D R B A hp hs
  obtain ⟨hu,hrH⟩ := h₂ N Q D R (by have := hp.short; omega) hp.exponent hs
  refine (r5_pp_total hp hs hℓ h₄ h₃ hrH hEN hqd).trans ?_
  have hy : 1 ≤ ((Q*D*r4ZeroE H N:ℕ):ℝ) :=
    by exact_mod_cast Nat.mul_pos (Nat.mul_pos hs.qpos hs.dpos) (r4_zero_e_pos h₄ N)
  have hq := hs.qpos
  have hd := hs.dpos
  have hL : 0 < Real.log H := by linarith
  rw [one_mul,pow_add (Real.log H)] at h₅
  have hm : (Real.log H)^r5PPPow J * (Real.log H)^a ≤ (M:ℝ) :=
    h₅.trans ((le_mul_of_one_le_left (by positivity) hy).trans
      (hu.trans (by exact_mod_cast hp.order)))
  change _ ≤ (M:ℝ)*N^2/((Q:ℝ)*D*(Real.log H)^a)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (b := ((Real.log H)^r5PPPow J * (Real.log H)^a) * N^2) ?_
    (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
  exact le_of_eq (by field_simp)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5Three

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem frozen_of_three (hj : R5Bound r5GoodCost) (hb : R5Bound r5BadCost)
    (hm : R5Bound r5MixedCost) : Frozen :=
  frozen_of_four hj hb hm r5_pp_bound

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5Prefix

-/
section
open scoped ArithmeticFunction.Moebius
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r5Twist (n d a c H : ℕ) (h : ℤ) (q : ℕ) :=
  (if q.Coprime a then ((q : ℂ) * (d*q).totient)⁻¹ else 0) *
    ((q:ℂ)^2 * r5Inv n c (-(H:ℤ)*h) q)

theorem r5_prog {X L : ℕ} (hL : 0 < L) :
    ((Ioc 0 X).filter (fun q => L ∣ q)).image (fun q => q/L) = Ioc 0 (X/L) := by
  ext v
  constructor
  · intro hv
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    obtain ⟨hm,hd⟩ := mem_filter.mp hq
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hm
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha hd) hL,Nat.div_le_div_right hb⟩
  · intro hv
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hv
    exact mem_image.mpr ⟨L*v,mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hL ha,
      by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hL).mp hb⟩,dvd_mul_right _ _⟩,
      Nat.mul_div_cancel_left _ hL⟩

theorem r5_prog_bound {n X L H : ℕ} (hL : 0 < L) (hn : 0 < n) (hH : H.Coprime n)
    (hx : X ≤ n) (c : ℕ) (h : ℤ) :
    ‖∑ j ∈ ((Ioc 0 X).filter (fun q => L ∣ q)).image (fun q => q/L),
      (((L*j:ℕ):ℂ)^2)⁻¹ * (((L*j:ℕ):ℂ)^2 * r5Inv n c (-(H:ℤ)*h) (L*j))‖ ≤ r5Weil n h := by
  rw [r5_prog hL]
  have he : Ioc 0 (X/L) = Ico 1 (X/L+1) := by ext; simp;omega
  rw [he]
  have hs : (∑ j ∈ Ico 1 (X/L+1),
      (((L*j:ℕ):ℂ)^2)⁻¹ * (((L*j:ℕ):ℂ)^2 * r5Inv n c (-(H:ℤ)*h) (L*j))) =
      ∑ j ∈ Ico 1 (X/L+1), r5Inv n (c*L) (-(H:ℤ)*h) j := by
    refine sum_congr rfl fun j hj => ?_
    have h₀ : 0 < L*j := Nat.mul_pos hL (mem_Ico.mp hj).1
    have hu : ((L*j:ℕ):ℂ) ≠ 0 := by exact_mod_cast h₀.ne'
    rw [inv_mul_cancel_left₀ (pow_ne_zero 2 hu)]
    simp only [r5Inv,mul_assoc]
  rw [hs]
  exact r5_inv_le hn hH _ _ (by have := Nat.div_le_self X L;omega)

def r5Prefix (n d a X : ℕ) (h : ℤ) :=
  (d.totient:ℝ)⁻¹ * ((1+Real.log X)^2 * (a.divisors.card * r5Weil n h))

theorem r5_prefix {n d a X H : ℕ} (hn : 0 < n) (hH : H.Coprime n)
    (hd : 0 < d) (ha : 0 < a) (hx : X ≤ n) (c : ℕ) (h : ℤ) :
    ‖∑ q ∈ Ioc 0 X, r5Twist n d a c H h q‖ ≤ r5Prefix n d a X h := by
  let G := (Icc 1 X).filter (fun g => Squarefree g ∧ g.Coprime d)
  have hs : Ioc 0 X ⊆ Icc 1 X := fun q hq => mem_Icc.mpr (mem_Ioc.mp hq)
  unfold r5Twist
  rw [abl_sum_firstExponential_expand hd ha _ hs (fun q => (q:ℂ)^2 * r5Inv n c (-(H:ℤ)*h) q)]
  rw [norm_mul,norm_inv,Complex.norm_natCast,r5Prefix]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  have hW := r5_weil_nn n h
  calc
    _ ≤ ∑ g ∈ G, (g.totient:ℝ)⁻¹ * ∑ _ ∈ a.divisors, r5Weil n h := by
      refine sum_le_sum fun g hg => ?_
      rw [norm_mul,norm_inv,Complex.norm_natCast]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_)
      have hg₀ : 0 < g := (mem_Icc.mp (mem_filter.mp hg).1).1
      have ht₀ := Nat.pos_of_mem_divisors ht
      have hu : ‖(μ t : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := t)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans
        (r5_prog_bound (Nat.lcm_pos hg₀ ht₀) hn hH hx c h)
    _ ≤ _ := by
      rw [← sum_mul,sum_const,nsmul_eq_mul]
      have hg : G ⊆ Ioc 0 X := fun _ hp => mem_Ioc.mpr (mem_Icc.mp (mem_filter.mp hp).1)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg hg (fun _ _ _ => by positivity)).trans
        (reciprocal_totient_sum_le X)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5Abel

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r5_prefix_range {n d a X Y H : ℕ} (hn : 0 < n) (hH : H.Coprime n)
    (hd : 0 < d) (ha : 0 < a) (hx : X ≤ Y) (hy : Y ≤ n) (c : ℕ) (h : ℤ) :
    ‖∑ q ∈ range X, r5Twist n d a c H h q‖ ≤ r5Prefix n d a Y h := by
  have hW := r5_weil_nn n h
  by_cases hx₀ : X = 0
  · rw [hx₀,range_zero,sum_empty,norm_zero];unfold r5Prefix;positivity
  have he : range X = insert 0 (Ioc 0 (X-1)) := by ext; simp;omega
  have hz : r5Twist n d a c H h 0 = 0 := by simp [r5Twist]
  rw [he,sum_insert (by simp),hz,zero_add]
  have hXY : X-1 ≤ Y := by omega
  refine (r5_prefix hn hH hd ha (hXY.trans hy) c h).trans ?_
  have hl : Real.log ((X-1:ℕ):ℝ) ≤ Real.log Y := by
    by_cases he' : X-1 = 0
    · simpa [he'] using Real.log_natCast_nonneg Y
    exact Real.log_le_log (by positivity) (by exact_mod_cast hXY)
  have ht := Real.log_natCast_nonneg (X-1)
  unfold r5Prefix
  gcongr

def r5Variation (Q : ℕ) (W : ℕ → ℂ) :=
  ‖W (2*Q-1)‖ + ‖W Q‖ + ∑ i ∈ Ico Q (2*Q-1), ‖W (i+1) - W i‖

theorem r5_abel (Q : ℕ) (hq : 0 < Q) (W F : ℕ → ℂ) (B : ℝ) (_hB : 0 ≤ B)
    (hf : ∀ j ≤ 2*Q, ‖∑ q ∈ range j, F q‖ ≤ B) :
    ‖∑ q ∈ Ico Q (2*Q), W q * F q‖ ≤ r5Variation Q W * B := by
  have he := sum_Ico_by_parts W F (show Q < 2*Q by omega)
  simp only [smul_eq_mul] at he
  rw [he,r5Variation,add_mul,add_mul,sum_mul]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
    ((norm_sum_le _ _).trans (sum_le_sum ?_)))
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hf _ le_rfl) (norm_nonneg _)
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hf _ (by omega)) (norm_nonneg _)
  · intro i hi
    have := (mem_Ico.mp hi).2
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hf _ (by omega)) (norm_nonneg _)

theorem r5_q_bound {n d a Q H : ℕ} (hn : 0 < n) (hH : H.Coprime n) (hd : 0 < d)
    (ha : 0 < a) (hq : 0 < Q) (hy : 2*Q ≤ n) (c : ℕ) (h : ℤ) (G : ℕ → ℂ) :
    ‖∑ q ∈ Ico Q (2*Q), (if q.Coprime a then ((q:ℂ)*(d*q).totient)⁻¹ else 0) *
      G q * r5Inv n c (-(H:ℤ)*h) q‖ ≤
      r5Variation Q (fun q => G q/(q:ℂ)^2) * r5Prefix n d a (2*Q) h := by
  have hw := r5_weil_nn n h
  refine le_trans (le_of_eq ?_) (r5_abel Q hq _ (r5Twist n d a c H h) _
    (by unfold r5Prefix;positivity) (fun _ hx => r5_prefix_range hn hH hd ha hx hy c h))
  congr 1
  refine sum_congr rfl fun q h => ?_
  have hu : (q:ℂ) ≠ 0 := by exact_mod_cast (hq.trans_le (mem_Ico.mp h).1).ne'
  unfold r5Twist
  field_simp
  <;> ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5Profile

-/
section
open scoped SchwartzMap
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

private theorem r5_exp_deriv (u : ℝ) :
    HasDerivAt crossCuspExp ((2 * Real.pi * Complex.I) * crossCuspExp u) u := by
  have hx : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 u := by
    simpa using ((hasDerivAt_id u).ofReal_comp)
  have hd := (hx.const_mul (2 * (Real.pi : ℂ) * Complex.I)).cexp
  rw [mul_one, mul_comm (Complex.exp _)] at hd
  exact hd

theorem r5_exp_norm (x : ℝ) : ‖crossCuspExp x‖ = 1 := by
  rw [crossCuspExp,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

def r5Profile (g : 𝓢(ℝ, ℂ)) (b x : ℝ) := g x * crossCuspExp (b*x)

def r5C (g : 𝓢(ℝ, ℂ)) (b : ℝ) :=
  SchwartzMap.seminorm ℝ 0 0 g + SchwartzMap.seminorm ℝ 1 1 g +
    SchwartzMap.seminorm ℝ 1 0 g * (|b| * ‖(2*Real.pi*Complex.I:ℂ)‖)

theorem r5C_nonneg (g : 𝓢(ℝ, ℂ)) (b : ℝ) : 0 ≤ r5C g b := by
  unfold r5C
  exact add_nonneg (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
    (mul_nonneg (apply_nonneg _ _) (by positivity))

theorem r5_profile_norm (g : 𝓢(ℝ, ℂ)) (b x : ℝ) : ‖r5Profile g b x‖ ≤ r5C g b := by
  rw [r5Profile,norm_mul,r5_exp_norm,mul_one]
  unfold r5C
  refine (g.norm_le_seminorm ℝ x).trans ?_
  exact le_trans (le_add_of_nonneg_right (apply_nonneg _ g))
    (le_add_of_nonneg_right (mul_nonneg (apply_nonneg _ _) (by positivity)))

theorem r5_profile_deriv (g : 𝓢(ℝ, ℂ)) (b x : ℝ) :
    DifferentiableAt ℝ (r5Profile g b) x ∧
    |x| * ‖deriv (r5Profile g b) x‖ ≤ r5C g b := by
  have hd : HasDerivAt (fun y : ℝ => b*y) b x := by
    simpa using (hasDerivAt_id x).const_mul b
  have he := (r5_exp_deriv (b*x)).scomp x hd
  have hh := (g.differentiable x).hasDerivAt.mul he
  refine ⟨hh.differentiableAt,?_⟩
  rw [show deriv (r5Profile g b) x = _ from hh.deriv]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg x)).trans ?_
  simp only [Function.comp_apply,norm_mul,norm_smul,r5_exp_norm,mul_one,
    Real.norm_eq_abs,mul_add]
  have h₁ := SchwartzMap.le_seminorm' ℝ 1 1 g x
  have h₂ := SchwartzMap.norm_pow_mul_le_seminorm ℝ g 1 x
  rw [pow_one,iteratedDeriv_one] at h₁
  rw [pow_one,Real.norm_eq_abs] at h₂
  unfold r5C
  refine add_le_add (h₁.trans (le_add_of_nonneg_left (apply_nonneg _ _))) ?_
  simp only [norm_mul]
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right h₂ ?_
  positivity

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5Variation

-/
section
open scoped SchwartzMap
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r5Scaled (g : 𝓢(ℝ, ℂ)) (b T q : ℝ) : ℂ := r5Profile g b (T/q)/(q:ℂ)^2

theorem r5_scaled_deriv (g : 𝓢(ℝ, ℂ)) (b T : ℝ) {q : ℝ} (hq : 0 < q) :
    DifferentiableAt ℝ (r5Scaled g b T) q ∧ ‖deriv (r5Scaled g b T) q‖ ≤ 3*r5C g b/q^3 := by
  let F := r5Profile g b
  have hv : HasDerivAt (fun x : ℝ => T/x) (-T/q^2) q := by
    simpa [Pi.div_def] using! (hasDerivAt_const q T).div (hasDerivAt_id q) hq.ne'
  have hg := (r5_profile_deriv g b (T/q)).1.hasDerivAt.scomp q hv
  have hq' : (q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hd : HasDerivAt (fun x : ℝ => (x:ℂ)^2) (2*(q:ℂ)) q := by
    simpa [Pi.pow_def] using! ((hasDerivAt_id q).ofReal_comp.pow 2)
  have hh := hg.div hd (pow_ne_zero _ hq')
  refine ⟨hh.differentiableAt,?_⟩
  rw [show deriv (r5Scaled g b T) q = _ from hh.deriv,norm_div]
  refine (div_le_div_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)).trans ?_
  simp only [Function.comp_apply,norm_mul,norm_pow,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,abs_div,abs_neg,abs_pow,abs_of_pos hq,Complex.norm_ofNat]
  have ha := (r5_profile_deriv g b (T/q)).2
  rw [abs_div,abs_of_pos hq] at ha
  have hb := r5_profile_norm g b (T/q)
  field_simp at ha ⊢
  nlinarith

theorem r5_scaled_diff (g : 𝓢(ℝ, ℂ)) (b T : ℝ) {Q i : ℕ} (hq : 0 < Q) (hi : Q ≤ i) :
    ‖r5Scaled g b T ((i:ℝ)+1) - r5Scaled g b T i‖ ≤ 3*r5C g b/(Q:ℝ)^3 := by
  have hq' : (0:ℝ) < Q := by positivity
  have hi' : (Q:ℝ) ≤ i := by exact_mod_cast hi
  let f := r5Scaled g b T
  have hd (x : ℝ) (hx : x ∈ Set.Icc (i:ℝ) (i+1)) :
      HasDerivWithinAt f (deriv f x) (Set.Icc (i:ℝ) (i+1)) x :=
    (r5_scaled_deriv g b T (hq'.trans_le (hi'.trans hx.1))).1.hasDerivAt.hasDerivWithinAt
  have hu (x : ℝ) (hx : x ∈ Set.Ico (i:ℝ) (i+1)) :
      ‖deriv f x‖ ≤ 3*r5C g b/(Q:ℝ)^3 := by
    have hx' := hi'.trans hx.1
    refine (r5_scaled_deriv g b T (hq'.trans_le hx')).2.trans ?_
    have := r5C_nonneg g b
    gcongr
  simpa only [add_sub_cancel_left,mul_one] using
    norm_image_sub_le_of_norm_deriv_le_segment' hd hu (i+1) ⟨by linarith,le_rfl⟩

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5MixedQ

-/
section
open scoped SchwartzMap
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r5_variation_bound (g : 𝓢(ℝ, ℂ)) (b T : ℝ) {Q : ℕ} (hq : 0 < Q) :
    r5Variation Q (fun q => r5Profile g b (T/q)/(q:ℂ)^2) ≤ 5*r5C g b/(Q:ℝ)^2 := by
  have hc := r5C_nonneg g b
  have h (q : ℕ) (hu : Q ≤ q) :
      ‖r5Profile g b (T/q)/(q:ℂ)^2‖ ≤ r5C g b/(Q:ℝ)^2 := by
    rw [norm_div,norm_pow,Complex.norm_natCast]
    refine (div_le_div_of_nonneg_right (r5_profile_norm g b _) (sq_nonneg _)).trans ?_
    gcongr
  let I := Ico Q (2*Q-1)
  have hw (i : ℕ) (hi : i ∈ I) :
      ‖r5Profile g b (T/((i+1:ℕ):ℝ))/((i+1:ℕ):ℂ)^2 - r5Profile g b (T/i)/(i:ℂ)^2‖ ≤
      3*r5C g b/(Q:ℝ)^3 := by
    simpa only [r5Scaled,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_natCast,
      Nat.cast_add,Nat.cast_one] using r5_scaled_diff g b T hq (mem_Ico.mp hi).1
  have hi : (I.card:ℝ) ≤ Q := by
    exact_mod_cast (show I.card ≤ Q by unfold I;rw [Nat.card_Ico];omega)
  unfold r5Variation
  refine (add_le_add (add_le_add (h _ (by omega)) (h Q le_rfl)) (sum_le_sum hw)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hi (by positivity))).trans_eq ?_
  field_simp
  <;> ring

theorem r5_moving_q {n d a Q H : ℕ} (hn : 0 < n) (hH : H.Coprime n) (hd : 0 < d)
    (ha : 0 < a) (hq : 0 < Q) (hy : 2*Q ≤ n) (c : ℕ) (h : ℤ)
    (g : 𝓢(ℝ, ℂ)) (b T : ℝ) :
    ‖∑ q ∈ Ico Q (2*Q), (if q.Coprime a then ((q:ℂ)*(d*q).totient)⁻¹ else 0) *
      (g (T/q) * crossCuspExp (b*(T/q))) * r5Inv n c (-(H:ℤ)*h) q‖ ≤
      (5*r5C g b/(Q:ℝ)^2) * r5Prefix n d a (2*Q) h := by
  have hw := r5_weil_nn n h
  exact (r5_q_bound hn hH hd ha hq hy c h (fun q => r5Profile g b (T/q))).trans
    (mul_le_mul_of_nonneg_right (r5_variation_bound g b T hq) (by unfold r5Prefix;positivity))

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5Single

-/
section
open scoped SchwartzMap FourierTransform
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r5_single_progression {n c : ℕ} (hn : 0 < n) (hc : 0 < c) (h : c.Coprime n) (H : ℕ) :
    ∃ μ : ℤ, (∀ m : ℕ, m*n % c = H % c ↔ (c:ℤ) ∣ (m:ℤ)-μ) ∧
      ∀ j : ℤ, fourier j ((((μ:ℝ)/c):ℝ) : UnitAddCircle) =
        dispersionInversePhase n (-(H:ℤ)*j) c * crossCuspExp ((H:ℝ)*j/((c:ℝ)*n)) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let t : ℕ := ((c:ZMod n)⁻¹).val
  have ht : (c:ZMod n)*t = 1 := by
    rw [show (t:ZMod n) = (c:ZMod n)⁻¹ from ZMod.natCast_zmod_val _]
    exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime c n).mpr h)
  have hd : (n:ℤ) ∣ (H:ℤ)*(1-(c:ℤ)*t) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [ht,sub_self,mul_zero]
  obtain ⟨μ,hμ⟩ := hd
  refine ⟨μ,?_,?_⟩
  · intro m
    have hf : (m:ℤ)*n-H = ((m:ℤ)-μ)*n + c*(-(H:ℤ)*t) := by
      linear_combination -hμ
    have hk : IsCoprime (c:ℤ) (n:ℤ) := by exact_mod_cast h
    change m*n ≡ H [MOD c] ↔ _
    rw [Nat.ModEq.comm,Nat.modEq_iff_dvd,Nat.cast_mul,hf,dvd_add_left (dvd_mul_right _ _)]
    exact ⟨fun h => hk.dvd_of_dvd_mul_right h,fun h => h.mul_right _⟩
  · intro j
    have hR : (H:ℝ)*(1-(c:ℝ)*t) = n*(μ:ℝ) := by exact_mod_cast hμ
    have hh : (j:ℝ)*((μ:ℝ)/c) = (-(H:ℝ)*j)*t/n + (H:ℝ)*j/((c:ℝ)*n) := by
      field_simp
      <;> linear_combination -(j:ℝ)*hR
    rw [dispersionInversePhase_eq_crossCuspExp,fourier_coe_apply, crossCuspExp,crossCuspExp,
      ← Complex.exp_add]
    push_cast
    change _ = Complex.exp (2*↑Real.pi*Complex.I*(-(H:ℂ)*j*t/n) +
      2*↑Real.pi*Complex.I*((H:ℂ)*j/(c*n:ℂ)))
    have hh' := congrArg (fun x : ℝ => (x:ℂ)) hh
    push_cast at hh'
    congr 1
    linear_combination (2 * (Real.pi:ℂ) * Complex.I)*hh'

def r5OnePhase (n c H : ℕ) (j : ℤ) :=
  dispersionInversePhase n (-(H:ℤ)*j) c * crossCuspExp ((H:ℝ)*j/((c:ℝ)*n))

def r5One (n c H M : ℕ) (j : ℤ) : ℂ :=
  let L := (c:ℝ)/M
  (↑L⁻¹ : ℂ) * 𝓕 (r5DispersionSchwartzTest : ℝ → ℂ) ((j:ℝ)/L) * r5OnePhase n c H j

theorem r5_single_poisson {n c M : ℕ} (hn : 0 < n) (hc : 0 < c) (h : c.Coprime n)
    (hm : 0 < M) (H : ℕ) :
    (∑ m ∈ r5MS M, if m*n % c = H % c then (r5Weight M m:ℂ) else 0) =
    ∑' j : ℤ, r5One n c H M j := by
  obtain ⟨μ,hμ,hp⟩ := r5_single_progression hn hc h H
  let G := r5DispersionSchwartzTest
  have hi := r5_lattice (q := (c:ℤ)) (by exact_mod_cast hc.ne') μ (r5MS M)
    (fun m => G ((m:ℝ)/M)) (r5_sample_support hm)
  let L := (c:ℝ)/M
  have ht (j : ℤ) : ((↑(μ + (c:ℤ)*j)):ℝ)/M = (μ:ℝ)/M + L*j := by
    unfold L;push_cast;ring
  simp_rw [ht] at hi
  rw [schwartz_shifted_lattice_poisson G (by unfold L;positivity : 0 < L),
    show (μ:ℝ)/M/L = (μ:ℝ)/c from div_div_div_cancel_right₀ (by positivity) _ _] at hi
  simp_rw [hp] at hi
  rw [sum_filter] at hi
  simpa only [r5One,r5OnePhase,G,L,hμ,r5Weight,Int.cast_natCast,r5DispersionSchwartzTest_apply] using hi

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5OneTail

-/
section
open scoped SchwartzMap FourierTransform
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r5Frequencies (Y : ℝ) := (Icc (-⌊Y⌋) ⌊Y⌋ : Finset ℤ).erase 0

def r5Tail (j : ℕ) (X A : ℝ) := r3TailCost r5DispersionSchwartzTest j 1 X A

theorem r5_tail_nn (j : ℕ) {X A : ℝ} (hX : 0 ≤ X) (hA : 0 ≤ A) : 0 ≤ r5Tail j X A := by
  unfold r5Tail r3TailCost
  exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg zero_le_one (apply_nonneg _ _)) hX)
    (by positivity)) (tsum_nonneg (fun _ => by positivity))

theorem r5_one_zero (n c H M : ℕ) :
    r5One n c H M 0 = (M:ℂ) / c * (r5Integral:ℂ) := by
  have hp : dispersionInversePhase n 0 c = 1 := by
    unfold dispersionInversePhase
    split <;> simp
  have hx : crossCuspExp 0 = 1 := by simp [crossCuspExp]
  simp only [r5One,r5OnePhase,hp,Int.cast_zero,mul_zero,zero_div,hx,mul_one,
    r5_fourier_zero,inv_div,Complex.ofReal_div,Complex.ofReal_natCast]

theorem r5_one_trunc {n c M : ℕ} (hn : 0 < n) (hc : 0 < c) (h : c.Coprime n)
    (hm : 0 < M) (H j : ℕ) {X A Y : ℝ}
    (hx : (c:ℝ)/M ≤ X) (ha : 0 < A) (hy : A*X ≤ Y) :
    ‖(∑ m ∈ r5MS M, if m*n % c = H % c then (r5Weight M m:ℂ) else 0) -
      ((M:ℂ)/c*(r5Integral:ℂ) + ∑ t ∈ r5Frequencies Y, r5One n c H M t)‖ ≤
      r5Tail j X A := by
  have hl : 0 < (c:ℝ)/M := by positivity
  have hy₀ := (mul_pos ha (hl.trans_le hx)).trans_le hy
  have h0 : (0:ℤ) ∈ Icc (-⌊Y⌋) ⌊Y⌋ := by
    have := Int.floor_nonneg.mpr hy₀.le
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  rw [r5_single_poisson hn hc h hm,← r5_one_zero n c H M,r5Frequencies, add_sum_erase _ _ h0]
  have hp (t : ℤ) : ‖r5OnePhase n c H t‖ ≤ 1 := by
    rw [r5OnePhase,norm_mul,r3_norm_phase,r5_exp_norm,one_mul]
  refine (norm_r3Completion_truncation_le r5DispersionSchwartzTest j hl ha zero_le_one
    ((mul_le_mul_of_nonneg_left hx ha.le).trans hy) _ hp).trans ?_
  unfold r5Tail r3TailCost
  apply mul_le_mul_of_nonneg_right _ (tsum_nonneg fun _ => by positivity)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx
    (mul_nonneg zero_le_one (apply_nonneg _ _))) (by positivity)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5MixedOne

-/
section
open scoped FourierTransform SchwartzMap
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r5Fourier : 𝓢(ℝ, ℂ) := 𝓕 r5DispersionSchwartzTest

def r5MixWave (H M n c : ℕ) (t : ℤ) (q : ℕ) :=
  r5Profile r5Fourier ((H:ℝ)/((M:ℝ)*n)) ((t:ℝ)*M/(c:ℝ)/q) *
    r5Inv n c (-(H:ℤ)*t) q

def r5MixQ (H M n d r a : ℕ) (t : ℤ) (q : ℕ) :=
  (if q.Coprime a then ((q:ℂ)*(d*q).totient)⁻¹ else 0) * r5MixWave H M n (d*r) t q

theorem r5_mix_wave {H M n d r q : ℕ} (hM : 0 < M) (hn : 0 < n)
    (hc : (q*d*r).Coprime n) (t : ℤ) :
    r5One n (q*d*r) H M t =
      ((M:ℂ)/((q*d*r:ℕ):ℂ))*r5MixWave H M n (d*r) t q := by
  have he : d*r*q = q*d*r := by ring
  have hf : (t:ℝ)/(((q*d*r:ℕ):ℝ)/M) = (t:ℝ)*M/((d*r:ℕ):ℝ)/q := by
    simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv,inv_inv];ring
  have hp : (H:ℝ)*t/(((q*d*r:ℕ):ℝ)*n) =
      (H:ℝ)/((M:ℝ)*n)*((t:ℝ)*M/((d*r:ℕ):ℝ)/q) := by
    simp only [Nat.cast_mul]
    field_simp
  simp only [r5One,r5OnePhase,inv_div,Complex.ofReal_div,Complex.ofReal_natCast,hf,hp,
    r5MixWave,r5Profile,r5Inv,he,ite_eq_left hc,r5Fourier,SchwartzMap.fourier_coe]
  ring

theorem r5_mixed_single {H M l n r : ℕ} (hH : H.Coprime l) :
    r5Mixed H M l (n,r) =
      (r5Integral:ℂ)*M/(l:ℂ)*(l.totient:ℂ)⁻¹ -
      (r:ℂ)*(l.totient:ℂ)⁻¹ * ∑ m ∈ r5MS M,
        if m*n % (l*r) = H % (l*r) then (r5Weight M m:ℂ) else 0 := by
  rw [r5Mixed,mul_sum]
  congr 1
  refine sum_congr rfl fun m _ => ?_
  by_cases hm : m*n % (l*r) = H % (l*r)
  · have h := (show m*n ≡ H [MOD l*r] from hm).of_dvd (dvd_mul_right l r)
    have hc : (m*n).Coprime l := h.gcd_eq.trans hH.gcd_eq_one
    have hm' := (Nat.coprime_mul_iff_left.mp hc).1
    simp [r5S,r5P,hm,ite_eq_left hm'];ring
  · simp [r5S,hm]

theorem r5_mixed_cancel {H M d q r n a : ℕ}
    (hm : 0 < M) (hn : 0 < n) (hq : 0 < q) (hr : 0 < r) (hd : 0 < d)
    (hH : H.Coprime (q*d)) (hc : (q*d*r).Coprime n) (ha : q.Coprime a) (Y : ℝ) :
    r5Mixed H M (q*d) (n,r) +
      (M:ℂ)/d * ∑ t ∈ r5Frequencies Y, r5MixQ H M n d r a t q =
    -((r:ℂ)*((q*d).totient:ℂ)⁻¹) *
      ((∑ m ∈ r5MS M, if m*n % (q*d*r) = H % (q*d*r) then (r5Weight M m:ℂ) else 0) -
      ((M:ℂ)/((q*d*r:ℕ):ℂ)*(r5Integral:ℂ) +
      ∑ t ∈ r5Frequencies Y, r5One n (q*d*r) H M t)) := by
  have hz : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [r5_mixed_single hH]
  simp only [r5MixQ,ite_eq_left ha,Nat.mul_comm d q,r5_mix_wave hm hn hc,
    ← mul_sum,Nat.cast_mul,div_eq_mul_inv,mul_inv]
  field_simp; ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5MixedMask

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r5MaskMix (H M n d r a q : ℕ) :=
  if q.Coprime a ∧ (q*d*r).Coprime n then r5Mixed H M (q*d) (n,r) else 0

theorem r5_mix_q_zero {H M d q r n a : ℕ} (hc : ¬(q.Coprime a ∧ (q*d*r).Coprime n))
    (t : ℤ) : r5MixQ H M n d r a t q = 0 := by
  have he : d*r*q = q*d*r := by ring
  unfold r5MixQ r5MixWave r5Inv
  by_cases h : q.Coprime a
  · have hu : ¬(d*r*q).Coprime n := fun hx => hc ⟨h,he ▸ hx⟩
    rw [ite_eq_right hu,mul_zero,mul_zero]
  · rw [ite_eq_right h,zero_mul]

theorem r5_mix_q_trunc {H M d q r n a : ℕ}
    (hm : 0 < M) (hn : 0 < n) (hq : 0 < q) (hr : 0 < r) (hd : 0 < d)
    (hH : q.Coprime a → H.Coprime (q*d)) (j : ℕ) {X A Y : ℝ}
    (hx : ((q*d*r:ℕ):ℝ)/M ≤ X) (ha : 0 < A) (hy : A*X ≤ Y) :
    ‖r5MaskMix H M n d r a q +
      (M:ℂ)/d * ∑ t ∈ r5Frequencies Y, r5MixQ H M n d r a t q‖ ≤
      (r:ℝ)*r5Tail j X A := by
  have hl := Nat.mul_pos hq hd
  have hr' := Nat.mul_pos hl hr
  have hu := r5_tail_nn j (le_trans (by positivity) hx) ha.le
  by_cases h : q.Coprime a ∧ (q*d*r).Coprime n
  · rw [r5MaskMix,ite_eq_left h,r5_mixed_cancel hm hn hq hr hd (hH h.1) h.2 h.1,
      norm_mul,norm_neg,norm_mul,norm_inv,Complex.norm_natCast,Complex.norm_natCast]
    have hi : 1 ≤ ((q*d).totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hl
    exact mul_le_mul (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hi))
      (r5_one_trunc hn hr' h.2 hm H j hx ha hy) (norm_nonneg _) (by positivity)
  · rw [r5MaskMix,ite_eq_right h,sum_eq_zero (fun t _ => r5_mix_q_zero h t),mul_zero,add_zero,
      norm_zero]
    positivity

theorem r5_mix_q_bound {n d a Q H : ℕ} (hn : 0 < n) (hH : H.Coprime n) (hd : 0 < d)
    (ha : 0 < a) (hq : 0 < Q) (hy : 2*Q ≤ n) (r M : ℕ) (t : ℤ) :
    ‖∑ q ∈ Ico Q (2*Q), r5MixQ H M n d r a t q‖ ≤
      (5*r5C r5Fourier ((H:ℝ)/((M:ℝ)*n))/(Q:ℝ)^2) * r5Prefix n d a (2*Q) t := by
  simpa only [r5MixQ,r5MixWave,r5Profile,← mul_assoc] using
    r5_moving_q hn hH hd ha hq hy (d*r) t r5Fourier ((H:ℝ)/((M:ℝ)*n))
      ((t:ℝ)*M/((d*r:ℕ):ℝ))

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5MixedOuter

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r5_band_eq {Q : ℕ} (h : (r4Band Q).Nonempty) :
    r4Band Q = (Ico Q (2*Q)).filter Odd := by
  obtain ⟨z,hz⟩ := h
  have he := (mem_filter.mp hz).2.2
  ext q
  refine ⟨fun h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩,?_⟩
  intro hq
  obtain ⟨h,ho⟩ := mem_filter.mp hq
  refine mem_filter.mpr ⟨h,ho,?_⟩
  have hlo : 2 ^ Nat.log 2 z ≤ q := le_trans (le_of_eq he) (mem_Ico.mp h).1
  have hhi : q < 2^(Nat.log 2 z + 1) := by
    rw [pow_succ',← show Q = 2^Nat.log 2 z from he.symm]
    exact (mem_Ico.mp h).2
  exact (congrArg ((2:ℕ)^·) (Nat.log_eq_of_pow_le_of_lt_pow hlo hhi)).trans he

def r5MixPartial (H M d e : ℕ) (A : ℕ → ℝ) (q : ℕ) (x y : ℕ × ℕ) :=
  if A x.1 = 0 then 0 else r5MaskMix H M x.1 d x.2 (2*e*y.1) q

private theorem r5_ite_sum (p : Prop) [Decidable p] (V : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℂ) :
    (if p then ∑ x ∈ V, f x else 0) = ∑ x ∈ V, if p then f x else 0 := by
  split <;> simp_all

theorem r5_mix_enlarge (H M N R q d e : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    (if Odd q then
      r5Pairs H N R q d e A ell (fun x _ => r5Mixed H M (q*d) x) else 0) =
    r5Pairs H N R 1 d e A ell (r5MixPartial H M d e A q) := by
  let V := r4ZeroCoords H N R 1 d e
  have hV : r4ZeroCoords H N R q d e =
      V.filter (fun x => q.Coprime e ∧ q.Coprime x.1) := by
    ext x
    simp only [V,r4ZeroCoords,mem_filter,one_mul,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,
      Nat.coprime_comm (n := x.1) (m := q)]
    tauto
  unfold r5Pairs
  rw [hV]
  simp only [sum_filter]
  simp only [r5_ite_sum]
  refine sum_congr rfl fun x hxV => ?_
  refine sum_congr rfl fun y _ => ?_
  have hh : q.Coprime (2*e*y.1) ∧ (q*d*x.2).Coprime x.1 ↔
      (Odd q ∧ q.Coprime e ∧ q.Coprime x.1 ∧ q.Coprime y.1) ∧ (d*x.2).Coprime x.1 := by
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,Nat.coprime_two_right]
    tauto
  have hx : (d*x.2).Coprime x.1 := by
    have ht := (mem_filter.mp (show x ∈ V from hxV)).2.2.2
    rw [one_mul] at ht
    exact ht.symm
  unfold r5MixPartial r5MaskMix
  by_cases ha : A x.1 = 0
  · simp [ha,r4ZeroTerm]
  · rw [ite_eq_right ha]
    by_cases h : q.Coprime (2*e*y.1) ∧ (q*d*x.2).Coprime x.1
    · obtain ⟨ho,he,hn,hb⟩ := (hh.mp h).1
      rw [ite_eq_left ho,ite_eq_left ⟨he,hn⟩,ite_eq_left ⟨he,hb⟩,ite_eq_left h]
    · rw [ite_eq_right h,mul_zero,ite_self]
      split
      · rename_i ho
        split
        · rename_i hn
          exact ite_eq_right (fun hb => h (hh.mpr ⟨⟨ho,hn.1,hn.2,hb.2⟩,hx⟩))
        · rfl
      · rfl

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5MixedSum

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r5MixFull (H M Q d e : ℕ) (A : ℕ → ℝ) (x y : ℕ × ℕ) :=
  ∑ q ∈ Ico Q (2*Q), r5MixPartial H M d e A q x y

theorem r5_mix_pairs (H M N Q R d e : ℕ) (h : (r4Band Q).Nonempty) (A : ℕ → ℝ)
    (ell : ℕ → ℕ → ℂ) :
    (∑ q ∈ r4Band Q, r5Pairs H N R q d e A ell (fun x _ => r5Mixed H M (q*d) x)) =
    r5Pairs H N R 1 d e A ell (r5MixFull H M Q d e A) := by
  rw [r5_band_eq h,sum_filter]
  simp_rw [r5_mix_enlarge]
  unfold r5Pairs r5MixFull
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  split <;> simp [mul_sum]

theorem r5_mix_sum (H M N Q D R : ℕ) (h : (r4Band Q).Nonempty) (A : ℕ → ℝ)
    (ell : ℕ → ℕ → ℂ) :
    r5MixedCost H M N Q D R A ell =
    ∑ d ∈ r4Ds H D, ∑ e ∈ r4Aux H N,
      (r5Pairs H N R 1 d e A ell (r5MixFull H M Q d e A)).re := by
  unfold r5MixedCost r5Sum
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← r5_mix_pairs H M N Q R d e h A ell,Complex.re_sum]
  refine sum_congr rfl fun q _ => ?_
  split
  · rfl
  · rename_i hn
    rw [r5_pairs_aux_zero hn,Complex.zero_re]

theorem r5_mix_partial_bound {H M n a Q d r : ℕ}
    (hm : 0 < M) (hn : 0 < n) (hq : 0 < Q) (hr : 0 < r) (hd : 0 < d)
    (hH : H.Coprime n) (hc : ∀ q, q.Coprime a → H.Coprime (q*d))
    (ha : 0 < a) (hQ : 2*Q ≤ n) (j : ℕ) {X A Y : ℝ}
    (hx : ∀ q ∈ Ico Q (2*Q), ((q*d*r:ℕ):ℝ)/M ≤ X)
    (hA : 0 < A) (hy : A*X ≤ Y) :
    ‖∑ q ∈ Ico Q (2*Q), r5MaskMix H M n d r a q‖ ≤
      Q * ((r:ℝ)*r5Tail j X A) + (M:ℝ)/d * ∑ t ∈ r5Frequencies Y,
        (5*r5C r5Fourier ((H:ℝ)/((M:ℝ)*n))/(Q:ℝ)^2) * r5Prefix n d a (2*Q) t := by
  let f := r5MaskMix H M n d r a
  let g (q : ℕ) := (M:ℂ)/d * ∑ t ∈ r5Frequencies Y, r5MixQ H M n d r a t q
  let I := Ico Q (2*Q)
  have he : (∑ q ∈ I, f q) = (∑ q ∈ I, (f q + g q)) - ∑ q ∈ I, g q := by
    rw [sum_add_distrib,add_sub_cancel_right]
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · have hj (q : ℕ) (hu : q ∈ I) :=
      r5_mix_q_trunc hm hn (hq.trans_le (mem_Ico.mp hu).1) hr hd (hc q) j (hx q hu) hA hy
    refine (norm_sum_le _ _).trans ((sum_le_sum hj).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul]
    have hi : I.card = Q := by unfold I; rw [Nat.card_Ico];omega
    rw [hi]
  · unfold g
    rw [← mul_sum,sum_comm,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (sum_le_sum fun t _ => r5_mix_q_bound hn hH hd ha hq hQ r M t)) (by positivity)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5BadDefs

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r5BadZ (M l : ℕ) (x y : ℕ × ℕ) : ℂ :=
  if r5IsGood x y then 0 else if x.1 % l=y.1 % l then (r5Integral:ℂ)*M/(l:ℂ) else 0

def r5BadS (H M l : ℕ) (x y : ℕ × ℕ) : ℂ :=
  if r5IsGood x y then 0 else
    ∑ m ∈ r5MS M, (r5Weight M m:ℂ) * (r5S H l m x * star (r5S H l m y))

def r5BadZCost (H M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  r5Sum H N Q D (fun q d e => ‖r5Pairs H N R q d e A ell (r5BadZ M (q*d))‖)

def r5BadSCost (H M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  r5Sum H N Q D (fun q d e => ‖r5Pairs H N R q d e A ell (r5BadS H M (q*d))‖)

theorem r5_bad_cost_split (H M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    r5BadCost H M N Q D R A ell ≤ r5BadSCost H M N Q D R A ell + r5BadZCost H M N Q D R A ell := by
  simp only [r5BadCost,r5BadSCost,r5BadZCost,r5Sum,← sum_add_distrib]
  refine sum_le_sum fun q _ => sum_le_sum fun d _ => sum_le_sum fun e _ => ?_
  have h : r5BadJJ H M (q*d) = fun x y => r5BadS H M (q*d) x y - r5BadZ M (q*d) x y := by
    funext x y
    unfold r5BadJJ r5BadS r5BadZ r5JJ
    split <;> simp
  rw [h,← r5_pairs_sub]
  exact (Complex.re_le_norm _).trans (norm_sub_le _ _)

theorem r5_bad_of_split (hS : R5Bound r5BadSCost) (hZ : R5Bound r5BadZCost) :
    R5Bound r5BadCost := by
  intro J P a
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [hS J P (a+1),hZ J P (a+1),
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht).eventually_ge_atTop 2]
      with k hs hz hl H M N B A hp Q D R h ell he
  have hl' : 2 ≤ Real.log H := hl
  refine (r5_bad_cost_split _ _ _ _ _ _ _ _).trans
    ((add_le_add (hs M N B A hp Q D R h ell he) (hz M N B A hp Q D R h ell he)).trans ?_)
  rw [← two_mul]
  exact r5_pay M N Q D a hl' (by linarith)

def r5BadCoords (H N R q d e : ℕ) (A : ℕ → ℝ) :=
  (r4ZeroCoords H N R q d e).filter fun x => A x.1 ≠ 0

theorem r5_bad_coords (H N R q d e : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ)
    (F : ℕ × ℕ → ℕ × ℕ → ℂ) :
    r5Pairs H N R q d e A ell F =
    ∑ x ∈ r5BadCoords H N R q d e A, ∑ y ∈ r5BadCoords H N R q d e A,
      if x.1 % e=y.1 % e then r4ZeroTerm ell (fun n => (A n:ℂ)) d x *
        star (r4ZeroTerm ell (fun n => (A n:ℂ)) d y) * F x y else 0 := by
  simp only [r5BadCoords,sum_filter,r5Pairs]
  refine sum_congr rfl fun x hx => ?_
  by_cases hx : A x.1 = 0
  · simp [hx,r4ZeroTerm]
  rw [ite_eq_left hx]
  refine sum_congr rfl fun y hy => ?_
  by_cases hy : A y.1 = 0
  · simp [hy,r4ZeroTerm]
  rw [ite_eq_left hy]

theorem r5_good_symm (x y : ℕ × ℕ) : r5IsGood x y ↔ r5IsGood y x :=
  and_congr Nat.coprime_comm Nat.coprime_comm

 
 
theorem r5_symmetric_mass {ι : Type*} (I : Finset ι) (P : ι → ι → Prop) [DecidableRel P]
    (hsym : ∀ n m, P n m ↔ P m n) (w K : ι → ℝ)
    (hcard : ∀ n ∈ I, ((I.filter (P n)).card:ℝ) ≤ K n) :
    (∑ n ∈ I, ∑ m ∈ I.filter (P n), w n * w m) ≤ ∑ n ∈ I, K n * w n ^ 2 := by
  let T (n : ι) := I.filter (P n)
  have heq : (∑ n ∈ I, ∑ m ∈ T n, w m ^ 2) = ∑ n ∈ I, ∑ m ∈ T n, w n ^ 2 := by
    simp only [T,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
    simp only [hsym m n]
  calc
    _ ≤ ∑ n ∈ I, ∑ m ∈ T n, (w n ^ 2 + w m ^ 2) / 2 := by
      refine sum_le_sum fun n _ => sum_le_sum fun m _ => ?_
      nlinarith only [sq_nonneg (w n - w m)]
    _ = ∑ n ∈ I, ∑ _ ∈ T n, w n ^ 2 := by
      simp_rw [add_div,sum_add_distrib,← sum_div]
      rw [heq]
      ring
    _ ≤ _ := by
      refine sum_le_sum fun n hn => ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hcard n hn) (sq_nonneg _)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5BadScale

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r5Y (H N Q D : ℕ) := Q*D*r4ZeroE H N

structure R5BadScale (H N Q D R a : ℕ) : Prop where
  hH : 6 ≤ H
  hL : 2 ≤ Real.log H
  hQ : 0 < Q
  hD : 0 < D
  hR : 0 < R
  hN : 0 < N
  hNH : 2*N ≤ H
  hRH : 2*R ≤ H
  hz : 0 < ablRoughPrimeBound H
  width : r5Y H N Q D * ablRoughPrimeBound H ≤ N
  omega : ∀ j : ℕ, 0 < j → j ≤ 6*H →
    (j.primeFactors.card:ℝ)/ablRoughPrimeBound H ≤ ((Real.log H)^a)⁻¹

theorem r5_bad_scale (a : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (P M N Q D R : ℕ) (B A : ℕ → ℝ),
      R4Physical H P M N B A → R4Scale H (r4X H N) Q D R → R5BadScale H N Q D R a := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [r4_zero_scales,eventually_ge_atTop 6,hlog.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp hlog).eventually_ge_atTop 1000,
    ht.eventually (abl_eventually_roughPrime_omega_budget 2 a)]
    with H hs hH hL hU hw P M N Q D R B A hp h
  change 2 ≤ Real.log H at hL
  change 1000 ≤ Real.log (Real.log H) at hU
  have h₀ : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hz : (ablRoughPrimeBound H:ℝ) ≤ (H:ℝ)^(1/1000000:ℝ) := by
    refine (Nat.floor_le (show 0 ≤ ablRoughCutoff H by unfold ablRoughCutoff; positivity)).trans ?_
    rw [ablRoughCutoff,Real.rpow_def_of_pos h₀,Real.exp_le_exp]
    have hh : 0 < Real.log (Real.log H) := by linarith
    rw [div_le_iff₀ (pow_pos hh 2),mul_assoc]
    refine le_mul_of_one_le_right (by linarith) ?_
    nlinarith
  have hn := hp.short
  obtain ⟨hu,hr⟩ := hs N Q D R (by omega) hp.exponent h
  refine ⟨hH,hL,h.qpos,h.dpos,h.rpos,by omega,
    (Nat.mul_le_mul_right N (show 2 ≤ M by have := hp.order; omega)).trans hp.upper,
    hr,hw.1,?_,?_⟩
  · unfold r5Y
    exact_mod_cast (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)).trans hu
  · intro j hj hu
    exact hw.2 j hj (by exact_mod_cast hu.trans (show 6*H ≤ H^2 by nlinarith))

variable {H N Q D R a : ℕ}

theorem R5BadScale.hY (h : R5BadScale H N Q D R a) : 0 < r5Y H N Q D :=
  Nat.mul_pos (Nat.mul_pos h.hQ h.hD) (r4_zero_e_pos (by have := h.hH; omega) N)

theorem R5BadScale.hYN (h : R5BadScale H N Q D R a) : r5Y H N Q D ≤ N :=
  (Nat.le_mul_of_pos_right _ h.hz).trans h.width

theorem R5BadScale.hDH (h : R5BadScale H N Q D R a) : 2*D ≤ H := by
  have h₁ := (Nat.le_mul_of_pos_left D h.hQ).trans
    (Nat.le_mul_of_pos_right _ (r4_zero_e_pos (by have := h.hH; omega : 0 < H) N))
  exact (Nat.mul_le_mul_left 2 (h₁.trans h.hYN)).trans h.hNH

theorem r5_bad_base {q d : ℕ} (hq : q ∈ r4Band Q) (hd : d ∈ r4Ds H D) : Q*D ≤ q*d :=
  Nat.mul_le_mul (mem_Ico.mp (mem_filter.mp hq).1).1
    (mem_Ico.mp (mem_filter.mp (mem_filter.mp hd).1).1).1

theorem r5_bad_base_aux {q d e : ℕ} (hq : q ∈ r4Band Q) (hd : d ∈ r4Ds H D)
    (he : e ∈ r4Aux H N) : r5Y H N Q D ≤ q*d*e :=
  Nat.mul_le_mul (r5_bad_base hq hd) (r4_zero_aux_mem he).1

theorem r5_bad_nt {P M n : ℕ} {B A : ℕ → ℝ} (hp : R4Physical H P M N B A)
    (hn : A n ≠ 0) (p : ℕ) (hpr : p.Prime) (hd : p ∣ n) : ablRoughPrimeBound H < p :=
  lt_of_not_ge fun h => hp.rough n hn p (Nat.mem_primesLE.mpr ⟨h,hpr⟩) hd

theorem r5_bad_aux_card (H N : ℕ) : (r4Aux H N).card ≤ 2*r4ZeroE H N := by
  have hsub : r4Aux H N ⊆ Ioc 0 (2*r4ZeroE H N) :=
    fun e he => mem_Ioc.mpr ⟨r4_aux_pos he,(r4_zero_aux_mem he).2⟩
  simpa only [Nat.card_Ioc,Nat.sub_zero] using card_le_card hsub

theorem r5_bad_interval (N : ℕ) : Ioc N (2*N) ⊆ Icc N (N+N) := by
  intro v hv
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hv
  exact mem_Icc.mpr ⟨h₁.le,by omega⟩

theorem r5_bad_floor {Y b : ℕ} (hy : 0 < Y) (hb : Y ≤ b) (hn : Y ≤ N) :
    ((N/b+1:ℕ):ℝ) ≤ 2*N/(Y:ℝ) := by
  have h₀ : (N/b+1)*Y ≤ 2*N := calc
    _ = N/b*Y + Y := by ring
    _ ≤ N + Y := Nat.add_le_add_right
      ((Nat.mul_le_mul_left _ hb).trans (Nat.div_mul_le_self _ _)) _
    _ ≤ _ := by omega
  rw [le_div_iff₀ (by positivity : 0 < (Y:ℝ))]
  exact_mod_cast h₀

theorem R5BadScale.bad_budget (h : R5BadScale H N Q D R a) {j l : ℕ}
    (hj : 0 < j) (hjH : j ≤ 6*H) (hl : r5Y H N Q D ≤ l) :
    ((j.primeFactors.card * (N / (l*(ablRoughPrimeBound H+1)) + 1):ℕ):ℝ) ≤
      (2*N/(r5Y H N Q D:ℝ))*((Real.log H)^a)⁻¹ := by
  have hb := r5_bad_floor (Nat.mul_pos h.hY h.hz)
    (Nat.mul_le_mul hl (Nat.le_succ _)) h.width
  rw [Nat.cast_mul] at hb ⊢
  refine (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.omega j hj hjH) (by positivity))
  exact le_of_eq (by ring)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5BadZFiber

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r5BadNear (N l e n : ℕ) :=
  (Ioc N (2*N)).filter (fun v => v ≡ n [MOD l*e])

def r5BadZRel (l e : ℕ) (x y : ℕ × ℕ) : Prop :=
  y.1 ≡ x.1 [MOD l*e] ∧ ¬r5IsGood x y

instance (l e : ℕ) : DecidableRel (r5BadZRel l e) := fun x y =>
  inferInstanceAs (Decidable (y.1 ≡ x.1 [MOD l*e] ∧ ¬r5IsGood x y))

theorem r5_bad_z_symm (l e : ℕ) (x y : ℕ × ℕ) : r5BadZRel l e x y ↔ r5BadZRel l e y x :=
  and_congr Nat.ModEq.comm (not_congr (r5_good_symm _ _))

variable {H N Q D R a P M l e n q d : ℕ} {A B : ℕ → ℝ}

theorem R5BadScale.near (h : R5BadScale H N Q D R a) (hle : r5Y H N Q D ≤ l*e) (n : ℕ) :
    ((r5BadNear N l e n).card:ℝ) ≤ 2*N/(r5Y H N Q D:ℝ) := by
  refine le_trans ?_ (r5_bad_floor h.hY hle h.hYN)
  exact_mod_cast abl_card_modEq_fiber_interval_le (c := l*e) (r5BadNear N l e n)
    ((filter_subset _ _).trans (r5_bad_interval N))
    (fun _ hu _ hv => Nat.ModEq.trans (mem_filter.mp hu).2 (Nat.ModEq.symm (mem_filter.mp hv).2))

theorem R5BadScale.bad_n (h : R5BadScale H N Q D R a) (hp : R4Physical H P M N B A)
    (hle : r5Y H N Q D ≤ l*e) (ha : A n ≠ 0) (hc : n.Coprime (l*e)) :
    (((r5BadNear N l e n).filter (fun v => ¬v.Coprime n)).card:ℝ) ≤
      (2*N/(r5Y H N Q D:ℝ))*((Real.log H)^a)⁻¹ := by
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (hp.right n ha)
  have hn : 0 < n := by omega
  refine le_trans ?_ (h.bad_budget hn ((h₂.trans h.hNH).trans (by omega)) hle)
  exact_mod_cast abl_card_discard_not_coprime_short_le hn hc (r5_bad_nt hp ha)
    (r5BadNear N l e n) ((filter_subset _ _).trans (r5_bad_interval N))
    (fun _ hv => (mem_filter.mp hv).2)

theorem R5BadScale.bad_r (h : R5BadScale H N Q D R a) {r : ℕ} (hr : r ∈ r4Rs H R) :
    (((r4Rs H R).filter (fun v => ¬r.Coprime v)).card:ℝ) ≤ 2*R*((Real.log H)^a)⁻¹ := by
  obtain ⟨hr₀,_,hr₂⟩ := r4_zero_r_range hr
  refine le_trans (le_of_eq ?_) (r5_bad_r (R := R) hr₀ h.hz
    (h.omega r hr₀ ((hr₂.trans h.hRH).trans (by omega))))
  simp [← sum_boole]

theorem R5BadScale.z_fiber (h : R5BadScale H N Q D R a) (hp : R4Physical H P M N B A)
    (hq : q ∈ r4Band Q) (hd : d ∈ r4Ds H D) (he : e ∈ r4Aux H N)
    (x : ℕ × ℕ) (hx : x ∈ r5BadCoords H N R q d e A) :
    (((r5BadCoords H N R q d e A).filter (r5BadZRel (q*d) e x)).card:ℝ) ≤
      8*R*N/(r5Y H N Q D:ℝ)*((Real.log H)^a)⁻¹ := by
  let W := r5BadNear N (q*d) e x.1
  let U := W.filter fun n => ¬n.Coprime x.1
  let V := (r4Rs H R).filter fun r => ¬x.2.Coprime r
  have hsub : (r5BadCoords H N R q d e A).filter (r5BadZRel (q*d) e x) ⊆
      (U ×ˢ r4Rs H R) ∪ (W ×ˢ V) := by
    intro y hy
    obtain ⟨hy,hm,hb⟩ := mem_filter.mp hy
    obtain ⟨hn,hr⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hy).1).1
    have hw : y.1 ∈ W := mem_filter.mpr ⟨hn,hm⟩
    by_cases hnc : y.1.Coprime x.1
    · exact mem_union_right _ (mem_product.mpr ⟨hw,mem_filter.mpr ⟨hr,fun hy =>
        hb ⟨hnc.symm,hy⟩⟩⟩)
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨hw,hnc⟩,hr⟩)
  obtain ⟨hx,ha⟩ := mem_filter.mp hx
  obtain ⟨hx,he₁,_,hc⟩ := mem_filter.mp hx
  have hc' : x.1.Coprime (q*d*e) :=
    Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_mul_iff_right.mp hc).1,he₁⟩
  have hle := r5_bad_base_aux hq hd he
  have hr : ((r4Rs H R).card:ℝ) ≤ 2*R := by
    have hh := card_le_card (r4_zero_r_sub H R)
    rw [Nat.card_Ioc,Nat.sub_zero] at hh
    exact_mod_cast hh
  have h₀ := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_product,card_product] at h₀
  refine (Nat.cast_le (α := ℝ) |>.mpr h₀).trans ?_
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  have hL := Real.log_natCast_nonneg H
  refine (add_le_add (mul_le_mul (h.bad_n hp hle ha hc') hr (Nat.cast_nonneg _) (by positivity))
    (mul_le_mul (h.near hle x.1) (h.bad_r (mem_product.mp hx).2)
      (Nat.cast_nonneg _) (by positivity))).trans_eq ?_
  ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5BadZMass

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {H N Q D R a P M e q d J : ℕ} {A B : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}

theorem R5BadScale.z_mass (h : R5BadScale H N Q D R a) (hp : R4Physical H P M N B A)
    (hq : q ∈ r4Band Q) (hd : d ∈ r4Ds H D) (he : e ∈ r4Aux H N) (hc : (q*d).Coprime e)
    (ell : ℕ → ℕ → ℂ) :
    ‖r5Pairs H N R q d e A ell (r5BadZ M (q*d))‖ ≤
      (r5Integral*M/((Q:ℝ)*D)) * ((8*R*N/(r5Y H N Q D:ℝ)*((Real.log H)^a)⁻¹) *
       ∑ x ∈ r5BadCoords H N R q d e A, ‖r4ZeroTerm ell (fun n => (A n:ℂ)) d x‖^2) := by
  let T := r5BadCoords H N R q d e A
  let w := fun x => ‖r4ZeroTerm ell (fun n => (A n:ℂ)) d x‖
  let C := r5Integral*M/((Q:ℝ)*D)
  let K := 8*R*N/(r5Y H N Q D:ℝ)*((Real.log H)^a)⁻¹
  have hI := r5_integral_nonneg
  have hC : 0 ≤ C := by unfold C; positivity
  have hnorm : ‖(r5Integral:ℂ)*M/((q*d:ℕ):ℂ)‖ ≤ C := by
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hI,
      Complex.norm_natCast,Complex.norm_natCast]
    have hh : 0 < (Q:ℝ)*D := by exact_mod_cast Nat.mul_pos h.hQ h.hD
    exact div_le_div_of_nonneg_left (by positivity) hh (by exact_mod_cast r5_bad_base hq hd)
  have hsym := r5_symmetric_mass T (r5BadZRel (q*d) e) (r5_bad_z_symm _ _) w (fun _ => K)
    (h.z_fiber hp hq hd he)
  rw [← mul_sum] at hsym
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsym hC)
  rw [r5_bad_coords,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x hx => ?_)
  rw [sum_filter,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y hy => ?_)
  have heq : y.1 ≡ x.1 [MOD q*d*e] ↔ x.1 % (q*d)=y.1 % (q*d) ∧ x.1 % e=y.1 % e :=
    Nat.ModEq.comm.trans (Nat.modEq_and_modEq_iff_modEq_mul hc).symm
  have hw : 0 ≤ C * (w x * w y) := mul_nonneg hC (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  by_cases hg : r5IsGood x y
  · simp [r5BadZRel,r5BadZ,hg]
  by_cases h₁ : x.1 % e=y.1 % e
  case neg => simp [r5BadZRel,heq,h₁]
  by_cases h₂ : x.1 % (q*d)=y.1 % (q*d)
  case neg => simp [r5BadZRel,r5BadZ,heq,h₁,h₂,hg]
  simp only [r5BadZRel,r5BadZ,heq,h₁,h₂,hg,not_false_eq_true,and_true,
    ite_true,ite_false,norm_mul,norm_star]
  exact (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans_eq (mul_comm _ _)

theorem R5BadScale.z_energy (h : R5BadScale H N Q D R a) (hp : R4Physical H P M N B A)
    (hℓ : R4Lambda J D R H ell) (hd : d ∈ r4Ds H D) (q e : ℕ) :
    (∑ x ∈ r5BadCoords H N R q d e A, ‖r4ZeroTerm ell (fun n => (A n:ℂ)) d x‖^2) ≤
      ((N:ℝ)*(Real.log H)^527) *
        ((2*(Real.log H)^(2*r4ZeroLoss J)/R)*(d.divisors.card:ℝ)^(2*J)) := by
  have hA : (∑ n ∈ Ioc N (2*N), |A n|^2) ≤ (N:ℝ)*(Real.log H)^527 :=
    r4_L2 (j := 4) h.hN h.hNH (Ioc_subset_Ioc_left (Nat.zero_le N)) h.hL
      (fun n => |A n|) (fun n _ => hp.shortWeight n) (fun _ _ => abs_nonneg _)
  have hsub : r5BadCoords H N R q d e A ⊆ (Ioc N (2*N)) ×ˢ r4Rs H R :=
    (filter_subset _ _).trans (filter_subset _ _)
  have hL := Real.log_natCast_nonneg H
  have h₁ : 1+Real.log H ≤ (Real.log H)^2 := by nlinarith [h.hL]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul hA ((r4_lambda_mass hℓ h.hR h.hRH hd).trans ?_)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  · simp only [sum_product,r4ZeroTerm,mul_div_assoc,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      mul_pow,sum_mul,mul_sum]
    exact le_of_eq sum_comm
  · rw [pow_mul (Real.log H)]
    gcongr

def r5BadZPow (J : ℕ) := 527 + 2*r4ZeroLoss J

theorem R5BadScale.z_point (h : R5BadScale H N Q D R a) (hp : R4Physical H P M N B A)
    (hℓ : R4Lambda J D R H ell) (hq : q ∈ r4Band Q) (hd : d ∈ r4Ds H D)
    (he : e ∈ r4Aux H N) (hc : (q*d).Coprime e) :
    ‖r5Pairs H N R q d e A ell (r5BadZ M (q*d))‖ ≤
      (16*r5Integral*M*N^2/((Q:ℝ)*D*r5Y H N Q D) *
        (Real.log H)^r5BadZPow J * ((Real.log H)^a)⁻¹) * (d.divisors.card:ℝ)^(2*J) := by
  have hI := r5_integral_nonneg
  have hL := Real.log_natCast_nonneg H
  have hR := h.hR
  refine (h.z_mass hp hq hd he hc ell).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (h.z_energy hp hℓ hd q e) (by positivity)) (by positivity)).trans_eq ?_)
  rw [r5BadZPow,pow_add (Real.log H) 527]
  rw [div_eq_mul_inv _ (R:ℝ)]
  field_simp
  ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5BadZBound

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {H N Q D R a P M J : ℕ} {A B : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}

theorem R5BadScale.d_moment (h : R5BadScale H N Q D R a) (J : ℕ) :
    (∑ d ∈ r4Ds H D, (d.divisors.card:ℝ)^(2*J)) ≤ (D:ℝ)*(Real.log H)^r4EnergyPow J := by
  have hd : r4Ds H D ⊆ Ioc 0 (2*D) := by
    intro d hd
    obtain ⟨hm,ho,_⟩ := mem_filter.mp (mem_filter.mp hd).1
    exact mem_Ioc.mpr ⟨ho.pos,(mem_Ico.mp hm).2.le⟩
  simp_rw [Nat.mul_comm 2 J,pow_mul]
  exact r4_L2 h.hD h.hDH hd h.hL (fun d => (d.divisors.card:ℝ)^J)
    (fun _ _ => pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_left (by positivity) (one_le_two.trans h.hL)) _)
    (fun _ _ => by positivity)

theorem R5BadScale.z_sum (h : R5BadScale H N Q D R a) (hp : R4Physical H P M N B A)
    (hℓ : R4Lambda J D R H ell) :
    r5BadZCost H M N Q D R A ell ≤
      (32*r5Integral) * ((M:ℝ)*N^2/((Q:ℝ)*D)) *
      (Real.log H)^(r5BadZPow J+r4EnergyPow J) * ((Real.log H)^a)⁻¹ := by
  let C := 16*r5Integral*M*N^2/((Q:ℝ)*D*r5Y H N Q D) *
        (Real.log H)^r5BadZPow J * ((Real.log H)^a)⁻¹
  let E := r4ZeroE H N
  have h₀ := Real.log_natCast_nonneg H
  have hI := r5_integral_nonneg
  have hC : 0 ≤ C := by unfold C; positivity
  have he : 0 < E := r4_zero_e_pos (by have := h.hH; omega) N
  have hQ := h.hQ
  have hD := h.hD
  have hq : ((r4Band Q).card:ℝ) ≤ Q := by
    have hq' : (r4Band Q).card ≤ Q :=
      (card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega)
    exact_mod_cast hq'
  refine le_trans (b := ∑ _ ∈ r4Band Q, (2*(E:ℝ)*C) *
    ∑ d ∈ r4Ds H D, (d.divisors.card:ℝ)^(2*J)) ?_ ?_
  · unfold r5BadZCost r5Sum
    refine sum_le_sum fun q hq => ?_
    rw [mul_sum]
    refine sum_le_sum fun d hd => ?_
    refine (sum_le_sum fun e he =>
      h.z_point hp hℓ hq hd (mem_filter.mp he).1 (mem_filter.mp he).2).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_assoc (2*(E:ℝ))]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (card_filter_le _ _).trans (r5_bad_aux_card H N))
      (mul_nonneg hC (by positivity))
  · rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul hq (mul_le_mul_of_nonneg_left (h.d_moment J) (by positivity))
      (mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity))
      (Nat.cast_nonneg _)).trans_eq ?_
    unfold C r5Y
    rw [Nat.cast_mul,Nat.cast_mul,show r4ZeroE H N = E from rfl,
      pow_add (Real.log H) (r5BadZPow J)]
    field_simp
    ring

theorem r5_bad_z_bound : R5Bound r5BadZCost := by
  intro J P a
  let b := r5BadZPow J+r4EnergyPow J
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually (r5_bad_scale (b+(a+1))),
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht).eventually_ge_atTop
      (32*r5Integral)] with k hu hl H M N B A hp Q D R hs ell hℓ
  have h := hu P M N Q D R B A hp hs
  have hQ := h.hQ
  have hD := h.hD
  have hL : 0 < Real.log H := zero_lt_two.trans_le h.hL
  refine (h.z_sum hp hℓ).trans (le_trans (le_of_eq ?_) (r5_pay (H := H) M N Q D a hl hL))
  unfold r4V0
  rw [pow_add (Real.log H) b (a+1)]
  unfold b
  field_simp; rfl

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5MixScale

-/
section
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped SchwartzMap
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r5U (H : ℕ) := (H:ℝ)^(1/10000:ℝ)

theorem r5_u_pow (H j : ℕ) : r5U H ^ j = (H:ℝ)^((1/10000:ℝ)*(j:ℝ)) := by
  rw [r5U,Real.rpow_mul_natCast (by positivity)]

theorem r5_u_eq (H : ℕ) : r5U H ^ 10000 = (H:ℝ) := by
  rw [r5_u_pow];norm_num

theorem r5_u_large : Tendsto r5U atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10000)).comp tendsto_natCast_atTop_atTop

theorem r5_tau_small :
    ∀ᶠ H : ℕ in atTop, ∀ a : ℕ, 0 < a → a ≤ H^3 →
    (a.divisors.card:ℝ)*(3 + 2*Real.log a) ≤ r5U H := by
  obtain ⟨C,hC,ht⟩ := divisors_completion_loss (by norm_num : (0:ℝ)<1/60000)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/20000)).eventually_ge_atTop C),
    eventually_gt_atTop 0] with H hH hh a ha hl
  change C ≤ (H:ℝ)^((1:ℝ)/20000) at hH
  refine (ht a ha).trans ?_
  refine (mul_le_mul hH (Real.rpow_le_rpow (by positivity)
    (show (a:ℝ) ≤ (H:ℝ)^3 by exact_mod_cast hl) (by norm_num : (0:ℝ) ≤ 1/60000))
    (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_natCast_mul (by positivity),← Real.rpow_add (by positivity)]
  unfold r5U; norm_num

structure R5MixScale (H M N Q D R : ℕ) (U : ℝ) : Prop where
  big : 8 ≤ U
  base : U^10000 = (H:ℝ)
  long : (H:ℝ) ≤ U * ((M:ℝ)*N)
  upper : (N:ℝ) ≤ U^5000
  lower : U^3330 ≤ (N:ℝ)
  qlow : (N:ℝ) ≤ (Q:ℝ)*U^605
  qhigh : 2*Q ≤ N
  qr : (Q:ℝ)*R ≤ U^5600
  small : (D:ℝ) ≤ U
  bd : R5BadScale H N Q D R 0
  aux : 2*r4ZeroE H N ≤ N
  tau : ∀ a : ℕ, 0 < a → a ≤ H^3 → (a.divisors.card:ℝ)*(3 + 2*Real.log a) ≤ U
  log : 1+Real.log H ≤ U
  profile : ∀ b : ℝ, |b| ≤ U → 5*r5C r5Fourier b ≤ U^3
  tail : r5Tail 8000 (U^610) (U^10) ≤ 1/U^70000

theorem r5_mix_profile_large :
    ∀ᶠ U : ℝ in atTop, ∀ b : ℝ, |b| ≤ U → 5*r5C r5Fourier b ≤ U^3 := by
  filter_upwards [eventually_ge_atTop (5*r5C r5Fourier 1),eventually_ge_atTop 1] with U hu h1 b hb
  have h₀ := zero_le_one.trans h1
  have hb' : r5C r5Fourier b ≤ U * r5C r5Fourier 1 := by
    unfold r5C
    rw [abs_one,one_mul,mul_add]
    apply add_le_add
    · exact le_mul_of_one_le_left (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)) h1
    · rw [mul_left_comm U]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) (apply_nonneg _ _)
  calc
    _ ≤ U*(5*r5C r5Fourier 1) := (mul_le_mul_of_nonneg_left hb' (by norm_num : (0:ℝ) ≤ 5)).trans_eq (by ring)
    _ ≤ U*U := mul_le_mul_of_nonneg_left hu h₀
    _ ≤ _ := by rw [← sq];exact pow_le_pow_right₀ h1 (by decide)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5MixFinish

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def R5MixInput : Prop :=
  ∀ P : ℕ, ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
    ∀ (M N : ℕ) (B A : ℕ → ℝ), R4Physical H P M N B A →
    ∀ Q D R : ℕ, R4Scale H (r4X H N) Q D R →
    ∀ d ∈ r4Ds H D, ∀ e ∈ r4Aux H N, ∀ x ∈ r4ZeroCoords H N R 1 d e,
    ∀ y ∈ r4ZeroCoords H N R 1 d e,
      ‖r5MixFull H M Q d e A x y‖ ≤ (M:ℝ)/((Q:ℝ)*(D:ℝ)^2*(H:ℝ)^(1/10000:ℝ))

def r5MixPow (J : ℕ) := (2+2*r4ZeroLoss J)+r4EnergyPow J+530

theorem r5_mix_total {H P J M N Q D R : ℕ} {A B : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}
    (hp : R4Physical H P M N B A) (hℓ : R4Lambda J D R H ell)
    (h : R5BadScale H N Q D R 0) (hEN : 2*r4ZeroE H N ≤ N)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ d ∈ r4Ds H D, ∀ e ∈ r4Aux H N,
      ∀ x ∈ r4ZeroCoords H N R 1 d e, ∀ y ∈ r4ZeroCoords H N R 1 d e,
      ‖r5MixFull H M Q d e A x y‖ ≤ C) :
    r5MixedCost H M N Q D R A ell ≤ C*D*N^2*(Real.log H)^r5MixPow J := by
  have hL := Real.log_natCast_nonneg H
  rcases (r4Band Q).eq_empty_or_nonempty with hq|hq
  · simp only [r5MixedCost,r5Sum,hq,sum_empty]
    positivity
  rw [r5_mix_sum _ _ _ _ _ _ hq]
  let G (e : ℕ) := ∑ u ∈ range e, r5RowMass N A e u ^ 2
  let c := (Real.log H)^(2+2*r4ZeroLoss J)
  have hc : 0 ≤ c := by unfold c; positivity
  have hg (e : ℕ) : 0 ≤ G e := sum_nonneg fun _ _ => sq_nonneg _
  refine le_trans (b := C * (c * ∑ d ∈ r4Ds H D, (d.divisors.card:ℝ)^(2*J)) *
      (∑ e ∈ r4Aux H N, G e)) ?_ ?_
  · rw [mul_sum (a := c),mul_sum (a := C),sum_mul]
    refine sum_le_sum fun d hd => ?_
    rw [mul_sum]
    refine sum_le_sum fun e he => ?_
    exact (Complex.re_le_norm _).trans
      ((r5_pairs_le (r4_aux_pos he) H N R 1 d A ell _ hC (hf d hd e he)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (r5_lambda_l1_sq hℓ h.hR h.hRH hd h.hL) hC) (hg e)))
  · have hH : 0 < H := by have := h.hH; omega
    refine (mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h.d_moment J) hc) hC)
      (r5_aux_row_energy hp hH h.hL hEN) (sum_nonneg fun _ _ => hg _)
      (by positivity)).trans_eq ?_
    unfold c r5MixPow
    rw [pow_add (Real.log H) ((2+2*r4ZeroLoss J)+r4EnergyPow J) 530,
      pow_add (Real.log H) (2+2*r4ZeroLoss J) (r4EnergyPow J)]
    ring

theorem r5_mixed_of_input (h : R5MixInput) : R5Bound r5MixedCost := by
  intro J P a
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [h P,ht.eventually (r5_bad_scale 0),ht.eventually r5_energy_ranges,
    hn.eventually (abl_eventually_logPower_mul_le_rpow (r5MixPow J+a)
      (C := 1) (η := 1/10000) (by norm_num) (by norm_num))]
      with k hf hb hr hl H M N B A hp Q D R hs ell hℓ
  have h₀ : R5BadScale H N Q D R 0 := hb P M N Q D R B A hp hs
  have hEN := (hr P M N Q D R B A hp hs).1
  have hQ := hs.qpos
  have hD := hs.dpos
  have hL : 0 < Real.log H := zero_lt_two.trans_le h₀.hL
  change 1 * (Real.log H)^(r5MixPow J+a) ≤ (H:ℝ)^(1/10000:ℝ) at hl
  rw [one_mul,pow_add] at hl
  refine (r5_mix_total hp hℓ h₀ hEN (by positivity) (hf M N B A hp Q D R hs)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (mul_le_mul_of_nonneg_left hl (by positivity))) (Nat.cast_nonneg _))
      (sq_nonneg _)) (by positivity)).trans_eq ?_
  unfold r4V0
  field_simp

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5MixEndDefs

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def R5MixTailNum : Prop :=
  ∀ (H M N Q D R r : ℕ) (U : ℝ), R5MixScale H M N Q D R U → 0 < M → M ≤ H →
    r ∈ r4Rs H R → Q * ((r:ℝ)*r5Tail 8000 (U^610) (U^10)) ≤
      (M:ℝ)/((Q:ℝ)*(D:ℝ)^2*U)/2

def R5MixFreqNum : Prop :=
  ∀ (H M N Q D R n d a : ℕ) (U : ℝ), R5MixScale H M N Q D R U →
    0 < M → M ≤ H → n ∈ Ioc N (2*N) → d ∈ r4Ds H D → 0 < a → a ≤ H^3 →
    (M:ℝ)/d * (∑ t ∈ r5Frequencies (U^620),
      (5*r5C r5Fourier ((H:ℝ)/((M:ℝ)*n))/(Q:ℝ)^2) * r5Prefix n d a (2*Q) t) ≤
      (M:ℝ)/((Q:ℝ)*(D:ℝ)^2*U)/2

def R5MixPartialInput : Prop :=
  ∀ (k P M N Q D R : ℕ) (B A : ℕ → ℝ) (U : ℝ),
    R4Physical (2^k) P M N B A → R5MixScale (2^k) M N Q D R U →
    ∀ d ∈ r4Ds (2^k) D, ∀ e ∈ r4Aux (2^k) N, ∀ x ∈ r4ZeroCoords (2^k) N R 1 d e,
    ∀ y ∈ r4ZeroCoords (2^k) N R 1 d e, A x.1 ≠ 0 →
    ‖∑ q ∈ Ico Q (2*Q), r5MaskMix (2^k) M x.1 d x.2 (2*e*y.1) q‖ ≤
      (M:ℝ)/((Q:ℝ)*(D:ℝ)^2*U)

def R5MixScaleInput : Prop :=
  ∀ P : ℕ, ∀ᶠ H : ℕ in atTop, ∀ (M N Q D R : ℕ) (B A : ℕ → ℝ),
    R4Physical H P M N B A → R4Scale H (r4X H N) Q D R →
    R5MixScale H M N Q D R (r5U H)

theorem r5_mix_input_of_partial (h : R5MixPartialInput) (hs : R5MixScaleInput) :
    R5MixInput := by
  intro P
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually (hs P)] with k hh H M N B A hp Q D R hq d hd e he x hx y hy
  by_cases ha : A x.1 = 0
  · simp only [r5MixFull,r5MixPartial,if_pos ha,sum_const_zero,norm_zero]
    positivity
  · simp only [r5MixFull,r5MixPartial,if_neg ha]
    exact h k P M N Q D R B A (r5U H) hp (hh M N Q D R B A hp hq) d hd e he x hx y hy ha

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5MixPower

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r5_mix_tail_large :
    ∀ᶠ U : ℝ in atTop, r5Tail 8000 (U^610) (U^10) ≤ 1/U^70000 := by
  filter_upwards [eventually_ge_atTop (r5Tail 8000 1 1),eventually_ge_atTop 1] with U hu h1
  have h₀ := zero_lt_one.trans_le h1
  have h : r5Tail 8000 (U^610) (U^10) = r5Tail 8000 1 1 * U^610 / U^80000 := by
    unfold r5Tail r3TailCost
    rw [← pow_mul,one_pow,div_one]
    norm_num only [Nat.reduceMul]
    ring
  rw [h]
  calc
    _ ≤ U * U^610 / U^80000 := by gcongr
    _ = U^611 / U^80000 := by rw [mul_comm,pow_succ U 610]
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
      exact pow_le_pow_right₀ h1 (by decide)

private theorem r5_mix_cancel {u q d r n p s t : ℝ} (hu : 8 ≤ u) (hd : d ≤ u)
    (hr : r*n ≤ s) (h : p ≤ 8*q*d*r) (hp : 0 < p) (hd₀ : 0 ≤ d) (hn : 0 ≤ n)
    (hr₀ : 0 ≤ r) (hq : 0 ≤ q) (he : u*u*s=p*t) : n ≤ q*t := by
  have hu₀ : 0 ≤ u := by linarith
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ 8*q*d*r*n := mul_le_mul_of_nonneg_right h hn
    _ = 8*q*d*(r*n) := by ring
    _ ≤ u*q*u*s := by gcongr
    _ = _ := by linear_combination q * he

theorem r5_mix_q_lower {Q D R N : ℕ} {U : ℝ} (hu : 8 ≤ U) (hd : (D:ℝ) ≤ U)
    (hr : (R:ℝ)*N ≤ U^5602) (h : U^4999 ≤ 8*(Q:ℝ)*D*R) :
    (N:ℝ) ≤ Q*U^605 := by
  have h₀ : 0 < U := by linarith
  have step (i j k : ℕ) (hij : i+2 = j+k) (hr' : (R:ℝ)*N ≤ U^i) (h' : U^j ≤ 8*(Q:ℝ)*D*R) :
      (N:ℝ) ≤ Q*U^k := by
    refine r5_mix_cancel hu hd hr' h' (by positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_
    rw [← pow_add,← hij,pow_add];ring
  exact step 5602 4999 605 (by decide) hr h

theorem r5_mix_sizes {H Q D R N : ℕ} (hh : 1 < (H:ℝ)) (hu : 8 ≤ r5U H)
    (hn : 0 < N) (hv : 333/1000 ≤ Real.log N / Real.log H)
    (hs : R4Scale H (r4X H N) Q D R) :
    r5U H^3330 ≤ (N:ℝ) ∧ (Q:ℝ)*R ≤ r5U H^5600 ∧
    (D:ℝ) ≤ r5U H ∧ (N:ℝ) ≤ Q*r5U H^605 := by
  have hH := zero_lt_one.trans hh
  let ν := Real.log N / Real.log H
  let x := r4X H N
  have hn' : (H:ℝ)^ν = N := Real.rpow_logb hH hh.ne' (by positivity)
  have hd : (D:ℝ) ≤ r5U H := hs.dmax.trans (Real.rpow_le_rpow_of_exponent_le hh.le (by norm_num))
  have hr : (R:ℝ)*N ≤ r5U H^5602 := by
    rw [r5_u_pow,← hn']
    refine (mul_le_mul_of_nonneg_right hs.rmax (by positivity)).trans ?_
    rw [← Real.rpow_add hH]
    apply Real.rpow_le_rpow_of_exponent_le hh.le
    change 14/25-hbSplit ν+ν ≤ _
    unfold hbSplit
    split <;> norm_num <;> linarith
  have hl : r5U H^4999 ≤ 8*(Q:ℝ)*D*R := by
    rw [r5_u_pow]
    exact (Real.rpow_le_rpow_of_exponent_le hh.le (by norm_num : (1/10000:ℝ)*(4999:ℕ) ≤ 49999/100000)).trans hs.lower.le
  refine ⟨?_,?_,hd,r5_mix_q_lower hu hd hr hl⟩
  · rw [r5_u_pow,← hn']
    exact Real.rpow_le_rpow_of_exponent_le hh.le (by norm_num;exact hv)
  · refine (mul_le_mul hs.qmax hs.rmax (by positivity) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hH,add_sub_cancel,r5_u_pow]
    norm_num

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5MixRegime

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r5_mix_scale (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (M N Q D R : ℕ) (B A : ℕ → ℝ),
    R4Physical H P M N B A → R4Scale H (r4X H N) Q D R →
    R5MixScale H M N Q D R (r5U H) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [r5_u_large.eventually_ge_atTop 8,r5_u_large.eventually r5_mix_profile_large,
    r5_u_large.eventually r5_mix_tail_large,r5_tau_small,r5_bad_scale 0,r5_energy_ranges,
    ht.eventually (abl_eventually_logPower_mul_le_rpow P (C := 4) (η := 1/10000)
      (by norm_num) (by norm_num)),
    ht.eventually (abl_eventually_logPower_mul_le_rpow 1 (C := 2) (η := 1/10000)
      (by norm_num) (by norm_num)),
    ht.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/1000000)).eventually_ge_atTop 2),
    r4_zero_scales] with H hu hC hT hτ hb he hpw hlg hz h₁ M N Q D R B A hp hs
  have h := hb P M N Q D R B A hp hs
  have hh : 1 < (H:ℝ) := by exact_mod_cast (show 1 < H by have := h.hH;omega)
  obtain ⟨hl,hqr,hd,hq⟩ := r5_mix_sizes hh hu h.hN hp.exponent.1 hs
  have hN : (N:ℝ) ≤ r5U H^5000 := by rw [r5_u_pow];norm_num;exact hp.half
  have hQ : 2*Q ≤ N := by
    have hw := (h₁ N Q D R h.hN hp.exponent hs).1
    have hg := Nat.le_mul_of_pos_right Q hs.dpos
    have hf := Nat.le_mul_of_pos_right (Q*D) (r4_zero_e_pos (zero_lt_one.trans
      (show 1 < H by exact_mod_cast hh)) N)
    have hl' : Q*D*r4ZeroE H N*2 ≤ N :=
      by exact_mod_cast (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)).trans hw
    omega
  have hx : (H:ℝ) ≤ r5U H*((M:ℝ)*N) := calc
    _ ≤ 4*(M:ℝ)*N*(Real.log H)^P := hp.lower
    _ = 4*(Real.log H)^P*((M:ℝ)*N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpw (by positivity)
  have hv : 1+Real.log H ≤ r5U H := by
    change 2*(Real.log H)^1 ≤ r5U H at hlg
    rw [pow_one] at hlg
    linarith [h.hL]
  exact ⟨hu,r5_u_eq H,hx,hN,hl,hq,hQ,hqr,hd,h,(he P M N Q D R B A hp hs).1,hτ,hv,hC,hT⟩

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5MixTiny

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

private theorem r5_tiny {m q d r u x : ℝ} (hx : 2 ≤ x) (hm : 1 ≤ m) (hq : 0 < q)
    (hd : 0 < d) (hr : 0 ≤ r) (hu : 0 < u) (h₁ : q ≤ x) (h₂ : d ≤ x)
    (h₃ : u ≤ x) (h₄ : r ≤ x) :
    q*(r*(1/x^7)) ≤ m/(q*d^2*u)/2 := by
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  rw [← mul_div_assoc,← mul_div_assoc,div_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ x*(x*1)*(x*x^2*x*x) := by gcongr
    _ = x^7 := by ring
    _ ≤ _ := le_mul_of_one_le_left (by positivity) hm

theorem r5_mix_tail_num : R5MixTailNum := by
  intro H M N Q D R r U h hm _ hr
  have hU : 1 ≤ U := by linarith [h.big]
  have hH := h.bd.hH
  have hq := h.bd.hQ
  have hd := h.bd.hD
  have hQ : Q ≤ H := by have := h.qhigh;have := h.bd.hNH;omega
  have hD : D ≤ H := by have := h.bd.hDH;omega
  have hrH := (r4_zero_r_range hr).2.2.trans h.bd.hRH
  have hu : U ≤ (H:ℝ) := by rw [← h.base];exact le_self_pow₀ hU (by decide)
  have he : U^70000 = (H:ℝ)^7 := by rw [← h.base,← pow_mul]
  have ht := h.tail
  rw [he] at ht
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg r))
    (Nat.cast_nonneg Q)).trans ?_
  exact r5_tiny (by exact_mod_cast (show 2 ≤ H by omega)) (by exact_mod_cast hm)
    (by positivity) (by positivity) (by positivity) (by linarith) (by exact_mod_cast hQ)
    (by exact_mod_cast hD) hu (by exact_mod_cast hrH)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5MixFreq

-/
section
open Finset Filter ArithmeticFunction
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r5_mix_count {U : ℝ} (hu : 8 ≤ U) :
    ((r5Frequencies (U^620)).card:ℝ) ≤ U^621 := by
  have hu₀ : 0 < U := by linarith
  have h : r5Frequencies (U^620) = r3SignedFrequencies ⌊U^620⌋₊ := by
    unfold r5Frequencies r3SignedFrequencies
    rw [Int.natCast_floor_eq_floor (by positivity)]
  rw [h,r3_card_freq,Nat.cast_mul,Nat.cast_ofNat,pow_succ' U 620]
  exact mul_le_mul (by linarith) (Nat.floor_le (by positivity)) (by positivity) hu₀.le

theorem r5_mix_gcd {U : ℝ} (hu : 8 ≤ U) {t : ℤ} (ht : t ∈ r5Frequencies (U^620)) (n : ℕ) :
    Real.sqrt (n.gcd t.natAbs) ≤ U^310 := by
  have hu₀ : 0 < U := by linarith
  obtain ⟨ht₀,ht⟩ := mem_erase.mp ht
  obtain ⟨hl,hr⟩ := mem_Icc.mp ht
  have h₁ : (t.natAbs:ℤ) ≤ ⌊U^620⌋ := by omega
  have h₂ := Nat.le_of_dvd (Int.natAbs_pos.mpr ht₀) (Nat.gcd_dvd_right n t.natAbs)
  apply (Real.sqrt_le_iff).mpr
  rw [← pow_mul]
  refine ⟨by positivity, (Nat.cast_le.mpr h₂).trans ?_⟩
  exact (show (t.natAbs:ℝ) ≤ (⌊U^620⌋:ℤ) by rw [← Int.cast_natCast];exact Int.cast_le.mpr h₁).trans (Int.floor_le _)

private theorem r5_mix_nroot {U N n : ℝ} (hu : 8 ≤ U) (hn : 0 < N)
    (hl : U^3330 ≤ N) (hh : n ≤ 2*N) : Real.sqrt n ≤ U*N/U^1665 := by
  have hu₀ : 0 < U := by linarith
  refine (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
  rw [div_pow,← pow_mul,le_div_iff₀ (by positivity)]
  calc
    _ ≤ 2*N*N := mul_le_mul hh hl (by positivity) (by positivity)
    _ = 2*N^2 := by ring
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

private theorem r5_pay_prefix {U N Q : ℝ} (hu : 8 ≤ U) (h : N ≤ Q*U^605) :
    1 * (U^2 * (U * (U * U^310 * (U*N/U^1665)))) ≤ Q / U^745 := by
  have hu₀ : 0 < U := by linarith
  calc
    _ ≤ 1 * (U^2 * (U * (U * U^310 * (U*(Q*U^605)/U^1665)))) := by gcongr
    _ = _ := by field_simp

theorem R5MixScale.initialSegment {H M N Q D R n d a : ℕ} {U : ℝ}
    (h : R5MixScale H M N Q D R U) (hn : n ∈ Ioc N (2*N))
    (hd : d ∈ r4Ds H D) (ha : 0 < a) (ha' : a ≤ H^3)
    {t : ℤ} (ht : t ∈ r5Frequencies (U^620)) :
    r5Prefix n d a (2*Q) t ≤ Q / U^745 := by
  have hu : 0 < U := by linarith [h.big]
  have hd₁ : 1 ≤ (d.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (mem_filter.mp (mem_filter.mp hd).1).2.1.pos
  have hn₀ := h.bd.hN.trans (mem_Ioc.mp hn).1
  have hnH := (mem_Ioc.mp hn).2.trans h.bd.hNH
  have hh : H ≤ H^3 := Nat.le_self_pow (by decide) _
  have hc : (a.divisors.card:ℝ) ≤ U := by
    have hl := Real.log_natCast_nonneg a
    exact (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ 3+2*Real.log a)).trans
      (h.tau a ha ha')
  have hq := h.bd.hQ
  have hqH : 2*Q ≤ H := h.qhigh.trans ((mem_Ioc.mp hn).1.le.trans hnH)
  have hl := Real.log_le_log (by positivity : (0:ℝ)<↑(2*Q:ℕ))
    (show ((2*Q:ℕ):ℝ) ≤ H by exact_mod_cast hqH)
  have hL := Real.log_natCast_nonneg (2*Q)
  have hl' := (add_le_add_right hl (1:ℝ)).trans h.log
  have hN := h.bd.hN
  have hs := r5_mix_nroot h.big (by positivity : (0:ℝ)<N) h.lower
    (show (n:ℝ) ≤ 2*N by exact_mod_cast (mem_Ioc.mp hn).2)
  have hw : r5Weil n t ≤ U * U^310 * (U*N/U^1665) := by
    have hl₀ := Real.log_natCast_nonneg n
    rw [r5Weil,← mul_assoc,← mul_assoc,mul_comm (3 + 2*Real.log n)]
    exact mul_le_mul (mul_le_mul (h.tau n hn₀ (hnH.trans hh)) (r5_mix_gcd h.big ht n)
      (by positivity) hu.le) hs (by positivity) (by positivity)
  unfold r5Prefix
  refine le_trans ?_ (r5_pay_prefix h.big h.qlow)
  have hw₀ := r5_weil_nn n t
  exact mul_le_mul (inv_le_one_of_one_le₀ hd₁)
    (mul_le_mul (pow_le_pow_left₀ (by positivity) hl' _) (mul_le_mul hc hw hw₀ hu.le)
      (by positivity) (by positivity)) (by positivity) zero_le_one

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5MixEnd

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

theorem r5_mix_two {H : ℕ} (hl : 2 ≤ Real.log H) : 2 ∈ r3Primes H := by
  let L := Real.log H
  have hL : 1 < L := one_lt_two.trans_le hl
  have hL₀ := zero_lt_one.trans hL
  have hu := Real.log_pos hL
  have h : Real.log L ≤ Real.sqrt L := by
    have h₁ := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.sqrt L/2)
    rw [Real.log_div (by positivity) (by norm_num),Real.log_sqrt hL₀.le] at h₁
    linarith only [h₁,Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hw : 1 ≤ L/(Real.log L)^2 := (one_le_div (by positivity)).mpr
    ((pow_le_pow_left₀ hu.le h 2).trans_eq (Real.sq_sqrt hL₀.le))
  refine Nat.mem_primesLE.mpr ⟨Nat.le_floor ?_,Nat.prime_two⟩
  change ((2:ℕ):ℝ) ≤ Real.exp (L/(Real.log L)^2)
  rw [Nat.cast_ofNat]
  exact le_trans (by linarith only [hw]) (Real.add_one_le_exp _)

variable {H M N Q D R d e q r v : ℕ} {U : ℝ}

private theorem r5_mix_cancel_right {p x y : ℝ} (hp : 0 < p) (h : x*p ≤ y*p) : x ≤ y :=
  le_of_mul_le_mul_right h hp

theorem R5MixScale.m_lower (h : R5MixScale H M N Q D R U) : U^4999 ≤ (M:ℝ) := by
  have hU : 0 < U := lt_of_lt_of_le (by norm_num : (0:ℝ) < 8) h.big
  have step (i j : ℕ) (hb : U^(i+(j+1)) = (H:ℝ)) (hn : (N:ℝ) ≤ U^j) :
      U^i ≤ (M:ℝ) := by
    refine r5_mix_cancel_right (pow_pos hU (j+1)) ?_
    calc
      U^i * U^(j+1) = (H:ℝ) := by rw [← pow_add]; exact hb
      _ ≤ U * ((M:ℝ)*N) := h.long
      _ ≤ U * ((M:ℝ)*U^j) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)) hU.le
      _ = (M:ℝ)*U^(j+1) := by rw [pow_succ' U j,mul_left_comm]
  exact step 4999 5000 h.base h.upper

theorem R5MixScale.x_bound (h : R5MixScale H M N Q D R U) (hm : 0 < M)
    (hd : d ∈ r4Ds H D) (hr : r ∈ r4Rs H R) (hq : q ∈ Ico Q (2*Q)) :
    ((q*d*r:ℕ):ℝ)/M ≤ U^610 := by
  have hU : 1 ≤ U := le_trans (by norm_num : (1:ℝ) ≤ 8) h.big
  have h₀ := zero_lt_one.trans_le hU
  rw [div_le_iff₀ (by positivity : 0 < (M:ℝ))]
  have hd' := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hd).1).1).2.le
  have hqr : q*d*r ≤ 8*D*(Q*R) :=
    (Nat.mul_le_mul (Nat.mul_le_mul (mem_Ico.mp hq).2.le hd') (r4_zero_r_range hr).2.2).trans_eq
      (by ring)
  calc
    _ ≤ 8*(D:ℝ)*((Q:ℝ)*R) := by exact_mod_cast hqr
    _ ≤ U*U*U^5600 := mul_le_mul (mul_le_mul h.big h.small (Nat.cast_nonneg _) h₀.le)
      h.qr (by positivity) (by positivity)
    _ = U^5602 := by rw [← sq,← pow_add]
    _ ≤ U^610*U^4999 := by rw [← pow_add]; exact pow_le_pow_right₀ hU (by decide)
    _ ≤ _ := mul_le_mul_of_nonneg_left h.m_lower (by positivity)

theorem R5MixScale.mask_range (h : R5MixScale H M N Q D R U)
    (he : e ∈ r4Aux H N) (hv : v ∈ Ioc N (2*N)) : 0 < 2*e*v ∧ 2*e*v ≤ H^3 := by
  have he₀ := r4_aux_pos he
  have heH := ((r4_zero_aux_mem he).2.trans h.aux).trans
    ((show N ≤ 2*N by omega).trans h.bd.hNH)
  have hvH := (mem_Ioc.mp hv).2.trans h.bd.hNH
  have hv₀ := h.bd.hN.trans (mem_Ioc.mp hv).1
  have hh : 2 ≤ H := le_trans (by decide : 2 ≤ 6) h.bd.hH
  exact ⟨by positivity,(Nat.mul_le_mul (Nat.mul_le_mul hh heH) hvH).trans_eq (by ring)⟩

theorem r5_mix_partial_of_num (ht : R5MixTailNum) (hf : R5MixFreqNum) : R5MixPartialInput := by
  intro k P M N Q D R B A U hp h d hd e he x hx y hy ha
  let H := (2:ℕ)^k
  have hm := hp.short.trans hp.order
  have hm₀ : 0 < M := by omega
  have hmH := (Nat.le_mul_of_pos_right M h.bd.hN).trans hp.upper
  obtain ⟨hn,hr⟩ := mem_product.mp (mem_filter.mp hx).1
  have hn₀ := h.bd.hN.trans (mem_Ioc.mp hn).1
  have hno : Odd x.1 := Nat.not_even_iff_odd.mp
    (fun hc => hp.rough x.1 ha 2 (r5_mix_two h.bd.hL) (even_iff_two_dvd.mp hc))
  have hd₀ := (mem_filter.mp (mem_filter.mp hd).1).2.1
  have hcm : ∀ q, q.Coprime (2*e*y.1) → H.Coprime (q*d) := by
    intro q hq
    have ho := Nat.coprime_two_right.mp
      (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp hq).1).1
    exact (ho.mul hd₀).coprime_two_left.pow_left k
  obtain ⟨ha₀,haH⟩ := h.mask_range he (mem_product.mp (mem_filter.mp hy).1).1
  have hU : 0 < U := lt_of_lt_of_le (by norm_num : (0:ℝ) < 8) h.big
  have hq := h.qhigh.trans (mem_Ioc.mp hn).1.le
  refine (r5_mix_partial_bound (H := H) hm₀ hn₀ h.bd.hQ (r4_zero_r_range hr).1 hd₀.pos
    (hno.coprime_two_left.pow_left k) hcm ha₀ hq 8000
    (fun _ hq => h.x_bound hm₀ hd hr hq) (pow_pos hU 10)
    (show U^10 * U^610 ≤ U^620 by rw [← pow_add])).trans ?_
  exact (add_le_add (ht H M N Q D R x.2 U h hm₀ hmH hr)
    (hf H M N Q D R x.1 d (2*e*y.1) U h hm₀ hmH hn hd ha₀ haH)).trans_eq (add_halves _)

theorem r5_mixed_of_num (ht : R5MixTailNum) (hf : R5MixFreqNum) (hs : R5MixScaleInput) :
    R5Bound r5MixedCost :=
  r5_mixed_of_input (r5_mix_input_of_partial (r5_mix_partial_of_num ht hf) hs)

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5BadSDefs

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

def r5BadNs (N : ℕ) (A : ℕ → ℝ) := (Ioc N (2*N)).filter fun n => A n ≠ 0

def r5BadNDiv (H N l m : ℕ) (A : ℕ → ℝ) :=
  (r5BadNs N A).filter fun n => l ∣ ablShiftedDivisorArgument H (m*n)

def r5BadJoint (H N R q d e m : ℕ) (A : ℕ → ℝ) :=
  (r5BadCoords H N R q d e A).filter (fun x => m*x.1 ≡ H [MOD q*d*x.2])

def r5BadRs (H N R q d e m : ℕ) (A : ℕ → ℝ) (n : ℕ) :=
  (r4Rs H R).filter fun r => (n,r) ∈ r5BadJoint H N R q d e m A

def r5BadU (H J m : ℕ) (A : ℕ → ℝ) (n : ℕ) :=
  |A n| * ((ablShiftedDivisorArgument H (m*n)).divisors.card:ℝ)^(2*J+1)

def r5BadSRel (H m l e : ℕ) (n v : ℕ) : Prop :=
  n.Coprime (l*e) ∧ v.Coprime (l*e) ∧ v ≡ n [MOD l*e] ∧
    (¬v.Coprime n ∨ ∃ p, p ∈ (ablShiftedDivisorArgument H (m*n)).primeFactors ∧
      p ∈ (ablShiftedDivisorArgument H (m*v)).primeFactors ∧
      ablRoughPrimeBound H < p ∧ v ≡ n [MOD l*e*p])

noncomputable instance (H m l e : ℕ) : DecidableRel (r5BadSRel H m l e) :=
  fun _ _ => Classical.propDecidable _

theorem r5_bad_s_symm (H m l e n v : ℕ) : r5BadSRel H m l e n v ↔ r5BadSRel H m l e v n := by
  simp only [r5BadSRel,Nat.ModEq.comm (a := v) (b := n), Nat.coprime_comm (n := v) (m := n)]
  aesop

variable {H k D N R q d e m n v r s M P J : ℕ} {A B : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}

theorem r5_shift_dvd {a u q : ℕ} (h : u ≡ a [MOD q]) :
    q ∣ ablShiftedDivisorArgument a u := by
  obtain ⟨k,hk⟩ := dvd_neg.mpr (Nat.modEq_iff_dvd.mp h)
  refine ⟨k.natAbs,?_⟩
  simpa only [ablShiftedDivisorArgument,neg_sub,Int.natAbs_mul,Int.natAbs_natCast] using
    congrArg Int.natAbs hk

theorem r5_bad_product (hp : R4Physical H P M N B A) (hm : m ∈ r5MS M)
    (hn : n ∈ r5BadNs N A) : m*n ∈ Ioc 0 (6*H) := by
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hm
  obtain ⟨h₃,h₄⟩ := mem_Ioc.mp (mem_filter.mp hn).1
  exact mem_Ioc.mpr ⟨Nat.mul_pos h₁ (by omega), (Nat.mul_le_mul h₂ h₄).trans
    ((le_of_eq (show 3*M*(2*N) = 6*(M*N) by ring)).trans (Nat.mul_le_mul_left _ hp.upper))⟩

theorem r5_bad_shift_pos (hp : R4Physical (2^k) P M N B A) (h₂ : 2 ∈ r3Primes (2^k))
    (m : ℕ) (hn : n ∈ r5BadNs N A) : 0 < ablShiftedDivisorArgument (2^k) (m*n) := by
  have h₁ := (mem_Ioc.mp (mem_filter.mp hn).1).1
  have ho : Odd n := Nat.not_even_iff_odd.mp
    (fun h => hp.rough n (mem_filter.mp hn).2 2 h₂ (even_iff_two_dvd.mp h))
  simpa only [ablShiftedDivisorArgument,Nat.cast_mul] using
    abl_dyadic_shiftedProduct_natAbs_pos k m n (by have := hp.short; omega) ho

theorem r5_bad_joint_mem {x : ℕ × ℕ} (hx : x ∈ r5BadJoint H N R q d e m A) :
    x.1 ∈ r5BadNDiv H N (q*d) m A ∧ x.2 ∈ r4Rs H R ∧
    x.1.Coprime (q*d*e) ∧ x.2.Coprime e ∧ m*x.1 ≡ H [MOD q*d*x.2] := by
  obtain ⟨hx,hm⟩ := mem_filter.mp hx
  obtain ⟨hx,ha⟩ := mem_filter.mp hx
  obtain ⟨hx,he,hr,hc⟩ := mem_filter.mp hx
  obtain ⟨hn,hx⟩ := mem_product.mp hx
  exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hn,ha⟩,(dvd_mul_right _ _).trans (r5_shift_dvd hm)⟩,
    hx,Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_mul_iff_right.mp hc).1,he⟩,
    (Nat.coprime_mul_iff_left.mp hr).2,hm⟩

theorem r5_bad_joint_reindex (H N R q d e m : ℕ) (A : ℕ → ℝ) (F : ℕ × ℕ → ℂ) :
    (∑ x ∈ r5BadJoint H N R q d e m A, F x) =
    ∑ n ∈ r5BadNDiv H N (q*d) m A, ∑ r ∈ r5BadRs H N R q d e m A n, F (n,r) := by
  let U := r5BadNDiv H N (q*d) m A ×ˢ r4Rs H R
  let V := r5BadJoint H N R q d e m A
  have hu : V ⊆ U := fun x hx => mem_product.mpr
    ⟨(r5_bad_joint_mem hx).1,(r5_bad_joint_mem hx).2.1⟩
  have he : V = U.filter (fun x => x ∈ V) := by
    ext x
    exact ⟨fun h => mem_filter.mpr ⟨hu h,h⟩,fun h => (mem_filter.mp h).2⟩
  change (∑ x ∈ V, F x) = _
  rw [he,sum_filter]
  simp only [U,V,r5BadRs,sum_filter,sum_product]

theorem r5_bad_r_mass (hp : R4Physical (2^k) P M N B A) (h₂ : 2 ∈ r3Primes (2^k))
    (hℓ : R4Lambda J D R (2^k) ell) (hd : d ∈ r4Ds (2^k) D)
    (hn : n ∈ r5BadNDiv (2^k) N (q*d) m A) (e : ℕ) :
    (∑ r ∈ r5BadRs (2^k) N R q d e m A n, ‖(A n:ℂ)*ell d r‖) ≤ r5BadU (2^k) J m A n := by
  let t := ablShiftedDivisorArgument (2^k) (m*n)
  have ht : t ≠ 0 := (r5_bad_shift_pos hp h₂ m (mem_filter.mp hn).1).ne'
  have hd' : d ∣ t := (dvd_mul_left _ _).trans (mem_filter.mp hn).2
  have hh {u : ℕ} (hu : u ∣ t) : (u.divisors.card:ℝ)^J ≤ (t.divisors.card:ℝ)^J :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd ht hu)) _
  have hs : r5BadRs (2^k) N R q d e m A n ⊆ t.divisors := by
    intro r hr
    have hj := (r5_bad_joint_mem (mem_filter.mp hr).2).2.2.2.2
    exact Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans (r5_shift_dvd hj),ht⟩
  refine le_trans (b := ∑ _ ∈ r5BadRs (2^k) N R q d e m A n, |A n| *
      ((t.divisors.card:ℝ)^J * (t.divisors.card:ℝ)^J)) ?_ ?_
  · refine sum_le_sum fun r hr => ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hℓ d hd r (mem_filter.mp hr).1).trans
      (mul_le_mul (hh hd') (hh (Nat.dvd_of_mem_divisors (hs hr))) (by positivity)
        (by positivity))) (abs_nonneg _)
  · rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (by positivity)).trans_eq ?_
    change _ = |A n| * (t.divisors.card:ℝ)^(2*J+1)
    rw [pow_succ _ (2*J),Nat.mul_comm 2 J,pow_mul]
    ring

end
end Goldbach.Dyadic2k.HighModulus
end

/- Source module R5BadSRel

-/
section
open Finset Filter
namespace Goldbach.Dyadic2k.HighModulus
noncomputable section

variable {H k M N Q D R a P m n v q d e l r s : ℕ} {A B : ℕ → ℝ}

theorem r5_bad_cancel {c : ℕ} (ha : H.Coprime c)
    (h₁ : m*n ≡ H [MOD c]) (h₂ : m*v ≡ H [MOD c]) : v ≡ n [MOD c] := by
  have hc : (m*n).Coprime c := h₁.gcd_eq.trans ha.gcd_eq_one
  have hm := (Nat.coprime_mul_iff_left.mp hc).1
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h₂.trans h₁.symm)
  simp only [Nat.cast_mul] at he
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  exact ((ZMod.isUnit_iff_coprime m c).mpr hm).mul_left_cancel he

theorem r5_bad_s_rel (hp : R4Physical (2^k) P M N B A) (h₂ : 2 ∈ r3Primes (2^k))
    (ho : Odd (q*d)) (hc : (q*d).Coprime e)
    (hr : r ∈ r5BadRs (2^k) N R q d e m A n) (hs : s ∈ r5BadRs (2^k) N R q d e m A v)
    (he : n % e = v % e) (hb : ¬r5IsGood (n,r) (v,s)) :
    r5BadSRel (2^k) m (q*d) e n v := by
  obtain ⟨hn,hr',hnc,hre,h₁⟩ := r5_bad_joint_mem (mem_filter.mp hr).2
  obtain ⟨hv,hs',hvc,_,h₃⟩ := r5_bad_joint_mem (mem_filter.mp hs).2
  have hm : v ≡ n [MOD q*d*e] := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
    ⟨r5_bad_cancel (ho.coprime_two_left.pow_left k) (h₁.of_dvd (dvd_mul_right _ _))
      (h₃.of_dvd (dvd_mul_right _ _)),he.symm⟩
  refine ⟨hnc,hvc,hm,?_⟩
  by_cases hh : v.Coprime n
  case neg => exact Or.inl hh
  have hbad : r.gcd s ≠ 1 := fun h => hb ⟨hh.symm,h⟩
  obtain ⟨p,hp₁,hpd⟩ := Nat.exists_prime_and_dvd hbad
  have hpr := hpd.trans (Nat.gcd_dvd_left r s)
  have hps := hpd.trans (Nat.gcd_dvd_right r s)
  have hpr' : q*d*p ∣ q*d*r := Nat.mul_dvd_mul_left _ hpr
  have hps' : q*d*p ∣ q*d*s := Nat.mul_dvd_mul_left _ hps
  have hodd : Odd r := (mem_filter.mp (mem_filter.mp hr').1).2.1
  have hcp := Nat.Coprime.of_dvd_right hpr'
    ((ho.mul hodd).coprime_two_left.pow_left k)
  have hmp := r5_bad_cancel hcp (h₁.of_dvd hpr') (h₃.of_dvd hps')
  have ht := r5_bad_shift_pos hp h₂ m (mem_filter.mp hn).1
  have hu := r5_bad_shift_pos hp h₂ m (mem_filter.mp hv).1
  exact Or.inr ⟨p,Nat.mem_primeFactors.mpr
    ⟨hp₁,(dvd_mul_left _ _).trans (r5_shift_dvd (h₁.of_dvd hpr')),ht.ne'⟩,
    Nat.mem_primeFactors.mpr
    ⟨hp₁,(dvd_mul_left _ _).trans (r5_shift_dvd (h₃.of_dvd hps')),hu.ne'⟩,
    r5_large_prime hr' hp₁ hpr,
    abl_modEq_join_base_factors (Nat.Coprime.of_dvd_left hpr hre).symm hm hmp⟩

theorem R5BadScale.s_fiber (h : R5BadScale (2^k) N Q D R a)
    (hp : R4Physical (2^k) P M N B A) (h₂ : 2 ∈ r3Primes (2^k))
    (hle : r5Y (2^k) N Q D ≤ l*e) (hm : m ∈ r5MS M)
    (n : ℕ) (hn : n ∈ r5BadNDiv (2^k) N l m A) :
    (((r5BadNDiv (2^k) N l m A).filter (r5BadSRel (2^k) m l e n)).card:ℝ) ≤
      4*N/(r5Y (2^k) N Q D:ℝ)*((Real.log ((2^k:ℕ):ℝ))^a)⁻¹ := by
  let H := (2:ℕ)^k
  let z := ablRoughPrimeBound H
  let t := ablShiftedDivisorArgument H (m*n)
  let V := (r5BadNDiv H N l m A).filter (r5BadSRel H m l e n)
  let U := (r5BadNear N l e n).filter (fun v => ¬v.Coprime n)
  let T (p : ℕ) := (Ioc N (2*N)).filter fun v => z < p ∧ v ≡ n [MOD l*e*p]
  have hL := Real.log_natCast_nonneg H
  by_cases hnc : n.Coprime (l*e)
  case neg =>
    have hz : V = ∅ := eq_empty_of_forall_notMem fun v hv => hnc (mem_filter.mp hv).2.1
    change (V.card:ℝ) ≤ 4*N/(r5Y H N Q D:ℝ)*((Real.log H)^a)⁻¹
    rw [hz,card_empty,Nat.cast_zero]
    positivity
  have hsub : V ⊆ U ∪ t.primeFactors.biUnion T := by
    intro v hv
    obtain ⟨hv,_,_,hnear,hb⟩ := mem_filter.mp hv
    have hi := (mem_filter.mp (mem_filter.mp hv).1).1
    rcases hb with hb|⟨p,ht,_,hz,heq⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hi,hnear⟩,hb⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨p,ht,mem_filter.mpr ⟨hi,hz,heq⟩⟩)
  have hT : (t.primeFactors.biUnion T).card ≤ t.primeFactors.card *
      (N / (l*e*(z+1)) + 1) := by
    refine card_biUnion_le.trans ?_
    refine le_trans (b := ∑ _ ∈ t.primeFactors, (N / (l*e*(z+1)) + 1)) ?_ (by simp [nsmul_eq_mul])
    refine sum_le_sum fun p _ => ?_
    by_cases hz : z < p
    · have hf := abl_card_modEq_fiber_interval_le (c := l*e*p) (T p)
        ((filter_subset _ _).trans (r5_bad_interval N))
        (fun _ hu _ hv => Nat.ModEq.trans (mem_filter.mp hu).2.2
          (Nat.ModEq.symm (mem_filter.mp hv).2.2))
      have hp₀ := h.hY.trans_le hle
      exact hf.trans (Nat.succ_le_succ (Nat.div_le_div_left (Nat.mul_le_mul_left _ hz)
        (Nat.mul_pos hp₀ (Nat.succ_pos z))))
    · simp [T,hz]
  have ht₀ : 0 < t := r5_bad_shift_pos hp h₂ m (mem_filter.mp hn).1
  have ht₁ : t ≤ 6*H := by
    have hu := (mem_Ioc.mp (r5_bad_product hp hm (mem_filter.mp hn).1)).2
    unfold t ablShiftedDivisorArgument H
    omega
  have hcard := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hT _))
  refine (Nat.cast_le (α := ℝ) |>.mpr hcard).trans ?_
  rw [Nat.cast_add]
  exact (add_le_add (h.bad_n hp hle (mem_filter.mp (mem_filter.mp hn).1).2 hnc)
    (h.bad_budget ht₀ ht₁ hle)).trans_eq (by ring)

end
end Goldbach.Dyadic2k.HighModulus
end

