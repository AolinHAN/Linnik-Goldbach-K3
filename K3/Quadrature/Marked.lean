import K3.Sifted.Sections
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # The two means as a sum of marked integrals -/

/-! The step function stays fixed when the roughness threshold
changes. This matters for the complement term in Appendix C. -/
noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace K3.Gram

def scoreDensity (i : ℕ) (t : ℝ) {n : ℕ} (x : Fin (n+1) → ℝ) :=
  if ∀ j, t ≤ x j then sectionScore i univ x ^ 2 / ∏ j, x j else 0

def plain (i : ℕ) (t : ℝ) {n : ℕ} (y : Fin n → ℝ) :=
  scoreDensity i t (Slice.sectionAt y)

def part (i : ℕ) (t : ℝ) (n : ℕ) := ∫ y : Fin n → ℝ, plain i t y

def mean (i : ℕ) (t : ℝ) := ∑ n ∈ range 13, part i t n / ((n+1).factorial:ℝ)

variable {n i : ℕ} {t : ℝ}

theorem total (y : Fin n → ℝ) : ∑ r, Slice.sectionAt y r = 1 := by
  simp only [Fin.sum_univ_succ,Slice.sectionAt,Fin.cons_zero,Fin.cons_succ,sub_add_cancel]

theorem section_cont : Continuous (@Slice.sectionAt n) := by
  apply continuous_pi
  intro r
  cases r using Fin.cases with
  | zero => simp only [Slice.sectionAt,Fin.cons_zero];fun_prop
  | succ j => simp only [Slice.sectionAt,Fin.cons_succ];fun_prop

theorem plain_meas (i : ℕ) (t : ℝ) : Measurable (@plain i t n) := by
  have h : Measurable (@scoreDensity i t n) := Measurable.ite (Slice.above_measurable _)
    (((Slice.score_measurable i).pow_const 2).div
      (Finset.measurable_fun_prod _ fun _ _ => measurable_pi_apply _)) measurable_const
  exact h.comp section_cont.measurable

theorem box_mem (ht : 0 < t) {y : Fin n → ℝ} (hy : ∀ r, t ≤ Slice.sectionAt y r) :
    y ∈ Set.Icc 0 1 := by
  have hn (r) : 0 ≤ Slice.sectionAt y r := ht.le.trans (hy r)
  have h1 (r) : Slice.sectionAt y r ≤ 1 :=
    (single_le_sum (f:=Slice.sectionAt y) (fun j _ => hn j) (mem_univ r)).trans_eq (total y)
  exact ⟨fun r => by simpa only [Slice.sectionAt,Fin.cons_succ,Pi.zero_apply] using hn r.succ,
    fun r => by simpa only [Slice.sectionAt,Fin.cons_succ,Pi.one_apply] using h1 r.succ⟩

theorem integrable_plain (i : ℕ) (ht : 0 < t) (hn : n < 13) :
    Integrable (@plain i t n) := by
  let E := Set.Icc (0 : Fin n → ℝ) 1
  have hf : IntegrableOn (plain i t) E := by
    apply IntegrableOn.of_bound isCompact_Icc.measure_lt_top (plain_meas _ _).aestronglyMeasurable
      ((8193:ℝ)^2/t^(n+1))
    filter_upwards with y
    rw [Real.norm_eq_abs,plain,scoreDensity]
    split
    · next hy =>
      have hb : t^(n+1) ≤ ∏ r, Slice.sectionAt y r := by
        simpa using prod_le_prod₀ (s:=univ) (f:=fun _ => t) (fun _ _ => ht.le)
          (fun r _ => hy r)
      have hs := pow_le_pow_left₀ (abs_nonneg _)
        (sectionScore_le (show n+1 ≤ 13 from hn) i (Slice.sectionAt y)) 2
      rw [abs_div,abs_of_nonneg (sq_nonneg _),abs_of_pos ((pow_pos ht _).trans_le hb)]
      rw [sq_abs] at hs
      exact div_le_div₀ (by norm_num) hs (by positivity) hb
    · rw [abs_zero];positivity
  have he : E.indicator (plain i t) = @plain i t n := by
    funext y
    by_cases hy : y ∈ E
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy,plain,scoreDensity,ite_eq_right (mt (box_mem ht) hy)]
  exact he ▸ hf.integrable_indicator measurableSet_Icc

theorem no_room {y : Fin n → ℝ} (h : 1 < ((n+1:ℕ):ℝ)*t) :
    ¬∀ r, t ≤ Slice.sectionAt y r := by
  intro hv
  have hu := sum_le_sum (s:=univ) fun r _ => hv r
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,total] at hu
  exact h.not_ge hu

end K3.Gram
end

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace K3.Gram

variable {i n : ℕ}

theorem y_pos : 0 < meshY := by rw [y_exact];norm_num

theorem section_mix (hi : i < 104) (y : Fin n → ℝ) :
    Slice.integrand i true y =
      (mixing i)⁻¹ * plain i (meshT i) y - ((mixing i)⁻¹-1) * plain i meshY y := by
  by_cases hm : mixing i = 1
  · simp only [Slice.integrand,Slice.price,Slice.phi,Slice.barrier,plain,scoreDensity,hm,
      sub_self,zero_mul,add_zero,ite_true,div_one,inv_one,one_mul,sub_zero]
  have ht : meshT i < meshY := lt_of_not_ge fun h => hm (mix_one hi h)
  by_cases h : ∀ r, meshY ≤ Slice.sectionAt y r
  · have h' : ∀ r, meshT i ≤ Slice.sectionAt y r := fun r => ht.le.trans (h r)
    simp only [Slice.integrand,Slice.price,Slice.phi,Slice.barrier,plain,scoreDensity,h,h',
      forall_const,ite_true,mul_one,add_sub_cancel,div_one]
    ring
  · simp only [Slice.integrand,Slice.price,Slice.phi,Slice.barrier,plain,scoreDensity,h,
      ite_false,ite_true,mul_zero,add_zero,sub_zero]
    split <;> ring

theorem integrated_mix (hi : i < 104) (hn : n < 13) :
    Slice.integral i true (n+1) =
      (mixing i)⁻¹ * part i (meshT i) n - ((mixing i)⁻¹-1)*part i meshY n := by
  have h1 := integrable_plain i (Slice.mesh_pos hi) hn
  have h2 := integrable_plain i y_pos hn
  rw [Slice.integral_eq hi,funext (section_mix hi),integral_sub (h1.const_mul _) (h2.const_mul _),
    integral_const_mul,integral_const_mul]
  rfl

theorem integrated_plain (hi : i < 104) (n : ℕ) :
    Slice.integral i false (n+1) = part i (meshT i) n := by
  rw [Slice.integral_eq hi]
  simp only [part,Slice.integrand,Slice.price,Slice.phi,plain,scoreDensity,
    Bool.false_eq_true,ite_false,div_one]

theorem expand_mean (hi : i < 104) (d : Bool) :
    Slice.mean i d = ∑ n ∈ range 13, Slice.integral i d (n+1)/((n+1).factorial:ℝ) := by
  have he : Slice.mean i d =
      ∑ k ∈ Icc 1 13, Slice.integral i d k/(k.factorial:ℝ) := by
    refine sum_subset (filter_subset _ _) ?_
    intro k hk h
    have hv : 1 < (k:ℝ)*meshT i := lt_of_not_ge fun ht => h (mem_filter.mpr ⟨hk,ht⟩)
    obtain _|k := k
    · simp at hk
    rw [Slice.integral_eq hi]
    have hz : @Slice.integrand k i d = 0 := by
      funext y
      rw [Slice.integrand,ite_eq_right (no_room hv)]
      rfl
    simp only [hz,Pi.zero_apply,integral_zero,zero_div]
  rw [he]
  symm
  refine sum_bij' (fun n _ => n+1) (fun k _ => k-1) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro n hn;simp only [mem_range,mem_Icc] at hn ⊢;omega
  · intro n hn;simp only [mem_range,mem_Icc] at hn ⊢;omega
  · intro n _;omega
  · intro n hn;rw [mem_Icc] at hn;omega

theorem original_mean (hi : i < 104) : Slice.mean i false = mean i (meshT i) := by
  rw [expand_mean hi]
  simp only [integrated_plain hi,mean]

theorem complement_mean (hi : i < 104) :
    Slice.mean i true = (mixing i)⁻¹*mean i (meshT i) - ((mixing i)⁻¹-1)*mean i meshY := by
  rw [expand_mean hi,mean,mean,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [integrated_mix hi (mem_range.mp hn)]
  ring

end K3.Gram
end

/-! Exchange a free coordinate with the one recovered from the
sum. The linear part is an involution, so the Jacobian has
absolute value one. -/
noncomputable section
open MeasureTheory Finset
open scoped ENNReal
namespace K3.Gram

variable {n : ℕ}

def reflection (j : Fin n) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun y := Function.update y j (-∑ r, y r)
  map_add' := by
    intro x y
    funext i
    by_cases h : i = j
    · subst i
      simp only [Function.update_self,Pi.add_apply,sum_add_distrib,neg_add]
    · simp [Function.update_of_ne h]
  map_smul' := by
    intro a y
    funext i
    by_cases h : i = j
    · subst i
      simp [mul_sum]
    · simp [Function.update_of_ne h]

theorem sum_replace (j : Fin n) (y : Fin n → ℝ) (a : ℝ) :
    ∑ r, Function.update y j a r = a+((∑ r, y r)-y j) := by
  rw [sum_update_of_mem (mem_univ _),sdiff_singleton_eq_erase,sum_erase_eq_sub (mem_univ _)]

theorem reflection_sq (j : Fin n) : (reflection j).comp (reflection j) = LinearMap.id := by
  apply LinearMap.ext
  intro y
  change Function.update (Function.update y j (-∑ r, y r)) j
    (-∑ r, Function.update y j (-∑ r, y r) r) = y
  rw [sum_replace,Function.update_idem,show -(-(∑ r, y r)+((∑ r, y r)-y j)) = y j by ring,
    Function.update_eq_self]

theorem reflection_det (j : Fin n) : |(reflection j).det| = 1 := by
  have h := congrArg LinearMap.det (reflection_sq j)
  rw [LinearMap.det_comp,LinearMap.det_id] at h
  rcases (mul_self_eq_one_iff.mp h) with ht|ht <;> simp [ht]

theorem preserve (j : Fin n) : MeasurePreserving (reflection j) := by
  have h := reflection_det j
  have hn : (reflection j).det ≠ 0 := abs_ne_zero.mp (h ▸ one_ne_zero)
  refine ⟨(reflection j).continuous_of_finiteDimensional.measurable,?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ hn,abs_inv,h,inv_one,ENNReal.ofReal_one,one_smul]

def exchange (j : Fin n) (y : Fin n → ℝ) := Function.update y j (1-∑ r, y r)

theorem exchange_eq (j : Fin n) (y : Fin n → ℝ) :
    exchange j y = Pi.single j 1 + reflection j y := by
  funext i
  change Function.update y j _ i = (Pi.single j 1 : Fin n → ℝ) i + Function.update y j (-∑ r, y r) i
  by_cases h : i = j
  · subst i
    simp [sub_eq_add_neg]
  · simp [Function.update_of_ne h,Pi.single_eq_of_ne h]

theorem exchange_integral (j : Fin n) (f : (Fin n → ℝ) → ℝ) :
    ∫ y, f (exchange j y) = ∫ y, f y := by
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    { toFun := reflection j, invFun := reflection j
      left_inv := fun y => LinearMap.congr_fun (reflection_sq j) y
      right_inv := fun y => LinearMap.congr_fun (reflection_sq j) y
      measurable_toFun := (preserve j).measurable
      measurable_invFun := (preserve j).measurable }
  have hp : MeasurePreserving e := preserve j
  have he := hp.integral_comp' (fun y => f (Pi.single j 1+y))
  simp only [exchange_eq]
  rw [integral_add_left_eq_self] at he
  exact he

theorem exchange_section (j : Fin n) (y : Fin n → ℝ) :
    Slice.sectionAt (exchange j y) = fun r => Slice.sectionAt y (Equiv.swap 0 j.succ r) := by
  funext r
  cases r using Fin.cases with
  | zero =>
    rw [Equiv.swap_apply_left,Slice.sectionAt,Fin.cons_zero,Slice.sectionAt,Fin.cons_succ,
      exchange,sum_replace]
    ring
  | succ i =>
    by_cases h : i = j
    · subst i
      rw [Equiv.swap_apply_right,Slice.sectionAt,Slice.sectionAt,Fin.cons_zero,Fin.cons_succ]
      exact Function.update_self _ _ _
    · simp [Equiv.swap_apply_def,h,Slice.sectionAt,exchange,Function.update_of_ne]

end K3.Gram
end

/-! Marking one factor cancels its denominator. This puts every
integral on a product of intervals with a single inequality on
the sum of its coordinates. -/
noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace K3.Gram

variable {i n : ℕ} {t : ℝ}

theorem plain_exchange (i : ℕ) (t : ℝ) (j : Fin n) (y : Fin n → ℝ) :
    plain i t (exchange j y) = plain i t y := by
  let e := Equiv.swap (0 : Fin (n+1)) j.succ
  have he := section_image univ e e.injective (Slice.sectionAt y) i
  rw [image_univ_of_surjective e.surjective] at he
  have hf := e.forall_congr_right (q:=fun r => t ≤ Slice.sectionAt y r)
  rw [plain,exchange_section,plain,scoreDensity,scoreDensity,Equiv.prod_comp e,← he]
  exact if_congr hf rfl rfl

def marked (i : ℕ) (t : ℝ) (r : Fin (n+1)) (y : Fin n → ℝ) :=
  Slice.sectionAt y r * plain i t y

theorem mark_integrable (i : ℕ) (ht : 0 < t) (hn : n < 13) (r : Fin (n+1)) :
    Integrable (marked i t r) := by
  refine (integrable_plain i ht hn).mono
    ((((continuous_apply _).comp section_cont).measurable.mul (plain_meas _ _)).aestronglyMeasurable) ?_
  filter_upwards with y
  rw [marked,norm_mul]
  by_cases h : ∀ j, t ≤ Slice.sectionAt y j
  · have hx (j) : 0 ≤ Slice.sectionAt y j := ht.le.trans (h j)
    have hh := (single_le_sum (f:=Slice.sectionAt y) (fun j _ => hx j)
      (mem_univ r)).trans_eq (total y)
    rw [Real.norm_eq_abs,abs_of_nonneg (hx r)]
    exact mul_le_of_le_one_left (norm_nonneg _) hh
  · simp [plain,scoreDensity,h]

theorem same_mark (i : ℕ) (t : ℝ) (r : Fin (n+1)) :
    ∫ y, marked i t r y = ∫ y, marked i t (0 : Fin (n+1)) y := by
  cases r using Fin.cases with
  | zero => rfl
  | succ j =>
    rw [← exchange_integral j (marked i t 0)]
    congr 1
    funext y
    rw [marked,marked,exchange_section,plain_exchange]
    simp only [Equiv.swap_apply_left]

theorem mark_sum (i : ℕ) (ht : 0 < t) (hn : n < 13) :
    part i t n = ((n+1:ℕ):ℝ) * ∫ y, marked i t (0 : Fin (n+1)) y := by
  have he : @plain i t n = fun y => ∑ j : Fin (n+1), marked i t j y := by
    funext y
    simp only [marked,← sum_mul,total,one_mul]
  rw [part,he,integral_finsetSum _ (fun r _ => mark_integrable i ht hn r)]
  rw [sum_congr rfl (fun r _ => same_mark i t r),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

def active (t x : ℝ) := if t ≤ x ∧ x ≤ 1 then x⁻¹ else 0

def massAt (i : ℕ) (t : ℝ) (y : Fin n → ℝ) :=
  (∏ r, active t (y r)) *
    if t ≤ 1-∑ r, y r then sectionScore i univ (Slice.sectionAt y)^2 else 0

theorem marked_eq (i : ℕ) (ht : 0 < t) (y : Fin n → ℝ) :
    marked i t 0 y = massAt i t y := by
  rw [marked,plain,scoreDensity,massAt]
  by_cases h : ∀ j, t ≤ Slice.sectionAt y j
  · have hy := box_mem ht h
    have he (j : Fin n) : active t (y j) = (y j)⁻¹ := by
      apply ite_eq_left
      exact ⟨by simpa only [Slice.sectionAt,Fin.cons_succ] using h j.succ,hy.2 j⟩
    have h0 : t ≤ 1 - ∑ j, y j := by simpa only [Slice.sectionAt,Fin.cons_zero] using h 0
    have hp := ht.trans_le h0
    rw [ite_eq_left h,ite_eq_left h0,prod_congr rfl (fun j _ => he j),prod_inv_distrib,
      Fin.prod_univ_succ]
    simp only [Slice.sectionAt,Fin.cons_zero,Fin.cons_succ]
    field_simp
  · rw [ite_eq_right h,mul_zero]
    by_cases hz : t ≤ 1-∑ j, y j
    · have nh : ¬∀ j, t ≤ y j := by
        intro hv;apply h
        intro j
        cases j using Fin.cases with
        | zero => simpa only [Slice.sectionAt,Fin.cons_zero] using hz
        | succ j => simpa only [Slice.sectionAt,Fin.cons_succ] using hv j
      push Not at nh
      obtain ⟨j,hj⟩ := nh
      rw [prod_eq_zero (mem_univ j) (show active t (y j) = 0 from
        ite_eq_right (fun h => hj.not_ge h.1)),zero_mul]
    · rw [ite_eq_right hz,mul_zero]

theorem mark_mean (i : ℕ) (ht : 0 < t) :
    mean i t = ∑ n ∈ range 13, (∫ y : Fin n → ℝ, massAt i t y)/(n.factorial:ℝ) := by
  refine sum_congr rfl fun n hn => ?_
  rw [mark_sum i ht (mem_range.mp hn),Nat.factorial_succ,Nat.cast_mul]
  simp only [marked_eq i ht,mul_div_mul_left _ _ (show ((n+1:ℕ):ℝ) ≠ 0 by positivity)]

end K3.Gram
end

/-! A prime belongs to both subsets, the first only, the second
only, or neither. The coordinates of a state are the total mass
and the two partial sums. -/
noncomputable section
open Finset
namespace K3.Gram

abbrev State := ℝ × ℝ × ℝ
abbrev Test := State → ℝ

def both : State := (1,1,1)
def fst : State := (1,1,0)
def snd : State := (1,0,1)
def neither : State := (1,0,0)

def step (x : ℝ) (f : Test) (p : State) :=
  f (p+x • both) - f (p+x • fst) - f (p+x • snd) + f (p+x • neither)

def alternating (i : ℕ) {n : ℕ} (y : Fin n → ℝ) (a : ℝ) :=
  ∑ s ∈ (univ : Finset (Fin n)).powerset, (-1:ℝ)^s.card * cStar i (a+∑ j ∈ s, y j)

theorem cons_sum {n : ℕ} (x : ℝ) (y : Fin n → ℝ) :
    ∑ j, Fin.cons x y j = x + ∑ j, y j := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]

theorem alternating_cons (i : ℕ) {n : ℕ} (x : ℝ) (y : Fin n → ℝ) (a : ℝ) :
    alternating i (Fin.cons x y) a = alternating i y a - alternating i y (a+x) := by
  let s := univ.image (Fin.succ : Fin n → Fin (n+1))
  have hm : (0 : Fin (n+1)) ∉ s := by simp [s]
  have hu : (univ : Finset (Fin (n+1))) = insert 0 s := by
    rw [show s = {0}ᶜ from Fin.image_succ_univ n,insert_compl_self]
  have hi := Fin.succ_injective n
  unfold alternating
  rw [hu,sum_powerset_insert hm]
  unfold s
  rw [powerset_image,sum_image (image_injective hi).injOn,
    sum_image (image_injective hi).injOn,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun r _ => ?_
    simp only [card_image_of_injective _ hi,sum_image hi.injOn,Fin.cons_succ]
  · refine sum_congr rfl fun r _ => ?_
    have h : (0 : Fin (n+1)) ∉ r.image Fin.succ := by simp
    rw [card_insert_of_notMem h,sum_insert h,card_image_of_injective _ hi,
      sum_image hi.injOn,Fin.cons_zero,pow_succ,← add_assoc]
    simp only [Fin.cons_succ]
    ring

def column (i : ℕ) {n : ℕ} (y : Fin n → ℝ) (r a : ℝ) :=
  alternating i y a - alternating i y (a+r)

def rest {n : ℕ} (y : Fin n → ℝ) (p : State) := 1-(p.1 + ∑ j, y j)

def kernel (i : ℕ) (t : ℝ) {n : ℕ} (y : Fin n → ℝ) (p : State) :=
  if t ≤ rest y p then column i y (rest y p) p.2.1 * column i y (rest y p) p.2.2 else 0

def start (i : ℕ) (t : ℝ) (p : State) :=
  if t ≤ 1-p.1 then (cStar i p.2.1-cStar i (p.2.1+(1-p.1))) *
    (cStar i p.2.2-cStar i (p.2.2+(1-p.1))) else 0

theorem kernel_empty (i : ℕ) (t : ℝ) (y : Fin 0 → ℝ) : kernel i t y = start i t := by
  funext p
  simp only [kernel,start,rest,column,alternating,show (univ : Finset (Fin 0)) = ∅ by decide,
    powerset_empty,sum_singleton,sum_empty,card_empty,pow_zero,one_mul,add_zero]

theorem kernel_cons (i : ℕ) (t x : ℝ) {n : ℕ} (y : Fin n → ℝ) (p : State) :
    kernel i t (Fin.cons x y) p = step x (kernel i t y) p := by
  have hc (r a : ℝ) : column i (Fin.cons x y) r a =
      column i y r a - column i y r (a+x) := by
    unfold column
    rw [alternating_cons,alternating_cons,add_right_comm a r x]
    ring
  simp only [step,kernel,hc,rest,both,fst,snd,neither,cons_sum,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_one,mul_zero,add_zero,add_assoc]
  split <;> ring

end K3.Gram
end

/-! The prime term contributes 1-2c(0) beyond the quadratic
form of the divisor sum. -/
noncomputable section
open Finset MeasureTheory
namespace K3.Gram

def unscaled (i : ℕ) (t : ℝ) {n : ℕ} (p : State) (y : Fin n → ℝ) :=
  (∏ r, active t (y r)) * kernel i t y p

def evaluate (i : ℕ) (t : ℝ) (n : ℕ) (p : State) :=
  ∫ y : Fin n → ℝ, unscaled i t p y

def quadratic (i : ℕ) (t : ℝ) :=
  ∑ n ∈ range 13, evaluate i t n 0/(n.factorial:ℝ)

theorem score_eq {n : ℕ} (i : ℕ) (y : Fin n → ℝ) :
    sectionScore i univ (Slice.sectionAt y) =
      (if n=0 then (1:ℝ) else 0) - column i y (rest y 0) 0 := by
  have hc : column i y (rest y 0) 0 = alternating i (Slice.sectionAt y) 0 := by
    simp only [Slice.sectionAt,alternating_cons,column,rest,Prod.fst_zero,zero_add]
  simp only [hc,sectionScore,card_univ,Fintype.card_fin,Nat.succ_inj,alternating,zero_add]

theorem plain_nonempty {n : ℕ} (hn : 0 < n) (i : ℕ) (t : ℝ) (y : Fin n → ℝ) :
    massAt i t y = unscaled i t 0 y := by
  rw [massAt,score_eq,ite_eq_right hn.ne',zero_sub,neg_sq,sq,unscaled,kernel]
  simp only [rest,Prod.fst_zero,Prod.snd_zero,zero_add]

theorem empty_integral (f : (Fin 0 → ℝ) → ℝ) : (∫ y, f y) = f default := by
  rw [volume_pi,Measure.pi_of_empty _ (default : Fin 0 → ℝ),integral_dirac]

theorem prime_term {i : ℕ} (hi : i < 104) {t : ℝ} (ht : t ≤ 1) :
    (∫ y : Fin 0 → ℝ, massAt i t y) = 1 - 2*cStar i 0 + evaluate i t 0 0 := by
  have he : cStar i 1 = 0 := cStar_out (by unfold meshH;linarith only [(t_range hi).2])
  rw [empty_integral,evaluate,empty_integral,massAt,score_eq,unscaled,kernel_empty,start]
  simp only [show (univ : Finset (Fin 0)) = ∅ by decide,sum_empty,prod_empty,column,alternating,
    rest,Prod.fst_zero,Prod.snd_zero,zero_add,add_zero,sub_zero,ite_eq_left ht,powerset_empty,
    sum_singleton,card_empty,pow_zero,he,one_mul,ite_true]
  ring

theorem gram_mean {i : ℕ} (hi : i < 104) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    mean i t = 1 - 2*cStar i 0 + quadratic i t := by
  have h : 0 ∈ range 13 := by simp
  rw [mark_mean i ht,quadratic,← add_sum_erase _ _ h,prime_term hi ht',
    ← add_sum_erase _ (fun n => evaluate i t n 0/(n.factorial:ℝ)) h,
    Nat.factorial_zero,Nat.cast_one,div_one,div_one,add_assoc]
  congr 2
  refine sum_congr rfl fun n hn => ?_
  have hn' := Nat.pos_of_ne_zero (mem_erase.mp hn).1
  rw [funext (plain_nonempty hn' i t),evaluate]

end K3.Gram
end

/-! Bounded measurable test functions. All subsequent applications
of Fubini take place over compact intervals or their products. -/
noncomputable section
open MeasureTheory Filter Finset
namespace K3.Gram

structure Nice {X : Type*} [MeasurableSpace X] (f : X → ℝ) : Prop where
  meas : Measurable f
  bound : ∃ b : ℝ, 0 ≤ b ∧ ∀ x, |f x| ≤ b

namespace Nice

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {f g : X → ℝ}

theorem constant (c : ℝ) : Nice (fun _ : X => c) :=
  ⟨measurable_const,|c|,abs_nonneg _,fun _ => le_rfl⟩

theorem comp (h : Nice f) {u : Y → X} (hu : Measurable u) : Nice (fun y => f (u y)) := by
  obtain ⟨b,hb,hf⟩ := h.bound
  exact ⟨h.meas.comp hu,b,hb,fun _ => hf _⟩

theorem add (hf : Nice f) (hg : Nice g) : Nice (fun x => f x+g x) := by
  obtain ⟨b,hb,h⟩ := hf.bound
  obtain ⟨c,hc,k⟩ := hg.bound
  exact ⟨hf.meas.add hg.meas,b+c,add_nonneg hb hc,
    fun x => (abs_add_le _ _).trans (add_le_add (h x) (k x))⟩

theorem sub (hf : Nice f) (hg : Nice g) : Nice (fun x => f x-g x) := by
  obtain ⟨b,hb,h⟩ := hf.bound
  obtain ⟨c,hc,k⟩ := hg.bound
  exact ⟨hf.meas.sub hg.meas,b+c,add_nonneg hb hc,
    fun x => (abs_sub _ _).trans (add_le_add (h x) (k x))⟩

theorem mul (hf : Nice f) (hg : Nice g) : Nice (fun x => f x*g x) := by
  obtain ⟨b,hb,h⟩ := hf.bound
  obtain ⟨c,hc,k⟩ := hg.bound
  refine ⟨hf.meas.mul hg.meas,b*c,mul_nonneg hb hc,fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (h x) (k x) (abs_nonneg _) hb

theorem times (hf : Nice f) (c : ℝ) : Nice (fun x => c*f x) := (constant _).mul hf

theorem restrict (hf : Nice f) {p : X → Prop} [DecidablePred p] (hp : MeasurableSet {x | p x}) :
    Nice (fun x => if p x then f x else 0) := by
  obtain ⟨b,hb,h⟩ := hf.bound
  refine ⟨Measurable.ite hp hf.meas measurable_const,b,hb,fun x => ?_⟩
  split
  · exact h x
  · simpa using hb

theorem sum {ι : Type*} {s : Finset ι} {a : ι → X → ℝ} (h : ∀ i ∈ s, Nice (a i)) :
    Nice (fun x => ∑ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (constant (X:=X) 0)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h _ (mem_insert_self _ _)).add (ih (fun _ h' => h _ (mem_insert_of_mem h')))

theorem prod {ι : Type*} {s : Finset ι} {a : ι → X → ℝ} (h : ∀ i ∈ s, Nice (a i)) :
    Nice (fun x => ∏ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (constant (X:=X) 1)
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h _ (mem_insert_self _ _)).mul (ih (fun _ h' => h _ (mem_insert_of_mem h')))

theorem integrable (hf : Nice f) (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨b,_,h⟩ := hf.bound
  exact Integrable.of_bound hf.meas.aestronglyMeasurable b
    (Eventually.of_forall fun x => by simpa using h x)

theorem supported (hf : Nice f) {μ : Measure X} {s : Set X} (hs : MeasurableSet s)
    (hm : μ s < ⊤) (h : ∀ x ∉ s, f x = 0) : Integrable f μ := by
  have hi : s.indicator f = f := by
    funext x
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx,h x hx]
  let _ : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hm.ne
  exact hi ▸ (integrable_indicator_iff hs).mpr (hf.integrable (μ.restrict s))

theorem integrate {F : X → Y → ℝ} (h : Nice (Function.uncurry F)) (μ : Measure Y)
    [IsFiniteMeasure μ] : Nice (fun x => ∫ y, F x y ∂μ) := by
  obtain ⟨b,hb,hf⟩ := h.bound
  refine ⟨h.meas.stronglyMeasurable.integral_prod_right.measurable,
    b * μ.real Set.univ,by positivity,fun x => ?_⟩
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  exact Eventually.of_forall fun y => by simpa [Function.uncurry] using hf (x,y)

end Nice

def unit : Measure ℝ := volume.restrict (Set.Icc 0 1)

instance : IsFiniteMeasure unit := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne

theorem nice_active {t : ℝ} (ht : 0 < t) : Nice (active t) := by
  refine ⟨Measurable.ite measurableSet_Icc measurable_id.inv measurable_const,
    t⁻¹,by positivity,fun x => ?_⟩
  rw [active]
  split
  · next h =>
    rw [abs_inv,abs_of_pos (ht.trans_le h.1)]
    simpa only [one_div] using one_div_le_one_div_of_le ht h.1
  · rw [abs_zero];positivity

theorem nice_c (i : ℕ) : Nice (cStar i) :=
  ⟨Slice.step_measurable _,1,zero_le_one,fun x =>
    (abs_of_nonneg (cStar_bound i x).1).trans_le (cStar_bound i x).2.le⟩

end K3.Gram
end

noncomputable section
open Finset MeasureTheory
namespace K3.Gram

variable {n : ℕ} {t : ℝ}

def move (r : State) (x : ℝ) (p : State) := p+x • r

def transfer (t : ℝ) (f : Test) (p : State) :=
  ∫ x, active t x * step x f p ∂unit

theorem start_nice (i : ℕ) (t : ℝ) : Nice (start i t) := by
  apply Nice.restrict _ (measurableSet_le measurable_const (by fun_prop))
  apply Nice.mul <;> apply Nice.sub <;> apply (nice_c i).comp <;> fun_prop

theorem column_nice (i : ℕ) {X : Type*} [MeasurableSpace X]
    {y : X → Fin n → ℝ} {a r : X → ℝ} (hy : Measurable y)
    (ha : Measurable a) (hr : Measurable r) :
    Nice (fun x => column i (y x) (r x) (a x)) := by
  have he {b : X → ℝ} (hb : Measurable b) : Nice (fun x => alternating i (y x) (b x)) := by
    apply Nice.sum
    intro s _
    apply Nice.times
    apply (nice_c i).comp
    exact hb.add (measurable_fun_sum _ fun j _ => (measurable_pi_apply j).comp hy)
  exact (he ha).sub (he (ha.add hr))

theorem nice_unscaled (i : ℕ) (ht : 0 < t) :
    Nice (fun p : State × (Fin n → ℝ) => unscaled i t p.1 p.2) := by
  have h : Measurable (fun p : State × (Fin n → ℝ) => rest p.2 p.1) := by
    unfold rest
    fun_prop
  apply Nice.mul
  · exact Nice.prod fun j _ => (nice_active ht).comp ((measurable_pi_apply j).comp measurable_snd)
  · apply Nice.restrict _ (measurableSet_le measurable_const h)
    exact (column_nice i measurable_snd (by fun_prop) h).mul
      (column_nice i measurable_snd (by fun_prop) h)

theorem active_support {x : ℝ} (ht : 0 < t) (hx : x ∉ Set.Icc (0:ℝ) 1) :
    active t x = 0 := ite_eq_right (fun h => hx ⟨ht.le.trans h.1,h.2⟩)

def cube (n : ℕ) := Set.Icc (0 : Fin n → ℝ) 1

theorem unscaled_zero (i : ℕ) (ht : 0 < t) (p : State) (y : Fin n → ℝ) (hy : y ∉ cube n) :
    unscaled i t p y = 0 := by
  have hh : ¬ ∀ j, y j ∈ Set.Icc (0:ℝ) 1 :=
    fun h => hy ⟨fun j => (h j).1,fun j => (h j).2⟩
  push Not at hh
  obtain ⟨j,hj⟩ := hh
  rw [unscaled,prod_eq_zero (mem_univ j) (active_support ht hj),zero_mul]

theorem int_unscaled (i : ℕ) (ht : 0 < t) (p : State) :
    Integrable (@unscaled i t n p) := by
  have h := (nice_unscaled (n:=n) i ht).comp
    (u:=fun y : Fin n → ℝ => (p,y)) (by fun_prop)
  exact h.supported measurableSet_Icc isCompact_Icc.measure_lt_top (unscaled_zero i ht p)

theorem eval_empty (i : ℕ) (t : ℝ) : evaluate i t 0 = start i t := by
  funext p
  rw [evaluate,empty_integral,unscaled,kernel_empty]
  rw [show (univ : Finset (Fin 0)) = ∅ by decide,prod_empty,one_mul]

theorem unscaled_cons (i : ℕ) (t x : ℝ) (y : Fin n → ℝ) (p : State) :
    unscaled i t p (Fin.cons x y) =
      active t x * step x (fun z => unscaled i t z y) p := by
  simp only [unscaled,Fin.prod_univ_succ,Fin.cons_succ,Fin.cons_zero,kernel_cons,step]
  ring

end K3.Gram
end

/-! The factorial weights make the quadratic form a finite
exponential of the four commuting shifts. -/
noncomputable section
open MeasureTheory Finset
namespace K3.Gram

theorem inverse_split (n : ℕ) (a : ℝ) (y : Fin n → ℝ) :
    (Slice.split n).symm (a,y) = Fin.cons a y := by
  apply (Slice.split n).injective
  rw [MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · rw [(Slice.split_eval _).1,Fin.cons_zero]
  · rw [(Slice.split_eval _).2]
    simp only [Fin.cons_succ]

theorem peel_integral {n : ℕ} {f : (Fin (n+1) → ℝ) → ℝ} (hf : Integrable f) :
    ∫ y, f y = ∫ a : ℝ, ∫ y : Fin n → ℝ, f (Fin.cons a y) := by
  have h : MeasurePreserving (Slice.split n) := volume_preserving_piFinSuccAbove _ _
  have h' := h.symm (Slice.split n)
  have hi := h'.integrable_comp_of_integrable hf
  rw [Measure.volume_eq_prod] at hi
  rw [← h'.integral_comp' f,Measure.volume_eq_prod]
  apply (integral_prod _ hi).trans
  simp only [Function.comp_apply,inverse_split]

theorem eval_step (i : ℕ) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    evaluate i t (n+1) = transfer t (evaluate i t n) := by
  funext p
  rw [evaluate,peel_integral (int_unscaled i ht p),transfer,unit,
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [active_support ht hx,zero_mul])]
  congr 1
  funext x
  simp only [unscaled_cons,integral_const_mul]
  have ha (r : State) : Integrable (@unscaled i t n (p+x • r)) := int_unscaled i ht _
  simp only [step,evaluate]
  rw [integral_add (((ha both).sub' (ha fst)).sub' (ha snd)) (ha neither),
    integral_sub ((ha both).sub' (ha fst)) (ha snd),integral_sub (ha both) (ha fst)]

theorem eval_eq (i : ℕ) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    evaluate i t n = (transfer t)^[n] (start i t) := by
  induction n with
  | zero => exact eval_empty _ _
  | succ n ih => rw [eval_step i ht,ih,Function.iterate_succ_apply']

def exponential (L : Test → Test) (m : ℕ) (f : Test) (p : State) :=
  ∑ n ∈ range (m+1), L^[n] f p/(n.factorial:ℝ)

theorem gram_exp (i : ℕ) {t : ℝ} (ht : 0 < t) :
    quadratic i t = exponential (transfer t) 12 (start i t) 0 := by
  simp only [quadratic,eval_eq i ht,exponential]

end K3.Gram
end
