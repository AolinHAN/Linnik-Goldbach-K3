import K3.PrimePairs.Buchstab
import K3.Sieve.PrimeMeasure
import K3.Sifted.Sections
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases

/-! # From the prescribed primes to the integrated gain -/

/-! Passing from the ordered iterated integrals to a lower
bound in three dimensions. All comparisons are one-sided. -/
noncomputable section
open MeasureTheory
open scoped ENNReal Interval
namespace K3.Pair.Triples

abbrev Space := ℝ × ℝ × ℝ

theorem interval_le {f : ℝ → ℝ} {g : ℝ → ℝ≥0∞} {a b : ℝ} (h : a ≤ b)
    (hf : ∀ x ∈ Set.Ioo a b, ENNReal.ofReal (f x) ≤ g x) :
    ENNReal.ofReal (∫ x in a..b, f x) ≤ ∫⁻ x, g x := by
  rw [intervalIntegral.integral_of_le h,← setIntegral_congr_set Ioo_ae_eq_Ioc]
  by_cases hi : IntegrableOn f (Set.Ioo a b)
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
    refine (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans ?_
    refine ENNReal.ofReal_toReal_le.trans ((setLIntegral_mono' measurableSet_Ioo hf).trans ?_)
    exact setLIntegral_le_lintegral _ _
  · rw [integral_undef hi,ENNReal.ofReal_zero]; exact bot_le

theorem nested_le {f : ℝ → ℝ → ℝ → ℝ} {g : Space → ℝ≥0∞}
    {a b : ℝ} {c d : ℝ → ℝ} {l u : ℝ → ℝ → ℝ}
    (hg : Measurable g) (ht : a ≤ b)
    (hm : ∀ t ∈ Set.Ioo a b, c t ≤ d t)
    (hb : ∀ t ∈ Set.Ioo a b, ∀ s ∈ Set.Ioo (c t) (d t), l t s ≤ u t s)
    (hf : ∀ t ∈ Set.Ioo a b, ∀ s ∈ Set.Ioo (c t) (d t), ∀ v ∈ Set.Ioo (l t s) (u t s),
      ENNReal.ofReal (f t s v) ≤ g (t,s,v)) :
    ENNReal.ofReal (∫ t in a..b, ∫ s in c t..d t, ∫ v in l t s..u t s, f t s v)
      ≤ ∫⁻ x, g x := by
  rw [Measure.volume_eq_prod,lintegral_prod _ hg.aemeasurable]
  apply interval_le ht
  intro t ht'
  have hm' : Measurable (fun y : ℝ × ℝ => g (t,y)) :=
    hg.comp (measurable_const.prodMk measurable_id)
  rw [Measure.volume_eq_prod,lintegral_prod _ hm'.aemeasurable]
  apply interval_le (hm _ ht')
  intro s hs
  exact interval_le (hb _ ht' _ hs) (hf _ ht' _ hs)

theorem sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ENNReal.ofReal (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ENNReal.ofReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)

end K3.Pair.Triples
end

/-! The density from the first level and the extra measure from
the second allocation. The strict domain omits all diagonals. -/
noncomputable section
open MeasureTheory
open scoped ENNReal Interval Classical
namespace K3.Pair.Triples

def insideAt (a : ℝ) (x : Space) :=
  a < x.2.2 ∧ x.2.2 < x.2.1 ∧ x.2.1 < x.1 ∧ x.1 < endPoint

def kernel (P : LinearProfile) (D : ℝ) (x : Space) :=
  P.f ((D-x.1-x.2.1-x.2.2)/x.2.2) / (x.1*x.2.1*x.2.2^2)

def primary (P : LinearProfile) (a : ℝ) (x : Space) :=
  if insideAt a x then kernel P (cutLevel x.1) x else 0

def target (P : LinearProfile) (a : ℝ) (x : Space) :=
  if insideAt a x then kernel P (level x.1 x.2.1 x.2.2) x else 0

def bonus (P : LinearProfile) (a : ℝ) (x : Space) := target P a x - primary P a x

theorem inside_meas (a : ℝ) : MeasurableSet {x | insideAt a x} := by
  unfold insideAt
  simp only [Set.ofPred_and]
  repeat' first | apply MeasurableSet.inter | apply measurableSet_lt | fun_prop

theorem level_meas : Measurable (fun x : Space => level x.1 x.2.1 x.2.2) := by
  unfold level eligible cutLevel
  apply Measurable.ite _ (by fun_prop) (by fun_prop)
  simp only [Set.ofPred_and]
  repeat' first | apply MeasurableSet.inter | apply measurableSet_lt | fun_prop

theorem kernel_meas (P : LinearProfile) {D : Space → ℝ} (hd : Measurable D) :
    Measurable (fun x => kernel P (D x) x) := by
  unfold kernel
  have hf := P.contf.measurable
  fun_prop

theorem primary_meas (P : LinearProfile) (a : ℝ) : Measurable (primary P a) :=
  Measurable.ite (inside_meas a)
    (kernel_meas P (D:=fun x => cutLevel x.1) (by unfold cutLevel;fun_prop)) measurable_const

theorem target_meas (P : LinearProfile) (a : ℝ) : Measurable (target P a) :=
  Measurable.ite (inside_meas a) (kernel_meas P level_meas) measurable_const

theorem bonus_meas (P : LinearProfile) (a : ℝ) : Measurable (bonus P a) :=
  (target_meas P a).sub (primary_meas P a)

variable (P : LinearProfile) {a : ℝ} {x : Space}

theorem f_nonneg (r : ℝ) : 0 ≤ P.f r := by
  rcases le_total r 2 with h|h
  · exact (P.firstf _ h).ge
  · exact (P.firstf _ le_rfl).ge.trans (P.increasing h)

theorem denominator_pos (ha : 0 < a) (hx : insideAt a x) :
    0 < x.1*x.2.1*x.2.2^2 := by
  have hv := ha.trans hx.1
  have hu := hv.trans hx.2.1
  have ht := hu.trans hx.2.2.1
  positivity

theorem primary_nonneg (ha : 0 < a) (x : Space) : 0 ≤ primary P a x := by
  rw [primary]
  split
  · next h => exact div_nonneg (f_nonneg P _) (denominator_pos ha h).le
  · exact le_rfl

theorem bonus_nonneg (ha : 0 < a) (x : Space) : 0 ≤ bonus P a x := by
  rw [bonus,sub_nonneg,target,primary]
  split
  · next h =>
    have hd : cutLevel x.1 ≤ level x.1 x.2.1 x.2.2 := by
      rw [level];split
      · exact le_max_left _ _
      · exact le_rfl
    apply div_le_div_of_nonneg_right _ (denominator_pos ha h).le
    apply P.increasing
    exact div_le_div_of_nonneg_right (by linarith only [hd]) (ha.trans h.1).le
  · exact le_rfl

theorem baseline_volume (ha : 0 < a) (h : a ≤ endPoint) :
    ENNReal.ofReal (outer P.f a) ≤ ∫⁻ x, ENNReal.ofReal (primary P a x) := by
  simp only [outer,middle,inside,← intervalIntegral.integral_div]
  apply nested_le (primary_meas P a).ennreal_ofReal h
    (fun _ ht => ht.1.le) (fun _ _ _ hu => hu.1.le)
  intro t ht u hu v hv
  have hx : insideAt a (t,u,v) := ⟨hv.1,hv.2,hu.2,ht.2⟩
  rw [primary,ite_eq_left hx,kernel]
  dsimp
  rw [first_formula ht.2,balance]
  have hp := ha.trans hv.1
  rw [show ((0.9998-t)/2-u)/v-1 = ((0.9998+t)/2-t-u-v)/v by field_simp;ring]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

end K3.Pair.Triples
end

/-! The change (y,z,w) ↦ ((1−y)/w,(1−z)/w,z/w).
Its inverse on the positive half-space is explicit. -/
noncomputable section
open K3.Pair.Cubes
namespace K3.Pair.Triples

def changeVars (x : Space) : Space :=
  (T x.1 x.2.2, U x.2.1 x.2.2, V x.2.1 x.2.2)

def restore (x : Space) : Space :=
  (1-x.1/(x.2.1+x.2.2),x.2.2/(x.2.1+x.2.2),1/(x.2.1+x.2.2))

theorem restored (x : Space) (hw : 0 < x.2.2) : restore (changeVars x) = x := by
  rcases x with ⟨y,z,w⟩
  change 0 < w at hw
  simp only [restore,changeVars]
  rw [UV hw]
  simp [T,V,hw.ne']

theorem injective {s : Set Space} (hs : ∀ x ∈ s, 0 < x.2.2) :
    Set.InjOn changeVars s := by
  intro x hx y hy h
  rw [← restored x (hs x hx),h,restored y (hs y hy)]

def dx : Space →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
def dy : Space →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
  (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
def dz : Space →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
  (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

def deriv (x : Space) : Space →L[ℝ] Space :=
  let h := (-(x.2.2^2)⁻¹) • dz
  ((1-x.1) • h + x.2.2⁻¹ • (-dx)).prod
    (((1-x.2.1) • h + x.2.2⁻¹ • (-dy)).prod (x.2.1 • h + x.2.2⁻¹ • dy))

theorem derivative (x : Space) (hw : 0 < x.2.2) :
    HasFDerivAt changeVars (deriv x) x := by
  have hy := dy.hasFDerivAt (x:=x)
  have hz := (hasDerivAt_inv (show dz x ≠ 0 from hw.ne')).comp_hasFDerivAt x
    (dz.hasFDerivAt (x:=x))
  have h := (((dx.hasFDerivAt (x:=x)).const_sub 1).fun_mul hz).prodMk
    (((hy.const_sub 1).fun_mul hz).prodMk (hy.fun_mul hz))
  unfold changeVars T U V
  simp only [div_eq_mul_inv]
  exact h

def coords : Space ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x := ![x.1,x.2.1,x.2.2]
  invFun v := (v 0,v 1,v 2)
  left_inv _ := rfl
  right_inv v := by funext i;fin_cases i <;> rfl
  map_add' x y := by funext i;fin_cases i <;> rfl
  map_smul' c x := by funext i;fin_cases i <;> rfl

theorem deriv_matrix (x : Space) :
    LinearMap.toMatrix' (coords.toLinearMap ∘ₗ (deriv x).toLinearMap ∘ₗ coords.symm.toLinearMap) =
    !![-x.2.2⁻¹, 0, -(1-x.1)*(x.2.2^2)⁻¹;
      0, -x.2.2⁻¹, -(1-x.2.1)*(x.2.2^2)⁻¹;
      0, x.2.2⁻¹, -x.2.1*(x.2.2^2)⁻¹] := by
  have h (v : Fin 3 → ℝ) : coords (deriv x (coords.symm v)) =
      ![(1-x.1)*(-(x.2.2^2)⁻¹*v 2)+x.2.2⁻¹*(-v 0),
        (1-x.2.1)*(-(x.2.2^2)⁻¹*v 2)+x.2.2⁻¹*(-v 1),
        x.2.1*(-(x.2.2^2)⁻¹*v 2)+x.2.2⁻¹*v 1] := rfl
  ext i j
  rw [LinearMap.toMatrix'_apply]
  change coords (deriv x (coords.symm (Pi.single j 1))) i = _
  rw [h]
  fin_cases i <;> fin_cases j <;> norm_num [Pi.single_apply] <;> ring

theorem det (x : Space) (hw : 0 < x.2.2) : |(deriv x).det| = 1/x.2.2^4 := by
  have he : (deriv x).det = -(1/x.2.2^4) := by
    rw [ContinuousLinearMap.det,← LinearMap.det_conj _ coords,← LinearMap.det_toMatrix',
      deriv_matrix,Matrix.det_fin_three]
    simp
    field_simp
    ring
  rw [he,abs_neg,abs_of_pos (by positivity)]

end K3.Pair.Triples
end

/-! Pull back the gain to the region where the second allocation
is available. The power of w cancels against the sieve density. -/
noncomputable section
open MeasureTheory K3.Pair.Cubes
open scoped ENNReal Classical
namespace K3.Pair.Triples

def wedge := {x : Space | Region x.1 x.2.1 x.2.2}

theorem wedge_meas : MeasurableSet wedge := by
  have he : wedge = {x : Space | 1/512 ≤ x.1 ∧ x.1 ≤ 1/2 ∧ 1/4 ≤ x.2.1 ∧
      x.2.1 < 1/2 ∧ x.1 < x.2.1 ∧ entryW x.1 ≤ x.2.2 ∧ x.2.2 ≤ 7.01} := by
    ext x
    exact ⟨fun h => ⟨h.ylo,h.yhi,h.zlo,h.zhi,h.diag,h.wlo,h.whi⟩,
      fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩⟩
  rw [he]
  simp only [entryW,Set.ofPred_and]
  repeat' first | apply MeasurableSet.inter | apply measurableSet_lt | apply measurableSet_le |
    fun_prop

def pullback (P : LinearProfile) (a : ℝ) (x : Space) :=
  ENNReal.ofReal (1/x.2.2^4) * ENNReal.ofReal (bonus P a (changeVars x))

def restricted (P : LinearProfile) (a : ℝ) := wedge.indicator (pullback P a)

theorem restricted_meas (P : LinearProfile) (a : ℝ) : Measurable (restricted P a) := by
  have hc : Measurable changeVars := by unfold changeVars T U V;fun_prop
  have hb := bonus_meas P a
  apply Measurable.indicator _ wedge_meas
  unfold pullback
  fun_prop

theorem wedge_pos (x : Space) (hx : x ∈ wedge) : 0 < x.2.2 :=
  Region.wpos hx

theorem pullback_bound (P : LinearProfile) (a : ℝ) :
    ∫⁻ x, restricted P a x ≤ ∫⁻ x, ENNReal.ofReal (bonus P a x) := by
  have : (MeasureTheory.volume : Measure Space).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  have hd (x : Space) (hx : x ∈ wedge) :=
    (derivative x (wedge_pos _ hx)).hasFDerivWithinAt (s:=wedge)
  apply le_trans _ (setLIntegral_le_lintegral (changeVars '' wedge) _)
  rw [restricted,lintegral_indicator wedge_meas,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul MeasureTheory.volume wedge_meas hd (injective wedge_pos)]
  apply setLIntegral_mono' wedge_meas
  intro x hx
  rw [det x (wedge_pos _ hx),pullback]

variable {a y z w : ℝ}

theorem inside_region (ha : a ≤ 0.03) (h : Region y z w) :
    insideAt a (changeVars (y,z,w)) := by
  have h1 : 0.035 < V z w := h.ranges.2.2
  exact ⟨lt_trans (by linarith only [ha]) h1,h.box.order1,h.box.order2,h.box.top⟩

theorem improved (P : LinearProfile) (ha : a ≤ 0.03) (h : Region y z w) :
    ENNReal.ofReal ((capped (newArg y z w)-capped (oldArg y z w)) / Cubes.factors y z)
      ≤ restricted P a (y,z,w) := by
  have he := inside_region ha h
  have hg := h.gain P
  have hs := factors_pos (by linarith only [h.yhi] : y ≤ 1/2) h.zpos h.zhi.le
  rw [restricted,Set.indicator_of_mem (show (y,z,w) ∈ wedge from h),pullback,
    ← ENNReal.ofReal_mul (by dsimp;positivity),bonus,target,primary,
    ite_eq_left he,ite_eq_left he,kernel,kernel,changeVars]
  apply ENNReal.ofReal_le_ofReal
  dsimp
  refine (div_le_div_of_nonneg_right hg hs.le).trans_eq ?_
  rw [← sub_div,← mul_div_assoc,mul_comm (1/w^4),mul_div_assoc,h.jacobian,mul_one_div]

end K3.Pair.Triples
end

/-! Sum over disjoint interiors before changing variables. -/
noncomputable section
open MeasureTheory K3.Pair.Cubes Finset
open scoped ENNReal Classical
namespace K3.Pair.Triples

def strip (f : Space → ℝ) (i : ℕ) :=
  {x | f x ∈ Set.Ioo (grid i) (grid (i+1))}

theorem strip_meas {f : Space → ℝ} (hf : Measurable f) (i : ℕ) :
    MeasurableSet (strip f i) := hf measurableSet_Ioo

theorem strip_bound (μ : Measure Space) (g : Space → ℝ≥0∞)
    {f : Space → ℝ} (hf : Measurable f) (n : ℕ) :
    ∑ i ∈ range n, (∫⁻ x in strip f i, g x ∂μ) ≤ ∫⁻ x, g x ∂μ := by
  have mono : Monotone grid := fun _ _ h =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)
  have hd : (↑(range n) : Set ℕ).PairwiseDisjoint (strip f) := by
    apply Set.pairwiseDisjoint_iff.mpr
    rintro i _ j _ ⟨x,hx,hy⟩
    change f x ∈ Set.Ioo _ _ at hx hy
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((not_lt.mpr (mono h)) (hy.1.trans hx.2))
    · exact h
    · exact False.elim ((not_lt.mpr (mono h)) (hx.1.trans hy.2))
  rw [← lintegral_biUnion_finset hd (fun _ _ => strip_meas hf _)]
  exact setLIntegral_le_lintegral _ _

def row (i : ℕ) := strip Prod.fst i
def column (j : ℕ) := strip (fun x => x.2.1) j

theorem part_lower (P : LinearProfile) {a : ℝ} (ha : a ≤ 0.03) (i j : ℕ)
    (hi : i ∈ range 256) (hj : j ∈ range 256) :
    ENNReal.ofReal (contribution i j) ≤
      ∫⁻ x in column j, restricted P a x ∂(MeasureTheory.volume.restrict (row i)) := by
  have hcol : MeasurableSet (column j) := strip_meas (by fun_prop) _
  have hrow : MeasurableSet (row i) := strip_meas measurable_fst _
  rw [contribution]
  split
  · next h =>
    have hv : Valid i j := ⟨h.1,mem_range.mp hi,h.2.1,mem_range.mp hj,h.2.2⟩
    have hm := hcol.inter hrow
    rw [Measure.restrict_restrict hcol,← lintegral_indicator hm]
    obtain ⟨h1,h2,_,_,h3,_⟩ := hv.bounds
    simp only [rect,Cubes.density,spike,← intervalIntegral.integral_div]
    apply nested_le ((restricted_meas P a).indicator hm) h2 (fun _ _ => h3)
    · intro y hy _ _
      have he := h1.trans hy.1.le
      unfold entryW pivot
      linarith only [he]
    · intro y hy z hz w hw
      have hx : (y,z,w) ∈ column j ∩ row i := ⟨hz,hy⟩
      rw [Set.indicator_of_mem hx]
      exact improved P ha (hv.region hy hz ⟨hw.1.le,hw.2.le⟩)
  · rw [ENNReal.ofReal_zero];exact bot_le

theorem gain_volume (P : LinearProfile) {a : ℝ} (ha : a ≤ 0.03) :
    ENNReal.ofReal Cubes.gain ≤ ∫⁻ x, ENNReal.ofReal (bonus P a x) := by
  apply le_trans _ (pullback_bound P a)
  apply le_trans _ (strip_bound _ _ measurable_fst 256)
  unfold Cubes.gain
  apply (sum_le _ _).trans
  apply sum_le_sum
  intro i hi
  apply le_trans _ (strip_bound _ _ (f:=fun x => x.2.1) (by fun_prop) 256)
  exact (sum_le _ _).trans (sum_le_sum fun j hj => part_lower P ha _ _ hi hj)

theorem volume_lower (P : LinearProfile) {a : ℝ} (ha : 0 < a) (ht : a ≤ 0.03) :
    ENNReal.ofReal (lowerIntegral P a) ≤ ∫⁻ x, ENNReal.ofReal (target P a x) := by
  apply ENNReal.ofReal_add_le.trans
  apply (add_le_add (baseline_volume P ha (ht.trans (by norm_num [endPoint])))
    (gain_volume P ht)).trans
  rw [← lintegral_add_left (primary_meas P a).ennreal_ofReal]
  apply lintegral_mono
  intro x
  dsimp only
  rw [← ENNReal.ofReal_add (primary_nonneg P ha x) (bonus_nonneg P ha x),bonus,add_sub_cancel]

end K3.Pair.Triples
end

/-! A local lower density implies a lower bound for total mass.
The radius is held fixed while the arithmetic parameter tends to
infinity. Fatou's lemma in the two successive limits preserves
the order of these quantifiers. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace K3.Pair.Triples

theorem from_local {g : Space → ℝ} {F : ℝ → ℕ → Space → ℝ≥0∞} {c : ℝ≥0∞}
    (hm : ∀ r n, Measurable (F r n))
    (hb : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, ∫⁻ x, F r n x ≤ c)
    (hl : ∀ x, ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      ENNReal.ofReal (g x-ε) ≤ F r n x) :
    ∫⁻ x, ENNReal.ofReal (g x) ≤ c := by
  let G := fun r x => liminf (fun n => F r n x) atTop
  have hmeas (r : ℝ) : Measurable (G r) := Measurable.liminf (hm r)
  have hpoint (x : Space) :
      ENNReal.ofReal (g x) ≤ liminf (fun r => G r x) (𝓝[>] 0) := by
    have h : Tendsto (fun ε => g x-ε) (𝓝[>] (0:ℝ)) (𝓝 (g x)) := by
      simpa using (tendsto_const_nhds (x:=g x)).sub
        (show Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) from
          tendsto_id.mono_left nhdsWithin_le_nhds)
    apply le_of_tendsto (ENNReal.tendsto_ofReal h)
    filter_upwards [self_mem_nhdsWithin] with ε he
    refine le_liminf_of_le (h:=?_)
    filter_upwards [hl x ε he] with r hr
    exact le_liminf_of_le (h:=hr)
  apply (lintegral_mono (fun x => hpoint x)).trans
  apply (lintegral_liminf_le hmeas).trans
  refine liminf_le_of_frequently_le ?_
  apply Eventually.frequently
  filter_upwards [hb] with r hr
  exact (lintegral_liminf_le (hm r)).trans (liminf_le_of_frequently_le hr.frequently)

theorem ball_volume (x : Space) {r : ℝ} (hr : 0 < r) :
    MeasureTheory.volume (Metric.ball x r) = ENNReal.ofReal ((2*r)^3) := by
  have he : Metric.ball x r = Metric.ball x.1 r ×ˢ (Metric.ball x.2.1 r ×ˢ
      Metric.ball x.2.2 r) := by
    ext p
    simp only [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Set.mem_prod]
  rw [he,Measure.volume_eq_prod,Measure.prod_prod,Measure.volume_eq_prod ℝ ℝ,
    Measure.prod_prod,Real.volume_ball,Real.volume_ball,Real.volume_ball,
    ENNReal.ofReal_pow (by positivity),pow_succ,sq,mul_assoc]

end K3.Pair.Triples
end

/-! The subtracted term of the Buchstab identity, as a positive
atomic measure in three logarithmic variables. -/
noncomputable section
open MeasureTheory Finset K3.Rosser
open scoped Classical ENNReal
namespace K3.Pair.Triples

abbrev Index := ℕ × ℕ × ℕ

def triples (s : Finset ℕ) : Finset Index :=
  (s ×ˢ (s ×ˢ s)).filter (fun e => e.2.2 < e.2.1 ∧ e.2.1 < e.1)

theorem sum_triples (s : Finset ℕ) (g : Index → ℝ) :
    ∑ e ∈ triples s, g e = ∑ p ∈ s, ∑ q ∈ Rosser.below s p,
      ∑ r ∈ Rosser.below (Rosser.below s p) q, g (p,q,r) := by
  simp only [triples,sum_filter,sum_product,Rosser.below]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases h : q < p
  · rw [ite_eq_left h]
    refine sum_congr rfl fun r _ => ?_
    split_ifs <;> first | rfl | omega
  · simp [h]

theorem below_third {N L p q r : ℕ} {u : ℝ} (hr : r ∈ band N L u)
    (hrq : r < q) (hqp : q < p) :
    factors N L u ∪ Rosser.below (Rosser.below (Rosser.below (band N L u) p) q) r =
      primes L (r-1) := by
  obtain ⟨hr₀,hr₁,hr₂,_⟩ := band_mem.mp hr
  ext m
  simp only [mem_union,Rosser.below,mem_filter,band_mem,cut_mem,primes_mem]
  constructor
  · rintro (⟨h1,h2,h3,h4⟩|⟨⟨⟨⟨h1,_,_,h3,h4⟩,_⟩,_⟩,hlt⟩)
    · have : m < r := by exact_mod_cast h2.trans_le hr₁
      exact ⟨⟨h1,by omega⟩,h3,h4⟩
    · exact ⟨⟨h1,by omega⟩,h3,h4⟩
  · rintro ⟨⟨h1,h2⟩,h3,h4⟩
    have hlt : m < r := by omega
    rcases lt_or_ge (m:ℝ) (power N u) with h|h
    · exact Or.inl ⟨h1,h,h3,h4⟩
    · exact Or.inr ⟨⟨⟨⟨h1,h,(Nat.cast_lt.mpr hlt).trans hr₂,h3,h4⟩,by omega⟩,by omega⟩,hlt⟩

def atom (N Q a h : ℕ) (e : Index) : ℝ :=
  siftCount (primeSet N Q a) (translated h) (e.1*e.2.1*e.2.2) (primes (Q*h) (e.2.2-1))

theorem atom_nonneg (N Q a h : ℕ) (e : Index) : 0 ≤ atom N Q a h e := by
  unfold atom siftCount
  refine sum_nonneg (fun _ _ => mul_nonneg ?_ (sift_nonnegative _ _))
  unfold hits
  split <;> norm_num

theorem fourth_eq (N Q a h : ℕ) (u : ℝ) :
    fourth N Q a h u = ∑ e ∈ triples (band N (Q*h) u), atom N Q a h e := by
  rw [sum_triples,fourth,third]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q hq => sum_congr rfl fun r hr => ?_
  obtain ⟨hr',hrq⟩ := mem_filter.mp hr
  rw [below_third (mem_filter.mp hr').1 hrq (mem_filter.mp hq).2]
  rfl

end K3.Pair.Triples
end

/-! Spreading each atom uniformly on a cube preserves the total. -/
noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace K3.Pair.Triples

def pos (N : ℕ) (e : Index) : Space :=
  (factorLog N e.1, factorLog N e.2.1, factorLog N e.2.2)

def box (N L : ℕ) (u ρ : ℝ) (x : Space) :=
  (triples (band N L u)).filter (fun e => pos N e ∈ Metric.ball x ρ)

def localized (N Q a h : ℕ) (u ρ : ℝ) (x : Space) :=
  ∑ e ∈ box N (Q*h) u ρ x, atom N Q a h e

def smear (N Q a h : ℕ) (u ρ : ℝ) (x : Space) :=
  ∑ e ∈ triples (band N (Q*h) u), (Metric.ball (pos N e) ρ).indicator
    (fun _ => ENNReal.ofReal (logn N^2*atom N Q a h e / (pairScale N Q h * (2*ρ)^3))) x

theorem smear_meas (N Q a h : ℕ) (u ρ : ℝ) : Measurable (smear N Q a h u ρ) :=
  Finset.measurable_fun_sum _ fun _ _ => measurable_const.indicator measurableSet_ball

variable {N Q a h : ℕ} {ρ : ℝ}

theorem smear_eq (hs : 0 < pairScale N Q h) (hr : 0 < ρ) (u : ℝ) (x : Space) :
    smear N Q a h u ρ x =
      ENNReal.ofReal (logn N^2*localized N Q a h u ρ x / (pairScale N Q h * (2*ρ)^3)) := by
  rw [localized,mul_sum,sum_div,ENNReal.ofReal_sum_of_nonneg]
  · rw [box,sum_filter,smear]
    apply sum_congr rfl
    intro e _
    simp only [Set.indicator,Metric.mem_ball_comm (x:=x)]
  · exact fun _ _ => div_nonneg (mul_nonneg (sq_nonneg _) (atom_nonneg _ _ _ _ _))
      (by positivity)

theorem smear_mass (hs : 0 < pairScale N Q h) (hr : 0 < ρ) (u : ℝ) :
    ∫⁻ x, smear N Q a h u ρ x = ENNReal.ofReal (logn N^2*fourth N Q a h u / pairScale N Q h) := by
  simp only [smear]
  rw [lintegral_finsetSum _ (fun _ _ => measurable_const.indicator measurableSet_ball),
    fourth_eq,mul_sum,sum_div,ENNReal.ofReal_sum_of_nonneg]
  · apply sum_congr rfl
    intro e _
    rw [lintegral_indicator_const measurableSet_ball,ball_volume _ hr,
      ← ENNReal.ofReal_mul' (by positivity)]
    congr 1
    field_simp
  · exact fun _ _ => div_nonneg (mul_nonneg (sq_nonneg _) (atom_nonneg _ _ _ _ _)) hs.le

end K3.Pair.Triples
end

/-! Recover the global fourth term with a uniform error in the
shift and reduced class. There is no uniformity requirement in
the centre or the radius of the cube. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped Topology ENNReal
namespace K3.Pair.Triples

def Local (Q : ℕ) (P : LinearProfile) (u : ℝ) : Prop :=
  ∀ x, insideAt u x → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ᶠ N : ℕ in atTop,
    ∀ a h, PairRange N Q a h →
      (target P u x-ε)*(pairScale N Q h*(2*ρ)^3) ≤ logn N^2*localized N Q a h u ρ x

theorem scale_pos {b N a h : ℕ} (hb : 2 ≤ b) (hn : 0 < N)
    (ha : PairRange N (2*primorialOdd b) a h) :
    0 < pairScale N (2*primorialOdd b) h := by
  have hq := primorialOdd_pos b
  exact lt_of_lt_of_le (by positivity) (pairScale_lower hb ha.pos N)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
theorem fourth_lower {b : ℕ} (hb : 2 ≤ b) (P : LinearProfile)
    {u : ℝ} (hu : 0 < u) (ht : u ≤ 0.03) (hli : Local (2*primorialOdd b) P u)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a h, PairRange N (2*primorialOdd b) a h →
      (lowerIntegral P u-ε)*pairScale N (2*primorialOdd b) h ≤
        logn N^2 * fourth N (2*primorialOdd b) a h u := by
  let Q := 2*primorialOdd b
  by_contra hbad
  obtain ⟨N,hN,hbad⟩ := frequently_iff_seq_forall.mp (not_eventually.mp hbad)
  push Not at hbad
  choose a h ha hlt using hbad
  let F := fun ρ i => smear (N i) Q (a i) (h i) u ρ
  have hpos : ∀ᶠ i in atTop, 0 < pairScale (N i) Q (h i) := by
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with i hi
    exact scale_pos hb hi (ha i)
  have hmass : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ᶠ i : ℕ in atTop,
      ∫⁻ x, F ρ i x ≤ ENNReal.ofReal (lowerIntegral P u-ε) := by
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    filter_upwards [hpos] with i hi
    dsimp only [F]
    rw [smear_mass hi hρ]
    exact ENNReal.ofReal_le_ofReal ((div_lt_iff₀ hi).mpr (hlt i)).le
  have hpoint : ∀ x, ∀ η : ℝ, 0 < η → ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop,
      ENNReal.ofReal (target P u x-η) ≤ F ρ i x := by
    intro x η hη
    by_cases hx : insideAt u x
    · filter_upwards [self_mem_nhdsWithin,hli x hx η hη] with ρ hρ hr
      filter_upwards [hpos,hN.eventually hr] with i hi hi'
      dsimp only [F]
      have hr' : 0 < ρ := hρ
      rw [smear_eq hi hr']
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity)).mpr (hi' _ _ (ha i)))
    · simp [target,hx,ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hη.le)]
  have hle := (volume_lower P hu ht).trans
    (from_local (F:=F) (fun _ _ => smear_meas _ _ _ _ _ _) hmass hpoint)
  obtain ⟨i,hi⟩ := hpos.exists
  have hn : 0 ≤ logn (N i)^2*fourth (N i) Q (a i) (h i) u := by
    rw [fourth_eq]
    exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => atom_nonneg _ _ _ _ _)
  have hc := pos_of_mul_pos_left (hn.trans_lt (hlt i)) hi.le
  exact (sub_lt_self _ he).not_ge ((ENNReal.ofReal_le_ofReal_iff hc.le).mp hle)

theorem triple_bound {b : ℕ} (hb : 2 ≤ b) (P : LinearProfile)
    (hl : ∀ u : ℝ, 0 < u → u ≤ 0.03 → Local (2*primorialOdd b) P u) :
    TripleBound (2*primorialOdd b) (lowerIntegral P) :=
  fun _ he => ⟨0.03,by norm_num,fun u hu ht => fourth_lower hb P hu ht (hl u hu ht) he⟩

end K3.Pair.Triples
end

/-! Uniform deletion of divisors of Qh in a fixed logarithmic
interval. The total logarithmic weight of the deleted primes is
bounded by log(Qh), independently of their distribution. -/
noncomputable section
open Finset Filter K3.Rosser K3.Pair.Limit
open scoped Topology
namespace K3.Pair.Triples

theorem prime_logs {L : ℕ} (hl : 0 < L) {s : Finset ℕ} (hs : s ⊆ L.primeFactors) :
    ∑ p ∈ s, logn p ≤ logn L := by
  have h0 (p : ℕ) (hp : p ∈ s) : 0 < p := (Nat.prime_of_mem_primeFactors (hs hp)).pos
  have hmul := (prod_dvd_prod_of_subset _ _ _ hs).trans L.prod_primeFactors_dvd
  unfold logn
  rw [← Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (h0 p hp).ne'),← Nat.cast_prod]
  exact Real.log_le_log (Nat.cast_pos.mpr (prod_pos h0)) (Nat.cast_le.mpr (Nat.le_of_dvd hl hmul))

theorem shift_logs {N Q a h : ℕ} (hq : 0 < Q) (hn : Q ≤ N) (hl : 1 ≤ logn N)
    (hr : PairRange N Q a h) :
    logn (Q*h) ≤ 2*logn N := by
  have h : (h:ℝ) ≤ N := hr.small.trans (div_le_self (by positivity) (one_le_pow₀ hl))
  have hp := hr.pos
  unfold logn
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),two_mul]
  exact add_le_add (Real.log_le_log (by positivity) (Nat.cast_le.mpr hn))
    (Real.log_le_log (by positivity) h)

def sectionPrimes (N : ℕ) (s t : ℝ) :=
  points (t*logn N) \ points (s*logn N)

def allowed (N L : ℕ) (s t : ℝ) :=
  (sectionPrimes N s t).filter (fun p => ¬p ∣ L)

theorem section_mem {N p : ℕ} {s t : ℝ} (hl : 0 < logn N) :
    p ∈ sectionPrimes N s t ↔ 2 < p ∧ p.Prime ∧ s ≤ factorLog N p ∧ factorLog N p < t := by
  rw [sectionPrimes,Finset.mem_sdiff,Limit.mem,Limit.mem,factorLog,le_div_iff₀ hl,div_lt_iff₀ hl]
  unfold logn
  grind

theorem deleted {Q : ℕ} (hq : 0 < Q) {s t η : ℝ} (hs : 0 < s) (he : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ a h, PairRange N Q a h →
      ∑ p ∈ sectionPrimes N s t with p ∣ Q*h, wt p ≤ η*(2*logn N) := by
  filter_upwards [(power_top hs).eventually (eventually_ge_atTop (1+1/η)),
    eventually_ge_atTop Q,logn_top.eventually (eventually_ge_atTop 1)]
    with N hN hn hl
  intro a h hr
  have ht := zero_lt_one.trans_le hl
  have hp := hq.trans_le hn
  have hsub : (sectionPrimes N s t).filter (fun p => p ∣ Q*h) ⊆ (Q*h).primeFactors := by
    intro p hm
    obtain ⟨hm,hd⟩ := mem_filter.mp hm
    exact (section_mem ht |>.mp hm).2.1.mem_primeFactors hd (Nat.mul_pos hq hr.pos).ne'
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((prime_logs (Nat.mul_pos hq hr.pos) hsub).trans (shift_logs hq hn hl hr)) he.le)
  rw [mul_sum]
  refine sum_le_sum fun p hm => mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
  obtain ⟨h2,hpr,hlo,_⟩ := (section_mem ht).mp (mem_filter.mp hm).1
  have hlp := hN.trans ((Slice.log_lower hp ht p s hpr.pos).mp hlo)
  have hh : 1 < (p:ℝ) := by exact_mod_cast one_lt_two.trans h2
  rw [primeRate,div_le_iff₀ (sub_pos.mpr hh),mul_comm,← div_le_iff₀ he]
  linarith only [hlp]

end K3.Pair.Triples
end

/-! A lower sum suffices for the local passage. The price of
replacing 1 / t by its right endpoint vanishes as the cube shrinks. -/
noncomputable section
open Finset Filter K3.Rosser K3.Pair.Limit
open scoped Topology
namespace K3.Pair.Triples

def price (N L : ℕ) (s t : ℝ) := ∑ p ∈ allowed N L s t, primeRate p

theorem price_lb {Q : ℕ} (hq : 0 < Q) {s t k : ℝ} (hs : 0 < s) (ht : s < t)
    (hk : k*t < t-s) :
    ∀ᶠ N : ℕ in atTop, ∀ a h, PairRange N Q a h → k ≤ price N (Q*h) s t := by
  let η := (t-s-k*t)/4
  have he : 0 < η := by unfold η;linarith
  filter_upwards [deleted (t:=t) hq hs he,logn_pos,
    logn_top.eventually (eventually_ge_atTop (8/η))] with N hd hn hl
  intro a h hr
  have h0 := hs.trans ht
  have hu : ∑ p ∈ allowed N (Q*h) s t, wt p ≤ price N (Q*h) s t * (t*logn N) := by
    rw [price,sum_mul]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hm,_,_,hb⟩ := (section_mem hn).mp (mem_filter.mp hp).1
    exact mul_le_mul_of_nonneg_left ((div_lt_iff₀ hn).mp hb).le (primeRate_bounds hm).1
  apply le_of_mul_le_mul_right _ (mul_pos h0 hn)
  have hs' : (∑ p ∈ sectionPrimes N s t, wt p) + Limit.mass (s*logn N) = Limit.mass (t*logn N) :=
    sum_sdiff (points_mono (mul_le_mul_of_nonneg_right ht.le hn.le))
  have hsum := sum_filter_add_sum_filter_not (sectionPrimes N s t) (fun p => p ∣ Q*h) wt
  unfold allowed at hu
  have ha : 4*η*logn N = (t-s-k*t)*logn N := by unfold η;ring
  rw [div_le_iff₀ he] at hl
  linarith only [ha,hl,(abs_le.mp (mass_error (mul_pos hs hn).le)).2,
    (abs_le.mp (mass_error (mul_pos h0 hn).le)).1,hs',hu,hsum,hd a h hr]

def inner (x ρ : ℝ) := x-ρ+ρ^2

def unitPrice (x ρ : ℝ) := (1-ρ)/(x+ρ)

theorem shrinking {x ρ : ℝ} (hr : 0 < ρ) (hr' : ρ < 1) (hx : ρ < x) :
    0 < inner x ρ ∧ inner x ρ < x+ρ ∧
      (2*ρ*unitPrice x ρ)*(x+ρ) < (x+ρ) - inner x ρ := by
  have hp := hr.trans hx
  unfold inner unitPrice
  rw [mul_assoc,div_mul_cancel₀ _ (by positivity)]
  refine ⟨by positivity,?_,?_⟩ <;> nlinarith

theorem unit_pos {x ρ : ℝ} (hx : 0 < x) (hr : 0 < ρ) (hr' : ρ < 1) :
    0 < unitPrice x ρ := div_pos (sub_pos.mpr hr') (by positivity)

theorem price_box {Q : ℕ} (hq : 0 < Q) {x ρ : ℝ} (hr : 0 < ρ) (hr' : ρ < 1)
    (hx : ρ < x) :
    ∀ᶠ N : ℕ in atTop, ∀ a h, PairRange N Q a h →
      2*ρ*unitPrice x ρ ≤ price N (Q*h) (inner x ρ) (x+ρ) := by
  obtain ⟨h1,h2,h3⟩ := shrinking hr hr' hx
  exact price_lb hq h1 h2 h3

end K3.Pair.Triples
end

/-! Separated logarithmic intervals give a product subfamily of
the strictly ordered triples. -/
noncomputable section
open Finset Filter K3.Rosser
open scoped Topology
namespace K3.Pair.Triples

structure Small (u ρ : ℝ) (x : Space) : Prop where
  pos : 0 < ρ
  one : ρ < 1
  lo : u < x.2.2-ρ
  mid : x.2.2+ρ < x.2.1-ρ
  hi : x.2.1+ρ < x.1-ρ
  top : x.1+ρ < endPoint

variable {N L : ℕ} {u ρ : ℝ} {x : Space}

theorem small_box (hx : insideAt u x) : ∀ᶠ ρ in 𝓝[>] (0:ℝ), Small u ρ x := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1),
    Ioo_mem_nhdsGT (sub_pos.mpr hx.1),
    Ioo_mem_nhdsGT (half_pos (sub_pos.mpr hx.2.1)),
    Ioo_mem_nhdsGT (half_pos (sub_pos.mpr hx.2.2.1)),
    Ioo_mem_nhdsGT (sub_pos.mpr hx.2.2.2)] with ρ h1 h2 h3 h4 h5
  exact ⟨h1.1,h1.2,by linarith only [h2.2],by linarith only [h3.2],
    by linarith only [h4.2],by linarith only [h5.2]⟩

theorem band_log {p : ℕ} (hn : 0 < N) (hl : 0 < logn N) :
    p ∈ band N L u ↔ 2 < p ∧ p.Prime ∧ ¬p ∣ L ∧
      u ≤ factorLog N p ∧ factorLog N p < endPoint := by
  rw [band_mem]
  by_cases hp : p.Prime
  · rw [Slice.log_lower hn hl _ _ hp.pos,← not_le (a:=endPoint),
      Slice.log_lower hn hl _ _ hp.pos,not_le]
    tauto
  · simp [hp]

theorem increasing_log {p q : ℕ} (hl : 0 < logn N) (hp : 0 < p) (hq : 0 < q) :
    factorLog N p < factorLog N q ↔ p < q := by
  rw [factorLog,factorLog,div_lt_div_iff_of_pos_right hl]
  unfold logn
  rw [Real.log_lt_log_iff (by positivity) (by positivity),Nat.cast_lt]

def innerBox (N L : ℕ) (ρ : ℝ) (x : Space) : Finset Index :=
    allowed N L (inner x.1 ρ) (x.1+ρ) ×ˢ
      (allowed N L (inner x.2.1 ρ) (x.2.1+ρ) ×ˢ allowed N L (inner x.2.2 ρ) (x.2.2+ρ))

theorem inner_mem {y : ℝ} {p : ℕ} (hn : 0 < N) (hl : 0 < logn N) (hr : 0 < ρ)
    (hy : u < y-ρ) (hy' : y+ρ < endPoint)
    (hp : p ∈ allowed N L (inner y ρ) (y+ρ)) :
    p ∈ band N L u ∧ y-ρ < factorLog N p ∧ factorLog N p < y+ρ ∧
      dist (factorLog N p) y < ρ := by
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  obtain ⟨h1,h2,h3,h4⟩ := (section_mem hl).mp hp
  have hb : y-ρ < factorLog N p := lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) h3
  refine ⟨(band_log hn hl).mpr ⟨h1,h2,hd,(hy.trans hb).le,h4.trans hy'⟩,hb,h4,?_⟩
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [hb,h4]

theorem inner_subset (hn : 0 < N) (hl : 0 < logn N) (hr : Small u ρ x) :
    innerBox N L ρ x ⊆ box N L u ρ x := by
  rintro ⟨p,q,r⟩ he
  obtain ⟨hp,hq,hv⟩ := show _ ∧ _ ∧ _ by
    simpa only [innerBox,mem_product] using he
  have hlow := hr.lo
  have hmid := hr.mid
  have hhi := hr.hi
  have htop := hr.top
  have hpos := hr.pos
  obtain ⟨h1,hp',_,hd⟩ := inner_mem hn hl hpos (show u < x.1-ρ by linarith) htop hp
  obtain ⟨h2,hq',hq'',hd'⟩ := inner_mem hn hl hpos (show u < x.2.1-ρ by linarith)
    (by linarith) hq
  obtain ⟨h3,_,hv',hd''⟩ := inner_mem hn hl hpos hlow (by linarith) hv
  have hp0 := (band_mem.mp h1).2.2.2.1.pos
  have hq0 := (band_mem.mp h2).2.2.2.1.pos
  have hv0 := (band_mem.mp h3).2.2.2.1.pos
  simp only [box,triples,mem_filter,mem_product,Metric.mem_ball,Prod.dist_eq,max_lt_iff,pos]
  exact ⟨⟨⟨h1,h2,h3⟩,(increasing_log hl hv0 hq0).mp (hv'.trans (hmid.trans hq')),
    (increasing_log hl hq0 hp0).mp (hq''.trans (hhi.trans hp'))⟩,hd,hd',hd''⟩

end K3.Pair.Triples
end

/-! Reciprocal totient weights of a shrinking family of cubes. -/
noncomputable section
open Finset Filter K3.Rosser
open scoped Topology
namespace K3.Pair.Triples

def rate (e : Index) := primeRate e.1 * (primeRate e.2.1 * primeRate e.2.2)

def boxRate (N L : ℕ) (u ρ : ℝ) (x : Space) := ∑ e ∈ box N L u ρ x, rate e

def density (x : Space) (ρ : ℝ) :=
  unitPrice x.1 ρ * (unitPrice x.2.1 ρ * unitPrice x.2.2 ρ)

variable {N Q L : ℕ} {u ρ : ℝ} {x : Space}

theorem box_mem {e : Index} (he : e ∈ box N L u ρ x) :
    e.1 ∈ band N L u ∧ e.2.1 ∈ band N L u ∧ e.2.2 ∈ band N L u ∧
      e.2.2 < e.2.1 ∧ e.2.1 < e.1 ∧ pos N e ∈ Metric.ball x ρ := by
  simp only [box,triples,mem_filter,mem_product] at he
  tauto

theorem rate_nonneg {e : Index} (he : e ∈ box N L u ρ x) : 0 ≤ rate e := by
  obtain ⟨h1,h2,h3,_⟩ := box_mem he
  have h (p : ℕ) (hp : p ∈ band N L u) := (primeRate_bounds (band_mem.mp hp).1).1
  exact mul_nonneg (h _ h1) (mul_nonneg (h _ h2) (h _ h3))

theorem boxRate_lb (hq : 0 < Q) (hu : 0 < u) (hr : Small u ρ x) :
    ∀ᶠ N : ℕ in atTop, ∀ a h, PairRange N Q a h →
      (2*ρ)^3 * density x ρ ≤ boxRate N (Q*h) u ρ x := by
  have hp := hr.pos
  have h1 : ρ < x.1 := by linarith only [hu,hr.lo,hr.mid,hr.hi,hp]
  have h2 : ρ < x.2.1 := by linarith only [hu,hr.lo,hr.mid,hp]
  have h3 : ρ < x.2.2 := by linarith only [hu,hr.lo]
  filter_upwards [eventually_gt_atTop 0,logn_pos,price_box hq hp hr.one h1,
    price_box hq hp hr.one h2,price_box hq hp hr.one h3] with N hn hl k1 k2 k3
  intro a h ha
  have hsub : (∑ e ∈ innerBox N (Q*h) ρ x, rate e) ≤ boxRate N (Q*h) u ρ x :=
    sum_le_sum_of_subset_of_nonneg (inner_subset hn hl hr) (fun _ he _ => rate_nonneg he)
  apply le_trans _ hsub
  have h0 (y : ℝ) (hy : ρ < y) : 0 ≤ 2*ρ*unitPrice y ρ :=
    mul_nonneg (by positivity) (unit_pos (hp.trans hy) hp hr.one).le
  have hprod := mul_le_mul (k1 a h ha)
    (mul_le_mul (k2 a h ha) (k3 a h ha) (h0 _ h3) ((h0 _ h2).trans (k2 a h ha)))
    (mul_nonneg (h0 _ h2) (h0 _ h3)) ((h0 _ h1).trans (k1 a h ha))
  apply le_trans _ (le_trans hprod _)
  · unfold density
    exact le_of_eq (by ring)
  · simp only [price,innerBox,sum_product,rate,← mul_sum,← sum_mul,le_refl]

theorem density_cont (hu : 0 < u) (hx : insideAt u x) : ContinuousAt (density x) 0 := by
  have hv := hu.trans hx.1
  have hw := hv.trans hx.2.1
  have ht := hw.trans hx.2.2.1
  unfold density unitPrice
  fun_prop (disch := positivity)

end K3.Pair.Triples
end

/-! The normalization of the allocation lemma, and the passage
from this local sieve estimate to the integral of the fourth term.
The factor exp(-γ) is included in the profile. -/
noncomputable section
open Filter Finset
open scoped Topology
namespace K3.Pair.Triples

def exponent (x : Space) := (level x.1 x.2.1 x.2.2-x.1-x.2.1-x.2.2)/x.2.2

def Allocation (Q : ℕ) (P : LinearProfile) : Prop :=
  ∀ (u : ℝ), 0 < u → u ≤ 0.03 → ∀ x, insideAt u x → 2 < exponent x →
    ∀ k : ℝ, 0 < k → k < P.f (exponent x) / x.2.2 →
      ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ᶠ N : ℕ in atTop,
      ∀ a h, PairRange N Q a h →
        k * pairScale N Q h * boxRate N (Q*h) u ρ x ≤ logn N^2 * localized N Q a h u ρ x

variable {u : ℝ} {x : Space} {b : ℕ} {P : LinearProfile}

theorem at_center (P : LinearProfile) (hx : insideAt u x) :
    target P u x = P.f (exponent x) / x.2.2 * density x 0 := by
  rw [target,ite_eq_left hx,kernel,exponent,density,unitPrice,unitPrice,unitPrice]
  simp only [sub_zero,add_zero,div_eq_mul_inv,mul_inv_rev]
  ring

theorem local_of_alloc (hb : 2 ≤ b) (ha : Allocation (2*primorialOdd b) P)
    (hu : 0 < u) (ht : u ≤ 0.03) : Local (2*primorialOdd b) P u := by
  intro x hx ε he
  have hq := Nat.mul_pos (by decide : 0 < 2) (primorialOdd_pos b)
  by_cases hc : target P u x ≤ ε
  · filter_upwards [small_box hx] with ρ hr
    filter_upwards [eventually_gt_atTop 0] with N hn
    intro a h hpair
    have h0 := scale_pos hb hn hpair
    have hp := hr.pos
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc) (by positivity)).trans
      (mul_nonneg (sq_nonneg _) (sum_nonneg (fun _ _ => atom_nonneg _ _ _ _ _)))
  have hpos : 0 < target P u x := he.trans (not_le.mp hc)
  have hex : 2 < exponent x := by
    by_contra! h
    rw [at_center P hx,P.firstf _ h,zero_div,zero_mul] at hpos
    exact hpos.false
  have hd : 0 < density x 0 := by
    have h3 := hu.trans hx.1
    have h2 := h3.trans hx.2.1
    have h1 := h2.trans hx.2.2.1
    unfold density unitPrice
    positivity
  obtain ⟨k,hk,hk'⟩ := exists_between (show (target P u x-ε)/density x 0 <
      P.f (exponent x)/x.2.2 by
    rw [div_lt_iff₀ hd,← at_center P hx]
    exact sub_lt_self _ he)
  have hk0 := (div_pos (sub_pos.mpr (not_le.mp hc)) hd).trans hk
  have hlim := ((density_cont hu hx).tendsto.const_mul k).eventually
    (lt_mem_nhds ((div_lt_iff₀ hd).mp hk))
  filter_upwards [hlim.filter_mono nhdsWithin_le_nhds,small_box hx,ha u hu ht x hx hex k hk0 hk']
    with ρ hρ hr hlocal
  filter_upwards [eventually_gt_atTop 0,hlocal,boxRate_lb hq hu hr] with N hn hlo hrate
  intro a h hpair
  have hs := scale_pos hb hn hpair
  have hp := hr.pos
  apply le_trans _ (hlo a h hpair)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hrate a h hpair) (mul_pos hk0 hs).le)
  apply le_trans (mul_le_mul_of_nonneg_right
    (show target P u x-ε ≤ k*density x ρ from le_of_lt hρ) (by positivity))
  exact le_of_eq (by ring)

theorem allocation_bound (hb : 2 ≤ b) (ha : Allocation (2*primorialOdd b) P) :
    TripleBound (2*primorialOdd b) (lowerIntegral P) :=
  triple_bound hb P (fun _ hu ht => local_of_alloc hb ha hu ht)

end K3.Pair.Triples
end
